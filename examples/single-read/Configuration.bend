import Base
import ./Data.bend as D
import ./Semantics.bend as S
import ./Environment.bend as E

type Both<-P: Data, -Q: Data> is Data:
  Both{left: P, right: Q}

# Access law: the only permitted action is reading the caller's own table.
def Allowed(ctx: D.Context, op: D.Operation) -> Data:
  D.Context{id, kind} = ctx
  match op:
    case D.ReadCell{D.Application{owner}, key, column}:
      Both<{owner == id : String}, {column == "available" : String}>
    case _:
      {False{} == True{} : Bool}

def AllAllowed(ctx: D.Context, ts: List<&2, S.OperationEvent>) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{S.OperationEvent{op, effect}, rest}: Both<Allowed(ctx, op), AllAllowed(ctx, rest)>

def Accesses(h: S.Situation) -> Data:
  match h:
    case S.Stable{s}: Unit
    case S.Executing{s, ctx, code, args, w, ts}: AllAllowed(ctx, ts)
    case S.Closed{s, ctx, code, args, w, ts, response}: AllAllowed(ctx, ts)

def table(name: String) -> D.SchemaTable:
  D.SchemaTable{name, "id", [D.Column{"available", D.Boolean{}, False{}}, D.Column{"id", D.TextValue{}, False{}}]}

def schema() -> D.Schema:
  D.Schema{[table("alice"), table("bob")]}

def limits() -> S.Limits:
  S.Limits{32768n, 65536n, 32768n}

def config() -> S.Configuration:
  S.Configuration{schema(), S.MoreOneLaw{Accesses, S.NoneLaw{}}, limits(), E.identity()}
