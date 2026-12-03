import Base
import ./Data.bend as D
import ./Semantics.bend as S

# SELECT available FROM alice WHERE id = 'item'   (when the caller is Alice)
def respond(r: S.Return) -> S.Action:
  match r:
    case S.Datum{D.Cell{v}}: S.Finish{v}
    case _: S.Refuse{D.VAbsent{}}

def start(ctx: D.Context, args: D.Value) -> S.Action:
  D.Context{id, kind} = ctx
  S.Access{D.ReadCell{D.Application{id}, "item", "available"}, respond}

def program() -> S.Program:
  S.Program{start}
