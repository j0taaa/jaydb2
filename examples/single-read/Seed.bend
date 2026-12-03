import Base
import ./Data.bend as D
import ./Requirements.bend as R
import ./Logic.bend as L
import ./Configuration.bend as C

def state() -> D.State:
  D.State{[D.Table{"alice", [D.Row{"item", [D.Field{"available", D.VBool{True{}}}, D.Field{"id", D.VText{"item"}}]}]}, D.Table{"bob", [D.Row{"item", [D.Field{"available", D.VBool{False{}}}, D.Field{"id", D.VText{"item"}}]}]}], [
    D.Row{"alice", [D.Field{"credential", D.VText{"alice-token"}},
      D.Field{"id", D.VText{"alice"}}, D.Field{"kind", D.VText{"user"}}]},
    D.Row{"bob", [D.Field{"credential", D.VText{"bob-token"}},
      D.Field{"id", D.VText{"bob"}}, D.Field{"kind", D.VText{"user"}}]}]}

law initial_valid:
  R.Valid(C.config(), state())
def initial_valid():
  L.Both{{==}, L.Both{Unit{}, Unit{}}}
