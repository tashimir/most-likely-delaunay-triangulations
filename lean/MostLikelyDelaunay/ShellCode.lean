-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutCode
import MostLikelyDelaunay.GridPeelTape

namespace MostLikelyDelaunay.ShellCode
open LayoutCode GridInsertion

abbrev Table := List (ℕ×List ℕ)
abbrev Triple := ℕ×ℕ×ℕ
abbrev S := ((ℕ×ℕ)×Table) × ((List ℕ×List ℕ)×List Triple)
abbrev Input := (ℕ×ℕ) × List ℕ × Table × ℕ

def st (d : ℕ×ℕ) (tbl : Table) (live outer : List ℕ) (acc : List Triple) : S :=
  ((d,tbl),((live,outer),acc))
def triple (p : Step ℕ) : Triple := (p.vertex,p.left,p.right)

def initial : Op Input S :=
  let d : Op Input (ℕ×ℕ):=fst
  let outer:=d.L.pair (((var.R.R.R : Op Input ℕ).pair ((d.R.pair (konst [])).comp cons)).comp cons)
  (d.pair var.R.R.L).pair ((var.R.L.pair (outer.comp cons)).pair (konst []))

theorem initial_value (d : ℕ×ℕ) (live : List ℕ) (tbl : Table) (tip : ℕ) :
    initial.val (d,live,tbl,tip)=st d tbl live [d.1,tip,d.2] [] := rfl

end MostLikelyDelaunay.ShellCode
