-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.ForestFromEdges
import MostLikelyDelaunay.MapEnv

namespace MostLikelyDelaunay.BuildRows
open WordMachine BuildCircuit CompileStructural CompilePair
open ForestFromEdges (vertex vertex_injective)
open CompileLists (pack)

abbrev Entry (n : ℕ) := Fin n × Fin n × Word
def value : Encoding (Fin n × Word) := prod vertex id
def row : Encoding (Entry n) := prod vertex value

def refresh (u : Entry n) (r : Entry n) : Entry n :=
  if r.2.1=u.1 ∨ r.2.1=u.2.1 then (r.1,u.2) else r

private def newRow := input.R.L.pair input.L.R
private def update :=
  input.R.R.L.test input.L.L newRow (input.R.R.L.test input.L.R.L newRow input.R)

theorem update_row (u r : Entry n) :
    (execute update.machine (pairWord (row u) (row r)) []).val=row (refresh u r) := by
  rw [update.correct]
  simp only [update,newRow,val_test,val_pair,Wire.L,Wire.R,val_side,val_input,row,value,prod,
    proj,ite_true,Bool.false_eq_true,ite_false,id_eq,(vertex_injective n).eq_iff]
  by_cases a:r.2.1=u.1 <;> by_cases b:r.2.1=u.2.1 <;>
    simp [refresh,a,b]

def machine := MapEnv.machine update.machine

theorem refresh_table (u : Entry n) (rs : List (Entry n)) :
    (execute machine (pairWord (row u) (pack row rs)) []).val=pack row (rs.map (refresh u)) :=
  MapEnv.exact_map row row row refresh _ update_row u rs

end MostLikelyDelaunay.BuildRows
