-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutRanks
import MostLikelyDelaunay.Fold
import MostLikelyDelaunay.ForestWalkCore

namespace MostLikelyDelaunay.RankBounds
open GridInsertion LayoutRanks WordMachine CompilePair
open CompileLists (pack pack_append)
open CompileUnary (tally)
open CompileStructural (prod)
open ForestWalkCore (pair_size)
open FaceCost (P powP powP_at)
open GridNamedCoordinateBits (small finalSmall)

private def bank (a : List ℕ) (s : State ℕ) := pack row (a.map (keyed s))
private theorem one (v : ℕ) (s : State ℕ) :
    (row (keyed s v)).length=2*v+2*s.x v+2*s.y v+s.birth v+3 := by
  simp only [row,keyed,prod,tri,ranks,pair_size,tally,List.length_replicate];omega

private theorem nle (a : List ℕ) (s : State ℕ) : a.length≤(bank a s).length := by
  induction a with
  | nil=>simp
  | cons v vs ih=>
    change vs.length+1≤(pairWord _ (bank vs s)).length
    rw [pair_size];omega

private theorem label (a : List ℕ) (s : State ℕ) (v : ℕ) (h:v∈a) : v≤(bank a s).length := by
  induction a with
  | nil=>simp at h
  | cons u us ih=>
    change _≤(pairWord (row (keyed s u)) (bank us s)).length
    rw [pair_size,one]
    rcases List.mem_cons.mp h with rfl|t
    · omega
    · exact (ih t).trans (by omega)

private theorem total (a : List ℕ) (s : State ℕ) (fit : small s) (B : ℕ)
    (h : ∀ v∈a,v≤B) : (bank a s).length≤a.length*(4*B+10*s.time+7) := by
  induction a with
  | nil=>simp [bank,pack]
  | cons v vs ih=>
    have tail:=ih (fun u hu=>h u (.tail _ hu))
    have hv:=h v List.mem_cons_self
    have r:=fit v
    change (pairWord (row (keyed s v)) (bank vs s)).length≤(vs.length+1)*_
    rw [pair_size,one,Nat.add_mul,one_mul];omega

def width : P := .times (.k 100) (powP (.plus .var (.k 1)) 2)
theorem bounds (active : List ℕ) (s : State ℕ) (fit : small s) (xs ys : List (Step ℕ)) :
    let z:=(Fold.state (tape active) instr s (xs++ys)).length+(xs++ys).length
    (Fold.state (tape active) instr (s.build xs) ys).length≤width.atN z := by
  let z:=(Fold.state (tape active) instr s (xs++ys)).length+(xs++ys).length
  have start : z=2*(2*s.time+1+(bank active s).length)+1+(pack instr xs).length+(pack instr ys).length+
      (xs.length+ys.length) := by
    simp only [z,Fold.state,tape,pair_size,tally,List.length_replicate,pack_append,List.length_append,bank];omega
  have len:=nle active s
  have size:=finalSmall s xs fit
  have cap : (bank active (s.build xs)).length≤z*(4*z+10*z+7) := by
    refine (total active _ size.1 z (fun v hv=>(label active s v hv).trans (by omega))).trans ?_
    exact Nat.mul_le_mul (by omega) (by have time:=size.2;omega)
  change (pairWord (tape active (s.build xs)) (pack instr ys)).length≤100*(z+1)^2
  rw [pair_size]
  change 2*(pairWord (tally (s.build xs).time) (bank active (s.build xs))).length+1+_≤_
  rw [pair_size]; simp only [tally,List.length_replicate]
  have time:(s.build xs).time≤z:=by have t:=size.2;omega
  have rest:(pack instr ys).length≤z:=by omega
  nlinarith only [cap,time,rest,Nat.zero_le z,Nat.zero_le (z*z)]

end MostLikelyDelaunay.RankBounds
