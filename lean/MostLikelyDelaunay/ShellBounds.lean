-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutBounds

namespace MostLikelyDelaunay.ShellBounds
open LayoutCode LayoutBounds
open CompilePair (pairWord)
open CompileUnary (tally)
open FaceCost (P powP)

def width : P := .times (.k 64) (powP (.plus .var (.k 1)) 2)

private theorem psize [Rep α] [Rep β] (a : α) (b : β) :
    (enc (a,b)).length=2*(enc a).length+1+(enc b).length := pair_size _ _

private theorem ssize (d : ℕ×ℕ) (tbl : List (ℕ×List ℕ)) (s c : List ℕ) (acc : List (ℕ×ℕ×ℕ)) :
    (enc ((d,tbl),((s,c),acc))).length=
    2*(enc (d,tbl)).length+4*(enc s).length+2*(enc c).length+(enc acc).length+4 := by
  rw [psize,psize (s,c) acc,psize s c]
  omega

theorem bound (d : ℕ×ℕ) (tbl : List (ℕ×List ℕ)) (orig live outer : List ℕ) (tip : ℕ)
    (acc : List (ℕ×ℕ×ℕ)) (hl : live.length≤orig.length) (ho : outer.length≤orig.length)
    (ha : acc.length≤orig.length+1) (ml : ∀ x∈live,x∈orig) (mo : ∀ x∈outer,x∈orig)
    (ma : ∀ t∈acc,t.1∈orig ∧ t.2.1∈orig ∧ t.2.2∈orig) :
    (enc ((d,tbl),((live,outer),acc))).length ≤
    width.atN ((enc ((d,tbl),((orig,[d.1,tip,d.2]),([]:List (ℕ×ℕ×ℕ))))).length+
      (tally orig.length).length) := by
  let z := (enc ((d,tbl),((orig,[d.1,tip,d.2]),([]:List (ℕ×ℕ×ℕ))))).length+orig.length
  have zval : z=2*(enc (d,tbl)).length+4*(enc orig).length+2*(enc [d.1,tip,d.2]).length+
      (enc ([]:List (ℕ×ℕ×ℕ))).length+4+orig.length := by dsimp only [z];rw [ssize]
  have hz : (enc (d,tbl)).length≤z := by omega
  have len : orig.length≤z:=by omega
  have maxLabel (v : ℕ) (mem : v∈orig) : (enc v).length≤z :=
    (in_pack (@enc ℕ _) v mem).trans (show (enc orig).length≤z by omega)
  have cap (xs : List ℕ) (lim : xs.length≤orig.length) (inside : ∀x∈xs,x∈orig) :
      (enc xs).length≤z*(2*z+1) := (pack_bound enc xs z (fun v hv=>maxLabel v (inside v hv))).trans
    (Nat.mul_le_mul_right _ (lim.trans len))
  have hL:=cap live hl ml
  have hO:=cap outer ho mo
  have hA : (enc acc).length≤(z+1)*(2*(5*z+2)+1) := by
    apply (pack_bound enc acc (5*z+2) ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro ⟨a,b,c⟩ mem
    have h:=ma (a,b,c) mem
    have aa:=maxLabel a h.1
    have bb:=maxLabel b h.2.1
    have cc:=maxLabel c h.2.2
    rw [psize,psize b c]
    omega
  rw [ssize]
  change _ ≤64*((enc ((d,tbl),((orig,[d.1,tip,d.2]),([]:List (ℕ×ℕ×ℕ))))).length+
    (tally orig.length).length+1)^2
  simp only [tally,List.length_replicate]
  change _ ≤64*(z+1)^2
  nlinarith only [hL,hO,hA,hz,Nat.zero_le z,Nat.zero_le (z*z)]

end MostLikelyDelaunay.ShellBounds
