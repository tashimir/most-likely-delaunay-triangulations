-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CellSelect
import MostLikelyDelaunay.LayoutBounds

namespace MostLikelyDelaunay.CellPlaceBound
open LayoutCode CellSelect CellCandidates SiteFractions
open WordMachine CompileLists CompilePair LayoutBounds

private opaque measured : {d : ℕ // d=candidates.tm.exponent} := ⟨_,rfl⟩
private abbrev exponent := measured.val
attribute [local irreducible] candidates GenericPlacement.select CellSelect.select

def candidateBound : FaceCost.P := .plus .var (FaceCost.powP
  (.plus (.plus (.times (.k 4) .var) (FaceCost.powP .var 3)) (.k 6)) exponent)

private theorem outputWidth (op : Machine) (s : Word) :
    (execute op s []).val.length ≤ (s.length+2)^op.exponent := by
  have h:=(simulate_bound op (clock (base s []) op.exponent).val (start op s [])).1
  simpa [execute,start,clock_length,base] using h

theorem selected_bound (xs : List XY) (p : XY) (d : Frac) (N : ℕ)
    (hlen:xs.length≤N) (hp:(enc p).length≤N) (hd:(enc d).length≤N) :
    (enc (select.val (xs,p,d))).length ≤ candidateBound.atN N := by
  rcases choose_mem xs p d with eq|chosen
  · rw [eq];exact hp.trans (Nat.le_add_right ..)
  · let k:=CellCandidates.width.val xs.length
    have big:=in_pack enc _ chosen
    change _ ≤ (enc (candidates.val (p,d,k))).length at big
    have h:=outputWidth candidates.tm (enc (p,d,k))
    rw [candidates.run] at h
    have size : (enc (p,d,k)).length+2≤4*N+N^3+6 := by
      change (pairWord (enc p) (pairWord (enc d) (CompileUnary.tally k))).length+2≤_
      rw [pair_size,pair_size]
      have wk:k=xs.length^3+1:=width_ok _
      have hpow:=Nat.pow_le_pow_left hlen 3
      simp only [CompileUnary.tally,List.length_replicate];omega
    rw [←measured.property] at h
    have up:=Nat.pow_le_pow_left size exponent
    have expansion : candidateBound.atN N = N + (4*N+N^3+6)^exponent := by
      simp only [candidateBound,FaceCost.P.atN,FaceCost.powP_at]
    rw [expansion]
    apply big.trans (h.trans (up.trans ?_))
    exact Nat.le_add_left _ _

attribute [local irreducible] candidateBound

abbrev Acc := Frac×List XY
def next (a : Acc) (p : XY) : Acc := (a.1,select.val (a.2,p,a.1)::a.2)

theorem prefixBounds (xs : List XY) (d : Frac) (N : ℕ) (hd:(enc d).length≤N)
    (length:xs.length≤N) (fields:∀ x∈xs,(enc x).length≤N) :
    let z:=xs.foldl next (d,[])
    z.1=d ∧ z.2.length=xs.length ∧ ∀ q∈z.2,(enc q).length≤candidateBound.atN N := by
  induction xs using List.reverseRecOn with
  | nil=>exact ⟨rfl,rfl,by simp⟩
  | append_singleton xs p ih=>
    have le : xs.length≤N:=by simp at length;omega
    obtain ⟨e,l,h⟩:=ih le (fun x hx=>fields x (by simp [hx]))
    have hp:=fields p (by simp)
    rw [List.foldl_append]
    change (xs.foldl next (d,[])).1=d ∧ _ ∧ _
    refine ⟨e,by simp [next,l],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|prev
    · apply selected_bound
      · exact l.trans_le le
      · exact hp
      · rwa [e]
    · exact h q prev

def budget : FaceCost.P :=
  .plus (.plus (.times (.k 4) .var) (.k 4))
    (.plus (.times (.times (.k 2) .var) (.plus (.times (.k 2) candidateBound) (.k 1))) .var)

theorem room (d : Frac) (pre rest : List XY) :
    let N:=(Fold.state enc enc ((d,[]) : Acc) (pre++rest)).length+(pre++rest).length
    (Fold.state enc enc (pre.foldl next (d,[])) rest).length≤budget.atN N := by
  intro N
  have size : N= 4*(enc d).length+3+ (pack enc pre).length+(pack enc rest).length+(pre++rest).length := by
    change (pairWord (pairWord (enc d) []) (pack enc (pre++rest))).length+_=_
    rw [pair_size,pair_size,pack_append,List.length_append]
    simp;omega
  have hd:(enc d).length≤N:=by omega
  have l:pre.length≤N:=by rw [List.length_append] at size;omega
  have hfields (x:XY) (h:x∈pre) : (enc x).length≤N:= by have :=in_pack enc x h;omega
  obtain ⟨eq,count,all⟩:=prefixBounds pre d N hd l hfields
  have packBound := pack_bound enc (pre.foldl next (d,[])).2 _ all
  rw [count] at packBound
  have upper:=Nat.mul_le_mul_right (2*candidateBound.atN N+1) l
  change (pairWord (pairWord (enc (pre.foldl next (d,[])).1) (pack enc (pre.foldl next (d,[])).2)) (pack enc rest)).length≤_
  rw [eq,pair_size,pair_size]
  change _ ≤ (4*N+4)+(2*N*(2*candidateBound.atN N+1)+N)
  rw [Nat.mul_assoc]
  omega

end MostLikelyDelaunay.CellPlaceBound
