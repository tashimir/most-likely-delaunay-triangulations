-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskRootBits
import MostLikelyDelaunay.GridDiskLookupBits

namespace MostLikelyDelaunay.GridDiskPositionsBits
open BitArithmeticWords GridEdgeListProducer GridDiskPacked GridComponentSeparation
open GridCollarScanBits GridDiskPackingBits GridDiskLookupBits PlaneEmbeddingForest

def bits (n : ℕ) := 15*n+5

def localAction (es : List (Port n)) (v : Fin n) : Option Table := do
  let rs ← rotation es v
  component n rs

theorem row_info (es : List (Port n)) (v : Fin n) (c : Table) (ok : localAction es v=some c) :
    c.length≤7*n ∧ (∀ a∈c,a.1≤n) ∧ ∀ a∈c,a.2.1<maxLocal n := by
  cases hr : rotation es v with
  | none => simp [localAction,hr] at ok
  | some rs =>
    have hc : component n rs=some c := by simpa [localAction,hr] using ok
    refine ⟨?_,?_,fun a ha => (component_bound es v hr hc ha).1⟩ <;>
      unfold component at hc <;>
      cases hd : (arcRows rs).head? with
      | none => simp [hd] at hc
      | some d =>
        rw [hd] at hc
        let z := collar n rs d
        change ((GridContourPeeling.peel d.1 d.2 z.2.1 z.1.length z.1 [d.1,z.2.2,d.2]).bind
          fun out => some (fromRemovals n d z.1 out.steps))=some c at hc
        cases h : GridContourPeeling.peel d.1 d.2 z.2.1 z.1.length z.1 [d.1,z.2.2,d.2] with
        | none => simp [h] at hc
        | some out =>
          rw [h] at hc; cases Option.some.inj hc
          first
          | exact (List.length_filter_le ..).trans ((List.length_zip .. ▸ min_le_left ..).trans
              (collar_size n rs d (rotation_size es v hr).1 (rotation_size es v hr).2))
          | exact fun a ha => Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp ha).2)

def run (es : List (Port n)) (act : Fin n → Meter (Option Table)) : Meter (Option (List Coord)) :=
  let root := GridDiskRootBits.run es
  let w := bits n
  let many := collect ((7*n+1)*slot w) act root.val
  match many.val with
  | none => ⟨none,root.cost+many.cost+1⟩
  | some cs =>
    let packed := pack w cs 0
    let points := collect (slot w) (fun v : Fin n => lookup w v.val packed.val) (List.finRange n)
    ⟨points.val,root.cost+many.cost+packed.cost+points.cost+(n+1)*(n+3)+1⟩

def budget (n m C : ℕ) :=
  let w := bits n
  100*(n+m+2)^3+
    (n+1)*(C+(7*n+1)*slot w+1)+
    (n+1)*((7*n+2)*(4*slot w))+
    (n+1)*((n*(7*n)+1)*(5*n+5+slot w)+slot w+1)+(n+1)*(n+3)+1

theorem correct (es : List (Port n)) (act : Fin n→Meter (Option Table)) (C : ℕ)
    (each : ∀ v∈roots es,(act v).val=localAction es v ∧ (act v).cost≤C) :
    (run es act).val=positions es ∧ (run es act).cost≤budget n es.length C := by
  let w := bits n
  have ⟨rval,rcost⟩ := GridDiskRootBits.roots_value es
  have rlen : (roots es).length≤n := by
    simpa only [roots,List.length_finRange] using
      List.length_filter_le (fun v : Fin n => decide (key es v=v)) (List.finRange n)
  obtain ⟨many,cost⟩ := collect_spec ((7*n+1)*slot w) C act (localAction es) (roots es) each
  have cost' := cost.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ rlen))
  simp only [Nat.succ_eq_add_one] at cost'
  dsimp only [run]
  rw [rval]
  rw [many]
  change _=((roots es).mapM (localAction es)).bind (fun cs =>
    (List.finRange n).mapM (fun v => (combine cs 0).lookup v.val)) ∧ _
  cases h : (roots es).mapM (localAction es) with
  | none =>
    dsimp only [Option.bind_none]
    exact ⟨rfl,by dsimp only [budget,w] at *; omega⟩
  | some cs =>
    obtain ⟨length,source⟩ := collect_entries _ _ h
    have num : cs.length≤n := length.trans_le rlen
    have info (c) (hc : c∈cs) : c.length≤7*n ∧ (∀ a∈c,a.1≤n) ∧ ∀ a∈c,a.2.1<maxLocal n := by
      obtain ⟨v,_,hit⟩ := source c hc
      exact row_info es v c hit
    have sm := fun c hc => (info c hc).2.2
    have space : 0+cs.length*maxLocal n<2^w := by
      have hpow : cs.length<2^(n+2) := num.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have prod := Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by decide : 0<2) : 0<2^(14*n+3))
      unfold maxLocal; dsimp [w,bits]; rw [←pow_add] at prod
      simpa only [Nat.zero_add,show n+2+(14*n+3)=15*n+5 by omega] using prod
    have pval := pack_exact w (maxLocal n) (Nat.pow_pos (by decide)) cs 0 sm space
    have pcost := (pack_cost w (7*n) cs 0 (fun c hc => (info c hc).1)).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ num))
    have plen := (packed_length (7*n) cs 0 (fun c hc => (info c hc).1)).trans (Nat.mul_le_mul_right _ num)
    have keys := key_of_combine cs n 0 (fun c hc => (info c hc).2.1)
    have pair := collect_spec (slot w) ((n*(7*n)+1)*(5*n+5+slot w))
      (fun v : Fin n => lookup w v.val (combine cs 0)) (fun v => (combine cs 0).lookup v.val)
      (List.finRange n) (fun v _ => by
        obtain ⟨e,b⟩ := lookup_spec w n v.val (combine cs 0) v.isLt.le keys
        exact ⟨e,b.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ plen))⟩)
    simp only [List.length_finRange] at pair
    dsimp only [w] at pval
    simp only [Nat.succ_eq_add_one] at pcost
    simp only [Option.bind_some,pval]
    exact ⟨pair.1,by dsimp only [budget,w] at *;omega⟩

end MostLikelyDelaunay.GridDiskPositionsBits
