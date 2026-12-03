-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingMarks

namespace MostLikelyDelaunay.VaryingRecords
open OrthogonalVisibility Probability GeometryLabels GeometryFieldCost
open GeometryRays GeometryFields VaryingMarks CellRealization GridCurves

theorem private_slot {D : Bars n m} (H : GridCellContactModel.Contacts D) (a b : Cells D)
    (i : Fin 4) : slot H a i=slot H b 3 → a=b ∧ i=3 :=by
  cases a <;> cases b <;> fin_cases i <;> simp [slot]

theorem private_in_blocks {D : Bars n m} (H : GridCellContactModel.Contacts D) {B I : Type*}
    (lab : B→Slots D→I) (inj : Function.Injective (fun p : Σ _ : B,Slots D => lab p.1 p.2))
    (a b : B × Cells D) (i : Fin 4) :
    lab a.1 (slot H a.2 i)=lab b.1 (slot H b.2 3) → a=b ∧ i=3 :=by
  rcases a with ⟨a,qa⟩
  rcases b with ⟨b,qb⟩
  intro equal
  have eqn : (⟨a,slot H qa i⟩ : Σ _ : B,Slots D)=⟨b,slot H qb 3⟩ :=inj equal
  have e:=congrArg Sigma.fst eqn
  change a=b at e
  subst b
  have slotEq:slot H qa i=slot H qb 3 :=by simpa using eqn
  obtain ⟨rfl,rfl⟩:=private_slot H _ _ _ slotEq
  exact ⟨rfl,rfl⟩

def marks {J : Type*} (items : List J) (cell : J→Cell) (θ : J→ℚ) : List Mark :=
  items.map (fun q=>(cell q,-θ q))

theorem correct {I J : Type*} [DecidableEq J] (items : List J) (cell : J→Cell)
    (θ : J→ℚ) (labels : J→Fin 4→I) (p : I→Point) (nd : Function.Injective p)
    (reads : ∀ j i,p (labels j i)=site (cell j) i)
    (privateD : ∀ q r i,labels q i=labels r 3 → q=r ∧ i=3) (j : J) (i : Fin 4) :
    shift (marks items cell θ) (p (labels j i))=
      if j∈items ∧ i=3 then (-θ j) • rayQ (cell j) 3 else 0 :=by
  split
  · rename_i on
    obtain ⟨inc,rfl⟩:=on
    apply actual _ _ _ _ (List.mem_map.mpr ⟨j,inc,rfl⟩) (reads ..).symm
    intro d g h eqn
    obtain ⟨k,_,same⟩:=List.mem_map.mp h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
    obtain ⟨eqj,_⟩:=privateD j k 3 (nd (eqn.symm.trans (reads k 3).symm))
    rw [eqj]
  · rename_i off
    rcases alternatives (marks items cell θ) (p (labels j i)) with e|⟨c,f,h,key,_⟩
    · exact e
    · obtain ⟨k,inc,same⟩:=List.mem_map.mp h
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
      obtain ⟨rfl,rfl⟩:=privateD j k i (nd (key.symm.trans (reads k 3).symm))
      exact False.elim (off ⟨inc,rfl⟩)

end MostLikelyDelaunay.VaryingRecords
