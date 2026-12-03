-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityGuards
import MostLikelyDelaunay.StabilityPrecision

namespace MostLikelyDelaunay.StabilityCompletion
open StabilityFaces StabilityBounds IncirclePolynomial LocalCircumdisk
open CompletionTheorem LocalFaces

abbrev Labels (ps cs : List GridCurves.Point) := Fin (output ps cs).length
abbrev base (ps cs : List GridCurves.Point) : Sites (Labels ps cs) :=
  GridCurves.realPoint ∘ (output ps cs).get

theorem opposed {ps cs : List GridCurves.Point} (spec : Specification ps cs) : Opposed (base ps cs) := by
  let xs := output ps cs
  let p := base ps cs
  have ran : Set.range p=GridCurves.realPoint '' (xs.toFinset : Set GridCurves.Point) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨xs.get i,List.mem_toFinset.mpr (xs.get_mem i),rfl⟩
    · rintro ⟨w,hw,rfl⟩;obtain ⟨i,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hw)
      exact ⟨i,rfl⟩
  have injective : Function.Injective p := by
    intro i j e
    apply (List.Nodup.get_inj_iff spec.1).mp
    apply Prod.ext
    · have eq : (((xs.get i).1:ℚ):ℝ)=((xs.get j).1:ℝ) := congrArg Prod.fst e
      exact_mod_cast eq
    · have eq : (((xs.get i).2:ℚ):ℝ)=((xs.get j).2:ℝ) := congrArg Prod.snd e
      exact_mod_cast eq
  let g:=GuardedCompletion.guards ps cs
  have ori : orient (GridCurves.realPoint g.left) (GridCurves.realPoint g.right) (GridCurves.realPoint g.top)≠0 := by
    rw [GridCurves.orient_real];exact_mod_cast spec.2.2.1.ne'
  apply StabilityGuards.opposed_of_triangular p injective ori
  intro i ng
  rw [ran]
  change p i∈interior (FaceSites.face xs.toFinset)
  rw [spec.2.2.2.1]
  exact spec.2.2.2.2.1 _ (List.mem_toFinset.mpr (xs.get_mem i)) ng

private theorem repeated (p : Sites L) {a b c j : L} (rep : j=a ∨ j=b ∨ j=c) : test p a b c j=0 := by
  rcases rep with rfl|rfl|rfl <;> unfold test incircle orient <;> ring

theorem fixed_faces_on_cells {ps cs : List GridCurves.Point} (spec : Specification ps cs)
    (q r : Sites (Labels ps cs)) (hq : Preserves (base ps cs) q) (hr : Preserves (base ps cs) r)
    (gq : NoCollinear q) (gr : NoCollinear r)
    (cells : ∀ k∈cs.toFinset, ∀ a b c j : Labels ps cs,
      a≠b → a≠c → a≠j → b≠c → b≠j → c≠j →
      (∀ i∈({a,b,c,j} : Finset (Labels ps cs)), sqdist (base ps cs i) (GridCurves.realPoint k)=1) →
      sameSign (test q a b c j) (test r a b c j)) :
    labelledTriangles q Finset.univ=labelledTriangles r Finset.univ := by
  classical
  let p:=base ps cs
  let xs:=output ps cs
  apply fixed_faces p q r (opposed spec) hq hr gq gr
  intro a b c j ab ac bc nz empty zero
  by_cases rep : j=a ∨ j=b ∨ j=c
  · rw [repeated q rep,repeated r rep]
    exact ⟨Iff.rfl,Iff.rfl⟩
  push Not at rep
  obtain ⟨ja,jb,jc⟩:=rep
  let o:=center (p a) (p b) (p c)
  let rad:=sqdist (p a) o
  have mem (i : Labels ps cs) : xs.get i∈xs.toFinset := List.mem_toFinset.mpr (xs.get_mem i)
  obtain ⟨be,ce⟩:=center_equidistant _ _ _ nz
  have je : sqdist (p j) o=rad := by
    have h:=circle_power (p a) (p b) (p c) (p j) o rfl be ce
    change incircle (p a) (p b) (p c) (p j)=0 at zero
    rw [zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left nz)).symm
  have on (i) (memI : i∈({a,b,c,j} : Finset _)) : sqdist (p i) o=rad := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at memI
    rcases memI with rfl|rfl|rfl|rfl
    exacts [rfl,be,ce,je]
  have disk : ProtectedCells.EmptyDisk xs.toFinset o rad := by
    intro w hw
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hw)
    exact (outside_iff (p a) (p b) (p c) (p i) (mul_self_pos.mpr nz)).2 (empty i)
  have many : 4≤(FaceBoxes.sites xs.toFinset (o,rad)).card := by
    let s : Finset (Labels ps cs) := {a,b,c,j}
    have size : s.card=4 := by simp [s,ab,ac,bc,ja.symm,jb.symm,jc.symm]
    have inj : Function.Injective xs.get := fun i j h => (List.Nodup.get_inj_iff spec.1).mp h
    have sub : s.image xs.get⊆FaceBoxes.sites xs.toFinset (o,rad) := by
      intro w hw;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨mem i,on i hi⟩
    simpa only [Finset.card_image_of_injective _ inj,size] using Finset.card_le_card sub
  obtain ⟨existsK,unit⟩:=(spec.2.2.2.2.2.2.1 o rad).1 ⟨disk,many⟩
  obtain ⟨k,hk,eq⟩:=Finset.mem_image.mp existsK
  apply cells k hk a b c j ab ac ja.symm bc jb.symm jc.symm
  intro i hi;rw [eq];exact (on i hi).trans unit

end MostLikelyDelaunay.StabilityCompletion
