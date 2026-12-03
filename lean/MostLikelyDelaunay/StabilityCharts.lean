-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityCompletion
import MostLikelyDelaunay.GeometryLabels

namespace MostLikelyDelaunay.StabilityCharts
open StabilityFaces StabilityBounds StabilityCompletion GeometryLabels
open IncirclePolynomial CompletionTheorem LocalFaces CellRealization

private noncomputable def determinant (q : Sites L) : List L → ℝ
  | [a,b,c,d] => test q a b c d
  | _ => 0

private theorem offLength (q : Sites L) (v : List L) (bad : v.length≠4) : determinant q v=0 := by
  unfold determinant;split
  · simp at bad
  · rfl

private theorem swapTest (q : Sites L) (u v : List L) (a b : L) :
    determinant q (u++a::b::v) = -determinant q (u++b::a::v) := by
  by_cases size : u.length+v.length=2
  · have bound : u.length≤2 := by omega
    interval_cases len : u.length
    · obtain rfl:=List.length_eq_zero_iff.mp len
      obtain ⟨c,d,rfl⟩:=List.length_eq_two.mp (by simpa using size : v.length=2)
      simp only [List.nil_append,determinant,test,incircle,orient];ring
    · obtain ⟨i,rfl⟩:=List.length_eq_one_iff.mp len
      obtain ⟨j,rfl⟩:=List.length_eq_one_iff.mp (by change 1+v.length=2 at size;omega : v.length=1)
      simp only [List.cons_append,List.nil_append,determinant,test,incircle,orient];ring
    · obtain ⟨i,j,rfl⟩:=List.length_eq_two.mp len
      obtain rfl:=List.length_eq_zero_iff.mp (by change 2+v.length=2 at size;omega : v.length=0)
      simp only [List.cons_append,List.nil_append,determinant,test,incircle,orient];ring
  · rw [offLength,offLength,neg_zero] <;> simp only [List.length_append,List.length_cons] <;> omega

private theorem permSigns (q r : Sites L) (u v : List L) (perm : u.Perm v) :
    ∀ w : List L, sameSign (determinant q (w++u)) (determinant r (w++u)) ↔
      sameSign (determinant q (w++v)) (determinant r (w++v)) := by
  induction perm with
  | nil => exact fun _ => Iff.rfl
  | cons i h ih => intro w;simpa only [List.append_assoc,List.singleton_append] using ih (w++[i])
  | swap a b s =>
    intro w
    rw [swapTest q w s b a,swapTest r w s b a];simp [sameSign,and_comm]
  | trans h k hi ki => exact fun w => (hi w).trans (ki w)

noncomputable def canonical (p : Sites L) (v : Fin 4 → L) := test p (v 0) (v 1) (v 2) (v 3)

theorem fixed {ps cs : List GridCurves.Point} (spec : Specification ps cs)
    {κ : Type*} (cell : κ→Cell)
    (cover : ∀ k∈cs.toFinset, ∃ i,CellRealization.centre (cell i).pos=k)
    (charts : ∀ i,Chart (output ps cs) (cell i)) (q r : Sites (Labels ps cs))
    (hq : Preserves (base ps cs) q) (hr : Preserves (base ps cs) r)
    (gq : NoCollinear q) (gr : NoCollinear r)
    (agree : ∀ i,sameSign (canonical q (charts i).vertex) (canonical r (charts i).vertex)) :
    labelledTriangles q Finset.univ=labelledTriangles r Finset.univ := by
  classical
  apply fixed_faces_on_cells spec q r hq hr gq gr
  intro k hk a b c j ab ac aj bc bj cj on
  obtain ⟨i,rfl⟩:=cover k hk
  let v:Fin 4 → Labels ps cs:=(charts i).vertex
  have contains (l) (hl : l∈({a,b,c,j} : Finset (Labels ps cs))) : ∃ t,v t=l := by
    by_contra! h
    have outside := (charts i).exterior l h
    have rad := on l hl
    have cast : ProtectedCells.distanceSq ((output ps cs).get l) (GridCurves.realPoint (CellRealization.centre (cell i).pos))=1 :=rad
    rw [FaceCatalogue.real_distance] at cast
    have rat : VoronoiSegment.sq ((output ps cs).get l) (CellRealization.centre (cell i).pos)=1 := by exact_mod_cast cast
    linarith
  let A : List (Labels ps cs) := [a,b,c,j]
  let D := List.ofFn v
  have sepA : A.Nodup := by simp [A,ab,ac,aj,bc,bj,cj]
  have sepD : D.Nodup := List.nodup_ofFn.mpr (charts i).distinct
  have sub : A.toFinset⊆D.toFinset := by
    intro l hl;obtain ⟨n,eq⟩:=contains l (by simpa [A] using hl)
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨n,eq⟩)
  have sizes : A.toFinset.card=D.toFinset.card := by
    rw [List.toFinset_card_of_nodup sepA,List.toFinset_card_of_nodup sepD];simp [A,D]
  have sets:=Finset.eq_of_subset_of_card_le sub sizes.ge
  have perm : A.Perm D := (List.perm_ext_iff_of_nodup sepA sepD).2 (fun l => by
    simpa only [List.mem_toFinset] using (show l∈A.toFinset ↔ l∈D.toFinset by rw [sets]))
  apply ((permSigns q r A D perm []).2 ?_)
  exact agree i

theorem witness {ps cs : List GridCurves.Point} (spec : Specification ps cs)
    {κ Ω : Type*} (cell : κ→Cell)
    (cover : ∀ k∈cs.toFinset, ∃ i,CellRealization.centre (cell i).pos=k)
    (charts : ∀ i,Chart (output ps cs) (cell i)) (pos : Ω → Sites (Labels ps cs)) (good : Ω→Prop)
    (hq : ∀ w, good w → Preserves (base ps cs) (pos w)) (gq : ∀ w,good w → NoCollinear (pos w))
    (agree : ∀ w z,good w → good z → ∀ i,sameSign (canonical (pos w) (charts i).vertex)
      (canonical (pos z) (charts i).vertex)) :
    ∃ W,∀ w,good w → labelledTriangles (pos w) Finset.univ=W := by
  classical
  by_cases h : ∃ w,good w
  · obtain ⟨z,hz⟩:=h
    exact ⟨_,fun w hw => fixed spec cell cover charts _ _ (hq w hw) (hq z hz) (gq w hw) (gq z hz) (agree w z hw hz)⟩
  · exact ⟨∅,fun w hw => (h ⟨w,hw⟩).elim⟩

end MostLikelyDelaunay.StabilityCharts
