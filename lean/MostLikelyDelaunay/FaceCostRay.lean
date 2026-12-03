-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCostGeometry

namespace MostLikelyDelaunay.FaceCost
open GridCurves RationalClearance RationalClearanceBits VoronoiSegment
open Code

variable {α : Type} [Width α]

def minList : List ℚ → ℚ
  | [] => 1
  | q :: qs => min q (minList qs)

theorem minList_mem (xs : List ℚ) : minList xs ∈ (1:ℚ)::xs := by
  induction xs with
  | nil => simp [minList]
  | cons x xs ih =>
    rcases min_choice x (minList xs) with h|h
    · simp [minList,h]
    · change min x (minList xs) ∈ 1::x::xs
      rw [h]; rcases List.mem_cons.mp ih with e|e
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem minList_le (xs : List ℚ) {q : ℚ} (hq : q ∈ (1:ℚ)::xs) : minList xs ≤ q := by
  induction xs with
  | nil => obtain rfl := List.mem_singleton.mp hq; rfl
  | cons x xs ih =>
    rcases List.mem_cons.mp hq with h|h
    · exact (min_le_right ..).trans (ih (List.mem_cons.mpr (Or.inl h)))
    · rcases List.mem_cons.mp h with rfl|h
      · exact min_le_left ..
      · exact (min_le_right ..).trans (ih (List.mem_cons_of_mem _ h))

def minListC : Code (List ℚ) ℚ where
  val := minList
  cost xs := (xs.length+1)*arithP.atN (width xs+1)
  cap := .plus (.plus .var (.k 1)) (.times (.plus .var (.k 1)) (.comp arithP (.plus .var (.k 1))))
  valid xs := by
    have mem := List.mem_cons.mp (minList_mem xs)
    have h : width (minList xs) ≤ width xs+1 := by
      rcases mem with eq|hm
      · rw [eq]; change 1 ≤ _; omega
      · have := width_le_of_mem hm; omega
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.add_le_add_right (length_le_width xs) 1))

def firstC (cs : Code α (List Point)) (c h v : Code α Point) : Code α ℚ :=
  let c' := compose c fstC
  let h' := compose h fstC
  let v' := compose v fstC
  let d := sndC
  compose minListC (mapWith cs (ifC (ltQ (gapC c' d v') (constC 0)) (crossingC c' d h' v') (constC 1)))

theorem min_exit (cs : List Point) (c h v : Point) :
    minList (cs.map (fun d => if gap c d v < 0 then crossing c d h v else 1)) = first cs.toFinset c h v := by
  let xs := cs.map (fun d => if gap c d v < 0 then crossing c d h v else 1)
  have mem (q : ℚ) : q ∈ (1:ℚ)::xs ↔ q ∈ times cs.toFinset c h v := by
    constructor
    · intro hq
      rcases List.mem_cons.mp hq with rfl|hm
      · exact Finset.mem_insert_self ..
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      split_ifs with neg
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd,neg⟩))
      · exact Finset.mem_insert_self ..
    · intro hm
      rcases Finset.mem_insert.mp hm with eq|hm
      · exact List.mem_cons.mpr (Or.inl eq)
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hm,neg⟩ := Finset.mem_filter.mp hd
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,List.mem_toFinset.mp hm,by simp [neg]⟩)
  exact le_antisymm (minList_le xs ((mem _).mpr (Finset.min'_mem ..)))
    (Finset.min'_le _ _ ((mem _).mp (minList_mem xs)))

theorem firstC_val (cs : Code α (List Point)) (c h v : Code α Point) (e : α) :
    (firstC cs c h v).val e = first (cs.val e).toFinset (c.val e) (h.val e) (v.val e) := by
  unfold firstC
  change minList ((cs.val e).map (fun d => if decide ((gapC _ _ _).val (e,d) < 0) then
    (crossingC _ _ _ _).val (e,d) else 1)) = _
  simp only [gapC_val,crossingC_val,decide_eq_true_eq]
  exact min_exit (cs.val e) (c.val e) (h.val e) (v.val e)

def stepC (cs : Code α (List Point)) (h v : Code α Point) :=
  let diff := add (absQ (sub (left v) (left h))) (absQ (sub (right v) (right h)))
  minQ (constC (1/2)) (divQ (diskR v cs) (mul (constC 2) (add diff (constC 1))))

theorem stepC_val (cs : Code α (List Point)) (h v : Code α Point) (e : α) :
    (stepC cs h v).val e = FaceRay.step (cs.val e) (h.val e) (v.val e) := by
  change min _ ((diskR v cs).val e / _) = _
  rw [diskR_val]; rfl

def timeC (cs : Code α (List Point)) (c h v : Code α Point) :=
  thenPair (firstC cs c h v) (ifC (ltQ sndC (constC 1)) sndC (sub (constC 1)
    (stepC (compose cs fstC) (compose h fstC) (compose v fstC))))

theorem timeC_val (cs : Code α (List Point)) (c h v : Code α Point) (e : α) :
    (timeC cs c h v).val e = FaceRay.time (cs.val e) (c.val e) (h.val e) (v.val e) := by
  change (if decide ((firstC cs c h v).val e < 1) then (firstC cs c h v).val e else
    1-(stepC _ _ _).val (e,(firstC cs c h v).val e)) = _
  simp only [firstC_val,stepC_val,decide_eq_true_eq]; rfl

def acceptC (cs : Code α (List Point)) (h c v : Code α Point) : Code α Bool :=
  boolAnd (compose allC (mapWith cs (leQ (constC 0) (gapC (compose c fstC) sndC (compose h fstC)))))
    (ltQ (constC 1) (sqC v c))

theorem acceptC_val (cs : Code α (List Point)) (h c v : Code α Point) (e : α) :
    (acceptC cs h c v).val e = FaceWitness.accept (cs.val e) (h.val e) (c.val e,v.val e) := by
  apply Bool.eq_iff_iff.mpr
  change (((cs.val e).map (fun d => decide (0≤(gapC _ _ _).val (e,d)))).all id &&
    decide (1<(sqC v c).val e)) = true ↔ _
  simp [gapC_val,sqC_val,FaceWitness.accept,Code.compose,Code.sndC,Code.fstC]

def findPairC (cs vs : Code α (List Point)) (h : Code α Point) :=
  findWith (allPairs cs vs) (acceptC (compose cs fstC) (compose h fstC) (left sndC) (right sndC))

theorem findPairC_val (cs vs : Code α (List Point)) (h : Code α Point) (e : α) :
    (findPairC cs vs h).val e = (FaceWitness.pairs (cs.val e) (vs.val e)).find? (FaceWitness.accept (cs.val e) (h.val e)) := by
  unfold findPairC; rw [findWith_val]
  have h' : ∀ z : Point × Point, (acceptC (compose cs fstC) (compose h fstC) (left sndC) (right sndC)).val (e,z) =
      FaceWitness.accept (cs.val e) (h.val e) z := fun _ => acceptC_val ..
  simp only [h']; rfl

end MostLikelyDelaunay.FaceCost
