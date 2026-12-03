-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.FaceCostLists
import MostLikelyDelaunay.FaceCostRational

namespace MostLikelyDelaunay.FaceCost
open GridCurves RationalClearance RationalClearanceBits
open Code

variable {α β : Type} [Width α] [Width β]

def thenPair (p : Code α β) {γ : Type} [Width γ] (body : Code (α × β) γ) :=
  compose body (pair idC p)

def consC (a : Code α β) (as : Code α (List β)) := compose appendC (pair (singletonC a) as)
def concatC : Code (List (List α)) (List α) :=
  ⟨List.flatten,fun xs => 2*width xs,.times (.k 3) .var,fun xs => by
    have h (ss : List (List α)) : width ss.flatten ≤ width ss := by
      induction ss with
      | nil => exact Nat.le_refl 1
      | cons s ss ih =>
        rw [List.flatten_cons]; have := appendWidth s ss.flatten
        change _ ≤ width s+1+width ss; omega
    have := h xs; change _ ≤ 3*width xs; omega⟩

def pointsQ (p : Code α Point) : Code α (List ℚ) :=
  consC (left p) (singletonC (right p))

theorem maxHeightBound (xs : List ℚ) (B : ℕ) (h : ∀ x∈xs, bounded x B) :
    maxHeight xs ≤ 2^B := by
  induction xs with
  | nil => exact Nat.one_le_pow _ _ (by decide)
  | cons x xs ih => exact max_le (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

def maxHeightC : Code (List ℚ) ℚ where
  val xs := (maxHeight xs : ℚ)
  cost xs := 4*(xs.length+1)*arithP.atN (width xs)
  cap := .plus (.plus .var (.k 1)) (.times (.times (.k 4) (.plus .var (.k 1))) arithP)
  valid xs := by
    have h := maxHeightBound xs (width xs) (fun x hx => (ratBound x).trans
      (Nat.pow_le_pow_right (by decide) (width_le_of_mem hx)))
    have H : bounded ((maxHeight xs:ℕ):ℚ) (width xs) := by
      simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff] using
        And.intro h (Nat.one_le_pow (width xs) 2 (by decide))
    exact Nat.add_le_add (widthBound H) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (Nat.add_le_add_right (length_le_width xs) 1)))

def radiusC (qs : Code α (List ℚ)) : Code α ℚ :=
  let h := compose maxHeightC qs
  let h2 := mul h h
  let h4 := mul h2 h2
  let h8 := mul h4 h4
  divQ (constC 1) (mul (constC 16) (mul h8 h2))

theorem radiusC_val (qs : Code α (List ℚ)) (x : α) :
    (radiusC qs).val x = radius (maxHeight (qs.val x)) := by
  let h : ℚ := maxHeight (qs.val x)
  change 1/(16*((h*h*(h*h)*(h*h*(h*h)))*(h*h))) = 1/(16*h^10)
  ring

def sideData (a b c : Code α Point) : Code α (List ℚ) :=
  let edge (u v : Code α Point) := compose appendC (pair (pointsQ u) (pointsQ v))
  compose appendC (pair (edge a b) (compose appendC (pair (edge b c) (edge c a))))

def sideR (p a b c : Code α Point) : Code α ℚ :=
  radiusC (compose appendC (pair (pointsQ p) (sideData a b c)))

theorem sideR_val (p a b c : Code α Point) (x : α) :
    (sideR p a b c).val x = (makeBox (p.val x) (FaceHub.sides (a.val x) (b.val x) (c.val x))).radius := by
  apply radiusC_val

def diskData (cs : Code α (List Point)) : Code α (List ℚ) :=
  compose concatC (mapWith cs (consC (left sndC) (consC (right sndC) (singletonC (constC 1)))))

def diskR (p : Code α Point) (cs : Code α (List Point)) : Code α ℚ :=
  radiusC (compose appendC (pair (pointsQ p) (diskData cs)))

theorem diskR_val (p : Code α Point) (cs : Code α (List Point)) (x : α) :
    (diskR p cs).val x = (makeBox (p.val x) (FaceRay.guards (cs.val x))).radius := by
  unfold diskR; rw [radiusC_val]
  change radius (maxHeight ((p.val x).1 :: (p.val x).2 :: ((cs.val x).map (fun c => [c.1,c.2,1])).flatten)) =
    radius (maxHeight ((p.val x).1 :: (p.val x).2 :: (((cs.val x).map _).flatMap data)))
  simp [List.flatMap_def,Function.comp_def,data]

def orientC (a b c : Code α Point) : Code α ℚ :=
  sub (mul (sub (left b) (left a)) (sub (right c) (right a)))
      (mul (sub (right b) (right a)) (sub (left c) (left a)))

def sqC (x c : Code α Point) : Code α ℚ :=
  let dx := sub (left x) (left c)
  let dy := sub (right x) (right c)
  add (mul dx dx) (mul dy dy)

theorem sqC_val (x c : Code α Point) (e : α) :
    (sqC x c).val e = VoronoiSegment.sq (x.val e) (c.val e) := by
  simp only [VoronoiSegment.sq,pow_two]; rfl

def gapC (c d x : Code α Point) := sub (sqC x d) (sqC x c)
theorem gapC_val (c d x : Code α Point) (e : α) :
    (gapC c d x).val e = VoronoiSegment.gap (c.val e) (d.val e) (x.val e) := by
  change (sqC x d).val e - (sqC x c).val e = _
  rw [sqC_val,sqC_val]; rfl

def crossingC (c d h v : Code α Point) :=
  divQ (gapC c d h) (sub (gapC c d h) (gapC c d v))
theorem crossingC_val (c d h v : Code α Point) (e : α) :
    (crossingC c d h v).val e = VoronoiSegment.crossing (c.val e) (d.val e) (h.val e) (v.val e) := by
  change (gapC c d h).val e / ((gapC c d h).val e - (gapC c d v).val e) = _
  rw [gapC_val,gapC_val]; rfl

def midC (a b : Code α Point) := pair
  (divQ (add (left a) (left b)) (constC 2)) (divQ (add (right a) (right b)) (constC 2))
def centroidC (a b c : Code α Point) := pair
  (divQ (add (add (left a) (left b)) (left c)) (constC 3))
  (divQ (add (add (right a) (right b)) (right c)) (constC 3))

def allPairs (xs : Code α (List β)) {γ : Type} [Width γ] (ys : Code α (List γ)) :=
  compose cartC (pair xs ys)
def anchorsC (vs cs : Code α (List Point)) : Code α (List Point) :=
  compose appendC (pair vs (mapWith (allPairs cs cs) (midC (left sndC) (right sndC))))

theorem anchorsC_val (vs cs : Code α (List Point)) (e : α) :
    ((anchorsC vs cs).val e).toFinset = FaceHub.anchors (vs.val e).toFinset (cs.val e).toFinset := by
  ext a
  change a∈((vs.val e) ++ (((cs.val e).flatMap (fun b => (cs.val e).map (fun c => (b,c)))).map
    (fun p => VoronoiSegment.mid p.1 p.2))).toFinset ↔ _
  simp [FaceHub.anchors,Finset.mem_image,Prod.exists]

def triangleC (vs : Code α (List Point)) : Code α (Option (Point × Point × Point)) :=
  findWith (allPairs vs (allPairs vs vs)) (ltQ (constC 0) (orientC (left sndC) (left (right sndC)) (right (right sndC))))

theorem triangleC_val (vs : Code α (List Point)) (x : α) :
    (triangleC vs).val x = FaceSeed.triangle? (vs.val x) := by
  unfold triangleC
  rw [findWith_val]
  change ((vs.val x).flatMap (fun a => ((vs.val x).flatMap (fun b => (vs.val x).map (fun c => (b,c)))).map
     (fun bc => (a,bc)))).find? _ = _
  simp [FaceSeed.triangle?,FaceSeed.triples,List.map_flatMap,List.map_map,Function.comp_def,orientC,
    Code.ltQ,Code.compareOp,Code.sub,Code.mul,Code.subOp,Code.mulOp,Code.primitive,Code.compose,
    Code.pair,Code.constC,Code.left,Code.right,Code.sndC,Code.fstC,GridCurves.orient]

end MostLikelyDelaunay.FaceCost
