-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.FaceSites
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option maxHeartbeats 900000

namespace MostLikelyDelaunay.HullJitterOrder
open IncirclePolynomial Set

theorem witness (S : Finset Point) (hS : 3≤S.card) {x : Point} (hx : x∈convexHull ℝ (S:Set Point)) :
    ∃ a∈S,∃ b∈S,∃ c∈S,a≠b ∧ a≠c ∧ b≠c ∧ x∈convexHull ℝ ({a,b,c}:Set Point) := by
  classical
  let T:=Caratheodory.minCardFinsetOfMemConvexHull hx
  have subs : T⊆S := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have ad:=Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
  have lim := ad.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hT : T.card ≤ 3 := by simpa [T,Point,Module.finrank_prod] using lim
  obtain ⟨U,hTU,hUS,card⟩:=Finset.exists_subsuperset_card_eq subs hT hS
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp card
  refine ⟨a,hUS (by simp),b,hUS (by simp),c,hUS (by simp),ab,ac,bc,?_⟩
  have inside:=convexHull_mono (show (T:Set Point) ⊆ (↑({a,b,c}:Finset Point):Set Point) from hTU)
    (Caratheodory.mem_minCardFinsetOfMemConvexHull hx)
  simpa using inside

private theorem halfplane (a b : Point) : Convex ℝ {z|0≤orient a b z} :=by
  intro x hx y hy t u ht hu sum
  change 0≤orient a b (t • x+u • y)
  have e : orient a b (t • x+u • y)=t*orient a b x+u*orient a b y := by
    simp only [orient,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    linear_combination ((b.1-a.1)*a.2-(b.2-a.2)*a.1)*sum
  rw [e];exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hu hy)

private theorem left (a b c x : Point) (face : 0<orient a b c)
    (nonzero : orient a b x≠0) (inside : x∈convexHull ℝ ({a,b,c}:Set Point)) : 0<orient a b x := by
  refine lt_of_le_of_ne ?_ nonzero.symm
  apply convexHull_min (t:={z|0≤orient a b z}) _ (halfplane a b) inside
  rintro _ (rfl|rfl|rfl)
  · simp [orient]
  · simp [orient,mul_comm]
  · exact face.le

private theorem cycle (a b c : Point) : orient b c a=orient a b c := by unfold orient;ring

private theorem positive_triangle {I : Type*} (p q : I→Point) (a b c x : I)
    (turn : ∀ i j k,0<orient (p i) (p j) (p k) → 0<orient (q i) (q j) (q k))
    (face : 0<orient (p a) (p b) (p c)) (abx:orient (p a) (p b) (p x)≠0)
    (bcx:orient (p b) (p c) (p x)≠0) (cax:orient (p c) (p a) (p x)≠0)
    (inside : p x ∈ convexHull ℝ ({p a,p b,p c}:Set Point)) :
    q x ∈ convexHull ℝ ({q a,q b,q c}:Set Point) := by
  apply interior_subset (FaceSites.triangle_interior (convex_convexHull ℝ _) (q a) (q b) (q c)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) _)
  have rot (a b c : Point) : ({b,c,a}:Set Point)={a,b,c} :=by ext x;simp only [mem_insert_iff,mem_singleton_iff];tauto
  exact ⟨turn _ _ _ (left _ _ _ _ face abx inside),
    turn _ _ _ (left _ _ _ _ (by rwa [cycle (p a) (p b) (p c)]) bcx (by rwa [rot (p a) (p b) (p c)])),
    turn _ _ _ (left _ _ _ _ (by rwa [←cycle (p c) (p a) (p b)]) cax (by rwa [←rot (p c) (p a) (p b)]))⟩

private def remaining {I : Type*} (p : I→Point) (i : I) : Set Point :=
  range (fun j : {j : I // j≠i} => p j)

private theorem image_erase {I : Type*} [Fintype I] [DecidableEq I] (p : I→Point) (i : I)
    [DecidableEq Point] : (↑((Finset.univ.erase i).image p) : Set Point)=remaining p i := by
  ext z
  simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true,remaining,mem_range,Subtype.exists]
  tauto

private theorem transfer {I : Type*} [Fintype I] (p q : I→Point) (n : 4≤Fintype.card I)
    (ip : Function.Injective p)
    (gen : ∀ a b c,a≠b → a≠c → b≠c → orient (p a) (p b) (p c)≠0)
    (turn : ∀ a b c,0<orient (p a) (p b) (p c) → 0<orient (q a) (q b) (q c)) (i:I)
    (inside:p i ∈ convexHull ℝ (remaining p i)) : q i ∈ convexHull ℝ (remaining q i) := by
  classical
  let S := (Finset.univ.erase i).image p
  have card : 3≤S.card :=by simp [S,Finset.card_image_of_injective _ ip];omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,ins⟩:=witness S card (by rwa [image_erase p i])
  have pre (x : Point) (h : x∈S) : ∃ y:I, y≠i ∧ p y=x :=by
    obtain ⟨y,hy,eq⟩:=Finset.mem_image.mp (show x∈(Finset.univ.erase i).image p from h)
    exact ⟨y,(Finset.mem_erase.mp hy).1,eq⟩
  obtain ⟨a,ai,rfl⟩:=pre a ha
  obtain ⟨b,bi,rfl⟩:=pre b hb
  obtain ⟨c,ci,rfl⟩:=pre c hc
  have subset : ({q a,q b,q c}:Set Point)⊆remaining q i := by
    rintro _ (rfl|rfl|rfl)
    exacts [⟨⟨a,ai⟩,rfl⟩,⟨⟨b,bi⟩,rfl⟩,⟨⟨c,ci⟩,rfl⟩]
  apply convexHull_mono subset
  have nab : a≠b := fun e=> ab (congrArg p e)
  have nac : a≠c := fun e=> ac (congrArg p e)
  have nbc : b≠c := fun e=> bc (congrArg p e)
  rcases lt_or_gt_of_ne (gen a b c nab nac nbc) with neg|pos
  · have flip : 0<orient (p a) (p c) (p b) := by
      rw [show orient (p a) (p c) (p b) = -orient (p a) (p b) (p c) by unfold orient;ring]
      exact neg_pos.mpr neg
    have swap (a b c : Point) : ({a,c,b} : Set Point)={a,b,c} := by ext x;simp only [mem_insert_iff,mem_singleton_iff];tauto
    rw [←swap]
    exact positive_triangle p q a c b i turn flip (gen _ _ _ nac ai ci) (gen _ _ _ nbc.symm ci bi)
      (gen _ _ _ nab.symm bi ai) (by rwa [swap])
  · exact positive_triangle p q a b c i turn pos (gen _ _ _ nab ai bi) (gen _ _ _ nbc bi ci)
      (gen _ _ _ nac.symm ci ai) ins

theorem same_labels {I : Type*} [Fintype I] (p q : I→Point) (n : 4≤Fintype.card I)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (gp : ∀ a b c,a≠b → a≠c → b≠c → orient (p a) (p b) (p c)≠0)
    (gq : ∀ a b c,a≠b → a≠c → b≠c → orient (q a) (q b) (q c)≠0)
    (turn : ∀ a b c,0<orient (p a) (p b) (p c) ↔ 0<orient (q a) (q b) (q c)) (i:I) :
    (p i ∉ convexHull ℝ (range (fun j : {j:I // j≠i} => p j))) ↔
    (q i ∉ convexHull ℝ (range (fun j : {j:I // j≠i} => q j))) :=
  not_congr ⟨transfer p q n ip gp (fun a b c=>(turn a b c).mp) i,
    transfer q p n iq gq (fun a b c=>(turn a b c).mpr) i⟩

end MostLikelyDelaunay.HullJitterOrder
