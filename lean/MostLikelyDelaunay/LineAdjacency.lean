-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineProposition
import Mathlib.Order.Fin.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

namespace MostLikelyDelaunay.LineAdjacency

open LineDensity LinePath MeasureTheory

def between (a b c : ℝ) := (a<c ∧ c<b) ∨ (b<c ∧ c<a)
def edge {n} (x : Vector n) (i j : Fin n) :=
  x i≠x j ∧ ∀ k, ¬between (x i) (x j) (x k)
def consecutive {n} (i j : Fin n) := i.val+1=j.val ∨ j.val+1=i.val

private theorem ball_between (a b c : ℝ) :
    |c-(a+b)/2| < |a-b|/2 ↔ between a b c := by
  rcases le_total a b with ab|ba
  · rw [abs_of_nonpos (sub_nonpos.mpr ab),abs_lt]
    unfold between; constructor
    · rintro ⟨l,r⟩; exact Or.inl ⟨by linarith,by linarith⟩
    · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ba),abs_lt]
    unfold between; constructor
    · rintro ⟨l,r⟩; exact Or.inr ⟨by linarith,by linarith⟩
    · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith

theorem empty_ball {n} (x : Vector n) (i j : Fin n) : edge x i j ↔
    x i≠x j ∧ ∃ o r : ℝ, 0<r ∧ |x i-o|=r ∧ |x j-o|=r ∧ ∀ k, r≤|x k-o| := by
  have endpoint (a b : ℝ) : |a-(a+b)/2|=|a-b|/2 := by
    rw [show a-(a+b)/2=(a-b)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · rintro ⟨ne,no⟩
    refine ⟨ne,(x i+x j)/2,|x i-x j|/2,by exact div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (by norm_num),
      endpoint _ _,?_,fun k=>le_of_not_gt (fun h=>no k ((ball_between (x i) (x j) (x k)).mp h))⟩
    rw [add_comm,endpoint,abs_sub_comm]
  · rintro ⟨ne,o,r,_,hi,hj,empty⟩
    have mul : (x i-x j)*(x i+x j-2*o)=0 := by
      have eq : (x i-o)^2=(x j-o)^2 := by rw [←sq_abs,hi,←sq_abs (x j-o),hj]
      nlinarith
    have center : o=(x i+x j)/2 := by
      have := (mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr ne)
      linarith
    subst o
    rw [endpoint] at hi
    refine ⟨ne,fun k h=>?_⟩
    have less := (ball_between (x i) (x j) (x k)).mpr h
    exact (not_lt_of_ge (empty k)) (hi ▸ less)

theorem reflection {n} (x : Vector n) (i j : Fin n) :
    edge (fun k=> -x k) i j ↔ edge x i j := by
  simp only [edge,between,ne_eq,neg_inj,neg_lt_neg_iff]
  constructor <;> rintro ⟨ne,ex⟩ <;> exact ⟨ne,fun k h=>ex k (by tauto)⟩

theorem order_edges {n} {x : Vector n} (mono : StrictMono x) (i j : Fin n) :
    edge x i j ↔ consecutive i j := by
  simp only [edge,between,mono.injective.ne_iff,mono.lt_iff_lt]
  change (i≠j ∧ ∀ k : Fin n, ¬((i<k ∧ k<j) ∨ (j<k ∧ k< i))) ↔ _
  constructor
  · rintro ⟨ne,h⟩
    rcases lt_or_gt_of_ne ne with ij|ji
    · left
      by_contra e
      let k : Fin n := ⟨i.val+1, by omega⟩
      exact h k (Or.inl ⟨by change i.val < i.val+1; omega,by change i.val+1<j.val; omega⟩)
    · right
      by_contra e
      let k : Fin n := ⟨j.val+1,by omega⟩
      exact h k (Or.inr ⟨by change j.val<j.val+1; omega,by change j.val+1< i.val; omega⟩)
  · intro h
    constructor
    · intro eq; subst j; unfold consecutive at h; omega
    · intro k hk; unfold consecutive at h; omega

private theorem next {n} {x : Vector n} {i j k : Fin n} (first : edge x i j) (second : edge x j k)
    (apart : x i ≠ x k) (inc : x i<x j) : x j<x k := by
  by_contra! bad
  have less := lt_of_le_of_ne bad second.1.symm
  rcases lt_or_gt_of_ne apart with ik|ki
  · exact first.2 k (Or.inl ⟨ik,less⟩)
  · exact second.2 i (Or.inr ⟨ki,inc⟩)

private theorem increasing {n} (hn : 2≤n) (x : Vector n) (inj : Function.Injective x)
    (seg : ∀ i j, consecutive i j → edge x i j)
    (start : x ⟨0,by omega⟩<x ⟨1,by omega⟩) : StrictMono x := by
  have step : ∀ k : ℕ, ∀ h : k+1<n, x ⟨k,by omega⟩<x ⟨k+1,h⟩ := by
    intro k; induction k with
    | zero => exact fun _=>start
    | succ k ih =>
      intro bound
      let u : Fin n := ⟨k,by omega⟩
      let v : Fin n := ⟨k+1,by omega⟩
      let w : Fin n := ⟨k+1+1,bound⟩
      exact next (seg u v (.inl rfl)) (seg v w (.inl rfl))
        (inj.ne (by intro h; have h':=congrArg Fin.val h; dsimp [u,w] at h'; omega)) (ih (by omega))
  cases n with
  | zero => omega
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun i=>step i i.succ.isLt)

theorem orientations {n} (hn : 2≤n) (x : Vector n) (inj : Function.Injective x)
    (seg : ∀ i j, consecutive i j → edge x i j) :
    StrictMono x ∨ StrictAnti x := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : x i≠x j := inj.ne (by intro e; have h:=congrArg Fin.val e; change (0:ℕ)=1 at h; omega)
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inl (increasing hn x inj seg h)
  · have inc := increasing hn (fun k=> -x k) (fun a b h=>inj (neg_inj.mp h))
      (fun i j h=>(reflection x i j).mpr (seg i j h)) (neg_lt_neg h)
    exact Or.inr fun _ _ lt=>neg_lt_neg_iff.mp (inc lt)

def geometricEvent {n} (π : Equiv.Perm (Fin n)) : Set (Vector n) :=
  {x | Function.Injective x ∧ ∀ i j, edge x (π i) (π j) ↔ consecutive i j}

theorem reindexed_edge {n} (x : Vector n) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    edge (x ∘ π) i j ↔ edge x (π i) (π j) := by
  unfold edge; refine and_congr_right fun _=>?_
  constructor
  · intro h k; obtain ⟨u,rfl⟩ := π.surjective k; exact h u
  · intro h k; exact h (π k)

theorem geometric_event {n} (hn : 2≤n) (π : Equiv.Perm (Fin n)) :
    geometricEvent π=event π := by
  ext x
  have rev : StrictMono (x ∘ reverse π) ↔ StrictAnti (x ∘ π) := by
    constructor
    · intro h i j hij
      have bound := h (Fin.rev_lt_rev.mpr hij)
      simpa [reverse,Function.comp_def] using bound
    · intro h i j hij
      exact h (Fin.rev_lt_rev.mpr hij)
  change (Function.Injective x ∧ ∀ i j, edge x (π i) (π j) ↔ consecutive i j) ↔
    StrictMono (x ∘ π) ∨ StrictMono (x ∘ reverse π)
  rw [rev]
  constructor
  · rintro ⟨inj,adj⟩
    exact orientations hn _ (inj.comp π.injective) (fun i j h=>(reindexed_edge x π i j).mpr ((adj i j).mpr h))
  · intro cases
    have inj' : Function.Injective (x ∘ π) := cases.elim StrictMono.injective StrictAnti.injective
    refine ⟨fun a b e=>by
      obtain ⟨a,rfl⟩ := π.surjective a; obtain ⟨b,rfl⟩ := π.surjective b
      exact congrArg π (inj' e),?_⟩
    intro i j
    rw [←reindexed_edge]
    rcases cases with h|h
    · exact order_edges h i j
    · have neg : StrictMono (fun k=> -(x ∘ π) k) := fun _ _ lt=>neg_lt_neg (h lt)
      exact (reflection (x ∘ π) i j).symm.trans (order_edges neg i j)

theorem almost_sure_distinct {n} (d : Vector n) {v : NNReal} (hv : v≠0) :
    ∀ᵐ x ∂joint d v, Function.Injective x := by
  classical
  have off (i j : Fin n) (ne : i≠j) : ∀ᵐ x ∂joint d v, x i≠x j := by
    let s : Submodule ℝ (Vector n) := {
      carrier := {x | x i=x j}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy=>show x i+y i=x j+y j from congrArg₂ (·+·) hx hy
      smul_mem' := fun a x hx=>show a • x i=a • x j from congrArg (a • ·) hx }
    have proper : s≠⊤ := by
      intro top
      let test : Vector n := fun k=>if k=i then 1 else 0
      have t : test∈s := top ▸ Submodule.mem_top
      change test i=test j at t
      simp [test,ne.symm] at t
    have null := Measure.addHaar_submodule (volume : Measure (Vector n)) s proper
    have ac : joint d v ≪ volume := by rw [joint_density d hv]; exact withDensity_absolutelyContinuous _ _
    exact ae_iff.mpr (by simpa [s] using ac null)
  have each (i j : Fin n) : ∀ᵐ x ∂joint d v, x i=x j → i=j := by
    by_cases same : i=j
    · exact ae_of_all _ (fun _ _=>same)
    · exact (off i j same).mono (fun _ ne h=>False.elim (ne h))
  exact ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>each i j

theorem geometric_probability {n} (hn : 2≤n) (d : Vector n) (v : NNReal) (π : Equiv.Perm (Fin n)) :
    (joint d v).real (geometricEvent π)=probability d v π := by rw [geometric_event hn]; rfl

end MostLikelyDelaunay.LineAdjacency

end
