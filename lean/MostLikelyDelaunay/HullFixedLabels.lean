-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullVertices
import MostLikelyDelaunay.HullPolygon

namespace MostLikelyDelaunay.HullFixedLabels
open IncirclePolynomial HullGeometry HullSupport HullInside HullVertices
open HullPolygon Set

abbrev Anchor (m:ℕ) := Fin (m+1) ⊕ Bool
noncomputable def pos (m:ℕ) : Anchor m→Point
  | .inl j=>lower m j
  | .inr false=>upperLeft m
  | .inr true=>upperRight m

theorem core_range (m:ℕ) : convexHull ℝ (range (pos m))=core m := by
  congr 1
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    rcases j with i|b
    · exact Or.inl ⟨i,Nat.le_of_lt_succ i.isLt,rfl⟩
    · cases b
      exacts [Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)]
  · rintro (⟨i,hi,rfl⟩|rfl|rfl)
    exacts [⟨.inl ⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩,⟨.inr false,rfl⟩,⟨.inr true,rfl⟩]

noncomputable def old {m:ℕ} (X : Fin m→Point) : Anchor m ⊕ Fin m→Point :=
  Sum.elim (pos m) X

theorem range_old {m:ℕ} (X : ℕ→Point) :
    convexHull ℝ (range (old (fun i:Fin m=>X i)))=allSites m X := by
  have eq : range (old (fun i:Fin m=>X i))=range (pos m) ∪ X '' Iio m := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;cases i with
      | inl a=>exact Or.inl ⟨a,rfl⟩
      | inr i=>exact Or.inr ⟨i,i.isLt,rfl⟩
    · rintro (⟨a,rfl⟩|⟨i,hi,rfl⟩)
      exacts [⟨.inl a,rfl⟩,⟨.inr ⟨i,hi⟩,rfl⟩]
  rw [eq];unfold allSites
  rw [←core_range]
  exact (convexHull_convexHull_union_left ..).symm

def others {m:ℕ} (X : Fin m→Point) (i : Anchor m ⊕ Fin m) :=
  range (fun j : {j : Anchor m ⊕ Fin m // j≠i}=>old X j)

theorem candidate {m:ℕ} (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (i:Fin m) :
    X i∉convexHull ℝ (others X (.inr i)) ↔ height m i (X i)<0 := by
  have eq : others X (.inr i)=range (pos m) ∪ range (fun j:{j : Fin m // j≠i}=>X j) := by
    ext p
    constructor
    · rintro ⟨⟨j,ne⟩,rfl⟩;cases j with
      | inl a=>exact Or.inl ⟨a,rfl⟩
      | inr k=>exact Or.inr ⟨⟨k,fun e=>ne (congrArg Sum.inr e)⟩,rfl⟩
    · rintro (⟨a,rfl⟩|⟨⟨j,ne⟩,rfl⟩)
      exacts [⟨⟨.inl a,by simp⟩,rfl⟩,⟨⟨.inr j,fun e=>ne (Sum.inr.inj e)⟩,rfl⟩]
  rw [eq,←convexHull_convexHull_union_left,core_range]
  exact candidate_iff X hx hy i

theorem lower_anchor {m:ℕ} (hm:0<m) (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (i : Fin (m+1)) :
    lower m i∉convexHull ℝ (others X (.inl (.inl i))) := by
  refine fun inside=>lower_extreme hm i X hx hy (convexHull_mono ?_ inside)
  rintro p ⟨⟨j,ne⟩,rfl⟩
  rcases j with (k|b)|k
  · exact Or.inl (Or.inl ⟨k,Nat.le_of_lt_succ k.isLt,fun e=>ne (by rw [Fin.ext e]),rfl⟩)
  · cases b
    exacts [Or.inl (Or.inr (Or.inl rfl)),Or.inl (Or.inr (Or.inr rfl))]
  · exact Or.inr ⟨k,rfl⟩

private theorem slant (m : ℕ) (right : Bool) :
    Convex ℝ {p:Point | p.2 < 20*(m:ℝ)^2 + (if right then 20*m-p.1 else p.1)} := by
  cases right <;>
    intro p hp q hq t u ht hu sum
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
      smul_eq_mul,Set.mem_ofPred_eq] at hp hq ⊢
    by_cases z:t=0
    · have u1:u=1 := by linarith
      simpa only [z,u1,zero_mul,one_mul,zero_add] using hq
    · have t0:0<t := lt_of_le_of_ne ht (Ne.symm z)
      nlinarith only [mul_lt_mul_of_pos_left hp t0,mul_le_mul_of_nonneg_left hq.le hu,
        congrArg (fun v:ℝ => v*(20*(m:ℝ)^2)) sum,congrArg (fun v:ℝ=>v*(20*m)) sum]

theorem top_anchor {m:ℕ} (hm:0<m) (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (b : Bool) :
    pos m (.inr b)∉convexHull ℝ (others X (.inl (.inr b))) := by
  intro inside
  have hpos : 0<(m:ℝ) := by exact_mod_cast hm
  have h1 : 1≤(m:ℝ) := by exact_mod_cast hm
  let T:=20*(m:ℝ)^2
  have incl : others X (.inl (.inr b)) ⊆ {p:Point | p.2 < T+(if b then 20*m-p.1 else p.1)} := by
    rintro p ⟨⟨j,ne⟩,rfl⟩
    rcases j with (i|w)|i
    · have up : (i.val:ℝ)≤m := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      have below : 20*(i.val:ℝ)*(i.val-m)≤0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      cases b <;> simp [old,pos,lower,T] <;> nlinarith [sq_pos_of_pos hpos,show 0≤(i.val:ℝ) by positivity]
    · cases b <;> cases w <;> first | exact (ne rfl).elim | simp_all [old,pos,upperLeft,upperRight,T]
    · have v:=horizontal_bounds i.isLt _ (hx i) (hy i)
      have e : (i.val:ℝ)+1≤m := by exact_mod_cast i.isLt
      have h:=(HullRoof.near_x m i (X i) ((hx i).trans ((div_le_one (by positivity)).2 (by linarith [hpos]))))
      have sx: 0<(X i).1 ∧ (X i).1<20*m := by
        simp only [lower,Nat.cast_add,Nat.cast_one] at h
        constructor <;> linarith [h.1,h.2,show 0≤(i.val:ℝ) by positivity]
      cases b <;> change (X i).2<T+_ <;> simp only [Bool.false_eq_true,ite_false,ite_true,old,Sum.elim_inr,T] <;> linarith [sx.1,sx.2,v.2.2]
  have impossible := convexHull_min incl (slant m b) inside
  cases b <;> simp [pos,upperLeft,upperRight,T] at impossible

end MostLikelyDelaunay.HullFixedLabels
