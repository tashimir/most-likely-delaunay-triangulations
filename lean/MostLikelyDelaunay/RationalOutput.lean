-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TypeClassifier
import MostLikelyDelaunay.GridCurves

namespace MostLikelyDelaunay.RationalOutput
open TypeClassifier Reduction

def signQ (x : ℚ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1
theorem sign_cast (x : ℚ) : QuantileSigns.sign (x:ℝ) = signQ x := by
  simp [QuantileSigns.sign,signQ]

def signs {n : ℕ} (p : Fin n→GridCurves.Point) : Orients n × Incircles n :=
  (fun a b c=>signQ (GridCurves.orient (p a) (p b) (p c)),
   fun a b c j=>signQ (GridCurves.incircle (p a) (p b) (p c) (p j)))

theorem signs_cast {n : ℕ} (p : Fin n→GridCurves.Point) :
    signature (fun i=>GridCurves.realPoint (p i)) = signs p := by
  apply Prod.ext
  · funext a b c
    exact (congrArg QuantileSigns.sign (GridCurves.orient_real ..)).trans (sign_cast _)
  · funext a b c j
    exact (congrArg QuantileSigns.sign (GridCurves.incircle_real ..)).trans (sign_cast _)

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
abbrev Four (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def distinct {n : ℕ} (u : Triple n) : Bool :=
  decide (u.1≠u.2.1 ∧ u.1≠u.2.2 ∧ u.2.1≠u.2.2)

def valid {n : ℕ} (s : Orients n × Incircles n) : Bool :=
  decide (((Finset.univ : Finset (Triple n)).filter
    (fun ⟨a,b,c⟩=>a≠b ∧ a≠c ∧ b≠c ∧ s.1 a b c=0))=∅ ∧
    ((Finset.univ : Finset (Four n)).filter
      (fun ⟨a,b,c,j⟩=>a≠b ∧ a≠c ∧ a≠j ∧ b≠c ∧ b≠j ∧ c≠j ∧ s.2 a b c j=0))=∅)

def triangle {n : ℕ} (u : Triple n) : Finset (Fin n) := {u.1,u.2.1,u.2.2}

def retained {n : ℕ} (s : Orients n × Incircles n) : Finset (Triple n) :=
  Finset.univ.filter fun u => distinct u ∧
    ∀ j, s.1 u.1 u.2.1 u.2.2 * s.2 u.1 u.2.1 u.2.2 j ≤ 0

def classify {n : ℕ} (p : Fin n→GridCurves.Point) : Option (Faces n) :=
  let s:=signs p
  if valid s then some ((retained s).image triangle) else none

private theorem valid_iff {n : ℕ} (s : Orients n × Incircles n) : valid s ↔
    (∀ a b c,a≠b → a≠c → b≠c → s.1 a b c≠0) ∧
    (∀ a b c j,a≠b → a≠c → a≠j → b≠c → b≠j → c≠j → s.2 a b c j≠0) := by
  simp [valid,Finset.filter_eq_empty_iff,Prod.forall,not_and]

private theorem faces_iff {n : ℕ} (s : Orients n × Incircles n) (F : Finset (Fin n)) :
    F ∈ (retained s).image triangle ↔
      ∃ a b c : Fin n,a≠b ∧ a≠c ∧ b≠c ∧ F={a,b,c} ∧ ∀ j,s.1 a b c*s.2 a b c j≤0 := by
  simp only [Finset.mem_image,retained,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,b,c⟩,ok,rfl⟩
    simp [distinct] at ok
    exact ⟨a,b,c,ok.1.1,ok.1.2.1,ok.1.2.2,rfl,ok.2⟩
  · rintro ⟨a,b,c,ab,ac,bc,rfl,clear⟩
    exact ⟨⟨a,b,c⟩,by simp [distinct,ab,ac,bc,clear],rfl⟩

theorem correct {n : ℕ} (p : Fin n→GridCurves.Point) :
    classify p = TypeClassifier.classify (fun i=>GridCurves.realPoint (p i)) := by
  classical
  simp only [classify,TypeClassifier.classify,signs_cast,fromSigns,←valid_iff]
  split
  · congr 1
    ext F
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using faces_iff (signs p) F
  · rfl

theorem scan_sizes (n : ℕ) :
    (Finset.univ : Finset (Triple n)).card = n^3 ∧
    (Finset.univ : Finset (Four n)).card = n^4 ∧
    (Finset.univ : Finset (Triple n)).card*(Finset.univ : Finset (Fin n)).card=n^4 := by
  simp [Triple,Four,pow_succ,Nat.mul_comm]

theorem output_size {n : ℕ} {p : Fin n→GridCurves.Point} {F : Faces n}
    (h : classify p=some F) : F.card ≤ n^3 := by
  simp only [classify] at h
  split at h
  · cases h
    exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (scan_sizes n).1)
  · contradiction

end MostLikelyDelaunay.RationalOutput
