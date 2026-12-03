-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineSortingBits
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

namespace MostLikelyDelaunay.SortedGaussianPath

open LineSortingBits

variable {n : ℕ} [NeZero n]

def records (d : Fin n → ℚ) : List Record := List.ofFn fun i => (d i,i.val)
def label (r : Record) : Fin n := Fin.ofNat n r.2
def ordered (d : Fin n → ℚ) := (solve (records d)).1
def labels (d : Fin n → ℚ) := (ordered d).map (label (n:=n))

private theorem label_mk (d : Fin n → ℚ) (i : Fin n) : label (d i,i.val)=i := by
  apply Fin.ext; simp [label, Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

theorem permutation_list (d : Fin n → ℚ) : (labels d).Perm (List.finRange n) := by
  have h := (solves (records d)).1.map (label (n:=n))
  have idlist : (records d).map (label (n:=n))= List.finRange n := by
    rw [records,List.map_ofFn]
    simp [Function.comp_def,label_mk,List.finRange]
  exact h.trans (idlist ▸ List.Perm.refl _)

theorem sorted_labels (d : Fin n → ℚ) : (labels d).Pairwise (fun i j => d i≤d j) := by
  have agrees (r : Record) (h : r∈ordered d) : d (label r)=r.1 := by
    have hin := (solves (records d)).1.mem_iff.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hin
    simp [label_mk]
  rw [labels,List.pairwise_map]
  apply (solves (records d)).2.1.imp_of_mem
  intro x y hx hy le
  simpa only [agrees x hx,agrees y hy] using le

private theorem len (d : Fin n → ℚ) : (labels d).length=n := by
  simpa using (permutation_list d).length_eq

def permutation (d : Fin n → ℚ) : Equiv.Perm (Fin n) :=
  (finCongr (len d).symm).trans <| List.Nodup.getEquivOfForallMemList (labels d)
    ((permutation_list d).nodup_iff.mpr (List.nodup_finRange n))
    (fun i => (permutation_list d).mem_iff.mpr (List.mem_finRange i))

theorem monotone (d : Fin n → ℚ) : Monotone (d ∘ permutation d) := by
  intro i j le
  rcases le.eq_or_lt with rfl | lt
  · rfl
  · exact List.pairwise_iff_getElem.mp (sorted_labels d) i.val j.val
      (by rw [len]; exact i.isLt) (by rw [len]; exact j.isLt) lt

omit [NeZero n] in
theorem comparisons (d : Fin n → ℚ) : (solve (records d)).2≤n*(n.log2+1) := by
  simpa [records] using (solves (records d)).2.2

def meansWidth (d : Fin n → ℚ) := (List.ofFn (fun i => FaceCost.width (d i))).sum+n+1

private theorem sum_cap (xs : List ℕ) (k : ℕ) (bound : ∀ x∈xs,x≤k) : xs.sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have b := bound a List.mem_cons_self
    have h := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

omit [NeZero n] in
theorem encoded_records (d : Fin n → ℚ) : inputWidth (records d)+1≤6*(meansWidth d+1)^2 := by
  let L := meansWidth d
  have card : (records d).length=n := by simp [records]
  have small (i : Fin n) : FaceCost.width (d i)≤L := by
    have h := List.single_le_sum (fun (x : ℕ) _ => Nat.zero_le x) _ (List.mem_ofFn.mpr ⟨i,rfl⟩ :
      FaceCost.width (d i)∈List.ofFn (fun j => FaceCost.width (d j)))
    dsimp [L,meansWidth]; omega
  have hn : n≤L := by dsimp [L,meansWidth]; omega
  have cap := sum_cap ((records d).map recordWidth) (2*L+3) (by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := small i
    have hval := i.isLt
    have hlog := Nat.log2_le_self i.val
    change FaceCost.width (d i)+i.val.log2+3≤_
    omega)
  simp only [List.length_map,card] at cap
  change ((records d).map recordWidth).sum+(records d).length+1+1≤6*(L+1)^2
  rw [card]
  have prod := Nat.mul_le_mul_right (2*L+3) hn
  nlinarith only [cap,prod,hn,Nat.zero_le L]

theorem bit_polynomial : ∃ C k : ℕ, ∀ {m : ℕ} (d : Fin m → ℚ),
    bitTime (records d)≤C*(meansWidth d+1)^k := by
  obtain ⟨a,k,h⟩ := polynomial
  refine ⟨a*6^k,2*k,fun {m} d => ?_⟩
  apply (h (records d)).trans
  have h' := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (encoded_records d) k)
  simpa only [mul_pow,←pow_mul,Nat.mul_assoc] using h'

theorem path_bit_polynomial : ∃ C k : ℕ, ∀ {m : ℕ} (d : Fin m → ℚ),
    bitTime (records d)+(links (solve (records d)).1).2≤C*(meansWidth d+1)^k := by
  obtain ⟨a,k,h⟩ := construction_polynomial
  refine ⟨a*6^k,2*k,fun {m} d => ?_⟩
  apply (h (records d)).trans
  have h' := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (encoded_records d) k)
  simpa only [mul_pow,←pow_mul,Nat.mul_assoc] using h'

end MostLikelyDelaunay.SortedGaussianPath
