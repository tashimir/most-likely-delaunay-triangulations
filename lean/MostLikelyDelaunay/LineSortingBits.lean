-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineSorting

namespace MostLikelyDelaunay.LineSortingBits

open FaceCost BitArithmeticFace LineSorting

abbrev Record := ℚ × ℕ

def recordWidth (x : Record) := width x.1+x.2.log2+3
def inputWidth (xs : List Record) := (xs.map recordWidth).sum+xs.length+1

def bounded (w : ℕ) (xs : List Record) := ∀ x∈xs, recordWidth x≤w

def compare (x y : Record) := (compareBits .le x.1 y.1).val

theorem compare_eq (x y : Record) : compare x y=decide (x.1≤y.1) :=
  (comparison_implements .le ..).1

def unit (w : ℕ) := arithP.atN (2*w+1)+16*(w+2)^2

theorem comparison_cost {w : ℕ} {x y : Record} (hx : recordWidth x≤w) (hy : recordWidth y≤w) :
    (compareBits .le x.1 y.1).cost+recordWidth x+recordWidth y+8≤unit w := by
  have cost := (comparison_implements .le x.1 y.1).2
  change _ ≤ arithP.atN (width x.1+width y.1+1) at cost
  have combined : width x.1+width y.1+1≤2*w+1 := by unfold recordWidth at hx hy; omega
  have h := cost.trans (P.monotone _ combined)
  unfold unit; nlinarith [Nat.zero_le (w*w)]

def mergeTime : List Record → List Record → ℕ
  | [], ys => inputWidth ys
  | xs, [] => inputWidth xs
  | x::xs,y::ys =>
      let op := (compareBits .le x.1 y.1).cost+recordWidth x+recordWidth y+8
      op + if compare x y then mergeTime xs (y::ys) else mergeTime (x::xs) ys

theorem input_bound {xs : List Record} {w} (h : bounded w xs) :
    inputWidth xs ≤ (xs.length+1)*(w+2) := by
  induction xs with
  | nil => simp [inputWidth]
  | cons x xs ih =>
    have hx := h x (.head _)
    have ht := ih (fun a ha=>h a (.tail _ ha))
    simp [inputWidth] at ht ⊢; nlinarith

theorem merge_bound (w : ℕ) (xs ys : List Record) (hx : bounded w xs) (hy : bounded w ys) :
    mergeTime xs ys ≤ (xs.length+ys.length+1)*unit w := by
  have base : w+2≤unit w := by unfold unit; nlinarith [Nat.zero_le (w*w)]
  induction xs generalizing ys with
  | nil => simp only [mergeTime,List.length_nil,Nat.zero_add]; exact (input_bound hy).trans (Nat.mul_le_mul_left _ base)
  | cons x xs ih =>
    have hx' : bounded w xs := fun a ha=>hx a (.tail _ ha)
    induction ys with
    | nil =>
      simp only [mergeTime,List.length_nil,Nat.add_zero]
      exact (input_bound hx).trans (Nat.mul_le_mul_left _ base)
    | cons y ys jy =>
      have hc := comparison_cost (hx x (.head _)) (hy y (.head _))
      have hy' : bounded w ys := fun a ha=>hy a (.tail _ ha)
      rw [mergeTime]
      split
      · have t := ih (y::ys) hx' hy
        simp only [List.length_cons] at t ⊢
        nlinarith
      · have t := jy hy'
        simp only [List.length_cons] at t ⊢
        nlinarith

def sortTime (w : ℕ) : ℕ → List Record → ℕ
  | 0,xs => inputWidth xs+1
  | k+1,xs =>
    let a:=xs.take (2^k)
    let b:=xs.drop (2^k)
    sortTime w k a+sortTime w k b+mergeTime (sort compare k a).1 (sort compare k b).1+
      (xs.length+1)*(8*(w+2)^2)

theorem sort_bound (w k : ℕ) (xs : List Record) (h : bounded w xs) :
    sortTime w k xs ≤ (2^(k+1)-1)*((xs.length+1)*(2*unit w)) := by
  have base : w+3≤unit w := by unfold unit; nlinarith [Nat.zero_le (w*w)]
  induction k generalizing xs with
  | zero =>
    have b := input_bound h
    change inputWidth xs+1 ≤ 1*((xs.length+1)*(2*unit w))
    nlinarith [Nat.mul_le_mul_left (xs.length+1) base]
  | succ k ih =>
    let a:=xs.take (2^k)
    let b:=xs.drop (2^k)
    have ha : bounded w a := fun x hx=>h x (List.mem_of_mem_take hx)
    have hb : bounded w b := fun x hx=>h x (List.mem_of_mem_drop hx)
    have sa := perm compare k a
    have sb := perm compare k b
    have ma := merge_bound w (sort compare k a).1 (sort compare k b).1
      (fun x hx=>ha x (sa.mem_iff.mp hx)) (fun x hx=>hb x (sb.mem_iff.mp hx))
    rw [sa.length_eq,sb.length_eq] at ma
    have sum : a.length+b.length=xs.length := by simp [a,b]; omega
    rw [sum] at ma
    have wa : (a.length+1)*(2*unit w)≤(xs.length+1)*(2*unit w) :=
      Nat.mul_le_mul_right _ (by omega)
    have wb : (b.length+1)*(2*unit w)≤(xs.length+1)*(2*unit w) :=
      Nat.mul_le_mul_right _ (by omega)
    have ta := (ih a ha).trans (Nat.mul_le_mul_left _ wa)
    have tb := (ih b hb).trans (Nat.mul_le_mul_left _ wb)
    have pad : 8*(w+2)^2≤unit w := by unfold unit; omega
    have node := Nat.add_le_add ma (Nat.mul_le_mul_left (xs.length+1) pad)
    have pow : 0<2^(k+1) := Nat.pow_pos (by decide)
    have nodes : 2^(k+1+1)-1 = 2*(2^(k+1)-1)+1 := by rw [pow_succ (n:=k+1)]; omega
    change sortTime w k a+sortTime w k b+_+_≤_
    rw [nodes]; nlinarith

def solve (xs : List Record) := run compare xs

theorem solves (xs : List Record) :
    (solve xs).1.Perm xs ∧ (solve xs).1.Pairwise (fun x y=>x.1≤y.1) ∧
      (solve xs).2≤xs.length*(xs.length.log2+1) := by
  have r := run_spec compare (fun x y z => by simp only [compare_eq,decide_eq_true_eq]; exact le_trans)
    (fun x y=>by simp only [compare_eq,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) xs
  simpa only [solve,compare_eq,decide_eq_true_eq] using r

theorem all_bounded (xs : List Record) : bounded (inputWidth xs) xs := by
  intro x hx
  have v := List.single_le_sum (fun a _=>Nat.zero_le a) (recordWidth x) (List.mem_map.mpr ⟨x,hx,rfl⟩ : recordWidth x∈xs.map recordWidth)
  unfold inputWidth; omega

def bitTime (xs : List Record) :=
  let w:=inputWidth xs
  sortTime w (xs.length.log2+1) xs+16*(w+2)^2

theorem polynomial : ∃ C k : ℕ, ∀ xs : List Record, bitTime xs≤C*(inputWidth xs+1)^k := by
  use 10000000000,6
  intro xs
  let w:=inputWidth xs
  have h := sort_bound w (xs.length.log2+1) xs (all_bounded xs)
  have n : xs.length≤w := by dsimp [w,inputWidth]; omega
  have pow : 2^xs.length.log2≤xs.length+1 := by
    by_cases z : xs.length=0
    · simp [z]
    · exact (Nat.log2_self_le z).trans (Nat.le_succ _)
  have p : 2^(xs.length.log2+1+1)-1≤4*(w+1) := by rw [pow_succ,pow_succ]; omega
  have a := Nat.mul_le_mul p (Nat.mul_le_mul_right (2*unit w) (Nat.add_le_add_right n 1))
  have b := h.trans a
  change sortTime w _ xs+16*(w+2)^2≤10000000000*(w+1)^6
  calc
    _ ≤ 4*(w+1)*((w+1)*(2*unit w))+16*(w+2)^2 := Nat.add_le_add_right b _
    _ ≤ _ := by unfold unit; rw [arithP_at]; ring_nf; omega

def links : List Record → List (ℕ × ℕ) × ℕ
  | [] => ([],1)
  | [_] => ([],1)
  | x::y::ys =>
      let r:=links (y::ys)
      ((x.2,y.2)::r.1,r.2+recordWidth x+recordWidth y+8)

theorem links_value : ∀ xs : List Record,
    (links xs).1=List.zipWith (fun a b : Record=>(a.2,b.2)) xs xs.tail
  | [] => rfl
  | [_] => rfl
  | x::y::ys => by rw [links]; exact congrArg ((x.2,y.2)::·) (links_value (y::ys))

theorem links_time (w : ℕ) : ∀ xs : List Record, bounded w xs → (links xs).2≤1+xs.length*(2*w+8)
  | [],_ => by simp [links]
  | [_],_ => by simp [links]
  | x::y::ys,h => by
    have t := links_time w (y::ys) (fun a ha=>h a (.tail _ ha))
    have := h x (.head _); have := h y (.tail _ (.head _))
    dsimp only [links]; simp only [List.length_cons] at t ⊢; nlinarith

theorem construction_polynomial : ∃ C k : ℕ, ∀ xs : List Record,
    bitTime xs+(links (solve xs).1).2≤C*(inputWidth xs+1)^k := by
  obtain ⟨a,k,hs⟩ := polynomial
  refine ⟨a+10,max k 2,fun xs=>?_⟩
  let w:=inputWidth xs
  have p := (solves xs).1
  have t := links_time w (solve xs).1 (fun x hx=>all_bounded xs x (p.mem_iff.mp hx))
  rw [p.length_eq] at t
  have size : xs.length≤w := by unfold w inputWidth; omega
  have tr := Nat.mul_le_mul_right (2*w+8) size
  have time : (links (solve xs).1).2≤10*(w+1)^2 := by nlinarith
  have pos : 0<w+1 := by omega
  exact (Nat.add_le_add ((hs xs).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right pos (le_max_left ..))))
    (time.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right pos (le_max_right ..))))).trans_eq
      (Nat.add_mul a 10 _).symm

end MostLikelyDelaunay.LineSortingBits
