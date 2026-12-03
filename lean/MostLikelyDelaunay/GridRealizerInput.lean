-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridRealizerRankTape

namespace MostLikelyDelaunay.GridInsertion.GridEncoding

open FaceCost RankTape BitArithmeticWords

def indices (i : ℕ) : ℕ → Meter (List ℚ)
  | 0 => ⟨[],2⟩
  | k+1 =>
    let next := indices (i+1) k
    ⟨(i:ℚ)::next.val,next.cost+12*(width (i:ℚ)+2)⟩

theorem index_value (i n : ℕ) : (indices i n).val = List.ofFn (fun v : Fin n => ((i+v.val:ℕ):ℚ)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero,indices,ih]
    apply congrArg (List.cons (i:ℚ)); apply congrArg List.ofFn
    funext v; congr 1; omega

theorem index_cost (i n : ℕ) : (indices i n).cost≤2+n*(12*(i+n+4)) := by
  induction n generalizing i with
  | zero => simp [indices]
  | succ n ih =>
    have rest := ih (i+1); have head := nat_width i
    change (indices (i+1) n).cost+12*(width (i:ℚ)+2)≤_
    nlinarith only [rest,head,Nat.zero_le n]

abbrev Entry := PlaneLayoutGridTables.Entry

def rows (i : ℕ) : List (ℕ×ℕ) → Meter (List Entry)
  | [] => ⟨[],2⟩
  | (x,y)::xs =>
    let row : Entry := (i,x,y)
    let next := rows (i+1) xs
    ⟨row::next.val,next.cost+20*(width row+1)⟩

theorem row_value {n : ℕ} (i : ℕ) (f : Fin n → ℕ×ℕ) :
    (rows i (List.ofFn f)).val=List.ofFn (fun v => (((i+v.val:ℕ):ℚ),(f v).1,(f v).2) : Fin n → Entry) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, f 0=(x,y) := ⟨(f 0).1,(f 0).2,rfl⟩
    simp only [List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero,h,rows,ih]
    apply congrArg (List.cons _); apply congrArg List.ofFn
    funext v; congr 2; omega

theorem row_cost (i : ℕ) (xs : List (ℕ×ℕ)) :
    (rows i xs).cost≤20*width (rows i xs).val := by
  induction xs generalizing i with
  | nil => change 2≤20*1; decide
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p; have h := ih (i+1)
    change (rows (i+1) ps).cost+20*(width (((i:ℚ),(x:ℚ),(y:ℚ)):Entry)+1)≤
      20*(width (((i:ℚ),(x:ℚ),(y:ℚ)):Entry)+1+width (rows (i+1) ps).val)
    omega

end MostLikelyDelaunay.GridInsertion.GridEncoding
