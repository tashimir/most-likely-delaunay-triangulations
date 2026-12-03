-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VisibilityOutline
import MostLikelyDelaunay.OutlineCost

namespace MostLikelyDelaunay.VisibilityWalkCost

open BarOutline OutlineCost BitArithmeticWords OrthogonalVisibility VisibilityOutline

def enumerate (w : ℕ) (bridges : List Grid) : List Bar → Meter (List Grid)
  | [] => ⟨bridges,4+bridges.length*(4*w+8)⟩
  | b::bs =>
    let s := runTrace w (start b) (corners b)
    let rest := enumerate w bridges bs
    ⟨s.val++rest.val,s.cost+rest.cost+s.val.length*(4*w+8)+16⟩

def perBar (B : ℕ) := 20+16*sideBudget (B+20)+32*(B+20)*(4*word (B+20)+8)

theorem enumerate_correct {B : ℕ} (bridges : List Grid) (bars : List Bar)
    (good : ∀ b∈bars, Bounded B b ∧ b.down.length+b.up.length≤3) :
    let w := word (B+20)
    (enumerate w bridges bars).val=allCentres bars bridges ∧
      (enumerate w bridges bars).cost≤4+bridges.length*(4*w+8)+bars.length*perBar B := by
  induction bars with
  | nil => simp [enumerate,allCentres]
  | cons b bs ih =>
    obtain ⟨hb,hd⟩ := good b (by simp)
    obtain ⟨one,t⟩ := boundary_correct hb hd
    obtain ⟨ts,ct⟩ := ih (fun x hx => good x (.tail _ hx))
    have copies := Nat.mul_le_mul_right (4*word (B+20)+8) (boundary_bounds hb hd).1
    simp only [enumerate,one,ts,List.length_cons]
    refine ⟨by simp [allCentres,List.append_assoc],?_⟩
    have step : (runTrace (word (B+20)) (start b) (corners b)).cost + (boundary b).length*(4*word (B+20)+8)+16 ≤ perBar B := by unfold perBar; omega
    rw [Nat.add_mul bs.length 1,one_mul]; omega

def run {n m : ℕ} (D : Bars n m) :=
  enumerate (word (bound n m+20)) (List.ofFn fun e => RouteGeometry.bridge (corridor D e))
    (List.ofFn (outline D))

theorem run_exact {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) :
    (run D).val=VisibilityOutline.centres D ∧
    (run D).cost≤4+m*(4*word (bound n m+20)+8)+n*perBar (bound n m) := by
  apply (enumerate_correct _ _ (B:=bound n m) ?_).imp (fun h => h)
  · simpa only [run,List.length_ofFn] using id
  · intro b hb; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨outline_bounded D v,(VisibilityOutline.degree D cubic v).le⟩

theorem enumeration_polynomial : ∃ C k : ℕ, ∀ {n m : ℕ} (D : Bars n m),
    DegreeThree D → (run D).cost ≤ C*(n+1)^k := by
  let size : FaceCost.P := .plus .var (.k 1)
  let box : FaceCost.P := .times (.k 3000) (.times size size)
  let radius : FaceCost.P := .plus box (.k 20)
  let words : FaceCost.P := .plus (.times (.k 4) radius) (.k 9)
  let copy : FaceCost.P := .plus (.times (.k 4) words) (.k 8)
  let side : FaceCost.P := .times (.plus (.times (.k 2) radius) (.k 2))
    (.plus (.times (.k 180) words) (.k 100))
  let bar : FaceCost.P := .plus (.plus (.k 20) (.times (.k 16) side)) (.times (.times (.k 32) radius) copy)
  let poly : FaceCost.P := .plus (.plus (.k 4) (.times (.times (.k 3) .var) copy)) (.times .var bar)
  obtain ⟨C,k,h⟩ := poly.power
  refine ⟨C,k,fun {n m} D cubic => (run_exact D cubic).2.trans (le_trans ?_ (h n))⟩
  have edges := edge_count D cubic
  have boundSize := quadratic_grid edges
  have rr : bound n m+20 ≤ radius.atN n := by
    simpa [radius,box,size,FaceCost.P.atN,pow_two] using Nat.add_le_add_right boundSize 20
  have ww : word (bound n m+20) ≤ words.atN n := by
    unfold word; have := Nat.log2_le_self (4*(bound n m+20)+8)
    change _ ≤ 4*radius.atN n+9; omega
  have copies : 4*word (bound n m+20)+8 ≤ copy.atN n := by change _ ≤ 4*words.atN n+8; omega
  have ss : sideBudget (bound n m+20) ≤ side.atN n := by
    change (2*(bound n m+20)+2)*(180*word (bound n m+20)+100) ≤ (2*radius.atN n+2)*(180*words.atN n+100)
    exact Nat.mul_le_mul (by omega) (by omega)
  have bb : perBar (bound n m)≤bar.atN n := by
    unfold perBar
    apply Nat.add_le_add
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ss) _
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ rr) copies
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul edges copies) 4) (Nat.mul_le_mul_left n bb)

end MostLikelyDelaunay.VisibilityWalkCost
