-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RoutePreparationInput

namespace MostLikelyDelaunay.RouteWordSetup

open FaceCost FaceCost.Code BitArithmeticWords OrthogonalVisibility

abbrev Input := ℚ × ℚ
def gridCap : Code Input ℚ :=
  let r := add (add fstC sndC) (constC 2)
  let s := add (add (mul (constC 2) fstC) sndC) (constC 1)
  mul (constC 100) (add (mul r s) r)

def argument (offset : ℕ) : Code Input ℚ :=
  add (mul (constC 4) (add gridCap (constC (offset:ℚ)))) (constC 8)

def arguments : Code Input (ℚ×ℚ) := pair (argument 40) (argument 20)

theorem argument_val (j n m : ℕ) :
    (argument j).val ((n:ℚ),(m:ℚ))=((4*(bound n m+j)+8:ℕ):ℚ) := by
  change 4*((100*((n+m+2:ℚ)*(2*n+m+1)+(n+m+2)))+j)+8=_
  unfold bound; push_cast; ring

def digitCount (x : ℕ) : Meter ℕ :=
  if h : 2≤x then
    let r := digitCount (x/2)
    ⟨r.val+1,r.cost+16*(r.val+2)⟩
  else ⟨1,4⟩
termination_by x
decreasing_by omega

theorem digit_exact (x : ℕ) :
    (digitCount x).val=x.log2+1 ∧ (digitCount x).cost≤32*(x+1)^2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [digitCount,Nat.log2_def x]
    split
    · rename_i big
      have ⟨v,c⟩ := ih (x/2) (by omega)
      simp only [v,true_and]
      have le := Nat.log2_le_self (x/2)
      have short : x/2+1≤x := by omega
      have s := Nat.pow_le_pow_left short 2
      nlinarith only [c,s,le,short,Nat.zero_le x]
    · rename_i small
      simp only [zero_add,true_and]
      nlinarith only [Nat.zero_le x,Nat.zero_le (x*x)]

def run (n m : ℕ) : Meter (ℕ×ℕ) :=
  let z := arguments.val ((n:ℚ),(m:ℚ))
  let a := digitCount z.1.num.toNat
  let b := digitCount z.2.num.toNat
  ⟨(a.val,b.val),arguments.cost ((n:ℚ),(m:ℚ))+a.cost+b.cost+8*(n+m+2)+16⟩

theorem setup (n m : ℕ) :
    (run n m).val=(RoutePreparation.W (bound n m),OutlineCost.word (bound n m+20)) ∧
    (run n m).cost≤arguments.cost ((n:ℚ),(m:ℚ))+400000000*(n+m+2)^4 := by
  have a := digit_exact (4*(bound n m+40)+8)
  have b := digit_exact (4*(bound n m+20)+8)
  change ((digitCount _).val,(digitCount _).val)=_ ∧ _
  have inputs : arguments.val ((n:ℚ),(m:ℚ)) =
      (((4*(bound n m+40)+8:ℕ):ℚ),((4*(bound n m+20)+8:ℕ):ℚ)) := by
    exact Prod.ext (argument_val 40 n m) (argument_val 20 n m)
  simp only [run,inputs,Rat.num_natCast,Int.toNat_natCast,a.1,b.1]
  refine ⟨rfl,?_⟩
  have asize : 4*(bound n m+40)+8+1≤2000*(n+m+2)^2 := by unfold bound; ring_nf; omega
  have bsize : 4*(bound n m+20)+8+1≤2000*(n+m+2)^2 := by omega
  have az := a.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left asize 2))
  have bz := b.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bsize 2))
  have big : 2*(32*(2000*(n+m+2)^2)^2)+8*(n+m+2)+16≤400000000*(n+m+2)^4 := by
    ring_nf; omega
  omega

theorem polynomial : ∃ A d : ℕ, ∀ n m, (run n m).cost≤A*(n+m+2)^d := by
  let p : P := .plus (.comp arguments.cap (.times (.k 3) .var))
    (.times (.k 400000000) (.times (.times .var .var) (.times .var .var)))
  obtain ⟨a,d,cap⟩ := p.power
  refine ⟨a*2^d,d,fun n m => ?_⟩
  let T := n+m+2
  have inWidth (i : ℕ) : width (i:ℚ)≤ i+2 := by
    change (RationalClearance.height (i:ℚ)).log2+1≤ i+2
    simp only [RationalClearance.height,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
    have := Nat.log2_le_self (max i 1); omega
  have w : width ((n:ℚ),(m:ℚ))≤3*T := by
    change width (n:ℚ)+width (m:ℚ)+1≤_; have := inWidth n; have := inWidth m; dsimp [T]; omega
  have ar := arguments.valid ((n:ℚ),(m:ℚ))
  have c : arguments.cost ((n:ℚ),(m:ℚ)) ≤ arguments.cap.atN (3*T) :=
    (Nat.le_add_left ..).trans (ar.trans (arguments.cap.monotone w))
  have cost : (run n m).cost≤p.atN T := by
    have u := (setup n m).2
    change _≤arguments.cap.atN (3*T)+400000000*((T*T)*(T*T))
    rw [show (T*T)*(T*T)=T^4 by ring]
    exact u.trans (Nat.add_le_add_right c _)
  have dbl : T+1≤2*T := by dsimp [T]; omega
  apply cost.trans ((cap T).trans ((Nat.mul_le_mul_left a (Nat.pow_le_pow_left dbl d)).trans_eq ?_))
  rw [mul_pow,Nat.mul_assoc]

end MostLikelyDelaunay.RouteWordSetup
