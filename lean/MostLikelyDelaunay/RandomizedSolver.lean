-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FairCoins
import MostLikelyDelaunay.Constant
import MostLikelyDelaunay.ParamArithmetic

namespace MostLikelyDelaunay.RandomizedSolver
open FairCoins Relative RadialCorrectness DecoderBits FaceCost BitArithmeticWords MeasureTheory

structure Solver where
  clock : P
  execute : List GridCurves.Point → List Bool → Meter (Option (List Face))

def coins (s : Solver) (xs : List GridCurves.Point) := s.clock.atN (CompletionBudget.siteBits xs)

def output (s : Solver) (xs : List GridCurves.Point) (t : Tape (coins s xs)) :=
  s.execute xs (List.ofFn t)

def good (ν : Measure ℂ) (rate : ℕ→ℝ) (Q : Instance) : Option (List Face) → Prop
  | none => False
  | some fs => reply ν (rate Q.n) Q fs

open scoped DictPrimitives in
def Fast (s : Solver) : Prop := ∃ a j : ℕ,∀ xs,∀ t : Tape (coins s xs),
  width (output s xs t).val+(output s xs t).cost≤a*(CompletionBudget.siteBits xs+1)^j

def Accurate (ν : Measure ℂ) (rate : ℕ→ℝ) (s : Solver) : Prop :=
  ∀ {n : ℕ} (y : Fin n→GridCurves.Point),Function.Injective y →
    GenericPosition.general (Finset.univ.image y) →
    TwoThirds (fun t : Tape (coins s (List.ofFn y)) =>
      ∃ fs : List Face,(output s (List.ofFn y) t).val=some fs ∧
        ∃ T : Reduction.Faces n,qualifies ν y (rate n) T ∧
          faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧
          (fs.map DecoderBits.set).Nodup)

theorem good_probability (ν : Measure ℂ) (rate : ℕ→ℝ) {s : Solver} (correct : Accurate ν rate s)
    (Q : Instance) (inj : Function.Injective Q.centres)
    (generic : GenericPosition.general (Finset.univ.image Q.centres)) :
    TwoThirds (fun t=>good ν rate Q (output s (List.ofFn Q.centres) t).val) := by
  apply (correct Q.centres inj generic).mono
  rintro t ⟨fs,he,rep⟩
  rw [he]
  exact rep

open FaceCost.Code ParamArithmetic
open scoped ParamArithmetic

def readClock : P → Code ℕ ℕ
  | .var=>idC
  | .k c=>constC c
  | .plus p q=>addN (readClock p) (readClock q)
  | .times p q=>mulN (readClock p) (readClock q)
  | .comp p q=>compose (readClock p) (readClock q)

theorem readClock_value (p : P) (n : ℕ) : (readClock p).val n=p.atN n := by
  induction p generalizing n with
  | var=>rfl
  | k=>rfl
  | plus a b ha hb=>exact congrArg₂ (·+·) (ha n) (hb n)
  | times a b ha hb=>exact congrArg₂ (·*·) (ha n) (hb n)
  | comp a b ha hb=>change (readClock a).val ((readClock b).val n)=_;rw [ha,hb];rfl

theorem readClock_bound (p : P) (n : ℕ) :
    p.atN n + (readClock p).cost n ≤ (readClock p).cap.atN (n+1) := by
  have h:=(readClock p).valid n
  change (readClock p).val n+1+_≤_ at h
  rw [readClock_value] at h
  change p.atN n+1+_≤(readClock p).cap.atN (n+1) at h
  omega

def clockEval (p : P) (n : ℕ) := (readClock p).val n
def clockTime (p : P) (n : ℕ) := (readClock p).cost n
def clockBudget (p : P) := (readClock p).cap

theorem clock_correct (p : P) (n : ℕ) : clockEval p n=p.atN n := readClock_value p n
theorem clock_polynomial (p : P) (n : ℕ) : p.atN n+clockTime p n≤(clockBudget p).atN (n+1) :=
  readClock_bound p n

end MostLikelyDelaunay.RandomizedSolver
