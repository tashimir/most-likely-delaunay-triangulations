-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Runtime

namespace MostLikelyDelaunay.Randomized
open OneCallDecision ClassesEncoding RandomizedSolver FairCoins RadialCorrectness
open SingleSchedule Relative RepeatedCorrect DecoderBits MeasureTheory

private theorem transferred (ν : Measure ℂ) (rate : ℕ→ℝ) (s : Solver) (accurate : Accurate ν rate s)
    (Q : Instance) (inj : Function.Injective Q.centres)
    (generic : GenericPosition.general (Finset.univ.image Q.centres))
    (xs : List GridCurves.Point) (same : xs=List.ofFn Q.centres) :
    TwoThirds (fun t:Tape (coins s xs)=>good ν rate Q (output s xs t).val) := by
  subst xs
  exact good_probability ν rate accurate Q inj generic

theorem often (ν : Measure ℂ) (rate : ℕ→ℝ) (F : Constants) (k C d : ℕ)
    (h : ReductionAt ν rate F k C d) (s : Solver) (approx : Accurate ν rate s)
    (x : Input) (hy : yes x) :
    TwoThirds (fun t:Tape (bitCount F k s x)=>(run F k s x (List.ofFn t)).val=true) := by
  let Q:=semantic F k x.1
  let p:=packet F k x
  obtain ⟨same,inj,gen,_,_,decode⟩:=h x.1
  apply (transferred ν rate s approx Q inj gen p.val.1 same).mono
  intro t qualifies
  change (decideReply x.1.raw x.2 p.val.2 (output s p.val.1 t).val).val=true
  cases he : (output s p.val.1 t).val with
  | none=>rw [he] at qualifies;exact False.elim qualifies
  | some fs=>
    rw [he] at qualifies
    obtain ⟨_,best,_⟩:=decode (fun _=>fs) qualifies
    exact Verify.complete x.1.raw x.2 (OraclePrograms.resume x.1.raw p.val.2 fs).val best hy

end MostLikelyDelaunay.Randomized
