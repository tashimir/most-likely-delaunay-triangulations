-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.Relative

namespace MostLikelyDelaunay.RepeatedSubstitution

open MeasureTheory FaceCost BitArithmeticWords GridEdgeListProducer SingleSchedule
open Reduction DecoderBits DecoderFaces GraphShape Relative
open OraclePrograms RepeatedConstruction RepeatedCorrect
open scoped DictPrimitives

abbrev Solver := List GridCurves.Point → Meter (List Face)

def Solves (ν : Measure ℂ) (rate : ℕ→ℝ) (solver : Solver) (a j : ℕ) : Prop :=
  ∀ {n : ℕ} (y : Fin n → GridCurves.Point), Function.Injective y →
    GenericPosition.general (Finset.univ.image y) →
    let xs:=List.ofFn y
    let fs:=(solver xs).val
    (∃ T : Faces n, qualifies ν y (rate n) T ∧ faceSet fs=T.map (carry (DecoderOracle.number n)) ∧
      (fs.map DecoderBits.set).Nodup) ∧
    (solver xs).cost≤a*(CompletionBudget.siteBits xs+1)^j

def run (F : Constants) (k : ℕ) (solver : Solver) (raw : List Arc) : Meter (List ℕ) :=
  let p:=prepare F k raw
  let o:=solver p.val.1
  let r:=resume raw p.val.2 o.val
  ⟨r.val,p.cost+CompletionBudget.siteBits p.val.1+o.cost+r.cost+1⟩

attribute [local irreducible] RepeatedConstruction.prepare RepeatedCorrect.semantic
  Original.maximum Relative.qualifies OraclePrograms.resume

theorem polynomial_mis (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (e : ℕ),∀ (solver : Solver) (a j : ℕ),Solves ν (fraction ε) solver a j →
      ∃ A d : ℕ,∀ g : Graph,
        Original.maximum g.raw (run F e solver g.raw).val.toFinset ∧
        (run F e solver g.raw).cost≤A*(bits g+1)^d := by
  obtain ⟨F,e,C,k,red⟩:=decaying_factor ν hm pos upper radial density tail hε lε
  refine ⟨F,e,fun solver a j sol=>?_⟩
  let R : P:=.times (.k C) (powP (.plus .var (.k 1)) k)
  let S : P:=.times (.k a) (powP (.plus (.times (.k 8) R) (.k 1)) j)
  obtain ⟨A,d,H⟩:=(P.plus R S).power
  refine ⟨A,d,fun g=>?_⟩
  let p:=prepare F e g.raw
  let Q:=semantic F e g
  obtain ⟨coords,inj,general,prep,_,decode⟩:=red g
  have ⟨answer,time⟩:=sol Q.centres inj general
  change p.val.1=List.ofFn Q.centres at coords
  rw [← coords] at answer time
  let oracle : Oracle:=fun xs=>(solver xs).val
  obtain ⟨_,opt,total⟩:=decode oracle answer
  have query : CompletionBudget.siteBits p.val.1 ≤8*R.atN (bits g) := by
    apply (CompletionBudget.output_length _).trans
    apply Nat.mul_le_mul_left
    change width p.val.1+width p.val.2+1+p.cost≤C*(bits g+1)^k at prep
    simp only [R,P.atN,powP_at]
    omega
  have st : (solver p.val.1).cost≤S.atN (bits g) := by
    simp only [S,P.atN,powP_at]
    exact time.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right query 1) j))
  refine ⟨opt,?_⟩
  apply Nat.le_trans _ (H (bits g))
  change p.cost+CompletionBudget.siteBits p.val.1+(solver p.val.1).cost+
    (resume g.raw p.val.2 (oracle p.val.1)).cost+1≤R.atN (bits g)+S.atN (bits g)
  change p.cost+CompletionBudget.siteBits p.val.1+1+(resume g.raw p.val.2 (oracle p.val.1)).cost
    ≤C*(bits g+1)^k at total
  have re : R.atN (bits g)=C*(bits g+1)^k:=by simp only [R,P.atN,powP_at]
  omega

end MostLikelyDelaunay.RepeatedSubstitution
