-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.Ready
import MostLikelyDelaunay.OraclePrograms
import MostLikelyDelaunay.QueryOutput

set_option maxHeartbeats 1000000

namespace MostLikelyDelaunay.Total
open PolynomialBounds GraphShape Specification Preprocessing OraclePrograms
open SingleSchedule Reduction DecoderBits DecoderFaces MeasureTheory
open FaceCost

open scoped DictPrimitives

attribute [local irreducible] Preprocessing.prepare Specification.semantic Specification.dictionary
  DecoderProgram.run Original.maximum Reduction.Modal

def bitTime (F : Constants) (g : Graph) (fs : List Face) : ℕ :=
  let p:=prepare F g.raw
  p.cost+CompletionBudget.siteBits p.val.1+1+(resume g.raw p.val.2 fs).cost

theorem fixed (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume) :
    ∃ C k : ℕ,∀ g : Graph,∀ T : Faces (semantic F g).n,Modal ν (semantic F g).centres T →
    ∀ fs : List Face,faceSet fs=T.map (carry (DecoderOracle.number (semantic F g).n)) →
    (fs.map DecoderBits.set).Nodup →
    Original.maximum g.raw (resume g.raw (prepare F g.raw).val.2 fs).val.toFinset ∧
    bitTime F g fs ≤ C*(bits g+1)^k := by
  obtain ⟨a,j,dt⟩:=Specification.answered F V.exponent_pos V.c_pos
  obtain ⟨b,l,readCost⟩:=DictTape.modal_polynomial
  let pub (g:Graph):=prepare F g.raw
  let w (g:Graph):=width (pub g).val+(pub g).cost
  have W : Bound bits w:=Preprocessing.polynomial F
  let size:=((input bits).add W).add (const bits 1)
  let reads:=(const bits b).mul (size.applyP (powP .var l))
  let decode:=(const bits a).mul (((input bits).add (const bits 1)).applyP (powP .var j))
  let total:=((((const bits 10).mul W).add reads).add decode).add (const bits 3)
  obtain ⟨C,k,poly⟩:=total.power
  refine ⟨C,k,fun g T modal fs enc nd=>?_⟩
  let Q:=semantic F g
  let ds:=(pub g).val.2
  have same:=Ready.agrees F ν μ V g
  have nQ : Q.n=(pub g).val.1.length := by
    change (semantic F g).n=(prepare F g.raw).val.1.length
    rw [same,List.length_ofFn]
  have dictionaryEq : ds=dictionary F g:=congrArg Prod.snd same
  have valid:=Specification.analytic F ν μ V law tail ac g
  obtain ⟨opt,dd⟩:=dt g ν valid T modal fs enc nd
  let recvd:=DictTape.run fs g.raw ds
  let d:=DecoderProgram.run recvd.val fs g.raw ds
  have equal : d=decoding F g fs := by
    dsimp only [d,recvd,decoding]
    rw [DictTape.evaluated,dictionaryEq]
  have costD : d.cost≤a*(bits g+1)^j:=equal ▸ dd
  have fit : width (pub g).val.1+width ds+1+(pub g).cost=w g:=rfl
  have len : Q.n≤width (pub g).val.1:=nQ.trans_le (length_le_width _)
  have t:=readCost Q.n ν Q.centres T modal fs enc nd g.raw ds
  have r : recvd.cost≤b*(bits g+w g+1)^l := t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show Q.n+GridSparseLabelBits.inputBits g.raw+width ds+1≤bits g+w g+1 by change Q.n+bits g+width ds+1≤_;omega) l))
  have out : width d.val≤width ds+1 := QueryOutput.written _ _ _ _
  have wire:=CompletionBudget.output_length (pub g).val.1
  refine ⟨?_,?_⟩
  · change Original.maximum g.raw d.val.toFinset
    rw [equal];exact opt
  · apply Nat.le_trans _ (poly g)
    change (pub g).cost+CompletionBudget.siteBits (pub g).val.1+1+
      (recvd.cost+d.cost+width d.val+1)≤_
    simp only [powP_at,FaceCost.P.atN]
    omega

end MostLikelyDelaunay.Total
