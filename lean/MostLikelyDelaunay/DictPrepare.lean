-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.SingleDictExact
import MostLikelyDelaunay.DictConfigs

namespace MostLikelyDelaunay.DictPrepare
open FaceCost FaceCost.Code DictPrimitives DictTables DictConfigs
open GeometryFieldCost DecoderOracle GeometryMarked CandidateTemplate BitArithmeticWords
open scoped DictPrimitives

abbrev Inputs := (ShapeData × List GridCurves.Point) × ℚ × List Triple

def program : Code Inputs (List DecoderProgram.Block × List Mark) :=
  compose DictTables.program (pair fstC (compose configs sndC))

def run (g : ShapeData) (xs : List GridCurves.Point) (r : ℚ) (pars : List Triple) :=
  let d : Inputs:=((g,xs),r,pars)
  (⟨program.val d,program.cost d⟩ : Meter _)

theorem evaluated {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    (run (SingleDictExact.shape A) (Enumerated.sites raw cap) (SingleDictExact.radius (raw:=raw) cap:ℚ)
      (CounterTable.scales cap)).val=
      (dictionary A (List.finRange (Enumerated.table cap).length),marks A cap) := by
  change DictTables.program.val (_,configs.val (_,_))=_
  rw [configurations]
  exact SingleDictExact.exact_program A cap

theorem polynomial : ∃ C k : ℕ,∀ (g : ShapeData) (xs : List GridCurves.Point) (r : ℚ) (pars : List Triple),
    width (run g xs r pars).val+(run g xs r pars).cost≤C*(width g+width xs+width r+width pars+1)^k := by
  obtain ⟨C,k,h⟩:=(P.comp program.cap (.plus (.times (.k 4) .var) (.k 3))).power
  refine ⟨C,k,fun g xs r pars=>?_⟩
  let N:=width g+width xs+width r+width pars
  let d : Inputs:=((g,xs),r,pars)
  have fits : width d≤4*N+3 := by
    change width g+width xs+1+(width r+width pars+1)+1≤4*(width g+width xs+width r+width pars)+3;omega
  exact (program.valid d).trans ((program.cap.monotone fits).trans (h N))

end MostLikelyDelaunay.DictPrepare
