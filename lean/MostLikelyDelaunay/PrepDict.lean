-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RepeatedDictExact
import MostLikelyDelaunay.PrepConfigs
import MostLikelyDelaunay.DictPrepare

namespace MostLikelyDelaunay.PrepDict
open DictPrepare DictConfigs DictOracle Marked GeomTemplate

open scoped DictPrimitives

theorem evaluated {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    (run (RepeatedDictExact.shape A) (GeomTable.sites raw cap) (RepeatedDictExact.radius (raw:=raw) cap:ℚ)
      (GeomTable.scales cap)).val=
      (dictionary A (List.finRange (GeomTable.table cap).length),marks A cap) := by
  change DictTables.program.val (_,configs.val (_,_))=_
  rw [PrepConfigs.configurations]
  exact RepeatedDictExact.exact_program A cap

end MostLikelyDelaunay.PrepDict
