-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.GeomTemplate
import MostLikelyDelaunay.DictConfigs

namespace MostLikelyDelaunay.PrepConfigs
open DictConfigs DictPrimitives

theorem configurations (r cap : ℕ) :
    configs.val ((r:ℚ),GeomTable.scales cap)=List.ofFn (fun b : GeomTemplate.Block cap =>
      ((((r:ℤ)+2)*b.val:ℤ),GeomTemplate.t b,GeomTemplate.u b,GeomTemplate.field b)) := by
  let vals:=GeomTable.scales cap
  have val : vals=List.ofFn (fun b : GeomTemplate.Block cap=>(GeomTemplate.t b,GeomTemplate.u b,GeomTemplate.field b)) := by
    rw [show vals=GeomTable.scales cap from rfl,GeomTable.scales]
    apply List.ext_getElem <;> simp [GeomTemplate.t,GeomTemplate.u,GeomTemplate.field,GeomTemplate.j,GeomTemplate.k,GeomTemplate.num]
  change (((List.finRange vals.length).map (fun i=>(i.val:ℚ))).zip vals).map
    (fun p=>((((r:ℚ)+2)*p.1).num,p.2))=_
  rw [val]
  simp only [List.length_ofFn,←List.ofFn_eq_map,List.map_ofFn,Function.comp_def,zip_fn]
  apply congrArg List.ofFn
  funext i
  change ((((r:ℚ)+2)*(i.val:ℚ)).num,_)=_
  have num : (((r:ℚ)+2)*(i.val:ℚ)).num=((r:ℤ)+2)*i.val := by
    rw [show ((r:ℚ)+2)*(i.val:ℚ)=((((r:ℤ)+2)*i.val:ℤ):ℚ) by push_cast;ring,Rat.num_intCast]
  rw [num]

end MostLikelyDelaunay.PrepConfigs
