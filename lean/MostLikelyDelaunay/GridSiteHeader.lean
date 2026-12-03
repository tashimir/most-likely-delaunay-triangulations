-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SitePrecision
import MostLikelyDelaunay.SiteCount

namespace MostLikelyDelaunay.GridSiteHeader
open LayoutCode SiteFractions Enumerated CandidateTemplate SingleSchedule

abbrev Input := (ℕ×ℕ) × (List XY × List XY)
def numbers : Op Input ParamFinal.Input :=
  fst.L.pair ((snd.L.comp length).pair ((snd.R.comp length).pair ((snd.R.comp SiteWidth.listWidth).pair fst.R)))

def parameters (F : Constants) := numbers.comp (SitePrecision.parameters F)

theorem measured {raw : List GridEdgeListProducer.Arc} (F : Constants) (A : Template raw)
    (cs xs : List XY) (hc : cs.map xy=S raw (bound F raw)) (hx:xs.map xy=sites raw (bound F raw))
    (ok : ∀ p∈xs,good p) :
    numbers.val ((Suitable.budget raw,bound F raw),cs,xs)=
      ParamFinal.dataWith F A (FaceCost.width (sites raw (bound F raw))) := by
  let cap:=bound F raw
  have cn:=congrArg List.length hc
  have xn:=congrArg List.length hx
  rw [List.length_map,SiteCount.centres A] at cn
  rw [List.length_map] at xn
  change (_,cs.length,xs.length,SiteWidth.listWidth.val xs,_) =
    (_,count A cap,(sites raw cap).length,FaceCost.width (sites raw cap),_)
  rw [cn,xn,SiteWidth.measured xs ok,hx]
  rfl

end MostLikelyDelaunay.GridSiteHeader
