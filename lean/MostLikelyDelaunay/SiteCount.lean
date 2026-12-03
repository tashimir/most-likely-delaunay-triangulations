-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CapSize

namespace MostLikelyDelaunay.SiteCount
open CandidateTemplate Enumerated SingleSchedule

theorem centres {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    (S raw cap).length=count A cap := by
  let r:=Separate.radius (p raw cap) (c raw cap)
  let k:=(VisibilityOutline.centres A.D).length
  have one (i : Block cap) : (c raw cap i).length=k := by
    have e:=(A.allScales (params i).1 (params i).2).2.1
    change (SingleConstruction.baseCentres raw (t i) (u i)).length=k
    rw [e,List.length_map]
  have many (xs : List (Block cap)) :
      (xs.flatMap (fun i=>(c raw cap i).map (Separate.shift r i))).length=xs.length*k := by
    induction xs with
    | nil=>simp
    | cons i xs ih=>rw [List.flatMap_cons,List.length_append,List.length_map,one,ih,List.length_cons,Nat.succ_mul];omega
  rw [CapSize.exact_count]
  change ((List.finRange (table cap).length).flatMap _).length=_
  rw [many (List.finRange _),List.length_finRange]

end MostLikelyDelaunay.SiteCount
