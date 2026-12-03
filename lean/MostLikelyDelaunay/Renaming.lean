-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.DenseLabels
import MostLikelyDelaunay.MarkInvariant

namespace MostLikelyDelaunay.Renaming
open GridEdgeListProducer GridSparseLabelBits IncidenceWriter RepeatedConstruction SingleSchedule

private theorem early_sites (F : Constants) (k : ℕ) {a b : List Arc}
    (n : order a=order b) (e : dense a=dense b) :
    (RepeatedMachine.finish F (early F k a).val).val.1=(RepeatedMachine.finish F (early F k b).val).val.1 := by
  have head:=schedule n e F k
  have sh:=shape n e
  have hr:=congrArg Prod.fst sh
  have hb:=congrArg Prod.snd sh
  apply MarkInvariant.finish_coordinates
  · change (ScheduleFront.run F k a).val.m=(ScheduleFront.run F k b).val.m;rw [head]
  · change GeomTable.key _ _=GeomTable.key _ _
    rw [head]
  · change (ScheduleFront.run F k a).val.h=(ScheduleFront.run F k b).val.h;rw [head]
  · dsimp only [early,PrepEarly.run]
    rw [head]
  · dsimp only [early,PrepEarly.run]
    rw [head,batch n e]
  · exact hr
  · exact hb

theorem coordinates (F : Constants) (k : ℕ) {a b : List Arc}
    (n : order a=order b) (e : dense a=dense b) :
    Catalogue.target F k a=Catalogue.target F k b := by
  have len:a.length=b.length:=by
    have h:=congrArg List.length e
    simpa [DenseLabels.as_ranks,DenseLabels.rename] using h
  by_cases ha:a=[]
  · have hb:b=[]:=List.length_eq_zero_iff.mp (by simpa [ha] using len.symm)
    rw [ha,hb]
  · have hb:b≠[]:=by intro eq;exact ha (List.length_eq_zero_iff.mp (by simpa [eq] using len))
    unfold Catalogue.target RepeatedConstruction.prepare
    simp only [ha,hb,ite_false]
    exact congrArg QueryWriter.coordList (early_sites F k n e)

theorem dense_target (F : Constants) (k : ℕ) (a : List Arc) :
    Catalogue.target F k (dense a)=Catalogue.target F k a :=
  coordinates F k (DenseLabels.idempotent a).1 (DenseLabels.idempotent a).2

end MostLikelyDelaunay.Renaming
