-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.Catalogue

namespace MostLikelyDelaunay.IncidenceWriter
open GridEdgeListProducer GridSparseLabelBits GridSparseLabels GridSparsePipeline
open ShapeData SingleSchedule DictTables GridCurves

def dense (es : List Arc) := (compress es).val.2
def order (es : List Arc) := (compress es).val.1.length
def dataPart (r : Result) := (r.layout,r.sites,r.cells)

private theorem finish_grid (ds fs : List ℕ) (h : ds.length=fs.length) (ps es : List Coord) (t u : ℚ) :
    (finish ds ps es t u).val.map dataPart=(finish fs ps es t u).val.map dataPart := by
  dsimp only [finish]
  split <;> simp [dataPart,h]

private def view (draw : Drawer) (n : ℕ) (es : List Arc) (t u : ℚ) := do
  let valid ← (validate n es).val
  let ps ← (draw n valid).val
  return ← (finish (List.replicate n 0) ps es t u).val.map dataPart

private theorem dispatch_view (draw : Drawer) (ds : List ℕ) (es : List Arc) (cost : ℕ) (t u : ℚ) :
    (dispatch draw ds es cost t u).val.map dataPart=view draw ds.length es t u := by
  dsimp only [dispatch,view]
  cases a:(validate ds.length es).val with
  | none=>rfl
  | some valid=>
    dsimp only [Bind.bind,Option.bind]
    cases e:(draw ds.length valid).val with
    | none=>rfl
    | some ps=>exact finish_grid ds (List.replicate ds.length 0) (by simp) ps es t u

theorem grid {a b : List Arc} (orderEq : order a=order b) (edges : dense a=dense b) (t u : ℚ) :
    (GridSparseEndToEnd.construct a t u).val.map dataPart=(GridSparseEndToEnd.construct b t u).val.map dataPart := by
  unfold GridSparseEndToEnd.construct GridSparsePipeline.run
  rw [dispatch_view,dispatch_view]
  change view _ (order a) (dense a) _ _=view _ (order b) (dense b) _ _
  rw [orderEq,edges]

private theorem raw_length (es : List Arc) : (dense es).length=es.length := by
  simp [dense,(compressed es).1,rawLabels,(input_fits es).2.2]

private theorem projection (z : Option Result) (g : _→α) :
    z.map (fun r=>g (dataPart r))=(z.map dataPart).map g := by cases z <;> rfl

private theorem families {a b : List Arc} (n : order a=order b) (e : dense a=dense b) (j : ℕ) :
    Enumerated.p a j=Enumerated.p b j ∧ Enumerated.c a j=Enumerated.c b j := by
  have physical (t u : ℚ) :=
    grid n e t u
  constructor
  · funext i
    have eq:=congrArg (fun z=> (z.map (fun v=>v.2.1)).getD [])
      (physical (Enumerated.scale ((Enumerated.table j).get i).1)
        (Enumerated.scale ((Enumerated.table j).get i).2.1))
    simpa only [←projection,dataPart,Enumerated.p,SingleConstruction.baseSites] using eq
  · funext i
    change ((GridSparseEndToEnd.construct a _ _).val.map Result.cells).getD []=_
    have eq:=congrArg (fun z=> (z.map (fun v=>v.2.2)).getD [])
      (physical (Enumerated.scale ((Enumerated.table j).get i).1)
        (Enumerated.scale ((Enumerated.table j).get i).2.1))
    simpa only [←projection,dataPart,Enumerated.c,SingleConstruction.baseCentres] using eq

def bare (g : Shape) := (g.1.map Prod.snd,g.2)

private theorem zip_names {α β : Type} (a b : List α) (ys : List β) (h : a.length=b.length) :
    (a.zip ys).map Prod.snd=(b.zip ys).map Prod.snd := by
  induction a generalizing b ys with
  | nil=>have : b=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm);subst b;rfl
  | cons u us ih=>
    cases b with
    | nil=>simp at h
    | cons v vs=>cases ys with
      | nil=>rfl
      | cons y ys=>change y::_=y::_;exact congrArg (y::·) (ih vs ys (by simpa using h))

private theorem unpack_bare (a b : List ℕ) (h : a.length=b.length) (l : ℕ) (x : ShapePrefix.Layout) :
    bare (GraphShape.unpack a l x).val=bare (GraphShape.unpack b l x).val := by
  let rows n:=(ShapePrefix.prefixRows n l x).val
  change (((a.zip ((rows a.length).1.1.map Prod.fst |>.zip (rows a.length).2.1)).map Prod.snd),(rows a.length).2.2)=_
  change _=(((b.zip ((rows b.length).1.1.map Prod.fst |>.zip (rows b.length).2.1)).map Prod.snd),(rows b.length).2.2)
  rw [h];exact congrArg (fun z=>(z,(rows b.length).2.2)) (zip_names a b _ h)

private def bareOutput (ds : List ℕ) (l : ℕ) (r : Option Result) :=
  (r.map (fun v=>bare (GraphShape.unpack ds l v.layout).val)).getD ([],[])

private theorem run_bare (a : List Arc) : bare (GraphShape.run a).val=
    bareOutput (compress a).val.1 a.length (GridSparseEndToEnd.construct a (1/8) (1/8)).val := by
  dsimp only [GraphShape.run,bareOutput]
  cases (GridSparseEndToEnd.construct a (1/8) (1/8)).val <;> rfl

theorem shape {a b : List Arc} (n : order a=order b) (e : dense a=dense b) :
    bare (GraphShape.run a).val=bare (GraphShape.run b).val := by
  rw [run_bare,run_bare]
  have l:a.length=b.length:=by rw [←raw_length a,←raw_length b,e]
  unfold bareOutput
  rw [l]
  have f : (fun z : Result=>bare (GraphShape.unpack (compress a).val.1 b.length z.layout).val)=
      (fun z : Result=>bare (GraphShape.unpack (compress b).val.1 b.length z.layout).val) :=
    funext (fun _=>unpack_bare _ _ n _ _)
  rw [f]
  have eq:=grid n e (1/8) (1/8)
  have h:=congrArg (fun z=> (z.map (fun u=>bare (GraphShape.unpack (compress b).val.1 b.length u.1).val)).getD ([],[])) eq
  simpa only [←projection,dataPart] using h

theorem batch {a b : List Arc} (n : order a=order b) (e : dense a=dense b) (cap reps : ℕ) :
    (PrepRows.batch a cap reps).val=(PrepRows.batch b cap reps).val := by
  obtain ⟨left,right⟩:=families n e cap
  unfold PrepRows.batch
  simp only [PrepRows.base_value,left,right]

theorem schedule {a b : List Arc} (n : order a=order b) (e : dense a=dense b) (F : Constants) (k : ℕ) :
    (ScheduleFront.run F k a).val=(ScheduleFront.run F k b).val := by
  have l:a.length=b.length:=by rw [←raw_length a,←raw_length b,e]
  unfold order at n
  simp only [ScheduleFront.run,ParamFront.run,l,n]

end MostLikelyDelaunay.IncidenceWriter
