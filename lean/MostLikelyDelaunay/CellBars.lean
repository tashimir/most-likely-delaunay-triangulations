-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellColumns

namespace MostLikelyDelaunay.CellBars
open LayoutCode LayoutLists LayoutIndex LayoutFrameTools
open CellRows CellColumns PlaneLayoutGrid PlaneLayoutDrawing PlaneLayoutSegments
open CandidateLists (single has boolInject)

abbrev Incidence := (ℕ×ℕ)×ℕ

private def incidentAt : Op (ℕ×Incidence) (List ℕ) :=
  let keep:=snd.R.comp single
  Op.test injectNat fst snd.L.L keep (Op.test injectNat fst snd.L.R keep (konst []))

def incidentCols := incidentAt.flatE

private theorem incident_mem (P : GridInput n m) (v : Fin n) (q : ℕ) :
    let r:=List.ofFn (fun e:Fin m=>((oriented P e).1,index (drawing P) e))
    q∈incidentCols.val (v.val,r) ↔ q∈cols (drawing P) v := by
  change q∈(List.ofFn (fun e:Fin m=>((oriented P e).1,index (drawing P) e))).flatMap
    (fun p=>if v.val=p.1.1 then [p.2] else if v.val=p.1.2 then [p.2] else []) ↔ _
  rw [mem_cols]
  simp only [List.mem_flatMap,List.mem_ofFn]
  constructor
  · rintro ⟨r,⟨e,rfl⟩,mem⟩
    change q∈(if v.val=(lower P e).val then [_] else if v.val=(upper P e).val then [_] else []) at mem
    split at mem
    · rename_i h;exact ⟨e,Or.inl (Fin.ext h.symm),by simpa [eq_comm] using mem⟩
    · split at mem
      · rename_i h;exact ⟨e,Or.inr (Fin.ext h.symm),by simpa [eq_comm] using mem⟩
      · simp at mem
  · rintro ⟨e,hi,rfl⟩
    refine ⟨_,⟨e,rfl⟩,?_⟩
    change _∈(if v.val=(lower P e).val then [_] else if v.val=(upper P e).val then [_] else [])
    rcases hi with h|h
    · change lower P e=v at h;simp [h]
    · change upper P e=v at h;simp [h]

private def keepExtreme (small : Bool) : Op (List ℕ×ℕ) (List ℕ) :=
  let test : Op (ℕ×ℕ) Bool := if small then le else (snd.pair fst).comp le
  let values:=(snd.pair fst).comp test.mapE
  let fails:=((konst false).pair values).comp (has boolInject)
  choose fails (konst []) (snd.comp single)

def extreme (small : Bool) : Op (List ℕ) ℕ :=
  (((var.pair var).comp (keepExtreme small).flatE).comp (hd 0))

private theorem keep (small : Bool) (xs : List ℕ) (x : ℕ) :
    (keepExtreme small).val (xs,x)=
      if ∀ y∈xs,(if small then x≤y else y≤x) then [x] else [] := by
  cases small
  · change (if (has boolInject).val (false,xs.map (fun a=>decide (a≤x))) then [] else [x])=_
    rw [CandidateLists.has_val]
    by_cases h:∀ a∈xs,a≤x
    · simp [show ¬∃ a∈xs,x<a from by grind]
    · obtain ⟨a,ha⟩:=Classical.not_forall.mp h
      have bad:∃ b∈xs,x<b:=⟨a,by grind,by grind⟩
      simp [h,bad]
  · change (if (has boolInject).val (false,xs.map (fun a=>decide (x≤a))) then [] else [x])=_
    rw [CandidateLists.has_val]
    by_cases h:∀ a∈xs,x≤a
    · simp [show ¬∃ a∈xs,a<x from by grind]
    · obtain ⟨a,ha⟩:=Classical.not_forall.mp h
      have bad:∃ b∈xs,b<x:=⟨a,by grind,by grind⟩
      simp [h,bad]

private theorem extreme_eq (small : Bool) {xs : List ℕ} {z : ℕ} (hit:z∈xs)
    (best:∀ a∈xs,if small then z≤a else a≤z) : (extreme small).val xs=z := by
  let ys:=xs.flatMap (fun a=>(keepExtreme small).val (xs,a))
  have memT (a : ℕ) : a∈ys ↔ a∈xs ∧ ∀ b∈xs,(if small then a≤b else b≤a) := by
    change _∈List.flatMap _ xs ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,ha⟩
      rw [keep] at ha
      by_cases bh : ∀ b∈xs,(if small then x≤b else b≤x)
      · rw [ite_eq_left bh] at ha
        obtain rfl : a=x := by simpa using ha
        exact ⟨hx,bh⟩
      · rw [ite_eq_right bh] at ha;cases ha
    · rintro ⟨hx,h⟩
      exact ⟨a,hx,by rw [keep,ite_eq_left h];simp⟩
  have hzy:= (memT z).mpr ⟨hit,best⟩
  change ys.headD 0=z
  cases eq:ys with
  | nil=>simp [eq] at hzy
  | cons a rs=>
    have ⟨ha,h⟩:= (memT a).mp (eq ▸ List.Mem.head _)
    have l:=h z hit
    have r:=best a ha
    change a=z
    cases small
    · exact Nat.le_antisymm r l
    · exact Nat.le_antisymm l r

def endRow : Op (List Incidence × ℕ) (ℕ×ℕ) :=
  let js:=(snd.pair fst).comp incidentCols
  (js.comp (extreme true)).pair (js.comp (extreme false))

theorem ends_exact (P : GridInput n m) (v : Fin n) (hit : ∃ e,incident (drawing P) e v) :
    endRow.val (List.ofFn (fun e:Fin m=>((oriented P e).1,index (drawing P) e)),v.val)=
      (first (drawing P) v,last (drawing P) v) := by
  obtain ⟨lo,hi,h⟩:=extremal (drawing P) hit
  exact congrArg₂ Prod.mk (extreme_eq true ((incident_mem P v _).mpr lo)
    (fun a hmem=>(h a ((incident_mem P v a).mp hmem)).1))
    (extreme_eq false ((incident_mem P v _).mpr hi) (fun a hmem=>(h a ((incident_mem P v a).mp hmem)).2))

abbrev Tables := ((List (ℕ×ℕ) × List BinaryOps.N) × (List ℕ × List Edge))

private def zipOne : Op ((List Edge×List ℕ)×ℕ) Incidence :=
  ((snd.pair fst.L).comp (CellRows.get (0,0))).pair ((snd.pair fst.R).comp (CellRows.get 0))

private def combine : Op (List Edge×List ℕ) (List Incidence) :=
  (var.pair (fst.comp (length.comp range))).comp zipOne.mapE

private theorem zip_ok (f : Fin m→Edge) (g : Fin m→ℕ) :
    combine.val (List.ofFn f,List.ofFn g)=List.ofFn (fun e=>(f e,g e)) := by
  change (List.range (List.ofFn f).length).map
    (fun i=>((CellRows.get (0,0)).val (i,List.ofFn f),(CellRows.get 0).val (i,List.ofFn g)))=_
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi:i<m:=by simpa using h
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact congrArg₂ Prod.mk (atIndex f ⟨i,hi⟩ _) (atIndex g ⟨i,hi⟩ _)

abbrev Gather := List Pos × (List Edge × List ℕ)

private def gather : Op Gather Tables :=
  let ends := ((snd.comp combine).pair (fst.comp (length.comp range))).comp endRow.mapE
  (ends.pair (fst.comp (OpMap fst))).pair (snd.R.pair snd.L)

private theorem gather_ok (P : GridInput n m) (nonempty : ∀ v,∃ e,incident (drawing P) e v) :
    let labs:=List.ofFn (fun e=>((lower P e).val,(upper P e).val))
    let js:=List.ofFn (index (drawing P))
    gather.val (List.ofFn (vertex P),labs,js)=
      ((List.ofFn fun v=>(first (drawing P) v,last (drawing P) v),List.ofFn fun v=>BinaryOps.N.mk (row P v)),js,labs) := by
  dsimp only
  let f:=fun e:Fin m=>(oriented P e).1
  let g:=index (drawing P)
  change (((List.range (List.ofFn (vertex P)).length).map (fun v=>endRow.val
    (combine.val (List.ofFn f,List.ofFn g),v)),(List.ofFn (vertex P)).map Prod.fst),(_,_))=_
  rw [zip_ok,List.length_ofFn,List.map_ofFn]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi _
    have lt:i<n:=by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact ends_exact P ⟨i,lt⟩ (nonempty _)

def tables (cmp : Op (Track×Track) Bool) : Op Data Tables :=
  let prep:=prepare BinaryMul.product
  let edgeRows:=prep.R
  (prep.L.pair ((edgeRows.comp (OpMap fst)).pair (edgeRows.comp (indices cmp)))).comp gather

def expected (P : GridInput n m) : Tables :=
  ((List.ofFn fun v=>(first (drawing P) v,last (drawing P) v),List.ofFn fun v=>BinaryOps.N.mk (row P v)),
    List.ofFn (index (drawing P)), List.ofFn (fun e=>((lower P e).val,(upper P e).val)))

theorem tables_value (cmp : Op (Track×Track) Bool) (P : GridInput n m)
    (hcmp : ∀ a b, cmp.val ((oriented P a).2,(oriented P b).2)=before (tracks (drawing P)) a b)
    (cubic : RoutingInput.Cubic P.g) :
    (tables cmp).val (points P,CellRows.edges P)=expected P := by
  let prep:=prepare BinaryMul.product
  have pre := prepare_value BinaryMul.product P (fun _ _=>rfl)
  have degree:=RoutingInput.degree_preserved (represents P) cubic
  have d3:RoutingInput.Cubic (PlaneLayoutDrawing.edges (drawing P)):=fun v=>(Nat.add_comm _ _).trans (degree v)

  change gather.val ((prep.val _).1,((prep.val _).2.map Prod.fst),(indices cmp).val (prep.val _).2)=_
  rw [pre,indices_exact cmp P hcmp,List.map_ofFn]
  exact gather_ok P (has_incident (drawing P) d3)

theorem tables_exact (cmp : Op (Track×Track) Bool) (P : GridInput n m)
    (hcmp : ∀ a b, cmp.val ((oriented P a).2,(oriented P b).2)=before (tracks (drawing P)) a b)
    (cubic : RoutingInput.Cubic P.g) :
    (WordMachine.execute (tables cmp).tm (tape P) []).val=enc (expected P) :=
  ((tables cmp).run _).trans (congrArg enc (tables_value cmp P hcmp cubic))

end MostLikelyDelaunay.CellBars
