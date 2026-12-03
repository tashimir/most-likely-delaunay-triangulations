-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutGrid

namespace MostLikelyDelaunay.PlaneLayoutGridTables

open RoutingInput FaceCost FaceCost.Code PlaneLayoutGrid

abbrev Entry := ℚ × (ℚ × ℚ)
abbrev Input := List Entry × List Entry
def vertex (P : GridInput n m) (v : Fin n) : Entry := (v.val,P.x v,P.y v)
def edge (P : GridInput n m) (e : Fin m) : Entry := (e.val,(P.g e).1.val,(P.g e).2.val)
def input (P : GridInput n m) : Input := (List.ofFn (vertex P),List.ofFn (edge P))

def strideC : Code Input ℚ :=
  add (constC 1) (compose (PlaneLayoutTables.extremes false) (mapWith fstC (left (right sndC))))

theorem stride_exact (P : GridInput n m) : strideC.val (input P)=(stride P:ℚ) := by
  let xs := List.ofFn fun v => (P.x v:ℚ)
  have tab : ((input P).1.map (fun p => p.2.1))=xs := by simp [input,vertex,xs,List.map_ofFn,Function.comp_def]
  change 1+((input P).1.map (fun p => p.2.1)).max?.getD 0=_
  rw [tab]; unfold stride; push_cast
  apply congrArg (1+·)
  by_cases he : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup Finset.univ he P.x
    have h : xs.max?=some (P.x v:ℚ) := by
      refine List.max?_eq_some_iff.mpr ⟨List.mem_ofFn.mpr ⟨v,rfl⟩,?_⟩
      intro q hq; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact_mod_cast ((Finset.le_sup (f:=P.x) (Finset.mem_univ i)).trans hv.le)
    rw [h,hv]; rfl
  · have emp : (Finset.univ : Finset (Fin n))=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have nl : xs=[] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro q mem; obtain ⟨i,_⟩ := List.mem_ofFn.mp mem
      exact he ⟨i,Finset.mem_univ _⟩)
    simp [nl,emp]

def findV : Code (ℚ × List Entry) Entry :=
  optionC (findWith sndC (eqQ (left fstC) (left sndC))) (constC (0,0,0)) sndC

theorem find_vertex (P : GridInput n m) (v : Fin n) : findV.val (v.val,(input P).1)=vertex P v := by
  let ys := (input P).1
  let find := findWith (sndC : Code (ℚ × List Entry) _) (eqQ (left fstC) (left sndC))
  have lookup : find.val ((v.val:ℚ),ys) = ys.find? (fun z => decide ((v.val:ℚ)=z.1)) := findWith_val ..
  have mem : vertex P v∈ys := List.mem_ofFn.mpr ⟨v,rfl⟩
  have exactHit : ys.find? (fun z => decide ((v.val:ℚ)=z.1))=some (vertex P v) := by
    cases h : ys.find? (fun z => decide ((v.val:ℚ)=z.1)) with
    | none => exact False.elim ((List.find?_eq_none.mp h _ mem) (by simp [vertex]))
    | some found =>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some h)
      have id := List.find?_some (p:=fun z : Entry => decide ((v.val:ℚ)=z.1)) h
      change decide ((v.val:ℚ)=i.val)=true at id
      have eq : v=i := Fin.ext (by exact_mod_cast of_decide_eq_true id)
      rw [eq]
  have exactCode := lookup.trans exactHit
  unfold findV; dsimp only [optionC]
  rw [show (findWith sndC (eqQ (left fstC) (left sndC))).val ((v.val:ℚ),(input P).1)=some (vertex P v) from exactCode]
  rfl

def rowC [Width A] (s : Code A ℚ) (z : Code A Entry) :=
  add (mul s (right (right z))) (left (right z))

abbrev Record := PlaneLayoutColumnCost.Row × (ℚ × ℚ)
def edgeRecord : Code (Input × Entry) Record :=
  let verts := left fstC
  let s := compose strideC fstC
  let i := left (right sndC)
  let j := right (right sndC)
  let v := compose findV (pair i verts)
  let w := compose findV (pair j verts)
  let h := rowC s v
  let k := rowC s w
  let a := pair h (left (right v))
  let b := pair k (left (right w))
  let test := ltQ h k
  pair (pair (left sndC) (ifC test (pair a b) (pair b a))) (ifC test (pair i j) (pair j i))

theorem edge_record (P : GridInput n m) (e : Fin m) :
    edgeRecord.val (input P,edge P e)=
      (PlaneLayoutColumnCost.row (drawing P) e,(((lower P e).val:ℚ),((upper P e).val:ℚ))) := by
  let i := (P.g e).1; let j := (P.g e).2
  let tab := (input P).1
  let s := strideC.val (input P)
  let v := findV.val ((i.val:ℚ),tab); let w := findV.val ((j.val:ℚ),tab)
  let hv := s*v.2.2+v.2.1; let hw := s*w.2.2+w.2.1
  change (((e.val:ℚ),if decide (hv<hw) then ((hv,v.2.1),(hw,w.2.1)) else ((hw,w.2.1),(hv,v.2.1))),
    if decide (hv<hw) then ((i.val:ℚ),(j.val:ℚ)) else ((j.val:ℚ),(i.val:ℚ)))=_
  have ve : v=vertex P i := find_vertex P i; have we : w=vertex P j := find_vertex P j
  have vv : hv=(row P i:ℚ) := by dsimp only [hv]; rw [ve,show s=(stride P:ℚ) from stride_exact P]; simp [vertex,row]
  have ww : hw=(row P j:ℚ) := by dsimp only [hw]; rw [we,show s=(stride P:ℚ) from stride_exact P]; simp [vertex,row]
  rw [vv,ww,ve,we]
  by_cases h : row P (P.g e).1 < row P (P.g e).2 <;>
    simp [PlaneLayoutColumnCost.row,drawing,lower,upper,i,j,vertex,h]

def vertices : Code Input (List (ℚ×ℚ)) :=
  mapWith fstC (pair (left sndC) (rowC (compose strideC fstC) sndC))
def allEdges : Code Input (List Record) := mapWith sndC edgeRecord
def program : Code Input (PlaneLayoutTables.Input × List (ℚ×ℚ)) :=
  pair (pair vertices (mapWith allEdges (left sndC))) (mapWith allEdges (right sndC))

theorem prepare_exact (P : GridInput n m) :
    program.val (input P)=(PlaneLayoutTables.input (drawing P),
      List.ofFn (fun e => (((lower P e).val:ℚ),((upper P e).val:ℚ)))) := by
  have v : vertices.val (input P)=(PlaneLayoutTables.input (drawing P)).1 := by
    change (List.ofFn (vertex P)).map (fun z => (z.1,strideC.val (input P)*z.2.2+z.2.1))=_
    rw [stride_exact,List.map_ofFn]; apply congrArg List.ofFn; funext i
    change ((i.val:ℚ),(stride P:ℚ)*P.y i+P.x i)=((i.val:ℚ),(row P i:ℚ))
    simp [row]
  have e := congrArg List.ofFn (funext (edge_record P))
  change ((vertices.val (input P),(allEdges.val (input P)).map Prod.fst),(allEdges.val (input P)).map Prod.snd) = _
  have eq : allEdges.val (input P) = List.ofFn (fun e => (PlaneLayoutColumnCost.row (drawing P) e,
      (((lower P e).val:ℚ),((upper P e).val:ℚ)))) := by
    change (List.ofFn (edge P)).map (fun r => edgeRecord.val (input P,r))=_
    rw [List.map_ofFn]; exact e
  rw [v,eq,List.map_ofFn,List.map_ofFn]
  change ((_,List.ofFn (PlaneLayoutColumnCost.row (drawing P))),_)=_
  rw [List.ofFn_eq_map (f:=PlaneLayoutColumnCost.row (drawing P))]; rfl

end MostLikelyDelaunay.PlaneLayoutGridTables
