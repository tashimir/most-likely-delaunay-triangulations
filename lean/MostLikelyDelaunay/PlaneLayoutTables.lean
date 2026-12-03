-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutColumnCost

namespace MostLikelyDelaunay.PlaneLayoutTables

open RoutingInput FaceCost FaceCost.Code PlaneLayoutSegments PlaneLayoutDrawing PlaneLayoutColumnCost

abbrev Input := List (ℚ × ℚ) × List Row
def input (P : Drawing n m) : Input :=
  (List.ofFn fun v => ((v.val:ℚ),(P.row v:ℚ)),(List.finRange m).map (row P))

private theorem prefix_width (xs : List Bool) : width (xs.takeWhile (!·))≤width xs := by
  induction xs with
  | nil => exact le_rfl
  | cons b bs ih =>
    cases b
    · change 1+1+width (bs.takeWhile (!·))≤1+1+width bs; omega
    · change 1≤1+1+width bs; omega

def prefixC : Code (List Bool) (List Bool) :=
  ⟨fun xs => xs.takeWhile (!·),fun xs => width xs+2,.plus (.times (.k 2) .var) (.k 2),
   fun xs => by have := prefix_width xs; change _ ≤ 2*width xs+2; omega⟩

def position : Code (ℚ × List Row) ℚ := compose OrthogonalCost.lengthC (compose prefixC
  (mapWith sndC (eqQ (left fstC) (left sndC))))
def ranks : Code Input (List (Row×ℚ)) :=
  mapWith sndC (pair sndC (compose position (pair (left sndC) (compose (compose columnCode sndC) fstC))))

private theorem prefix_index (P : Drawing n m) (e : Fin m) (xs : List (Fin m)) :
    position.val ((e.val:ℚ),xs.map (row P))=(xs.idxOf e:ℚ) := by
  change ((((xs.map (row P)).map fun a => decide ((e.val:ℚ)=a.1)).takeWhile (!·)).length:ℚ)=(xs.idxOf e:ℚ)
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : e=f
    · subst f; simp [row]
    · have ne : (e.val:ℚ)≠f.val := by exact_mod_cast (fun eq => h (Fin.ext eq))
      simp only [List.map_cons,List.idxOf_cons,row,ne,decide_false,List.takeWhile_cons,
        Bool.not_false,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      simp [Ne.symm h] at ih ⊢
      exact ih

theorem ranks_exact (P : Drawing n m) :
    ranks.val (input P)=(List.finRange m).map (fun e => (row P e,(index P e:ℚ))) := by
  change ((List.finRange m).map (row P)).map (fun r => (r,position.val (r.1,columnCode.val ((input P).2))))=_
  dsimp only [input]; rw [column_exact,List.map_map]
  apply List.map_congr_left
  intro e he
  change (row P e,position.val ((e.val:ℚ),_))=_
  rw [prefix_index]; rfl

def boolOr [Width A] (l r : Code A Bool) := ifC l (constC true) r

def localCols : Code (ℚ×List (Row×ℚ)) (List ℚ) :=
  let keep := CatalogueLists.filterWith sndC (boolOr (eqQ (left fstC) (low (left sndC)))
    (eqQ (left fstC) (high (left sndC))))
  mapWith keep (right sndC)

def extremes (lower : Bool) : Code (List ℚ) ℚ where
  val xs := if lower then xs.min?.getD 0 else xs.max?.getD 0
  cost xs := (xs.length+1)*(arithP.atN (width xs+1)+width xs+5)
  cap := .plus (.plus .var (.k 1)) (.times (.plus .var (.k 1)) (.plus
    (.comp arithP (.plus .var (.k 1))) (.plus .var (.k 5))))
  valid xs := by
    have w : width (if lower then xs.min?.getD 0 else xs.max?.getD 0) ≤ width xs+1 := by
      cases lower
      · cases h : xs.max? with
        | none => change 1≤_; omega
        | some q =>
          change width q ≤ _
          exact (width_le_of_mem (List.max?_mem h)).trans (by omega)
      · cases h : xs.min? with
        | none => change 1≤_; omega
        | some q =>
          change width q ≤ _
          exact (width_le_of_mem (List.min?_mem h)).trans (by omega)
    exact Nat.add_le_add w (Nat.mul_le_mul_right _ (Nat.add_le_add_right (length_le_width xs) 1))

private def order (P : Drawing n m) :=
  PlaneLayoutOrder.layout (tracks P).high (before (tracks P)) (List.finRange m)
private def atVertex (P : Drawing n m) (v : Fin n) := localCols.val (P.row v,ranks.val (input P))

theorem local_mem (P : Drawing n m) (rows : Function.Injective P.row) (v : Fin n) (q : ℚ) :
    q ∈ atVertex P v ↔ ∃ e, incident P e v ∧ (index P e:ℚ)=q := by
  unfold atVertex; rw [ranks_exact]
  let pred : Code ((ℚ × List (Row × ℚ)) × (Row × ℚ)) Bool :=
    boolOr (eqQ (left fstC) (low (left sndC))) (eqQ (left fstC) (high (left sndC)))
  let rs := (List.finRange m).map (fun e => (row P e,(index P e:ℚ)))
  change q ∈ ((CatalogueLists.filterWith sndC pred).val ((P.row v:ℚ),rs)).map Prod.snd ↔ _
  rw [CatalogueLists.filter_val,List.mem_map]
  have test (e : Fin m) :
      pred.val (((P.row v:ℚ),rs),(row P e,(index P e:ℚ)))=true ↔ incident P e v := by
    change (if decide ((P.row v:ℚ)=P.row (P.lo e)) then true else
      decide ((P.row v:ℚ)=P.row (P.hi e)))=true ↔ P.lo e=v ∨ P.hi e=v
    by_cases h : v=P.lo e <;> by_cases k : v=P.hi e <;> simp [rows.eq_iff,h,k,eq_comm]
  constructor
  · rintro ⟨r,mem,eq⟩
    obtain ⟨mem,h⟩ := List.mem_filter.mp mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨e,(test e).mp h,eq⟩
  · rintro ⟨e,inc,rfl⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,List.mem_finRange _,rfl⟩,(test e).mpr inc⟩,rfl⟩

theorem field_exact (P : Drawing n m) (rows : Function.Injective P.row) (v : Fin n)
    (nonempty : ∃ e,incident P e v) :
    (extremes true).val (atVertex P v)=(first P v:ℚ) ∧ (extremes false).val (atVertex P v)=(last P v:ℚ) := by
  obtain ⟨lo,hi,all⟩ := extremal P nonempty
  have mem {j : ℕ} (h : j∈cols P v) : (j:ℚ)∈atVertex P v := by
    obtain ⟨e,i,rfl⟩ := (mem_cols P).mp h
    exact (local_mem P rows v _).mpr ⟨e,i,rfl⟩
  have hmin : (atVertex P v).min?=some (first P v:ℚ) := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨mem lo,?_⟩; intro q h
    obtain ⟨e,i,rfl⟩ := (local_mem P rows v _).mp h
    exact_mod_cast (all _ ((mem_cols P).mpr ⟨e,i,rfl⟩)).1
  have hmax : (atVertex P v).max?=some (last P v:ℚ) := by
    apply List.max?_eq_some_iff.mpr
    refine ⟨mem hi,?_⟩; intro q h
    obtain ⟨e,i,rfl⟩ := (local_mem P rows v _).mp h
    exact_mod_cast (all _ ((mem_cols P).mpr ⟨e,i,rfl⟩)).2
  change (atVertex P v).min?.getD 0=_ ∧ (atVertex P v).max?.getD 0=_
  rw [hmin,hmax]; exact ⟨rfl,rfl⟩

def ends (lower : Bool) : Code Input (List ℚ) :=
  mapWith fstC (compose (extremes lower) (compose localCols (pair (right sndC) (compose ranks fstC))))
def edgeCols : Code Input (List (ℚ×ℚ)) := mapWith ranks (pair (left (left sndC)) (right sndC))
def program : Code Input OrthogonalCost.Input := pair (pair (ends true) (ends false)) (pair fstC edgeCols)

theorem table_exact (P : Drawing n m) (rows : Function.Injective P.row) (cubic : Cubic (edges P)) :
    program.val (input P) = OrthogonalCost.data (bars P) := by
  have one v := field_exact P rows v (has_incident P cubic v)
  have lowE : (ends true).val (input P)=List.ofFn (fun v => (first P v:ℚ)) := by
    change ((input P).1.map fun z => (extremes true).val (localCols.val (z.2,ranks.val (input P))))=_
    simp only [input,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext fun v => (one v).1)
  have hiE : (ends false).val (input P)=List.ofFn (fun v => (last P v:ℚ)) := by
    change ((input P).1.map fun z => (extremes false).val (localCols.val (z.2,ranks.val (input P))))=_
    simp only [input,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext fun v => (one v).2)
  have e : edgeCols.val (input P)=List.ofFn (fun e => ((e.val:ℚ),(index P e:ℚ))) := by
    change (ranks.val (input P)).map (fun r => (r.1.1,r.2))=_
    rw [ranks_exact,List.map_map,List.ofFn_eq_map]; rfl
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk lowE hiE) (congrArg₂ Prod.mk rfl e)

end MostLikelyDelaunay.PlaneLayoutTables
