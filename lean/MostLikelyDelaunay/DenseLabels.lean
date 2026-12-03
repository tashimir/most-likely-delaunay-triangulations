-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.IncidenceWriter

namespace MostLikelyDelaunay.DenseLabels
open GridEdgeListProducer GridSparseLabels GridSparseLabelBits IncidenceWriter

def rename (f : ℕ→ℕ) (es : List Arc) := es.map (fun e=>(f e.1,f e.2))

theorem as_ranks (es : List Arc) : dense es=rename (names es).idxOf es := by
  rw [dense,(compressed es).1]
  let f (p : Arc) := ((names es).idxOf p.1,(names es).idxOf p.2)
  change (es.attach.map (ends es)).map _=es.map f
  rw [List.map_map]
  change es.attach.map (f ∘ Subtype.val)=es.map f
  rw [←List.map_map,List.attach_map_subtype_val]

private theorem fields_renamed (f : ℕ→ℕ) (es : List Arc) : fields (rename f es)=(fields es).map f := by
  induction es with
  | nil=>rfl
  | cons a es ih=>change _::_::_=_::_::_;exact congrArg (fun ys=>f a.1::f a.2::ys) ih

private theorem unique {xs : List ℕ} {x y : ℕ} (hx:x∈xs) (hy:y∈xs) (eq:xs.idxOf x=xs.idxOf y) : x=y := by
  let ix:Fin xs.length:=⟨xs.idxOf x,List.idxOf_lt_length_of_mem hx⟩
  let iy:Fin xs.length:=⟨xs.idxOf y,List.idxOf_lt_length_of_mem hy⟩
  have a:xs.get ix=x:=xs.getElem_idxOf _
  have b:xs.get iy=y:=xs.getElem_idxOf _
  exact a.symm.trans ((congrArg xs.get (Fin.ext eq)).trans b)

private theorem dedup (f : ℕ→ℕ) (xs : List ℕ)
    (inj : ∀ a∈xs,∀ b∈xs,f a=f b→a=b) : (xs.map f).dedup=xs.dedup.map f := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have tailEq:=ih (fun u hu v hv=>inj u (.tail _ hu) v (.tail _ hv))
    by_cases h:a∈xs
    · simp [List.dedup_cons_of_mem h,List.dedup_cons_of_mem (List.mem_map_of_mem (f:=f) h),tailEq]
    · have hn:f a∉xs.map f:=by
        intro mem
        obtain ⟨b,hb,eq⟩:=List.mem_map.mp mem
        exact h (inj b (.tail _ hb) a List.mem_cons_self eq ▸ hb)
      simp [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem hn,tailEq]

private theorem dense_names (es : List Arc) : names (dense es)=(names es).map (names es).idxOf := by
  change (fields (dense es)).dedup=_
  rw [as_ranks,fields_renamed]
  apply dedup
  intro x hx y hy
  exact unique (List.mem_dedup.mpr hx) (List.mem_dedup.mpr hy)

private theorem rank (f : ℕ→ℕ) (x : ℕ) (xs : List ℕ)
    (sep : ∀ y∈xs,f y=f x→y=x) : (xs.map f).idxOf (f x)=xs.idxOf x := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>
    by_cases eq:y=x
    · subst y;simp
    · have diff:f x≠f y:=fun h=>eq (sep _ List.mem_cons_self h.symm)
      have rest:=ih (fun z hz=>sep z (.tail _ hz))
      simp [eq,Ne.symm diff,rest]

theorem idempotent (es : List Arc) : order (dense es)=order es ∧ dense (dense es)=dense es := by
  constructor
  · simp [order,(compressed (dense es)).1,(compressed es).1,dense_names]
  · rw [as_ranks (dense es),dense_names,as_ranks es]
    simp only [rename,List.map_map]
    apply List.map_congr_left
    intro e he
    have both (x : ℕ) (hx:x∈names es) : ((names es).map (names es).idxOf).idxOf ((names es).idxOf x)=(names es).idxOf x :=
      rank _ x _ (fun y hy=>unique hy hx)
    exact Prod.ext (both _ ((names_exact ..).2 ⟨e,he,.inl rfl⟩)) (both _ ((names_exact ..).2 ⟨e,he,.inr rfl⟩))

def rankWord (es : List Arc) := (fields es).flatMap (fun i=>List.replicate i true++[false])

theorem rank_length (es : List Arc) : (rankWord (dense es)).length≤2*es.length*(2*es.length+1) := by
  have names_le:=(GridSparseLabels.compact es).2
  rw [as_ranks,rankWord,fields_renamed]
  have each (xs : List ℕ) (sub : ∀ x∈xs,x∈names es) :
      ((xs.map (names es).idxOf).flatMap (fun i=>List.replicate i true++[false])).length≤xs.length*(2*es.length+1) := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      have small:=List.idxOf_lt_length_of_mem (sub a List.mem_cons_self)
      have rest:=ih (fun x hx=>sub x (.tail _ hx))
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      rw [Nat.add_one_mul xs.length]
      omega
  have len : ∀ l : List Arc,(fields l).length=2*l.length := by
    intro l;induction l with
    | nil=>rfl
    | cons a l ih=>simp [fields] at ih ⊢;omega
  exact (each (fields es) (fun x hx=>List.mem_dedup.mpr hx)).trans_eq (by rw [len])

end MostLikelyDelaunay.DenseLabels
