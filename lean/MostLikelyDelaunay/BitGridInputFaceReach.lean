-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridFaceContraction
import MostLikelyDelaunay.PlaneEmbeddingOrient

namespace MostLikelyDelaunay.BitGridInputFaceReach

open GridForest GridFaceContraction PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingOrient PlaneEmbeddingOrder
variable {n : ℕ} {F : Type}

theorem dart_mem (es : Edges (Fin n)) (d : Port n) : d ∈ darts es ↔ d∈es ∨ d.swap∈es := by
  rw [darts,List.mem_append]
  constructor
  · rintro (e|r)
    · exact Or.inl e
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp r
      exact Or.inr h
  · rintro (e|r)
    · exact Or.inl e
    · exact Or.inr (List.mem_map.mpr ⟨_,r,rfl⟩)

theorem dart_key (es : Edges (Fin n)) (d : Port n) (hd : d∈darts es) :
    key es d.1=key es d.2 := by
  apply ((correct es).2.2 ..).2
  rcases (dart_mem es d).1 hd with h|h
  · exact .rel _ _ h
  · exact .symm _ _ (.rel _ _ h)

private theorem next_of_rotation {v u a b c : Fin n} (face : Port n → F)
    (diff : a≠b ∧ a≠c ∧ b≠c) (back : u=a ∨ u=b ∨ u=c) (rot : localOrder face v a b c) :
    ∃ w, (w=a ∨ w=b ∨ w=c) ∧ w≠u ∧ face (u,v)=face (v,w) := by
  rcases diff with ⟨ab,ac,bc⟩
  rcases rot with ⟨one,two,three⟩|⟨one,two,three⟩
  · rcases back with rfl|rfl|rfl
    · exact ⟨b,by simp,ab.symm,one⟩
    · exact ⟨c,by simp,bc.symm,two⟩
    · exact ⟨a,by simp,ac,three⟩
  · rcases back with rfl|rfl|rfl
    · exact ⟨c,by simp,ac.symm,one⟩
    · exact ⟨a,by simp,ab,three⟩
    · exact ⟨b,by simp,bc,two⟩

private theorem next {es : Edges (Fin n)} (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {face : Port n → F} (order : FaceOrder face es)
    (d : Port n) (hd : d ∈ darts es) :
    ∃ w, (d.2,w)∈darts es ∧ w≠d.1 ∧ face d=face (d.2,w) := by
  obtain ⟨u,v⟩ := d
  have rev : (v,u)∈atVertex es v := by
    have g := (dart_mem es (u,v)).1 hd
    exact List.mem_filter.mpr ⟨(dart_mem es (v,u)).2 g.symm,by simp⟩
  obtain ⟨a,b,c,ls⟩ := List.length_eq_three.mp (degree v)
  have heads {q : Port n} (h : q∈[a,b,c]) : q.1=v := by
    rw [←ls] at h
    simpa using (List.mem_filter.mp h).2
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨tc,c⟩ := c
  have ha : ta=v := heads (q:=(ta,a)) (by simp)
  have hb : tb=v := heads (q:=(tb,b)) (by simp)
  have hc : tc=v := heads (q:=(tc,c)) (by simp)
  subst ta; subst tb; subst tc
  have nd : (atVertex es v).Nodup := simple.filter _
  rw [ls] at nd rev
  have ne : a≠b ∧ a≠c ∧ b≠c := by simpa [and_assoc] using nd
  have prev : u=a ∨ u=b ∨ u=c := by simpa using rev
  obtain ⟨w,inside,other,same⟩ := next_of_rotation face ne prev (order v _ _ _ ls)
  refine ⟨w,?_,other,same⟩
  have h : (v,w)∈atVertex es v := by simpa [ls] using inside
  exact (List.mem_filter.mp h).1

theorem reach {es : Edges (Fin n)} (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) {face : Port n → F} (order : FaceOrder face es)
    {j : F} (met : ∃ d ∈ darts es, key es d.1=key es v ∧ face d=j) :
    ∃ e∈chordList es v, face e=j ∨ face e.swap=j := by
  classical
  obtain ⟨d,hd,cp,atFace⟩ := met
  let nextD (q : {r : Port n // r∈darts es}) : {r : Port n // r∈darts es} :=
    ⟨(q.val.2,Classical.choose (next degree simple order q.val q.property)),
      (Classical.choose_spec (next degree simple order q.val q.property)).1⟩
  let path (i : ℕ) := (nextD^[i]) (⟨d,hd⟩ : {r : Port n // r∈darts es})
  let pt (i : ℕ) := (path i).val.1
  have hits (i : ℕ) : pt (i+1)=(path i).val.2 := by simp [pt,path,Function.iterate_succ_apply',nextD]
  have noReverse (i : ℕ) : pt (i+2) ≠ pt i := by
    rw [hits (i+1)]
    change ((path (i+1)).val.2≠(path i).val.1)
    have go : path (i+1)=nextD (path i) := Function.iterate_succ_apply' ..
    rw [go]; exact (Classical.choose_spec (next degree simple order (path i).val (path i).property)).2.1
  have colour (i : ℕ) : face (path i).val=j := by
    induction i with
    | zero => exact atFace
    | succ i ih =>
      have go : path (i+1)=nextD (path i) := Function.iterate_succ_apply' ..
      rw [go]
      exact (Classical.choose_spec (next degree simple order (path i).val (path i).property)).2.2.symm.trans ih
  have keypath (i : ℕ) : key es (pt i)=key es v := by
    induction i with
    | zero => exact cp
    | succ i ih =>
      rw [hits]
      exact (dart_key _ _ (path i).property).symm.trans ih
  have turn (i : ℕ) : s(pt i,pt (i+1)) ≠ s(pt (i+1),pt (i+2)) := by
    intro eq
    have h := Sym2.eq_iff.mp eq
    exact noReverse i (by grind)
  obtain ⟨i,_,off⟩ := leaves_forest _ (spanning_forest es).1 pt turn
  let q := (path i).val
  have nos : ¬(graph (splitEdges es).tree).Adj q.1 q.2 := by simpa only [hits,pt] using off
  have nonLoop : q.1 ≠ q.2 := by
    have inD := (dart_mem es q).1 (path i).property
    obtain ⟨a,b⟩ := q
    intro eq; change a=b at eq; subst b
    exact (List.nodup_append.mp simple).2.2 (a,a) (by simpa using inD) (a,a)
      (List.mem_map.mpr ⟨(a,a),by simpa using inD,rfl⟩) rfl
  have keyT : key (splitEdges es).tree q.1=key (splitEdges es).tree v :=
    ((correct _).2.2 ..).2 ((spanning es ..).2 (((correct _).2.2 ..).1 (keypath i)))
  have k2 := ((correct es).2.2 ..).1 (dart_key es q (path i).property)
  have edgeKey : key (splitEdges es).tree q.1=key (splitEdges es).tree q.2 :=
    ((correct _).2.2 ..).2 ((spanning es ..).2 k2)
  have out {a b} (e : (a,b)∈es) (no : (a,b)∉(splitEdges es).tree) : (a,b)∈(splitEdges es).chords := by
    exact (List.mem_append.mp ((partition es).mem_iff.mpr e)).resolve_left no
  rcases (dart_mem es q).1 (path i).property with h|h
  · have cut := out h (fun tr => nos (adj_mem.mpr ⟨nonLoop,Or.inl tr⟩))
    exact ⟨q,List.mem_filter.mpr ⟨cut,by simpa using keyT.symm⟩,Or.inl (colour i)⟩
  · have cut := out h (fun tr => nos (adj_mem.mpr ⟨nonLoop,Or.inr tr⟩))
    exact ⟨q.swap,List.mem_filter.mpr ⟨cut,by simpa using keyT.symm.trans edgeKey⟩,Or.inr (colour i)⟩

end MostLikelyDelaunay.BitGridInputFaceReach
