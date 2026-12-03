-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingInput
import MostLikelyDelaunay.PlaneEmbeddingOrder

namespace MostLikelyDelaunay.PlaneEmbeddingPorts

open PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingOrder GridForest

private theorem keys (T : Edges (Fin n)) (e : Port n) (diff : ¬Reach T e.1 e.2) (z : Fin n) :
    key (e::T) z=rename (key T e.1) (key T e.2) (key T z) := by
  have ne : key T e.1≠key T e.2 := fun h => diff (((correct T).2.2 ..).mp h)
  simp only [key,splitEdges,show representative (splitEdges T).rules e.1≠representative (splitEdges T).rules e.2 from ne,
    ite_false,representative]

theorem invariant (es T : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup)
    (F : Forest T) (v : Fin n) (P : Component n) (H : (build (seed es) T)[v]=some P) :
    (tips P).Nodup ∧ ∀ d∈tips P,d∈darts es ∧ fresh T d ∧ key T v=key T d.1 := by
  induction F generalizing v P with
  | nil =>
    simp [build] at H; subst P
    rw [seed_tips _ _ (degree v)]
    constructor
    · exact simple.filter _
    · intro d h
      obtain ⟨has,atv⟩ := List.mem_filter.mp h
      refine ⟨has,by simp [fresh],?_⟩
      exact (beq_iff_eq.mp atv).symm
  | join e T ft apart ih =>
    let f:=key T
    have diff : f e.1≠f e.2 := fun h => apart (((correct T).2.2 ..).mp h)
    by_cases take : f v=f e.1 ∨ f v=f e.2
    · have test : key T v=key T e.1 ∨ key T v=key T e.2 := take
      simp [build,test] at H
      cases l : (build (seed es) T)[e.1.val] with
      | none => simp [l] at H
      | some L =>
        cases r : (build (seed es) T)[e.2.val] with
        | none => simp [l,r] at H
        | some R =>
          have j : join e e.swap L R=some P := by simpa [l,r] using H
          obtain ⟨nl,sl⟩ := ih _ _ l
          obtain ⟨nr,sr⟩ := ih _ _ r
          have disj : Disjoint (tips L) (tips R) := Multiset.disjoint_left.mpr (fun {d} a b =>
            diff ((sl d a).2.2.trans (sr d b).2.2.symm))
          have eq := (join_spec _ _ _ _ _ j).1
          have nd : (tips P+{e}+{e.swap}).Nodup := eq ▸ Multiset.nodup_add.mpr ⟨nl,nr,disj⟩
          obtain ⟨npa,_,noB⟩:=Multiset.nodup_add.mp nd
          obtain ⟨np,_,noA⟩:=Multiset.nodup_add.mp npa
          refine ⟨np,?_⟩
          intro d hd
          have da : d≠e := fun eq => Multiset.disjoint_left.mp noA hd (by simp [eq])
          have db : d.swap≠e := by
            intro same
            have y : d=e.swap := by simpa using congrArg Prod.swap same
            exact Multiset.disjoint_left.mp noB (Multiset.mem_add.mpr (.inl hd)) (by simp [y])
          have dOld : d∈tips L+tips R := eq ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hd)))
          obtain ⟨inEs,fr,origin⟩ : d∈darts es ∧ fresh T d ∧ (f d.1=f e.1 ∨ f d.1=f e.2) := by
            rcases Multiset.mem_add.mp dOld with a|b
            · have k := sl _ a; exact ⟨k.1,k.2.1,.inl k.2.2.symm⟩
            · have k := sr _ b; exact ⟨k.1,k.2.1,.inr k.2.2.symm⟩
          refine ⟨inEs,⟨by simpa [da] using fr.1,by simpa [db] using fr.2⟩,?_⟩
          rw [keys _ _ apart,keys _ _ apart,rename_eq]
          change f v=f d.1 ∨ f v=f e.1 ∧ f d.1=f e.2 ∨ f v=f e.2 ∧ f d.1=f e.1
          grind
    · have test : ¬(key T v=key T e.1 ∨ key T v=key T e.2) := take
      simp [build,test] at H
      obtain ⟨np,s⟩ := ih _ _ H
      refine ⟨np,?_⟩
      intro d hd
      have k:=s d hd
      have da : d≠e := fun eq => take (.inl (eq ▸ k.2.2))
      have db : d.swap≠e := by
        intro same
        have y : d=e.swap := by simpa using congrArg Prod.swap same
        rw [y] at k; exact take (.inr k.2.2)
      refine ⟨k.1,⟨by simpa [da] using k.2.1.1,by simpa [db] using k.2.1.2⟩,?_⟩
      rw [keys _ _ apart,keys _ _ apart,k.2.2]

private theorem trace_tips (x : PlaneEmbeddingXor.Row (n+1)) (b : Branch (Fin n) (Port n)) :
    (↑(trace x b) : Multiset (Port n))=ports b := by
  induction b with
  | tip _ => rfl
  | node v l r hl hr =>
    simp only [trace,ports]
    split
    · change (↑(trace x r) : Multiset (Port n)) + (↑(trace x l) : Multiset (Port n))=_
      rw [hl,hr,add_comm]
    · change (↑(trace x l) : Multiset (Port n)) + (↑(trace x r) : Multiset (Port n))=_
      rw [hl,hr]

theorem perimeter_tips (x : PlaneEmbeddingXor.Row (n+1)) (P : Component n) :
    (↑(perimeter x P) : Multiset (Port n))=tips P := by
  unfold perimeter tips
  split
  · change (↑(trace x P.2) : Multiset (Port n)) + (↑(trace x P.1) : Multiset (Port n))=_
    rw [trace_tips,trace_tips,add_comm]
  · change (↑(trace x P.1) : Multiset (Port n)) + (↑(trace x P.2) : Multiset (Port n))=_
    rw [trace_tips,trace_tips]

theorem all_chords {es : Edges (Fin n)} {v : Fin n} {P : Component n}
    (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup)
    (H : (blocks es)[v]=some P) (ds : List (Port n)) (eq : (↑ds : Multiset (Port n))=tips P) :
    ds.Nodup ∧ ∀ d∈ds,∃ e∈chordList es v,d=e ∨ d=e.swap := by
  obtain ⟨nd,s⟩ := invariant es _ degree simple (correct es).1 _ _ H
  have unique : (↑ds : Multiset (Port n)).Nodup := eq.symm ▸ nd
  refine ⟨unique,?_⟩
  intro d hd
  have hd' : d∈tips P := eq ▸ (show d∈(↑ds : Multiset (Port n)) from hd)
  obtain ⟨has,fr,cls⟩ := s _ hd'
  rcases List.mem_append.mp has with hd|rev
  · have cut : d∈(splitEdges es).chords :=
      (List.mem_append.mp ((partition es).mem_iff.mpr hd)).resolve_left fr.1
    exact ⟨d,List.mem_filter.mpr ⟨cut,by simpa using cls⟩,.inl rfl⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp rev
    have cut : e∈(splitEdges es).chords :=
      (List.mem_append.mp ((partition es).mem_iff.mpr he)).resolve_left (by simpa using fr.2)
    have conn := (spanning es e.1 e.2).mpr (.rel _ _ he)
    have labels : key (splitEdges es).tree e.1=key (splitEdges es).tree e.2 := ((correct (splitEdges es).tree).2.2 ..).mpr conn
    exact ⟨e,List.mem_filter.mpr ⟨cut,by simpa using cls.trans labels.symm⟩,.inr rfl⟩

private theorem port_count (b : Branch V D) : (ports b).card=(vertices b).card+1 := by
  induction b with
  | tip _ => rfl
  | node v l r hl hr => simp [ports,vertices,hl,hr]; omega

theorem perimeter_length (x : PlaneEmbeddingXor.Row (n+1)) (P : Component n) :
    (perimeter x P).length=(nodes P).card+2 := by
  have h:=congrArg Multiset.card (perimeter_tips x P)
  simp only [Multiset.coe_card,tips,Multiset.card_add,port_count] at h
  simp only [nodes,Multiset.card_add]
  omega

def localVertices (es : Edges (Fin n)) (v : Fin n) := Finset.univ.filter (fun u => key es u=key es v)

theorem original_vertices (es : Edges (Fin n)) (v : Fin n) (P : Component n) (H : (blocks es)[v]=some P) :
    (nodes P).card=(localVertices es v).card := by
  have uniq:=PlaneEmbeddingSize.no_duplicated_vertices es v P H
  let s : Finset (Fin n):=⟨nodes P,uniq⟩
  have eq : s=localVertices es v := by
    ext u
    change u∈nodes P ↔ _
    rw [←Multiset.count_pos,PlaneEmbeddingSize.vertices_exact _ _ (correct es).1 v P H u]
    have reach : key (splitEdges es).tree u=key (splitEdges es).tree v ↔ key es u=key es v :=
      ((correct (splitEdges es).tree).2.2 u v).trans ((spanning es ..).trans ((correct es).2.2 u v).symm)
    rw [if_congr reach rfl rfl]
    by_cases eq : key es u=key es v <;> simp [localVertices,eq]
  exact congrArg Finset.card eq

end MostLikelyDelaunay.PlaneEmbeddingPorts
