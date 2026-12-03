-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingStars
import MostLikelyDelaunay.GridEdgeListProducer

namespace MostLikelyDelaunay.PlaneEmbeddingProducer

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingOrder PlaneEmbeddingStars GridForest GridEdgeListProducer

def output (x : Row (n+1)) (P : Component n) := orders x (peer P.2) P.1 ++ orders x (peer P.1) P.2

theorem peer_neighbour (b : Branch (Fin n) (Port n)) : peer b=(neighbour b).val := by cases b <;> rfl

def projected (l : List (ℕ × List ℕ)) := (↑(l.map Prod.fst) : Multiset ℕ)

private theorem vertex_rows (x : Row (n+1)) (b : Branch (Fin n) (Port n)) (p : ℕ) :
    projected (orders x p b)=(vertices b).map Fin.val := by
  induction b generalizing p with
  | tip _ => rfl
  | node v l r hl hr =>
    simp only [orders,projected,List.map_cons,List.map_append,vertices,Multiset.map_add,Multiset.map_singleton]
    change {v.val}+(projected (orders x v.val l)+projected (orders x v.val r))=_
    rw [hl,hr,add_assoc]

theorem output_keys (x : Row (n+1)) (P : Component n) :
    projected (output x P)=(nodes P).map Fin.val := by
  unfold output projected
  rw [List.map_append]
  change projected (orders x (peer P.2) P.1)+projected (orders x (peer P.1) P.2)=_
  rw [vertex_rows,vertex_rows,nodes,Multiset.map_add]

theorem lookup_of_member (rows : Rotation) (nd : (rows.map Prod.fst).Nodup) {v ls} (h : (v,ls)∈rows) :
    rows.lookup v=some ls := by
  induction rows with
  | nil => simp at h
  | cons e rows ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst e;simp
    · obtain ⟨hne,un⟩ := List.nodup_cons.mp nd
      have distinct : e.1≠v := fun eq => hne (eq ▸ List.mem_map.mpr ⟨(v,ls),mem,rfl⟩)
      obtain ⟨a,b⟩:=e
      have no : (v==a)=false := by apply beq_eq_false_iff_ne.mpr;exact Ne.symm distinct
      simp [List.lookup,no,ih un mem]

theorem output_nodup (es : Edges (Fin n)) (v : Fin n) (P : Component n) (hp : (blocks es)[v]=some P)
    (x : Row (n+1)) : ((output x P).map Prod.fst).Nodup := by
  change (projected (output x P)).Nodup
  rw [output_keys]
  exact (PlaneEmbeddingSize.no_duplicated_vertices _ _ _ hp).map Fin.val_injective

theorem cyclic_steps (a b c : ℕ) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    nextTo [a,b,c] a=b ∧ nextTo [a,b,c] b=c ∧ nextTo [a,b,c] c=a := by
  simp [nextTo,ab,ac,bc]

theorem different (es : Edges (Fin n)) (simple : (darts es).Nodup) (v p a b : Fin n)
    (ok : incident es v p a b) : p.val≠a.val ∧ p.val≠b.val ∧ a.val≠b.val := by
  have nd : (↑(atVertex es v) : Multiset (Port n)).Nodup := simple.filter _
  rw [ok] at nd
  change [(v,p),(v,a),(v,b)].Nodup at nd
  simpa [Fin.val_inj,ne_eq,and_assoc] using nd

def incidence (rs : Rotation) (a b c : Fin n) :=
  nextTo ((rs.lookup b.val).getD []) a.val=c.val

private theorem follows (es : Edges (Fin n)) (simple : (darts es).Nodup)
    (rs : Rotation) (unique : (rs.map Prod.fst).Nodup)
    (x : Row (n+1)) (face : Port n → F) (p : Fin n) (b : Branch (Fin n) (Port n))
    (stars : PlaneEmbeddingStars.Free es p b) (sub : ∀ row∈orders x p.val b,row∈rs)
    (constant : ∀ u v w : Fin n,incidence rs u v w → u.val∈rs.map Prod.fst → v.val∈rs.map Prod.fst →
        (u,v)∈darts es → face (u,v)=face (v,w))
    (allFrom : ∀ u v : Fin n,(v.val∈rs.map Prod.fst) → (u,v)∈darts es → u.val∈rs.map Prod.fst) :
    Fits face x p b := by
  induction b generalizing p with
  | tip d => exact stars
  | node v l r hl hr =>
    obtain ⟨loc,lo,ro⟩:=stars
    obtain ⟨pa,pb,ab⟩:=different es simple _ _ _ _ loc
    let a:=neighbour l
    let b:=neighbour r
    let ns := if readBit _ x v.castSucc then [p.val,b.val,a.val] else [p.val,a.val,b.val]
    have head : (v.val,ns)∈rs := sub _ (by simp [orders,ns,a,b,peer_neighbour])
    have known := lookup_of_member rs unique head
    have vv : v.val∈rs.map Prod.fst := List.mem_map.mpr ⟨_,head,rfl⟩
    have membership (z : Fin n) (h : z=p ∨ z=a ∨ z=b) : (z,v)∈darts es := by
      have out : (v,z)∈(↑(atVertex es v) : Multiset (Port n)) := by
        rw [loc];rcases h with rfl|rfl|rfl <;> simp [a,b]
      have d := (List.mem_filter.mp (show (v,z)∈atVertex es v from out)).1
      rcases List.mem_append.mp d with i|j
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(v,z),i,rfl⟩)
      · obtain ⟨e,he,hz⟩ := List.mem_map.mp j
        have eq : e=(z,v) := by simpa using congrArg Prod.swap hz
        exact List.mem_append_left _ (eq ▸ he)
    have transfer (u w : Fin n) (h : u=p ∨ u=a ∨ u=b) (k : nextTo ns u.val=w.val) : face (u,v)=face (v,w) := by
      have d:=membership u h
      exact constant u v w (by simpa only [incidence,known,Option.getD_some] using k) (allFrom u v vv d) vv d
    refine ⟨?_,?_,?_⟩
    · cases bit : readBit _ x v.castSucc with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have c:=cyclic_steps p.val a.val b.val pa pb ab
        exact ⟨transfer p a (.inl rfl) (by simpa [ns,bit] using c.1),transfer a b (.inr (.inl rfl)) (by simpa [ns,bit] using c.2.1),
          transfer b p (.inr (.inr rfl)) (by simpa [ns,bit] using c.2.2)⟩
      | true =>
        simp only [ite_true]
        have c:=cyclic_steps p.val b.val a.val pb pa ab.symm
        exact ⟨transfer p b (.inl rfl) (by simpa [ns,bit] using c.1),transfer b a (.inr (.inr rfl)) (by simpa [ns,bit] using c.2.1),
          transfer a p (.inr (.inl rfl)) (by simpa [ns,bit] using c.2.2)⟩
    · exact hl v lo (fun q h => sub q (by simp [orders,h]))
    · exact hr v ro (fun q h => sub q (by simp [orders,h]))

theorem presence (es : Edges (Fin n)) (v u : Fin n) (P : Component n)
    (h : (blocks es)[v]=some P) (x : Row (n+1)) :
    u.val∈(output x P).map Prod.fst ↔ key es u=key es v := by
  change u.val∈projected (output x P) ↔ _
  rw [output_keys]
  have mem : u.val∈(nodes P).map Fin.val ↔ u∈nodes P := by
    constructor
    · intro k;obtain ⟨w,hw,eq⟩:=Multiset.mem_map.mp k; exact Fin.ext eq ▸ hw
    · intro k;exact Multiset.mem_map.mpr ⟨u,k,rfl⟩
  rw [mem,←Multiset.count_pos,PlaneEmbeddingSize.vertices_exact _ _ (correct es).1 v P h u]
  have eq : key (splitEdges es).tree u=key (splitEdges es).tree v ↔ key es u=key es v :=
    ((correct (splitEdges es).tree).2.2 u v).trans ((spanning es ..).trans ((correct es).2.2 u v).symm)
  by_cases z : key es u=key es v <;> simp [eq,z]

theorem orders_walk (es : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup)
    (v : Fin n) (P : Component n) (hp : (blocks es)[v]=some P) (x : Row (n+1)) (face : Port n → F)
    (keeps : ∀ u y w : Fin n,incidence (output x P) u y w → key es y=key es v →
        (u,y)∈darts es → face (u,y)=face (y,w)) :
    ∃ c,Walk face c (perimeter x P) c := by
  obtain ⟨L,R⟩ := PlaneEmbeddingStars.inherited es _ degree _ _ hp
  let rs:=output x P
  have nd:=output_nodup es v P hp x
  have invariance : ∀ u y w : Fin n, incidence rs u y w → u.val∈rs.map Prod.fst → y.val∈rs.map Prod.fst →
      (u,y)∈darts es → face (u,y)=face (y,w) := fun u y w i _ yIn d =>
    keeps u y w i ((presence es v y P hp x).mp yIn) d
  have previous (u y : Fin n) (yi : y.val∈rs.map Prod.fst) (d : (u,y)∈darts es) : u.val∈rs.map Prod.fst := by
    apply (presence es v u P hp x).mpr
    have yz := (presence es v y P hp x).mp yi
    have path : Reach es u y := by
      rcases List.mem_append.mp d with d|r
      · exact .rel _ _ d
      · obtain ⟨e,he,eq⟩:=List.mem_map.mp r
        have eq' : e=(y,u) := by simpa using congrArg Prod.swap eq
        exact .symm _ _ (.rel _ _ (eq' ▸ he))
    exact (((correct es).2.2 u y).mpr path).trans yz
  apply closed_perimeter face x P
  · apply follows es simple rs nd x face _ _ L _ invariance previous
    intro row h; apply List.mem_append_left
    simpa [peer_neighbour] using h
  · apply follows es simple rs nd x face _ _ R _ invariance previous
    intro row h; apply List.mem_append_right
    simpa [peer_neighbour] using h

end MostLikelyDelaunay.PlaneEmbeddingProducer
