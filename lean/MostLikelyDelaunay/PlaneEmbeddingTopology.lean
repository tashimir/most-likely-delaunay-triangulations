-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingIncidence
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.PlaneEmbeddingTopology

open PlaneEmbeddingSplice PlaneEmbeddingIncidence PlaneEmbeddingForest PlaneEmbeddingInput GridForest

theorem pair_eq {a b c d : D ⊕ V} (eq : edge a b=edge c d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have h : a∈edge c d := eq ▸ (by simp [edge] : a∈edge a b)
  rcases (show a=c ∨ a=d by simpa [edge] using h) with rfl|rfl
  · simp only [edge,add_right_inj] at eq
    exact .inl ⟨rfl,Multiset.singleton_inj.mp eq⟩
  · rw [edge_comm] at eq
    simp only [edge,add_left_inj] at eq
    exact .inr ⟨rfl,Multiset.singleton_inj.mp eq⟩

def Allowed (tree : Edges (Fin n)) (a : Multiset (Port n ⊕ Fin n)) : Prop :=
  (∃ d : Port n,a=edge (.inl d) (.inr d.1)) ∨
  ∃ e∈tree,a=edge (.inr e.1) (.inr e.2)

def Proper (tree : Edges (Fin n)) (P : Component n) :=
  ∀ z∈adjacency P,Allowed tree z

private theorem neighbour (tree : Edges (Fin n)) (d : Port n) (x : Port n ⊕ Fin n)
    (good : Allowed tree (edge (.inl d) x)) : x=.inr d.1 := by
  rcases good with ⟨a,h⟩|⟨e,_,h⟩
  · rcases pair_eq h with ⟨h,k⟩|⟨h,_⟩
    · cases h; exact k
    · contradiction
  · rcases pair_eq h with ⟨h,_⟩|⟨h,_⟩ <;> contradiction

private theorem cut_neighbour (tree : Edges (Fin n)) (d : Port n) (P : Component n)
    (t : Branch (Fin n) (Port n)) (h : cut d P=some t) (proper : Proper tree P) :
    origin t=.inr d.1 := by
  apply neighbour tree
  apply proper
  rw [←cut_incidence _ _ _ h]
  simp [adjacency,origin]

private theorem allowed_mono {e : Port n} {tree : Edges (Fin n)} {z} (k : Allowed tree z) : Allowed (e::tree) z := by
  rcases k with h|⟨f,h,eq⟩
  · exact .inl h
  · exact .inr ⟨f,.tail _ h,eq⟩

theorem glued_edges {es : Edges (Fin n)} {e : Port n} {P Q S : Component n}
    (p : Proper es P) (q : Proper es Q) (h : join e e.swap P Q=some S) :
    Proper (e::es) S ∧ edge (.inr e.1) (.inr e.2)∈adjacency S := by
  unfold join at h
  cases l : cut e P with
  | none => simp [l] at h
  | some x =>
    cases r : cut e.swap Q with
    | none => simp [l,r] at h
    | some y =>
      have eq : (x,y)=S := Option.some.inj (by simpa [l,r] using h)
      subst S
      have a := cut_neighbour es _ _ _ l p
      have b := cut_neighbour es _ _ _ r q
      have merge : join e e.swap P Q=some (x,y) := by simp [join,l,r]
      have accounting := join_incidence _ _ _ _ _ merge
      constructor
      · intro z hz
        have hz' : z∈adjacency P+adjacency Q+{edge (origin x) (origin y)} := accounting ▸
          Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hz)))
        rcases Multiset.mem_add.mp hz' with old|newEdge
        · rcases Multiset.mem_add.mp old with left|right
          · exact allowed_mono (p z left)
          · exact allowed_mono (q z right)
        · exact .inr ⟨e,List.mem_cons_self ..,by simpa [a,b] using newEdge⟩
      · simp [adjacency,a,b]

private theorem initial_proper (whole : Edges (Fin n)) (v : Fin n) (deg : (atVertex whole v).length=3) :
    Proper [] (seed whole v) := by
  have heads : ∀ p∈atVertex whole v,p.1=v := by intro p h; simpa using (List.mem_filter.mp h).2
  generalize eq : atVertex whole v=l at deg heads
  cases l with
  | nil => simp at deg
  | cons a l =>
    cases l with
    | nil => simp at deg
    | cons b l =>
      cases l with
      | nil => simp at deg
      | cons c l =>
        have nil : l=[] := List.length_eq_zero_iff.mp (by simpa using deg)
        subst l
        obtain ⟨aa,bb,cc⟩ : a.1=v ∧ b.1=v ∧ c.1=v := ⟨heads a (by simp),heads b (by simp),heads c (by simp)⟩
        intro z hz
        simp [seed,eq,PlaneEmbeddingSplice.star,adjacency,origin,interior] at hz
        rcases hz with rfl|rfl|rfl
        · exact .inl ⟨b,by rw [bb,edge_comm]⟩
        · exact .inl ⟨a,by rw [aa]⟩
        · exact .inl ⟨c,by rw [cc,edge_comm]⟩

theorem forest_proper (whole tree : Edges (Fin n)) (degree : ∀ v,(atVertex whole v).length=3)
    (v : Fin n) (P : Component n) (h : (build (seed whole) tree)[v]=some P) : Proper tree P := by
  induction tree generalizing v P with
  | nil =>
    simp [build] at h
    subst P; exact initial_proper whole v (degree v)
  | cons e es ih =>
    by_cases take : key es v=key es e.1 ∨ key es v=key es e.2
    · simp [build,take] at h
      cases l : (build (seed whole) es)[e.1.val] with
      | none => simp [l] at h
      | some L =>
        cases r : (build (seed whole) es)[e.2.val] with
        | none => simp [l,r] at h
        | some R =>
          exact (glued_edges (ih e.1 L l) (ih e.2 R r) (by simpa [l,r] using h)).1
    · simp [build,take] at h
      exact fun z hz => allowed_mono (ih v P h z hz)

private theorem old_edge_survives (e g : Port n) (L R S : Component n) (j : join e e.swap L R = some S)
    (old : edge (.inr g.1) (.inr g.2) ∈ adjacency L ∨ edge (.inr g.1) (.inr g.2) ∈ adjacency R) :
    edge (.inr g.1) (.inr g.2) ∈ adjacency S := by
  have eq := join_incidence _ _ _ _ _ j
  have old' : edge (.inr g.1) (.inr g.2)∈adjacency L+adjacency R+{edge (origin S.1) (origin S.2)} :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr old))
  rw [←eq] at old'
  rcases Multiset.mem_add.mp old' with a|b
  · rcases Multiset.mem_add.mp a with a|b
    · exact a
    · have h := pair_eq (Multiset.mem_singleton.mp b)
      rcases h with ⟨h,_⟩|⟨_,h⟩ <;> contradiction
  · have h := pair_eq (Multiset.mem_singleton.mp b)
    rcases h with ⟨h,_⟩|⟨_,h⟩ <;> contradiction

private theorem inclusion (whole tree : Edges (Fin n)) (degree : ∀ v,(atVertex whole v).length=3)
    (F : Forest tree) (v : Fin n) (P : Component n) (buildP : (build (seed whole) tree)[v]=some P)
    (g : Port n) (hg : g∈tree) (same : key tree v=key tree g.1) :
    edge (.inr g.1) (.inr g.2)∈adjacency P := by
  induction F generalizing v P with
  | nil => simp at hg
  | join e es fe apart ih =>
    let f := key es
    have diff : f e.1≠f e.2 := fun eq => apart (((correct es).2.2 ..).mp eq)
    have step (x : Fin n) : key (e::es) x = rename (f e.1) (f e.2) (f x) := by
      simp only [key,splitEdges,show representative (splitEdges es).rules e.1≠representative (splitEdges es).rules e.2 from diff,
        ite_false,representative]
      rfl
    rw [step,step,rename_eq] at same
    by_cases take : f v=f e.1 ∨ f v=f e.2
    · have test : key es v=key es e.1 ∨ key es v=key es e.2 := take
      simp [build,test] at buildP
      cases a : (build (seed whole) es)[e.1.val] with
      | none => simp [a] at buildP
      | some L =>
        cases b : (build (seed whole) es)[e.2.val] with
        | none => simp [a,b] at buildP
        | some R =>
          have j : join e e.swap L R=some P := by simpa [a,b] using buildP
          rcases List.mem_cons.mp hg with rfl|before
          · exact (glued_edges (forest_proper _ _ degree _ _ a) (forest_proper _ _ degree _ _ b) j).2
          · apply old_edge_survives e g L R P j
            have which : f e.1=f g.1 ∨ f e.2=f g.1 := by grind
            exact which.elim (fun eq => .inl (ih _ _ a before eq)) (fun eq => .inr (ih _ _ b before eq))
    · have test : ¬(key es v=key es e.1 ∨ key es v=key es e.2) := take
      simp [build,test] at buildP
      have now : f v=f g.1 := by grind
      rcases List.mem_cons.mp hg with rfl|before
      · exact False.elim (take (.inl now))
      · exact ih _ _ buildP before now

theorem tree_model (es : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3)
    (v : Fin n) (P : Component n) (buildP : (blocks es)[v]=some P) :
    let T := (splitEdges es).tree
    Proper T P ∧ ∀ e∈T, key T v=key T e.1 → edge (.inr e.1) (.inr e.2)∈adjacency P :=
  ⟨forest_proper _ _ degree _ _ buildP,fun e he same => inclusion _ _ degree (correct es).1 _ _ buildP e he same⟩

end MostLikelyDelaunay.PlaneEmbeddingTopology
