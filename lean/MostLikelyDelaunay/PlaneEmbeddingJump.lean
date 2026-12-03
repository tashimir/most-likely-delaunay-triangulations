-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingProducer

namespace MostLikelyDelaunay.PlaneEmbeddingJump

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput
  PlaneEmbeddingOrder PlaneEmbeddingStars GridForest GridEdgeListProducer PlaneEmbeddingProducer
  PlaneEmbeddingIncidence PlaneEmbeddingTopology

inductive JumpWalk (before after : D → F) : F → List D → F → Prop
  | nil (c : F) : JumpWalk before after c [] c
  | cons (d : D) (ds : List D) (c : F) : JumpWalk before after (after d) ds c →
    JumpWalk before after (before d) (d::ds) c

theorem JumpWalk.append {before after : D → F} {a b c ds es}
    (h : JumpWalk before after a ds b) (j : JumpWalk before after b es c) : JumpWalk before after a (ds++es) c := by
  induction h with
  | nil _ => exact j
  | cons d ds q _ ih => exact .cons d _ _ (ih j)

def outgoing (before after : Port n → F) (v p a b : Fin n) :=
  after (p,v)=before (v,a) ∧ after (a,v)=before (v,b) ∧ after (b,v)=before (v,p)

def Ready (before after : Port n → F) (x : Row (n+1)) (p : Fin n) : Branch (Fin n) (Port n) → Prop
  | .tip d => d.1=p
  | .node v l r =>
    (if readBit _ x v.castSucc then outgoing before after v p (neighbour r) (neighbour l)
     else outgoing before after v p (neighbour l) (neighbour r)) ∧
    Ready before after x v l ∧ Ready before after x v r

private theorem directs (es : Edges (Fin n)) (simple : (darts es).Nodup)
    (rs : Rotation) (unique : (rs.map Prod.fst).Nodup)
    (x : Row (n+1)) (before after : Port n → F) (p : Fin n) (b : Branch (Fin n) (Port n))
    (stars : PlaneEmbeddingStars.Free es p b) (sub : ∀ row∈orders x p.val b,row∈rs)
    (constant : ∀ u v w : Fin n,incidence rs u v w → u.val∈rs.map Prod.fst → v.val∈rs.map Prod.fst →
        (u,v)∈darts es → after (u,v)=before (v,w))
    (allFrom : ∀ u v : Fin n,(v.val∈rs.map Prod.fst) → (u,v)∈darts es → u.val∈rs.map Prod.fst) :
    Ready before after x p b := by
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
    have transfer (u w : Fin n) (h : u=p ∨ u=a ∨ u=b) (k : nextTo ns u.val=w.val) : after (u,v)=before (v,w) := by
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

def start (before after : Port n → F) (p : Fin n) : Branch (Fin n) (Port n) → F
  | .tip d => before (p,d.2)
  | .node v _ _ => after (p,v)

def finish (before after : Port n → F) (p : Fin n) : Branch (Fin n) (Port n) → F
  | .tip d => after (d.2,p)
  | .node v _ _ => before (v,p)

def Conserves (T : Edges (Fin n)) (before after : Port n → F) := ∀ d∈darts T,before d=after d

private theorem real {T : Edges (Fin n)} {u v : Fin n}
    (h : Allowed T (edge (.inr u) (.inr v))) : (u,v)∈darts T ∧ (v,u)∈darts T := by
  rcases h with ⟨a,eq⟩|⟨e,em,eq⟩
  · rcases pair_eq eq with ⟨h,_⟩|⟨_,h⟩ <;> contradiction
  · have pair : e∈darts T ∧ e.swap∈darts T :=
      ⟨List.mem_append_left _ em,List.mem_append_right _ (List.mem_map.mpr ⟨e,em,rfl⟩)⟩
    obtain ⟨i,j⟩ := e
    rcases pair_eq eq with ⟨a,b⟩|⟨a,b⟩ <;> cases a <;> cases b
    · exact pair
    · exact ⟨pair.2,pair.1⟩

private theorem ends (before after : Port n → F) (T : Edges (Fin n)) (safe : Conserves T before after)
    (p : Fin n) (b : Branch (Fin n) (Port n)) (edgeOK : Allowed T (edge (.inr p) (origin b))) :
    start before after p b=before (p,neighbour b) ∧ finish before after p b=after (neighbour b,p) := by
  cases b with
  | tip d => exact ⟨rfl,rfl⟩
  | node v l r =>
    have h:=real edgeOK
    exact ⟨(safe _ h.1).symm,safe _ h.2⟩

private theorem branch (before after : Port n → F) (x : Row (n+1)) (T : Edges (Fin n)) (safe : Conserves T before after)
    (p : Fin n) (b : Branch (Fin n) (Port n)) (ok : Ready before after x p b)
    (inside : ∀ e∈PlaneEmbeddingIncidence.interior b,Allowed T e) :
    JumpWalk before (fun d => after d.swap) (start before after p b) (trace x b) (finish before after p b) := by
  induction b generalizing p with
  | tip d =>
    obtain ⟨u,v⟩:=d; change u=p at ok; subst u; exact .cons (p,v) [] _ (.nil _)
  | node v l r hl hr =>
    obtain ⟨loc,lo,ro⟩:=ok
    have left:=hl _ lo (fun e h => inside e (by simp [PlaneEmbeddingIncidence.interior,h]))
    have right:=hr _ ro (fun e h => inside e (by simp [PlaneEmbeddingIncidence.interior,h]))
    obtain ⟨al,bl⟩ := ends _ _ _ safe v l (inside _ (by simp [PlaneEmbeddingIncidence.interior]))
    obtain ⟨ar,br⟩ := ends _ _ _ safe v r (inside _ (by simp [PlaneEmbeddingIncidence.interior]))
    rw [al,bl] at left
    rw [ar,br] at right
    cases h : readBit _ x v.castSucc
    · simp only [h,Bool.false_eq_true,ite_false] at loc
      obtain ⟨a,b,c⟩:=loc
      simp only [start,finish,trace,h,Bool.false_eq_true,ite_false]
      rw [a,←c]; exact left.append (b ▸ right)
    · simp only [h,ite_true] at loc
      obtain ⟨a,b,c⟩:=loc
      simp only [start,finish,trace,h,ite_true]
      rw [a,←c]; exact right.append (b ▸ left)

private theorem root_link (before after : Port n → F) (T : Edges (Fin n)) (safe : Conserves T before after)
    (a b : Branch (Fin n) (Port n)) (h : Allowed T (edge (origin a) (origin b))) :
    finish before after (neighbour b) a=start before after (neighbour a) b := by
  cases a with
  | tip x =>
    cases b with
    | tip y =>
      rcases h with ⟨d,eq⟩|⟨e,_,eq⟩
      · rcases pair_eq eq with ⟨_,j⟩|⟨j,_⟩ <;> contradiction
      · rcases pair_eq eq with ⟨j,_⟩|⟨j,_⟩ <;> contradiction
    | node => rfl
  | node v l r =>
    cases b with
    | tip => rfl
    | node w _ _ => exact safe (v,w) (real h).1

theorem orders_jumps (es : Edges (Fin n)) (degree : ∀ v,(atVertex es v).length=3) (simple : (darts es).Nodup)
    (v : Fin n) (P : Component n) (hp : (blocks es)[v]=some P) (x : Row (n+1)) (before after : Port n → F)
    (safe : Conserves (splitEdges es).tree before after)
    (moves : ∀ u y w : Fin n,incidence (output x P) u y w → key es y=key es v →
        (u,y)∈darts es → after (u,y)=before (y,w)) :
    ∃ c,JumpWalk before (fun d => after d.swap) c (perimeter x P) c := by
  obtain ⟨L,R⟩ := PlaneEmbeddingStars.inherited es _ degree _ _ hp
  have prop := (tree_model es degree v P hp).1
  let rs:=output x P
  have nd:=output_nodup es v P hp x
  have invariance : ∀ u y w : Fin n, incidence rs u y w → u.val∈rs.map Prod.fst → y.val∈rs.map Prod.fst →
      (u,y)∈darts es → after (u,y)=before (y,w) := fun u y w i _ yIn d =>
    moves u y w i ((presence es v y P hp x).mp yIn) d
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
  have la := directs es simple rs nd x before after _ _ L
    (fun row h => List.mem_append_left _ (by simpa [peer_neighbour] using h)) invariance previous
  have ra := directs es simple rs nd x before after _ _ R
    (fun row h => List.mem_append_right _ (by simpa [peer_neighbour] using h)) invariance previous
  have left := branch _ _ _ _ safe _ _ la (fun e h => prop e (by simp [adjacency,h]))
  have right := branch _ _ _ _ safe _ _ ra (fun e h => prop e (by simp [adjacency,h]))
  have pairOK := prop (edge (origin P.1) (origin P.2)) (by simp [adjacency])
  have ab := root_link _ _ _ safe _ _ pairOK
  have ba := root_link before after _ safe P.2 P.1 (by rwa [edge_comm])
  unfold perimeter
  split
  · exact ⟨_,right.append (ba ▸ ab ▸ left)⟩
  · exact ⟨_,left.append (ab ▸ ba ▸ right)⟩

end MostLikelyDelaunay.PlaneEmbeddingJump
