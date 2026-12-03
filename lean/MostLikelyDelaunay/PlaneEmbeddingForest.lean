-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingSplice
import MostLikelyDelaunay.GridForest

namespace MostLikelyDelaunay.PlaneEmbeddingForest

open PlaneEmbeddingSplice GridForest

abbrev Port (n : ℕ) := Fin n × Fin n
abbrev Component (n : ℕ) := Piece (Fin n) (Port n)

def darts (es : Edges (Fin n)) := es ++ es.map Prod.swap

def atVertex (es : Edges (Fin n)) (v : Fin n) := (darts es).filter (fun p => p.1==v)

def seed (es : Edges (Fin n)) (v : Fin n) : Component n :=
  match atVertex es v with
  | [a,b,c] => star v a b c
  | _ => star v (v,v) (v,v) (v,v)

theorem seed_tips (es : Edges (Fin n)) (v : Fin n) (deg : (atVertex es v).length=3) :
    tips (seed es v) = (↑(atVertex es v) : Multiset (Port n)) := by
  generalize h : atVertex es v = l at deg ⊢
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
        simp [seed,h,tips,ports,PlaneEmbeddingSplice.star]
        exact Multiset.cons_swap ..

def key (es : Edges (Fin n)) := representative (splitEdges es).rules

private theorem key_step (es : Edges (Fin n)) (e : Port n) (apart : ¬ Reach es e.1 e.2) (v : Fin n) :
    key (e::es) v = rename (key es e.1) (key es e.2) (key es v) := by
  have diff : key es e.1 ≠ key es e.2 := fun eq => apart (((correct es).2.2 ..).mp eq)
  simp only [key,splitEdges,show representative (splitEdges es).rules e.1≠representative (splitEdges es).rules e.2 from diff,
    ite_false,representative]

def build (seeds : Fin n → Component n) :
    Edges (Fin n) → Vector (Option (Component n)) n
  | [] => Vector.ofFn (fun v => some (seeds v))
  | e::es =>
    let prev := build seeds es
    let merged := do
      let P ← prev[e.1]
      let Q ← prev[e.2]
      join e e.swap P Q
    let f := key es
    Vector.ofFn (fun v => if f v=f e.1 ∨ f v=f e.2 then merged else prev[v])

def fresh (es : Edges (Fin n)) (d : Port n) := d∉es ∧ d.swap∉es

private theorem fresh_of_separated (es : Edges (Fin n)) (e : Port n) (h : ¬Reach es e.1 e.2) :
    fresh es e ∧ fresh es e.swap := by
  have k : e∉es := fun inside => h (.rel _ _ inside)
  have l : e.swap∉es := fun inside => h (.symm _ _ (.rel e.2 e.1 inside))
  exact ⟨⟨k,l⟩,⟨l,by simpa using k⟩⟩

private theorem member_port (x : Fin n) (d : Port n) (es : Edges (Fin n)) :
    d∈atVertex es x ↔ d∈darts es ∧ d.1=x := by simp [atVertex]

private theorem add_classes {a b x d : Fin n} (_h : a≠b) (inComp : x=a ∨ x=b) :
    (a=d ∨ b=d) ↔ rename a b x=rename a b d := by
  rw [rename_eq]; grind

private theorem other_classes {a b x d : Fin n} (out : ¬(x=a ∨ x=b)) :
    x=d ↔ rename a b x=rename a b d := by
  rw [rename_eq]; grind

private theorem preserves_fresh {a b : D} [DecidableEq D] {P Q S : Piece V D}
    (h : join a b P Q=some S) {d : D} (da : d≠a) (db : d≠b) :
    d∈tips S ↔ d∈tips P ∨ d∈tips Q := by
  have eq := (join_spec a b P Q S h).1
  have iff := congrArg (fun s : Multiset D => d∈s) eq
  simpa only [Multiset.mem_add,Multiset.mem_singleton,da,db,or_false,eq_iff_iff] using iff

theorem assemble (whole tree : Edges (Fin n))
    (degree : ∀ v,(atVertex whole v).length=3)
    (sub : ∀ e∈tree,e∈whole)
    (acyclic : Forest tree) (v : Fin n) :
    ∃ P, (build (seed whole) tree)[v]=some P ∧
      ∀ d, fresh tree d → (d∈tips P ↔ d∈darts whole ∧ key tree v=key tree d.1) := by
  induction acyclic generalizing v with
  | nil =>
    refine ⟨seed whole v,by simp [build],?_⟩
    intro d _
    rw [seed_tips whole v (degree v)]
    simpa [key,splitEdges,representative,eq_comm] using member_port v d whole
  | join e es F apart ih =>
    let f:=key es
    have different : f e.1≠f e.2 := fun eq => apart (((correct es).2.2 ..).mp eq)
    have tail : ∀ z∈es,z∈whole := fun z h => sub z (.tail _ h)
    have special := fresh_of_separated es e apart
    have ee := sub e (List.mem_cons_self ..)
    have ea : e∈darts whole := List.mem_append_left _ ee
    have eb : e.swap∈darts whole := List.mem_append_right _ (List.mem_map.mpr ⟨e,ee,rfl⟩)
    by_cases take : f v=f e.1 ∨ f v=f e.2
    · obtain ⟨P,lp,kp⟩ := ih tail e.1
      obtain ⟨Q,lq,kq⟩ := ih tail e.2
      have inP := (kp e special.1).2 ⟨ea,rfl⟩
      have inQ := (kq e.swap special.2).2 ⟨eb,rfl⟩
      obtain ⟨S,j⟩ := join_complete e e.swap P Q inP inQ
      refine ⟨S,?_,?_⟩
      · simp [build,take,f] at *
        simp [lp,lq,j]
      · intro d freshD
        obtain ⟨hd,hs⟩ := freshD
        have tailD : fresh es d := ⟨fun h => hd (.tail _ h),fun h => hs (.tail _ h)⟩
        have neA : d≠e := fun eq => hd (eq ▸ List.mem_cons_self ..)
        have neB : d≠e.swap := by rintro rfl; exact hs (by simp)
        rw [preserves_fresh j neA neB,kp d tailD,kq d tailD,key_step _ _ apart,key_step _ _ apart]
        have klass := add_classes (d:=f d.1) different take
        grind
    · obtain ⟨P,lp,kp⟩ := ih tail v
      refine ⟨P,?_,?_⟩
      · simp [build,f] at take ⊢
        simpa [take] using lp
      · intro d hd
        have tailD : fresh es d := ⟨fun h => hd.1 (.tail _ h),fun h => hd.2 (.tail _ h)⟩
        rw [kp d tailD,key_step _ _ apart,key_step _ _ apart]
        exact and_congr_right (fun _ => other_classes take)

end MostLikelyDelaunay.PlaneEmbeddingForest
