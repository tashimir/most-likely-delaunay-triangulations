-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskDualIncidence

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type} [DecidableEq V]

abbrev FaceID (V : Type) := Option (Finset V)
def triangleID (u v w : V) : Finset V := {u,v,w}

def onEdge (F : Finset (Finset V)) (e : Finset V) := F.filter (fun f => decide (e⊆f))

def sideSet (F : Finset (Finset V)) (e : Finset V) : Finset (FaceID V) :=
  let fs := onEdge F e
  let real := fs.image some
  if fs.card=1 then insert none real else real

noncomputable def pairOf (A : Finset (FaceID V)) : FaceID V × FaceID V := by
  classical
  exact if h : ∃ p : FaceID V × FaceID V, p.1≠p.2 ∧ A={p.1,p.2} then h.choose else (none,none)

noncomputable def edgeSides (F : Finset (Finset V)) (e : Finset V) := pairOf (sideSet F e)

theorem pairOf_two {a b : FaceID V} (ab : a≠b) :
    pairOf {a,b}=(a,b) ∨ pairOf {a,b}=(b,a) := by
  classical
  let h : ∃ p : FaceID V × FaceID V, p.1≠p.2 ∧ ({a,b}:Finset _)={p.1,p.2} := ⟨(a,b),ab,rfl⟩
  have eq : pairOf {a,b}=h.choose := by simp [pairOf,h]
  rw [eq]; obtain ⟨neq,set⟩ := h.choose_spec
  have one := (Finset.ext_iff.mp set h.choose.1).2 (by simp)
  have two := (Finset.ext_iff.mp set h.choose.2).2 (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at one two
  rcases one with left|left <;> rcases two with right|right
  · exact (neq (left.trans right.symm)).elim
  · exact Or.inl (Prod.ext left right)
  · exact Or.inr (Prod.ext left right)
  · exact (neq (left.trans right.symm)).elim

theorem triangleID_swap (u v w : V) : triangleID u v w=triangleID u w v := by
  simp [triangleID,Finset.pair_comm v w]

theorem onEdge_iff {F : Finset (Finset V)} {u v : V} {f : Finset V} (uv : u≠v)
    (triple : ∀ t∈F,t.card=3) :
    f∈onEdge F {u,v} ↔ ∃ w, triangles F u v w ∧ f=triangleID u v w := by
  constructor
  · intro h; obtain ⟨face,contains⟩ := Finset.mem_filter.mp h
    have sub : ({u,v}:Finset V) ⊆ f := of_decide_eq_true contains
    have one : (f \ {u,v}).card=1 := by rw [Finset.card_sdiff_of_subset sub,triple f face,Finset.card_pair uv]
    obtain ⟨w,single⟩ := Finset.card_eq_one.mp one
    have joined := Finset.union_sdiff_of_subset sub
    rw [single] at joined
    have eq : triangleID u v w=f := by simpa [triangleID] using joined
    exact ⟨w,show triangleID u v w∈F by rwa [eq],eq.symm⟩
  · rintro ⟨w,real,rfl⟩
    exact Finset.mem_filter.mpr ⟨real,decide_eq_true (by simp [triangleID])⟩

theorem triangleID_diff {u v x y : V} (xu : x≠u) (xv : x≠v) (xy : x≠y) :
    triangleID u v x≠triangleID u v y := by
  intro eq
  have here : x∈triangleID u v y := eq ▸ (show x∈triangleID u v x by simp [triangleID])
  simp [triangleID,xu,xv,xy] at here

theorem one_face {F : Finset (Finset V)} {u v x : V} (uv : u≠v) (triple : ∀ t∈F,t.card=3)
    (link : ∀ w, triangles F u v w ↔ w=x) :
    let f := some (triangleID u v x)
    edgeSides F {u,v}=(none,f) ∨ edgeSides F {u,v}=(f,none) := by
  have inc : onEdge F {u,v}={triangleID u v x} := by
    ext d; rw [onEdge_iff uv triple,Finset.mem_singleton]
    constructor
    · rintro ⟨w,yes,eq⟩; rwa [(link _).1 yes] at eq
    · exact fun eq => ⟨_,(link _).2 rfl,eq⟩
  have encode : sideSet F {u,v}={none,some (triangleID u v x)} := by simp [sideSet,inc]
  change pairOf _=_ ∨ pairOf _=_
  rw [encode]; exact pairOf_two (by simp)

theorem two_faces {F : Finset (Finset V)} {u v a b : V} (uv : u≠v) (triple : ∀ t∈F,t.card=3)
    (au : a≠u) (av : a≠v) (ab : a≠b)
    (link : ∀ w, triangles F u v w ↔ w=a ∨ w=b) :
    let x := some (triangleID u v a)
    let y := some (triangleID u v b)
    edgeSides F {u,v}=(x,y) ∨ edgeSides F {u,v}=(y,x) := by
  have inc : onEdge F {u,v}={triangleID u v a,triangleID u v b} := by
    ext d; rw [onEdge_iff uv triple,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨w,yes,eq⟩; rcases (link _).1 yes with rfl|rfl <;> tauto
    · rintro (eq|eq)
      · exact ⟨a,(link _).2 (Or.inl rfl),eq⟩
      · exact ⟨b,(link _).2 (Or.inr rfl),eq⟩
  have diff := triangleID_diff au av ab
  have encode : sideSet F {u,v}={some (triangleID u v a),some (triangleID u v b)} := by
    simp [sideSet,inc,Finset.card_pair diff]
  change pairOf _=_ ∨ pairOf _=_
  rw [encode]; exact pairOf_two (fun e => diff (Option.some.inj e))

end MostLikelyDelaunay.GridDiskStars
