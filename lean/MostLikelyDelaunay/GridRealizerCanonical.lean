-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerInsertion

namespace MostLikelyDelaunay.GridInsertion

open RoutingInput GridRealizer

variable {V : Type} [DecidableEq V]

structure Step (V : Type) where
  vertex : V
  left : V
  right : V

structure State (V : Type) where
  x : V → ℕ
  y : V → ℕ
  birth : V → ℕ
  time : ℕ
  seen : V → Prop
  front : V → Prop
  edge : V → V → Prop

namespace State

def init (a b : V) : State V where
  x v := if v=b then 1 else 0
  y v := if v=a then 1 else 0
  birth _ := 0
  time := 2
  seen v := v=a ∨ v=b
  front v := v=a ∨ v=b
  edge u v := u=a ∧ v=b ∨ u=b ∧ v=a

def Proper (s : State V) (p : Step V) :=
  ¬s.seen p.vertex ∧ s.front p.left ∧ s.front p.right ∧ s.x p.left<s.x p.right

def neighbor (s : State V) (p : Step V) (w : V) :=
  s.front w ∧ s.x p.left≤s.x w ∧ s.x w≤s.x p.right

def grow (s : State V) (p : Step V) : State V where
  x := place s.x p.vertex p.left
  y := place s.y p.vertex p.right
  birth v := if v=p.vertex then s.time else s.birth v
  time := s.time+1
  seen v := v=p.vertex ∨ s.seen v
  front := Frontier.updateFront s.front s.x p.left p.right p.vertex
  edge a b := s.edge a b ∨ (a=p.vertex ∧ neighbor s p b) ∨ (b=p.vertex ∧ neighbor s p a)

def Beats (s : State V) (a b v : V) :=
  (s.x a<s.x v ∧ s.x b<s.x v) ∨ (s.y a<s.y v ∧ s.y b<s.y v) ∨
  (s.birth a<s.birth v ∧ s.birth b<s.birth v)

structure Good (s : State V) : Prop where
  contour : Frontier s.x s.y s.seen s.front
  bound : ∀ v, s.seen v → s.x v<s.time ∧ s.y v<s.time ∧ s.birth v<s.time
  endpoints : ∀ {a b}, s.edge a b → s.seen a ∧ s.seen b
  vertex_order : ∀ {u v}, s.seen u → s.seen v → v≠u → s.Beats u u v
  edge_order : ∀ {a b v}, s.edge a b → s.seen v → v≠a → v≠b → s.Beats a b v

theorem base (a b : V) (ne : a≠b) : (init a b).Good := by
  have rev := ne.symm
  refine ⟨⟨fun _ h => h,?_,fun u h => ⟨u,h,Or.inl rfl⟩⟩,?_,?_,?_,?_⟩
  · intro u v hu hv neq
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [init,East]
  · intro v hv
    rcases hv with rfl|rfl <;> simp_all [init]
  · intro u v edge
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [init]
  · intro u v hu hv neq
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [init,Beats]
  · intro u v w edge sw hwu hwv
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases sw with rfl|rfl <;> contradiction

omit [DecidableEq V] in
theorem beats_swap {s : State V} {a b z : V} (h : s.Beats a b z) : s.Beats b a z := by
  rcases h with hh|hh|hh
  · exact Or.inl hh.symm
  · exact Or.inr (Or.inl hh.symm)
  · exact Or.inr (Or.inr hh.symm)

theorem old {s : State V} {p : Step V} {a b v : V} (az : a≠p.vertex) (bz : b≠p.vertex)
    (vz : v≠p.vertex) (h : s.Beats a b v) : (s.grow p).Beats a b v := by
  rcases h with ⟨ax,bx⟩|⟨ay,by'⟩|⟨aa,ba⟩
  · exact Or.inl ⟨old_lt s.x az vz ax,old_lt s.x bz vz bx⟩
  · exact Or.inr (Or.inl ⟨old_lt s.y az vz ay,old_lt s.y bz vz by'⟩)
  · exact Or.inr (Or.inr (by simpa [grow,az,bz,vz] using And.intro aa ba))

private theorem bumped_lt (k v t : ℕ) (h : v<t) : insertAfter k v<t+1 := by
  unfold insertAfter; split <;> omega

theorem extend {s : State V} (good : Good s) {p : Step V} (valid : s.Proper p) : (s.grow p).Good := by
  obtain ⟨fresh,left,right,lr⟩ := valid
  have nz {v} (sv : s.seen v) : v≠p.vertex := fun e => fresh (e ▸ sv)
  have youngest {a b} (ha : s.seen a) (hb : s.seen b) : (s.grow p).Beats a b p.vertex := by
    apply Or.inr; apply Or.inr
    simpa [grow,nz ha,nz hb] using And.intro (good.bound a ha).2.2 (good.bound b hb).2.2
  have link {u v} (hu : s.neighbor p u) (sv : s.seen v) (ne : v≠u) :
      (s.grow p).Beats p.vertex u v := by
    rcases good.contour.new_edge right lr fresh hu.1 hu.2.1 hu.2.2 sv ne with X|Y
    · exact Or.inl X
    · exact Or.inr (Or.inl Y)
  refine ⟨good.contour.update right lr fresh,?_,?_,?_,?_⟩
  · intro v hv
    rcases hv with rfl|sv
    · have X := (good.bound _ (good.contour.inside _ left)).1
      have Y := (good.bound _ (good.contour.inside _ right)).2.1
      simp only [grow,place,ite_true]; omega
    · obtain ⟨X,Y,Z⟩ := good.bound _ sv
      simpa [grow,place,nz sv] using And.intro (bumped_lt (s.x p.left) _ _ X)
        (And.intro (bumped_lt (s.y p.right) _ _ Y) (show s.birth v<s.time+1 by omega))
  · intro a b edge
    rcases edge with h|⟨rfl,nb⟩|⟨rfl,na⟩
    · exact ⟨Or.inr (good.endpoints h).1,Or.inr (good.endpoints h).2⟩
    · exact ⟨Or.inl rfl,Or.inr (good.contour.inside _ nb.1)⟩
    · exact ⟨Or.inr (good.contour.inside _ na.1),Or.inl rfl⟩
  · intro u v hu hv ne
    rcases hu with rfl|su
    · have sv := hv.resolve_left ne
      rcases good.contour.new_vertex right lr fresh sv with h|h
      · exact Or.inl ⟨h,h⟩
      · exact Or.inr (Or.inl ⟨h,h⟩)
    · rcases hv with rfl|sv
      · exact youngest su su
      · exact old (nz su) (nz su) (nz sv) (good.vertex_order su sv ne)
  · intro a b v ed hv na nb
    rcases ed with h|⟨rfl,bu⟩|⟨rfl,au⟩
    · obtain ⟨sa,sb⟩ := good.endpoints h
      rcases hv with rfl|sv
      · exact youngest sa sb
      · exact old (nz sa) (nz sb) (nz sv) (good.edge_order h sv na nb)
    · exact link bu (hv.resolve_left na) nb
    · exact beats_swap (link au (hv.resolve_left nb) na)

def Legal (s : State V) : List (Step V) → Prop
  | [] => True
  | p::ps => s.Proper p ∧ Legal (s.grow p) ps

def build (s : State V) (ps : List (Step V)) : State V := ps.foldl grow s

theorem build_correct (s : State V) (good : s.Good) (ps : List (Step V)) (ok : Legal s ps) :
    (build s ps).Good ∧ (build s ps).time=s.time+ps.length := by
  induction ps generalizing s with
  | nil => exact ⟨good,rfl⟩
  | cons p ps ih =>
    obtain ⟨val,tail⟩ := ok
    obtain ⟨done,h⟩ := ih (grow s p) (extend good val) tail
    refine ⟨done,?_⟩
    change (build (grow s p) ps).time=s.time+(ps.length+1)
    rw [h]; change s.time+1+ps.length=_; omega

end State

def ranksOf {n m : ℕ} (g : Edges n m) (s : State (Fin n)) (good : s.Good)
    (allSeen : ∀ v, s.seen v) (allEdges : ∀ e, s.edge (g e).1 (g e).2)
    (cap : s.time≤n) : Ranks g :=
  let rank := fun (i : Fin 3) (v : Fin n) => if i=0 then s.x v else if i=1 then s.y v else s.birth v
  let R := fun i v => (⟨rank i v,by
    dsimp only [rank]; split
    · exact ((good.bound v (allSeen v)).1).trans_le cap
    · split
      · exact ((good.bound v (allSeen v)).2.1).trans_le cap
      · exact ((good.bound v (allSeen v)).2.2).trans_le cap⟩ : Fin n)
  {rank := R
   vertex := by
     intro u v ne
     rcases good.vertex_order (allSeen u) (allSeen v) ne with hx|hy|hz
     · exact ⟨0,hx.1⟩
     · exact ⟨1,hy.1⟩
     · exact ⟨2,hz.1⟩
   edge := by
     intro e v ha hb
     rcases good.edge_order (allEdges e) (allSeen v) ha hb with hx|hy|hz
     · exact ⟨0,hx⟩
     · exact ⟨1,hy⟩
     · exact ⟨2,hz⟩}

end MostLikelyDelaunay.GridInsertion
