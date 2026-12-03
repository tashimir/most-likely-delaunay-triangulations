-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingSplice

namespace MostLikelyDelaunay.PlaneEmbeddingIncidence

open PlaneEmbeddingSplice

def origin : Branch V D → D ⊕ V
  | .tip a => .inl a
  | .node v _ _ => .inr v

def edge (x y : D ⊕ V) : Multiset (D ⊕ V) := {x}+{y}

theorem edge_comm (x y : D ⊕ V) : edge x y=edge y x := add_comm ..

def interior : Branch V D → Multiset (Multiset (D ⊕ V))
  | .tip _ => 0
  | .node v l r => {edge (.inr v) (origin l)}+{edge (.inr v) (origin r)}+interior l+interior r

def adjacency (P : Piece V D) :=
  {edge (origin P.1) (origin P.2)}+interior P.1+interior P.2

private theorem rotate (v : V) (l r z : Branch V D) :
    adjacency (l,.node v r z) = adjacency (.node v l r,z) ∧
    adjacency (r,.node v z l) = adjacency (.node v l r,z) := by
  simp only [adjacency,interior,origin,edge]
  constructor <;> ac_rfl

private theorem reroot_incidence [DecidableEq D] (d : D) (b back out : Branch V D) (h : reroot d b back=some out) :
    adjacency (.tip d,out)=adjacency (b,back) := by
  induction b generalizing back out with
  | tip a =>
    simp only [reroot] at h
    split at h
    · subst_vars; cases Option.some.inj h; rfl
    · contradiction
  | node v l r ihl ihr =>
    simp only [reroot] at h
    cases eq : reroot d l (.node v r back) with
    | some z =>
      rw [eq] at h
      rw [Option.some.inj h] at eq
      exact (ihl _ _ eq).trans (rotate v l r back).1
    | none =>
      rw [eq] at h
      exact (ihr _ _ h).trans (rotate v l r back).2

theorem cut_incidence [DecidableEq D] (d : D) (P : Piece V D) (out : Branch V D) (h : cut d P=some out) :
    adjacency (.tip d,out) = adjacency P := by
  unfold cut at h
  cases eq : reroot d P.1 P.2 with
  | some t =>
    rw [eq] at h
    have e : t=out := Option.some.inj h
    rw [e] at eq
    exact reroot_incidence d _ _ _ eq
  | none =>
    rw [eq] at h
    rw [reroot_incidence d P.2 P.1 _ h]
    simp only [adjacency,edge]
    ac_rfl

theorem join_incidence [DecidableEq D] (a b : D) (P Q S : Piece V D) (h : join a b P Q=some S) :
    adjacency S + {edge (.inl a) (origin S.1)} + {edge (.inl b) (origin S.2)} =
      adjacency P + adjacency Q + {edge (origin S.1) (origin S.2)} := by
  unfold join at h
  cases l : cut a P with
  | none => simp [l] at h
  | some x =>
    cases r : cut b Q with
    | none => simp [l,r] at h
    | some y =>
      rw [l,r] at h
      have e : (x,y)=S := Option.some.inj h
      rw [←e,←cut_incidence _ _ _ l,←cut_incidence _ _ _ r]
      simp only [adjacency,interior,origin,add_zero]
      ac_rfl

end MostLikelyDelaunay.PlaneEmbeddingIncidence
