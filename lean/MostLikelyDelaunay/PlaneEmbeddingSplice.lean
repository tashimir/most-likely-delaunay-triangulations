-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingTree
import Mathlib.Algebra.Order.Group.Multiset

namespace MostLikelyDelaunay.PlaneEmbeddingSplice

inductive Branch (V D : Type)
  | tip (port : D)
  | node (vertex : V) (left right : Branch V D)

abbrev Piece (V D : Type) := Branch V D × Branch V D

def ports : Branch V D → Multiset D
  | .tip d => {d}
  | .node _ l r => ports l + ports r

def vertices : Branch V D → Multiset V
  | .tip _ => 0
  | .node v l r => {v} + vertices l + vertices r

def tips (p : Piece V D) := ports p.1 + ports p.2
def nodes (p : Piece V D) := vertices p.1 + vertices p.2

def star (v : V) (a b c : D) : Piece V D := (.tip a,.node v (.tip b) (.tip c))

def reroot [DecidableEq D] (d : D) : Branch V D → Branch V D → Option (Branch V D)
  | .tip a,back => if d=a then some back else none
  | .node v l r,back =>
    match reroot d l (.node v r back) with
    | some out => some out
    | none => reroot d r (.node v back l)

theorem reroot_complete [DecidableEq D] (d : D) (b back : Branch V D) (h : d∈ports b) :
    ∃ t, reroot d b back=some t := by
  induction b generalizing back with
  | tip a =>
    have eq : d=a := by simpa [ports] using h
    exact ⟨back,by simp [reroot,eq]⟩
  | node v l r ihl ihr =>
    change d∈ports l + ports r at h
    simp only [reroot]
    cases eq : reroot d l (.node v r back) with
    | some a => exact ⟨a,rfl⟩
    | none =>
      rcases Multiset.mem_add.mp h with h|h
      · obtain ⟨a,ha⟩ := ihl (.node v r back) h; rw [eq] at ha; contradiction
      · exact ihr (.node v back l) h

theorem reroot_spec [DecidableEq D] (d : D) (b back out : Branch V D) (h : reroot d b back=some out) :
    ports out + {d} = ports b + ports back ∧ vertices out = vertices b + vertices back := by
  induction b generalizing back out with
  | tip a =>
    simp only [reroot] at h
    split at h
    · subst_vars
      obtain rfl := Option.some.inj h
      simp [ports,vertices,add_comm]
    · contradiction
  | node v l r ihl ihr =>
    simp only [reroot] at h
    cases eq : reroot d l (.node v r back) with
    | some g =>
      rw [eq] at h
      obtain rfl := Option.some.inj h
      obtain ⟨a,b⟩ := ihl _ _ eq
      exact ⟨by simpa [ports,add_assoc] using a,by simpa [vertices,add_comm,add_left_comm,add_assoc] using b⟩
    | none =>
      rw [eq] at h
      obtain ⟨a,b⟩ := ihr _ _ h
      exact ⟨by simpa [ports,add_comm,add_left_comm,add_assoc] using a,
        by simpa [vertices,add_comm,add_left_comm,add_assoc] using b⟩

def cut [DecidableEq D] (d : D) (p : Piece V D) :=
  (reroot d p.1 p.2).orElse (fun _ => reroot d p.2 p.1)

theorem cut_complete [DecidableEq D] (d : D) (p : Piece V D) (h : d∈tips p) :
    ∃ u, cut d p=some u := by
  unfold cut
  cases eq : reroot d p.1 p.2 with
  | some a => exact ⟨a,rfl⟩
  | none =>
    rcases Multiset.mem_add.mp h with hl|hr
    · obtain ⟨a,ha⟩ := reroot_complete d _ p.2 hl; rw [eq] at ha; contradiction
    · exact reroot_complete d _ p.1 hr

theorem cut_spec [DecidableEq D] (d : D) (p : Piece V D) (u : Branch V D) (h : cut d p=some u) :
    ports u+{d}=tips p ∧ vertices u=nodes p := by
  unfold cut at h
  cases eq : reroot d p.1 p.2 with
  | some a =>
    rw [eq] at h
    have h' : some a=some u := h
    rw [Option.some.inj h'] at eq
    exact reroot_spec d _ _ u eq
  | none =>
    rw [eq] at h
    have facts := reroot_spec d p.2 p.1 u h
    simpa only [tips,nodes,add_comm (ports p.2),add_comm (vertices p.2)] using facts

def join [DecidableEq D] (a b : D) (P Q : Piece V D) : Option (Piece V D) := do
  let l ← cut a P
  let r ← cut b Q
  return (l,r)

theorem join_complete [DecidableEq D] (a b : D) (P Q : Piece V D)
    (ha : a∈tips P) (hb : b∈tips Q) : ∃ S, join a b P Q=some S := by
  obtain ⟨l,hl⟩ := cut_complete a P ha
  obtain ⟨r,hr⟩ := cut_complete b Q hb
  exact ⟨(l,r),by simp [join,hl,hr]⟩

theorem join_spec [DecidableEq D] (a b : D) (P Q S : Piece V D) (h : join a b P Q=some S) :
    tips S + {a} + {b}=tips P + tips Q ∧ nodes S=nodes P+nodes Q := by
  unfold join at h
  cases l : cut a P with
  | none => simp [l] at h
  | some x =>
    cases r : cut b Q with
    | none => simp [l,r] at h
    | some y =>
      rw [l,r] at h
      have k : (x,y)=S := Option.some.inj h
      rw [←k]
      obtain ⟨hx,vx⟩ := cut_spec a P x l
      obtain ⟨hy,vy⟩ := cut_spec b Q y r
      exact ⟨by rw [←hx,←hy]; unfold tips; dsimp; ac_rfl,by simp only [nodes,vx,vy]⟩

end MostLikelyDelaunay.PlaneEmbeddingSplice
