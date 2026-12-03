-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputRestore

namespace MostLikelyDelaunay.BitGridInputRestore

open GridInsertion
variable {V : Type} [DecidableEq V]

inductive Shelling (a b : V) : List V → List V → List (V × V) → List (Step V) → Prop where
  | base : Shelling a b [a,b] [a,b] [(a,b)] []
  | reinsert {seen pre mid suf peers : List V} {es : List (V × V)} {steps : List (Step V)} {l r z : V}
    (prior : Shelling a b seen ((pre++[l])++(mid++r::suf)) es steps)
    (fresh : z ∉ seen) (neighbors : ∀ u ∈ peers, u ∈ l::(mid++[r])) :
    Shelling a b (z::seen) ((pre++[l])++(z::r::suf)) (es++peers.map (fun u => (z,u)))
      (steps++[⟨z,l,r⟩])

private theorem legal_append {s : State V} {ss tt : List (Step V)} (hs : s.Legal ss)
    (ht : (s.build ss).Legal tt) : s.Legal (ss++tt) := by
  induction ss generalizing s with
  | nil => exact ht
  | cons p ps ih => exact ⟨hs.1,ih hs.2 ht⟩

theorem shelling_correct {a b : V} (h : a≠b) {seen contour es steps}
    (shell : Shelling a b seen contour es steps) :
    let start := State.init a b
    let s := start.build steps
    start.Legal steps ∧ s.Good ∧ Contour s contour ∧ (∀ u, s.seen u ↔ u∈seen) ∧
    (∀ e ∈ es, s.edge e.1 e.2 ∧ s.edge e.2 e.1) ∧ s.time=seen.length := by
  induction shell with
  | base =>
    refine ⟨trivial,State.base _ _ h,base_contour h,fun u => by simp [State.build,State.init],?_,rfl⟩
    rintro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩
  | @reinsert seen pre mid suf peers es steps l r z prior fresh neighbors ih =>
    obtain ⟨legal,good,out,mem,edges,time⟩ := ih
    let s := (State.init a b).build steps
    let p : Step V := ⟨z,l,r⟩
    have hz : ¬s.seen z := fun hs => fresh ((mem z).1 hs)
    obtain ⟨ok,shape,fan⟩ := restore good hz pre mid suf out
    have hb : (State.init a b).build (steps++[p])=s.grow p := by simp [State.build,s]
    have hs : s.Legal [p] := ⟨ok,trivial⟩
    refine ⟨legal_append legal hs,?_,?_,?_,?_,?_⟩
    · rw [hb]; exact State.extend good ok
    · rw [hb]; exact shape
    · rw [hb]; intro u
      change u=z ∨ s.seen u ↔ u∈z::seen
      simp [s,mem]
    · rw [hb]; intro e he
      rcases List.mem_append.mp he with old|new
      · exact ⟨Or.inl (edges _ old).1,Or.inl (edges _ old).2⟩
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp new
        exact fan u (neighbors u hu)
    · rw [hb]
      change s.time+1=seen.length+1
      exact congrArg (·+1) time

def ranks {n m} (g : RoutingInput.Edges n m) {a b : Fin n} (h : a≠b)
    {seen contour es steps} (shell : Shelling a b seen contour es steps)
    (all : ∀ u, u∈seen) (len : seen.length ≤ n)
    (coverage : ∀ i, g i ∈ es ∨ ((g i).2,(g i).1)∈es) : GridRealizer.Ranks g :=
  let facts := shelling_correct h shell
  GridInsertion.ranksOf g _ facts.2.1 (fun u => (facts.2.2.2.1 u).2 (all u))
    (fun i => (coverage i).elim (fun e => (facts.2.2.2.2.1 _ e).1)
      (fun e => (facts.2.2.2.2.1 _ e).2))
    (facts.2.2.2.2.2.le.trans len)

end MostLikelyDelaunay.BitGridInputRestore
