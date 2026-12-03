-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteBoundary

namespace MostLikelyDelaunay.RouteInduced

open RouteBoundary BarOutline RouteWalk RouteSimple

def EvenBar (b : Bar) := b.left%2=0 ∧ b.right%2=0 ∧ b.level%2=0 ∧
    (∀ a∈b.down, EvenPoint a) ∧ ∀ a∈b.up, EvenPoint a

def path (P : Grid → Grid → Prop) (a : Grid) : List Grid → Prop
  | [] => True
  | b::bs => P a b ∧ path P b bs

theorem path_nodes {P a xs} (h : path P a xs) : ∀ xy∈nodes a xs, P xy.1 xy.2 := by
  induction xs generalizing a with
  | nil => simp [nodes]
  | cons b bs ih =>
    intro xy hx; rcases List.mem_cons.mp hx with rfl|hxy
    · exact h.1
    · exact ih h.2 _ hxy

theorem via {P a b xs ys} (h : path P a (xs++[b])) (h' : path P b ys) :
    path P a (xs++b::ys) := by
  induction xs generalizing a with
  | nil => exact ⟨h.1,h'⟩
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

theorem chain_aligned (up : Bool) (h s t : ℤ) (xs : List Arm) :
    path Aligned (s,base up h) (xs.flatMap (detour up h) ++ [(t,base up h)]) := by
  induction xs generalizing s with
  | nil => exact ⟨Or.inr rfl,True.intro⟩
  | cons a as ih =>
    cases up
    · exact ⟨Or.inr rfl,Or.inl rfl,Or.inr rfl,Or.inl rfl,ih (a.1+20)⟩
    · exact ⟨Or.inr rfl,Or.inl rfl,Or.inr rfl,Or.inl rfl,ih (a.1-20)⟩

theorem aligned (b : Bar) : path Aligned (start b) (targets b) := by
  apply via (chain_aligned false b.level _ _ _)
  refine ⟨Or.inl rfl,via (chain_aligned true b.level _ _ _) ?_⟩
  exact ⟨Or.inl rfl,True.intro⟩

private theorem detour_even {a : Arm} {h : ℤ} {up : Bool} (hh : h%2=0) (ha : EvenPoint a)
    {p : Grid} (hp : p∈detour up h a) : EvenPoint p := by
  unfold EvenPoint at ha ⊢
  cases up <;> simp only [detour,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hp <;>
    rcases hp with rfl|rfl|rfl|rfl <;> constructor <;> dsimp <;> omega

theorem even_targets {b : Bar} (eb : EvenBar b) :
    EvenPoint (start b) ∧ ∀ p∈targets b, EvenPoint p := by
  rcases eb with ⟨hl,hr,hh,hd,hu⟩
  have start_even : EvenPoint (start b) := by constructor <;> dsimp [start] <;> omega
  refine ⟨start_even,fun p hp => ?_⟩
  simp only [targets,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at hp
  rcases hp with ⟨a,ha,hit⟩ | rfl | rfl | ⟨a,ha,hit⟩ | rfl | rfl
  all_goals first | exact detour_even hh (hd _ ha) hit | exact detour_even hh (hu _ ha) hit |
    exact start_even | constructor <;> dsimp <;> omega

theorem even_path {a : Grid} {xs : List Grid} (ha : EvenPoint a)
    (hx : ∀ p∈xs, EvenPoint p) : path (fun u v => EvenPoint u ∧ EvenPoint v) a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨⟨ha,hx _ (.head _)⟩,ih (hx _ (.head _)) (fun p hp => hx p (.tail _ hp))⟩

theorem no_chords {b : Bar} (eb : EvenBar b) {p q : Grid} (hp : p∈boundary b) (hq : q∈boundary b) :
    RouteGeometry.adjacent p q ↔ consecutiveOn (start b) (targets b) p q := by
  obtain ⟨hs,ht⟩ := even_targets eb
  rw [as_walk] at hp hq
  exact induced_walk _ _ (path_nodes (even_path hs ht)) (path_nodes (aligned b)) hp hq

end MostLikelyDelaunay.RouteInduced
