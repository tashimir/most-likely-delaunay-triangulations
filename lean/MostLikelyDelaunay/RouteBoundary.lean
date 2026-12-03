-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteSimple

namespace MostLikelyDelaunay.RouteBoundary

open BarOutline RouteWalk RouteSimple

theorem walk_via (a b : Grid) (xs ys : List Grid) :
    walk a (xs++b::ys) = walk a (xs++[b]) ++ walk b ys := by
  induction xs generalizing a with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,ih,List.append_assoc]

def targets (b : Bar) := b.down.flatMap (detour false b.level) ++
    ((b.right+10,b.level-10)::(b.right+10,b.level+10)::
    (b.up.flatMap (detour true b.level) ++ [(b.left-10,b.level+10),start b]))

theorem as_walk (b : Bar) : boundary b = walk (start b) (targets b) := by
  unfold boundary corners
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [trace_eq]
  simp [targets,start,List.append_assoc]

theorem parts (b : Bar) : boundary b =
    chain false b.level (b.left-10) (b.right+10) b.down ++
    (stroke (b.right+10,b.level-10) (b.right+10,b.level+10) ++
    (chain true b.level (b.right+10) (b.left-10) b.up ++
     stroke (b.left-10,b.level+10) (b.left-10,b.level-10))) := by
  rw [as_walk]
  unfold targets
  rw [walk_via]
  change walk (b.left-10,base false b.level) (b.down.flatMap (detour false b.level) ++
    [(b.right+10,base false b.level)]) ++ (_ ++ walk _ (_ ++ _)) = _
  rw [chain_walk,walk_via]
  change _ ++ (_ ++ (walk (b.right+10,base true b.level) (b.up.flatMap (detour true b.level) ++
    [(b.left-10,base true b.level)]) ++ (stroke _ _ ++ []))) = _
  rw [chain_walk,List.append_nil]
  rfl

def WellFormed (b : Bar) := Good false b.level (b.left-10) (b.right+10) b.down ∧
    Good true b.level (b.right+10) (b.left-10) b.up

private theorem join {a b : List Grid} (ha : a.Nodup) (hb : b.Nodup)
    (sep : ∀ p∈a, p∈b → False) : (a++b).Nodup :=
  List.nodup_append.mpr ⟨ha,hb,fun p hp _ hq eq => sep p hp (eq ▸ hq)⟩

theorem simple {b : Bar} (h : WellFormed b) : (boundary b).Nodup := by
  rw [parts]
  obtain ⟨nd0,cover0⟩ := chain_simple h.1
  obtain ⟨nd1,cover1⟩ := chain_simple h.2
  have width := progress h.1
  simp only [base,coord,Bool.false_eq_true,↓reduceIte] at cover0 cover1 width
  apply join nd0
  · apply join (stroke_unique ..)
    · apply join nd1 (stroke_unique ..)
      intro p ht hl
      have := cover1 p ht
      have := (vertical ..).mp hl
      omega
    · intro p hr hin
      have := (vertical ..).mp hr
      rcases List.mem_append.mp hin with ht|hl
      · have := cover1 p ht; omega
      · have := (vertical ..).mp hl; omega
  · intro p hb hin
    have := cover0 p hb
    rcases List.mem_append.mp hin with hr|hin
    · have := (vertical ..).mp hr; omega
    · rcases List.mem_append.mp hin with ht|hl
      · have := cover1 p ht; omega
      · have := (vertical ..).mp hl; omega

end MostLikelyDelaunay.RouteBoundary
