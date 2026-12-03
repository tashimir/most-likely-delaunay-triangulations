-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GeometryAssembly
import MostLikelyDelaunay.ObservationMask

namespace MostLikelyDelaunay.GeometrySupports

open CellRealization GeometryLabels GeometryAssembly GridCurves

variable {ps cs : Separate.Family k} {Q : Fin k→Type*}
  [∀ b,Fintype (Q b)] (records : ∀ b,Q b→Cell)

def pos (r : ℕ) (q : Sigma Q) : Grid := (moveCell r q.1 (records q.1 q.2)).pos

private theorem reaches_iff (x : Point) (c : Cell) :
    LatticePacking.reaches (realPoint x) c.pos ↔ (VoronoiSegment.sq x (centre c.pos):ℝ)≤(11/10:ℝ)^2 := by
  simp [LatticePacking.reaches,LatticePacking.sqdist,LatticePacking.centre,realPoint,VoronoiSegment.sq,centre]

omit [∀ b,Fintype (Q b)] in
theorem uniquePos
    (centers : ∀ b q,centre (records b q).pos∈cs b)
    (unique : ∀ b,Function.Injective (fun q => (records b q).pos)) :
    Function.Injective (pos records (Separate.radius ps cs)) := by
  rintro ⟨i,q⟩ ⟨j,s⟩ equal
  let r := Separate.radius ps cs
  by_cases same : i=j
  · subst j
    have coordinates := equal
    change (_,_) = (_,_) at coordinates
    have x := congrArg Prod.fst coordinates
    have y := congrArg Prod.snd coordinates
    have z : q=s := unique i (Prod.ext (add_right_cancel x) y)
    subst s; rfl
  · have sep := Separate.separated same
      (Separate.fits (ps:=ps) (cs:=cs) (.inr (centers i q)))
      (Separate.fits (ps:=ps) (cs:=cs) (.inr (centers j s)))
    rw [←cen,←cen] at sep
    change (moveCell r i (records i q)).pos=(moveCell r j (records j s)).pos at equal
    rw [equal] at sep
    norm_num [r,VoronoiSegment.sq] at sep

variable {xs : List Point}
def support {r : ℕ} (charts : ∀ b q,Chart xs (moveCell r b (records b q))) (b) (q : Q b) :=
  Finset.univ.image (charts b q).vertex

private theorem incident {r : ℕ} (charts : ∀ b q,Chart xs (moveCell r b (records b q))) (x : Label xs)
    (q : Sigma Q) (hq : q∈ObservationMask.sources (support records charts) x) :
    LatticePacking.reaches (realPoint (xs.get x)) (pos records r q) := by
  obtain ⟨i,_,hit⟩ := Finset.mem_image.mp ((ObservationMask.mem_sources _ _ _).mp hq)
  rw [←hit,(charts _ _).reads]
  apply (reaches_iff _ _).2
  rw [vertices_unit _ (show site _ i∈vertices _ from List.getElem_mem ..)]
  norm_num

theorem bounds
    (centers : ∀ b q,centre (records b q).pos∈cs b)
    (unique : ∀ b,Function.Injective (fun q => (records b q).pos))
    (charts : ∀ b q,Chart xs (moveCell (Separate.radius ps cs) b (records b q))) (x : Label xs) :
    (ObservationMask.sources (support records charts) x).card≤2 ∧
    ∀ a∈ObservationMask.sources (support records charts) x,
      ∀ b∈ObservationMask.sources (support records charts) x,a.1=b.1 := by
  let r := Separate.radius ps cs
  refine ⟨LatticePacking.at_most_two _ (uniquePos records centers unique) _ _ (fun q hq => incident records charts x q hq),?_⟩
  intro a ha b hb
  by_contra neq
  have upper:=LatticePacking.pair_distance (incident records charts x a ha) (incident records charts x b hb)
  have lower:=Separate.separated neq (Separate.fits (ps:=ps) (cs:=cs) (.inr (centers a.1 a.2)))
    (Separate.fits (ps:=ps) (cs:=cs) (.inr (centers b.1 b.2)))
  rw [←cen,←cen] at lower
  have lowReal : (16:ℝ)≤LatticePacking.sqdist (LatticePacking.centre (pos records r a)) (LatticePacking.centre (pos records r b)) := by
    have cast (u v : Grid) : (VoronoiSegment.sq (centre u) (centre v):ℝ) =
        LatticePacking.sqdist (LatticePacking.centre u) (LatticePacking.centre v) := by
      simp [VoronoiSegment.sq,centre,LatticePacking.sqdist,LatticePacking.centre]
    rw [←cast]
    exact_mod_cast lower
  linarith

end MostLikelyDelaunay.GeometrySupports
