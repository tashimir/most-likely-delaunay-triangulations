-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RationalClearance

namespace MostLikelyDelaunay.RationalClearanceCompletion

open GridCurves ProtectedCells CompletionBoxes RationalClearance

structure Disk where
  centre : Point
  squaredRadius : ℚ
  deriving DecidableEq

structure Request where
  target : Disk
  witness : Point
  sides : List (Point × Point)

def Request.constraints (w : Request) (protectedDisks : List Disk) : List Constraint :=
  .insideDisk w.target.centre w.target.squaredRadius ::
  w.sides.map (fun e => .leftOf e.1 e.2) ++
  protectedDisks.map (fun d => .outsideDisk d.centre d.squaredRadius)

def Request.box (w : Request) (ds : List Disk) := makeBox w.witness (w.constraints ds)

def Request.admissible (w : Request) (ds : List Disk) (x : Point) : Prop :=
  distSq w.target.centre x < w.target.squaredRadius ∧
  (∀ e ∈ w.sides, 0 < orient e.1 e.2 x) ∧
  ∀ d ∈ ds, d.squaredRadius < distSq d.centre x

private theorem admissible_iff (w : Request) (ds : List Disk) (x : Point) :
    w.admissible ds x ↔ ∀ g ∈ w.constraints ds, 0 < value g x := by
  constructor
  · rintro ⟨target,sides,disks⟩ g hg
    rcases List.mem_cons.mp hg with rfl | tail
    · exact sub_pos.mpr target
    rcases List.mem_append.mp tail with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact sides e he
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact sub_pos.mpr (disks d hd)
  · intro all
    refine ⟨sub_pos.mp (all _ (.head ..)),?_,?_⟩
    · intro e he
      exact all _ (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)))
    · intro d hd
      exact sub_pos.mp (all _ (.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩))))

theorem Request.box_spec (w : Request) (ds : List Disk) (h : w.admissible ds w.witness) :
    0 < (w.box ds).radius ∧ ∀ x, (w.box ds).contains x → w.admissible ds x := by
  obtain ⟨positive,all⟩ := preserves w.witness (w.constraints ds) ((admissible_iff ..).mp h)
  exact ⟨positive,fun x hx => (admissible_iff ..).mpr (all x hx)⟩

theorem distSq_cast (c x : Point) :
    (distSq c x : ℝ) = distanceSq x (realPoint c) := by
  simp [distSq,distanceSq,LocalCircumdisk.sqdist,IncirclePolynomial.normSq,realPoint]

theorem complete_from_witnesses (S : Finset Point) (ds : List Disk) (ws : List Request)
    (keep : Center → ℝ → Prop)
    (valid : ∀ w ∈ ws, w.admissible ds w.witness)
    (cover : ∀ o r, EmptyDisk S o r → 4 ≤ (S.filter (fun p => distanceSq p o = r)).card →
      ¬keep o r → ∃ w ∈ ws, realPoint w.target.centre=o ∧ (w.target.squaredRadius:ℝ)=r) :
    let T := finish S (ws.map (fun w => w.box ds))
    S ⊆ T ∧ T.card = S.card + ws.length ∧
    (∀ d ∈ ds, T.filter (fun x => distSq d.centre x ≤ d.squaredRadius) =
               S.filter (fun x => distSq d.centre x ≤ d.squaredRadius)) ∧
    ∀ o r, EmptyDisk T o r → 4 ≤ (T.filter (fun p => distanceSq p o = r)).card → keep o r := by
  let boxes := ws.map (fun w => w.box ds)
  let regions := fun (d : {d : Disk // d ∈ ds}) (x : Point) =>
    distSq d.val.centre x ≤ d.val.squaredRadius
  have positive (b) (hb : b ∈ boxes) : 0<b.radius := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact (w.box_spec ds (valid w hw)).1
  have clear (b) (hb : b ∈ boxes) (x) (hx : b.contains x) (d : {d : Disk // d ∈ ds}) :
      ¬ regions d x := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact not_le_of_gt (((w.box_spec ds (valid w hw)).2 x hx).2.2 d.val d.property)
  have covered (o r) (h : EmptyDisk S o r)
      (four : 4 ≤ (S.filter (fun p => distanceSq p o = r)).card) (bad : ¬keep o r) :
      ∃ b ∈ boxes, ∀ x, b.contains x → distanceSq x o < r := by
    obtain ⟨w,hw,rfl,rfl⟩ := cover o r h four bad
    refine ⟨w.box ds,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
    intro x hx
    rw [←distSq_cast]
    exact_mod_cast ((w.box_spec ds (valid w hw)).2 x hx).1
  obtain ⟨incl,count,preserved,triangles⟩ := CompletionBoxes.complete regions keep S boxes
    positive clear covered
  exact ⟨incl,by simpa [boxes] using count,fun d hd => preserved ⟨d,hd⟩,triangles⟩

end MostLikelyDelaunay.RationalClearanceCompletion
