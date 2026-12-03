-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.LocalCircumdisk
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Ring.Real

namespace MostLikelyDelaunay.DiskUnionInterior

open IncirclePolynomial LocalCircumdisk

def closedDisk (c : Point) : Set Point := {p | sqdist p c ≤ 1}
def openDisk (c : Point) : Set Point := {p | sqdist p c < 1}
def unionDisks (S : Finset Point) : Set Point := ⋃ c ∈ S, closedDisk c

def Separated (S : Finset Point) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, c ≠ d → 4 ≤ sqdist c d

private theorem continuous_sq (c : Point) : Continuous (fun p => sqdist p c) := by
  change Continuous (fun p : Point => (p.1-c.1)^2 + (p.2-c.2)^2)
  fun_prop

theorem closed_disk (c : Point) : IsClosed (closedDisk c) :=
  isClosed_le (continuous_sq c) continuous_const

theorem open_disk (c : Point) : IsOpen (openDisk c) :=
  isOpen_lt (continuous_sq c) continuous_const

theorem closed_union (S : Finset Point) : IsClosed (unionDisks S) :=
  isClosed_biUnion_finset fun c _ => closed_disk c

theorem mem_union {p : Point} {S : Finset Point} :
    p ∈ unionDisks S ↔ ∃ c ∈ S, p ∈ closedDisk c := by simp [unionDisks]

private theorem parallelogram (p c d : Point) :
    sqdist c d + ((2*p.1-c.1-d.1)^2+(2*p.2-c.2-d.2)^2) =
      2*sqdist p c + 2*sqdist p d := by
  change (c.1-d.1)^2+(c.2-d.2)^2 + _ =
    2*((p.1-c.1)^2+(p.2-c.2)^2)+2*((p.1-d.1)^2+(p.2-d.2)^2)
  ring

theorem interior_disjoint {c d : Point} (hcd : 4 ≤ sqdist c d) :
    Disjoint (openDisk c) (closedDisk d) := by
  apply Set.disjoint_left.mpr
  intro p hc hd
  change sqdist p c < 1 at hc
  change sqdist p d ≤ 1 at hd
  linarith only [parallelogram p c d, hc, hd, hcd,
    sq_nonneg (2*p.1-c.1-d.1), sq_nonneg (2*p.2-c.2-d.2)]

private theorem opposite {p c d : Point} (hc : sqdist p c = 1) (hd : sqdist p d ≤ 1)
    (hcd : 4 ≤ sqdist c d) : d = (2*p.1-c.1,2*p.2-c.2) := by
  have x : (2*p.1-c.1-d.1)^2 = 0 := by
    linarith only [parallelogram p c d,hc,hd,hcd,sq_nonneg (2*p.1-c.1-d.1),sq_nonneg (2*p.2-c.2-d.2)]
  have y : (2*p.2-c.2-d.2)^2 = 0 := by
    linarith only [parallelogram p c d,hc,hd,hcd,sq_nonneg (2*p.1-c.1-d.1),sq_nonneg (2*p.2-c.2-d.2)]
  apply Prod.ext
  · dsimp; linarith only [sq_eq_zero_iff.mp x]
  · dsimp; linarith only [sq_eq_zero_iff.mp y]

private noncomputable def tangent (p c : Point) (t : ℝ) : Point :=
  (p.1-t*(p.2-c.2),p.2+t*(p.1-c.1))

private theorem tangent_out {p c d : Point} (hp : sqdist p c = 1)
    (hd : d=c ∨ d=(2*p.1-c.1,2*p.2-c.2)) {t : ℝ} (ht : 0<t) :
    tangent p c t ∉ closedDisk d := by
  have eq : sqdist (tangent p c t) d = (1+t^2)*sqdist p c := by
    rcases hd with rfl | rfl <;> unfold sqdist normSq tangent <;> dsimp <;> ring
  change ¬ sqdist _ _ ≤ 1
  rw [eq,hp,mul_one]
  linarith only [sq_pos_of_pos ht]

theorem boundary_escape (S : Finset Point) (sep : Separated S) {p c : Point}
    (hc : c∈S) (hp : sqdist p c = 1) {U : Set Point} (hu : IsOpen U) (pu : p∈U) :
    ∃ y ∈ U, y ∉ unionDisks S := by
  classical
  let far := S.filter (fun d => 1 < sqdist p d)
  have away : p ∉ unionDisks far := by
    rintro h
    obtain ⟨d,hd,hit⟩ := mem_union.mp h
    exact (not_lt_of_ge (show sqdist p d ≤ 1 from hit)) (Finset.mem_filter.mp hd).2
  let W := U ∩ (unionDisks far)ᶜ
  have hW : IsOpen W := hu.inter (closed_union far).isOpen_compl
  have zero : tangent p c 0 = p := by simp [tangent]
  have cont : Continuous (tangent p c) := by unfold tangent; fun_prop
  have here : (0:ℝ) ∈ tangent p c ⁻¹' W := by
    change tangent p c 0 ∈ W
    rw [zero]; exact ⟨pu,away⟩
  obtain ⟨e,he,inside⟩ := Metric.isOpen_iff.mp (hW.preimage cont) 0 here
  have ht : 0<e/2 := by linarith
  have step : tangent p c (e/2) ∈ W := by
    apply inside
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    linarith
  refine ⟨_,step.1,?_⟩
  rintro h
  obtain ⟨d,hd,hit⟩ := mem_union.mp h
  by_cases hfar : 1 < sqdist p d
  · exact step.2 (mem_union.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hfar⟩,hit⟩)
  · have side : d = c ∨ d = (2*p.1-c.1,2*p.2-c.2) := by
      by_cases hdc : d = c
      · exact Or.inl hdc
      · exact Or.inr (opposite hp (le_of_not_gt hfar) (sep c hc d hd (Ne.symm hdc)))
    exact tangent_out hp side ht hit

theorem interior_union (S : Finset Point) (sep : Separated S) :
    interior (unionDisks S) = ⋃ c ∈ S, openDisk c := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨c,hc,hit⟩ := mem_union.mp (interior_subset hp)
    have strict : sqdist p c < 1 := by
      by_contra! h
      have eq := le_antisymm (show sqdist p c ≤ 1 from hit) h
      obtain ⟨_,inside,out⟩ := boundary_escape S sep hc eq isOpen_interior hp
      exact out (interior_subset inside)
    exact Set.mem_iUnion₂.mpr ⟨c,hc,strict⟩
  · intro p hp
    obtain ⟨c,hc,hit⟩ := Set.mem_iUnion₂.mp hp
    apply interior_maximal (fun x hx => mem_union.mpr ⟨c,hc,(show sqdist x c < 1 from hx).le⟩)
      (open_disk c) hit

theorem connected_in_single_disk (S : Finset Point) (sep : Separated S) {U : Set Point}
    (hu : IsOpen U) (con : IsConnected U) (cover : U ⊆ unionDisks S) :
    ∃ c ∈ S, U ⊆ openDisk c := by
  classical
  have all : U ⊆ ⋃ c ∈ S, openDisk c := by
    rw [← interior_union S sep]
    exact interior_maximal cover hu
  obtain ⟨p,hp⟩ := con.nonempty
  obtain ⟨c,hc,inner⟩ := Set.mem_iUnion₂.mp (all hp)
  let rest := ⋃ d ∈ S.erase c, openDisk d
  have hrest : IsOpen rest := isOpen_iUnion (fun d => isOpen_iUnion fun _ => open_disk d)
  have dis : Disjoint (openDisk c) rest := by
    apply Set.disjoint_left.mpr
    intro x hxc hxr
    obtain ⟨d,hd,hxd⟩ := Set.mem_iUnion₂.mp hxr
    obtain ⟨nd,sd⟩ := Finset.mem_erase.mp hd
    apply Set.disjoint_left.mp (interior_disjoint (sep c hc d sd (Ne.symm nd))) hxc
    exact (show sqdist x d < 1 from hxd).le
  have split : U ⊆ openDisk c ∪ rest := by
    intro x hx
    obtain ⟨d,hd,hit⟩ := Set.mem_iUnion₂.mp (all hx)
    by_cases eq : d=c
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨eq,hd⟩,hit⟩)
  exact ⟨c,hc,con.isPreconnected.subset_left_of_subset_union (open_disk c) hrest dis split ⟨p,hp,inner⟩⟩

theorem exists_free (S : Finset Point) (sep : Separated S) {U : Set Point} (hu : IsOpen U)
    (con : IsConnected U) (esc : ∀ c∈S, ¬ U ⊆ closedDisk c) : ∃ x∈U, x ∉ unionDisks S := by
  by_contra! full
  obtain ⟨c,hc,inc⟩ := connected_in_single_disk S sep hu con full
  exact esc c hc fun x hx => (show sqdist x c < 1 from inc hx).le

theorem separated_iff (S : Finset Point) : Separated S ↔
    ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (openDisk c) (openDisk d) := by
  constructor
  · intro sep c hc d hd ne
    exact (interior_disjoint (sep c hc d hd ne)).mono_right fun p h => (show sqdist p d < 1 from h).le
  · intro dis c hc d hd ne
    by_contra! near
    let p : Point := ((c.1+d.1)/2,(c.2+d.2)/2)
    have half₁ : 4*sqdist p c = sqdist c d := by
      unfold sqdist normSq; dsimp [p]; ring
    have half₂ : 4*sqdist p d = sqdist c d := by
      unfold sqdist normSq; dsimp [p]; ring
    exact Set.disjoint_left.mp (dis c hc d hd ne)
      (show p ∈ openDisk c from (by change sqdist p c < 1; linarith only [half₁,near]))
      (show p ∈ openDisk d from (by change sqdist p d < 1; linarith only [half₂,near]))

theorem separated_of_even_lattice (S : Finset Point)
    (grid : ∀ c∈S, ∃ a b : ℤ, c = (2*(a:ℝ),2*(b:ℝ))) : Separated S := by
  intro c hc d hd ne
  obtain ⟨a,b,rfl⟩ := grid c hc
  obtain ⟨u,v,rfl⟩ := grid d hd
  have diff : a ≠ u ∨ b ≠ v := by
    by_contra! eq
    exact ne (by rw [eq.1,eq.2])
  have gap {s t : ℤ} (hn : s≠t) : 1 ≤ (s-t)^2 := by
    have non : 0 < (s-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    omega
  have intBound : 1 ≤ (a-u)^2+(b-v)^2 := by
    rcases diff with h | h
    · linarith only [gap h,sq_nonneg (b-v)]
    · linarith only [gap h,sq_nonneg (a-u)]
  have realBound : (1:ℝ) ≤ ((a:ℝ)-u)^2+((b:ℝ)-v)^2 := by exact_mod_cast intBound
  change 4 ≤ (2*(a:ℝ)-2*u)^2+(2*(b:ℝ)-2*v)^2
  nlinarith only [realBound]

theorem free_from_vertices (S : Finset Point) (sep : Separated S) {U : Set Point}
    (hu : IsOpen U) (con : IsConnected U) (witness : ∀ c∈S, ∃ v∈closure U, v∉closedDisk c) :
    ∃ x∈U, x∉unionDisks S := by
  apply exists_free S sep hu con
  intro c hc cover
  obtain ⟨v,hv,out⟩ := witness c hc
  exact out (closure_minimal cover (closed_disk c) hv)

end MostLikelyDelaunay.DiskUnionInterior
