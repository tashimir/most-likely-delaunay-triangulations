-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridEdgeListGlobalWidth

namespace MostLikelyDelaunay.GridComponentSeparation
open GridEdgeListProducer PlaneLayoutGrid

abbrev Table := List (ℕ × Coord)
def span (c : Table) := (c.map (fun p => p.2.1)).max?.getD 0+1
def shift (k : ℕ) (p : Coord) : Coord := (p.1+k,p.2)

theorem inside (c : Table) (e) (mem : e∈c) : e.2.1<span c := by
  have h : e.2.1∈c.map (fun p => p.2.1) := List.mem_map.mpr ⟨e,mem,rfl⟩
  exact Nat.lt_succ_of_le (List.le_max?_getD_of_mem h)

theorem combine_start {c : Table} {cs : List Table} (k : ℕ) :
    combine (c::cs) k=c.map (fun p => (p.1,shift k p.2))++combine cs (k+span c) := rfl

theorem downstream (cs : List Table) (k : ℕ) (q) (mem : q∈combine cs k) : k≤q.2.1 := by
  induction cs generalizing k with
  | nil => simp [combine] at mem
  | cons c cs ih =>
    rw [combine_start] at mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_add_left _ _
    · exact (Nat.le_add_right k _).trans (ih (k+span c) h)

theorem mix_bounds (x y low high t : ℚ) (hx : low≤x ∧ x≤high) (hy : low≤y ∧ y≤high)
    (ht : 0≤t ∧ t≤1) : low≤mix x y t ∧ mix x y t≤high := by
  unfold mix
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ht.2),mul_nonneg (sub_nonneg.mpr hy.1) ht.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ht.2),mul_nonneg (sub_nonneg.mpr hy.2) ht.1]

theorem disjoint_slabs (c : Table) (cs : List Table) (k : ℕ)
    (a b x y : ℕ × Coord) (ha : a∈c) (hb : b∈c)
    (hx : x∈combine cs (k+span c)) (hy : y∈combine cs (k+span c))
    (s t : ℚ) (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) :
    mix ((shift k a.2).1 : ℚ) ((shift k b.2).1 : ℚ) s < mix (x.2.1 : ℚ) (y.2.1 : ℚ) t := by
  have ac := inside c a ha
  have bc := inside c b hb
  have xc := downstream cs (k+span c) x hx
  have yc := downstream cs (k+span c) y hy
  let L : ℚ := ↑(k+span c)
  have la : (0 : ℚ)≤↑(a.2.1+k) ∧ (↑(a.2.1+k) : ℚ)≤L-1 := ⟨by positivity,by
    have hh : a.2.1+k+1≤k+span c := by omega
    have h : (↑(a.2.1+k) : ℚ)+1≤L := by dsimp only [L]; exact_mod_cast hh
    linarith⟩
  have lb : (0 : ℚ)≤↑(b.2.1+k) ∧ (↑(b.2.1+k) : ℚ)≤L-1 := ⟨by positivity,by
    have hh : b.2.1+k+1≤k+span c := by omega
    have h : (↑(b.2.1+k) : ℚ)+1≤L := by dsimp only [L]; exact_mod_cast hh
    linarith⟩
  have ux : L≤(x.2.1 : ℚ) := by dsimp only [L]; exact_mod_cast xc
  have uy : L≤(y.2.1 : ℚ) := by dsimp only [L]; exact_mod_cast yc
  have left := (mix_bounds _ _ _ _ s la lb hs).2
  have right := (mix_bounds _ _ L (max (x.2.1 : ℚ) y.2.1) t ⟨ux,le_max_left ..⟩ ⟨uy,le_max_right ..⟩ ht).1
  change mix (↑(a.2.1+k)) (↑(b.2.1+k)) s < _
  linarith

theorem translated (a b : Coord) (k : ℕ) (s : ℚ) :
    mix ((shift k a).1 : ℚ) ((shift k b).1 : ℚ) s=mix a.1 b.1 s+k ∧
      mix ((shift k a).2 : ℚ) ((shift k b).2 : ℚ) s=mix a.2 b.2 s := by
  constructor
  · simp only [shift,Nat.cast_add,mix]; ring
  · rfl
end MostLikelyDelaunay.GridComponentSeparation
