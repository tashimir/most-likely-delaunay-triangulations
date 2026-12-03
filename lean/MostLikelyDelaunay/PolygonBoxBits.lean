-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.PolygonBox
import MostLikelyDelaunay.FaceHubBits
import MostLikelyDelaunay.RationalClearanceFaceBits

namespace MostLikelyDelaunay.PolygonBoxBits

open GridCurves RationalClearance RationalClearanceBits CompletionBoxes FaceHub

private theorem widen {q : ℚ} {A B : ℕ} (h : bounded q A) (le : A ≤ B) : bounded q B :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

private theorem widen_point {p : Point} {A B : ℕ} (h : pointBound p A) (le : A ≤ B) : pointBound p B :=
  ⟨widen h.1 le,widen h.2 le⟩

private theorem base_radius (h a b c : Point) (H : ℕ) (hh : pointBound h H)
    (ha : pointBound a H) (hb : pointBound b H) (hc : pointBound c H) :
    bounded (makeBox h (sides a b c)).radius (10*H+5) := by
  apply FaceHubBits.radius_bound
  intro z member
  rcases List.mem_cons.mp member with rfl | member
  · exact hh.1
  rcases List.mem_cons.mp member with rfl | member
  · exact hh.2
  obtain ⟨g,hg,hz⟩ := List.mem_flatMap.mp member
  have side (u v : Point) (hu : pointBound u H) (hv : pointBound v H)
      (mem : z ∈ data (.leftOf u v)) : bounded z H := by
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    exacts [hu.1,hu.2,hv.1,hv.2]
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  exacts [side _ _ ha hb hz,side _ _ hb hc hz,side _ _ hc ha hz]

private theorem carry_bound (cs vs : List Point) (b : Box) (H : ℕ)
    (hh : pointBound b.centre H) (hr : bounded b.radius (10*H+5))
    (centres : ∀ d ∈ cs, pointBound d H) (sites : ∀ v ∈ vs, pointBound v H) :
    pointBound (PolygonBox.carry cs vs b).centre (51*H+36) ∧
      bounded (PolygonBox.carry cs vs b).radius (58*H+40) := by
  unfold PolygonBox.carry
  cases found : (FaceWitness.pairs cs vs).find? (FaceWitness.accept cs b.centre) with
  | none => exact ⟨widen_point hh (by omega),widen hr (by omega)⟩
  | some cv =>
    obtain ⟨c,v⟩ := cv
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨c',hc,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨v',hv,eq⟩ := List.mem_map.mp rest
    change (c',v') = (c,v) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have ht := RationalClearanceFaceBits.time_bound cs (centres _ hc) hh (sites _ hv) centres
    have scale := minus (by unfold bounded height; decide : bounded 1 0) ht
    have size := times_bound scale hr
    refine ⟨(RationalClearanceFaceBits.interior_witness_bits cs (centres _ hc) hh (sites _ hv) centres).1,?_⟩
    simpa only [BoxTransport.move,show 0+(48*H+34)+1+(10*H+5)=58*H+40 by omega] using size

theorem build_bound (cs vs : List Point) (B : ℕ)
    (centres : ∀ d ∈ cs, pointBound d B) (sites : ∀ v ∈ vs, pointBound v B) :
    let H := 33*B+50+2*FaceHubBits.indexBits vs.toFinset cs.toFinset
    pointBound (PolygonBox.build cs vs).centre (51*H+36) ∧ bounded (PolygonBox.build cs vs).radius (510*H+365) := by
  intro H
  unfold PolygonBox.build
  cases found : FaceSeed.triangle? vs with
  | none =>
    have zero : bounded (0:ℚ) 0 := by unfold bounded height; decide
    exact ⟨⟨widen zero (Nat.zero_le _),widen zero (Nat.zero_le _)⟩,widen zero (Nat.zero_le _)⟩
  | some t =>
    obtain ⟨a,b,c⟩ := t
    have mem := (FaceSeed.mem_triples vs a b c).1 (List.mem_of_find?_eq_some found)
    let h := choose vs.toFinset cs.toFinset a b c
    let box := makeBox h (sides a b c)
    let dest := PolygonBox.carry cs vs box
    have hh : pointBound h H := FaceHubBits.choose_bound _ _ (sites _ mem.1) (sites _ mem.2.1) (sites _ mem.2.2)
    have le : B ≤ H := by dsimp [H]; omega
    have hb := base_radius h a b c H hh (widen_point (sites _ mem.1) le)
      (widen_point (sites _ mem.2.1) le) (widen_point (sites _ mem.2.2) le)
    have moved := carry_bound cs vs box H hh hb (fun p hp => widen_point (centres p hp) le)
      (fun p hp => widen_point (sites p hp) le)
    refine ⟨moved.1,?_⟩
    change bounded (min dest.radius (makeBox dest.centre (FaceRay.guards cs)).radius) (510*H+365)
    rcases min_choice dest.radius (makeBox dest.centre (FaceRay.guards cs)).radius with old | new
    · rw [old]
      exact widen moved.2 (by omega)
    · rw [new]
      have limits := RationalClearanceFaceBits.radius_bound cs moved.1 (fun d hd =>
        widen_point (centres d hd) (le.trans (by omega : H ≤ 51*H+36)))
      simpa only [show 10*(51*H+36)+5=510*H+365 by omega] using limits

end MostLikelyDelaunay.PolygonBoxBits
