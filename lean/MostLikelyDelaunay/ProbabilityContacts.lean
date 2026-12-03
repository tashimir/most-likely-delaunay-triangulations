-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityShared
import MostLikelyDelaunay.ProbabilityCenters

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords CellRealization RouteGeometry GeometryLabels

theorem indices_unique (c : Cell) (h : 0<c.t ∧ c.t<1/4) : Function.Injective (site c) := by
  apply List.nodup_ofFn.mp
  rw [GeometryLabels.sites]
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simpa [vertices,localSites] using vertices_four c h.1 h.2

theorem owner_injective (D : Bars n m) : Function.Injective (owner D) := by
  rintro (⟨a|a⟩|⟨a|⟨a|a⟩⟩) (⟨b|b⟩|⟨b|⟨b|b⟩⟩) eq <;> simp_all [owner]

theorem cycle_selected (D : Bars n m) {a : Slots D} {q : Sigma (Id D)}
    (h : (owner D a).1=.inl q) : (owner D a).2≠1 := by
  rcases a with (a|a)|(a|(e|e)) <;> simp [owner] at h ⊢

theorem bridge_selected (D : Bars n m) {a : Slots D} {e : Fin m}
    (h : (owner D a).1=.inr e) : (owner D a).2≠1 ∧ (owner D a).2≠2 := by
  rcases a with (a|a)|(a|(e|e)) <;> simp [owner] at h ⊢

theorem parameter (D : Bars n m) (a : Cells D) {t u : ℚ}
    (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    0<(actualCell D t u a).t ∧ (actualCell D t u a).t<1/4 := by
  cases a with | inl => exact ht | inr => exact hu

theorem owner_contact {c d : Cell} {i j : Fin 4} (ne : c.pos≠d.pos)
    (eq : site c i=site d j) :
    adjacent c.pos d.pos ∧ site c i=shift (centre c.pos) (unit (direction c.pos d.pos)) := by
  have hc : VoronoiSegment.sq (site c i) (centre c.pos)=1 := vertices_unit c (List.getElem_mem ..)
  have hd : VoronoiSegment.sq (site d j) (centre d.pos)=1 := vertices_unit d (List.getElem_mem ..)
  change VoronoiSegment.sq (site c i) (centre c.pos)=1 at hc
  change VoronoiSegment.sq (site d j) (centre d.pos)=1 at hd
  rw [←eq] at hd
  obtain ⟨k,stepEq,which,_⟩:=contact ne hd hc.le
  exact ⟨stepEq.symm ▸ next_adjacent c.pos k, by rw [which,stepEq,direction_next]⟩

theorem exclude_cycle_in (D : Bars n m) (H : GridCellContactModel.Contacts D) {t u : ℚ}
    (ht : 0<t ∧ t<1/4) {s : Slots D} {q : Sigma (Id D)} (who : (owner D s).1=.inl q)
    {b : Cell} {l : Fin 4} (touch : point D t u s=site b l)
    (prev : b.pos=(window D q.2).1.1)
    (ne : (window D q.2).1.2≠b.pos) : False := by
  let c:=cycleRecord t (window D q.2)
  have eq : site c (owner D s).2=site b l := by simpa only [point,who,actualCell,c] using touch
  have hit := (owner_contact (c:=c) (d:=b) ne eq).2
  change site c (owner D s).2 = shift (centre (window D q.2).1.2) (unit (direction (window D q.2).1.2 b.pos)) at hit
  rw [prev] at hit
  have sharing := (port_b (window D q.2).1.2 (direction _ (window D q.2).2) (direction _ (window D q.2).1.1) t (ports_diff D H q.2)).symm
  exact cycle_selected D who ((indices_unique c ht) (hit.trans sharing))

theorem exclude_bridge (D : Bars n m) {t u : ℚ}
    (hu : 0<u ∧ u<1/4) {s : Slots D} {e : Fin m} (who : (owner D s).1=.inr e)
    {c : Cell} {l : Fin 4} (touch : point D t u s=site c l)
    (side : Side) (ne : bridge (corridor D e)≠c.pos) (tipPos : c.pos=tip (corridor D e) side) : False := by
  let b:=bridgeCell (bridge (corridor D e)) u
  have eq : site b (owner D s).2=site c l := by simpa only [point,who,actualCell,b] using touch
  have hit := (owner_contact (c:=b) (d:=c) ne eq).2
  change site b (owner D s).2 = shift (centre (bridge (corridor D e))) (unit (direction (bridge (corridor D e)) c.pos)) at hit
  rw [tipPos] at hit
  cases side with
  | lower =>
    apply (bridge_selected D who).1
    apply indices_unique b hu
    exact hit.trans (by simp [b,bridgeCell,site,vertices,localSites,place,rotate,entry,direction,tip,bridge,unit])
  | upper =>
    apply (bridge_selected D who).2
    apply indices_unique b hu
    exact hit.trans (by simp [b,bridgeCell,site,vertices,localSites,place,rotate,side,direction,tip,bridge,unit])

end MostLikelyDelaunay.Probability
