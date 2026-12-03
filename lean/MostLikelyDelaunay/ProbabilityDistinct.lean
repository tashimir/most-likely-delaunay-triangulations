-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityContacts
import MostLikelyDelaunay.ProbabilityObserve

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords CellRealization RouteGeometry GeometryLabels

private theorem cycle_collision (D : Bars n m) (H : GridCellContactModel.Contacts D) {t u : ℚ}
    (ht : 0<t ∧ t<1/4) {s r : Slots D} {q z : Sigma (Id D)}
    (S : (owner D s).1=.inl q) (R : (owner D r).1=.inl z) (hit : point D t u s=point D t u r)
    (ne : (window D q.2).1.2≠(window D z.2).1.2) : False := by
  have touch : site (cycleRecord t (window D q.2)) (owner D s).2 =
      site (cycleRecord t (window D z.2)) (owner D r).2 := by simpa only [point,S,R,actualCell] using hit
  have adj:= (owner_contact ne touch).1
  have pair:= (H.cycles ((rows D q.1).get_mem q.2) (central_mem D z.2) ne).mp ((real_tangent_iff ne).mpr adj)
  obtain ⟨i,q⟩:=q; obtain ⟨j,z⟩:=z
  obtain ⟨same,one|two⟩:=pair
  · exact exclude_cycle_in D H ht S (by simpa only [point,R,actualCell] using hit) one ne
  · change i=j at same
    subst j
    have prev:=successor_before D H (q:=q) (r:=z) two.symm
    have back : (window D q).1.2=(window D z).1.1 := by rw [prev]; exact (predecessor_windows D z).2
    exact exclude_cycle_in D H ht R (by simpa only [point,S,actualCell] using hit.symm) back ne.symm

private theorem mixed_collision (D : Bars n m) (H : GridCellContactModel.Contacts D) {t u : ℚ}
    (hu : 0<u ∧ u<1/4) {s r : Slots D} {q : Sigma (Id D)} {e : Fin m}
    (S : (owner D s).1=.inr e) (R : (owner D r).1=.inl q) (hit : point D t u s=point D t u r)
    (ne : bridge (corridor D e)≠(window D q.2).1.2) : False := by
  have touch : site (bridgeCell (bridge (corridor D e)) u) (owner D s).2 =
      site (cycleRecord t (window D q.2)) (owner D r).2 := by simpa only [point,S,R,actualCell] using hit
  have adj:= (owner_contact ne touch).1
  obtain ⟨b,_,tipPos⟩:=(H.ends e q.1 (central_mem D q.2)).mp ((real_tangent_iff ne).mpr adj)
  exact exclude_bridge D hu S (by simpa only [point,R,actualCell] using hit) b ne tipPos

theorem distinct_slots (D : Bars n m) (H : GridCellContactModel.Contacts D) {t u : ℚ}
    (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) : Function.Injective (point D t u) := by
  intro s r hit
  by_cases same : (owner D s).1=(owner D r).1
  · apply owner_injective D
    apply Prod.ext same
    apply indices_unique (actualCell D t u (owner D r).1) (parameter _ _ ht hu)
    simpa only [point,same] using hit
  have ne : (actualCell D t u (owner D s).1).pos≠(actualCell D t u (owner D r).1).pos :=
    fun h => same (positions_injective D H h)
  exfalso
  cases S : (owner D s).1 with
  | inl q =>
    cases R : (owner D r).1 with
    | inl z => exact cycle_collision D H ht S R hit (by simpa only [S,R,actualCell,cycleRecord,cycleCell,bridgeCell] using ne)
    | inr e => exact mixed_collision D H hu R S hit.symm (by simpa only [S,R,actualCell,cycleRecord,cycleCell,bridgeCell] using ne.symm)
  | inr e =>
    cases R : (owner D r).1 with
    | inl z => exact mixed_collision D H hu S R hit (by simpa only [S,R,actualCell,cycleRecord,cycleCell,bridgeCell] using ne)
    | inr f =>
      have distinct : e≠f := by intro eq; exact same ((S.trans (congrArg Sum.inr eq)).trans R.symm)
      have pos : bridge (corridor D e)≠bridge (corridor D f) := by simpa only [S,R,actualCell,cycleRecord,cycleCell,bridgeCell] using ne
      have touch : site (bridgeCell (bridge (corridor D e)) u) (owner D s).2 =
          site (bridgeCell (bridge (corridor D f)) u) (owner D r).2 := by simpa only [point,S,R,actualCell] using hit
      have together := midpoint_on ((owner_contact pos touch).1)
      exact H.isolatedBridges distinct ⟨_,together.1.le,together.2.le⟩

end MostLikelyDelaunay.Probability
