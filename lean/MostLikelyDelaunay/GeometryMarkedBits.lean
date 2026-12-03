-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GeometryMarked

namespace MostLikelyDelaunay.GeometryMarkedBits
open GridCurves CellRealization FaceCost RationalClearanceBits CandidateTemplate Enumerated GeometryMarked

private theorem power {q : ℚ} {b : ℕ} (h : bounded q b) (n : ℕ) : bounded (q^n) (n*b) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.zero_mul] using (show bounded 1 0 by unfold bounded; decide)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul];exact times_bound ih h

theorem parameters (b : Block cap) : width (t b)≤cap+1 ∧ width (field b)≤63*cap+1 := by
  have limits:= (Finset.mem_filter.mp ((listed _ _).1 ((table cap).get_mem b))).1
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range] at limits
  change j b<cap+1 ∧ k b<cap+1 ∧ num b<12*cap+1 at limits
  have half : bounded (1/2:ℚ) 1 := divide (show bounded 1 0 by unfold bounded; decide) (show bounded 2 1 by unfold bounded; decide)
  have step : bounded (5/4:ℚ) 5 := divide (show bounded 5 3 by unfold bounded; decide) (show bounded 4 2 by unfold bounded; decide)
  have tbit:=widthBound (power half (j b))
  have fbit:=widthBound (times_bound (power half (2*j b+k b)) (power step (num b)))
  change width ((1/2:ℚ)^(j b))≤cap+1 ∧ width (((1/2:ℚ)^(2*j b+k b))*((5/4:ℚ)^(num b)))≤63*cap+1
  omega

theorem list_length {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    (marks A cap).length=(table cap).length*(GridSparseLabels.names raw).length := by
  simp [marks,List.length_flatMap]

private theorem half_coord (z : ℤ) : width (z:ℚ)≤width (2*(z:ℚ))+2 := by
  have B:=widthBound (divide (ratBound (2*(z:ℚ))) (show bounded (2:ℚ) 1 by unfold bounded; decide))
  rw [show 2*(z:ℚ)/2=z by ring] at B
  exact B

theorem record_width {raw : List GridEdgeListProducer.Arc} (A : Template raw) (b : Block cap)
    (v : V (raw:=raw)) :
    width (record A b v)≤width (S raw cap)+64*cap+16 := by
  let c':=cell A b (markedCell A v)
  have mem : centre c'.pos∈S raw cap := by
    change centre (GeometryAssembly.moveCell _ b _).pos∈_
    rw [GeometryAssembly.cen]
    exact Separate.mem_records.mpr ⟨b,_,belongs A b _,rfl⟩
  have pb:=width_le_of_mem mem
  change width (2*(c'.pos.1:ℚ))+width (2*(c'.pos.2:ℚ))+1≤width (S raw cap) at pb
  have x:=half_coord c'.pos.1; have y:=half_coord c'.pos.2
  have param:=parameters b
  have cparam : c'.t=t b := rfl
  change width (c'.pos.1:ℚ)+width (c'.pos.2:ℚ)+width c'.t+7+width (field b)+1≤_
  rw [cparam];omega

theorem all_width {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    width (marks A cap)≤13*(cap+1)^3*(GridSparseLabels.names raw).length*(width (S raw cap)+64*cap+17)+1 := by
  have localBound:=listWidth_bound (marks A cap) (width (S raw cap)+64*cap+16) (by
    intro r hr; obtain ⟨b,v,rfl⟩:=(in_marks A cap r).mp hr
    exact record_width A b v)
  rw [list_length] at localBound
  exact localBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size cap))) 1)

end MostLikelyDelaunay.GeometryMarkedBits
