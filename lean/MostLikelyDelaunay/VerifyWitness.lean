-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Verify

namespace MostLikelyDelaunay.Verify
open GridEdgeListProducer GridSparseLabelBits GridSparseLabels Original FaceCost
open scoped DictPrimitives

private theorem endpoint_width (raw : List Arc) : width (fields raw)=inputBits raw := by
  have size (xs : List ℕ) : width xs=volume xs+1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change x.bits.length+1+width xs = x.bits.length+1+volume xs+1
      omega
  exact size _

private theorem filter_bound (p : ℕ→Bool) (xs : List ℕ) : width (xs.filter p)≤width xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · exact Nat.add_le_add_left ih (width x+1)
    · exact ih.trans (Nat.le_add_left ..)

theorem yes_iff_short_witness (raw : List Arc) (k : ℕ) :
    Yes raw k ↔ ∃ xs : List ℕ, width xs ≤ inputBits raw ∧ (check raw k xs).val=true := by
  constructor
  · rintro ⟨u,iu,ok⟩
    let p (v:ℕ):=decide (v∈u)
    let xs:=(fields raw).filter p
    have fits : width xs ≤ inputBits raw := (filter_bound p _).trans_eq (endpoint_width raw)
    have same : xs.toFinset=u := by
      ext v
      simp only [xs,List.mem_toFinset,List.mem_filter,p,decide_eq_true_eq]
      exact ⟨And.right,fun hv=>⟨by simpa [names,fields] using iu.1 v hv,hv⟩⟩
    refine ⟨xs,fits,(check_iff ..).2 ?_⟩
    rw [same]
    exact ⟨iu,ok⟩
  · rintro ⟨xs,_,ok⟩
    exact sound raw k xs ok

end MostLikelyDelaunay.Verify
