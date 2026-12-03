-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.HistogramKeys

namespace MostLikelyDelaunay.Histogram
open LayoutCode WordMachine ForestWalkCore CompilePair

theorem list_size {α : Type} [Rep α] (xs : List α) (B : ℕ) (h : ∀ x∈xs,(enc x).length≤B) :
    (enc xs).length≤xs.length*(2*B+1) := by
  induction xs with
  | nil=>simp; rfl
  | cons x xs ih=>
    have head:=h x (by simp)
    have tail:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    change (pairWord (enc x) (enc xs)).length≤(xs.length+1)*(2*B+1)
    rw [pair_size,Nat.add_mul,one_mul]
    omega

def Small (n : ℕ) (xs : FaceKey) := xs.length≤n^3 ∧
    ∀ (x : ℕ×ℕ×ℕ),x∈xs → x.1≤n ∧ x.2.1≤n ∧ x.2.2≤n
def keyBound (n : ℕ) := n^3*(2*(5*n+2)+1)
def inputBound (n samples : ℕ) := 2*keyBound n+1 + samples*(2*(2*keyBound n+1)+1)

theorem key_size (n : ℕ) (xs : FaceKey) (ok : Small n xs) : (enc xs).length≤keyBound n := by
  apply (list_size xs (5*n+2) ?_).trans (Nat.mul_le_mul_right _ ok.1)
  rintro ⟨a,b,c⟩ hx
  obtain ⟨ha,hb,hc⟩:=ok.2 (a,b,c) hx
  change b≤n at hb
  change c≤n at hc
  change (pairWord (CompileUnary.tally a)
    (pairWord (CompileUnary.tally b) (CompileUnary.tally c))).length≤5*n+2
  rw [pair_size,pair_size]
  simp only [CompileUnary.tally,List.length_replicate]
  omega

theorem faces_input_size (n : ℕ) (fallback : FaceKey) (xs : List (Option FaceKey))
    (hf : Small n fallback) (hx : ∀ t,some t∈xs→Small n t) :
    (enc (fallback,xs)).length ≤ inputBound n xs.length := by
  have f:=key_size n fallback hf
  have records:=(list_size xs (2*keyBound n+1) (by
    rintro (_|t) hit
    · change 0≤_;omega
    · have good:=key_size n t (hx t hit)
      change (pairWord (enc t) []).length≤_
      rw [pair_size];simp only [List.length_nil,Nat.add_zero];omega))
  change (pairWord (enc fallback) (enc xs)).length≤_
  rw [pair_size]
  unfold inputBound
  omega

theorem faces_halt_by_sites :
    ∃ C d : ℕ,∀ (n : ℕ) (f : FaceKey) (xs : List (Option FaceKey)),
    Small n f → (∀ t,some t∈xs→Small n t) →
    let w:=enc (f,xs)
    let R:=CellHalting.routine faces.tm
    ∃ k z,k≤C*(inputBound n xs.length+1)^d ∧
      TMTable.Runs R.control k (start (TMTable.compile R.control 0) w []) z ∧
      R.control (TMTable.key z)=none ∧ z.outRev.reverse=enc (EmpiricalSelection.validMode xs f) := by
  obtain ⟨C,d,h⟩:=faces_halt
  refine ⟨C,d,fun n f xs hf hx=>?_⟩
  obtain ⟨k,z,time,path,halt,out⟩:=h f xs
  have width:=faces_input_size n f xs hf hx
  exact ⟨k,z,time.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),path,halt,out⟩

end MostLikelyDelaunay.Histogram
