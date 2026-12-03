-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Faces
import MostLikelyDelaunay.HistogramStorage

namespace MostLikelyDelaunay.Faces
open LayoutCode WordMachine

theorem classify_halt :
    ∃ C d : ℕ,∀ (n : ℕ) (p : Fin n→GridCurves.Point),
    let w:=enc (List.ofFn p)
    let r:=CellHalting.routine classifier.tm
    ∃ k z,k≤C*(w.length+1)^d ∧
      TMTable.Runs r.control k (start (TMTable.compile r.control 0) w []) z ∧
      r.control (TMTable.key z)=none ∧
      z.outRev.reverse=enc ((RationalOutput.classify p).map (code n)) := by
  obtain ⟨C,d,h⟩:=CellHalting.polynomial_steps classifier.tm
  refine ⟨C,d,fun n p=>?_⟩
  obtain ⟨k,z,time,path,halt,out⟩:=h (enc (List.ofFn p)) []
  rw [classifier.run,ok] at out
  exact ⟨k,z,by simpa using time,path,halt,out⟩

theorem small {n : ℕ} (f : Reduction.Faces n) : Histogram.Small n (code n f) := by
  refine ⟨length_le f,?_⟩
  intro t ht
  obtain ⟨a,b,c⟩:=labels_lt ht
  exact ⟨a.le,b.le,c.le⟩

theorem stored_size {n : ℕ} (f : Reduction.Faces n) :
    (enc (code n f)).length≤Histogram.keyBound n :=
  Histogram.key_size n _ (small f)

end MostLikelyDelaunay.Faces
