-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.FaceRun

namespace MostLikelyDelaunay.Records
open LayoutCode Histogram Faces

theorem storage {n : ℕ} (f : Reduction.Faces n)
    (rows : List (Option (Reduction.Faces n))) :
    (enc (code n f,rows.map (Option.map (code n)))).length ≤ inputBound n rows.length := by
  let xs:=rows.map (Option.map (code n))
  have h : (enc (code n f,xs)).length ≤ inputBound n xs.length := by
    apply faces_input_size _ _ _ (small f)
    intro k hk
    obtain ⟨row,_,eqn⟩:= List.mem_map.mp hk
    cases row with
    | none=>cases eqn
    | some r=>exact Option.some.inj eqn ▸ small r
  simpa [xs] using h

end MostLikelyDelaunay.Records
