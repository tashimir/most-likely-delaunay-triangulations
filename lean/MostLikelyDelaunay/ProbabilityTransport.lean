-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityGlobal
import MostLikelyDelaunay.GeometryAssembly

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CellRealization GridCurves
open Separate (Family radius)
open GeometryAssembly (moveCell)
open GeometryLabels (site Chart)

theorem moved_site (r : ℕ) (b : Fin k) (c : Cell) (i : Fin 4) :
    site (moveCell r b c) i=Separate.shift r b (site c i) := by
  have all : List.ofFn (site (moveCell r b c))=
      List.ofFn (fun i => Separate.shift r b (site c i)) := by
    change List.ofFn _ = List.ofFn (Separate.shift r b ∘ site c)
    rw [←List.map_ofFn,GeometryLabels.sites,GeometryLabels.sites,GeometryAssembly.sites]
  exact congrFun (List.ofFn_injective all) i

theorem global_reads_at (D : Bars n m) (t u : Fin k→ℚ) (ps cs : Family k)
    (base : ∀ b,ps b=allSites (records D (t b) (u b)))
    (ready : ∀ b,DrawingToCells.CompletionInput (ps b) (cs b))
    (chart : ∀ b q, Chart (finalSites ps cs) (moveCell (radius ps cs) b (actualCell D (t b) (u b) q)))
    (b : Fin k) (q : Cells D) (i : Fin 4) (a : Slots D)
    (eq : point D (t b) (u b) a = site (actualCell D (t b) (u b) q) i) :
    globalLabel D t u ps cs base ready b a = (chart b q).vertex i := by
  have ok := SingleAssembly.complete.choose_spec.choose_spec ps cs ready
  apply (List.Nodup.get_inj_iff ok.1.1).mp
  change (finalSites ps cs).get (globalLabel D t u ps cs base ready b a)=(finalSites ps cs).get ((chart b q).vertex i)
  rw [(chart b q).reads,moved_site]
  have get : (finalSites ps cs).get (globalLabel D t u ps cs base ready b a)=blockPoint D t u (radius ps cs) (b,a) := List.getElem_idxOf ..
  exact get.trans (congrArg (Separate.shift _ b) eq)

end MostLikelyDelaunay.Probability
