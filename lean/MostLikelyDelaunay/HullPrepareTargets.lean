-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullSpec
import MostLikelyDelaunay.HullTargets

namespace MostLikelyDelaunay.HullPrepareTargets

def precisionOf (a : List ℕ) : ℕ :=
  HullItemScale.precision (100*(a.length+1)^2) a.length a.sum

def lambdaOf (a : List ℕ) : ℚ :=
  1/2^(HullScaleBudget.k (100*(a.length+1)^2) a.length a.sum)

def probeOf (a : List ℕ) (_T : ℕ) : ℚ := HullTargets.probe a.length (precisionOf a)

def shiftsOf (a : List ℕ) (T : ℕ) : List ℚ :=
  HullTargets.shifts a T (precisionOf a) (lambdaOf a)

end MostLikelyDelaunay.HullPrepareTargets
