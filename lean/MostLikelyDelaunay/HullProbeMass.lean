-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullProbeComp
import MostLikelyDelaunay.HullTargets
import MostLikelyDelaunay.CellCandidates

namespace MostLikelyDelaunay.HullProbeMass
open LayoutCode RationalMachine SamplerLoop HullMachineFold
open HullProbeList HullProbeComp
open HullTargetsPoly (Poly evQ comp gaussPoly areaPoly integral)
open HullTargetsPoly renaming add → padd, mul → pmul, scale → pscale
open HullTargetsMass (taylorDegree cutSlope cutIntercept stripPoly stripValue massSum
  normalizer probeMassQ)
open CellCandidates (mulU)

attribute [local irreducible] coeffOp scaleOp addOp mulOp antiOp evOp expSeriesOp dyadicOp compOp

private def sqU : Op ℕ ℕ := (var.pair var).comp mulU
private def timesU (c : ℕ) : Op ℕ ℕ := ((konst c).pair var).comp mulU

def rangeOp : Op (ℕ×ℕ) ℕ := ((fst.comp (sqU.comp (timesU 15))).add snd).add (konst 10)

theorem rangeOp_val (m q : ℕ) : rangeOp.val (m,q) = HullTargetsMass.range m q := by
  change 15*(m*m)+q+10 = 15*m^2+q+10
  ring

def degOp : Op ℕ ℕ := ((sqU.comp (timesU 2)).add (timesU 2)).add (konst 7)

theorem degOp_val (K : ℕ) : degOp.val K = TaylorBounds.degree K := by
  change 2*(K*K)+2*K+7 = 2*K^2+2*K+7
  ring

def degreeOp : Op (ℕ×ℕ) ℕ := rangeOp.comp degOp

theorem degreeOp_val (m q : ℕ) : degreeOp.val (m,q) = taylorDegree m q := by
  change degOp.val (rangeOp.val (m,q)) = _
  rw [rangeOp_val, degOp_val]
  rfl

attribute [local irreducible] rangeOp degOp degreeOp

def gaussOp : Op ℕ (List ℚ) := (expSeriesOp.pair (konst ([0, 0, -1/2] : List ℚ))).comp compOp

theorem gaussOp_val (D : ℕ) : gaussOp.val D = gaussPoly D := by
  change compOp.val (expSeriesOp.val D, [0, 0, -1/2]) = _
  rw [compOp_val, expSeriesOp_val]
  rfl

def areaOp : Op ℕ (List ℚ) := gaussOp.comp antiOp

theorem areaOp_val (D : ℕ) : areaOp.val D = areaPoly D := by
  change antiOp.val (gaussOp.val D) = _
  rw [gaussOp_val, antiOp_val]
  rfl

attribute [local irreducible] gaussOp areaOp

def integralOp : Op (List ℚ×ℚ×ℚ) ℚ :=
  ((fst.comp antiOp).pair snd).comp (sub ((fst.pair snd.R).comp evOp) ((fst.pair snd.L).comp evOp))

theorem integralOp_val (p : Poly) (a b : ℚ) : integralOp.val (p,a,b) = integral p a b := by
  change evOp.val (antiOp.val p, b) - evOp.val (antiOp.val p, a) = _
  rw [antiOp_val, evOp_val, evOp_val]
  rfl

attribute [local irreducible] integralOp

abbrev Env := ℕ×(List ℚ×(List ℚ×ℚ))

def stripOp : Op (Env×ℕ) ℚ :=
  let m : Op (Env×ℕ) ℚ := fst.L.comp rational
  let i : Op (Env×ℕ) ℚ := snd.comp rational
  let slope : Op (Env×ℕ) ℚ := sub (add (mul (konst 2) i) (konst 1)) m
  let icpt : Op (Env×ℕ) ℚ := sub (sub (mul slope (mul (konst 10) m))
    (mul (mul (konst 20) i) (add i (konst 1)))) (mul (konst 10) ((m.pair (konst (2:ℕ))).comp powQ))
  let cut : Op (Env×ℕ) (List ℚ) :=
    (icpt.pair ((slope.pair (konst ([]:List ℚ))).comp cons)).comp cons
  let C : Op (Env×ℕ) (List ℚ) := (fst.R.R.L.pair cut).comp compOp
  let V : Op (Env×ℕ) (List ℚ) :=
    (((fst.R.R.R.pair (konst ([]:List ℚ))).comp cons).pair
      (((konst (-1:ℚ)).pair C).comp scaleOp)).comp addOp
  let S : Op (Env×ℕ) (List ℚ) := (fst.R.L.pair V).comp mulOp
  let a : Op (Env×ℕ) ℚ := sub (mul (konst 20) i) (mul (konst 10) m)
  (S.pair (a.pair (add a (konst 20)))).comp integralOp

theorem stripOp_val (m : ℕ) (G A : Poly) (top : ℚ) (i : ℕ) :
    stripOp.val ((m,(G,(A,top))),i) =
      integral (pmul G (padd [top] (pscale (-1) (comp A [cutIntercept m i, cutSlope m i]))))
        (20*(i:ℚ) - 10*m) (20*(i:ℚ) - 10*m + 20) := by
  change integralOp.val (mulOp.val (G, addOp.val ([top], scaleOp.val (-1, compOp.val (A,
    [cutIntercept m i, cutSlope m i])))), 20*(i:ℚ) - 10*m, 20*(i:ℚ) - 10*m + 20) = _
  rw [compOp_val, scaleOp_val, addOp_val, mulOp_val, integralOp_val]

attribute [local irreducible] stripOp

def envOp : Op (ℕ×ℕ) Env :=
  let A : Op (ℕ×ℕ) (List ℚ) := degreeOp.comp areaOp
  let top : Op (ℕ×ℕ) ℚ :=
    (A.pair (mul (konst 10) (((fst.comp rational).pair (konst (2:ℕ))).comp powQ))).comp evOp
  fst.pair ((degreeOp.comp gaussOp).pair (A.pair top))

theorem envOp_val (m q : ℕ) : envOp.val (m,q) =
    (m, (gaussPoly (taylorDegree m q), (areaPoly (taylorDegree m q),
      evQ (areaPoly (taylorDegree m q)) (10*(m:ℚ)^2)))) := by
  change (m, (gaussOp.val (degreeOp.val (m,q)), (areaOp.val (degreeOp.val (m,q)),
    evOp.val (areaOp.val (degreeOp.val (m,q)), 10*(m:ℚ)^2)))) = _
  rw [degreeOp_val, gaussOp_val, areaOp_val, evOp_val]

attribute [local irreducible] envOp

def massOp : Op (ℕ×ℕ) ℚ :=
  (envOp.pair (fst.comp LayoutFrameTools.range)).comp (sumWith stripOp)

theorem massOp_val (m q : ℕ) : massOp.val (m,q) = massSum m (taylorDegree m q) := by
  change ((List.range m).map fun i => stripOp.val (envOp.val (m,q), i)).sum = _
  rw [envOp_val]
  simp only [stripOp_val]
  rw [list_sum_range]
  simp only [massSum, stripValue, stripPoly]

def normOp : Op (ℕ×ℕ) ℚ :=
  let v : Op (ℕ×ℕ) ℚ := ((degreeOp.comp areaOp).pair (rangeOp.comp rational)).comp evOp
  divQ (konst 1) (mul (konst 4) ((v.pair (konst (2:ℕ))).comp powQ))

theorem normOp_val (m q : ℕ) :
    normOp.val (m,q) = normalizer (taylorDegree m q) (HullTargetsMass.range m q) := by
  change 1 / (4 * (evOp.val (areaOp.val (degreeOp.val (m,q)),
    ((rangeOp.val (m,q) : ℕ) : ℚ)))^2) = _
  rw [degreeOp_val, rangeOp_val, areaOp_val, evOp_val]
  rfl

attribute [local irreducible] massOp normOp

def probeMassOp : Op (ℕ×ℕ) ℚ := ((mul normOp massOp).pair (snd.add (konst 1))).comp dyadicOp

theorem probeMassOp_val (m q : ℕ) : probeMassOp.val (m,q) = probeMassQ m q := by
  change dyadicOp.val (normOp.val (m,q) * massOp.val (m,q), q+1) = _
  rw [normOp_val, massOp_val, dyadicOp_val]
  rfl

attribute [local irreducible] probeMassOp

def probeOp : Op (ℕ×ℕ) ℚ := (fst.pair (snd.add (konst 3))).comp probeMassOp

theorem probeOp_val (m q : ℕ) : probeOp.val (m,q) = HullTargets.probe m q := by
  change probeMassOp.val (m, q+3) = _
  rw [probeMassOp_val]
  rfl

end MostLikelyDelaunay.HullProbeMass
