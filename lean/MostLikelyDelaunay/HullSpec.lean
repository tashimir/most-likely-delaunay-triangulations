-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullItemScale
import MostLikelyDelaunay.HullJitterBits
import MostLikelyDelaunay.HullCalibration
import MostLikelyDelaunay.HullRadicals
import MostLikelyDelaunay.HullSupport

namespace MostLikelyDelaunay.HullSpec
open IncirclePolynomial HullGeometry HullSupport HullEdgePolynomial
open HullAntiConcentration

def lowerQ (m j : ℕ) : ℚ×ℚ := (20*j,20*j*((j:ℚ)-m))

def upperLeftQ (m : ℕ) : ℚ×ℚ := (0,20*(m:ℚ)^2)
def upperRightQ (m : ℕ) : ℚ×ℚ := (20*m,20*(m:ℚ)^2)

def middleQ (m i : ℕ) : ℚ×ℚ :=
  ((lowerQ m i).1/2+(lowerQ m (i+1)).1/2,(lowerQ m i).2/2+(lowerQ m (i+1)).2/2)

def probeCentreQ (m : ℕ) : ℚ×ℚ := (10*m,10*(m:ℚ)^2)

def castP (p : ℚ×ℚ) : Point := ((p.1:ℝ),(p.2:ℝ))

theorem lower_cast (m j : ℕ) : castP (lowerQ m j)=lower m j := by
  simp [castP,lowerQ,lower]

theorem middle_cast (m i : ℕ) : castP (middleQ m i)=middle m i := by
  ext <;> simp [castP,middleQ,middle,lowerQ,lower] <;> ring

def edgeQ (m i : ℕ) (d : ℚ) : Edge where
  ax:=(middleQ m i).1-(probeCentreQ m).1
  ay:=(middleQ m i).2-(probeCentreQ m).2
  dx:=(lowerQ m (i+1)).1-(lowerQ m i).1
  dy:=(lowerQ m (i+1)).2-(lowerQ m i).2
  shift:=d
  scale:=0

def edgeSq (m i : ℕ) : ℕ := 400+400*((2*i+1:ℤ)-m).natAbs^2

theorem edgeSq_eq (m i : ℕ) (d : ℚ) : D (edgeQ m i d)=edgeSq m i := by
  simp only [D,edgeQ,lowerQ,edgeSq]
  push_cast [Nat.cast_natAbs,sq_abs]
  ring

noncomputable def normalR (m i : ℕ) : Point :=
  (((edgeQ m i 0).dy:ℝ)/Real.sqrt (edgeSq m i),-(((edgeQ m i 0).dx:ℝ)/Real.sqrt (edgeSq m i)))

def roundNormal (m i : ℕ) (d : ℚ) (p : ℕ) : ℚ×ℚ :=
  let r:=HullRadicals.rootApprox (edgeSq m i) p/(edgeSq m i:ℚ)
  (d*(edgeQ m i 0).dy*r,-(d*(edgeQ m i 0).dx*r))

def candidateCentre (m i : ℕ) (d s : ℚ) (p : ℕ) : ℚ×ℚ :=
  ((middleQ m i).1+s*(roundNormal m i d p).1,(middleQ m i).2+s*(roundNormal m i d p).2)

def betaQ (U m A : ℕ) : ℚ :=
  1/((2:ℚ)^m*((2:ℚ)^HullScaleBudget.k U m A)^2*2^16*((2*m+4:ℕ):ℚ)^2)

theorem betaQ_cast (U m A : ℕ) : (betaQ U m A:ℝ)=HullItemScale.beta U m A := by
  simp [betaQ,HullItemScale.beta]

structure HullInstance where

  m : ℕ

  U : ℕ

  k : ℕ

  q : ℕ

  beta : ℚ

  probe : ℚ

  shifts : List ℚ

  scales : List ℚ

  centres : List (ℚ×ℚ)

  tau : ℚ

  jitterBox : ℕ
  jitterScale : ℕ
  jitterError : ℕ

namespace HullInstance

variable (I : HullInstance)

def N : ℕ := 2*I.m+4
def lambda : ℚ := 1/2^I.k
def shift (i : ℕ) : ℚ := I.shifts.getD i 0
def scale (i : ℕ) : ℚ := I.scales.getD i 0
def centre (i : ℕ) : ℚ×ℚ := I.centres.getD i (0,0)

def vertexSites : List ((ℚ×ℚ)×ℚ) :=
  (List.range (I.m+1)).map (fun j=>(lowerQ I.m j,I.tau))++
    [(upperRightQ I.m,I.tau),(upperLeftQ I.m,I.tau)]
def candidateSites : List ((ℚ×ℚ)×ℚ) := (List.range I.m).map fun i=>(I.centre i,I.scale i)
def probeSite : (ℚ×ℚ)×ℚ := (probeCentreQ I.m,1)

def sites : List ((ℚ×ℚ)×ℚ) := I.vertexSites++I.candidateSites++[I.probeSite]

noncomputable def idealCentre (i : ℕ) : Point :=
  middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•normalR I.m i

end HullInstance

noncomputable def probeMass (m : ℕ) : ℝ :=
  standardPair.real {y | castP (probeCentreQ m)+y∈core m}

structure HullInstanceSpec (a : List ℕ) (T : ℕ) (I : HullInstance) : Prop where
  items : I.m=a.length
  budgetU : I.U=100*(I.m+1)^2
  budgetK : I.k=HullScaleBudget.k I.U I.m a.sum
  precision : I.q=HullItemScale.precision I.U I.m a.sum
  beta : I.beta=betaQ I.U I.m a.sum
  lengths : I.shifts.length=I.m ∧ I.scales.length=I.m ∧ I.centres.length=I.m

  shift_small : ∀ i<I.m,|(I.shift i:ℝ)|≤1/4

  probe_close : |(I.probe:ℝ)-probeMass I.m|≤I.beta

  opening_close : ∀ i (hi : i<I.m),
    |NormalCDF.phi (I.shift i)-
      HullCalibration.opening (probeMass I.m+(I.lambda:ℝ)*T)⁻¹ I.lambda
        (fun j : Fin I.m=>a.getD j 0) ⟨i,hi⟩|≤I.beta
  scale_pos : ∀ i<I.m,0<I.scale i

  scale_le : ∀ i<I.m,I.scale i≤HullScaleBudget.limit I.U I.m a.sum

  cap_close : ∀ i<I.m,
    |HullTuningScales.weight (frame (edgeQ I.m i (I.shift i)) (Real.sqrt (edgeSq I.m i)))
      (I.scale i)-(I.lambda:ℝ)*(a.getD i 0:ℕ)|≤I.beta

  rounding : ∀ i<I.m,
    ((castP (I.centre i)).1-(I.idealCentre i).1)^2+((castP (I.centre i)).2-(I.idealCentre i).2)^2≤
      ((I.scale i:ℝ)*I.beta/I.N)^2

  tau : I.tau=HullJitterBits.jitter I.jitterBox I.jitterScale I.jitterError I.N
  tau_box : ∀ x∈I.sites,HullJitterGuard.boxed (castP x.1) I.jitterBox
  tau_scale : (1:ℝ)/2^I.jitterScale≤1 ∧ ∀ i<I.m,(1:ℝ)/2^I.jitterScale≤I.scale i
  tau_error : (1:ℝ)/2^I.jitterError≤I.beta

def scaleBits (U m A : ℕ) : ℕ :=
  let j:=HullItemScale.precision U m A+U.size
  HullItemScale.bits U m A+(j+1)+(j+1)

def HullPreparation (probeOf : List ℕ → ℕ → ℚ) (shiftsOf : List ℕ → ℕ → List ℚ)
    (a : List ℕ) (T : ℕ) : HullInstance :=
  let m:=a.length
  let A:=a.sum
  let U:=100*(m+1)^2
  let q:=HullItemScale.precision U m A
  let N:=2*m+4
  let d:=shiftsOf a T
  let s:=(List.range m).map fun i=>
    HullItemScale.result (edgeQ m i (d.getD i 0)) (edgeSq m i) U m A (a.getD i 0)
  { m:=m
    U:=U
    k:=HullScaleBudget.k U m A
    q:=q
    beta:=betaQ U m A
    probe:=probeOf a T
    shifts:=d
    scales:=s
    centres:=(List.range m).map fun i=>candidateCentre m i (d.getD i 0) (s.getD i 0) (q+N)
    tau:=HullJitterBits.jitter (20*(m+1)^2) (scaleBits U m A) q N
    jitterBox:=20*(m+1)^2
    jitterScale:=scaleBits U m A
    jitterError:=q }

end MostLikelyDelaunay.HullSpec
