-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBridgeFrame
import MostLikelyDelaunay.HullScoreTransfer
import MostLikelyDelaunay.HullEdgePolynomial

namespace MostLikelyDelaunay.HullBridge
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullCapIntegral HullConditional
open HullGaussianRegion HullEdgePolynomial HullGeometry HullSupport
open HullScoreTransfer HullCalibration HullBridgeFrame

noncomputable def len (a b : Point) : ℝ := Real.sqrt ((b.1-a.1)^2+(b.2-a.2)^2)

noncomputable def unitTangent (a b : Point) : Point := ((b.1-a.1)/len a b,(b.2-a.2)/len a b)

noncomputable def unitNormal (a b : Point) : Point := ((b.2-a.2)/len a b,-((b.1-a.1)/len a b))

noncomputable def edgeFrame (a b o : Point) (d s : ℝ) : Frame where
  offset := (1/2:ℝ)•a+(1/2:ℝ)•b-o
  tangent := unitTangent a b
  normal := unitNormal a b
  length := len a b
  scale := s
  shift := d

private theorem len_facts {a b : Point} (ab : a≠b) :
    0<len a b ∧ len a b^2=(b.1-a.1)^2+(b.2-a.2)^2 := by
  have pos : 0<(b.1-a.1)^2+(b.2-a.2)^2 := by
    by_contra hn
    have h := not_lt.mp hn
    have h1 : b.1-a.1=0 := by nlinarith [sq_nonneg (b.1-a.1),sq_nonneg (b.2-a.2)]
    have h2 : b.2-a.2=0 := by nlinarith [sq_nonneg (b.1-a.1),sq_nonneg (b.2-a.2)]
    exact ab (Prod.ext (by linarith) (by linarith))
  exact ⟨Real.sqrt_pos.mpr pos,Real.sq_sqrt pos.le⟩

theorem edge_describes {a b : Point} (ab : a≠b) (o : Point) (d s : ℝ) :
    Describes (edgeFrame a b o d s) a b o := by
  obtain ⟨lp,lsq⟩ := len_facts ab
  have ln : len a b≠0 := lp.ne'
  have half (x : ℝ) : len a b/2*(x/len a b)=x/2 := by
    rw [div_mul_div_comm,mul_comm (len a b) x,mul_div_mul_right _ _ ln]
  refine ⟨?_,?_,?_,rfl,lp⟩
  · apply Prod.ext
    · simp only [HullCapMass.left,edgeFrame,unitTangent,Prod.fst_sub,Prod.fst_add,
        Prod.smul_fst,smul_eq_mul]
      rw [half]; ring
    · simp only [HullCapMass.left,edgeFrame,unitTangent,Prod.snd_sub,Prod.snd_add,
        Prod.smul_snd,smul_eq_mul]
      rw [half]; ring
  · apply Prod.ext
    · simp only [HullCapMass.right,edgeFrame,unitTangent,Prod.fst_sub,Prod.fst_add,
        Prod.smul_fst,smul_eq_mul]
      rw [half]; ring
    · simp only [HullCapMass.right,edgeFrame,unitTangent,Prod.snd_sub,Prod.snd_add,
        Prod.smul_snd,smul_eq_mul]
      rw [half]; ring
  · simp only [edgeFrame,unitTangent]
    rw [div_pow,div_pow,←add_div,←lsq,div_self (pow_ne_zero 2 ln)]

theorem describes_length {F : Frame} {a b o : Point} (hF : Describes F a b o) :
    len a b=F.length := by
  obtain ⟨_,_,d1,d2⟩ := coords hF
  unfold len
  rw [d1,d2,show (F.length*F.tangent.1)^2+(F.length*F.tangent.2)^2=F.length^2 by
    linear_combination F.length^2*hF.unit]
  exact Real.sqrt_sq hF.positive.le

theorem describes_normal {F : Frame} {a b o : Point} (hF : Describes F a b o) :
    F.normal=unitNormal a b := by
  obtain ⟨_,_,d1,d2⟩ := coords hF
  have ln : F.length≠0 := hF.positive.ne'
  rw [hF.turn]
  unfold unitNormal
  rw [describes_length hF,d1,d2,mul_div_cancel_left₀ _ ln,mul_div_cancel_left₀ _ ln]

theorem frame_describes (e : Edge) {n : ℕ} (sq : D e=n) (nz : 0<n) {a b o : Point}
    (hax : (e.ax:ℝ)=(a.1+b.1)/2-o.1) (hay : (e.ay:ℝ)=(a.2+b.2)/2-o.2)
    (hdx : (e.dx:ℝ)=b.1-a.1) (hdy : (e.dy:ℝ)=b.2-a.2) :
    Describes (frame e (Real.sqrt n)) a b o := by
  have np : (0:ℝ)<n := by exact_mod_cast nz
  have dn : ((D e:ℚ):ℝ)=n := by rw [sq]; norm_cast
  have dsum : (n:ℝ)=(e.dx:ℝ)^2+(e.dy:ℝ)^2 := by rw [←dn]; simp [D]
  have scale (x : ℚ) : Real.sqrt n*(Real.sqrt n*((x/D e:ℚ):ℝ))=x := by
    rw [Rat.cast_div,dn,←mul_assoc,Real.mul_self_sqrt np.le,mul_div_cancel₀ _ np.ne']
  have sx := scale e.dx
  have sy := scale e.dy
  refine ⟨?_,?_,?_,?_,Real.sqrt_pos.mpr np⟩
  · apply Prod.ext
    · change (e.ax:ℝ)-Real.sqrt n/2*(Real.sqrt n*((e.dx/D e:ℚ):ℝ))=a.1-o.1
      linear_combination hax-(1/2:ℝ)*sx-(1/2:ℝ)*hdx
    · change (e.ay:ℝ)-Real.sqrt n/2*(Real.sqrt n*((e.dy/D e:ℚ):ℝ))=a.2-o.2
      linear_combination hay-(1/2:ℝ)*sy-(1/2:ℝ)*hdy
  · apply Prod.ext
    · change (e.ax:ℝ)+Real.sqrt n/2*(Real.sqrt n*((e.dx/D e:ℚ):ℝ))=b.1-o.1
      linear_combination hax+(1/2:ℝ)*sx+(1/2:ℝ)*hdx
    · change (e.ay:ℝ)+Real.sqrt n/2*(Real.sqrt n*((e.dy/D e:ℚ):ℝ))=b.2-o.2
      linear_combination hay+(1/2:ℝ)*sy+(1/2:ℝ)*hdy
  · change (Real.sqrt n*((e.dx/D e:ℚ):ℝ))^2+(Real.sqrt n*((e.dy/D e:ℚ):ℝ))^2=1
    rw [Rat.cast_div,Rat.cast_div,dn]
    have rr : Real.sqrt (n:ℝ)^2=n := Real.sq_sqrt np.le
    calc (Real.sqrt n*((e.dx:ℝ)/n))^2+(Real.sqrt n*((e.dy:ℝ)/n))^2
        = Real.sqrt (n:ℝ)^2*(((e.dx:ℝ)^2+(e.dy:ℝ)^2)/(n:ℝ)^2) := by ring
      _ = 1 := by
        rw [rr,←dsum,pow_two,mul_div_assoc',div_self (mul_ne_zero np.ne' np.ne')]
  · refine Prod.ext rfl ?_
    change Real.sqrt n*((-e.dx/D e:ℚ):ℝ)= -(Real.sqrt n*((e.dx/D e:ℚ):ℝ))
    push_cast
    ring

noncomputable def outward (m i : ℕ) : Point := unitNormal (lower m i) (lower m (i+1))

theorem lower_ne (m i : ℕ) : lower m i≠lower m (i+1) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [lower] at h1
  push_cast at h1
  linarith

theorem polygon_crossing {m : ℕ} (cen : Fin m→Point) (s d : Fin m→ℝ) (positive : ∀ i,0<s i)
    (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (i : Fin m) :
    crossingProb cen s i=NormalCDF.phi (d i) :=
  crossing_probability (edgeFrame (lower m i) (lower m (i.val+1)) 0 (d i) (s i))
    (edge_describes (lower_ne m i) 0 (d i) (s i)) (positive i) (hcen i)

theorem polygon_cap_mean {m : ℕ} (cen : Fin m→Point) (s d : Fin m→ℝ) (positive : ∀ i,0<s i)
    (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (o : Point) (i : Fin m) (F : Frame)
    (hF : Describes F (lower m i) (lower m (i.val+1)) o) (shift : F.shift=d i) :
    capMean cen s o i=HullTuningScales.weight F (s i) := by
  have hc : cen i=(1/2:ℝ)•lower m i+(1/2:ℝ)•lower m (i.val+1)+(s i*F.shift)•F.normal := by
    rw [hcen i,shift,describes_normal hF]
    rfl
  exact cap_mean F hF (positive i) hc

theorem polygon_cap_mean_edge {m : ℕ} (cen : Fin m→Point) (s d : Fin m→ℝ)
    (positive : ∀ i,0<s i) (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (o : Point)
    (i : Fin m) (e : Edge) {n : ℕ} (sq : D e=n) (nz : 0<n)
    (hax : (e.ax:ℝ)=(middle m i).1-o.1) (hay : (e.ay:ℝ)=(middle m i).2-o.2)
    (hdx : (e.dx:ℝ)=(lower m (i.val+1)).1-(lower m i).1)
    (hdy : (e.dy:ℝ)=(lower m (i.val+1)).2-(lower m i).2) (shift : (e.shift:ℝ)=d i) :
    capMean cen s o i=HullTuningScales.weight (frame e (Real.sqrt n)) (s i) := by
  have m1 : (middle m i).1=((lower m i).1+(lower m (i.val+1)).1)/2 := by
    simp only [middle,Prod.fst_add,Prod.smul_fst,smul_eq_mul]; ring
  have m2 : (middle m i).2=((lower m i).2+(lower m (i.val+1)).2)/2 := by
    simp only [middle,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; ring
  exact polygon_cap_mean cen s d positive hcen o i _
    (frame_describes e sq nz (by rw [hax,m1]) (by rw [hay,m2]) hdx hdy) shift

private theorem unit_bounds {x y : ℝ} (h : x^2+y^2=1) : |x|≤1 ∧ |y|≤1 :=
  ⟨(sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y]),
   (sq_le_one_iff_abs_le_one y).mp (by nlinarith [sq_nonneg x])⟩

theorem outward_bound (m i : ℕ) : |(outward m i).1|≤1 ∧ |(outward m i).2|≤1 := by
  obtain ⟨h1,h2⟩ := unit_bounds (edge_describes (lower_ne m i) 0 0 0).unit
  refine ⟨h2,?_⟩
  change |-(edgeFrame (lower m i) (lower m (i+1)) 0 0 0).tangent.1|≤1
  rw [abs_neg]
  exact h1

theorem displacement {m : ℕ} {cen : Fin m→Point} {s d : Fin m→ℝ} (positive : ∀ i,0<s i)
    (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (i : Fin m) :
    |(cen i).1-(middle m i).1|≤s i*|d i| ∧ |(cen i).2-(middle m i).2|≤s i*|d i| := by
  obtain ⟨u1,u2⟩ := outward_bound m i
  rw [hcen i]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    add_sub_cancel_left,abs_mul,abs_of_pos (positive i)]
  have nn : 0≤s i*|d i| := mul_nonneg (positive i).le (abs_nonneg _)
  exact ⟨mul_le_of_le_one_right nn u1,mul_le_of_le_one_right nn u2⟩

theorem bridged_score {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) (cen : Fin m→Point) (s d : Fin m→ℝ)
    (positive : ∀ i,0<s i) (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (o : Point)
    (F : Fin m→Frame) (hF : ∀ i,Describes (F i) (lower m i) (lower m (i.val+1)) o)
    (shift : ∀ i,(F i).shift=d i) {c ℓ β : ℝ} (hℓ : 0≤ℓ) (hβ : 0≤β)
    (small : ℓ*HullDecoding.weight a Finset.univ≤1/8)
    (pe : ∀ i,|NormalCDF.phi (d i)-opening c ℓ a i|≤β)
    (we : ∀ i,|HullTuningScales.weight (F i) (s i)-ℓ*(a i:ℝ)|≤β)
    (q : ℕ) (hq : 0<q) (conf : ∀ i,s i*(|d i|+(q+2:ℝ))≤1/(m+1:ℝ)) (S : Finset (Fin m)) :
    let B := standardPair.real {y | o+y∈core m}
    let P := ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
      (labelEvent (HullFixedLabels.pos m) cen s o S)
    |P-(∏ i,(1-opening c ℓ a i))*HullScore.score B c (ℓ*HullDecoding.weight a S)|≤
      (m+2:ℝ)*((m:ℝ)/2^q)+3*m*β := by
  have pe' (i : Fin m) : |crossingProb cen s i-opening c ℓ a i|≤β := by
    rw [polygon_crossing cen s d positive hcen i]
    exact pe i
  have we' (i : Fin m) : |capMean cen s o i-ℓ*(a i:ℝ)|≤β := by
    rw [polygon_cap_mean cen s d positive hcen o i (F i) (hF i) (shift i)]
    exact we i
  have one : 1/(m+1:ℝ)≤1 :=
    (div_le_one (by positivity)).2 (by linarith [show (0:ℝ)≤m by positivity])
  have hx (i : Fin m) : |(cen i).1-(middle m i).1| + |s i| * (q+2:ℝ)≤1/(m+1:ℝ) := by
    have c := conf i
    rw [mul_add] at c
    rw [abs_of_pos (positive i)]
    linarith [(displacement positive hcen i).1]
  have hy (i : Fin m) : |(cen i).2-(middle m i).2| + |s i| * (q+2:ℝ)≤1 := by
    have c := conf i
    rw [mul_add] at c
    rw [abs_of_pos (positive i)]
    linarith [(displacement positive hcen i).2]
  exact fixed_score hm a cen s positive o hℓ hβ small pe' we' q hq hx hy S

def polygonEdge (m i : ℕ) (o : ℚ×ℚ) (d : ℚ) : Edge where
  ax := 10*(2*i+1)-o.1
  ay := 10*((i:ℚ)*(i-m)+(i+1)*(i+1-m))-o.2
  dx := 20
  dy := 20*(2*i+1-m)
  shift := d
  scale := 0

def polygonSquare (m i : ℕ) : ℕ := 400+400*((2*i+1:ℤ)-m).natAbs^2

theorem polygon_square (m i : ℕ) (o : ℚ×ℚ) (d : ℚ) :
    D (polygonEdge m i o d)=polygonSquare m i := by
  have h : ((((2*i+1:ℤ)-m).natAbs:ℕ):ℚ)^2=((2*i+1:ℚ)-m)^2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    push_cast
    ring
  simp only [D,polygonEdge,polygonSquare]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,h]
  push_cast
  ring

theorem polygon_edge_describes (m i : ℕ) (o : ℚ×ℚ) (d : ℚ) :
    Describes (frame (polygonEdge m i o d) (Real.sqrt (polygonSquare m i)))
      (lower m i) (lower m (i+1)) ((o.1:ℝ),(o.2:ℝ)) := by
  apply frame_describes _ (polygon_square m i o d) (by unfold polygonSquare; positivity)
  · simp only [polygonEdge,lower]; push_cast; ring
  · simp only [polygonEdge,lower]; push_cast; ring
  · simp only [polygonEdge,lower]; push_cast; ring
  · simp only [polygonEdge,lower]; push_cast; ring

theorem polygon_score {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) (cen : Fin m→Point) (s : Fin m→ℝ)
    (d : Fin m→ℚ) (positive : ∀ i,0<s i)
    (hcen : ∀ i,cen i=middle m i+(s i*d i)•outward m i) (o : ℚ×ℚ) {c ℓ β : ℝ}
    (hℓ : 0≤ℓ) (hβ : 0≤β) (small : ℓ*HullDecoding.weight a Finset.univ≤1/8)
    (pe : ∀ i,|NormalCDF.phi (d i)-opening c ℓ a i|≤β)
    (we : ∀ i : Fin m,|HullTuningScales.weight
      (frame (polygonEdge m i o (d i)) (Real.sqrt (polygonSquare m i))) (s i)-ℓ*(a i:ℝ)|≤β)
    (q : ℕ) (hq : 0<q) (conf : ∀ i,s i*(|(d i:ℝ)|+(q+2:ℝ))≤1/(m+1:ℝ)) (S : Finset (Fin m)) :
    let B := standardPair.real {y | ((o.1:ℝ),(o.2:ℝ))+y∈core m}
    let P := ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
      (labelEvent (HullFixedLabels.pos m) cen s ((o.1:ℝ),(o.2:ℝ)) S)
    |P-(∏ i,(1-opening c ℓ a i))*HullScore.score B c (ℓ*HullDecoding.weight a S)|≤
      (m+2:ℝ)*((m:ℝ)/2^q)+3*m*β :=
  bridged_score hm a cen s (fun i => (d i:ℝ)) positive hcen _
    (fun i => frame (polygonEdge m i o (d i)) (Real.sqrt (polygonSquare m i)))
    (fun i => polygon_edge_describes m i o (d i)) (fun _ => rfl) hℓ hβ small pe we q hq conf S

end MostLikelyDelaunay.HullBridge
