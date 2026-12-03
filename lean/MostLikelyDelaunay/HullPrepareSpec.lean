-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBudgetSpec
import MostLikelyDelaunay.HullRoundSpec
import MostLikelyDelaunay.HullPrepareTargets

namespace MostLikelyDelaunay.HullPrepareSpec
open IncirclePolynomial HullGeometry HullSupport HullEdgePolynomial
open HullFixedLabels HullJitterGuard
open HullSpec HullBridge HullBudgetParams HullBudgetFrame
open HullBudgetJitter HullBudgetSpec HullPrepareTargets

structure TargetsSpec (probeOf : List ℕ → ℕ → ℚ) (shiftsOf : List ℕ → ℕ → List ℚ)
    (a : List ℕ) (T : ℕ) : Prop where
  length : (shiftsOf a T).length=a.length
  shift_small : ∀ i<a.length,|((shiftsOf a T).getD i 0:ℝ)|≤1/4
  probe_close : |(probeOf a T:ℝ)-probeMass a.length|≤
    ((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ)
  opening_close : ∀ i (hi : i<a.length),
    |NormalCDF.phi ((shiftsOf a T).getD i 0)-
      HullCalibration.opening (probeMass a.length+((lambdaOf a:ℚ):ℝ)*T)⁻¹ (lambdaOf a)
        (fun j : Fin a.length=>a.getD j 0) ⟨i,hi⟩|≤
      ((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ)

theorem getD_le_sum (a : List ℕ) (i : ℕ) : a.getD i 0≤a.sum := by
  induction a generalizing i with
  | nil=>simp
  | cons x xs ih=>
    cases i with
    | zero=>simp
    | succ i=>
      simp only [List.getD_cons_succ,List.sum_cons]
      have:=ih i
      omega

theorem beta_cast (a : List ℕ) :
    ((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ)=beta a.length a.sum :=
  betaQ_cast _ _ _

theorem lambda_cast (a : List ℕ) : ((lambdaOf a:ℚ):ℝ)=lam a.length a.sum := by
  simp [lambdaOf,lam,k,U]

theorem section_eq (m : ℕ) : HullTargetsSection.probeMass m=probeMass m := by
  rw [probeMass_eq]
  rfl

theorem precision_ge (a : List ℕ) : 4≤precisionOf a := by
  unfold precisionOf HullItemScale.precision
  omega

theorem targets_spec (a : List ℕ) (T : ℕ) (hm : 0<a.length) : TargetsSpec probeOf shiftsOf a T := by
  have hl : (0:ℚ)≤lambdaOf a := by unfold lambdaOf; positivity
  have small : ∀ i<a.length,((lambdaOf a:ℚ):ℝ)*a.getD i 0≤1/8 := fun i _=>by
    rw [lambda_cast]; exact lam_mul_le (getD_le_sum a i)
  obtain ⟨len,pc,_,each⟩:=HullTargets.shifts_spec hm (T:=T) (precision_ge a) hl small
  have tail : (1:ℝ)/2^precisionOf a≤((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ) := by
    rw [beta_cast]; exact tail_le a.length a.sum
  refine ⟨len,fun i hi=>(each i hi).1,?_,fun i hi=>?_⟩
  · rw [← section_eq]; exact pc.trans tail
  · have h:=(each i hi).2.1
    rw [section_eq] at h
    exact h.trans tail

section
variable (probeOf : List ℕ → ℕ → ℚ) (shiftsOf : List ℕ → ℕ → List ℚ) (a : List ℕ) (T : ℕ)

theorem scale_getD {i : ℕ} (hi : i<a.length) :
    (HullPreparation probeOf shiftsOf a T).scale i=
      HullBudgetFrame.scale a.length a.sum i (a.getD i 0) ((shiftsOf a T).getD i 0) := by
  unfold HullBudgetFrame.scale
  rw [← edgeQ_eq,← edgeSq_eq']
  simp [HullInstance.scale,HullPreparation,hi,U]

private theorem coords_of_sq {x y δ : ℝ} (hδ : 0≤δ) (h : x^2+y^2≤δ^2) :
    |x|≤δ ∧ |y|≤δ := by
  have hx : x^2≤δ^2 := by nlinarith [sq_nonneg y]
  have hy : y^2≤δ^2 := by nlinarith [sq_nonneg x]
  have ax:=Real.sqrt_le_sqrt hx
  have ay:=Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hδ] at ax ay
  exact ⟨ax,ay⟩

private theorem upperRight_cast (m : ℕ) : castP (upperRightQ m)=pos m (.inr true) := by
  simp [castP,upperRightQ,pos,upperRight]

private theorem upperLeft_cast (m : ℕ) : castP (upperLeftQ m)=pos m (.inr false) := by
  simp [castP,upperLeftQ,pos,upperLeft]

private theorem probe_cast' (m : ℕ) : castP (probeCentreQ m)=((10*(m:ℝ),10*(m:ℝ)^2):Point) := by
  simp [castP,probeCentreQ]

theorem spec_of_targets (hm : 0<a.length) (h : TargetsSpec probeOf shiftsOf a T) :
    HullInstanceSpec a T (HullPreparation probeOf shiftsOf a T) := by
  let I:=HullPreparation probeOf shiftsOf a T
  have bcast:=beta_cast a
  have lcast:=lambda_cast a
  have cal : ∀ i (hi : i<a.length),_:=fun i hi=>
    calibrated hi (h.shift_small i hi) (getD_le_sum a i) (d:=(shiftsOf a T).getD i 0)
  have pos_s : ∀ i<a.length,0<I.scale i := fun i hi=>by
    rw [scale_getD probeOf shiftsOf a T hi]; exact (cal i hi).1
  have bp:=beta_pos a.length a.sum
  have b16 : beta a.length a.sum≤1/4 := by
    have h1:=beta_le a.length a.sum
    have h2 : (1:ℝ)/2^a.length/2^16≤1/4 := by
      rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1:ℝ)≤2^a.length := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have rounding : ∀ i<a.length,
      ((castP (I.centre i)).1-(I.idealCentre i).1)^2+((castP (I.centre i)).2-(I.idealCentre i).2)^2≤
        ((I.scale i:ℝ)*I.beta/I.N)^2 := fun i hi=>
    HullRoundSpec.preparation_rounding probeOf shiftsOf a T i hi (h.shift_small i hi)
      (pos_s i hi).le
  refine
    { items:=rfl
      budgetU:=rfl
      budgetK:=rfl
      precision:=rfl
      beta:=rfl
      lengths:=⟨h.length,by simp [HullPreparation],by simp [HullPreparation]⟩
      shift_small:=fun i hi=>h.shift_small i hi
      probe_close:=h.probe_close
      opening_close:=fun i hi=>h.opening_close i hi
      scale_pos:=pos_s
      scale_le:=fun i hi=>by
        rw [scale_getD probeOf shiftsOf a T hi]; exact (cal i hi).2.1
      cap_close:=fun i hi=>?_
      rounding:=rounding
      tau:=rfl
      tau_box:=?_
      tau_scale:=⟨div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity),fun i hi=>by
        rw [scale_getD probeOf shiftsOf a T hi]
        exact HullItemScale.dyadic_lower (cal i hi).1 (cal i hi).2.2.1⟩
      tau_error:=by
        change (1:ℝ)/2^(precisionOf a)≤((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ)
        rw [bcast]; exact tail_le a.length a.sum }
  · have e:=(cal i hi).2.2.2
    change |HullTuningScales.weight
      (frame (edgeQ a.length i ((shiftsOf a T).getD i 0)) (Real.sqrt (edgeSq a.length i)))
        (I.scale i)-((lambdaOf a:ℚ):ℝ)*(a.getD i 0:ℕ)|≤
      ((betaQ (100*(a.length+1)^2) a.length a.sum:ℚ):ℝ)
    rw [scale_getD probeOf shiftsOf a T hi,edgeQ_eq,edgeSq_eq',lcast,bcast]
    exact e
  · have hV : 20*(a.length+1)^2≤20*(a.length+1)^2 := le_rfl
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · rcases List.mem_append.mp hx with hx|hx
        · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
          have b:=anchor_boxed hV (Sum.inl ⟨j,List.mem_range.mp hj⟩ : Anchor a.length)
          change boxed (castP (lowerQ a.length j)) _
          rw [lower_cast]
          exact b
        · rcases List.mem_cons.mp hx with rfl|hx
          · change boxed (castP (upperRightQ a.length)) _
            rw [upperRight_cast]
            exact anchor_boxed hV _
          · rw [List.mem_singleton] at hx
            subst hx
            change boxed (castP (upperLeftQ a.length)) _
            rw [upperLeft_cast]
            exact anchor_boxed hV _
      · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
        have hi':=List.mem_range.mp hi
        change boxed (castP (I.centre i)) _
        have sp:=pos_s i hi'
        have sl : (I.scale i:ℝ)≤1 := by
          have l:=(cal i hi').2.1
          rw [← scale_getD probeOf shiftsOf a T hi'] at l
          have l':=limit_le_one a.length a.sum
          have : (I.scale i:ℝ)≤((HullScaleBudget.limit (U a.length) a.length a.sum:ℚ):ℝ) :=
            by exact_mod_cast l
          linarith
        have Npos : (0:ℝ)<I.N := by unfold HullInstance.N; positivity
        have N1 : (1:ℝ)≤I.N := by unfold HullInstance.N; norm_cast; omega
        have bI : (I.beta:ℝ)=beta a.length a.sum := bcast
        have δ0 : 0≤(I.scale i:ℝ)*I.beta/I.N := by rw [bI]; positivity
        have δ1 : (I.scale i:ℝ)*I.beta/I.N≤1/4 := by
          rw [bI,div_le_iff₀ Npos]
          have : (I.scale i:ℝ)*beta a.length a.sum≤1*(1/4) :=
            mul_le_mul sl b16 bp.le zero_le_one
          nlinarith
        obtain ⟨c1,c2⟩:=coords_of_sq δ0 (rounding i hi')
        obtain ⟨u1,u2⟩:=outward_bound a.length i
        have hd:=h.shift_small i hi'
        have mI : I.m=a.length := rfl
        have e1 : (I.idealCentre i).1-(middle a.length i).1=
            ((I.scale i:ℝ)*(I.shift i:ℝ))*(outward a.length i).1 := by
          simp only [HullInstance.idealCentre,normal_eq,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
          rw [mI]
          ring
        have e2 : (I.idealCentre i).2-(middle a.length i).2=
            ((I.scale i:ℝ)*(I.shift i:ℝ))*(outward a.length i).2 := by
          simp only [HullInstance.idealCentre,normal_eq,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
          rw [mI]
          ring
        have sd : |(I.scale i:ℝ)*(I.shift i:ℝ)|≤1/4 := by
          rw [abs_mul,abs_of_pos (by exact_mod_cast sp)]
          have : (I.scale i:ℝ)*|(I.shift i:ℝ)|≤1*(1/4) :=
            mul_le_mul sl hd (abs_nonneg _) zero_le_one
          linarith
        have k1 : |(I.idealCentre i).1-(middle a.length i).1|≤1/4 := by
          rw [e1,abs_mul]
          have := mul_le_mul sd u1 (abs_nonneg _) (by norm_num)
          linarith
        have k2 : |(I.idealCentre i).2-(middle a.length i).2|≤1/4 := by
          rw [e2,abs_mul]
          have := mul_le_mul sd u2 (abs_nonneg _) (by norm_num)
          linarith
        have t1:=abs_sub_le (castP (I.centre i)).1 (I.idealCentre i).1 (middle a.length i).1
        have t2:=abs_sub_le (castP (I.centre i)).2 (I.idealCentre i).2 (middle a.length i).2
        exact candidate_boxed hV hi' (by linarith) (by linarith)
    · rw [List.mem_singleton] at hx
      subst hx
      change boxed (castP (probeCentreQ a.length)) _
      rw [probe_cast']
      exact probe_boxed hV

end

theorem prepare_spec (a : List ℕ) (T : ℕ) (hm : 0<a.length) :
    HullInstanceSpec a T (HullPreparation probeOf shiftsOf a T) :=
  spec_of_targets probeOf shiftsOf a T hm (targets_spec a T hm)

end MostLikelyDelaunay.HullPrepareSpec
