-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineTaylor

namespace MostLikelyDelaunay.HullMachineTaylorLoop
open LayoutCode RationalMachine SamplerLoop HullEdgePolynomial
open HullMachinePoly HullMachinePolyOps HullMachineExpr HullMachineFold
open HullMachineTaylor HullIntegerPowers HullTaylorBits
open MvPolynomial FaceCost RationalClearanceBits
open HullQuadraticMoments (Poly Index)

private theorem widen {x : ℚ} {a b : ℕ} (h : bounded x a) (hab : a≤b) : bounded x b :=
  h.trans (Nat.pow_le_pow_right (by decide) hab)

private theorem int_fits (z : ℤ) {k : ℕ} (h : |z|≤(2:ℤ)^k) : bounded (z:ℚ) k := by
  have n : z.natAbs≤2^k := by exact_mod_cast (show (z.natAbs:ℤ)≤(2:ℤ)^k by rwa [Int.natCast_natAbs])
  change max (z:ℚ).num.natAbs (z:ℚ).den≤2^k
  simpa only [Rat.num_intCast,Rat.den_intCast,max_le_iff] using And.intro n (Nat.one_le_pow k 2 (by decide))

private def count : Expression→ℕ
  | .c _ | .var _=>1
  | .add a c | .mul a c=>count a+count c

private theorem weight_count (b : ℕ) (a : Expression) :
    HullClearEdge.weight b a+15=count a*(b+16) := by
  induction a with
  | c _ | var _=>simp [HullClearEdge.weight,count]
  | add a t ha ht | mul a t ha ht=>simp only [HullClearEdge.weight,count,add_mul];omega

theorem weight_arg (e : Edge) (R b : ℕ) :
    HullClearEdge.weight b (arg e R)+15=99*(b+16) := by
  have h:=weight_count b (arg e R)
  have c : count (arg e R)=99 := rfl
  rwa [c] at h

private theorem clear_facts {e : Edge} {R b : ℕ} (s : HullInputBits.Size e R b) :
    0<(HullClearEdge.clear (arg e R)).2 ∧
    (HullClearEdge.clear (arg e R)).2≤2^(HullClearEdge.weight (5*b+2) (arg e R)) ∧
    (∀ f,|(HullClearEdge.clear (arg e R)).1.coeff f|≤
      (2:ℤ)^(HullClearEdge.weight (5*b+2) (arg e R))) ∧
    (HullClearEdge.clear (arg e R)).1.support.card*2^(HullClearEdge.weight (5*b+2) (arg e R))≤
      2^(15+HullClearEdge.weight (5*b+2) (arg e R)) ∧
    map (Int.castRingHom ℚ) (HullClearEdge.clear (arg e R)).1=
      C ((HullClearEdge.clear (arg e R)).2:ℚ)*A e R := by
  obtain ⟨argIn,_⟩:=HullInputBits.leafBounds s
  obtain ⟨qa,az⟩:=HullClearEdge.bounded_clear (arg e R) (5*b+2) argIn (le_of_eq rfl)
  have card : (HullClearEdge.clear (arg e R)).1.support.card≤2^15 :=
    (HullClearEdge.card _).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right
      ((HullClearEdge.deg (arg e R)).trans (show (arg e R).degree≤6 from le_of_eq rfl)) 1) 5).trans
        (by decide))
  refine ⟨HullClearEdge.pos _,qa,az,?_,HullClearEdge.spec _⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ card

private theorem power_bits_of {P : Poly} {Z : ZPoly} {q h : ℕ} (qa : q≤2^h)
    (az : ∀ f,|Z.coeff f|≤(2:ℤ)^h) (seed : Z.support.card*2^h≤2^(15+h)) (pq : 0<q)
    (spec : map (Int.castRingHom ℚ) Z=C (q:ℚ)*P) (i : ℕ) (f : Index) :
    bounded ((P^i).coeff f) ((15+h)*i+h*i) := by
  have identity : map (Int.castRingHom ℚ) (Z^i)=C ((q:ℚ)^i)*P^i := by
    rw [map_pow,spec,mul_pow,←C_pow]
  have link:=congrArg (fun z : Poly=>z.coeff f) identity
  simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at link
  have qp : (0:ℚ)<(q:ℚ)^i := by positivity
  have hit : (P^i).coeff f=((Z^i).coeff f:ℚ)/(((q^i:ℕ)):ℚ) := by
    rw [eq_div_iff (by positivity),Nat.cast_pow,mul_comm,←link]
  rw [hit]
  have num : |(Z^i).coeff f|≤(2:ℤ)^((15+h)*i) := by
    have p:=power_coeff Z (A:=2^h) (fun g _=>by exact_mod_cast az g) i f
    refine p.trans ?_
    calc ((Z.support.card*2^h:ℕ):ℤ)^i≤((2^(15+h):ℕ):ℤ)^i :=
          pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.ofNat_le.mpr seed) i
      _=(2:ℤ)^((15+h)*i) := by rw [pow_mul,Nat.cast_pow,Nat.cast_two]
  have den : q^i≤2^(h*i) := by rw [pow_mul];exact Nat.pow_le_pow_left qa i
  exact divide (int_fits _ num) (PlacementCostExpr.nat_bounded den)

private theorem taylor_bits_of {P : Poly} {Z : ZPoly} {q h : ℕ} (qa : q≤2^h)
    (az : ∀ f,|Z.coeff f|≤(2:ℤ)^h) (seed : Z.support.card*2^h≤2^(15+h)) (pq : 0<q)
    (spec : map (Int.castRingHom ℚ) Z=C (q:ℚ)*P) (i : ℕ) (f : Index) :
    bounded ((taylor P i).coeff f) (coefficientBits i h (15+h)+(i*i+h*i)) := by
  have inv : C ((q:ℚ)⁻¹)*map (Int.castRingHom ℚ) Z=P := by
    rw [spec,←mul_assoc,←C_mul,inv_mul_cancel₀ (by exact_mod_cast pq.ne'),C_1,one_mul]
  have identity : map (Int.castRingHom ℚ) (numerator Z q i)=C (denominator q i:ℚ)*taylor P i := by
    rw [numerator_correct Z pq,inv]
  have link:=congrArg (fun z : Poly=>z.coeff f) identity
  simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at link
  have dpos : 0<denominator q i := Nat.mul_pos (Nat.factorial_pos _) (pow_pos pq _)
  have hit : (taylor P i).coeff f=((numerator Z q i).coeff f:ℚ)/(denominator q i:ℚ) := by
    rw [eq_div_iff (by exact_mod_cast dpos.ne'),mul_comm,←link]
  rw [hit]
  have num:=numerator_bound Z (A:=2^h) (fun g _=>by exact_mod_cast az g) seed pq qa i f
  exact divide (int_fits _ num) (PlacementCostExpr.nat_bounded (denominator_bound qa i))

theorem power_bits {e : Edge} {R b : ℕ} (s : HullInputBits.Size e R b) (i : ℕ) (f : Index) :
    bounded ((A e R^i).coeff f) ((15+HullClearEdge.weight (5*b+2) (arg e R))*i+
      HullClearEdge.weight (5*b+2) (arg e R)*i) := by
  obtain ⟨pq,qa,az,seed,spec⟩:=clear_facts s
  exact power_bits_of qa az seed pq spec i f

theorem taylor_bits {e : Edge} {R b : ℕ} (s : HullInputBits.Size e R b) (i : ℕ) (f : Index) :
    bounded ((taylor (A e R) i).coeff f)
      (coefficientBits i (HullClearEdge.weight (5*b+2) (arg e R))
        (15+HullClearEdge.weight (5*b+2) (arg e R))+
        (i*i+HullClearEdge.weight (5*b+2) (arg e R)*i)) := by
  obtain ⟨pq,qa,az,seed,spec⟩:=clear_facts s
  exact taylor_bits_of qa az seed pq spec i f

theorem fact_bits (i : ℕ) : bounded (1/(i.factorial:ℚ)) (i*i) := by
  have le : i.factorial≤2^(i*i) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le i)
  have h:=divide (show bounded (1:ℚ) 0 by unfold bounded RationalClearance.height;decide)
    (PlacementCostExpr.nat_bounded le)
  simpa using h

theorem dense_size (ks : List Key) (P : Poly) (β : ℕ) (h : ∀ k∈ks,bounded (P.coeff (idx k)) β) :
    (enc (dense ks P)).length≤2*(enc ks).length+ks.length*(10*β+17) := by
  induction ks with
  | nil=>
    have e : (enc (dense ([]:List Key) P)).length=0 := rfl
    rw [e];exact Nat.zero_le _
  | cons k ks ih=>
    have ih':=ih (fun k' hk'=>h k' (List.mem_cons_of_mem _ hk'))
    have hk:=enc_bounded (h k List.mem_cons_self)
    have e1 : (enc (dense (k::ks) P)).length=
        2*(enc (k,P.coeff (idx k))).length+1+(enc (dense ks P)).length :=
      pack_cons (k,P.coeff (idx k)) (dense ks P)
    have e2:=len_pair k (P.coeff (idx k))
    have e3 : (enc (k::ks)).length=2*(enc k).length+1+(enc ks).length := pack_cons k ks
    rw [List.length_cons,add_mul,one_mul]
    generalize ks.length*(10*β+17)=X at *
    omega

private theorem fields (e : Edge) : (enc e.ax).length≤(enc e).length ∧ (enc e.ay).length≤(enc e).length ∧
    (enc e.dx).length≤(enc e).length ∧ (enc e.dy).length≤(enc e).length ∧
    (enc e.shift).length≤(enc e).length ∧ (enc e.scale).length≤(enc e).length := by
  have h0 : (enc e).length=(enc (e.ax,e.ay,e.dx,e.dy,e.shift,e.scale)).length := rfl
  have h1:=len_pair e.ax (e.ay,e.dx,e.dy,e.shift,e.scale)
  have h2:=len_pair e.ay (e.dx,e.dy,e.shift,e.scale)
  have h3:=len_pair e.dx (e.dy,e.shift,e.scale)
  have h4:=len_pair e.dy (e.shift,e.scale)
  have h5:=len_pair e.shift e.scale
  omega

theorem size_of (e : Edge) (R : ℕ) : HullInputBits.Size e R ((enc e).length+R) := by
  obtain ⟨f1,f2,f3,f4,f5,f6⟩:=fields e
  exact ⟨widen (bounded_enc _) (by omega),widen (bounded_enc _) (by omega),
    widen (bounded_enc _) (by omega),widen (bounded_enc _) (by omega),
    widen (bounded_enc _) (by omega),widen (bounded_enc _) (by omega),
    (Nat.lt_two_pow_self (n:=R)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def W : P := .times (.k 200000) (.times (.plus .var (.k 1)) (.times (.plus .var (.k 1)) (.plus .var (.k 1))))

theorem state_size (e : Edge) (R k i : ℕ) (hi : i≤k) :
    (enc (state e R k i)).length≤W.atN ((enc (state e R k 0)).length+k) := by
  let ks:=box (6*k)
  let N:=(enc (state e R k 0)).length+k
  let E:=(enc e).length
  let L:=(enc (exprL (arg e R))).length
  let K:=(enc ks).length
  have s0 : (enc (state e R k 0)).length=2*E+1+(2*R+1+(2*L+1+(2*K+1+(2*0+1+
      (2*(enc (1/((0:ℕ).factorial:ℚ))).length+1+(2*(enc (dense ks (A e R^0))).length+1+
        (enc (dense ks (taylor (A e R) 0))).length)))))) := by
    simp only [state,len_pair,len_nat];rfl
  have si : (enc (state e R k i)).length=2*E+1+(2*R+1+(2*L+1+(2*K+1+(2*i+1+
      (2*(enc (1/(i.factorial:ℚ))).length+1+(2*(enc (dense ks (A e R^i))).length+1+
        (enc (dense ks (taylor (A e R) i))).length)))))) := by
    simp only [state,len_pair,len_nat];rfl
  have hN : 2*E+2*R+2*L+2*K+i≤2*N := by omega

  let b:=E+R
  let h:=HullClearEdge.weight (5*b+2) (arg e R)
  have hw:=weight_arg e R (5*b+2)
  change h+15=99*(5*b+2+16) at hw
  let M:=N+1
  have hM : 1≤M := by omega
  have hb : b≤N := by omega
  have hh : h≤1767*M := by omega
  have hiM : i≤M := by omega
  let β:=5364*(M*M)
  have ii : i*i≤M*M := Nat.mul_le_mul hiM hiM
  have hi2 : h*i≤1767*M*M := by
    calc h*i≤(1767*M)*M := Nat.mul_le_mul hh hiM
      _=1767*M*M := by ring
  have mono : M≤M*M := Nat.le_mul_of_pos_left M hM
  have s:=size_of e R
  have pb (f : Index) : bounded ((A e R^i).coeff f) β := by
    apply widen (power_bits s i f)
    change (15+h)*i+h*i≤5364*(M*M)
    have : (15+h)*i+h*i=15*i+2*(h*i) := by ring
    rw [this]
    nlinarith
  have tb (f : Index) : bounded ((taylor (A e R) i).coeff f) β := by
    apply widen (taylor_bits s i f)
    change (i+1)+i*i+h*i+(15+h)*i+(i*i+h*i)≤5364*(M*M)
    have : (i+1)+i*i+h*i+(15+h)*i+(i*i+h*i)=i+1+2*(i*i)+15*i+3*(h*i) := by ring
    rw [this]
    nlinarith
  have dp:=dense_size ks _ β (fun k _=>pb (idx k))
  have dt:=dense_size ks _ β (fun k _=>tb (idx k))
  have kl : ks.length≤K := length_le_enc ks
  have hc:=enc_bounded (fact_bits i)
  have prod : ks.length*(10*β+17)≤53657*(M*(M*M)) := by
    calc ks.length*(10*β+17)≤M*(10*β+17) := Nat.mul_le_mul_right _ (by omega)
      _=53640*(M*(M*M))+17*M := by ring
      _≤53657*(M*(M*M)) := by nlinarith
  rw [si]
  change _≤200000*((N+1)*((N+1)*(N+1)))
  change _≤200000*(M*(M*M))
  have m2 : M*M≤M*(M*M) := Nat.le_mul_of_pos_left _ hM
  generalize ks.length*(10*β+17)=X at *
  generalize M*(M*M)=M3 at *
  generalize M*M=M2 at *
  omega

def taylorRun : Op (Edge×ℕ×ℕ) TS :=
  loop init snd.R step (fun x i=>step.val^[i] (init.val x)) W (fun _=>rfl)
    (fun _ _ _=>(Function.iterate_succ_apply' ..).symm)
    (fun x i h=>by
      change i≤x.2.2 at h
      change (enc (step.val^[i] (init.val (x.1,x.2.1,x.2.2)))).length≤
        W.atN ((enc (init.val (x.1,x.2.1,x.2.2))).length+x.2.2)
      rw [iterate_state _ _ _ _ h,init_val]
      exact state_size _ _ _ _ h)

def taylorOp : Op (Edge×ℕ×ℕ) LPoly := taylorRun.R.R.R.R.R.R.R

theorem taylorOp_val (e : Edge) (R k : ℕ) :
    taylorOp.val (e,R,k)=dense (box (6*k)) (taylor (arg e R).poly k) := by
  change (step.val^[k] (init.val (e,R,k))).2.2.2.2.2.2.2=_
  rw [iterate_state e R k k le_rfl]
  rfl

end MostLikelyDelaunay.HullMachineTaylorLoop
