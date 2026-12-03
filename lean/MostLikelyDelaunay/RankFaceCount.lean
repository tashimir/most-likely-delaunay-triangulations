-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankPlanes

namespace MostLikelyDelaunay.RankFaceCount
open IncirclePolynomial StabilityFaces TypeClassifier RankOrbit Reduction RankIncidence RankPlanes

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
def tri {n} (t:Triple n) : Finset (Fin n) :={t.1,t.2.1,t.2.2}
def sorted {n} (p:Fin n→Point) (t:Triple n) :=(p t.1).1<(p t.2.1).1 ∧ (p t.2.1).1<(p t.2.2).1
noncomputable def sheet {n} (p:Fin n→Point) (t:Triple n) :=plane (p t.1) (p t.2.1) (p t.2.2)
noncomputable def rise {n} (p:Fin n→Point) (t:Triple n) :=sheet p t (0,1)-sheet p t (0,0)
noncomputable def m {n} (p:Fin n→Point) (t:Triple n) :=((p t.2.1).1-(p t.1).1)/((p t.2.2).1-(p t.1).1)
noncomputable def delta {n} (p:Fin n→Point) (t:Triple n) :=
  (1-m p t)*(p t.1).2+(m p t)*(p t.2.2).2-(p t.2.1).2

private theorem lin {n} (p:Fin n→Point) (t:Triple n) (x:Point) :
    sheet p t x=sheet p t (0,0)+(sheet p t (1,0)-sheet p t (0,0))*x.1+rise p t*x.2 :=by
  unfold rise sheet plane
  generalize height (p t.1) (p t.2.1) (p t.2.2)/orient (p t.1) (p t.2.1) (p t.2.2)=k
  unfold normSq height orient
  dsimp only
  ring

theorem vertex_value {n} {p:Fin n→Point} {F:Faces n} (h:classify p=some F) {t:Triple n} (yes:tri t∈F)
    {v} (hv : v∈tri t) : sheet p t (p v)=normSq (p v) :=by
  obtain ⟨ab,ac,bc⟩:=distinct_of_third h yes
  have nz:=(sites_of_face h).1.1 _ _ _ ab ac bc
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · simp [sheet,plane,orient,height]
  · unfold sheet plane
    rw [show orient (p t.1) (p t.2.1) (p t.2.1)=0 by unfold orient;ring]
    simp [height]
  · unfold sheet plane
    rw [div_mul_cancel₀ _ nz]
    ring

private theorem bound {n} {p:Fin n→Point} {F:Faces n} (h:classify p=some F) {t:Triple n} (yes:tri t∈F)
    (v) : sheet p t (p v)≤normSq (p v) ∧ (sheet p t (p v)=normSq (p v) → v∈tri t) :=by
  by_cases mem:v∈tri t
  · exact ⟨(vertex_value h yes mem).le,fun _=>mem⟩
  · simp only [tri,Finset.mem_insert,Finset.mem_singleton] at mem
    have diff:=deficit h yes (fun e=>mem (Or.inl e.symm)) (fun e=>mem (Or.inr (Or.inl e.symm)))
      (fun e=>mem (Or.inr (Or.inr e.symm)))
    exact ⟨diff.le,fun eqn=>False.elim (diff.ne eqn)⟩

private theorem chord {n} (p:Fin n→Point) (t k:Triple n) (s:sorted p t) :
    (1-m p t)*sheet p k (p t.1)+m p t*sheet p k (p t.2.2)-sheet p k (p t.2.1)=rise p k*delta p t :=by
  have dx: m p t*((p t.2.2).1-(p t.1).1)=(p t.2.1).1-(p t.1).1 :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (s.1.trans s.2)))
  have x : (1-m p t)*(p t.1).1+m p t*(p t.2.2).1-(p t.2.1).1=0 :=by linarith
  rw [lin p k (p t.1),lin p k (p t.2.2),lin p k (p t.2.1)]
  unfold delta
  linear_combination (sheet p k (1,0)-sheet p k (0,0))*x

private theorem collision {n} {p:Fin n→Point} {F:Faces n} (h:classify p=some F)
    {t k : Triple n} (ft:tri t∈F) (fk:tri k∈F) (s:sorted p t) (mid:t.2.1=k.2.1)
    (ne:tri t≠tri k) : 0<(rise p t-rise p k)*delta p t :=by
  have small : 0<m p t :=div_pos (sub_pos.mpr s.1) (sub_pos.mpr (s.1.trans s.2))
  have less : m p t<1 := (div_lt_one (sub_pos.mpr (s.1.trans s.2))).mpr (by linarith [s.2])
  have boundL:=bound h fk t.1
  have boundR:=bound h fk t.2.2
  have strict:sheet p k (p t.1)<normSq (p t.1) ∨ sheet p k (p t.2.2)<normSq (p t.2.2) :=by
    by_contra! both
    have subset : tri t ⊆tri k :=by
      intro x hx
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact boundL.2 (le_antisymm boundL.1 both.1)
      · simp [tri,mid]
      · exact boundR.2 (le_antisymm boundR.1 both.2)
    have card {e:Triple n} (he:tri e∈F) : (tri e).card=3:=by
      obtain ⟨ab,ac,bc⟩:=distinct_of_third h he
      simp [tri,ab,ac,bc]
    exact ne (Finset.eq_of_subset_of_card_le subset (by rw [card ft,card fk]))
  have main :=chord p t t s
  rw [vertex_value h ft (by simp [tri]),vertex_value h ft (v:=t.2.2) (by simp [tri]),
      vertex_value h ft (v:=t.2.1) (by simp [tri])] at main
  have other:=chord p t k s
  have midVal:sheet p k (p t.2.1)=normSq (p t.2.1) :=vertex_value h fk (by simp [tri,mid])
  rw [midVal] at other
  have ls:=mul_le_mul_of_nonneg_left boundL.1 (sub_nonneg.mpr less.le)
  have rs:=mul_le_mul_of_nonneg_left boundR.1 small.le
  rcases strict with lt|lt
  · nlinarith only [main,other,mul_lt_mul_of_pos_left lt (sub_pos.mpr less),rs]
  · nlinarith only [main,other,ls,mul_lt_mul_of_pos_left lt small]

private theorem present {n} {p:Fin n→Point} {F:Faces n} (h:classify p=some F)
    (dx:Function.Injective (fun i=>(p i).1)) {f} (hf:f∈F) :
    ∃ t:Triple n,sorted p t ∧ tri t=f :=by
  classical
  have faces:=(sites_of_face h).2
  have old:=faces ▸ hf
  have th: f.card=3 := (Finset.mem_filter.mp old).2.1
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp th
  have sep (i j : Fin n) (ij : i≠j) : (p i).1≠(p j).1 :=dx.ne ij
  rcases lt_or_gt_of_ne (sep a b ab) with hab|hba <;>
    rcases lt_or_gt_of_ne (sep a c ac) with hac|hca <;>
    rcases lt_or_gt_of_ne (sep b c bc) with hbc|hcb
  all_goals first
    | exact ⟨(a,b,c),⟨by assumption,by assumption⟩,rfl⟩
    | exact ⟨(a,c,b),⟨by assumption,by assumption⟩,by ext;simp [tri];tauto⟩
    | exact ⟨(b,c,a),⟨by assumption,by assumption⟩,by ext;simp [tri];tauto⟩
    | exact ⟨(b,a,c),⟨by assumption,by assumption⟩,by ext;simp [tri];tauto⟩
    | exact ⟨(c,a,b),⟨by assumption,by assumption⟩,by ext;simp [tri];tauto⟩
    | exact ⟨(c,b,a),⟨by assumption,by assumption⟩,by ext;simp [tri];tauto⟩

theorem bound_on_labels {n : ℕ} {p : Fin n→Point} {F : Faces n} (h:classify p=some F)
    (hx:Function.Injective (fun i=>(p i).1)) (B : Finset (Fin n)) :
    (F.filter (· ⊆ B)).card≤2*B.card :=by
  classical
  let S:=F.filter (· ⊆ B)
  have yes (f:S) : f.val∈F :=(Finset.mem_filter.mp f.property).1
  let t (f:S):=(present h hx (yes f)).choose
  have spec (f:S) : sorted p (t f) ∧ tri (t f)=f.val :=(present h hx (yes f)).choose_spec
  have face (f:S) : tri (t f)∈F :=(spec f).2 ▸ yes f
  have inB (f:S) : (t f).2.1∈B :=by
    apply (Finset.mem_filter.mp f.property).2
    rw [←(spec f).2]
    simp [tri]
  let code (f:S) : B × Bool :=(⟨(t f).2.1,inB f⟩,decide (0<delta p (t f)))
  have inj:Function.Injective code :=by
    intro f g same
    have mid:(t f).2.1=(t g).2.1 :=congrArg (fun pair:B×Bool=>pair.1.val) same
    have side:decide (0<delta p (t f))=decide (0<delta p (t g)) :=congrArg Prod.snd same
    by_contra ne
    have diff:tri (t f)≠tri (t g) :=by rw [(spec f).2,(spec g).2]; exact (fun e=>ne (Subtype.ext e))
    have a:=collision h (face f) (face g) (spec f).1 mid diff
    have b:=collision h (face g) (face f) (spec g).1 mid.symm diff.symm
    have iff:0<delta p (t f) ↔ 0<delta p (t g) :=by simpa using side
    rcases (mul_pos_iff.mp a) with ⟨up,df⟩|⟨down,df⟩
    · have dg:=iff.mp df
      exact (not_lt_of_ge (sub_nonpos.mpr (sub_pos.mp up).le)) (pos_of_mul_pos_left b dg.le)
    · have dg: delta p (t g)≤0:=le_of_not_gt (fun v=>df.not_gt (iff.mpr v))
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sub_neg.mp down).le) dg)) b
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] using
    Fintype.card_le_of_injective code inj

theorem bound_faces {n : ℕ} {p : Fin n→Point} {F : Faces n} (h:classify p=some F)
    (hx:Function.Injective (fun i=>(p i).1)) : F.card≤2*n :=by
  simpa using bound_on_labels h hx Finset.univ

end MostLikelyDelaunay.RankFaceCount
