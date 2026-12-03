-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.VoronoiMachine
import MostLikelyDelaunay.HardnessTheorems

namespace MostLikelyDelaunay.VoronoiSearch
open MeasureTheory WordMachine LayoutCode DecoderBits
open HardnessCore HardnessSearch
open VoronoiType (dual)
open VoronoiMachine (VWire wire fval lab forward backward)
open ClassesNative (NativeHard)

abbrev relabel (n : ℕ) := DecoderFaces.carry (DecoderOracle.number n)

def VAcceptable (ν : Measure ℂ) (c : ℝ) {n : ℕ} (y : Fin n → GridCurves.Point) (D : VWire) : Prop :=
  ∃ T : Reduction.Faces n,
    ProbMode.Qualified (Measure.pi (fun _ : Fin n => ν)) c (VoronoiType.observed y) (dual T) ∧
    wire D=dual (T.map (relabel n)) ∧ (D.1.map lab).Nodup

def VMostProbable (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (D : VWire) : Prop :=
  ∃ T : Reduction.Faces n,
    UnitScale.IsMode (Measure.pi (fun _ : Fin n => ν)) (VoronoiType.observed y) (dual T) ∧
    wire D=dual (T.map (relabel n)) ∧ (D.1.map lab).Nodup

def VSearch (ν : Measure ℂ) (rate : ℕ → ℝ) : Relation := fun q r=>
  ∃ (n : ℕ) (y : Fin n → GridCurves.Point) (D : VWire),
    q=QueryWriter.coordList (List.ofFn y) ∧ Generic y ∧ r=enc D ∧ VAcceptable ν (rate n) y D

def VModeSearch (ν : Measure ℂ) : Relation := fun q r=>
  ∃ (n : ℕ) (y : Fin n → GridCurves.Point) (D : VWire),
    q=QueryWriter.coordList (List.ofFn y) ∧ Generic y ∧ r=enc D ∧ VMostProbable ν y D

theorem qualified_one_iff {Ω Y : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → Y) (t : Y) :
    ProbMode.Qualified ρ 1 f t ↔ UnitScale.IsMode ρ f t := by
  unfold ProbMode.Qualified UnitScale.IsMode
  simp only [one_mul]

theorem vModeSearch_eq (ν : Measure ℂ) : VModeSearch ν=VSearch ν (fun _=>1) := by
  funext q r
  apply propext
  constructor
  · rintro ⟨n,y,D,e,gen,w,T,m,d,nd⟩
    exact ⟨n,y,D,e,gen,w,T,(qualified_one_iff _ _ _).2 m,d,nd⟩
  · rintro ⟨n,y,D,e,gen,w,T,m,d,nd⟩
    exact ⟨n,y,D,e,gen,w,T,(qualified_one_iff _ _ _).1 m,d,nd⟩

private theorem nodup_of_card {f : Face} (h : (set f).card=3) : (labels f).Nodup := by
  have h1 : (labels f).dedup.length=(labels f).length := by
    rw [←List.card_toFinset]
    exact h
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length h1)

theorem to_voronoi {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ → ℝ} (pos : ∀ n,0<rate n)
    {q r : Word} (h : Search ν rate q r) : VSearch ν rate q (execute forward r []).val := by
  obtain ⟨n,y,fs,e,gen,parse,T,qual,face,nd⟩:=h
  have three:=VoronoiType.card_three ν (pos n) qual
  have distinct : ∀ f ∈ fs, (labels f).Nodup := by
    intro f hf
    have m : set f ∈ T.map (relabel n) := by
      rw [←face]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hf)
    obtain ⟨t,ht,et⟩:=Finset.mem_map.mp m
    apply nodup_of_card
    rw [←et]
    change (t.map _).card=3
    rw [Finset.card_map]
    exact three t ht
  obtain ⟨D,out,wd,back⟩:=VoronoiMachine.forward_dual r parse distinct nd
  refine ⟨n,y,D,e,gen,out,T,(VoronoiType.qualifies_iff ν y _ T).2 qual,?_,?_⟩
  · rw [wd,face]
  · rw [←(VoronoiMachine.backward_faces D).2.2,back]
    exact nd

theorem to_delaunay {ν : Measure ℂ} {rate : ℕ → ℝ} {q r : Word} (h : VSearch ν rate q r) :
    Search ν rate q (execute backward r []).val := by
  obtain ⟨n,y,D,e,gen,rfl,T,qual,wd,nd⟩:=h
  obtain ⟨parse,verts,labs⟩:=VoronoiMachine.backward_faces D
  refine ⟨n,y,D.1.map fval,e,gen,parse,T,(VoronoiType.qualifies_iff ν y _ T).1 qual,?_,?_⟩
  · rw [verts,wd]
    rfl
  · rw [labs]
    exact nd

private theorem mono {a A e E n : ℕ} (ha : a≤A) (he : e≤E) : a*(n+1)^e≤A*(n+1)^E :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos n) he)

private theorem after {u v C d A b : ℕ} (hu : u≤C*(v+1)^d) : A*(u+1)^b≤A*(C+1)^b*(v+1)^(d*b) := by
  have one : 1≤(v+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos v)
  have h : u+1≤(C+1)*(v+1)^d := by rw [Nat.add_mul,Nat.one_mul];omega
  calc A*(u+1)^b≤A*((C+1)*(v+1)^d)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _=A*(C+1)^b*(v+1)^(d*b) := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

def onReply (g : Machine) : Machine :=
  ForestWalkCore.feed CompilePair.join (Compose.machine (Fold.side false) g)

theorem onReply_ok (g : Machine) (x r : Word) : (execute (onReply g) x r).val=(execute g r []).val := by
  rw [onReply,ForestWalkCore.fed,CompilePair.join_ok,Compose.exact_result,
    Fold.halves]
  rfl

theorem transfer {R R' : Relation} (f g : Machine) (fw : ∀ q r, R q r → R' q (execute f r []).val)
    (bw : ∀ q r, R' q r → R q (execute g r []).val) (hard : SearchHard R) : SearchHard R' := by
  intro L member
  obtain ⟨ask,tell,A,b,H⟩:=hard L member
  let tell':=KeepLeft.machine (onReply g) tell
  have val (x r : Word) : (execute tell' x r).val=(execute tell x (execute g r []).val).val := by
    rw [KeepLeft.exact_result,onReply_ok]
  obtain ⟨Ct,dt,tc⟩:=WordMachine.cost tell'
  obtain ⟨Cf,df,fc⟩:=WordMachine.cost f
  refine ⟨ask,tell',A+Cf*(A+1)^df+Ct,b+b*df+dt,fun x=>⟨?_,?_,fun r ok=>⟨?_,?_⟩⟩⟩
  · exact (H x).1.trans (mono (by omega) (by omega))
  · obtain ⟨r,ok,short⟩:=(H x).2.1
    refine ⟨(execute f r []).val,fw _ _ ok,?_⟩
    have h:=fc r []
    rw [List.length_nil,Nat.add_zero] at h
    have w : (execute f r []).val.length≤Cf*(r.length+1)^df := by omega
    have s:=after (A:=Cf) (b:=df) short
    calc (execute f r []).val.length≤Cf*(A+1)^df*(x.length+1)^(b*df) := w.trans s
      _≤_ := mono (by omega) (by omega)
  · rw [val]
    exact ((H x).2.2 _ (bw _ _ ok)).1
  · exact (tc x r).trans (mono (by omega) (by omega))

theorem voronoi_search_hard_iff {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ → ℝ}
    (pos : ∀ n,0<rate n) : SearchHard (VSearch ν rate) ↔ SearchHard (Search ν rate) :=
  ⟨transfer backward forward (fun _ _ h=>to_delaunay h) (fun _ _ h=>to_voronoi pos h),
    transfer forward backward (fun _ _ h=>to_voronoi pos h) (fun _ _ h=>to_delaunay h)⟩

theorem voronoi_mode_hard_iff {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    SearchHard (VModeSearch ν) ↔ SearchHard (ModeSearch ν) := by
  rw [vModeSearch_eq,modeSearch_eq]
  exact voronoi_search_hard_iff (fun _=>one_pos)

theorem gaussian_voronoi_search_np_hard (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VModeSearch PlanarGaussian.law) :=
  voronoi_mode_hard_iff.2 (HardnessTheorems.gaussian_mode_search_np_hard hard)

theorem gaussian_half (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VSearch PlanarGaussian.law (fun _=>1/2)) :=
  (voronoi_search_hard_iff (fun _=>by norm_num)).2 (HardnessTheorems.gaussian_half hard)

theorem radial_voronoi_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (VModeSearch ν) :=
  voronoi_mode_hard_iff.2 (HardnessTheorems.radial_mode_search_np_hard ν hm pos upper radial density tail hard)

theorem constant_factor_voronoi_search_np_hard (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (VSearch ν (fun _=>c)) :=
  (voronoi_search_hard_iff (fun _=>hc)).2
    (HardnessTheorems.constant_factor_search_np_hard ν hm pos upper radial density tail hc lc hard)

end MostLikelyDelaunay.VoronoiSearch
