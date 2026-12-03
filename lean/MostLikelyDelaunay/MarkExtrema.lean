-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.GuardCost

namespace MostLikelyDelaunay.MarkExtrema
open LayoutCode LayoutLists BinaryOps SiteFractions
open WordMachine CompileLists CompilePair

def leF : Op (Frac×Frac) Bool :=
  let l:=anum (mnum native fst.L.L snd.R) (mnum native snd.L.R fst.R)
  let r:=anum (mnum native fst.L.R snd.R) (mnum native snd.L.L fst.R)
  (l.pair r).comp leOp

theorem leF_val (a b : Frac) (ha : proper a) (hb : proper b) :
    leF.val (a,b)=decide (val a≤val b) := by
  change decide (a.1.1.n*b.2.n+b.1.2.n*a.2.n≤a.1.2.n*b.2.n+b.1.1.n*a.2.n)=_
  have pa : 0<(a.2.n:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero ha
  have pb : 0<(b.2.n:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hb
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,val,div_le_div_iff₀ pa pb,sub_mul]
  rw [←Nat.cast_le (α:=ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

def maxF : Op (Frac×Frac) Frac := choose leF snd fst

theorem maxF_val (a b : Frac) (ha : proper a) (hb : proper b) :
    proper (maxF.val (a,b)) ∧ val (maxF.val (a,b))=max (val a) (val b) := by
  change proper (if leF.val (a,b) then b else a) ∧ val (if leF.val (a,b) then b else a)=_
  rw [leF_val a b ha hb]
  by_cases h:val a≤val b <;> simp [h,ha,hb,max_def]

private def foldStep := ForestWalkCore.feed join maxF.tm
private def maxTwo (a b : Frac) := maxF.val (a,b)

private theorem step (a b : Frac) : (execute foldStep (enc a) (enc b)).val=enc (maxTwo a b) := by
  rw [foldStep,ForestWalkCore.fed,join_ok]; exact maxF.run (a,b)

private theorem oneOf (xs : List Frac) (s : Frac) : xs.foldl maxTwo s=s ∨ xs.foldl maxTwo s∈xs := by
  induction xs generalizing s with
  | nil=>exact .inl rfl
  | cons a xs ih=>
    rcases ih (maxTwo s a) with e|h
    · rw [List.foldl_cons,e]
      change (if leF.val (s,a) then a else s)=s ∨ _;split <;> simp_all [maxTwo,maxF,choose,fst,snd]
    · exact .inr (.tail _ h)

def maxFold : Op (Frac×List Frac) Frac where
  val x:=x.2.foldl maxTwo x.1
  tm:=Fold.machine foldStep (.times (.k 3) (.plus .var (.k 1)))
  run x:=by
    obtain ⟨a,xs⟩:=x
    apply Fold.exact_fold enc enc maxTwo foldStep _ step
    intro pre rest he
    have bound : (enc (pre.foldl maxTwo a)).length≤(enc a).length+(pack enc pre).length := by
      rcases oneOf pre a with e|h
      · rw [e];omega
      · obtain ⟨l,r,hs⟩:=List.mem_iff_append.mp h
        have w:=congrArg (fun s : List Frac=>(pack enc s).length) hs
        simp only [pack_append,List.length_append] at w
        change _=(pack enc l).length+(pairWord (enc _) (pack enc r)).length at w
        rw [PackedBase.pair_size] at w;omega
    change (pairWord (enc (pre.foldl maxTwo a)) (pack enc rest)).length ≤
      3*((pairWord (enc a) (pack enc xs)).length+xs.length+1)
    change xs=pre++rest at he
    rw [PackedBase.pair_size,PackedBase.pair_size,he,pack_append,List.length_append]
    omega

private theorem max_read (xs : List Frac) (a : Frac) (ha : proper a) (h : ∀ p∈xs,proper p) :
    proper (xs.foldl maxTwo a) ∧ val (xs.foldl maxTwo a)=xs.foldl (fun m p=>max m (val p)) (val a) := by
  induction xs generalizing a with
  | nil=>exact ⟨ha,rfl⟩
  | cons p ps ih=>
    obtain ⟨ok,eq⟩:=maxF_val a p ha (h _ (.head _))
    simpa only [List.foldl_cons,maxTwo,eq] using ih (maxTwo a p) ok (fun v hv=>h _ (.tail _ hv))

def absolute : Op Frac Frac := choose (((konst (whole 0 0)).pair var).comp leF) var (negF var)
theorem absolute_val (x : Frac) (h : proper x) : proper (absolute.val x) ∧ val (absolute.val x)=|val x| := by
  change proper (if leF.val (whole 0 0,x) then x else (negF var).val x) ∧ val (if leF.val (whole 0 0,x) then x else (negF var).val x)=_
  rw [leF_val _ _ (whole_ok 0 0) h]
  simp only [whole_val, Nat.cast_zero,sub_zero,decide_eq_true_eq]
  split_ifs with sg
  · exact ⟨h,(abs_of_nonneg sg).symm⟩
  · exact ⟨h,(neg_val _ _).trans (abs_of_neg (lt_of_not_ge sg)).symm⟩

def mag : Op XY Frac := ((fst.comp absolute).pair (snd.comp absolute)).comp maxF
theorem mag_val (x : XY) (h:good x) : proper (mag.val x) ∧ val (mag.val x)=GuardCost.mag (xy x) := by
  obtain ⟨ha,ea⟩:=absolute_val x.1 h.1
  obtain ⟨hb,eb⟩:=absolute_val x.2 h.2
  obtain ⟨ok,eq⟩:=maxF_val (absolute.val x.1) (absolute.val x.2) ha hb
  exact ⟨ok,eq.trans (congrArg₂ max ea eb)⟩

def width : Op (List XY×List XY) Frac :=
  let mags:=app.comp (OpMap mag)
  let high:=((konst (whole 0 0)).pair mags).comp maxFold
  addF native high (konst (whole 1 0))

private theorem combine (xs : List ℚ) (m : ℚ) (hm : 0≤m) :
    xs.foldl max m=max m (GuardCost.maximum xs) := by
  induction xs generalizing m with
  | nil=>simp [GuardCost.maximum,hm]
  | cons x xs ih=>
    rw [List.foldl_cons,ih _ (hm.trans (le_max_left ..)),max_assoc];rfl

theorem width_val (xs cs : List XY) (h : ∀ p∈xs++cs,good p) :
    proper (width.val (xs,cs)) ∧ val (width.val (xs,cs))=
      GuardTriangle.halfWidth ((xs.map xy).toFinset∪(cs.map xy).toFinset) := by
  let ls:=(xs++cs).map mag.val
  have goodM (p) (hp:p∈ls) : proper p := by
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp; exact (mag_val a (h a ha)).1
  obtain ⟨hp,ep⟩:=max_read ls (whole 0 0) (whole_ok 0 0) goodM
  let high := ((konst (whole 0 0)).pair (app.comp (OpMap mag))).comp maxFold
  have val0 : val (high.val (xs,cs))=GuardCost.maximum (((xs++cs).map xy).map GuardCost.mag) := by
    change val (ls.foldl maxTwo (whole 0 0))=_
    rw [ep,←List.foldl_map]
    have mapE : ls.map val=((xs++cs).map xy).map GuardCost.mag := by
      simp only [ls,List.map_map,Function.comp_def]
      exact List.map_congr_left fun z hz=>(mag_val z (h z hz)).2
    rw [mapE]
    have hz (rs : List ℚ) : 0≤GuardCost.maximum rs := by
      induction rs with
      | nil=>exact le_rfl
      | cons a rs ih=>exact ih.trans (le_max_right ..)
    rw [combine _ (val (whole 0 0)) (by simp),max_eq_right (by simpa only [whole_val,Nat.cast_zero,sub_zero] using hz (((xs++cs).map xy).map GuardCost.mag))]
  have ok : proper (high.val (xs,cs)):=hp
  change proper ((addF native high (konst (whole 1 0))).val (xs,cs)) ∧ _
  refine ⟨(add_ok ..).2 ⟨ok,whole_ok 1 0⟩,?_⟩
  change val ((addF native high (konst (whole 1 0))).val (xs,cs))=_
  rw [add_val native high (konst (whole 1 0)) (xs,cs) ok (whole_ok 1 0),val0]
  change _+val (whole 1 0)=_
  simpa only [GuardCost.half,whole_val,Nat.cast_one,Nat.cast_zero,sub_zero,List.toFinset_append,List.map_append]
    using GuardCost.half_val ((xs++cs).map xy)

end MostLikelyDelaunay.MarkExtrema
