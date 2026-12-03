-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HardnessCore
import MostLikelyDelaunay.HullBudgetJitter
import MostLikelyDelaunay.HullCyclic
import MostLikelyDelaunay.HullSpec
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.DictPoint
import MostLikelyDelaunay.Parse

namespace MostLikelyDelaunay.HullHardnessWords
open MeasureTheory IncirclePolynomial WordMachine LayoutCode RationalMachine
open HullAntiConcentration HullJitterCoupling HullBudgetJitter HullSpec
open scoped DictPrimitives

abbrev Site := (ℚ×ℚ)×ℚ

def queryWord (ss : List Site) : Word := enc ss

def ValidQuery (ss : List Site) : Prop := ∀ s∈ss,0<s.2

theorem prod_injective {α β : Type} [Rep α] [Rep β] (a : Function.Injective (@enc α _))
    (b : Function.Injective (@enc β _)) : Function.Injective (@enc (α×β) _) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have s:=SiteLookup.split h
  exact Prod.ext (a s.1) (b s.2)

theorem site_injective : Function.Injective (@enc Site _) :=
  prod_injective (prod_injective DictPoint.ratInj DictPoint.ratInj) DictPoint.ratInj

theorem query_injective : Function.Injective queryWord :=
  LayoutFaces.bank_inj _ site_injective

noncomputable def decodeQuery (q : Word) : Option (List Site) :=
  open Classical in if h : ∃ ss,queryWord ss=q then some h.choose else none

theorem decodeQuery_query (ss : List Site) : decodeQuery (queryWord ss)=some ss := by
  unfold decodeQuery
  split
  · rename_i h
    exact congrArg some (query_injective h.choose_spec)
  · rename_i h
    exact absurd ⟨ss,rfl⟩ h

theorem eq_of_decodeQuery {q : Word} {ss : List Site} (h : decodeQuery q=some ss) : q=queryWord ss := by
  unfold decodeQuery at h
  split at h
  · rename_i e
    rw [←Option.some.inj h]
    exact e.choose_spec.symm
  · cases h

private theorem record_pos (w : Word) : 1≤(TMRegisterScan.record w).length := by
  cases w <;> simp [TMRegisterScan.record]

theorem length_le_query (ss : List Site) : ss.length≤(queryWord ss).length := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    have e : queryWord (s::ss)=TMRegisterScan.record (enc s)++queryWord ss := rfl
    rw [e,List.length_append,List.length_cons]
    have:=record_pos (enc s)
    omega

def decodeReply (r : Word) : Option (List ℕ) := Words.parse r

theorem decodeReply_encode (ls : List ℕ) : decodeReply (Words.encode ls)=some ls := by
  rw [decodeReply,←Words.read_value]
  exact Words.read_encode ls

def labelSet (n : ℕ) (ls : List ℕ) : Finset (Fin n) := Finset.univ.filter fun k=>k.val∈ls

def Traversal (n : ℕ) (xs ys : List (Fin n)) : Prop := ys=xs.reverse ∨ ∃ k : ℕ,ys=xs.rotate k

abbrev Loop (n : ℕ) := Quot (Traversal n)

def loop {n : ℕ} (xs : List (Fin n)) : Loop n := Quot.mk _ xs

def Realizes {n : ℕ} (p : Fin n → Point) (h : Loop n) : Prop :=
  ∃ xs,loop xs=h ∧ HullCyclic.supported p xs

def readCandidates (m : ℕ) (ls : List ℕ) : Finset (Fin m) := Finset.univ.filter fun i=>m+3+i.val∈ls

def setCandidates {n : ℕ} (m : ℕ) (L : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i=>∃ k∈L,k.val=m+3+i.val

private theorem traversal_perm {n : ℕ} {xs ys : List (Fin n)} (h : Traversal n xs ys) : ys.Perm xs := by
  rcases h with rfl | ⟨k,rfl⟩
  · exact List.reverse_perm xs
  · exact List.rotate_perm xs k

def loopCandidates {n : ℕ} (m : ℕ) : Loop n → Finset (Fin m) :=
  Quot.lift (fun xs=>readCandidates m (xs.map Fin.val)) (by
    intro xs ys h
    ext i
    simp only [readCandidates,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ((traversal_perm h).map Fin.val).mem_iff.symm)

theorem loopCandidates_loop {n : ℕ} (m : ℕ) (xs : List (Fin n)) :
    loopCandidates m (loop xs)=readCandidates m (xs.map Fin.val) := rfl

theorem candidates_independent {n : ℕ} (m : ℕ) {xs ys : List (Fin n)} (h : loop xs=loop ys) :
    readCandidates m (xs.map Fin.val)=readCandidates m (ys.map Fin.val) := by
  rw [←loopCandidates_loop,←loopCandidates_loop,h]

theorem setCandidates_labelSet {n m : ℕ} (hn : 2*m+3≤n) (ls : List ℕ) :
    setCandidates m (labelSet n ls)=readCandidates m ls := by
  ext i
  simp only [setCandidates,readCandidates,labelSet,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,hk,e⟩
    rw [←e];exact hk
  · intro h
    have lt : m+3+i.val<n := by have:=i.isLt;omega
    exact ⟨⟨_,lt⟩,h,rfl⟩

def centreOf (ss : List Site) (k : Fin ss.length) : Point := castP ss[k].1

noncomputable def scaleOf (ss : List Site) (k : Fin ss.length) : ℝ := ((ss[k].2 : ℚ) : ℝ)

noncomputable def draws (n : ℕ) : Measure (Fin n → Point) := Measure.pi (fun _ : Fin n=>standardPair)

noncomputable def points (ss : List Site) (z : Fin ss.length → Point) : Fin ss.length → Point :=
  site (centreOf ss) (scaleOf ss) z

noncomputable def labelProb (ss : List Site) (L : Finset (Fin ss.length)) : ℝ :=
  (draws ss.length).real {z | labelsAre (points ss z) L}

noncomputable def boundaryProb (ss : List Site) (h : Loop ss.length) : ℝ :=
  (draws ss.length).real {z | Realizes (points ss z) h}

def LabelMode (ss : List Site) (L : Finset (Fin ss.length)) : Prop :=
  ∀ L',labelProb ss L'≤labelProb ss L

def BoundaryMode (ss : List Site) (h : Loop ss.length) : Prop :=
  ∀ h',boundaryProb ss h'≤boundaryProb ss h

def HullLabelSearch : HardnessCore.Relation := fun q r=>
  ∃ (ss : List Site) (ls : List ℕ),decodeQuery q=some ss ∧ ValidQuery ss ∧
    decodeReply r=some ls ∧ (∀ l∈ls,l<ss.length) ∧ LabelMode ss (labelSet ss.length ls)

def HullBoundarySearch : HardnessCore.Relation := fun q r=>
  ∃ (ss : List Site) (xs : List (Fin ss.length)),decodeQuery q=some ss ∧ ValidQuery ss ∧
    decodeReply r=some (xs.map Fin.val) ∧ BoundaryMode ss (loop xs)

theorem labelMode_exists (ss : List Site) : ∃ L,LabelMode ss L := by
  obtain ⟨L,-,h⟩:=Finset.exists_max_image Finset.univ (labelProb ss) Finset.univ_nonempty
  exact ⟨L,fun L'=>h L' (Finset.mem_univ _)⟩

def listOf {n : ℕ} (L : Finset (Fin n)) : List ℕ := ((List.finRange n).filter fun k=>decide (k∈L)).map Fin.val

theorem labelSet_listOf {n : ℕ} (L : Finset (Fin n)) : labelSet n (listOf L)=L := by
  ext k
  simp only [labelSet,listOf,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_map,
    List.mem_filter,List.mem_finRange,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,e⟩
    rw [←Fin.ext e];exact hj
  · intro h;exact ⟨k,h,rfl⟩

theorem listOf_lt {n : ℕ} (L : Finset (Fin n)) : ∀ l∈listOf L,l<n := by
  intro l hl
  obtain ⟨j,-,rfl⟩:=List.mem_map.1 hl
  exact j.isLt

theorem listOf_length {n : ℕ} (L : Finset (Fin n)) : (listOf L).length≤n := by
  unfold listOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

theorem boundaryMode_exists (ss : List Site) :
    ∃ xs : List (Fin ss.length),xs.length≤ss.length ∧ BoundaryMode ss (loop xs) := by
  let s : Set (List (Fin ss.length)) := {xs | xs.length≤ss.length}
  have fin : s.Finite := by
    have e : s=Set.range (fun v : (k : Fin (ss.length+1))×(Fin k.val → Fin ss.length)=>List.ofFn v.2) := by
      ext xs
      constructor
      · intro h
        exact ⟨⟨⟨xs.length,Nat.lt_succ_of_le h⟩,fun i=>xs[i]⟩,List.ofFn_getElem⟩
      · rintro ⟨⟨k,v⟩,rfl⟩
        change (List.ofFn v).length≤ss.length
        rw [List.length_ofFn]
        exact Nat.le_of_lt_succ k.isLt
    rw [e]
    exact Set.finite_range _
  obtain ⟨xs,hxs,best⟩:=Set.exists_max_image s (fun xs=>boundaryProb ss (loop xs)) fin ⟨[],Nat.zero_le _⟩
  refine ⟨xs,hxs,fun h=>?_⟩
  by_cases e : ∃ ys,ys∈s ∧ loop ys=h
  · obtain ⟨ys,hys,rfl⟩:=e
    exact best ys hys
  · have empty : {z | Realizes (points ss z) h}=∅ := by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨ys,hy,sup⟩
      have len:=sup.2.1.length_le_card
      rw [Fintype.card_fin] at len
      exact e ⟨ys,len,hy⟩
    change (draws ss.length).real {z | Realizes (points ss z) h}≤_
    rw [empty,measureReal_empty]
    exact measureReal_nonneg

private theorem width_le (vs : List ℕ) (M : ℕ) (h : ∀ v∈vs,v≤M) :
    FaceCost.width vs≤vs.length*(M+1)+1 :=
  FaceCost.listWidth_bound vs M fun v hv=>by
    change v.bits.length≤M
    rw [Nat.size_eq_bits_len]
    have s : v.size≤v := Nat.size_le.mpr Nat.lt_two_pow_self
    exact s.trans (h v hv)

theorem encode_length_bound (vs : List ℕ) (M : ℕ) (h : ∀ v∈vs,v≤M) :
    (Words.encode vs).length≤2*(vs.length*(M+1)+1) :=
  (Words.encode_length_le vs).trans (Nat.mul_le_mul_left 2 (width_le vs M h))

theorem sites_length (I : HullInstance) : I.sites.length=2*I.m+4 := by
  simp only [HullInstance.sites,HullInstance.vertexSites,HullInstance.candidateSites,
    List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]
  omega

theorem sites_valid {a : List ℕ} {T : ℕ} {I : HullInstance} (spec : HullInstanceSpec a T I) :
    ValidQuery I.sites := by
  have tp : 0<I.tau := by
    rw [spec.tau];unfold HullJitterBits.jitter;positivity
  intro s hs
  unfold HullInstance.sites at hs
  rcases List.mem_append.1 hs with h | h
  · rcases List.mem_append.1 h with h | h
    · unfold HullInstance.vertexSites at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j,-,rfl⟩:=List.mem_map.1 h
        exact tp
      · rcases List.mem_cons.1 h with rfl | h
        · exact tp
        · rw [List.mem_singleton.1 h];exact tp
    · unfold HullInstance.candidateSites at h
      obtain ⟨i,hi,rfl⟩:=List.mem_map.1 h
      exact spec.scale_pos i (List.mem_range.1 hi)
  · rw [List.mem_singleton.1 h]
    show (0:ℚ)<1
    norm_num

end MostLikelyDelaunay.HullHardnessWords
