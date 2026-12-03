-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.LocalCircumdisk
import MostLikelyDelaunay.ReadDecoder

namespace MostLikelyDelaunay.LocalFaces

open IncirclePolynomial LocalCircumdisk

def Outside (a b c x : Point) : Prop :=
  sqdist a (center a b c) ≤ sqdist x (center a b c)

def EmptyFace (S : Set Point) (a b c : Point) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ orient a b c ≠ 0 ∧ ∀ x ∈ S, Outside a b c x

theorem outside_iff (a b c x : Point) {w : ℝ} (ho : 0 < w*orient a b c) :
    Outside a b c x ↔ w*incircle a b c x ≤ 0 := by
  have hn : orient a b c ≠ 0 := by rintro e; simp [e] at ho
  obtain ⟨hb,hc⟩ := center_equidistant a b c hn
  rw [circle_power a b c x (center a b c) rfl hb hc,← mul_assoc]
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos ho.le (sub_nonpos.mpr h)
  · intro h
    by_contra lack
    exact h.not_gt (mul_pos ho (sub_pos.mpr (lt_of_not_ge lack)))

private theorem empty_iff_last (S : Set Point) (a b c d : Point) {w : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ho : 0 < w*orient a b c)
    (ext : ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ d → Outside a b c x) :
    EmptyFace S a b c ↔ w*incircle a b c d ≤ 0 := by
  have hn : orient a b c ≠ 0 := by rintro eq; simp [eq] at ho
  obtain ⟨bnd,cnd⟩ := center_equidistant a b c hn
  constructor
  · intro face
    exact (outside_iff _ _ _ _ ho).1 (face.2.2.2.2 d hd)
  · intro test
    refine ⟨ha,hb,hc,hn,?_⟩
    intro x hx
    by_cases ea : x=a
    · subst x; exact le_rfl
    by_cases eb : x=b
    · subst x; exact bnd.ge
    by_cases ec : x=c
    · subst x; exact cnd.ge
    by_cases ed : x=d
    · subst x; exact (outside_iff _ _ _ _ ho).2 test
    exact ext x hx ea eb ec ed

theorem four_faces (S : Set Point) (a b c d : Point) {w : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (o₁ : 0 < w*orient a b c) (o₂ : 0 < w*orient a c d)
    (o₃ : 0 < w*orient a b d) (o₄ : 0 < w*orient b c d)
    (ext : ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x) :
    let Δ := w*incircle a b c d
    (EmptyFace S a b c ↔ Δ ≤ 0) ∧ (EmptyFace S a c d ↔ Δ ≤ 0) ∧
    (EmptyFace S a b d ↔ 0 ≤ Δ) ∧ (EmptyFace S b c d ↔ 0 ≤ Δ) := by
  have acd : incircle a c d b = incircle a b c d := by unfold incircle orient; ring
  have abd : incircle a b d c = -incircle a b c d := by unfold incircle orient; ring
  have bcd : incircle b c d a = -incircle a b c d := by unfold incircle orient; ring
  refine ⟨empty_iff_last S a b c d ha hb hc hd o₁ (fun x hx na nb nc nd =>
    (ext x hx na nb nc nd).1),?_,?_,?_⟩
  · rw [empty_iff_last S a c d b ha hc hd hb o₂ (fun x hx na nc nd nb => (ext x hx na nb nc nd).2.1),acd]
  · rw [empty_iff_last S a b d c ha hb hd hc o₃ (fun x hx na nb nd nc => (ext x hx na nb nc nd).2.2.1),abd]
    simp
  · rw [empty_iff_last S b c d a hb hc hd ha o₄ (fun x hx nb nc nd na => (ext x hx na nb nc nd).2.2.2),bcd]
    simp

def byDiagonal (S : Set Point) (a b c d : Point) : Bool → Bool → Prop
  | true, false => EmptyFace S a b c
  | true, true => EmptyFace S a c d
  | false, false => EmptyFace S a b d
  | false, true => EmptyFace S b c d

theorem restrict_face {S T : Set Point} (hst : S ⊆ T) {a b c : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (face : EmptyFace T a b c) : EmptyFace S a b c :=
  ⟨ha,hb,hc,face.2.2.2.1,fun x hx => face.2.2.2.2 x (hst hx)⟩

theorem lost_face {S T : Set Point} (hst : S ⊆ T) {a b c : Point} (kept : EmptyFace S a b c)
    (lost : ¬ EmptyFace T a b c) (disk : circumdisk a b c ⊆ {x | normSq x < (11/10:ℝ)^2}) :
    ∃ x ∈ T, x ∉ S ∧ sqdist x (center a b c) < sqdist a (center a b c) ∧ normSq x < (11/10:ℝ)^2 := by
  by_contra! noWitness
  apply lost
  refine ⟨hst kept.1,hst kept.2.1,hst kept.2.2.1,kept.2.2.2.1,?_⟩
  intro x hx
  by_cases hS : x ∈ S
  · exact kept.2.2.2.2 x hS
  · change sqdist a (center a b c) ≤ sqdist x (center a b c)
    by_contra! inside
    exact (noWitness x hx hS inside).not_gt (disk inside.le)

private theorem selected_diagonal {S : Set Point} {a b c d : Point} {Δ : ℝ} (hn : Δ ≠ 0)
    (faces : (EmptyFace S a b c ↔ Δ ≤ 0) ∧ (EmptyFace S a c d ↔ Δ ≤ 0) ∧
      (EmptyFace S a b d ↔ 0 ≤ Δ) ∧ (EmptyFace S b c d ↔ 0 ≤ Δ)) (diag side : Bool) :
    byDiagonal S a b c d diag side ↔ diag = decide (Δ < 0) := by
  obtain ⟨abc,acd,abd,bcd⟩ := faces
  rcases lt_or_gt_of_ne hn with h | h <;> cases diag <;> cases side <;>
    simp [byDiagonal,abc,acd,abd,bcd,h,h.le,h.not_ge,h.not_gt]

private theorem restrict_diagonal {S T : Set Point} {a b c d : Point} (hst : S ⊆ T)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (diag side : Bool)
    (full : byDiagonal T a b c d diag side) : byDiagonal S a b c d diag side := by
  cases diag <;> cases side
  · exact restrict_face hst ha hb hd full
  · exact restrict_face hst hb hc hd full
  · exact restrict_face hst ha hb hc full
  · exact restrict_face hst ha hc hd full

private theorem read_survivor {S T : Set Point} {a b c d : Point} (hst : S ⊆ T)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) {pick : Bool}
    (chosen : ∀ diag side, byDiagonal S a b c d diag side ↔ diag=pick)
    (seen : Bool → Bool → Bool)
    (read : ∀ diag side, seen diag side = true ↔ byDiagonal T a b c d diag side)
    (survives : ∃ side, byDiagonal T a b c d pick side) : ReadDecoder.cellSign seen = some pick := by
  rw [ReadDecoder.cellSign_eq]
  have other (side) : seen (!pick) side = false := by
    cases eq : seen (!pick) side with
    | false => rfl
    | true =>
      have v := (chosen _ _).1 (restrict_diagonal hst ha hb hc hd _ _ ((read _ _).1 eq))
      cases pick <;> contradiction
  obtain ⟨side,h⟩ := survives
  have yes := (read _ _).2 h
  constructor
  · cases side <;> simp_all
  · rw [other,other]; rfl

theorem read_or_near {S T : Set Point} (hst : S ⊆ T) (a b c d : Point) {w : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (o₁ : 0 < w*orient a b c) (o₂ : 0 < w*orient a c d)
    (o₃ : 0 < w*orient a b d) (o₄ : 0 < w*orient b c d)
    (ext : ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x)
    (hn : w*incircle a b c d ≠ 0)
    (diskAC : circumdisk a b c ⊆ {x | normSq x < (11/10:ℝ)^2})
    (diskBD : circumdisk a b d ⊆ {x | normSq x < (11/10:ℝ)^2})
    (seen : Bool → Bool → Bool)
    (read : ∀ diag side, seen diag side = true ↔ byDiagonal T a b c d diag side) :
    ReadDecoder.cellSign seen = some (decide (w*incircle a b c d < 0)) ∨
      ∃ x ∈ T, x ∉ S ∧ normSq x < (11/10:ℝ)^2 := by
  let pick := decide (w*incircle a b c d < 0)
  have chose := selected_diagonal hn (four_faces S a b c d ha hb hc hd o₁ o₂ o₃ o₄ ext)
  by_cases surv : ∃ side, byDiagonal T a b c d pick side
  · exact Or.inl (read_survivor hst ha hb hc hd chose seen read surv)
  · right
    have lost : ¬ byDiagonal T a b c d pick false := fun h => surv ⟨false,h⟩
    have prior : byDiagonal S a b c d pick false := (chose pick false).2 rfl
    cases eq : pick with
    | false =>
      rw [eq] at prior lost
      obtain ⟨x,hx,hs,_,rad⟩ := lost_face hst prior lost diskBD
      exact ⟨x,hx,hs,rad⟩
    | true =>
      rw [eq] at prior lost
      obtain ⟨x,hx,hs,_,rad⟩ := lost_face hst prior lost diskAC
      exact ⟨x,hx,hs,rad⟩

noncomputable def labelledTriangles {L : Type*} [DecidableEq L] (loc : L → Point) (sites : Finset L) :
    Finset (Finset L) := by
  classical
  exact sites.powerset.filter (fun F => F.card = 3 ∧ ∃ (z : Point) (R₂ : ℝ),
    (∀ i ∈ F, sqdist (loc i) z = R₂) ∧ ∀ i ∈ sites, R₂ ≤ sqdist (loc i) z)

theorem mem_triangle {L : Type*} [DecidableEq L] (loc : L → Point) (S : Finset L)
    {a b c : L} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ho : orient (loc a) (loc b) (loc c) ≠ 0) :
    {a,b,c} ∈ labelledTriangles loc S ↔ EmptyFace (loc '' (S : Set L)) (loc a) (loc b) (loc c) := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [orient] at ho
  have ac : a ≠ c := by rintro rfl; simp [orient] at ho
  have bc : b ≠ c := by rintro rfl; apply ho; unfold orient; ring
  have sz : ({a,b,c} : Finset L).card = 3 := by simp [ab,ac,bc,Finset.card_insert_of_notMem]
  have hsg : 0 < orient (loc a) (loc b) (loc c) * orient (loc a) (loc b) (loc c) := mul_self_pos.mpr ho
  have hsub : ({a,b,c} : Finset L) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  rw [labelledTriangles,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨_,_,z,R₂,bound,empty⟩
    have rA := bound a (by simp)
    have rB := bound b (by simp)
    have rC := bound c (by simp)
    refine ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,⟨c,hc,rfl⟩,ho,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    apply (outside_iff _ _ _ _ hsg).2
    rw [circle_power _ _ _ _ z rA rB rC,← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hsg.le (sub_nonpos.mpr (empty i hi))
  · intro face
    let z := center (loc a) (loc b) (loc c)
    obtain ⟨eqB,eqC⟩ := center_equidistant (loc a) (loc b) (loc c) ho
    refine ⟨hsub,sz,z,sqdist (loc a) z,?_,fun i hi => face.2.2.2.2 (loc i) ⟨i,hi,rfl⟩⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact eqB
    · exact eqC

theorem labelled_queries {L : Type*} [DecidableEq L] (loc : L → Point) (S : Finset L)
    (v : Fin 4 → L) (mem : ∀ i, v i ∈ S)
    (o₁ : orient (loc (v 0)) (loc (v 1)) (loc (v 2)) ≠ 0)
    (o₂ : orient (loc (v 0)) (loc (v 2)) (loc (v 3)) ≠ 0)
    (o₃ : orient (loc (v 0)) (loc (v 1)) (loc (v 3)) ≠ 0)
    (o₄ : orient (loc (v 1)) (loc (v 2)) (loc (v 3)) ≠ 0) (diag side : Bool) :
    ReadDecoder.labelledFace v diag side ∈ labelledTriangles loc S ↔
      byDiagonal (loc '' (S : Set L)) (loc (v 0)) (loc (v 1)) (loc (v 2)) (loc (v 3)) diag side := by
  cases diag <;> cases side
  · exact mem_triangle loc S (mem 0) (mem 1) (mem 3) o₃
  · exact mem_triangle loc S (mem 1) (mem 2) (mem 3) o₄
  · exact mem_triangle loc S (mem 0) (mem 1) (mem 2) o₁
  · exact mem_triangle loc S (mem 0) (mem 2) (mem 3) o₂

theorem labelled_read_or_near {L : Type*} [DecidableEq L] (loc : L → Point) {S T : Finset L}
    (hst : S ⊆ T) (v : Fin 4 → L) (mem : ∀ i, v i ∈ S) {w : ℝ} :
    let a := loc (v 0)
    let b := loc (v 1)
    let c := loc (v 2)
    let d := loc (v 3)
    0 < w*orient a b c → 0 < w*orient a c d → 0 < w*orient a b d → 0 < w*orient b c d →
    (∀ x ∈ loc '' (S : Set L), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x) →
    w*incircle a b c d ≠ 0 →
    circumdisk a b c ⊆ {x | normSq x < (11/10:ℝ)^2} →
    circumdisk a b d ⊆ {x | normSq x < (11/10:ℝ)^2} →
      ReadDecoder.cellSign (fun diag side => decide (ReadDecoder.labelledFace v diag side ∈ labelledTriangles loc T)) =
        some (decide (w*incircle a b c d < 0)) ∨ ∃ i ∈ T, i ∉ S ∧ normSq (loc i) < (11/10:ℝ)^2 := by
  intro a b c d o₁ o₂ o₃ o₄ ext hn d₁ d₂
  have inc : loc '' (S : Set L) ⊆ loc '' (T : Set L) := Set.image_mono hst
  have m (i) : loc (v i) ∈ loc '' (S : Set L) := ⟨v i,mem i,rfl⟩
  have nz {x : ℝ} (hx : 0 < w*x) : x ≠ 0 := by rintro rfl; simp at hx
  have read := labelled_queries loc T v (fun i => hst (mem i)) (nz o₁) (nz o₂) (nz o₃) (nz o₄)
  apply (read_or_near inc a b c d (m 0) (m 1) (m 2) (m 3) o₁ o₂ o₃ o₄ ext hn d₁ d₂
    (fun diag side => decide (ReadDecoder.labelledFace v diag side ∈ labelledTriangles loc T))
    (fun diag side => by simpa only [decide_eq_true_eq] using read diag side)).imp_right
  rintro ⟨_,⟨i,hi,rfl⟩,hS,near⟩
  exact ⟨i,hi,fun his => hS ⟨i,his,rfl⟩,near⟩

theorem read_consistent {S T : Set Point} (hst : S ⊆ T) (a b c d : Point) {w : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (o₁ : 0 < w*orient a b c) (o₂ : 0 < w*orient a c d)
    (o₃ : 0 < w*orient a b d) (o₄ : 0 < w*orient b c d)
    (ext : ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x)
    (hn : w*incircle a b c d ≠ 0) (seen : Bool → Bool → Bool)
    (read : ∀ diag side, seen diag side = true ↔ byDiagonal T a b c d diag side)
    {z : Bool} (result : ReadDecoder.cellSign seen = some z) : z = decide (w*incircle a b c d < 0) := by
  have found := ((ReadDecoder.cellSign_eq _ _).1 result).1
  have existsSide : ∃ side, seen z side = true := by
    by_cases h : seen z false = true
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa [h] using found⟩
  obtain ⟨side,hs⟩ := existsSide
  have face := restrict_diagonal hst ha hb hc hd z side ((read z side).1 hs)
  exact (selected_diagonal hn (four_faces S a b c d ha hb hc hd o₁ o₂ o₃ o₄ ext) z side).1 face

theorem labelled_read_consistent {L : Type*} [DecidableEq L] (loc : L → Point) {S T : Finset L}
    (hst : S ⊆ T) (v : Fin 4 → L) (mem : ∀ i, v i ∈ S) {w : ℝ} :
    let a := loc (v 0)
    let b := loc (v 1)
    let c := loc (v 2)
    let d := loc (v 3)
    0 < w*orient a b c → 0 < w*orient a c d → 0 < w*orient a b d → 0 < w*orient b c d →
    (∀ x ∈ loc '' (S : Set L), x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      Outside a b c x ∧ Outside a c d x ∧ Outside a b d x ∧ Outside b c d x) →
    w*incircle a b c d ≠ 0 →
    ∀ z, ReadDecoder.cellSign (fun diag side => decide (ReadDecoder.labelledFace v diag side ∈ labelledTriangles loc T)) =
      some z → z = decide (w*incircle a b c d < 0) := by
  intro a b c d o₁ o₂ o₃ o₄ ext hn z result
  have inc : loc '' (S : Set L) ⊆ loc '' (T : Set L) := Set.image_mono hst
  have m (i) : loc (v i) ∈ loc '' (S : Set L) := ⟨v i,mem i,rfl⟩
  have nz {x : ℝ} (hx : 0 < w*x) : x ≠ 0 := by rintro rfl; simp at hx
  have read := labelled_queries loc T v (fun i => hst (mem i)) (nz o₁) (nz o₂) (nz o₃) (nz o₄)
  exact read_consistent inc a b c d (m 0) (m 1) (m 2) (m 3) o₁ o₂ o₃ o₄ ext hn _
    (fun diag side => by simpa only [decide_eq_true_eq] using read diag side) result

end MostLikelyDelaunay.LocalFaces
