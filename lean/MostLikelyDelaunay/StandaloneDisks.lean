-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryObservation

namespace MostLikelyDelaunay.StandaloneDisks

open IncirclePolynomial LocalCircumdisk LocalFaces ReadDecoder CellRealization
open GeometryLabels GeometryArea StabilityBounds

theorem sqdist_sub (x z o : Point) : LocalCircumdisk.sqdist (x - o) (z - o) = LocalCircumdisk.sqdist x z := by
  unfold LocalCircumdisk.sqdist
  rw [sub_sub_sub_cancel_right]

private theorem inc_sub (a b c d o : Point) : incircle (a-o) (b-o) (c-o) (d-o) = incircle a b c d := by
  simpa only [sub_eq_add_neg] using DecisionPerturbation.translated a b c d (-o)

noncomputable def selected (c : Cell) (P : Fin 4 → Point) : Bool :=
  decide (-hand c * incircle (P 0) (P 1) (P 2) (P 3) < 0)

private theorem diagonal_choice {S : Set Point} {a b c d : Point} {Δ : ℝ} (hn : Δ ≠ 0)
    (faces : (EmptyFace S a b c ↔ Δ ≤ 0) ∧ (EmptyFace S a c d ↔ Δ ≤ 0) ∧
      (EmptyFace S a b d ↔ 0 ≤ Δ) ∧ (EmptyFace S b c d ↔ 0 ≤ Δ)) (diag side : Bool) :
    byDiagonal S a b c d diag side ↔ diag = decide (Δ < 0) := by
  obtain ⟨abc,acd,abd,bcd⟩ := faces
  rcases lt_or_gt_of_ne hn with h | h <;> cases diag <;> cases side <;>
    simp [byDiagonal,abc,acd,abd,bcd,h,h.le,h.not_ge,h.not_gt]

theorem local_disks {xs : List GridCurves.Point} {c : Cell} (chart : Chart xs c)
    (par : 0 < c.t ∧ c.t < 1/4) (world : Label xs → Point) (S : Finset (Label xs))
    (mem : ∀ i, chart.vertex i ∈ S)
    (keep : StabilityFaces.Preserves (fun i : S => GridCurves.realPoint (xs.get i.val))
      (fun i : S => world i.val))
    {h : ℝ} (bound : h ≤ 1/800) (fine : h ≤ (c.t:ℝ)/800)
    (small : ∀ i, radius (world (chart.vertex i) - GridCurves.realPoint (site c i)) ≤ h) :
    let o := LatticePacking.centre c.pos
    let v := chart.vertex
    (∀ a b k : Fin 4, a ≠ b → a ≠ k → b ≠ k → ∀ (z : Point) (R₂ : ℝ),
      LocalCircumdisk.sqdist (world (v a)) z = R₂ → LocalCircumdisk.sqdist (world (v b)) z = R₂ →
      LocalCircumdisk.sqdist (world (v k)) z = R₂ →
      ∀ y, LocalCircumdisk.sqdist y z ≤ R₂ → LocalCircumdisk.sqdist y o < (11/10:ℝ)^2) ∧
    (incircle (world (v 0)) (world (v 1)) (world (v 2)) (world (v 3)) ≠ 0 →
      (∀ diag side, labelledFace v diag side ∈ labelledTriangles world S ↔
        diag = selected c (fun i => world (v i))) ∧
      (∀ side, labelledFace v (selected c (fun i => world (v i))) side ∉
          labelledTriangles world Finset.univ →
        ∃ i ∉ S, LocalCircumdisk.sqdist (world i) o < (11/10:ℝ)^2)) := by
  classical
  intro o v
  let base (i : Label xs) := GridCurves.realPoint (xs.get i)
  let P (i : Label xs) : Point := world i - o
  let quartet (i : Fin 4) := P (v i)
  have reads (i) : base (v i) - o = centered c i := by
    change GridCurves.realPoint (xs.get (chart.vertex i)) - _ = _; rw [chart.reads]; rfl
  have near (i) : radius (quartet i - centered c i) ≤ h := by
    have e : quartet i - centered c i = world (v i) - GridCurves.realPoint (site c i) := by
      simp only [quartet,P,centered,o]; abel
    rw [e]; exact small i
  have geom := GeometryRead.triple par quartet bound fine near
  have ht : 0 < (c.t:ℝ) := by exact_mod_cast par.1

  have tri_disk (m : Fin 4) (z : Point) (R₂ : ℝ)
      (h₁ : LocalCircumdisk.sqdist (world (v (tri m).1)) z = R₂)
      (h₂ : LocalCircumdisk.sqdist (world (v (tri m).2.1)) z = R₂)
      (h₃ : LocalCircumdisk.sqdist (world (v (tri m).2.2)) z = R₂)
      (y : Point) (hy : LocalCircumdisk.sqdist y z ≤ R₂) :
      LocalCircumdisk.sqdist y o < (11/10:ℝ)^2 := by
    have weak := base_area c par m
    have mag : (c.t:ℝ) ≤ |area (centered c) m| := by
      rcases hand_cases c with e | e <;> rw [e] at weak
      · linarith [neg_le_abs (area (centered c) m)]
      · linarith [le_abs_self (area (centered c) m)]
    have pt (i : Fin 4) : centered c i + (quartet i - centered c i) = world (v i) - o := by
      simp only [quartet,P]; abel
    exact perturbed_disk (u := h) (r := (c.t:ℝ)) (R₂ := R₂)
      (centered c (tri m).1) (centered c (tri m).2.1) (centered c (tri m).2.2)
      (quartet (tri m).1 - centered c (tri m).1) (quartet (tri m).2.1 - centered c (tri m).2.1)
      (quartet (tri m).2.2 - centered c (tri m).2.2) (y - o) (z - o) bound ht fine
      (local_unit c _) (local_unit c _) (local_unit c _) mag (near _) (near _) (near _)
      (by rw [pt,sqdist_sub]; exact h₁) (by rw [pt,sqdist_sub]; exact h₂)
      (by rw [pt,sqdist_sub]; exact h₃) (by rw [sqdist_sub]; exact hy)
  refine ⟨?_,?_⟩
  · intro a b k hab hak hbk z R₂ ha hb hk y hy
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      first
      | exact absurd rfl hab | exact absurd rfl hak | exact absurd rfl hbk
      | exact tri_disk 0 z R₂ ha hb hk y hy | exact tri_disk 0 z R₂ ha hk hb y hy
      | exact tri_disk 0 z R₂ hb ha hk y hy | exact tri_disk 0 z R₂ hb hk ha y hy
      | exact tri_disk 0 z R₂ hk ha hb y hy | exact tri_disk 0 z R₂ hk hb ha y hy
      | exact tri_disk 1 z R₂ ha hb hk y hy | exact tri_disk 1 z R₂ ha hk hb y hy
      | exact tri_disk 1 z R₂ hb ha hk y hy | exact tri_disk 1 z R₂ hb hk ha y hy
      | exact tri_disk 1 z R₂ hk ha hb y hy | exact tri_disk 1 z R₂ hk hb ha y hy
      | exact tri_disk 2 z R₂ ha hb hk y hy | exact tri_disk 2 z R₂ ha hk hb y hy
      | exact tri_disk 2 z R₂ hb ha hk y hy | exact tri_disk 2 z R₂ hb hk ha y hy
      | exact tri_disk 2 z R₂ hk ha hb y hy | exact tri_disk 2 z R₂ hk hb ha y hy
      | exact tri_disk 3 z R₂ ha hb hk y hy | exact tri_disk 3 z R₂ ha hk hb y hy
      | exact tri_disk 3 z R₂ hb ha hk y hy | exact tri_disk 3 z R₂ hb hk ha y hy
      | exact tri_disk 3 z R₂ hk ha hb y hy | exact tri_disk 3 z R₂ hk hb ha y hy
  intro hn

  have exterior (i : Fin 4) (j : Label xs) (hj : j ∈ S) (away : ∀ l, v l ≠ j) :
      Outside (quartet (tri i).1) (quartet (tri i).2.1) (quartet (tri i).2.2) (P j) := by
    let a := (tri i).1; let b := (tri i).2.1; let k := (tri i).2.2
    have rad (l : Fin 4) : LocalCircumdisk.sqdist (centered c l) 0 = 1 := by
      rw [LocalCircumdisk.sqdist,sub_zero,←sq_radius,local_unit]; norm_num
    have xrad : 1 < LocalCircumdisk.sqdist (base j - o) 0 := by
      have hq := chart.exterior j away
      change 1 < normSq ((GridCurves.realPoint _ - LatticePacking.centre c.pos) - 0)
      rw [sub_zero]
      dsimp [normSq,GridCurves.realPoint,LatticePacking.centre,VoronoiSegment.sq,centre] at *
      exact_mod_cast hq
    have bg := circle_power _ _ _ (base j - o) _ (rad a) (rad b) (rad k)
    let I := incircle (base (v a)) (base (v b)) (base (v k)) (base j)
    let J := incircle (world (v a)) (world (v b)) (world (v k)) (world j)
    have main : (-hand c)*I < 0 := by
      change (-hand c)*incircle _ _ _ _ < 0
      rw [←inc_sub _ _ _ _ o,reads a,reads b,reads k,bg,←mul_assoc]
      exact mul_neg_of_pos_of_neg (ht.trans_le (base_area c par i)) (sub_neg.mpr xrad)
    have nI : I ≠ 0 := by rintro e; rw [e,mul_zero] at main; exact lt_irrefl _ main
    have same : sameSign I J := keep.incircle ⟨v a,mem a⟩ ⟨v b,mem b⟩ ⟨v k,mem k⟩ ⟨j,hj⟩ nI
    apply (outside_iff _ _ _ _ (geom i).1).mpr
    change (-hand c)*incircle (_-o) (_-o) (_-o) (_-o) ≤ 0
    rw [inc_sub]
    change (-hand c)*J ≤ 0
    rcases hand_cases c with e|e
    · rw [e,neg_one_mul] at main ⊢; exact neg_nonpos.mpr ((same.1.mp (neg_neg_iff_pos.mp main)).le)
    · rw [e,neg_neg,one_mul] at main ⊢; exact (same.2.mp main).le
  have ext : ∀ x ∈ P '' (S : Set (Label xs)), x ≠ quartet 0 → x ≠ quartet 1 → x ≠ quartet 2 →
      x ≠ quartet 3 →
      Outside (quartet 0) (quartet 1) (quartet 2) x ∧ Outside (quartet 0) (quartet 2) (quartet 3) x ∧
      Outside (quartet 0) (quartet 1) (quartet 3) x ∧ Outside (quartet 1) (quartet 2) (quartet 3) x := by
    rintro _ ⟨j,hj,rfl⟩ h0 h1 h2 h3
    have away (l : Fin 4) : v l ≠ j := by
      intro eq; have e := congrArg P eq.symm
      fin_cases l <;> first | exact h0 e | exact h1 e | exact h2 e | exact h3 e
    exact ⟨exterior 0 j hj away,exterior 1 j hj away,exterior 2 j hj away,exterior 3 j hj away⟩
  have m (i : Fin 4) : quartet i ∈ P '' (S : Set (Label xs)) := ⟨v i,mem i,rfl⟩
  have det : -hand c * incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) =
      -hand c * incircle (world (v 0)) (world (v 1)) (world (v 2)) (world (v 3)) := by
    simp only [quartet,P]; rw [inc_sub]
  have nz : -hand c * incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) ≠ 0 := by
    rw [det]
    exact mul_ne_zero (by rcases hand_cases c with e|e <;> rw [e] <;> norm_num) hn
  have chosen := diagonal_choice nz (four_faces (P '' (S : Set (Label xs))) (quartet 0) (quartet 1)
    (quartet 2) (quartet 3) (m 0) (m 1) (m 2) (m 3) (geom 0).1 (geom 1).1 (geom 2).1 (geom 3).1 ext)
  have nzo {x : ℝ} (hx : 0 < -hand c * x) : x ≠ 0 := by rintro rfl; simp at hx
  have queries (T : Finset (Label xs)) (hT : ∀ i, v i ∈ T) :=
    labelled_queries P T v hT (nzo (geom 0).1) (nzo (geom 1).1) (nzo (geom 2).1) (nzo (geom 3).1)
  have sel : selected c (fun i => world (v i)) =
      decide (-hand c * incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) < 0) := by
    rw [det]; rfl
  have shiftS : labelledTriangles P S = labelledTriangles world S := GeometryRead.shift world S o
  have shiftU : labelledTriangles P Finset.univ = labelledTriangles world Finset.univ :=
    GeometryRead.shift world Finset.univ o
  refine ⟨fun diag side => ?_,fun side missing' => ?_⟩
  · rw [← shiftS]
    exact (queries S mem diag side).trans ((chosen diag side).trans (by rw [sel]))
  · have missing : ¬ byDiagonal (P '' ((Finset.univ : Finset (Label xs)) : Set (Label xs)))
        (quartet 0) (quartet 1) (quartet 2) (quartet 3)
        (decide (-hand c * incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) < 0)) side := by
      intro hb
      apply missing'
      rw [← shiftU,sel]
      exact (queries Finset.univ (fun _ => Finset.mem_univ _) _ side).2 hb
    have kept := (chosen _ side).2 rfl
    have hst : P '' (S : Set (Label xs)) ⊆ P '' ((Finset.univ : Finset (Label xs)) : Set (Label xs)) :=
      Set.image_mono (by simp)
    have found : ∃ x ∈ P '' ((Finset.univ : Finset (Label xs)) : Set (Label xs)),
        x ∉ P '' (S : Set (Label xs)) ∧ normSq x < (11/10:ℝ)^2 := by
      generalize decide (-hand c * incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) < 0) = d
        at kept missing
      cases d <;> cases side
      · obtain ⟨x,hx,hs,_,r⟩ := lost_face hst kept missing (geom 2).2; exact ⟨x,hx,hs,r⟩
      · obtain ⟨x,hx,hs,_,r⟩ := lost_face hst kept missing (geom 3).2; exact ⟨x,hx,hs,r⟩
      · obtain ⟨x,hx,hs,_,r⟩ := lost_face hst kept missing (geom 0).2; exact ⟨x,hx,hs,r⟩
      · obtain ⟨x,hx,hs,_,r⟩ := lost_face hst kept missing (geom 1).2; exact ⟨x,hx,hs,r⟩
    obtain ⟨_,⟨i,_,rfl⟩,hs,r⟩ := found
    exact ⟨i,fun hi => hs ⟨i,hi,rfl⟩,r⟩

end MostLikelyDelaunay.StandaloneDisks
