-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.BitGridInputFaceEuler

namespace MostLikelyDelaunay.CountingContour
open BitGridInputFaceCycles

structure Chords (n : ℕ) where
  mate : Fin n → Fin n
  invol : Function.Involutive mate
  noncrossing : ∀ a b r s,a < b → b < r → r < s → mate a=r → mate b=s → False

namespace Chords
variable {n : ℕ}

def word (P : Chords n) (i : Fin n) : Fin 3 :=
  if i < P.mate i then 1 else if P.mate i < i then 2 else 0

private theorem open_iff (P : Chords n) (i : Fin n) : P.word i=1 ↔ i < P.mate i := by
  unfold word;split_ifs <;> simp_all

private theorem close_iff (P : Chords n) (i : Fin n) : P.word i=2 ↔ P.mate i < i := by
  unfold word;split_ifs <;> simp_all [lt_asymm]

private theorem compare_left (P Q : Chords n) (same : P.word=Q.word) (r : Fin n)
    (earlier : ∀ s,s < r → P.mate s < s → Q.mate s < s → P.mate s=Q.mate s)
    (clos : Q.mate r < r) (diff : P.mate r < Q.mate r) : False := by
  let b := Q.mate r
  let s := P.mate b
  have turn : Q.mate b=r := Q.invol r
  have b_opens : b < s := by
    apply (P.open_iff b).mp
    rw [same,Q.open_iff,turn]
    exact clos
  have comp : P.mate s=b := P.invol b
  rcases lt_trichotomy s r with prev|eqn|post
  · have left : P.mate s < s := comp ▸ b_opens
    have right : Q.mate s < s := by rw [←Q.close_iff,←same,P.close_iff];exact left
    have agree := earlier s prev left right
    have es : s = r := by
      calc s = Q.mate (Q.mate s) := (Q.invol s).symm
           _ = Q.mate b := by rw [←agree,comp]
           _ = r := turn
    exact prev.ne es
  · have hit : P.mate r=b := eqn ▸ comp
    exact diff.ne hit
  · exact P.noncrossing _ _ _ _ diff clos post (P.invol _) rfl

theorem word_injective : Function.Injective (@word n) := by
  intro P Q same
  have close : ∀ r : Fin n,P.mate r < r → Q.mate r < r → P.mate r=Q.mate r := by
    intro r
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro left right
      rcases lt_trichotomy (P.mate r) (Q.mate r) with less|eqn|more
      · exact (compare_left P Q same r ih right less).elim
      · exact eqn
      · exact (compare_left Q P same.symm r (fun s h p q => (ih s h q p).symm) left more).elim
  have all : P.mate=Q.mate := by
    funext i
    have op : i < P.mate i ↔ i < Q.mate i := by rw [←P.open_iff,←Q.open_iff,same]
    have cl : P.mate i < i ↔ Q.mate i < i := by rw [←P.close_iff,←Q.close_iff,same]
    rcases lt_trichotomy (P.mate i) i with left|fix|right
    · exact close i left (cl.mp left)
    · grind
    · have back := P.invol i
      have lo : P.mate (P.mate i) < P.mate i := by rw [back];exact right
      have loQ : Q.mate (P.mate i) < P.mate i := by
        rw [←Q.close_iff,←same,P.close_iff];exact lo
      have eqn := close (P.mate i) lo loQ
      rw [back] at eqn
      exact (Q.invol (P.mate i)).symm.trans (congrArg Q.mate eqn.symm)
  cases P; cases Q; congr

theorem card_bound (n : ℕ) : Nat.card (Chords n) ≤ 3^n := by
  have h := Nat.card_le_card_of_injective (@word n) word_injective
  simpa [Nat.card_eq_fintype_card] using h

end Chords

def fromPairing {n m : ℕ} (P : Pairing n m) (nc : P.Noncrossing) : Chords n where
  mate := P.mate
  invol := P.invol
  noncrossing := by
    intro a b r s ab br rs pa pb
    have opens {i k : Fin n} (ik : i < k) (e : P.mate i=k) : ∃ u : Fin m,P.left u=i ∧ P.right u=k := by
      cases h : P.tag i with
      | none => simp [Pairing.mate,h] at e;exact (ik.ne e).elim
      | some u =>
        rcases (P.tagged i u).mp h with left|right
        · exact ⟨u,left.symm,by simpa [left,P.mate_left] using e⟩
        · have smaller := P.before u
          rw [right,P.mate_right] at e
          rw [right,←e] at ik
          exact (lt_asymm ik smaller).elim
    obtain ⟨u,la,rr⟩ := opens (ab.trans br) pa
    obtain ⟨v,lb,sr⟩ := opens (br.trans rs) pb
    exact nc u v (by simpa [la,rr,lb,sr] using And.intro ab (And.intro br rs))

theorem same_mates {n m k : ℕ} (P : Pairing n m) (Q : Pairing n k)
    (hp : P.Noncrossing) (hq : Q.Noncrossing)
    (w : (fromPairing P hp).word=(fromPairing Q hq).word) : P.mate=Q.mate :=
  congrArg Chords.mate (Chords.word_injective w)

end MostLikelyDelaunay.CountingContour
