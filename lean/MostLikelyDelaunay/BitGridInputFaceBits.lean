-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputBoundary

namespace MostLikelyDelaunay.BitGridInputFaceBits

structure Tour (n m f : ℕ) where
  left : Fin m → ℕ
  right : Fin m → ℕ
  position : ∀ e, left e < right e ∧ right e < n
  tag : ℕ → Option (Fin m)
  tagged : ∀ i e, tag i = some e ↔ i=left e ∨ i=right e
  face : ℕ → Fin f
  covered : ∀ j, ∃ i ≤ n, face i = j
  closes : face n = face 0
  straight : ∀ i < n, tag i = none → face (i+1) = face i
  paired : ∀ e, face (left e+1) = face (right e) ∧ face (right e+1) = face (left e)

namespace Tour

variable {n m f : ℕ} (T : Tour n m f)

def changeAt (c : Fin f → Bool) (i : ℕ) := xor (c (T.face i)) (c (T.face (i+1)))

def jump (c : Fin f → Bool) (e : Fin m) := xor (c (T.face (T.left e))) (c (T.face (T.right e)))

def encode (c : Fin f → Bool) : Bool × (Fin m → Bool) := (c (T.face 0),T.jump c)

private theorem symm_xor (x y : Bool) : xor x y = xor y x := by cases x <;> cases y <;> rfl

private theorem xor_self (x : Bool) : xor x x = false := by cases x <;> rfl

private theorem same_next {a b x y : Bool} (eq : a=b) (d : xor a x = xor b y) : x=y := by
  subst b
  cases a <;> cases x <;> cases y <;> simp_all

private theorem steady {a b : Bool} (d : xor a b = false) : a=b := by
  cases a <;> cases b <;> simp_all

theorem differences (c : Fin f → Bool) {i : ℕ} (hi : i<n) :
    T.changeAt c i = ((T.tag i).map (T.jump c)).getD false := by
  cases h : T.tag i with
  | none =>
    change xor (c (T.face i)) (c (T.face (i+1))) = false
    rw [T.straight i hi h]; exact xor_self _
  | some e =>
    change xor (c (T.face i)) (c (T.face (i+1))) =
      xor (c (T.face (T.left e))) (c (T.face (T.right e)))
    rcases (T.tagged i e).1 h with rfl|rfl
    · rw [(T.paired e).1]
    · rw [(T.paired e).2]; exact symm_xor ..

theorem encode_injective : Function.Injective T.encode := by
  intro c d eq
  have initial := congrArg Prod.fst eq
  have coord := congrArg Prod.snd eq
  change c (T.face 0)=d (T.face 0) at initial
  change T.jump c=T.jump d at coord
  have agree (i : ℕ) (hi : i≤n) : c (T.face i)=d (T.face i) := by
    induction i with
    | zero => exact initial
    | succ i ih =>
      have h : i<n := by omega
      have deq : T.changeAt c i = T.changeAt d i := by rw [T.differences c h,T.differences d h,coord]
      exact same_next (ih (by omega)) deq
  funext j
  obtain ⟨i,limit,atj⟩ := T.covered j
  simpa only [atj] using agree i limit

private theorem onto (T : Tour n m (m+1)) : Function.Surjective T.encode := by
  have hc : Fintype.card (Bool × (Fin m → Bool)) = Fintype.card (Fin (m+1) → Bool) := by
    simp [pow_succ,Nat.mul_comm]
  exact ((Fintype.bijective_iff_injective_and_card T.encode).2 ⟨T.encode_injective,hc.symm⟩).2

private theorem interval_eq (c : Fin f → Bool) {a b : ℕ} (ab : a≤b)
    (clear : ∀ i : ℕ, a ≤ i → i < b → T.changeAt c i=false) : c (T.face a)=c (T.face b) := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simp [e]
  | succ b ih =>
    by_cases h : a≤b
    · exact (ih h (fun i lo hi => clear i lo (by omega))).trans (steady (clear b h (by omega)))
    · have e : a=b+1 := by omega
      simp [e]

theorem no_alternating (T : Tour n m (m+1)) (e h : Fin m) :
    ¬(T.left e<T.left h ∧ T.left h<T.right e ∧ T.right e<T.right h) := by
  rintro ⟨a,b,d⟩
  have ne : e≠h := by rintro rfl; omega
  let spike : Fin m → Bool := fun j => decide (j=h)
  obtain ⟨c,ceq⟩ := T.onto (false,spike)
  have vals : T.jump c=spike := congrArg Prod.snd ceq
  have quiet {i} (hi : i<n) (l : i≠T.left h) (r : i≠T.right h) : T.changeAt c i=false := by
    rw [T.differences c hi,vals]
    cases ht : T.tag i with
    | none => rfl
    | some j =>
      have neq : j≠h := by
        rintro rfl
        exact ((T.tagged i j).1 ht).elim l r
      simp [spike,neq]
  have ec : c (T.face (T.left e))=c (T.face (T.right e)) := by
    apply steady
    change T.jump c e=false
    rw [vals]; simp [spike,ne]
  have hc : c (T.face (T.left h))≠c (T.face (T.left h+1)) := by
    intro eq
    have hit : T.changeAt c (T.left h)=true := by
      rw [T.differences c (by have := T.position h; omega),vals,(T.tagged _ h).2 (Or.inl rfl)]
      simp [spike]
    change xor _ _ = true at hit
    rw [eq,xor_self] at hit
    contradiction
  have pre := T.interval_eq c a.le (fun i lo hi => quiet (by have := T.position h; omega) (by omega) (by omega))
  have post := T.interval_eq c (show T.left h+1 ≤ T.right e by omega)
    (fun i lo hi => quiet (by have := T.position h; omega) (by omega) (by omega))
  exact hc (pre.symm.trans (ec.trans post.symm))

end Tour
end MostLikelyDelaunay.BitGridInputFaceBits
