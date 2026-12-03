-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputFaceBits
import MostLikelyDelaunay.PlaneEmbeddingOrder

namespace MostLikelyDelaunay.BitGridInputWalkFaces

open PlaneEmbeddingForest PlaneEmbeddingOrder BitGridInputFaceBits

variable {n m : ℕ} {F : Type}
def colour (face : Port n → F) (last : F) (ds : List (Port n)) (i : ℕ) : F :=
  (ds[i]?.map face).getD last

theorem first_colour {face : Port n → F} {a b : F} {ds} (w : Walk face a ds b) :
    colour face b ds 0=a := by cases w <;> rfl

theorem next_colour {face : Port n → F} {a b : F} {ds} (w : Walk face a ds b) {i d}
    (found : ds[i]?=some d) : colour face b ds (i+1)=face d.swap := by
  induction w generalizing i d with
  | nil => simp at found
  | cons e es z tail ih =>
    cases i with
    | zero =>
      obtain rfl : e=d := by simpa using found
      exact first_colour tail
    | succ i =>
      exact ih (by simpa using found)

theorem colour_of_at {face : Port n → F} {b : F} {ds : List (Port n)} {i d}
    (found : ds[i]?=some d) : colour face b ds i=face d := by simp [colour,found]

def End (p q : Fin m → ℕ) (i : ℕ) (e : Fin m) : Prop := i=p e ∨ i=q e

structure Slots (ds : List (Port n)) (m : ℕ) where
  a : Fin m → ℕ
  b : Fin m → ℕ
  different : ∀ e, a e≠b e
  mates : ∀ e, ∃ d : Port n, ds[a e]?=some d ∧ ds[b e]?=some d.swap
  partition : ∀ i < ds.length, ∃! e, End a b i e

private theorem index_bound {xs : List α} {i : ℕ} {a : α} (h : xs[i]?=some a) : i<xs.length :=
  (List.getElem?_eq_some_iff.mp h).choose

namespace Slots
variable {ds : List (Port n)} (S : Slots ds m)

private theorem existsTag (i : ℕ) (hi : i<ds.length) : ∃ e, End S.a S.b i e :=
  (S.partition i hi).exists

noncomputable def tag (i : ℕ) : Option (Fin m) :=
  if hi : i<ds.length then some (Classical.choose (S.existsTag i hi)) else none

private theorem bounds (e : Fin m) : S.a e<ds.length ∧ S.b e<ds.length := by
  obtain ⟨d,l,r⟩ := S.mates e
  exact ⟨index_bound l,index_bound r⟩

theorem tag_iff (i : ℕ) (e : Fin m) : S.tag i=some e ↔ End S.a S.b i e := by
  by_cases hi : i<ds.length
  · let e' := Classical.choose (S.existsTag i hi)
    have he' : End S.a S.b i e' := Classical.choose_spec (S.existsTag i hi)
    change (if h : i < ds.length then some (Classical.choose (S.existsTag i h)) else none)=some e ↔ _
    simp only [dite_eq_left hi,Option.some.injEq]
    constructor
    · intro eq
      exact eq ▸ he'
    · exact fun h => (S.partition i hi).unique he' h
  · simp only [tag,dite_eq_right hi,reduceCtorEq,false_iff]
    rintro (rfl|rfl)
    · exact hi (S.bounds e).1
    · exact hi (S.bounds e).2

noncomputable def tour {face : Port n → Fin (m+1)} {c : Fin (m+1)} (w : Walk face c ds c)
    (cover : ∀ j, ∃ d ∈ ds, face d=j) : Tour ds.length m (m+1) where
  left e := min (S.a e) (S.b e)
  right e := max (S.a e) (S.b e)
  position e := by have := S.bounds e; have := S.different e; omega
  tag := S.tag
  tagged i e := by rw [S.tag_iff]; unfold End; omega
  face := colour face c ds
  covered j := by
    obtain ⟨d,hd,fj⟩ := cover j
    obtain ⟨i,atD⟩ := List.mem_iff_getElem?.mp hd
    exact ⟨i,(index_bound atD).le,(colour_of_at atD).trans fj⟩
  closes := by
    have x := first_colour w
    rw [x]
    simp [colour]
  straight i hi h := by
    obtain ⟨e,he⟩ := S.existsTag i hi
    have hh := (S.tag_iff i e).2 he
    rw [h] at hh
    contradiction
  paired e := by
    obtain ⟨d,l,r⟩ := S.mates e
    have lq : colour face c ds (S.a e+1)=colour face c ds (S.b e) :=
      (next_colour w l).trans (colour_of_at r).symm
    have rq : colour face c ds (S.b e+1)=colour face c ds (S.a e) := by
      simpa using (next_colour w r).trans (show face d.swap.swap=colour face c ds (S.a e) by
        simpa using (colour_of_at (face:=face) (b:=c) l).symm)
    rcases le_total (S.a e) (S.b e) with h|h
    · simpa [min_eq_left h,max_eq_right h] using And.intro lq rq
    · simpa [min_eq_right h,max_eq_left h] using And.intro rq lq

theorem no_cross {face : Port n → Fin (m+1)} {c : Fin (m+1)} (w : Walk face c ds c)
    (cover : ∀ j, ∃ d ∈ ds, face d=j) (e h : Fin m) :
    ¬ (min (S.a e) (S.b e) < min (S.a h) (S.b h) ∧
      min (S.a h) (S.b h) < max (S.a e) (S.b e) ∧
      max (S.a e) (S.b e) < max (S.a h) (S.b h)) :=
  (S.tour w cover).no_alternating e h

private theorem off (a b c d : ℕ) (separate : a≠c ∧ b≠c ∧ a≠d ∧ b≠d)
    (fwd : ¬ (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d))
    (bwd : ¬ (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)) :
    xor (PlaneEmbeddingChords.inside a b c) (PlaneEmbeddingChords.inside a b d)=false := by
  unfold PlaneEmbeddingChords.inside
  by_cases hc : (a<c ∧ c<b) ∨ (b<c ∧ c<a) <;> by_cases hd : (a<d ∧ d<b) ∨ (b<d ∧ d<a) <;>
    simp [hc,hd] <;> omega

theorem no_xor {face : Port n → Fin (m+1)} {c : Fin (m+1)} (w : Walk face c ds c)
    (cover : ∀ j, ∃ d ∈ ds, face d=j) (e h : Fin m)
    (sep : S.a e≠S.a h ∧ S.b e≠S.a h ∧ S.a e≠S.b h ∧ S.b e≠S.b h) :
    xor (PlaneEmbeddingChords.inside (S.a e) (S.b e) (S.a h))
      (PlaneEmbeddingChords.inside (S.a e) (S.b e) (S.b h))=false :=
  off _ _ _ _ sep (S.no_cross w cover e h) (S.no_cross w cover h e)

def slot (x : Fin m × Bool) : Fin ds.length :=
  if x.2 then ⟨S.a x.1,(S.bounds x.1).1⟩ else ⟨S.b x.1,(S.bounds x.1).2⟩

private theorem owns (x : Fin m × Bool) : End S.a S.b (S.slot x).val x.1 := by
  cases x with | mk e b => cases b <;> simp [slot,End]

include S in
theorem length_eq_twice : ds.length=2*m := by
  have bij : Function.Bijective S.slot := by
    constructor
    · rintro ⟨e,b⟩ ⟨h,f⟩ eq
      have p := S.owns (e,b)
      have q := S.owns (h,f)
      rw [eq] at p
      have eh : e=h := (S.partition (S.slot (h,f)).val (S.slot (h,f)).isLt).unique p q
      subst h
      cases b <;> cases f <;> first | rfl | have u := congrArg Fin.val eq; simp [slot,S.different e,(S.different e).symm] at u
    · intro i
      obtain ⟨e,v,_⟩ := S.partition i.val i.isLt
      rcases v with a|b
      · exact ⟨(e,true),Fin.ext a.symm⟩
      · exact ⟨(e,false),Fin.ext b.symm⟩
  simpa [Nat.mul_comm] using (Fintype.card_congr (Equiv.ofBijective S.slot bij)).symm

end Slots

open PlaneEmbeddingXor PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingInput

theorem compute_of_walk {t : PlaneEmbeddingTree.Tree k} (es : List (Chord t))
    (sep : es.Pairwise separate) {x : Row k} {face : Port n → Fin (es.length+1)}
    {ds : List (Port n)} {c : Fin (es.length+1)} (walk : Walk face c ds c)
    (cover : ∀ j, ∃ d ∈ ds, face d=j) (S : Slots ds es.length)
    (posA : ∀ j : Fin es.length, S.a j = position x t es[j.val].1)
    (posB : ∀ j : Fin es.length, S.b j = position x t es[j.val].2) :
    es.Pairwise (fun e f => alternates t (solve k (matrix t es)).val e f = false) := by
  apply compute_rotations _ _ sep
  refine ⟨x,List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj ij
  let e : Fin es.length := ⟨i,hi⟩
  let h : Fin es.length := ⟨j,hj⟩
  obtain ⟨ac,bc,ad,bd⟩ := List.pairwise_iff_getElem.mp sep i j hi hj ij
  have inj := position_injective x t
  have sv : S.a e≠S.a h ∧ S.b e≠S.a h ∧ S.a e≠S.b h ∧ S.b e≠S.b h := by
    simpa only [posA,posB] using And.intro (inj.ne ac) (And.intro (inj.ne bc) (And.intro (inj.ne ad) (inj.ne bd)))
  have result := Slots.off _ _ _ _ sv (S.no_cross walk cover e h) (S.no_cross walk cover h e)
  simpa only [alternates,posA,posB] using result

end MostLikelyDelaunay.BitGridInputWalkFaces
