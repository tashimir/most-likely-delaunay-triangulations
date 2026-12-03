-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputOrbitTransfer

namespace MostLikelyDelaunay.BitGridInputOrbitDest

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingTree
  PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice BitGridInputWalkFaces BitGridInputEmbedding
  BitGridInputComputedFaces BitGridInputOrbitTransfer BitGridInputFirstReturn

variable {n m : ℕ} {ds : List (Port n)}

theorem mate_name (S : Slots ds m) (i : Fin ds.length) :
    ds[((pairing S).mate i).val]=ds[i.val].swap := by
  obtain ⟨e,h,_⟩ := S.partition _ i.isLt
  have lr : i=(pairing S).left e ∨ i=(pairing S).right e := by
    obtain l|r := h
    · by_cases p : S.a e≤S.b e
      · exact Or.inl (Fin.ext (by simpa [pairing,min_eq_left p] using l))
      · exact Or.inr (Fin.ext (by simpa [pairing,max_eq_left (le_of_not_ge p)] using l))
    · by_cases p : S.a e≤S.b e
      · exact Or.inr (Fin.ext (by simpa [pairing,max_eq_right p] using r))
      · exact Or.inl (Fin.ext (by simpa [pairing,min_eq_right (le_of_not_ge p)] using r))
  have sorted : ∃ d, ds[((pairing S).left e).val]=d ∧ ds[((pairing S).right e).val]=d.swap := by
    obtain ⟨d,hl,hr⟩ := S.mates e
    obtain ⟨_,hl⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨_,hr⟩ := List.getElem?_eq_some_iff.mp hr
    rcases le_total (S.a e) (S.b e) with p|p
    · refine ⟨d,?_,?_⟩ <;> simpa [pairing,min_eq_left p,max_eq_right p] using (by assumption : _)
    · refine ⟨d.swap,?_,?_⟩
      · simpa [pairing,min_eq_right p] using hr
      · simpa [pairing,max_eq_left p] using hl
  obtain ⟨d,l,r⟩ := sorted
  rcases lr with rfl|rfl
  · exact (congrArg ds.get ((pairing S).mate_left e)).trans (r.trans (congrArg Prod.swap l).symm)
  · exact (congrArg ds.get ((pairing S).mate_right e)).trans (l.trans (congrArg Prod.swap r).symm)

section
variable {es : Edges (Fin n)} {v : Fin n}
  (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup)
  {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1))
  (p : Dart es v → Dart es v) (head : ∀ d,(p d).val.1=d.val.2)
  (back : ∀ d,(p d).val.2≠d.val.1)

include degree simple hp head back

private theorem hits (d : Dart es v) :
    ∃ t, First p (read (perimeter r P)) t d := by
  obtain ⟨k,_,t,hit⟩ := reaches degree simple hp r p head back d
  exact First.of_iterate _ _ _ _ _ hit

noncomputable def target (d : Dart es v) : Fin (perimeter r P).length :=
  Classical.choose (hits degree simple hp r p head back d)

theorem targetFirst (d : Dart es v) :
    First p (read (perimeter r P)) (target degree simple hp r p head back d) d :=
  Classical.choose_spec (hits degree simple hp r p head back d)

theorem target_name (t : Fin (perimeter r P).length) :
    target degree simple hp r p head back (name degree simple hp r t)=t :=
  (targetFirst degree simple hp r p head back _).unique (.here _ ((identifies degree simple hp r _ _).2 rfl))

theorem target_skip (d : Dart es v) (inside : d.val∉perimeter r P) :
    target degree simple hp r p head back d=target degree simple hp r p head back (p d) := by
  have no : read (perimeter r P) d=none := by
    cases h : read (perimeter r P) d with
    | none => rfl
    | some i =>
      have eq := (identifies degree simple hp r d i).1 h
      exact False.elim (inside (eq ▸ List.getElem_mem i.isLt))
  exact (targetFirst degree simple hp r p head back _).unique
    (.more _ no (targetFirst degree simple hp r p head back _))

theorem follows_of_next
    (jump : ∀ t, target degree simple hp r p head back
      (p (name degree simple hp r ((pairing (rawSlots es v P r degree simple hp)).mate t)))=finRotate _ t) :
    ∀ t, First p (read (perimeter r P)) ((pairing (rawSlots es v P r degree simple hp)).facePerm t)
      (p (name degree simple hp r t)) := by
  let S := rawSlots es v P r degree simple hp
  intro t
  have eq := jump ((pairing S).mate t)
  change target degree simple hp r p head back (p (name degree simple hp r ((pairing S).mate ((pairing S).mate t))))=
    (finRotate _ ((pairing S).mate t)) at eq
  rw [(pairing S).invol] at eq
  change First _ _ (finRotate _ ((pairing S).mate t)) _
  rw [←eq]; exact targetFirst ..

end
end MostLikelyDelaunay.BitGridInputOrbitDest
