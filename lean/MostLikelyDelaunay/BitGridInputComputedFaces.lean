-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputEmbedding
import MostLikelyDelaunay.BitGridInputFaceEuler

namespace MostLikelyDelaunay.BitGridInputComputedFaces

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingIndex
  PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice
  PlaneEmbeddingOrient PlaneEmbeddingHandshake BitGridInputWalkFaces BitGridInputEmbedding BitGridInputFaceCycles

variable {n m : ℕ} {ds : List (Port n)}

private def has (S : Slots ds m) (i : Fin ds.length) (e : Fin m) := (i.val==S.a e) || (i.val==S.b e)

def findTag (S : Slots ds m) (i : Fin ds.length) : Option (Fin m) := (List.finRange m).find? (has S i)

private theorem has_iff (S : Slots ds m) (i : Fin ds.length) (e : Fin m) :
    has S i e=true ↔ End S.a S.b i.val e := by simp [has,End]

private theorem findTag_iff (S : Slots ds m) (i : Fin ds.length) (e : Fin m) :
    findTag S i=some e ↔ End S.a S.b i.val e := by
  obtain ⟨k,atK,only⟩ := S.partition i.val i.isLt
  cases ht : (List.finRange m).find? (has S i) with
  | none => exact False.elim ((List.find?_eq_none.mp ht k (List.mem_finRange _)) ((has_iff S i k).2 atK))
  | some u =>
    have good : End S.a S.b i.val u := (has_iff S i u).1 (List.find?_some ht)
    change (List.finRange m).find? (has S i)=some e ↔ _
    rw [ht,Option.some.injEq]
    exact ⟨fun h => h ▸ good,fun h => (only u good).trans (only e h).symm⟩

private theorem bounds (S : Slots ds m) (e : Fin m) : S.a e<ds.length ∧ S.b e<ds.length := by
  obtain ⟨_,l,r⟩ := S.mates e
  exact ⟨(List.getElem?_eq_some_iff.mp l).choose,(List.getElem?_eq_some_iff.mp r).choose⟩

def pairing (S : Slots ds m) : Pairing ds.length m where
  left e := ⟨min (S.a e) (S.b e),by have := bounds S e; omega⟩
  right e := ⟨max (S.a e) (S.b e),by have := bounds S e; omega⟩
  before e := by change min (S.a e) (S.b e) < max (S.a e) (S.b e); have := S.different e; omega
  tag := findTag S
  tagged i e := by rw [findTag_iff]; unfold End; simp only [Fin.ext_iff]; omega

private theorem two {xs : List α} {u v} (hu : u∈xs) (hv : v∈xs) {R : α → α → Prop}
    (pw : xs.Pairwise R) : u=v ∨ R u v ∨ R v u := by
  obtain ⟨i,hi,eqi⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j,hj,eqj⟩ := List.mem_iff_getElem.mp hv
  subst u; subst v
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr (.inl (List.pairwise_iff_getElem.mp pw i j hi hj h))
  · exact Or.inl rfl
  · exact Or.inr (.inr (List.pairwise_iff_getElem.mp pw j i hj hi h))

private theorem crossing_xor (a b c d : ℕ)
    (cross : min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) :
    xor (inside a b c) (inside a b d)=true ∧ xor (inside c d a) (inside c d b)=true := by
  unfold inside
  rcases le_total a b with h|h <;> rcases le_total c d with g|g <;>
    simp [show ((a<c ∧ c<b) ∨ (b<c ∧ c<a)) ↔ c≤d by omega,
      show ((a<d ∧ d<b) ∨ (b<d ∧ d<a)) ↔ d<c by omega,
      show ((c<a ∧ a<d) ∨ (d<a ∧ a<c)) ↔ b<a by omega,
      show ((c<b ∧ b<d) ∨ (d<b ∧ b<c)) ↔ a≤b by omega] <;> omega

theorem actual_noncrossing (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) (P : Component n) (hp : (blocks es)[v]=some P)
    (r : Row (n+1)) (ok : (terminalPairs P es v).Pairwise
      (fun e h => alternates (rooted P) r e h=false)) :
    (pairing (rawSlots es v P r degree simple hp)).Noncrossing := by
  let S := rawSlots es v P r degree simple hp
  obtain ⟨Q,hq,all⟩ := from_edges es v degree simple
  obtain rfl : Q=P := Option.some.inj (hq.symm.trans hp)
  have opened (i : Fin (chordList es v).length) :
      ∃ c∈terminalPairs Q es v,S.a i=position r (rooted Q) c.1 ∧ S.b i=position r (rooted Q) c.2 := by
    obtain ⟨c,hc⟩ := all (label es v i) (List.getElem_mem i.isLt)
    have p := chord_positions Q r degree simple hq hc
    exact ⟨c,List.mem_filterMap.mpr ⟨_,List.getElem_mem i.isLt,hc⟩,congrArg Prod.fst p,congrArg Prod.snd p⟩
  intro i j cross
  change min (S.a i) (S.b i) < min (S.a j) (S.b j) ∧
    min (S.a j) (S.b j) < max (S.a i) (S.b i) ∧ max (S.a i) (S.b i) < max (S.a j) (S.b j) at cross
  have both := crossing_xor _ _ _ _ cross
  obtain ⟨e,he,a,b⟩ := opened i
  obtain ⟨h,hh,c,d⟩ := opened j
  rw [a,b,c,d] at both
  change alternates (rooted Q) r e h=true ∧ alternates (rooted Q) r h e=true at both
  rcases two he hh ok with eq|eh|he
  · subst h
    rw [a,b,c,d] at cross
    omega
  · exact Bool.noConfusion (eh.symm.trans both.1)
  · exact Bool.noConfusion (he.symm.trans both.2)

theorem computed_euler (es : Edges (Fin n)) (v : Fin n) (degree : ∀ w,(atVertex es w).length=3)
    (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, rotation es v=some (P,r) ∧ ∃ hp : (blocks es)[v]=some P,
      Fintype.card (pairing (rawSlots es v P r degree simple hp)).Faces=(chordList es v).length+1 := by
  obtain ⟨P,r,out,hp,ok⟩ := rotation_correct es v degree simple planar
  have bound := perimeter_length r P
  let : NeZero (perimeter r P).length := ⟨by omega⟩
  exact ⟨P,r,out,hp,(actual_noncrossing es v degree simple P hp r ok |> Pairing.noncrossing_euler _)⟩

end MostLikelyDelaunay.BitGridInputComputedFaces
