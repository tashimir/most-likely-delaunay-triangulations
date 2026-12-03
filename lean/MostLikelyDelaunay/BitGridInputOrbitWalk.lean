-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputOrbitDest
import MostLikelyDelaunay.PlaneEmbeddingJump

namespace MostLikelyDelaunay.BitGridInputOrbitWalk

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingTree
  PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice PlaneEmbeddingProducer PlaneEmbeddingJump
  BitGridInputEmbedding BitGridInputComputedFaces BitGridInputOrbitTransfer BitGridInputOrbitDest
  BitGridInputFaceReach BitGridInputFirstReturn

variable {D F : Type}

private theorem initial {b a : D → F} {l h ds} (w : JumpWalk b a l ds h) :
    (ds[0]?.map b).getD h=l := by cases w <;> rfl

private theorem following {b a : D → F} {l h ds} (w : JumpWalk b a l ds h) {k e} (hit : ds[k]?=some e) :
    (ds[k+1]?.map b).getD h=a e := by
  induction w generalizing k e with
  | nil => simp at hit
  | cons d ds c tail ih =>
    cases k with
    | zero =>
      obtain rfl : d=e := by simpa using hit
      exact initial tail
    | succ k => exact ih (by simpa using hit)

theorem circular {b a : D → F} {c ds} (w : JumpWalk b a c ds c) (i : Fin ds.length) :
    a (ds.get i)=b (ds.get (finRotate _ i)) := by
  have eq := following w (List.getElem?_eq_getElem i.isLt)
  have val : (finRotate ds.length i).val=(i.val+1)%ds.length := by
    rw [finRotate_apply]; change (i.val+1%ds.length)%ds.length=(i.val+1)%ds.length; simp
  by_cases lt : i.val+1 < ds.length
  · have e : finRotate _ i=(⟨i.val+1,lt⟩:Fin ds.length) := Fin.ext (val.trans (Nat.mod_eq_of_lt lt))
    rw [e]
    simpa only [List.get_eq_getElem,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some] using eq.symm
  · have end' : i.val+1=ds.length := by have := i.isLt; omega
    have nz : 0<ds.length := by have := i.isLt; omega
    have e : finRotate _ i=(⟨0,nz⟩:Fin ds.length) := Fin.ext (by rw [val,end',Nat.mod_self])
    rw [e]
    have first := initial w
    rw [end'] at eq
    have close : c=a (ds.get i) := by simpa using eq
    have openAt : b (ds.get ⟨0,nz⟩)=c := by
      simpa only [List.get_eq_getElem,List.getElem?_eq_getElem nz,Option.map_some,Option.getD_some] using first
    exact close.symm.trans openAt.symm

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}

private theorem no_tree (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup)
    (hp : (blocks es)[v]=some P) (r : Row (n+1)) {d : Port n} (h : d∈darts (splitEdges es).tree) :
    d∉perimeter r P := by
  intro inside
  have tips : d∈PlaneEmbeddingSplice.tips P := (perimeter_tips r P) ▸ (show d∈(↑(perimeter r P) : Multiset (Port n)) from inside)
  have f := ((PlaneEmbeddingPorts.invariant es _ degree simple (correct es).1 v P hp).2 d tips).2.1
  exact ((dart_mem _ _).1 h).elim f.1 f.2

theorem adapt (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup)
    (hp : (blocks es)[v]=some P) (r : Row (n+1)) (p : Dart es v → Dart es v)
    (head : ∀ d,(p d).val.1=d.val.2) (back : ∀ d,(p d).val.2≠d.val.1)
    (table : ∀ d, incidence (output r P) d.val.1 d.val.2 (p d).val.2) :
    ∀ t, First p (read (perimeter r P)) ((pairing (rawSlots es v P r degree simple hp)).facePerm t)
      (p (name degree simple hp r t)) := by
  classical
  let present (d : Port n) := d∈darts es ∧ key es d.1=key es v
  let f := target degree simple hp r p head back
  let before (d : Port n) : Option (Fin (perimeter r P).length) :=
    if h : present d then some (f ⟨d,h⟩) else none
  let after (d : Port n) : Option (Fin (perimeter r P).length) :=
    if h : present d then some (f (p ⟨d,h⟩)) else none
  have safe : Conserves (splitEdges es).tree before after := by
    intro d hd
    by_cases inD : present d
    · simp only [before,after,dite_eq_left inD,Option.some.injEq]
      exact target_skip degree simple hp r p head back ⟨d,inD⟩ (no_tree degree simple hp r hd)
    · simp [before,after,inD]
  have move (u y w : Fin n) (claim : incidence (output r P) u y w) (inside : key es y=key es v)
      (edge : (u,y)∈darts es) : after (u,y)=before (y,w) := by
    have input : present (u,y) := ⟨edge,(dart_key es (u,y) edge).trans inside⟩
    let z : Dart es v := ⟨(u,y),input⟩
    have trueTurn := table z
    have toW : (p z).val.2=w := Fin.ext (trueTurn.symm.trans claim)
    have dest : (p z).val=(y,w) := Prod.ext (head z) toW
    have nextIn : present (y,w) := dest ▸ (p z).property
    simp only [after,before,dite_eq_left input,dite_eq_left nextIn,Option.some.injEq]
    exact congrArg f (Subtype.ext dest)
  obtain ⟨c,walk⟩ := orders_jumps es degree simple v P hp r before after safe move
  apply follows_of_next degree simple hp r p head back
  intro t
  let S := rawSlots es v P r degree simple hp
  let j := (pairing S).mate t
  let z := name degree simple hp r j
  let y := name degree simple hp r (finRotate _ t)
  have eq := circular walk t
  have md : (perimeter r P).get j=((perimeter r P).get t).swap := mate_name S t
  change after (((perimeter r P).get t).swap) = before ((perimeter r P).get (finRotate _ t)) at eq
  rw [←md] at eq
  have iz : present ((perimeter r P).get j) := z.property
  have iy : present ((perimeter r P).get (finRotate _ t)) := y.property
  simp only [after,before,dite_eq_left iz,dite_eq_left iy,Option.some.injEq] at eq
  exact eq.trans (target_name degree simple hp r p head back _)

end MostLikelyDelaunay.BitGridInputOrbitWalk
