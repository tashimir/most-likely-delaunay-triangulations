-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarRotations
import MostLikelyDelaunay.BitGridInputOriginalEuler

namespace MostLikelyDelaunay.GridRecoveredMap

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingXor
  PlaneEmbeddingRotationRows PlaneEmbeddingProducer PlaneEmbeddingHandshake PlaneEmbeddingSplice
  PlaneEmbeddingStars BitGridInputOriginalEuler BitGridInputFaceReach BitGridInputFirstReturn
  BitGridInputEmbedding BitGridInputOrbitTransfer GridTriangularCollar

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n}

abbrev Vertex (es : Edges (Fin n)) (v : Fin n) := ↥(localVertices es v)

def tail (d : Dart es v) : Vertex es v :=
  ⟨d.val.1,by simpa only [localVertices, Finset.mem_filter, Finset.mem_univ, true_and] using d.property.2⟩

def reverse (d : Dart es v) : Dart es v :=
  ⟨d.val.swap, (dart_mem _ _).2 (by simpa only [Prod.swap_swap] using ((dart_mem _ _).1 d.property.1).symm),
   (dart_key es d.val d.property.1).symm.trans d.property.2⟩

def twin : Equiv.Perm (Dart es v) :=
  ⟨reverse,reverse,fun _ => rfl,fun _ => rfl⟩

theorem no_loops (simple : (darts es).Nodup) (d : Dart es v) : tail d ≠ tail (twin d) := by
  obtain ⟨⟨a,b⟩,h⟩ := d
  intro eq
  have same : a=b := congrArg Subtype.val eq
  subst b
  have mem : (a,a)∈es := by simpa using (dart_mem es _).1 h.1
  exact (List.nodup_append.mp simple).2.2 (a,a) mem (a,a) (List.mem_map.mpr ⟨_,mem,rfl⟩) rfl

theorem simple_dart (d e : Dart es v) (h : tail d=tail e) (t : tail (twin d)=tail (twin e)) :
    d=e := Subtype.ext (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val t))

variable (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup)
  {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1))

noncomputable def mapData :
    MapData (Dart es v) (Vertex es v) (Classes (forward degree simple hp r)) where
  tail := tail
  face := mark _
  rev := twin
  step := permutation degree simple hp r
  reverse_reverse _ := rfl
  next_tail _ := rfl
  next_face d := (same_step _ d).symm
  proper := no_loops simple
  face_long d := by
    intro eq
    exact forward_back degree simple hp r d (congrArg (fun a : Dart es v => a.val.1) eq)

theorem same_face (d e : Dart es v) :
    (mapData degree simple hp r).face d=(mapData degree simple hp r).face e ↔
       (permutation degree simple hp r).SameCycle d e :=
  Quotient.eq.trans (orbit_agrees (permutation degree simple hp r))

theorem star_orbit (d e : Dart es v) (same : tail d=tail e) :
    Orbit (fun a => (mapData degree simple hp r).step ((mapData degree simple hp r).rev a)) d e := by
  let z (a : Dart es v) := forward degree simple hp r (reverse a)
  change Orbit z d e
  have eq : e.val.1=d.val.1 := congrArg Subtype.val same.symm
  obtain ⟨a,b,c,look,inc⟩ := at_dart degree hp r (reverse d)
  change (output r P).lookup d.val.1.val=some [a.val,b.val,c.val] at look
  change incident es d.val.1 a b c at inc
  obtain ⟨ab,ac,bc⟩:=different es simple _ _ _ _ inc
  obtain ⟨f,g,h⟩:=cyclic_steps _ _ _ ab ac bc
  have step (x : Dart es v) (whereAt : x.val.1=d.val.1) :
      (z x).val.2.val=GridEdgeListProducer.nextTo [a.val,b.val,c.val] x.val.2.val := by
    change GridEdgeListProducer.nextTo (((output r P).lookup x.val.1.val).getD []) x.val.2.val=_
    rw [whereAt,look]; rfl
  have choices (x : Dart es v) (whereAt : x.val.1=d.val.1) :
      x.val.2.val=a.val ∨ x.val.2.val=b.val ∨ x.val.2.val=c.val := by
    have inside : (d.val.1,x.val.2)∈atVertex es d.val.1 := by
      simpa [atVertex,←whereAt] using x.property.1
    change (d.val.1,x.val.2)∈(↑(atVertex es d.val.1) : Multiset (Port n)) at inside
    rw [inc] at inside
    simpa [Fin.ext_iff] using inside
  have one := step d rfl
  have two := step (z d) rfl
  have covers : e.val.2.val=d.val.2.val ∨ e.val.2.val=(z d).val.2.val ∨ e.val.2.val=(z (z d)).val.2.val := by
    rcases choices d rfl with hd|hd|hd <;> rcases choices e eq with he|he|he <;>
      simp only [hd,f,g,h] at one <;> simp only [one,f,g,h] at two <;> grind
  have onePath : Orbit z d (z d) := .rel _ _ rfl
  have twoPath : Orbit z d (z (z d)) := .trans _ _ _ onePath (.rel _ _ rfl)
  rcases covers with v₀|v₁|v₂
  · have done : d=e := Subtype.ext (Prod.ext eq.symm (Fin.ext v₀.symm))
    exact done ▸ .refl _
  · have done : z d=e := Subtype.ext (Prod.ext eq.symm (Fin.ext v₁.symm))
    exact done ▸ onePath
  · have done : z (z d)=e := Subtype.ext (Prod.ext eq.symm (Fin.ext v₂.symm))
    exact done ▸ twoPath

theorem collar_vertex_orbit (p q : Dart es v × GridTriangularCollar.Side)
    (same : start (mapData degree simple hp r) p=start (mapData degree simple hp r) q) :
    Orbit (around (mapData degree simple hp r)) p q :=
  vertex_orbit _ (star_orbit degree simple hp r)
    (fun _ _ h => Quotient.exact h) _ _ same

theorem dart_count (es : Edges (Fin n)) (v : Fin n) (simple : (darts es).Nodup) :
    Nat.card (Dart es v)=2*(localEdges es v).length := by
  let keep (d : Port n) := key es d.1 == key es v
  let ds := (darts es).filter keep
  let equiv : Dart es v ≃ ↥ds.toFinset :=
    Equiv.subtypeEquivRight (fun d => by simp [ds,keep])
  have ds_count : Nat.card (Dart es v)=ds.length := by
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,
      List.toFinset_card_of_nodup (simple.filter _)]
  have both (l : List (Port n)) (sub : ∀ e∈l,e∈es) :
      ((l.map Prod.swap).filter keep).length=(l.filter keep).length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have same : keep e.swap=keep e := by
        simp only [keep,Prod.fst_swap,dart_key es e ((dart_mem es e).2 (.inl (sub e (by simp))))]
      simp only [List.map_cons,List.filter_cons,same]
      split <;> simp [ih (fun f h => sub f (.tail _ h))]
  rw [ds_count]
  simp only [ds,darts,List.filter_append,List.length_append,both es (fun _ h => h),two_mul]
  rfl

theorem recovered_map (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, BitGridInputEmbedding.rotation es v=some (P,r) ∧ ∃ hp : (blocks es)[v]=some P,
      GridEdgeListProducer.rotation es v=some (output r P) ∧
      Nat.card (Vertex es v)+Nat.card (Classes (forward degree simple hp r))=(localEdges es v).length+2 ∧
        ∀ d e : Dart es v, (mapData degree simple hp r).face d=(mapData degree simple hp r).face e ↔
            (permutation degree simple hp r).SameCycle d e := by
  obtain ⟨P,r,h,hp,rows,_,eu⟩:=original_euler es v degree simple planar
  exact ⟨P,r,h,hp,rows,by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using eu,
    same_face degree simple hp r⟩

theorem collar_euler (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, GridEdgeListProducer.rotation es v=some (output r P) ∧ ∃ hp : (blocks es)[v]=some P,
      (Nat.card (Vertex es v)+Nat.card (Dart es v)+Nat.card (Classes (forward degree simple hp r))) +
          3*Nat.card (Dart es v)=(localEdges es v).length+4*Nat.card (Dart es v)+2 := by
  obtain ⟨P,r,_,hp,rows,eu,_⟩ := recovered_map es v degree simple planar
  exact ⟨P,r,rows,hp,by omega⟩

end MostLikelyDelaunay.GridRecoveredMap
