-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredStars

namespace MostLikelyDelaunay.GridRecoveredOldStars

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredFaceIndex GridRecoveredLabels
  GridTriangularCollar GridRecoveredMap PlaneEmbeddingPorts PlaneEmbeddingHandshake GridRecoveredStars

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

private theorem groupOf (d : Dart es v) :
    [d.val.2.val, GridCollarReads.corner n (output x P) (encode (twin d)),
      GridCollarReads.corner n (output x P) (GridRecoveredFaceIndex.next (output x P) (encode (twin d)))]=
      destinations (mapData degree simple hp x) (label degree simple hp x) (d,.ab) 3 := rfl

private theorem nine {D V F : Type} (m : MapData D V F) (g : Node V D F→ℕ) (a b c : D)
    (ab : m.step (m.rev a)=b) (bc : m.step (m.rev b)=c) :
    destinations m g (a,.ab) 9=destinations m g (a,.ab) 3 ++
      destinations m g (b,.ab) 3 ++ destinations m g (c,.ab) 3 := by
  subst b c
  rfl

theorem old_star (seed : Arc) (u : Vertex es v) :
    ∃ d : Dart es v,tail d=u ∧
    (collar n (output x P) seed).2.1 (label degree simple hp x (.old u))=
      destinations (mapData degree simple hp x) (label degree simple hp x) (d,.ab) 9 ∧
    Function.minimalPeriod (around (mapData degree simple hp x)) (d,Side.ab)=9 := by
  let rs := output x P
  have member : key es u.val=key es v := by
    simpa only [localVertices,Finset.mem_filter,Finset.mem_univ,true_and] using u.property
  obtain ⟨p,entry,e⟩ := List.mem_map.mp ((presence es v u.val P hp x).2 member)
  obtain ⟨u',a,b,c,eq,inc⟩ := members es degree v P hp x p entry
  subst p
  have eu : u'=u.val := Fin.ext e
  subst u'
  have read : rs.lookup u.val.val=some [a.val,b.val,c.val] :=
    lookup_of_member _ (output_nodup _ _ _ hp _) entry
  have dartOf (z : Fin n) (hz : z=a ∨ z=b ∨ z=c) : (u.val,z)∈darts es := by
    have h : (u.val,z) ∈ (↑(atVertex es u.val) : Multiset (Port n)) := by rw [inc];simpa using hz
    exact (List.mem_filter.mp h).1
  let da : Dart es v := ⟨(u.val,a),dartOf _ (.inl rfl),member⟩
  let db : Dart es v := ⟨(u.val,b),dartOf _ (.inr (.inl rfl)),member⟩
  let dc : Dart es v := ⟨(u.val,c),dartOf _ (.inr (.inr rfl)),member⟩
  let m := mapData degree simple hp x
  let g := label degree simple hp x
  obtain ⟨ab,ac,bc⟩ := different es simple _ _ _ _ inc
  obtain ⟨turnA,turnB,turnC⟩ := cyclic_steps _ _ _ ab ac bc
  have step {i j : Dart es v} {w t : Fin n} (a₁ : encode i=(u.val.val,w.val))
      (a₂ : encode j=(u.val.val,t.val)) (s : nextTo [a.val,b.val,c.val] w.val=t.val) :
      m.step (m.rev i)=j := by
    apply encode_inj
    change GridRecoveredFaceIndex.next rs (encode (m.rev i))=encode j
    have rev : encode (m.rev i)=(w.val,u.val.val) := congrArg Prod.swap a₁
    rw [rev]
    change (u.val.val,nextTo ((rs.lookup u.val.val).getD []) w.val)=encode j
    rw [read,a₂]
    exact congrArg (Prod.mk _) s
  have stepA : m.step (m.rev da)=db := step rfl rfl turnA
  have stepB : m.step (m.rev db)=dc := step rfl rfl turnB
  have stepC : m.step (m.rev dc)=da := step rfl rfl turnC
  have straight := nine m g da db dc stepA stepB
  refine ⟨da,rfl,?_,?_⟩
  · change GridCollarReads.row n rs seed u.val.val=destinations m g (da,.ab) 9
    rw [GridCollarReads.old_row rs seed u.val.isLt,read,straight,←groupOf degree simple hp x da,
      ←groupOf degree simple hp x db,←groupOf degree simple hp x dc]
    rfl
  · have hp₃ : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply Function.minimalPeriod_eq_prime_pow (p:=3) (k:=1)
    · intro eq
      change (m.step (m.rev da),Side.ab)=(da,.ab) at eq
      rw [stepA] at eq
      exact ab (congrArg (fun t : Dart es v × Side => t.1.val.2.val) eq.symm)
    · change (m.step (m.rev (m.step (m.rev (m.step (m.rev da))))),Side.ab)=(da,.ab)
      rw [stepA,stepB,stepC]

end MostLikelyDelaunay.GridRecoveredOldStars
