-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarRowBits
import MostLikelyDelaunay.GridRecoveredActive
import MostLikelyDelaunay.GridRawBounds

namespace MostLikelyDelaunay.GridCollarConstructionBits

open GridEdgeListProducer BitArithmeticWords GridRecoveredFaceIndex GridCollarScanBits GridCollarTableBits
  GridCollarRowBits GridForest PlaneEmbeddingForest PlaneEmbeddingXor PlaneEmbeddingInput PlaneEmbeddingOrder
  PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable PlaneEmbeddingSplice PlaneEmbeddingTree

def material (n w : ℕ) (rs : Rotation) (seed : Arc) : Meter (Rotation × ℕ) :=
  let ds:=arcRows rs
  let a:=init n w rs seed
  let t:=mapRun w (fun k => let r:=readRow n w rs ds seed k; ⟨(k,r.val),r.cost+slot w⟩) a.val.1
  ⟨(t.val,a.val.2),t.cost+a.cost+(4*(rs.length+ds.length)+4)*slot w⟩

def materialCap (w s : ℕ) := (s+1)*(rowCap w s+slot w+slot w)+initCap w s+(8*s+4)*slot w

theorem table (n w s : ℕ) (rs : Rotation) (seed : Arc) (safe : fits rs s) (arcs : (arcRows rs).length≤s)
    (num : (collar n rs seed).1.length≤s) :
    (material n w rs seed).val=((collar n rs seed).1.map (fun k => (k,(collar n rs seed).2.1 k)),(collar n rs seed).2.2) ∧
    (material n w rs seed).cost≤materialCap w s := by
  let ds:=arcRows rs
  let bag:=init n w rs seed
  let f (k : ℕ) : Meter (ℕ × List ℕ) := let r:=readRow n w rs ds seed k; ⟨(k,r.val),r.cost+slot w⟩
  have out:=init_spec n w s rs seed safe arcs
  have row (k : ℕ) := read_spec n w s rs seed k safe arcs
  have fc (k : ℕ) : (f k).cost≤rowCap w s+slot w := Nat.add_le_add_right (row k).2 _
  have z:=map_spec w f bag.val.1 (rowCap w s+slot w) (fun k _ => fc k)
  have small : bag.val.1.length≤s := by change (init n w rs seed).val.1.length≤s;rw [out.1];exact num
  refine ⟨?_,?_⟩
  · apply Prod.ext
    · change (mapRun w f bag.val.1).val=_
      rw [z.1]
      have data : bag.val.1=(collar n rs seed).1 := congrArg Prod.fst out.1
      rw [data]
      exact List.map_congr_left (fun k _ => congrArg (Prod.mk k) (row k).1)
    · change (init n w rs seed).val.2=(collar n rs seed).2.2
      exact congrArg (fun t : List ℕ × ℕ => t.2) out.1
  · change (mapRun w f bag.val.1).cost+bag.cost+_≤_
    apply Nat.add_le_add (Nat.add_le_add (z.2.trans (Nat.mul_le_mul_right _ (by omega))) out.2)
    apply Nat.mul_le_mul_right
    have := safe.1
    omega

def capSize (n : ℕ) := 8*(n+1)

theorem physical_bounds {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
    (degree : ∀ u,(atVertex es u).length=3) (hp : (blocks es)[v]=some P) (x : Row (n+1)) (seed : Arc) :
    fits (output x P) (capSize n) ∧ (arcRows (output x P)).length≤capSize n ∧
    (collar n (output x P) seed).1.length≤capSize n := by
  have A : (output x P).length=(nodes P).card := by simpa [projected] using congrArg Multiset.card (output_keys x P)
  have B:=table_size degree hp x
  have C:=PlaneEmbeddingSize.component_size es v P hp
  have E:=(GridRecoveredActive.length_bound degree hp x)
  change (GridRecoveredLabels.active n (output x P)).length≤_ at E
  refine ⟨⟨by unfold capSize;omega,?_⟩,by unfold capSize;omega,?_⟩
  · intro r hr
    obtain ⟨y,a,b,c,rfl,_⟩:=members es degree v P hp x r hr
    change 3≤8*(n+1);omega
  · rw [GridRecoveredLabels.collar_active]
    unfold capSize;omega

theorem polynomial_cap (n : ℕ) : materialCap (capSize n) (capSize n)≤1000000000*(n+1)^4 := by
  unfold materialCap rowCap groupCap stepCap cornerCap initCap faceCap slot capSize
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]

theorem from_rows {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
    (degree : ∀ u,(atVertex es u).length=3) (hp : (blocks es)[v]=some P) (x : Row (n+1)) (seed : Arc) :
    let rs:=output x P
    let c:=collar n rs seed
    (material n (capSize n) rs seed).val=(c.1.map (fun k => (k,c.2.1 k)),c.2.2) ∧
    (material n (capSize n) rs seed).cost≤1000000000*(n+1)^4 ∧
    ∀ k,(readRow n (capSize n) rs (arcRows rs) seed k).cost≤rowCap (capSize n) (capSize n) := by
  obtain ⟨safe,arcs,nodes⟩:=physical_bounds degree hp x seed
  have both:=table n (capSize n) (capSize n) (output x P) seed safe arcs nodes
  exact ⟨both.1,both.2.trans (polynomial_cap n),
    fun k => (read_spec n (capSize n) (capSize n) (output x P) seed k safe arcs).2⟩

end MostLikelyDelaunay.GridCollarConstructionBits
