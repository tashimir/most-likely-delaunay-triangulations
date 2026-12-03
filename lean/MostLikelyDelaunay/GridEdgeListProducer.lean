-- Supports "Coordinates for the cycles and bridges" in the paper.
import Mathlib.Data.List.Dedup
import MostLikelyDelaunay.GridContourPeeling
import MostLikelyDelaunay.GridRealizerPipeline
import MostLikelyDelaunay.PlaneEmbeddingInput
import MostLikelyDelaunay.GridInstance

namespace MostLikelyDelaunay.GridEdgeListProducer

open PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingChords PlaneEmbeddingTree
open PlaneEmbeddingSplice PlaneEmbeddingXor GridContourPeeling GridInsertion PlaneLayoutGrid

abbrev Arc := ℕ × ℕ
abbrev Coord := ℕ × ℕ
abbrev Rotation := List (ℕ × List ℕ)

def peer : Branch (Fin n) (Port n) → ℕ
  | .tip d => d.2.val
  | .node v _ _ => v.val

def orders (x : Row (n+1)) : ℕ → Branch (Fin n) (Port n) → Rotation
  | _,.tip _ => []
  | p,.node v l r =>
    let ns := if readBit _ x v.castSucc then [p,peer r,peer l] else [p,peer l,peer r]
    (v.val,ns)::(orders x v.val l ++ orders x v.val r)

def rotation (es : List (Port n)) (root : Fin n) : Option Rotation := do
  let P ← (blocks es)[root]
  let cs := terminalPairs P es root
  let x := (solve _ (matrix (rooted P) cs)).val
  return orders x (peer P.2) P.1 ++ orders x (peer P.1) P.2

def nextTo (ls : List ℕ) (a : ℕ) : ℕ :=
  (((ls++ls).dropWhile (fun b => b != a))[1]?).getD a

def tour (f : Arc → Arc) (start : Arc) : ℕ → Arc → List Arc
  | 0,_ => []
  | k+1,d => d :: (if f d=start then [] else tour f start k (f d))

def arcRows (rs : Rotation) : List Arc := rs.flatMap (fun p => p.2.map (fun v => (p.1,v)))

def nodesOf (n : ℕ) (rs : Rotation) (ds : List Arc) (face : Arc → ℕ) :=
  rs.map Prod.fst ++ ds.map (fun d => n+ds.idxOf d) ++
    (ds.map face).dedup.map (fun i => n+ds.length+i)

def collar (n : ℕ) (rs : Rotation) (d : Arc) : List ℕ × ((ℕ → List ℕ) × ℕ) :=
  let ns (u : ℕ) := (rs.lookup u).getD []
  let ds := arcRows rs
  let forward (p : Arc) : Arc := (p.2,nextTo (ns p.2) p.1)
  let backward (p : Arc) : Arc := (nextTo (ns p.1).reverse p.2,p.1)
  let cycle (f : Arc → Arc) (p : Arc) := tour f p ds.length p
  let face (p : Arc) := ((cycle forward p).map (fun e => ds.idxOf e)).min?.getD ds.length
  let corner (p : Arc) := n+ds.idxOf p
  let hub (p : Arc) := n+ds.length+face p
  let active := nodesOf n rs ds face
  let adj (v : ℕ) : List ℕ :=
    if v<n then (ns v).flatMap (fun w => [w,corner (w,v),corner (forward (w,v))])
    else if v<n+ds.length then
      let p := ds[v-n]?.getD d
      [p.1,corner (backward p),hub p,corner (forward p),p.2]
    else
      let p := ds[v-(n+ds.length)]?.getD d
      (cycle backward p).map corner
  (active,adj,corner d)

def fromRemovals (n : ℕ) (d : Arc) (active : List ℕ) (steps : List (Step ℕ)) :=
  let instr : List RankTape.Instr := steps.map (fun p => (p.vertex,p.left,p.right))
  let xy := (Pipeline.coords active.length ((d.1,d.2),active.map (fun i => (i:ℚ))) instr).val
  (active.zip xy).filter (fun p => decide (p.1<n))

def component (n : ℕ) (rs : Rotation) : Option (List (ℕ × Coord)) := do
  let d ← (arcRows rs).head?
  let (active,adj,tip) := collar n rs d
  let out ← peel d.1 d.2 adj active.length active [d.1,tip,d.2]
  return fromRemovals n d active out.steps

def combine : List (List (ℕ × Coord)) → ℕ → List (ℕ × Coord)
  | [],_ => []
  | b::bs,offset =>
    let shift := (b.map (fun v => v.2.1)).max?.getD 0 + 1
    b.map (fun p => (p.1,p.2.1+offset,p.2.2)) ++ combine bs (offset+shift)

def positions (es : List (Port n)) : Option (List Coord) := do
  let ids := (List.finRange n).filter (fun v => decide (key es v=v))
  let components ← ids.mapM (fun v => do let rs ← rotation es v; component n rs)
  let table := combine components 0
  (List.finRange n).mapM (fun v => table.lookup v.val)

structure Output (es : List (Port n)) where
  grid : GridInput n es.length
  labels : grid.g=es.get
  planar : meetsOnlyAtEnds grid

def compute (es : List (Port n)) : Option (Output es) := do
  let ps ← positions es
  if len : ps.length=n then
    if distinct : ps.Nodup then
      if loops : ∀ e∈es,e.1≠e.2 then
        let atV (v : Fin n) := ps.get (v.cast len.symm)
        let grid : GridInput n es.length := {
          g := es.get
          x := fun v => (atV v).1
          y := fun v => (atV v).2
          distinct := by
            intro i j eq
            have same := distinct.get_inj_iff.mp (show atV i=atV j from eq)
            exact Fin.ext (congrArg (fun i : Fin ps.length => i.val) same)
          loopless := fun e => loops _ (List.get_mem es e) }
        if ok : GridDrawingCheck.check grid=true then
          return ⟨grid,rfl,GridDrawingCheck.certifies grid ok⟩
        else none
      else none
    else none
  else none

def bound (raw : List Arc) := match raw with
  | [] => 0
  | _::_ => (raw.map (fun p : Arc => max p.1 p.2)).max?.getD 0 + 1

def bounded (n : ℕ) : List Arc → Option (List (Port n))
  | [] => some []
  | e::rs => do
    let a ← if h : e.1<n ∧ e.2<n then some (⟨e.1,h.1⟩,⟨e.2,h.2⟩) else none
    let rest ← bounded n rs
    return a::rest

def fromEdges (raw : List Arc) : Option (List Coord) := do
  let es ← bounded (bound raw) raw
  let out ← compute es
  return List.ofFn (fun v => (out.grid.x v,out.grid.y v))

end MostLikelyDelaunay.GridEdgeListProducer
