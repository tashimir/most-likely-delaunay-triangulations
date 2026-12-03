-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.LayoutTour
import MostLikelyDelaunay.LayoutLists

namespace MostLikelyDelaunay.LayoutFaceLabels
open LayoutCode LayoutIndex LayoutFaces LayoutTour LayoutLists WordMachine
open GridEdgeListProducer
abbrev RD := Rotation×Arc
abbrev Seed := ℕ×Rotation
abbrev Query := Seed×Arc

def cycleF : Op RD (List Arc) :=
  (var.pair ((fst.comp arcs).comp LayoutCode.length)).comp
    (run forward (fun rs m h d ok=>(LayoutBounds.step_safe rs m h d ok).1))
def cycleB : Op RD (List Arc) :=
  (var.pair ((fst.comp arcs).comp LayoutCode.length)).comp
    (run backward (fun rs m h d ok=>(LayoutBounds.step_safe rs m h d ok).2))

def face : Op RD ℕ :=
  let ds:=fst.comp arcs
  let indices:=(ds.pair cycleF).comp ((snd.pair fst).comp (idx arc_inj)).mapE
  ((ds.comp LayoutCode.length).pair indices).comp mind

def rank : Op RD ℕ := (snd.pair (fst.comp arcs)).comp (idx arc_inj)
def corner : Op Query ℕ := fst.L.add ((fst.R.pair snd).comp rank)
def baseHub : Op Seed ℕ := fst.add (snd.comp (arcs.comp LayoutCode.length))
def hub : Op Query ℕ := (fst.comp baseHub).add ((fst.R.pair snd).comp face)

def active : Op Seed (List ℕ) :=
  let ds:=snd.comp arcs
  let originals:=snd.comp (OpMap fst)
  let corners:=(var.pair ds).comp corner.mapE
  let labels:=((snd.pair ds).comp face.mapE).comp (dedup injectNat)
  let hubs:=((baseHub.pair labels).comp (fst.add snd).mapE)
  (((originals.pair corners).comp app).pair hubs).comp app

theorem rank_arc (d : Arc) (ds : List Arc) :
    (idx arc_inj).val (d,ds)=ds.idxOf d := by
  induction ds with
  | nil=>rfl
  | cons e es ih=>
    dsimp only [idx] at ih ⊢
    simp only [List.idxOf_cons,beq_iff_eq,ih]

def faceId (rs : Rotation) (d : Arc) :=
  let ds:=arcRows rs
  let f (p : Arc) := (p.2,nextTo ((rs.lookup p.2).getD []) p.1)
  ((tour f d ds.length d).map (fun e=>ds.idxOf e)).min?.getD ds.length

theorem cycle_forward (rs : Rotation) (d : Arc) :
    cycleF.val (rs,d)=tour (fun p=>(p.2,nextTo ((rs.lookup p.2).getD []) p.1)) d (arcRows rs).length d := by
  change tour (fun p=>forward.val (rs,p)) d (arcs.val rs).length d=_
  simp only [forward_value,arcs_value]

theorem cycle_backward (rs : Rotation) (d : Arc) :
    cycleB.val (rs,d)=tour (fun p=>(nextTo ((rs.lookup p.1).getD []).reverse p.2,p.1)) d (arcRows rs).length d := by
  change tour (fun p=>backward.val (rs,p)) d (arcs.val rs).length d=_
  simp only [backward_value,arcs_value]

theorem face_value (rs : Rotation) (d : Arc) : face.val (rs,d)=faceId rs d := by
  change mind.val ((arcRows rs).length,(cycleF.val (rs,d)).map (fun p=>(idx arc_inj).val (p,arcRows rs)))=_
  rw [mind_eq,cycle_forward];simp only [rank_arc,faceId]

theorem corner_value (n : ℕ) (rs : Rotation) (p : Arc) :
    corner.val ((n,rs),p)=n+(arcRows rs).idxOf p :=
  congrArg (n+·) (rank_arc p (arcRows rs))

theorem hub_value (n : ℕ) (rs : Rotation) (p : Arc) :
    hub.val ((n,rs),p)=n+(arcRows rs).length+faceId rs p :=
  congrArg (n+(arcRows rs).length+·) (face_value rs p)

theorem active_value (n : ℕ) (rs : Rotation) :
    active.val (n,rs)=nodesOf n rs (arcRows rs) (faceId rs) := by
  change (rs.map Prod.fst ++ (arcRows rs).map (fun p=>n+(idx arc_inj).val (p,arcRows rs))) ++
    (((arcRows rs).map (fun p=>face.val (rs,p))).dedup.map (fun i=>n+(arcRows rs).length+i))=_
  simp only [rank_arc,face_value,nodesOf,List.append_assoc]

end MostLikelyDelaunay.LayoutFaceLabels
