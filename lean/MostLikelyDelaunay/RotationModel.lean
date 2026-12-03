-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ContourJoin
import MostLikelyDelaunay.PlaneEmbeddingRotationBits
import MostLikelyDelaunay.BuildCircuit

namespace MostLikelyDelaunay.RotationModel
open WordMachine PlaneEmbeddingForest PlaneEmbeddingSplice GridEdgeListProducer
open CompilePair (pairWord)
open CompileLists (pack)
open CompileUnary (tally)
open ForestFromEdges (vertex)
open PlaneEmbeddingTree (readBit)
open PlaneEmbeddingXor (Row)

def row (r : ℕ × List ℕ) := pairWord (tally r.1) (pack tally r.2)
def encoding := pack row

abbrev Event (n : ℕ) := Sum (Port n) (Fin n)
abbrev Tree (n : ℕ) := Branch (Fin n) (Port n)
def token : Event n → Word := Sum.elim VertexContour.tip VertexContour.node
def label : Event n → Option (Fin n) := Sum.elim (fun _=>none) some
def peerOf : Event n → ℕ := Sum.elim (fun d=>d.2.val) Fin.val
def evs : Tree n → List (Event n)
  | .tip e=>[.inl e]
  | .node v l r=>.inr v::(evs l++(.inr v::(evs r++[.inr v])))

theorem tour_eq (b : Tree n) : (evs b).map token=VertexContour.tour b := by
  induction b with
  | tip=>rfl
  | node v l r hl hr=>
    simp only [evs,VertexContour.tour,List.map_cons,List.map_append,List.map_nil,hl,hr,
      List.cons_append,List.append_assoc]
    rfl

def firstPeer (p : ℕ) (xs : List (Event n)) := xs.head?.elim p peerOf

@[simp] theorem first_evs (p : ℕ) (b : Tree n) : firstPeer p (evs b)=peer b := by cases b <;> rfl
@[simp] theorem first_cons (p : ℕ) (x : Event n) (xs) : firstPeer p (x::xs)=peerOf x := rfl
@[simp] theorem first_nil (p : ℕ) : firstPeer p ([] : List (Event n))=p := rfl
theorem first_append (p : ℕ) (xs ys : List (Event n)) :
    firstPeer p (xs++ys)=firstPeer (firstPeer p ys) xs := by cases xs <;> rfl

def near (q : Fin n) (p : ℕ) : List (Event n) → List ℕ
  | []=>[]
  | t::ts=>(if t=.inr q then [firstPeer p ts] else [])++near q p ts

theorem near_append (q : Fin n) (p : ℕ) (xs ys : List (Event n)) :
    near q p (xs++ys)=near q (firstPeer p ys) xs++near q p ys := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.cons_append,near,first_append,ih,List.append_assoc]

theorem near_node (q v : Fin n) (p : ℕ) (l r : Tree n) :
    near q p (evs (.node v l r))=
    (if v=q then [peer l] else [])++near q v.val (evs l)++
    (if v=q then [peer r] else [])++near q v.val (evs r)++(if v=q then [p] else []) := by
  simp only [evs,near,near_append,first_append,first_evs,first_cons,first_nil,peerOf,Sum.elim_inr,
    Sum.inr.injEq,List.append_nil,List.append_assoc]

theorem near_missing (q : Fin n) (b : Tree n) (p : ℕ) (h:q∉vertices b) :
    near q p (evs b)=[] := by
  induction b generalizing p with
  | tip=>rfl
  | node v l r hl hr=>
    have out : v≠q ∧ q∉vertices l ∧ q∉vertices r := by simp [vertices] at h; aesop
    simp [near_node,out.1,hl _ out.2.1,hr _ out.2.2]

structure Local (n : ℕ) where
  name : Fin n
  parent : ℕ
  left : ℕ
  right : ℕ

def spec (p : ℕ) : Tree n → List (Local n)
  | .tip _=>[]
  | .node v l r=>⟨v,p,peer l,peer r⟩::(spec v.val l++spec v.val r)

def made (x : Row (n+1)) (r : Local n) : ℕ × List ℕ :=
  (r.name.val,if readBit _ x r.name.castSucc then [r.parent,r.right,r.left] else [r.parent,r.left,r.right])

theorem made_spec (x : Row (n+1)) (p : ℕ) (b : Tree n) : (spec p b).map (made x)=orders x p b := by
  induction b generalizing p with
  | tip=>rfl
  | node v l r hl hr=>simp [spec,orders,made,hl,hr]

theorem spec_member (p : ℕ) (b : Tree n) (y : Local n) (h:y∈spec p b) : y.name∈vertices b := by
  induction b generalizing p with
  | tip=>simp [spec] at h
  | node v l r hl hr=>
    simp only [spec,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · simp [vertices]
    · simp [vertices,hl _ h]
    · simp [vertices,hr _ h]

theorem neighbours (b : Tree n) (p : ℕ) (y : Local n)
    (nd : (vertices b).Nodup) (h:y∈spec p b) :
    near y.name p (evs b)=[y.left,y.right,y.parent] := by
  induction b generalizing p with
  | tip=>simp [spec] at h
  | node v l r hl hr=>
    have H:({v}+(vertices l+vertices r)).Nodup:=by simpa only [vertices,add_assoc] using nd
    obtain ⟨_,nlr,apart⟩:=Multiset.nodup_add.mp H
    obtain ⟨nl,nr,sep⟩:=Multiset.nodup_add.mp nlr
    have no : v∉vertices l ∧ v∉vertices r := by
      have hv : v∉vertices l+vertices r := Multiset.disjoint_left.mp apart (by simp)
      simpa using hv
    simp only [spec,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · simp [near_node,near_missing _ _ _ no.1,near_missing _ _ _ no.2]
    · have m:=spec_member _ _ _ h
      have ne:v≠y.name:=fun eq=>no.1 (eq ▸ m)
      simp [near_node,ne,near_missing _ _ _ (Multiset.disjoint_left.mp sep m),hl _ nl h]
    · have m:=spec_member _ _ _ h
      have ne:v≠y.name:=fun eq=>no.2 (eq ▸ m)
      simp [near_node,ne,near_missing _ _ _ (Multiset.disjoint_left.mp sep.symm m),hr _ nr h]

end MostLikelyDelaunay.RotationModel
