-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GridSparseLabelBits
import MostLikelyDelaunay.GridPeelListBits
import MostLikelyDelaunay.ReadDecoder

namespace MostLikelyDelaunay.DecoderBits

open BitArithmeticWords

abbrev Face := ℕ × ℕ × ℕ
def labels (f : Face) := [f.1,f.2.1,f.2.2]
def set (f : Face) := (labels f).toFinset
def faceSet (fs : List Face) := (fs.map set).toFinset
def fits (w : ℕ) (f : Face) := ∀ x∈labels f,x.bits.length≤w

def included (w : ℕ) (a b : Face) : Meter Bool :=
  GridPeelListBits.all (fun x => let z:=GridSparseLabelBits.seek w x (labels b); ⟨z.val.2,z.cost+1⟩) (labels a)

theorem included_spec (w : ℕ) (a b : Face) (fit : fits w a) :
    (included w a b).val=decide (set a ⊆ set b) ∧ (included w a b).cost≤40*(w+3) := by
  let f (x : ℕ) : Meter Bool:=let z:=GridSparseLabelBits.seek w x (labels b); ⟨z.val.2,z.cost+1⟩
  have row (x) (h : x∈labels a) : (f x).val=decide (x∈labels b) ∧ (f x).cost≤12*w+26 := by
    obtain ⟨ok,work⟩:=GridSparseLabelBits.seek_spec w x (fit x h) (labels b)
    refine ⟨congrArg Prod.snd ok,?_⟩; change (GridSparseLabelBits.seek w x (labels b)).cost+1 ≤ _
    rw [show (labels b).length=3 from rfl] at work; omega
  have ⟨value,cost⟩:=GridPeelListBits.all_spec f (labels a) _ (fun x h=>(row x h).2)
  refine ⟨?_,?_⟩
  · change (GridPeelListBits.all f (labels a)).val=_
    rw [value,Bool.eq_iff_iff,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro ok z hz
      have mem:=List.mem_toFinset.mp hz
      exact List.mem_toFinset.mpr (of_decide_eq_true ((row z mem).1.symm.trans (ok z mem)))
    · intro ok z hz; rw [(row z hz).1]
      exact decide_eq_true (List.mem_toFinset.mp (ok (List.mem_toFinset.mpr hz)))
  · change (GridPeelListBits.all f (labels a)).cost≤_
    rw [show (labels a).length=3 from rfl] at cost; omega

def equalFace (w : ℕ) (a b : Face) : Meter Bool :=
  let ab:=included w a b
  let ba:=included w b a
  ⟨ab.val && ba.val,ab.cost+ba.cost+1⟩

theorem equal_spec (w : ℕ) (a b : Face) (ha : fits w a) (hb : fits w b) :
    (equalFace w a b).val=decide (set a=set b) ∧ (equalFace w a b).cost≤81*(w+3) := by
  obtain ⟨ab,c⟩:=included_spec w a b ha
  obtain ⟨ba,d⟩:=included_spec w b a hb
  refine ⟨?_,by dsimp only [equalFace]; omega⟩
  rw [Bool.eq_iff_iff]; simp only [equalFace,ab,ba,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

def lookup (w : ℕ) (a : Face) : List Face → Meter Bool
  | [] => ⟨false,1⟩
  | f::fs => let h:=equalFace w a f; let r:=lookup w a fs
             ⟨h.val || r.val,h.cost+r.cost+1⟩

theorem lookup_spec (w : ℕ) (a : Face) (ha : fits w a) (fs : List Face) (ok : ∀ f∈fs,fits w f) :
    (lookup w a fs).val=decide (set a∈faceSet fs) ∧ (lookup w a fs).cost≤fs.length*(81*(w+3)+1)+1 := by
  induction fs with
  | nil => simp [lookup,faceSet]
  | cons f fs ih =>
    have ⟨value,cost⟩:=ih (fun g h => ok g (.tail _ h))
    have ⟨eq,bound⟩:=equal_spec w a f ha (ok _ (.head _))
    refine ⟨?_,?_⟩
    · have member : set a∈faceSet (f::fs) ↔ set a=set f ∨ set a∈faceSet fs := by
        change _ ∈ ((set f)::(fs.map set)).toFinset ↔ _ ∨ _
        simp only [List.mem_toFinset,List.mem_cons,faceSet]
      change ((equalFace w a f).val || (lookup w a fs).val)=_
      rw [Bool.eq_iff_iff,eq,value,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      exact member.symm
    · dsimp only [lookup]; rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

def triple (v : Fin 4→ℕ) (ac side : Bool) : Face :=
  match ac,side with
  | true,false => (v 0,v 1,v 2)
  | true,true => (v 0,v 2,v 3)
  | false,false => (v 0,v 1,v 3)
  | false,true => (v 1,v 2,v 3)

theorem triple_set (v : Fin 4→ℕ) (ac side : Bool) : set (triple v ac side)=ReadDecoder.labelledFace v ac side := by
  cases ac <;> cases side <;> simp [set,labels,triple,ReadDecoder.labelledFace]

theorem triple_fits (v : Fin 4→ℕ) {w : ℕ} (fit : ∀ i,(v i).bits.length≤w) (ac side : Bool) :
    fits w (triple v ac side) := by
  intro x hx; cases ac <;> cases side <;> simp [labels,triple] at hx <;>
    rcases hx with rfl|rfl|rfl <;> apply fit

def sign (w : ℕ) (fs : List Face) (v : Fin 4→ℕ) : Meter (Option Bool) :=
  let f (s side : Bool):=lookup w (triple v (!s) side) fs
  ⟨ReadDecoder.cellSign (fun s side => (f s side).val),
    (f true false).cost+(f true true).cost+(f false false).cost+(f false true).cost+4⟩

theorem sign_spec (w : ℕ) (fs : List Face) (ok : ∀ f∈fs,fits w f)
    (v : Fin 4→ℕ) (fit : ∀ i,(v i).bits.length≤w) :
    (sign w fs v).val=ReadDecoder.cellSign (fun s side => decide (ReadDecoder.labelledFace v (!s) side∈faceSet fs)) ∧
    (sign w fs v).cost≤4*(fs.length*(81*(w+3)+1)+2) := by
  let f (s side : Bool):=lookup w (triple v (!s) side) fs
  have h (s side : Bool) := lookup_spec w (triple v (!s) side) (triple_fits v fit _ _) fs ok
  refine ⟨?_,?_⟩
  · change ReadDecoder.cellSign (fun s side => (f s side).val)=_
    apply congrArg ReadDecoder.cellSign; funext s side; exact (h s side).1.trans (by rw [triple_set])
  · dsimp only [sign]; linarith only [(h true false).2,(h true true).2,(h false false).2,(h false true).2]

end MostLikelyDelaunay.DecoderBits
