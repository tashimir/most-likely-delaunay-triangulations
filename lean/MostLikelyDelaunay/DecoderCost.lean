-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DecoderProgram

namespace MostLikelyDelaunay.DecoderCost
open DecoderProgram DecoderBits BitArithmeticWords

def valid (w : ℕ) (q : Quartet) := ∀ i,(q i).bits.length≤w
def small (w : ℕ) (b : Block) :=
  size b.rows≤w ∧ b.bridges.length≤w ∧ (∀ r∈b.rows,∀ q∈r.marked::r.cycle,valid w q) ∧
  (∀ q∈b.bridges,valid w q)

def queryBudget (w : ℕ) := 4*(w*(81*(w+3)+1)+2)
def blockBudget (w : ℕ) := (1+w*(queryBudget w+w+10)) + (1+w*(queryBudget w+2)) +
  (1+w*(2*(w*(4*w+8)+1)+3))+4

def read (fs : List Face) (v : Quartet) :=
  ReadDecoder.cellSign (fun s side => decide (ReadDecoder.labelledFace v (!s) side∈faceSet fs))
def safe (es : List (ℕ×ℕ)) (xs : List ℕ) := es.all (fun e=>!(decide (e.1∈xs) && decide (e.2∈xs)))
def eligible (fs : List Face) (es : List (ℕ×ℕ)) (b : Block) :=
  let r:=read fs
  let xs:=selected r b.rows
  if aligned r b.rows && (b.bridges.all (fun q=>(r q).isSome)) && safe es xs then some xs else none

theorem rows_length (rs : List Row) : rs.length≤size rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs h => change rs.length+1≤r.cycle.length+1+size rs; omega

theorem selected_length (f : Quartet→Option Bool) (rs : List Row) : (selected f rs).length≤rs.length := by
  simpa [selected] using List.length_filter_le (fun (r : Row) => f r.marked==some true) rs

theorem edge_spec (w : ℕ) (xs : List ℕ) (es : List (ℕ×ℕ)) (h : xs.length≤w)
    (fit : ∀ e∈es,e.1.bits.length≤w ∧ e.2.bits.length≤w) :
    (edges w xs es).val=safe es xs ∧ (edges w xs es).cost≤1+es.length*(2*(w*(4*w+8)+1)+3) := by
  let f (e : ℕ×ℕ) : Meter Bool:=
    let a:=GridSparseLabelBits.seek w e.1 xs; let b:=GridSparseLabelBits.seek w e.2 xs
    ⟨!(a.val.2 && b.val.2),a.cost+b.cost+2⟩
  have each (e) (m : e∈es) : (f e).val=(!(decide (e.1∈xs) && decide (e.2∈xs))) ∧
      (f e).cost≤2*(w*(4*w+8)+1)+2 := by
    obtain ⟨a,ca⟩:=GridSparseLabelBits.seek_spec w e.1 (fit e m).1 xs
    obtain ⟨b,cb⟩:=GridSparseLabelBits.seek_spec w e.2 (fit e m).2 xs
    refine ⟨by dsimp only [f];rw [a,b],?_⟩
    dsimp only [f]
    have le:=Nat.mul_le_mul_right (4*w+8) h; omega
  obtain ⟨val,cost⟩:=DecoderProgram.all_spec f es _ (fun e m=>(each e m).2)
  refine ⟨?_,cost⟩
  change (all f es).val=_; rw [val,Bool.eq_iff_iff,List.all_eq_true]
  change _ ↔ es.all _=true
  rw [List.all_eq_true]
  exact ⟨fun h e m=>(each e m).1.symm.trans (h e m), fun h e m=>(each e m).1.trans (h e m)⟩

theorem block_spec (w : ℕ) (fs : List Face) (es : List (ℕ×ℕ)) (b : Block)
    (fsize : fs.length≤w) (ef : es.length≤w) (faces : ∀ f∈fs,fits w f)
    (ends : ∀ e∈es,e.1.bits.length≤w ∧ e.2.bits.length≤w) (h : small w b) :
    (runBlock w fs es b).val=eligible fs es b ∧ (runBlock w fs es b).cost≤blockBudget w ∧
      ∀ S,(runBlock w fs es b).val=some S → S.length≤w := by
  have atom q (cap : valid w q) : (sign w fs q).val=read fs q ∧ (sign w fs q).cost≤queryBudget w := by
    obtain ⟨val,bd⟩:=sign_spec w fs faces q cap
    exact ⟨val,bd.trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_right _ fsize) 2))⟩
  obtain ⟨rs,rc⟩:=rows_spec w fs (read fs) _ b.rows (fun r h' q hq=>atom q (h.2.2.1 r h' q hq))
  let pred (q : Quartet) : Meter Bool:=let s:=sign w fs q; ⟨s.val.isSome,s.cost+1⟩
  obtain ⟨bridges,bc⟩:=all_spec pred b.bridges _ (fun q m=>Nat.add_le_add_right (atom q (h.2.2.2 q m)).2 1)
  have seen : (all pred b.bridges).val=b.bridges.all (fun q=>(read fs q).isSome) := by
    rw [bridges,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    have eq q (mem : q∈b.bridges) : (pred q).val=(read fs q).isSome := by dsimp only [pred]; rw [(atom _ (h.2.2.2 _ mem)).1]
    exact ⟨fun h q m=>(eq q m).symm.trans (h q m),fun h q m=>(eq q m).trans (h q m)⟩
  have len:=(selected_length (read fs) b.rows).trans ((rows_length b.rows).trans h.1)
  obtain ⟨indep,ic⟩:=edge_spec w _ es len ends
  have exactVal : (runBlock w fs es b).val=eligible fs es b := by
    dsimp only [runBlock,eligible]; rw [rs,show (all _ b.bridges).val=_ from seen,indep]
  refine ⟨exactVal,?_,?_⟩
  · dsimp only [runBlock,blockBudget]
    rw [rs]
    have h₁:=Nat.mul_le_mul_right (queryBudget w+w+10) h.1
    have h₂:=Nat.mul_le_mul_right (queryBudget w+1+1) h.2.1
    have h₃:=Nat.mul_le_mul_right (2*(w*(4*w+8)+1)+3) ef
    change (rows w fs b.rows).cost+(all pred b.bridges).cost+(edges w (selected (read fs) b.rows) es).cost+4 ≤ _
    rw [show queryBudget w+1+1=queryBudget w+2 by omega] at bc h₂
    omega
  · intro S eq; rw [exactVal] at eq
    dsimp only [eligible] at eq
    split at eq
    · exact Option.some.inj eq ▸ len
    · contradiction

def largest : List (List ℕ) → List ℕ
  | [] => []
  | x::xs => let y:=largest xs; if y.length≤x.length then x else y

theorem decode (w : ℕ) (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block)
    (fsize : fs.length≤w) (ef : es.length≤w) (faces : ∀ f∈fs,fits w f)
    (ends : ∀ e∈es,e.1.bits.length≤w ∧ e.2.bits.length≤w) (bound : ∀ b∈bs,small w b) :
    (run w fs es bs).val=largest (bs.filterMap (eligible fs es)) ∧
    (run w fs es bs).cost ≤ 1+bs.length*(blockBudget w+w+2) := by
  induction bs with
  | nil => simp [run,largest]
  | cons b bs ih =>
    obtain ⟨v,cost⟩:=ih (fun q h=>bound q (.tail _ h))
    obtain ⟨x,y,z⟩:=block_spec w fs es b fsize ef faces ends (bound _ (.head _))
    cases h : (runBlock w fs es b).val with
    | none =>
      have skip:=x.symm.trans h
      simp only [run,h,List.filterMap_cons,skip,v]
      exact ⟨trivial, by rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega⟩
    | some S =>
      have keep:=x.symm.trans h
      obtain ⟨c,d⟩:=longer_spec S (run w fs es bs).val
      have fit:=z S h
      simp only [run,h,List.filterMap_cons,keep,largest]
      refine ⟨by rw [c,v];split <;> simp_all,?_⟩
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

end MostLikelyDelaunay.DecoderCost
