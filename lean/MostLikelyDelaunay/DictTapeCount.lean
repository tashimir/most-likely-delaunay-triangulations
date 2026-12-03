-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.DictTapeCount
open BitArithmeticWords DecoderBits DecoderProgram
open DecoderTape

def count : List Bool → Meter ℕ
  | [] => ⟨0,1⟩
  | _::s => let a:=count s; ⟨a.val+1,a.cost+2*a.val.bits.length+4⟩

theorem counted (s : List Bool) : (count s).val=s.length ∧ (count s).cost≤4*(s.length+1)^2 := by
  induction s with
  | nil => decide
  | cons h s ih =>
    dsimp only [count]
    rw [ih.1]
    have z:=DictPrimitives.bits_bound s.length
    refine ⟨rfl,?_⟩
    simp only [List.length_cons]
    nlinarith only [ih.2,z,Nat.zero_le s.length]

def plus (a b : Meter ℕ) (sep : ℕ) : Meter ℕ :=
  ⟨a.val+b.val+sep,a.cost+b.cost+4*(a.val+b.val+sep+1)⟩

def Fits (K : ℕ) (a : Meter ℕ) := a.cost≤K*(a.val+1)^2

theorem plus_fit {a b : Meter ℕ} {K L : ℕ} (ra : Fits K a) (rb : Fits L b) (d : ℕ) :
    Fits (K+L+4) (plus a b d) := by
  unfold Fits at *
  change _+_+4*(a.val+b.val+d+1)≤(K+L+4)*(a.val+b.val+d+1)^2
  have h:=Nat.add_le_add ra rb
  apply (Nat.add_le_add_right h _).trans
  ring_nf;omega

def listC (f : α→Meter ℕ) : List α → Meter ℕ
  | [] => ⟨1,1⟩
  | x::xs => plus (f x) (listC f xs) 1

theorem list_exact (f : α→Meter ℕ) (xs : List α) :
    (listC f xs).val=DecoderTape.table (fun x=>(f x).val) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x).val+(listC f xs).val+1=(f x).val+1+_
    rw [ih];omega

theorem list_fit (K : ℕ) (f : α→Meter ℕ) (per : ∀ x,Fits K (f x)) (xs : List α) :
    Fits (K+8) (listC f xs) := by
  induction xs with
  | nil => change 1≤(K+8)*(1+1)^2;omega
  | cons x xs ih =>
    have h:=Nat.add_le_add (per x) ih
    apply (Nat.add_le_add_right h _).trans
    change K*((f x).val+1)^2+(K+8)*((listC f xs).val+1)^2+4*((f x).val+(listC f xs).val+1+1)≤
      (K+8)*((f x).val+(listC f xs).val+1+1)^2
    ring_nf;omega

def number (v : ℕ) :=count v.bits
def quartet (q : Quartet) :=listC number (List.ofFn q)
def face (f : Face) :=listC number (labels f)
def edge (e : ℕ×ℕ) :=plus (number e.1) (number e.2) 2
def rowC (r : Row) :=plus (plus (number r.name) (quartet r.marked) 0) (listC quartet r.cycle) 1
def blockC (b : Block) :=plus (listC rowC b.rows) (listC quartet b.bridges) 1
def run (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) :=
  plus (plus (listC face fs) (listC edge es) 0) (listC blockC bs) 1

theorem evaluated (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) :
    (run fs es bs).val=DecoderTape.width fs es bs := by
  simp only [run,plus,list_exact,face,edge,blockC,rowC,quartet,number,fun xs=>(counted xs).1,
    Nat.add_zero,DecoderTape.width]
  rfl

theorem run_bound (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) :
    (run fs es bs).cost≤200*(DecoderTape.width fs es bs+1)^2 := by
  have hn (x : ℕ) : Fits 4 (number x) := by
    change (count x.bits).cost≤4*((count x.bits).val+1)^2
    rw [(counted _).1];exact (counted x.bits).2
  have hq (q : Quartet) : Fits 12 (quartet q):=list_fit 4 number hn _
  have hF (f : Face) : Fits 12 (face f):=list_fit 4 number hn _
  have hE (e : ℕ×ℕ) : Fits 12 (edge e):=plus_fit (hn _) (hn _) 2
  have hr (r : Row) : Fits 44 (rowC r):=plus_fit (plus_fit (hn _) (hq _) 0) (list_fit 12 quartet hq _) 1
  have hb (b : Block) : Fits 76 (blockC b):=plus_fit (list_fit 44 rowC hr _) (list_fit 12 quartet hq _) 1
  have total : Fits 132 (run fs es bs):=plus_fit (plus_fit (list_fit 12 face hF _) (list_fit 12 edge hE _) 0)
    (list_fit 76 blockC hb _) 1
  unfold Fits at total
  rw [evaluated] at total
  exact total.trans (Nat.mul_le_mul_right _ (by decide : 132≤200))

end MostLikelyDelaunay.DictTapeCount
