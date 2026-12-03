-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DecoderCost

namespace MostLikelyDelaunay.DecoderTape
open DecoderProgram DecoderBits DecoderCost

def table (cost : α→ℕ) : List α→ℕ
  | [] => 1
  | a::xs => cost a + 1 + table cost xs

private theorem part {f : α→ℕ} {x : α} {xs : List α} (mem : x∈xs) : f x ≤ table f xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · dsimp only [table]; omega
    · have bound:=ih h; dsimp only [table]; omega

private theorem count (f : α→ℕ) (xs : List α) : xs.length≤table f xs := by
  induction xs with
  | nil => simp [table]
  | cons a xs ih => dsimp only [table,List.length_cons]; omega

def quad (q : Quartet) := table (fun n : ℕ => n.bits.length) (List.ofFn q)
def row (r : Row) := r.name.bits.length+quad r.marked+table quad r.cycle+1
def block (b : Block) := table row b.rows+table quad b.bridges+1
def tri (p : Face) := table (fun n : ℕ => n.bits.length) (labels p)
def arc (e : ℕ×ℕ):=e.1.bits.length+e.2.bits.length+2

def width (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) := table tri fs+table arc es+table block bs+1

private theorem qfit (q : Quartet) (i : Fin 4) : (q i).bits.length≤quad q :=
  part (f:=fun n : ℕ => n.bits.length) (show q i∈List.ofFn q from List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem row_count (rs : List Row) : size rs≤table row rs := by
  induction rs with
  | nil => simp [size,table]
  | cons r rs h =>
    change r.cycle.length+1+size rs≤row r+1+table row rs
    have bound := count quad r.cycle; dsimp only [row]; omega

private theorem small_of (b : Block) {w : ℕ} (fit : block b≤w) : small w b := by
  have r : table row b.rows≤w := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 1).trans fit)
  have br : table quad b.bridges≤w := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ 1).trans fit)
  refine ⟨(row_count _).trans r,(count ..).trans br,?_,?_⟩
  · intro x hx q hq i
    have bound := (part hx : row x≤table row b.rows).trans r
    have s1:=qfit q i
    dsimp only [row] at bound
    rcases List.mem_cons.mp hq with rfl|elem
    · omega
    · have c : quad q≤table quad x.cycle := part elem; omega
  · intro q m i; exact (qfit q i).trans ((part m).trans br)

theorem polynomial (fs : List Face) (es : List (ℕ×ℕ)) (bs : List Block) :
    let w:=width fs es bs
    (run w fs es bs).val=largest (bs.filterMap (eligible fs es)) ∧
    (run w fs es bs).cost≤10000*(w+1)^4 := by
  intro w
  have hf : table tri fs≤w := by dsimp [w,width]; omega
  have he : table arc es≤w := by dsimp [w,width]; omega
  have hb : table block bs≤w := by dsimp [w,width]; omega
  obtain ⟨v,c⟩:=decode w fs es bs ((count ..).trans hf) ((count ..).trans he) (by
    intro f m x mem; exact (part (f:=fun n : ℕ => n.bits.length) mem : x.bits.length≤tri f).trans ((part m).trans hf)) (by
    intro e m; have h:=(part m : arc e≤table arc es).trans he; dsimp [arc] at h; omega)
    (fun b h=> small_of b ((part h).trans hb))
  refine ⟨v,c.trans ?_⟩
  have l:=Nat.mul_le_mul_right (blockBudget w+w+2) ((count ..).trans hb)
  calc 1+bs.length*(blockBudget w+w+2) ≤ 1+w*(blockBudget w+w+2) := Nat.add_le_add_left l 1
       _ ≤ _ := by unfold blockBudget queryBudget; ring_nf; omega

end MostLikelyDelaunay.DecoderTape
