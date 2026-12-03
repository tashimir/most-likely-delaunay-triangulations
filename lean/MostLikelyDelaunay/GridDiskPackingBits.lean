-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPackedTables
import MostLikelyDelaunay.GridCollarScanBits
import MostLikelyDelaunay.FaceCostFolds

namespace MostLikelyDelaunay.GridDiskPackingBits
open BitArithmeticWords GridCollarScanBits GridEdgeListProducer GridComponentSeparation

def high (c : Table) := (c.map (fun p => p.2.1)).max?.getD 0

theorem high_cons (a : ℕ×Coord) (c : Table) : high (a::c)=max a.2.1 (high c) := by
  simp only [high,List.map_cons,List.max?_cons]
  cases (c.map (fun p => p.2.1)).max? <;> simp

theorem high_lt (c : Table) (cap : ℕ) (pos : 0<cap) (h : ∀ p∈c,p.2.1<cap) : high c<cap := by
  induction c with
  | nil => exact pos
  | cons a c ih => rw [high_cons]; exact max_lt (h a (.head _)) (ih fun y hy => h y (.tail _ hy))

def rows (w off : ℕ) : Table → Meter (Table×ℕ)
  | [] => ⟨([],0),slot w⟩
  | a::c =>
    let t := rows w off c
    let p := ripple false w a.2.1 off 0
    let h := FaceCost.maxWord w a.2.1 t.val.2
    ⟨((a.1,p.val.1,a.2.2)::t.val.1,h.val),t.cost+p.cost+h.cost+slot w⟩

theorem rows_exact (w off : ℕ) (c : Table) (h : ∀ p∈c,p.2.1+off<2^w) :
    (rows w off c).val=(c.map (fun a => (a.1,shift off a.2)),high c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have tail := ih (fun y hy => h y (.tail _ hy))
    have atA := h a (.head _)
    have small := high_lt c (2^w) (by positivity) (fun y hy => by have := h y (.tail _ hy); omega)
    simp only [rows,tail,add_exact _ _ _ atA,FaceCost.maxWord_exact (by omega : a.2.1<2^w) small,
      List.map_cons,high_cons,shift]

theorem rows_cost (w off : ℕ) (c : Table) : (rows w off c).cost≤(c.length+1)*(2*slot w) := by
  induction c with
  | nil => simp [rows]; omega
  | cons a c ih =>
    change _+_+_+slot w≤(c.length+1+1)*(2*slot w)
    rw [Nat.succ_mul,ripple_cost,FaceCost.maxWord_cost]; unfold slot at *; omega

def pack (w : ℕ) : List Table → ℕ → Meter Table
  | [],_ => ⟨[],slot w⟩
  | c::cs,off =>
    let t := rows w off c
    let step := ripple false w t.val.2 1 0
    let next := ripple false w off step.val.1 0
    let r := pack w cs next.val.1
    ⟨t.val.1++r.val,t.cost+step.cost+next.cost+r.cost+(c.length+1)*slot w⟩

theorem pack_exact (w cap : ℕ) (pos : 0<cap) (cs : List Table) (off : ℕ)
    (small : ∀ c∈cs,∀ p∈c,p.2.1<cap) (space : off+cs.length*cap<2^w) :
    (pack w cs off).val=combine cs off := by
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih =>
    have hc := small c (.head _)
    rw [List.length_cons,Nat.succ_mul] at space
    have hc' := high_lt c cap pos hc
    have row := rows_exact w off c (fun p hp => by have := hc p hp; omega)
    have step := add_exact w (high c) 1 (by omega)
    have next := add_exact w off (high c+1) (by omega)
    have tail := ih (off+(high c+1)) (fun y hy => small y (.tail _ hy)) (by omega)
    simp only [pack,row,step,next,tail,combine_start]; rfl

theorem pack_cost (w lim : ℕ) (cs : List Table) (off : ℕ) (size : ∀ c∈cs,c.length≤lim) :
    (pack w cs off).cost≤(cs.length+1)*((lim+2)*(4*slot w)) := by
  induction cs generalizing off with
  | nil => simp [pack]; nlinarith [Nat.zero_le (lim*slot w)]
  | cons c cs ih =>
    dsimp only [pack]
    have tail := ih (ripple false w off (ripple false w (rows w off c).val.2 1 0).val.1 0).val.1 (fun z hz => size z (.tail _ hz))
    have rc := rows_cost w off c
    have lc := size c (.head _)
    have mul := Nat.mul_le_mul_right (slot w) lc
    rw [List.length_cons,Nat.succ_mul]
    simp only [ripple_cost]
    unfold slot at *
    nlinarith only [tail,rc,mul,Nat.zero_le (lim*w),Nat.zero_le lim,Nat.zero_le w]

theorem packed_length (lim : ℕ) (cs : List Table) (off : ℕ) (size : ∀ c∈cs,c.length≤lim) :
    (combine cs off).length≤cs.length*lim := by
  induction cs generalizing off with
  | nil => simp [combine]
  | cons c cs ih =>
    rw [combine_start,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    have := ih (off+span c) (fun z hz => size z (.tail _ hz))
    have := size c (.head _); omega

end MostLikelyDelaunay.GridDiskPackingBits
