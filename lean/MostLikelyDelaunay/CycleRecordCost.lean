-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CycleRecords
import MostLikelyDelaunay.CellRealizationCost
import MostLikelyDelaunay.BitArithmeticFace

namespace MostLikelyDelaunay.CycleRecordCost

open FaceCost FaceCost.Code CellRealization CycleRecords

instance : Width ℤ := ⟨fun z => width (z:ℚ)⟩
instance : Width Dir := ⟨fun _ => 2⟩

def integer : Code ℤ ℚ := ⟨fun z => (z:ℚ),fun z => width z+2,.plus (.times (.k 2) .var) (.k 2),
  fun z => by change width z+(width z+2)≤2*width z+2; omega⟩

def orient : Code (Grid × Grid) Dir :=
  let ax := compose integer (left fstC)
  let ay := compose integer (right fstC)
  let bx := compose integer (left sndC)
  let byy := compose integer (right sndC)
  ifC (ltQ bx ax) (constC .west) (ifC (ltQ ax bx) (constC .east)
    (ifC (ltQ byy ay) (constC .south) (constC .north)))

theorem orient_exact (p q : Grid) : orient.val (p,q)=direction p q := by
  change (if decide ((q.1:ℚ)<p.1) then _ else if decide ((p.1:ℚ)<q.1) then _ else
    if decide ((q.2:ℚ)<p.2) then _ else _)=_
  simp [direction,constC]

abbrev RecordInput := (Grid × ℚ) × (Dir × Dir)
def frame : Code RecordInput Cell where
  val x := cycleCell x.1.1 x.2.1 x.2.2 x.1.2
  cost x := width x+25
  cap := .plus (.times (.k 2) .var) (.k 35)
  valid x := by
    change width (x.1.1.1:ℚ)+width (x.1.1.2:ℚ)+width x.1.2+7+(width x+25)≤2*width x+35
    have : width x=width (x.1.1.1:ℚ)+width (x.1.1.2:ℚ)+width x.1.2+8 := by
      change width (x.1.1.1:ℚ)+width (x.1.1.2:ℚ)+1+width x.1.2+1+(2+2+1)+1=_; omega
    omega

def emitter : Code (ℚ × Window) Cell :=
  let prev := left (left sndC)
  let z := right (left sndC)
  let nextPt := right sndC
  compose frame (pair (pair z fstC) (pair (compose orient (pair z nextPt)) (compose orient (pair z prev))))

theorem emitter_exact (t : ℚ) (w : Window) : emitter.val (t,w)=cycleRecord t w := by
  change cycleCell _ (orient.val _) (orient.val _) _=_
  rw [orient_exact,orient_exact]; rfl

private theorem window_width {M : ℕ} {first prev : Grid} {xs : List Grid} (f : width first≤M)
    (p : width prev≤M) (h : ∀ z∈xs,width z≤M) :
    ∀ win∈aux first prev xs,width win≤3*M+2 := by
  induction xs generalizing prev with
  | nil => simp [aux]
  | cons z zs ih =>
    intro win mem
    have hz := h z (by simp)
    have ht (x) (hx : x∈zs) := h x (.tail _ hx)
    rcases List.mem_cons.mp mem with rfl|inside
    · have hh : width (zs.headD first)≤M := by cases zs with
        | nil => exact f
        | cons y ys => exact ht y (by simp)
      change width prev+width z+1+width (zs.headD first)+1≤_; omega
    · exact ih hz ht win inside

def windowCode : Code (List Grid) (List Window) where
  val := windows

  cost xs := 6*(xs.length+1)*(width xs+8)
  cap := let a := P.plus .var (.k 1)
         .plus (.plus (.times .var (.plus (.times (.k 3) .var) (.k 3))) (.k 1))
           (.times (.times (.k 6) a) (.plus .var (.k 8)))
  valid xs := by
    have len := length_le_width xs
    have size : width (windows xs)≤xs.length*(3*width xs+3)+1 := by
      cases xs with
      | nil => decide
      | cons x xs =>
        let ys := x::xs
        have last : ys.getLastD (0,0) ∈ ys := by change (x::xs).getLastD _ ∈ x::xs; rw [List.getLastD_cons]; exact List.getLastD_mem_cons
        have h := window_width (first:=x) (prev:=ys.getLastD (0,0)) (xs:=ys)
          (M:=width ys) (width_le_of_mem (List.mem_cons_self ..)) (width_le_of_mem last)
          (fun _ => width_le_of_mem)
        have counts := congrArg List.length (middle ys)
        simp only [List.length_map] at counts
        have out := listWidth_bound (windows ys) (3*width ys+2) h
        simpa only [counts,Nat.add_assoc] using out
    change _ ≤ width xs*(3*width xs+3)+1+6*(width xs+1)*(width xs+8)
    exact Nat.add_le_add (size.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right len 1)))

abbrev Input := (List (List Grid) × List Grid) × (ℚ × ℚ)
def makeBridge : Code (Grid × ℚ) Cell where
  val x := bridgeCell x.1 x.2
  cost x := width x+3
  cap := .plus (.times (.k 2) .var) (.k 11)
  valid x := by
    change width (x.1.1:ℚ)+width (x.1.2:ℚ)+width x.2+7+(width x+3)≤2*width x+11
    have : width x=width (x.1.1:ℚ)+width (x.1.2:ℚ)+1+width x.2+1 := rfl
    omega

def records : Code Input (List Cell) :=
  let one : Code (Input × List Grid) (List Cell) :=
    mapWith (compose windowCode sndC) (compose emitter (pair (compose (left sndC) (left fstC)) sndC))
  let body := compose concatC (mapWith (left fstC) one)
  let bridges := mapWith (right fstC) (compose makeBridge (pair sndC (compose (right sndC) fstC)))
  compose appendC (pair body bridges)

theorem records_exact (cs : List (List Grid)) (bs : List Grid) (t t' : ℚ) :
    records.val ((cs,bs),(t,t'))=cells cs bs t t' := by
  change (cs.map (fun xs => (windows xs).map (fun w => emitter.val (t,w)))).flatten ++ _ = _
  simp only [emitter_exact]; rfl

theorem records_polynomial : ∃ C k : ℕ, ∀ x : Input,
    width (records.val x)+records.cost x≤C*(width x+1)^k := by
  obtain ⟨C,k,h⟩ := records.cap.power
  exact ⟨C,k,fun x => (records.valid x).trans (h _)⟩

end MostLikelyDelaunay.CycleRecordCost
