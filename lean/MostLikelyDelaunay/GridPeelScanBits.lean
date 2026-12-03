-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelFrameBits

namespace MostLikelyDelaunay.GridPeelListBits
open BitArithmeticWords GridContourPeeling GridDiskFan

def payload (ns : List ℕ) := (ns.map (fun x => x+2)).sum

def makeFrames (pre : List ℕ) : List ℕ→Meter (List (Frame ℕ))
  | a::u::b::rest =>
    let s : Frame ℕ:=⟨pre,a,u,b,rest⟩
    let tail:=makeFrames (pre++[a]) (u::b::rest)
    ⟨s::tail.val,tail.cost+2*payload s.outline+8⟩
  | _ => ⟨[],2⟩

theorem make_spec (pre xs : List ℕ) (h n : ℕ) (fit : Fits h (pre++xs)) (len : pre.length+xs.length≤n) :
    (makeFrames pre xs).val=framesFrom pre xs ∧ (makeFrames pre xs).cost≤xs.length*(2*n*(h+2)+8)+2 := by
  induction pre,xs using framesFrom.induct with
  | case1 pre a u b rest ih =>
    have append : (pre++[a])++(u::b::rest)=pre++a::u::b::rest := by simp
    obtain ⟨next,time⟩:=ih (append.symm ▸ fit) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len)
    let s : Frame ℕ:=⟨pre,a,u,b,rest⟩
    have fo : s.outline=pre++a::u::b::rest := by simp [s,Frame.outline]
    have pc:=copy_bound h s.outline (fo.symm ▸ fit)
    have sz : s.outline.length≤n := by simpa only [fo,List.length_append] using len
    have up:=Nat.mul_le_mul_right (h+2) sz
    change _ ∧ _ + 2*payload s.outline+8≤_
    constructor
    · exact congrArg (s::·) next
    · dsimp only [payload,List.length_cons] at *; nlinarith
  | case2 xs pre stop =>
    have out : makeFrames pre xs=⟨[],2⟩ := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons y xs => cases xs with
                        | nil => rfl
                        | cons z zs => exact (stop x y z zs rfl).elim
    simp [out,framesFrom]

def tryFrame (row : ℕ→Meter (List ℕ)) (active : List ℕ) (s : Frame ℕ) :
    Meter (Option (Frame ℕ × List ℕ)) :=
  let ns:=row s.centre
  let filt:=keepActive active ns.val
  let hit:=candidates s filt.val
  ⟨hit.val.map (fun mid => (s,mid)),ns.cost+filt.cost+hit.cost+3⟩

def scanBits (row : ℕ→Meter (List ℕ)) (active outer : List ℕ) :=
  let frames:=makeFrames [] outer
  let pick:=find (tryFrame row active) frames.val
  (⟨pick.val,frames.cost+pick.cost+1⟩ : Meter (Option (Frame ℕ × List ℕ)))

def scanBudget (h n C : ℕ) := (n+1)*(C+6*score h n+20)

private theorem same_find {α β : Type} (f g : α→Option β) (xs : List α) (same : ∀ x∈xs, f x=g x) : xs.findSome? f=xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?_cons,same x List.mem_cons_self,ih (fun y hy => same y (.tail _ hy))]

theorem scan_bits_spec (row : ℕ→Meter (List ℕ)) (active outer : List ℕ) (h n C : ℕ)
    (fa : Fits h active) (fo : Fits h outer) (la : active.length≤n) (lo : outer.length≤n)
    (rows : ∀ u∈outer,Fits h (row u).val ∧ (row u).val.length≤n ∧ (row u).cost≤C) :
    (scanBits row active outer).val=scan (fun v => ((row v).val.filter (fun w => decide (w∈active)))) outer ∧
    (scanBits row active outer).cost≤scanBudget h n C := by
  obtain ⟨fe,ft⟩:=make_spec [] outer h n (by simpa using fo) (by simpa using lo)
  let B:=C+4*score h n+6
  let select (s : Frame ℕ):=(candidate s (((row s.centre).val).filter (fun w => decide (w∈active)))).map (fun mid => (s,mid))
  have each (s : Frame ℕ) (mem : s∈framesFrom [] outer) :
      (tryFrame row active s).val=select s ∧ (tryFrame row active s).cost≤B := by
    have form : s.outline=outer := by simpa using frames_sound [] outer mem
    have on : s.centre∈outer := by rw [←form]; simp [Frame.outline]
    obtain ⟨rn,rl,rc⟩:=rows _ on
    obtain ⟨ok,cost⟩:=keep_spec active (row s.centre).val h n fa rn la
    let peers:=(keepActive active (row s.centre).val).val
    have valid : Fits h peers := by
      intro x hx
      dsimp only [peers] at hx
      rw [ok] at hx
      exact rn _ (List.mem_filter.mp hx).1
    have small : peers.length≤n := by dsimp only [peers]; rw [ok]; exact (List.length_filter_le ..).trans rl
    obtain ⟨eq,tc⟩:=candidates_spec s peers h n valid (form.symm ▸ fo) small (form.symm ▸ lo)
    constructor
    · change (candidates s peers).val.map _=(candidate s (((row s.centre).val).filter (fun w => decide (w∈active)))).map _
      rw [eq]; simp only [peers,ok]
    · change (row s.centre).cost+_+_+3≤B
      have scale:=Nat.mul_le_mul_right (n*(5*h+6)+h+4) rl
      dsimp only [B,score] at *
      nlinarith only [rc,cost,tc,scale,Nat.zero_le (n*n*h),Nat.zero_le (n*h),Nat.zero_le (n*n),Nat.zero_le n,Nat.zero_le h]
  obtain ⟨value,bound⟩:=find_spec (tryFrame row active) (framesFrom [] outer) B (fun s hs => (each s hs).2)
  constructor
  · dsimp only [scanBits]; rw [fe,value]
    apply same_find
    intro s hs; exact (each s hs).1
  · dsimp only [scanBits]; rw [fe,GridPeelSearchCost.frames_count] at *
    have v1:=Nat.mul_le_mul_right (2*n*(h+2)+8) lo
    have v2:=Nat.mul_le_mul_right (B+1) (show outer.length-2≤n by omega)
    dsimp only [B,scanBudget,score] at *
    nlinarith only [ft,bound,v1,v2,Nat.zero_le (n*n*n*h),Nat.zero_le (n*n*n),Nat.zero_le (n*n*h),
      Nat.zero_le (n*n),Nat.zero_le (n*h),Nat.zero_le n,Nat.zero_le h,Nat.zero_le C]
end MostLikelyDelaunay.GridPeelListBits
