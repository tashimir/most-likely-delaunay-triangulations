-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelScanBits
import MostLikelyDelaunay.GridPeelTape

namespace MostLikelyDelaunay.GridPeelListBits
open GridDiskPeel GridDiskStars GridContourPeeling GridDiskFan GridInsertion BitArithmeticWords

def ends (a b : ℕ) : List ℕ→Meter Bool
  | [x,y] => let l:=equal a x; let r:=equal b y; ⟨l.val && r.val,l.cost+r.cost+5⟩
  | _ => ⟨false,4⟩

theorem ends_spec (a b h : ℕ) (xs : List ℕ) (ha : a≤h) (hb : b≤h) (fit : Fits h xs) :
    (ends a b xs).val=decide (xs=[a,b]) ∧ (ends a b xs).cost≤10*h+15 := by
  cases xs with
  | nil => simp [ends]
  | cons x xs =>
    cases xs with
    | nil => simp [ends]
    | cons y ys =>
      cases ys with
      | cons z zs => simp [ends]
      | nil =>
        obtain ⟨l,u⟩:=equal_spec a x
        obtain ⟨r,v⟩:=equal_spec b y
        refine ⟨?_,?_⟩
        · simp [ends,l,r,eq_comm]
        · have hx:=fit x (by simp); have hy:=fit y (by simp)
          dsimp only [ends]; omega

def erase (u : ℕ) : List ℕ→Meter (List ℕ)
  | [] => ⟨[],1⟩
  | x::xs =>
    let q:=equal u x
    if q.val then ⟨xs,q.cost+1⟩ else
      let r:=erase u xs; ⟨x::r.val,q.cost+r.cost+x+3⟩

theorem erase_spec (u h : ℕ) (xs : List ℕ) (hu : u≤h) (fit : Fits h xs) :
    (erase u xs).val=xs.erase u ∧ (erase u xs).cost≤xs.length*(6*h+8)+1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [erase]⟩
  | cons x xs ih =>
    obtain ⟨eq,tc⟩:=equal_spec u x
    obtain ⟨ok,tail⟩:=ih (fun z hz => fit z (.tail _ hz))
    have hx:=fit x List.mem_cons_self
    by_cases hit : u=x
    · subst x; simp [erase,eq]; nlinarith
    · have other : x≠u := Ne.symm hit
      simp [erase,eq,hit,other,ok]; nlinarith

def peeled (a b : ℕ) (row : ℕ→Meter (List ℕ)) : ℕ→List ℕ→List ℕ→Meter (Option (List (Step ℕ)))
  | fuel,active,outer =>
    let done:=ends a b outer
    if done.val then ⟨some [],done.cost+2⟩ else
      match fuel with
      | 0 => ⟨none,done.cost+2⟩
      | k+1 =>
        let search:=scanBits row active outer
        match search.val with
        | none => ⟨none,done.cost+search.cost+2⟩
        | some (s,mid) =>
          let next:=erase s.centre active
          let indices:=(cut s mid).new
          let rest:=peeled a b row k next.val indices
          let step : Step ℕ:=⟨s.centre,s.left,s.right⟩
          ⟨rest.val.map (step::·),done.cost+search.cost+next.cost+payload indices+
            s.centre+s.left+s.right+rest.cost+14⟩

def layer (h n C : ℕ) := scanBudget h n C+n*(7*h+10)+14*h+40

theorem run_spec {a b : ℕ} (row : ℕ→Meter (List ℕ)) {active outer} {M : Mesh ℕ}
    (D : Disk a b (fun v => (row v).val) active outer M) (fuel h n C : ℕ) (ha : a≤h) (hb : b≤h)
    (fit : Fits h active) (len : active.length≤n)
    (rows : ∀ u∈active,Fits h (row u).val ∧ (row u).val.length≤n ∧ (row u).cost≤C) :
    (peeled a b row fuel active outer).val=GridPeelTape.plan a b (fun v => (row v).val) fuel active outer ∧
    (peeled a b row fuel active outer).cost≤(fuel+1)*layer h n C := by
  induction fuel generalizing active outer M with
  | zero =>
    have ⟨eq,t⟩:=ends_spec a b h outer ha hb (fun v hv => fit _ (D.included _ hv))
    have bound : (ends a b outer).cost+2≤layer h n C := by dsimp [layer]; omega
    by_cases fin : outer=[a,b]
    · have yes := eq.trans (decide_eq_true fin)
      simpa only [peeled,yes,ite_true,GridPeelTape.plan,ite_eq_left fin,true_and,Nat.zero_add,one_mul] using And.intro (rfl : some ([] : List (Step ℕ))=some []) bound
    · have no := eq.trans (decide_eq_false fin)
      simp only [peeled,no,Bool.false_eq_true,ite_false,GridPeelTape.plan,ite_eq_right fin,Nat.zero_add,one_mul]
      exact ⟨trivial,bound⟩
  | succ k ih =>
    have fo : Fits h outer := fun v hv => fit v (D.included v hv)
    have ⟨done,td⟩:=ends_spec a b h outer ha hb fo
    by_cases fin : outer=[a,b]
    · have yes := done.trans (decide_eq_true fin)
      simp only [peeled,yes,ite_true,GridPeelTape.plan,ite_eq_left fin,true_and]
      have base : 10*h+17≤layer h n C := by unfold layer; omega
      exact (by omega : (ends a b outer).cost+2≤layer h n C) |>.trans
        (by nlinarith [Nat.zero_le ((k+1)*layer h n C)])
    · let R:=fun v => (row v).val
      obtain ⟨s,mid,chosen⟩:=scan_total D (disk_noncrossing a b R) fin
      obtain ⟨member,good⟩:=scan_selected chosen
      have form : s.outline=outer := by simpa using frames_sound [] outer member
      have old : (cut s mid).old=outer := (before_eq ..).trans form
      obtain ⟨N,after,_⟩:=successor (old.symm ▸ D) (selected_fan D form good)
      have fe : Fits h (active.erase s.centre) := fun x hx => fit x (List.mem_of_mem_erase hx)
      have le : (active.erase s.centre).length≤n := (List.erase_sublist.length_le).trans len
      have recurse:=ih after fe le (fun x hx => rows _ (List.mem_of_mem_erase hx))
      have real:=(scan_ungated D).trans chosen
      have lo : outer.length≤n := (List.Subperm.length_le (D.contourSimple.subperm D.included)).trans len
      obtain ⟨selected,time⟩:=scan_bits_spec row active outer h n C fit fo len lo (fun x hx => rows x (D.included x hx))
      have t : (scanBits row active outer).val=some (s,mid) := selected.trans real
      have fs : Fits h s.outline := form.symm ▸ fo
      have cs:=fs s.centre (by simp [Frame.outline])
      have sl:=fs s.left (by simp [Frame.outline])
      have sr:=fs s.right (by simp [Frame.outline])
      obtain ⟨er,te⟩:=erase_spec s.centre h active cs fit
      have sub : (cut s mid).new.length≤n := (List.Subperm.length_le (after.contourSimple.subperm after.included)).trans le
      have cp:=copy_bound h (cut s mid).new (fun x hx => fe x (after.included x hx))
      have v1:=Nat.mul_le_mul_right (6*h+8) len
      have v2:=Nat.mul_le_mul_right (h+2) sub
      change (peeled a b row k (active.erase s.centre) (cut s mid).new).val=GridPeelTape.plan a b (fun v => (row v).val) k (active.erase s.centre) (cut s mid).new ∧ (peeled a b row k (active.erase s.centre) (cut s mid).new).cost≤_ at recurse
      rw [peeled,GridPeelTape.plan]
      simp only [done,fin,decide_false,Bool.false_eq_true,ite_false,real,t,er]
      constructor
      · rw [recurse.1]; dsimp only [Bind.bind,Option.bind]; cases GridPeelTape.plan a b _ k _ _ <;> rfl
      · have localTime : (ends a b outer).cost+(scanBits row active outer).cost+(erase s.centre active).cost+
            payload (cut s mid).new+s.centre+s.left+s.right+14 ≤ layer h n C := by
          dsimp only [layer,payload]; nlinarith only [td,time,te,cp,v1,v2,cs,sl,sr,Nat.zero_le h]
        nlinarith only [localTime,recurse.2]
end MostLikelyDelaunay.GridPeelListBits
