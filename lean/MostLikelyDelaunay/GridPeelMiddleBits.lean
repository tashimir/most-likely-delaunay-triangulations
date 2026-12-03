-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridPeelListBits
import MostLikelyDelaunay.GridContourPeeling

namespace MostLikelyDelaunay.GridPeelListBits
open BitArithmeticWords GridContourPeeling

def scanTo (keep : Bool) (u : ℕ) : List ℕ → Meter (List ℕ)
  | [] => ⟨[],1⟩
  | x::xs =>
    let t:=equal u x
    if t.val then ⟨if keep then [] else x::xs,t.cost+1⟩ else
      let r:=scanTo keep u xs
      ⟨if keep then x::r.val else r.val,t.cost+r.cost+x+3⟩

theorem scan_spec (keep : Bool) (u h : ℕ) (xs : List ℕ) (hu : u≤h) (fit : Fits h xs) :
    (scanTo keep u xs).val=(if keep then xs.takeWhile (fun v => v != u) else xs.dropWhile (fun v => v != u)) ∧
    (scanTo keep u xs).cost≤xs.length*(6*h+8)+1 := by
  induction xs with
  | nil => cases keep <;> simp [scanTo]
  | cons x xs ih =>
    have ⟨eq,tc⟩ := equal_spec u x
    have hx := fit x List.mem_cons_self
    have ⟨rec,bound⟩ := ih (fun w hw => fit w (.tail _ hw))
    by_cases hit : u=x
    · subst x
      have test : (equal u u).val=true := by simpa using eq
      cases keep <;> simp [scanTo,test] <;> nlinarith
    · have test : (equal u x).val=false := by rw [eq]; exact decide_eq_false hit
      have skip : (x != u)=true := bne_iff_ne.mpr (Ne.symm hit)
      cases keep <;> simp [scanTo,test,skip,rec] <;> nlinarith

def interval (l r : ℕ) (ns : List ℕ) : Meter (Option (List ℕ)) :=
  let left:=scanTo false l (ns++ns)
  let base:=left.cost+(ns.map (fun x => x+2)).sum+3
  match left.val with
  | [] => ⟨none,base⟩
  | _::rest =>
    let existsR:=contains r rest
    if existsR.val then
      let mid:=scanTo true r rest
      ⟨some mid.val,base+existsR.cost+mid.cost+2⟩
    else ⟨none,base+existsR.cost+1⟩

theorem copy_bound (h : ℕ) (xs : List ℕ) (fit : Fits h xs) :
    (xs.map (fun x => x+2)).sum≤xs.length*(h+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := fit x List.mem_cons_self
    have tail := ih (fun w hw => fit w (.tail _ hw))
    simp only [List.map_cons,List.sum_cons,List.length_cons]; nlinarith

theorem interval_spec (l r h : ℕ) (ns : List ℕ) (hl : l≤h) (hr : r≤h) (fit : Fits h ns) :
    (interval l r ns).val=middle l r ns ∧ (interval l r ns).cost≤(ns.length+1)*(36*h+57) := by
  let raw:=ns++ns
  have valid : Fits h raw := by intro x hx; rcases List.mem_append.mp hx with yes|yes <;> exact fit _ yes
  obtain ⟨eq,t1⟩ := scan_spec false l h raw hl valid
  change (scanTo false l raw).val=raw.dropWhile (fun v => v != l) at eq
  have rawlen : raw.length=2*ns.length := by simp [raw,two_mul]
  have cp:=copy_bound h ns fit
  have named : ns++ns=raw := rfl
  cases split : (scanTo false l raw).val with
  | nil =>
    have none := split.symm.trans eq
    simp only [interval,middle,named,split,←none,List.isEmpty_nil,ite_true]
    rw [rawlen] at t1
    exact ⟨trivial,by nlinarith⟩
  | cons a rest =>
    have suffix : raw.dropWhile (fun v => v != l) <:+ raw := List.dropWhile_suffix _
    rw [←eq,split] at suffix
    have size := suffix.length_le
    have sub : Fits h rest := fun x hx => valid x (suffix.subset (.tail _ hx))
    have ⟨e,t2⟩:=contains_spec h r rest hr sub
    have ⟨q,t3⟩:=scan_spec true r h rest hr sub
    have smaller : rest.length≤2*ns.length := by simp only [List.length_cons] at size; omega
    have b2:=Nat.mul_le_mul_right (5*h+6) smaller
    have b3:=Nat.mul_le_mul_right (6*h+8) smaller
    rw [rawlen] at t1
    simp at cp
    by_cases hit : r∈rest
    · have test : (contains r rest).val=true := e.trans (decide_eq_true hit)
      simp [interval,middle,named,←eq,split,test,hit,q]
      nlinarith
    · have test : (contains r rest).val=false := e.trans (decide_eq_false hit)
      simp [interval,middle,named,←eq,split,test,hit]
      nlinarith
end MostLikelyDelaunay.GridPeelListBits
