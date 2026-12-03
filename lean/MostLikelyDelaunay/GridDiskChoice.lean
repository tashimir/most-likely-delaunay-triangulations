-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskCorner

namespace MostLikelyDelaunay.GridDiskFan

open GridContourPeeling BitGridInputBoundary

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem triple (xs : List V) (k : ℕ) (h : k+2<xs.length) :
    xs.take k ++ xs[k]::xs[k+1]::xs[k+2]::xs.drop (k+3)=xs := by
  rw [←List.drop_eq_getElem_cons (i:=k+2),←List.drop_eq_getElem_cons (i:=k+1),←List.drop_eq_getElem_cons (i:=k)]
  exact List.take_append_drop ..

def scan (rotation : V → List V) (outline : List V) :=
  (framesFrom [] outline).findSome? fun s =>
    (candidate s (rotation s.centre)).map (fun mid => (s,mid))

private theorem scan_of_entry {α β} {f : α → Option β} {xs : List α} {w out}
    (member : w∈xs) (success : f w=some out) : ∃ y, xs.findSome? f=some y := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨out,by simp [success]⟩
    · obtain ⟨y,hy⟩ := ih tail
      cases found : f x with
      | none => exact ⟨y,by simp [found,hy]⟩
      | some z => exact ⟨z,by simp [found]⟩

theorem choose_on_disk {B : ℕ} (vs : Fin (B+1) → V) (rot : V → List V) (hB : 2≤B)
    (sym : ∀ u v, v∈rot u → u∈rot v) (irr : ∀ v, v∉rot v)
    (simple : ∀ v, (rot v).Nodup)
    (nonalternating : NoCross vs (fun u v => v∈rot u))
    (exterior : ∀ s∈framesFrom [] (List.ofFn vs),
      consecutive s.right s.left (rot s.centre) ∨ consecutive s.right s.left (rot s.centre).reverse) :
    ∃ y, scan rot (List.ofFn vs)=some y := by
  obtain ⟨i,_,pos,lt,free⟩ := label_ear vs (fun u v => v∈rot u) hB nonalternating (fun {a b} => sym a b) irr
  let xs := List.ofFn vs
  let k := i.val-1
  have next : k+1=i.val := by dsimp [k]; omega
  have bound : k+2<xs.length := by simp [xs,k]; omega
  let s : Frame V := ⟨xs.take k,xs[k],xs[k+1],xs[k+2],xs.drop (k+3)⟩
  have form : s.outline=xs := by
    change (xs.take k++[xs[k]])++xs[k+1]::xs[k+2]::xs.drop (k+3)=xs
    rw [List.append_assoc,List.singleton_append]
    exact triple xs k bound
  have appears : s∈framesFrom [] xs := by
    have mem := frame_present ([]:List V) (xs.take k) (xs.drop (k+3)) xs[k] xs[k+1] xs[k+2]
    rw [triple xs k bound] at mem
    simpa [s] using mem
  have atI : s.centre=vs i := by
    change xs[k+1]=vs i; simp only [xs,List.getElem_ofFn]; congr 1; exact Fin.ext next
  have noChord : ∀ u∈s.outline, u∈rot s.centre → u=s.left ∨ u=s.right := by
    intro u hu edge
    rw [form] at hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    rw [atI] at edge
    rcases free j edge with left|right
    · apply Or.inl
      change vs j=xs[k]; simp only [xs,List.getElem_ofFn]
      congr 1; apply Fin.ext; dsimp [k]; omega
    · apply Or.inr
      change vs j=xs[k+2]; simp only [xs,List.getElem_ofFn]
      congr 1; apply Fin.ext; dsimp [k]; omega
  obtain ⟨mid,accepted⟩ := corner_accepted s (rot s.centre) (simple _) (exterior _ appears) noChord
  exact scan_of_entry appears (f:=fun cell => (candidate cell (rot cell.centre)).map (fun m => (cell,m)))
    (by rw [accepted]; rfl)

end MostLikelyDelaunay.GridDiskFan
