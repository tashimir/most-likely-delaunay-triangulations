-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskConnectivity
import MostLikelyDelaunay.GridDiskCorner

namespace MostLikelyDelaunay.GridDiskFan

open GridDiskStars
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem next_shift (a b x : V) (xs : List V) (h : consecutive a b (x::xs)) :
    consecutive a b (xs++[x]) := by
  rcases h with ⟨p,s,e⟩|⟨m,e⟩
  · cases p with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact Or.inr ⟨s,rfl⟩
    | cons v vs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact Or.inl ⟨vs,s++[x],by simp⟩
  · obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact Or.inl ⟨m,[],by simp⟩

omit [DecidableEq V] in
theorem next_rotate {a b : V} (front back : List V) :
    consecutive a b (front++back) → consecutive a b (back++front) := by
  induction front generalizing back with
  | nil => simp
  | cons x xs ih =>
    intro h; have step := next_shift a b x (xs++back) h
    rw [List.append_assoc] at step
    simpa using ih (back++[x]) step

omit [DecidableEq V] in
theorem next_reverse {a b : V} {xs : List V} (h : consecutive a b xs) : consecutive b a xs.reverse := by
  rcases h with ⟨pre,suf,rfl⟩|⟨mid,rfl⟩
  · exact Or.inl ⟨suf.reverse,pre.reverse,by simp⟩
  · exact Or.inr ⟨mid.reverse,by simp⟩

omit [DecidableEq V] in
theorem end_neighbour {z first last : V} {mid : List V} (clean : z∉first::(mid++[last]))
    {u : V} (adj : ring z (first::(mid++[last])) z u) : u=first ∨ u=last := by
  have all : z≠first ∧ z∉mid++[last] := ⟨fun e => clean (by simp [e]),fun h => clean (.tail _ h)⟩
  have nlast : z≠last := fun eq => all.2 (by simp [eq])
  change side z first z u ∨ path first ((mid++[last])++[z]) z u at adj
  rcases adj with (⟨_,e⟩|⟨e,_⟩)|p
  · exact Or.inl e
  · exact (all.1 e).elim
  · have split : path first (mid++[last]) z u ∨ path last [z] z u := by
      have join (x : V) (xs : List V) :
          path x (xs++last::[z]) z u → path x (xs++[last]) z u ∨ path last [z] z u := by
        induction xs generalizing x with
        | nil => simp [path]
        | cons v vs ih =>
          rintro (e|tail)
          · exact Or.inl (Or.inl e)
          · exact (ih _ tail).imp_left Or.inr
      apply join first mid; simpa using p
    rcases split with h|h
    · exact (clean (endpoints h).1).elim
    · rcases h with (⟨e,_⟩|⟨_,e⟩)|f
      · exact (nlast e).elim
      · exact Or.inr e
      · exact f.elim

theorem residual_corner (pre post : List V) (z left right : V)
    (simple : (pre++z::post).Nodup) (distinct : left≠right)
    (leftFace : ring z (post++pre) z left) (rightFace : ring z (post++pre) z right) :
    let newRotation := (pre++z::post).filter (fun x => decide (x≠z))
    consecutive right left newRotation ∨ consecutive right left newRotation.reverse := by
  have old := List.nodup_append.mp simple
  have zp : z∉pre := fun e => old.2.2 _ e _ List.mem_cons_self rfl
  have zq := (List.nodup_cons.mp old.2.1).1
  have clear (xs : List V) (away : z∉xs) : xs.filter (fun x => decide (x≠z))=xs :=
    List.filter_eq_self.mpr (fun a ha => decide_eq_true (fun eq => away (eq ▸ ha)))
  simp only [List.filter_append,List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,
    clear pre zp,clear post zq]
  have exclude : z∉post++pre := by simpa using And.intro zq zp
  cases h : post++pre with
  | nil =>
    rw [h] at leftFace rightFace
    have az : left=z := by simpa [ring,path,side] using leftFace
    have bz : right=z := by simpa [ring,path,side] using rightFace
    exact (distinct (az.trans bz.symm)).elim
  | cons a rest =>
    cases hr : rest.reverse with
    | nil =>
      obtain rfl : rest=[] := by simpa using hr
      rw [h] at leftFace rightFace exclude
      have az : z≠a := fun eq => exclude (by simp [eq])
      have L : left=a := by simpa [ring,path,side,az] using leftFace
      have R : right=a := by simpa [ring,path,side,az] using rightFace
      exact (distinct (L.trans R.symm)).elim
    | cons b rs =>
      have rev := congrArg List.reverse hr
      have eq : post++pre=a::(rs.reverse++[b]) := by simpa [List.reverse_cons] using h.trans (congrArg (List.cons a) (show rest=rs.reverse++[b] by simpa using rev))
      have pair : consecutive b a (pre++post) := next_rotate post pre (Or.inr ⟨rs.reverse,eq⟩)
      rw [eq] at leftFace rightFace exclude
      rcases end_neighbour exclude leftFace with rfl|rfl <;> rcases end_neighbour exclude rightFace with rfl|rfl
      · exact (distinct rfl).elim
      · exact Or.inl pair
      · exact Or.inr (next_reverse pair)
      · exact (distinct rfl).elim

end MostLikelyDelaunay.GridDiskFan
