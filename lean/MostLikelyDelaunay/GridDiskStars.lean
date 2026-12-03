-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputBoundary

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type}

def side (x y a b : V) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

def path (x : V) : List V → V → V → Prop
  | [] => fun _ _ => False
  | y::ys => fun a b => side x y a b ∨ path y ys a b

def ring (x : V) (xs : List V) := path x (xs++[x])

def Faces (V : Type) := V → V → V → Prop

def erase (T : Faces V) (z : V) : Faces V :=
  fun a b c => T a b c ∧ a≠z ∧ b≠z ∧ c≠z

def Link (T : Faces V) (v : V) (adj : V → V → Prop) :=
  ∀ a b, T v a b ↔ adj a b

theorem endpoints {x : V} {xs : List V} (h : path x xs a b) : a∈x::xs ∧ b∈x::xs := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
    · simp
    · simp
    · have k := ih h; exact ⟨.tail _ k.1,.tail _ k.2⟩

private theorem omit_first (z x : V) (xs : List V) {a b : V} (ha : a≠z) (hb : b≠z) :
    path z (x::xs) a b ↔ path x xs a b := by simp [path,side,ha,hb]

private theorem omit_last (x : V) (xs : List V) (z : V) {a b : V} (ha : a≠z) (hb : b≠z) :
    path x (xs++[z]) a b ↔ path x xs a b := by
  induction xs generalizing x with
  | nil => simp [path,side,ha,hb]
  | cons y ys ih => simp only [List.cons_append,path,ih]

private theorem new_ends {x v z : V} {xs : List V} (hv : v≠z) (avoid : z∉x::xs)
    {T : Faces V} {old : V → V → Prop} (cert : Link T v old)
    (unfolding : ∀ a b, a≠z → b≠z → (old a b ↔ path x xs a b)) :
    Link (erase T z) v (path x xs) := by
  intro a b
  constructor
  · rintro ⟨f,_,ha,hb⟩
    exact (unfolding _ _ ha hb).1 ((cert _ _).1 f)
  · intro h
    obtain ⟨ha,hb⟩ := endpoints h
    have da : a≠z := fun eq => avoid (eq ▸ ha)
    have db : b≠z := fun eq => avoid (eq ▸ hb)
    exact ⟨(cert _ _).2 ((unfolding _ _ da db).2 h),hv,da,db⟩

theorem open_interior {T : Faces V} {v z x : V} {xs : List V}
    (hv : v≠z) (avoid : z∉x::xs) (link : Link T v (ring z (x::xs))) :
    Link (erase T z) v (path x xs) := by
  apply new_ends hv avoid link
  intro a b ha hb
  exact (omit_first z x (xs++[z]) ha hb).trans (omit_last x xs z ha hb)

theorem shorten_first {T : Faces V} {v z x : V} {xs : List V}
    (hv : v≠z) (avoid : z∉x::xs) (link : Link T v (path z (x::xs))) :
    Link (erase T z) v (path x xs) :=
  new_ends hv avoid link (fun _ _ => omit_first z x xs)

theorem shorten_last {T : Faces V} {v z x : V} {xs : List V}
    (hv : v≠z) (avoid : z∉x::xs) (link : Link T v (path x (xs++[z]))) :
    Link (erase T z) v (path x xs) :=
  new_ends hv avoid link (fun _ _ => omit_last x xs z)

theorem unchanged {T : Faces V} {v z : V} {adj : V → V → Prop} (hv : v≠z)
    (avoid : ∀ a b, adj a b → a≠z ∧ b≠z) (link : Link T v adj) : Link (erase T z) v adj := by
  intro a b; constructor
  · exact fun h => (link a b).1 h.1
  · intro h; exact ⟨(link a b).2 h,hv,avoid _ _ h⟩

variable [Fintype V]

noncomputable def opposite (T : Faces V) (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter (T a b)

theorem opposite_erase [DecidableEq V] {T : Faces V} {z a b : V} (ha : a≠z) (hb : b≠z) :
    opposite (erase T z) a b=(opposite T a b).erase z := by
  classical
  ext c
  simp [opposite,erase,ha,hb,and_comm]

theorem surviving_faces {T : Faces V} {z l a b : V} {chain : List V}
    (turn : ∀ i j k, T i j k ↔ T k i j) (star : Link T z (path l chain))
    (ha : a≠z) (hb : b≠z) :
    (opposite T a b).card = (opposite (erase T z) a b).card+
      (by classical exact if path l chain a b then 1 else 0 : ℕ) := by
  classical
  have at_z : z∈opposite T a b ↔ path l chain a b := by
    simpa only [opposite,Finset.mem_filter,Finset.mem_univ,true_and] using (turn a b z).trans (star _ _)
  rw [opposite_erase ha hb]
  by_cases h : path l chain a b
  · simpa [h] using (Finset.card_erase_add_one (at_z.2 h)).symm
  · simp [h,Finset.erase_eq_of_notMem (fun hz => h (at_z.1 hz))]

end MostLikelyDelaunay.GridDiskStars
