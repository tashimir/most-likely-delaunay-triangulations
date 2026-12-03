-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteWalk

namespace MostLikelyDelaunay.RouteSimple

open BarOutline RouteWalk

def coord (up : Bool) (x : ℤ) := if up then -x else x
def base (up : Bool) (h : ℤ) := if up then h+10 else h-10
def outer (up : Bool) (a : Arm) := if up then a.2 else a.2+2
def exitX (up : Bool) (a : Arm) := if up then a.1-20 else a.1+20

def Good (up : Bool) (h s t : ℤ) : List Arm → Prop
  | [] => coord up s < coord up t
  | a::as => coord up s < coord up a.1 ∧ coord up (outer up a) < coord up (base up h) ∧
      Good up h (exitX up a) t as

def chain (up : Bool) (h s t : ℤ) : List Arm → List Grid
  | [] => stroke (s,base up h) (t,base up h)
  | a::as =>
    let y := base up h
    let z := outer up a
    let e := exitX up a
    stroke (s,y) (a.1,y) ++ (stroke (a.1,y) (a.1,z) ++
      (stroke (a.1,z) (e,z) ++ (stroke (e,z) (e,y) ++ chain up h e t as)))

theorem chain_walk (up : Bool) (h s t : ℤ) (xs : List Arm) :
    walk (s,base up h) (xs.flatMap (detour up h) ++ [(t,base up h)])=chain up h s t xs := by
  induction xs generalizing s with
  | nil => simp [walk,chain]
  | cons a xs ih =>
    cases up <;> simp only [List.flatMap_cons,detour,base,outer,exitX,Bool.false_eq_true,
      ↓reduceIte,List.cons_append,List.nil_append,walk,chain] at ih ⊢ <;> rw [ih]

private theorem next_x (up : Bool) (a : Arm) : coord up (exitX up a) = coord up a.1+20 := by
  cases up <;> simp [coord,exitX]; omega

private theorem hspan (up : Bool) {a b y : ℤ} {p : Grid} (dir : coord up a<coord up b)
    (hit : p∈stroke (a,y) (b,y)) : coord up a≤coord up p.1 ∧ coord up p.1<coord up b ∧
      coord up p.2=coord up y := by
  have z := (horizontal ..).mp hit
  cases up <;> simp only [coord,Bool.false_eq_true,↓reduceIte] at dir ⊢ <;> omega

private theorem vspan (up : Bool) {a b x : ℤ} {p : Grid} (hit : p∈stroke (x,a) (x,b)) :
    coord up p.1=coord up x ∧
      ((coord up a≤coord up p.2 ∧ coord up p.2<coord up b) ∨
       (coord up b<coord up p.2 ∧ coord up p.2≤coord up a)) := by
  have z := (vertical ..).mp hit
  cases up <;> simp only [coord,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem join {α : Type} {as bs : List α} (ha : as.Nodup) (hb : bs.Nodup)
    (separate : ∀ p∈as, p∈bs → False) : (as++bs).Nodup := by
  exact List.nodup_append.mpr ⟨ha,hb,fun p hp q hq eq => separate p hp (eq ▸ hq)⟩

theorem progress {up h s t xs} (g : Good up h s t xs) : coord up s<coord up t := by
  induction xs generalizing s with
  | nil => exact g
  | cons a as ih =>
    have head := g.1
    have tail := ih g.2.2
    have shift := next_x up a
    omega

theorem chain_simple {up h s t xs} (g : Good up h s t xs) :
    (chain up h s t xs).Nodup ∧
    ∀ p∈chain up h s t xs,
      coord up s≤coord up p.1 ∧ coord up p.1<coord up t ∧ coord up p.2≤coord up (base up h) ∧
      (coord up p.1=coord up s → coord up p.2=coord up (base up h)) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨stroke_unique ..,fun p hp => ?_⟩
    have z := hspan up (progress g) hp
    exact ⟨z.1,z.2.1,z.2.2.le,fun _ => z.2.2⟩
  | cons a as ih =>
    let y := base up h
    let z := outer up a
    let e := exitX up a
    let A := stroke (s,y) (a.1,y)
    let B := stroke (a.1,y) (a.1,z)
    let D := stroke (a.1,z) (e,z)
    let F := stroke (e,z) (e,y)
    let T := chain up h e t as
    have ha : coord up s<coord up a.1 := g.1
    have he : coord up a.1<coord up e := by dsimp only [e]; rw [next_x]; omega
    have hy : coord up z<coord up y := g.2.1
    have ht : coord up e<coord up t := progress g.2.2
    obtain ⟨nd,tb⟩ := ih g.2.2
    change T.Nodup at nd
    change ∀ p∈T, coord up e≤coord up p.1 ∧ coord up p.1<coord up t ∧
      coord up p.2≤coord up y ∧ (coord up p.1=coord up e → coord up p.2=coord up y) at tb
    have ab {p} (hp : p∈A) := hspan up ha hp
    have bb {p} (hp : p∈B) := vspan up hp
    have db {p} (hp : p∈D) := hspan up he hp
    have fb {p} (hp : p∈F) := vspan up hp
    change (A++(B++(D++(F++T)))).Nodup ∧ _
    constructor
    · apply join (stroke_unique ..)
      · apply join (stroke_unique ..)
        · apply join (stroke_unique ..)
          · apply join (stroke_unique ..) nd
            intro p pF pT; have := fb pF; have := tb p pT; omega
          · intro p pD hin
            have := db pD
            rcases List.mem_append.mp hin with pF|pT
            · have := fb pF; omega
            · have := tb p pT; omega
        · intro p pB hin
          have := bb pB
          rcases List.mem_append.mp hin with pD|hin
          · have := db pD; omega
          · rcases List.mem_append.mp hin with pF|pT
            · have := fb pF; omega
            · have := tb p pT; omega
      · intro p pA hin
        have := ab pA
        rcases List.mem_append.mp hin with pB|hin
        · have := bb pB; omega
        · rcases List.mem_append.mp hin with pD|hin
          · have := db pD; omega
          · rcases List.mem_append.mp hin with pF|pT
            · have := fb pF; omega
            · have := tb p pT; omega
    · intro p hp
      change p∈A++(B++(D++(F++T))) at hp
      change _ ∧ _ ∧ coord up p.2≤coord up y ∧ (_ → coord up p.2=coord up y)
      simp only [List.mem_append] at hp
      rcases hp with pA|pB|pD|pF|pT
      · have := ab pA; omega
      · have := bb pB; omega
      · have := db pD; omega
      · have := fb pF; omega
      · have := tb p pT; omega

end MostLikelyDelaunay.RouteSimple
