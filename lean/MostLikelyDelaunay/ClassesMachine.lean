-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FairCoins
import MostLikelyDelaunay.PolynomialBounds
import MostLikelyDelaunay.BitArithmeticWords

namespace MostLikelyDelaunay.Classes
open BitArithmeticWords PolynomialBounds FairCoins FaceCost

abbrev Word := List Bool

structure Kernel (X : Type) (size : X→ℕ) where
  bits : X→ℕ
  setup : X→Meter ℕ
  setup_exact : ∀ x,(setup x).val=bits x
  setupBound : Bound size (fun x=>(setup x).cost)
  coinBound : Bound size bits
  run : (x : X)→Tape (bits x)→Meter Bool
  timeBound : ∃ C d : ℕ,∀ x t,(run x t).cost≤C*(size x+1)^d

def Kernel.accept {X : Type} {size : X→ℕ} (p : Kernel X size) (x : X) (t : Tape (p.bits x)) : Bool :=
  (p.run x t).val

structure Transform (X : Type) (sizeX : X→ℕ) (Y : Type) (sizeY : Y→ℕ) where
  run : X→Meter Y
  bound : Bound sizeX (fun x=>sizeY (run x).val+(run x).cost)

def Kernel.pullback {X Y : Type} {sx : X→ℕ} {sy : Y→ℕ} (p : Kernel Y sy) (f : Transform X sx Y sy) :
    Kernel X sx := by
  let val x:=(f.run x).val
  have sizeBound : Bound sx (fun x=>sy (val x)):=f.bound.weaken (fun x=>Nat.le_add_right ..)
  have reduceBound : Bound sx (fun x=>(f.run x).cost):=f.bound.weaken (fun x=>Nat.le_add_left ..)
  exact {
    bits := fun x=>p.bits (val x)
    setup := fun x=>let y:=f.run x;let b:=p.setup y.val; ⟨b.val,y.cost+b.cost+1⟩
    setup_exact := fun x=>p.setup_exact (val x)
    setupBound := (reduceBound.add (p.setupBound.after val sizeBound)).add (const sx 1)
    coinBound := p.coinBound.after val sizeBound
    run := fun x t=>let r:=p.run (val x) t; ⟨r.val,(f.run x).cost+r.cost+1⟩
    timeBound := by
      obtain ⟨C,d,work⟩:=p.timeBound
      let tBound:=sizeBound.add (const sx 1)
      let rest:=(const sx C).mul (tBound.applyP (powP .var d))
      obtain ⟨K,e,whole⟩:=((reduceBound.add rest).add (const sx 1)).power
      refine ⟨K,e,fun x t=>?_⟩
      have h:=work (val x) t
      have step:=whole x
      simp only [FaceCost.P.atN,powP_at] at step
      exact (Nat.add_le_add_right (Nat.add_le_add_left h _) 1).trans step }

structure Basis (X : Type) (size : X→ℕ) where
  WordCode : Type
  GraphCode : Type
  MapCode : Type
  WordMapCode : Type
  word : WordCode→Kernel Word List.length
  graph : GraphCode→Kernel X size
  toGraph : MapCode→Transform Word List.length X size
  toWord : WordMapCode→Transform Word List.length Word List.length

inductive Program {X : Type} {size : X→ℕ} (B : Basis X size) where
  | native (i : B.WordCode)
  | graph (f : B.MapCode) (i : B.GraphCode)
  | compose (f : B.WordMapCode) (p : Program B)

def Program.eval {X : Type} {size : X→ℕ} {B : Basis X size} :
    Program B→Kernel Word List.length
  | .native i=>B.word i
  | .graph f i=>(B.graph i).pullback (B.toGraph f)
  | .compose f p=>p.eval.pullback (B.toWord f)

end MostLikelyDelaunay.Classes
