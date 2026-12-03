-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.LayoutCode
import MostLikelyDelaunay.PackedAdd
import MostLikelyDelaunay.NumericWire
import MostLikelyDelaunay.CompileRowBits
import MostLikelyDelaunay.GeometryFieldCost

namespace MostLikelyDelaunay.SiteLookup

open WordMachine CompilePair CompileLists LayoutCode GridCurves
open QueryWriter (signedInput)
open CompileRowBits (point)
open GeometryFieldCost (Row Mark)

theorem split {x y u v : Word} (h : pairWord x y = pairWord u v) : x=u ∧ y=v := by
  have get (b : Bool) := congrArg (fun w=>(execute (Fold.side b) w []).val) h
  exact ⟨by simpa only [Fold.halves,ite_true] using get true,
    by simpa only [Fold.halves,Bool.false_eq_true,ite_false] using get false⟩

theorem binary_injective : Function.Injective QueryDigits.binary := by
  have read (n : ℕ) : PackedAdd.value (QueryDigits.binary n)=n := by
    rw [NumericWire.binary_padded]
    have h:=PackedAdd.read_bits n
    cases e:n.bits with
    | nil=>rw [e] at h; exact h
    | cons b bs=>rw [e] at h; exact h
  intro i j h
  exact (read i).symm.trans ((congrArg PackedAdd.value h).trans (read j))

theorem rat_injective : Function.Injective signedInput := by
  intro a b h
  obtain ⟨sg,body⟩:=List.cons.inj h
  obtain ⟨num,den⟩:=split body
  have den' : QueryDigits.binary a.den=QueryDigits.binary b.den :=
    (split (y:=[]) (v:=[]) (by simpa [pairWord] using den)).1
  have d:=binary_injective den'
  have abs:=binary_injective num
  have s : (a.num<0) ↔ (b.num<0) := by simpa using sg
  exact Rat.ext (by omega) d

theorem point_injective : Function.Injective point := by
  intro a b h
  obtain ⟨x,y⟩:=split h
  exact Prod.ext (rat_injective x) (rat_injective y)

local instance : Rep ℚ := ⟨signedInput⟩

private theorem compatible [BEq Point] [LawfulBEq Point] (rs : List Row) (p : Point) :
    (rs.lookup p).getD (0,0)=GeometryFieldCost.lookup rs p := by
  unfold GeometryFieldCost.lookup
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨q,v⟩
    by_cases h:p=q
    · subst q; simp
    · simp [List.lookup_cons,h,ih,beq_eq_false_iff_ne.mpr h]

def annotate : Op (List Row × Point) (Point × Point) :=
  snd.pair ((snd.pair fst).comp (LayoutCode.lookup point_injective (0,0)))

def machine := annotate.mapE.tm

def rowWord (r : Row) := pairWord (point r.1) (point r.2)

theorem exact (rs : List Row) (ps : List Point) :
    (execute machine (pairWord (pack rowWord rs) (pack point ps)) []).val=
    pack rowWord (ps.map fun p=>(p,GeometryFieldCost.lookup rs p)) := by
  have run:=annotate.mapE.run (rs,ps)
  refine run.trans ?_
  apply congrArg (pack rowWord)
  apply List.map_congr_left
  intro p _
  apply Prod.ext
  · rfl
  · simp only [annotate,Op.pair,Op.comp,fst,snd,LayoutCode.lookup]
    let _ : BEq Point := instBEqOfDecidableEq
    exact compatible rs p

theorem marked (ms : List Mark) (ps : List Point) :
    let rs:=ms.map (fun m=>GeometryFieldCost.row m.1 m.2)
    (execute machine (pairWord (pack rowWord rs) (pack point ps)) []).val=
      pack rowWord (ps.map fun p=>(p,GeometryFieldCost.lookup rs p)) := by
  exact exact _ _

theorem agrees (σ : ℚ) (ms : List Mark) (ps : List Point) :
    let rs:=ms.map (fun m=>GeometryFieldCost.row m.1 m.2)
    (ps.map (fun p=>(p,GeometryFieldCost.lookup rs p))).map (fun a=>a.1+σ • a.2)=
      GeometryFieldCost.code.val (ps,ms,σ) := by
  dsimp only
  rw [GeometryFieldCost.evaluated,List.map_map]; rfl

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.SiteLookup
