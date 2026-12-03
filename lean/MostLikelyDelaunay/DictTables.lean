-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.DictTables
open FaceCost FaceCost.Code DictPrimitives GridCurves CycleRecords CellRealization DecoderProgram
open BarOutline CycleRecordCost GeometryFieldCost GeometryLabels
open scoped DictPrimitives

abbrev Named := ℕ × BarOutline.Grid × List BarOutline.Grid
abbrev ShapeData := List Named × List BarOutline.Grid
abbrev Config := ℤ × ℚ × ℚ × ℚ
abbrev Env := (Config × List Point) × ShapeData
abbrev Data := (ShapeData × List Point) × List Config

def zadd : Code (ℤ×ℤ) ℤ where
  val x:=x.1+x.2
  cost x:=(add fstC sndC : Code (ℚ×ℚ) ℚ).cost ((x.1:ℚ),(x.2:ℚ))
  cap:=(add fstC sndC : Code (ℚ×ℚ) ℚ).cap
  valid x:=by
    have h:=(add fstC sndC : Code (ℚ×ℚ) ℚ).valid ((x.1:ℚ),(x.2:ℚ))
    change width ((x.1:ℚ)+(x.2:ℚ))+_≤_ at h
    change width (((x.1+x.2:ℤ):ℚ))+_≤_
    rw [show width x=width ((x.1:ℚ),(x.2:ℚ)) from rfl,Int.cast_add]
    exact h

def addZ [Width X] (a b : Code X ℤ) := compose zadd (pair a b)

def fieldX : Code Cell ℤ :=
  ⟨fun c=>c.pos.1,width,.times (.k 2) .var,fun c=>by
    change width (c.pos.1:ℚ)+width c≤2*width c
    change _+(_+width (c.pos.2:ℚ)+width c.t+7)≤2*(_+width (c.pos.2:ℚ)+width c.t+7); omega⟩

def resetX : Code (Cell × ℤ) Cell :=
  ⟨fun p=>{p.1 with pos:=(p.2,p.1.pos.2)},width,.times (.k 2) .var,fun ⟨c,z⟩=>by
    change (width (z:ℚ)+width (c.pos.2:ℚ)+width c.t+7)+(width c+width (z:ℚ)+1)≤2*(width c+width (z:ℚ)+1)
    change _+(_+width (c.pos.2:ℚ)+width c.t+7+_+1)≤2*(_+width (c.pos.2:ℚ)+width c.t+7+_+1)
    omega⟩

def translated [Width X] (off : Code X ℤ) (c : Code X Cell) :=
  compose resetX (pair c (addZ (compose fieldX c) off))

def windowAtStart : Code BarOutline.Grid Window :=
  let x := addZ fstC (constC 10)
  let y := addZ sndC (constC 20)
  pair (pair (pair (addZ x (constC 1)) y) (pair x y)) (pair (addZ x (constC (-1))) y)

theorem designated_at {n m} (D : OrthogonalVisibility.Bars n m) (v : Fin n) :
    windowAtStart.val (start (VisibilityOutline.outline D v))=Probability.designatedRow D v := by
  dsimp [windowAtStart,addZ,zadd,pair,fstC,sndC,compose,constC,start,Probability.designatedRow]
  simp only [sub_add_cancel]
  congr 1 <;> (ext <;> dsimp <;> omega)

def rowData : Code (Env × Named) (DecoderProgram.Row × Mark) :=
  let conf := left (left fstC)
  let dx := left conf
  let t := left (right conf)
  let f := right (right (right conf))
  let sites := right (left fstC)
  let start := left (right sndC)
  let w := compose windowAtStart start
  let make (w : Code (Env × Named) Window) := translated dx (compose emitter (pair t w))
  let mark := make w
  let ws := compose windowCode (right (right sndC))
  let cells := mapWith ws (translated (compose dx fstC) (compose emitter (pair (compose t fstC) sndC)))
  let r := compose packRow (pair (left sndC)
    (pair (compose quartetC (pair sites mark)) (compose (mapC quartetC) (pair sites cells))))
  pair r (pair mark f)

def bridgeData : Code (Env × BarOutline.Grid) Quartet :=
  let cf := left (left fstC)
  let q := right (left fstC)
  let u := left (right (right cf))
  let c := translated (left cf) (compose makeBridge (pair sndC u))
  compose quartetC (pair q c)

def oneBlock : Code Env (DecoderProgram.Block × List Mark) :=
  let rows := mapWith (left sndC) rowData
  let br := mapWith (right sndC) bridgeData
  let block := compose packBlock (pair (mapWith rows (left sndC)) br)
  pair block (mapWith rows (right sndC))

def program : Code Data (List DecoderProgram.Block × List Mark) :=
  let bs := mapWith sndC (compose oneBlock
    (pair (pair sndC (right (left fstC))) (left (left fstC))))
  pair (mapWith bs (left sndC)) (compose concatC (mapWith bs (right sndC)))

end MostLikelyDelaunay.DictTables
