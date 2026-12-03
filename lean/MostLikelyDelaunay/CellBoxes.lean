-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CellPlaceBound
import MostLikelyDelaunay.MarkDistinct
import MostLikelyDelaunay.FaceCostSelect
import MostLikelyDelaunay.FinishCost

namespace MostLikelyDelaunay.CellBoxes
open WordMachine LayoutCode LayoutBounds SiteFractions
open CompileLists CompilePair CellPlaceBound

abbrev Box := XY×Frac

def incoming (ps : List XY) (b : Box) := MarkDistinct.select.val (ps,b)::ps

private theorem oldLength (ps : List XY) : ps.length≤(pack enc ps).length := by
  induction ps with
  | nil=>rfl
  | cons a ps ih=>
    change ps.length+1≤(pairWord (enc a) (pack enc ps)).length
    rw [pair_size];omega

private theorem encoded_site (ps : List XY) (b : Box) (N : ℕ)
    (hl:ps.length≤N) (hb:(enc b).length≤N) :
    (enc (MarkDistinct.select.val (ps,b))).length≤candidateBound.atN N := by
  change (pairWord _ _).length≤N at hb
  rw [pair_size] at hb
  apply selected_bound
  · exact (MarkDistinct.length_le ps).trans hl
  · omega
  · omega

private theorem hold (ps : List XY) (bs : List Box) (N : ℕ) (hl:ps.length+bs.length≤N)
    (hp:∀ p∈ps,(enc p).length≤candidateBound.atN N) (hb:∀ b∈bs,(enc b).length≤N) :
    (bs.foldl incoming ps).length=ps.length+bs.length ∧
      ∀ q∈bs.foldl incoming ps,(enc q).length≤candidateBound.atN N := by
  induction bs generalizing ps with
  | nil=>exact ⟨by simp,hp⟩
  | cons b bs ih=>
    have cur:=encoded_site ps b N (by omega) (hb b (by simp))
    have count:(incoming ps b).length=ps.length+1:=rfl
    have h := ih (incoming ps b) (by rw [count];simp at hl;omega) (by
      intro p h;rcases List.mem_cons.mp h with rfl|h;exact cur;exact hp _ h)
      (fun x h=>hb x (.tail _ h))
    exact ⟨by rw [List.foldl_cons,h.1,count,List.length_cons];omega,h.2⟩

private def budget : FaceCost.P := .plus (.plus (.times (.times (.k 2) .var) (.plus (.times (.k 2) candidateBound) (.k 1))) .var) (.k 1)

private theorem room (ps : List XY) (pre rest : List Box) :
    let N:=(Fold.state enc enc ps (pre++rest)).length+(pre++rest).length
    (Fold.state enc enc (pre.foldl incoming ps) rest).length≤budget.atN N := by
  intro N
  have size:N=2*(pack enc ps).length+1+(pack enc pre).length+(pack enc rest).length+pre.length+rest.length:=by
    change (pairWord (pack enc ps) (pack enc (pre++rest))).length+(pre++rest).length=_
    rw [pair_size,pack_append,List.length_append,List.length_append];omega
  have len:=oldLength ps
  have h:=hold ps pre N (by omega) (fun p hp=>by
    have w:=in_pack enc p hp
    exact (show (enc p).length≤N by omega).trans (Nat.le_add_right ..)) (fun b hb=>by
      have w:=in_pack enc b hb;omega)
  have count:(pre.foldl incoming ps).length≤N:=by rw [h.1];omega
  have z:=pack_bound enc (pre.foldl incoming ps) _ h.2
  have cap:=Nat.mul_le_mul_right (2*candidateBound.atN N+1) count
  change (pairWord (pack enc (pre.foldl incoming ps)) (pack enc rest)).length≤_
  rw [pair_size]
  change _≤2*N*(2*candidateBound.atN N+1)+N+1
  rw [Nat.mul_assoc];omega

private def one : Op (List XY × Box) (List XY) := (MarkDistinct.select.pair fst).comp LayoutCode.cons
private def step := ForestWalkCore.feed join one.tm

private theorem pushed (ps : List XY) (b : Box) : (execute step (enc ps) (enc b)).val=enc (incoming ps b) := by
  rw [step,ForestWalkCore.fed,join_ok]
  exact one.run (ps,b)

def machine := Fold.machine step budget

theorem writes (ps : List XY) (bs : List Box) :
    (execute machine (enc (ps,bs)) []).val=enc (bs.foldl incoming ps) :=
  Fold.exact_fold enc enc incoming step budget pushed ps bs
    (by rintro pre rest rfl;exact room ps pre rest)

def finish : Op (List XY × List Box) (List XY) := ⟨fun i=>i.2.foldl incoming i.1,machine,fun i=>writes i.1 i.2⟩

def boxValue (b:Box) : FinishCost.BoxData := (xy b.1,val b.2)

theorem exact_finish (ps : List XY) (bs : List Box) (hp:∀ p∈ps,good p) (hb:∀ b∈bs,good b.1 ∧ proper b.2) :
    let ys:=finish.val (ps,bs)
    (∀ y∈ys,good y) ∧ ys.map xy=FinishCost.loop FaceCost.selectC (ps.map xy) (bs.map boxValue) := by
  change (∀ y∈bs.foldl incoming ps,good y) ∧ (bs.foldl incoming ps).map xy=_
  induction bs generalizing ps with
  | nil=>exact ⟨hp,rfl⟩
  | cons b bs ih=>
    have old:=hb b (by simp)
    obtain ⟨g,e⟩:=MarkDistinct.selector ps b.1 b.2 old.1 old.2 hp
    have h:=ih (incoming ps b) (by
      intro y hy;rcases List.mem_cons.mp hy with rfl|h;exact g;exact hp _ h) (fun c hc=>hb c (.tail _ hc))
    refine ⟨h.1,?_⟩
    rw [List.foldl_cons,h.2]
    simp only [List.map_cons,FinishCost.loop,boxValue,FaceCost.selectC_val,incoming,e]

end MostLikelyDelaunay.CellBoxes
