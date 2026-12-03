-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.CounterTable
import MostLikelyDelaunay.ShapeData
import MostLikelyDelaunay.ParamWordBits
import MostLikelyDelaunay.CapSize

namespace MostLikelyDelaunay.CycleHeader
open FaceCost BitArithmeticWords ShapeData CandidateTemplate
open scoped DictPrimitives

def rows : List Named → Meter ℕ
  | []=>⟨0,1⟩
  | r::rs=>
    let tail:=rows rs
    let n:=r.2.2.length
    ⟨n+tail.val,tail.cost+4*(width r+tail.val+n+3)⟩

theorem rows_exact (rs : List Named) : (rows rs).val=(rs.map (fun r=>r.2.2.length)).sum := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [rows,List.map_cons,List.sum_cons,ih]

private theorem row_size (r : Named) : r.2.2.length≤width r := by
  change _≤width r.1+(width r.2.1+width r.2.2+1)+1
  have := length_le_width r.2.2;omega

private theorem rows_bound (rs : List Named) : (rows rs).val≤width rs := by
  induction rs with
  | nil=>decide
  | cons r rs ih=>
    change r.2.2.length+(rows rs).val≤width r+1+width rs
    have := row_size r;omega

private theorem rows_cost (rs : List Named) (N : ℕ) (hn : width rs≤N) :
    (rows rs).cost≤1+rs.length*(12*(N+3)) := by
  induction rs with
  | nil=>simp [rows]
  | cons r rs ih=>
    change width r+1+width rs≤N at hn
    have h:=ih (by omega)
    have v:=rows_bound rs
    have k:=row_size r
    change (rows rs).cost+4*(width r+(rows rs).val+r.2.2.length+3)≤1+(rs.length+1)*(12*(N+3))
    rw [Nat.succ_mul rs.length];omega

def run (sh : Shape) (g : ℕ) : Meter ℕ :=
  let r:=rows sh.1
  let M:=r.val+sh.2.length
  ⟨g*M,r.cost+5*(width sh+1)+arithP.atN (g+M+3)⟩

theorem correct {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap : ℕ) :
    (run (target raw A.D) (CounterTable.scales cap).length).val=SingleSchedule.count A cap := by
  rw [CapSize.exact_count,CounterTable.scales_value,List.length_map]
  change _*((rows _).val+(LayoutBitBound.bridges A.D).length)=_
  congr 1
  rw [rows_exact]
  simp [target,Probability.walk,VisibilityOutline.centres,BarOutline.allCentres,
    LayoutBitBound.bridges,List.length_flatMap,List.map_ofFn,Function.comp_def]

def costP : P :=
  .plus (.times (.k 25) (powP (.plus .var (.k 3)) 2)) (.comp arithP (.plus .var (.k 3)))

theorem polynomial (sh : Shape) (g : ℕ) :
    (run sh g).val+(run sh g).cost≤costP.atN (width sh+g) := by
  let w:=width sh
  let x:=w+g
  let M:=(rows sh.1).val+sh.2.length
  have vb:=rows_bound sh.1
  have lb:=length_le_width sh.2
  have hM:M≤w := by change _≤width sh.1+width sh.2+1;dsimp only [M];omega
  have wr:width sh.1≤w:=by change _≤width sh.1+width sh.2+1;omega
  have l:sh.1.length≤w:=(length_le_width _).trans wr
  have cx:=(rows_cost sh.1 w wr).trans (Nat.add_le_add_left (Nat.mul_le_mul_right (12*(w+3)) l) 1)
  have hq:=arithP.monotone (show g+M+3≤x+3 by dsimp [x];omega)
  change g*M+((rows sh.1).cost+5*(w+1)+arithP.atN (g+M+3))≤_
  simp only [costP,P.atN,powP_at]
  change _≤25*(w+g+3)^2+arithP.atN (x+3)
  have gm:=Nat.mul_le_mul_left g hM
  nlinarith only [cx,hq,gm,Nat.zero_le (g^2),Nat.zero_le (w^2),Nat.zero_le (g*w),Nat.zero_le g,Nat.zero_le w]

def fromList (sh : Shape) (ls : List (ℚ×ℚ×ℚ)) : Meter ℕ :=
  let r:=run sh ls.length
  ⟨r.val,r.cost+3*(width ls+1)⟩

theorem list_bound (sh : Shape) (ls : List (ℚ×ℚ×ℚ)) :
    (fromList sh ls).val+(fromList sh ls).cost≤costP.atN (width sh+width ls)+3*(width ls+1) := by
  have h:=(polynomial sh ls.length).trans (costP.monotone (Nat.add_le_add_left (length_le_width ls) _))
  change (run sh ls.length).val+((run sh ls.length).cost+3*(width ls+1))≤_
  omega

end MostLikelyDelaunay.CycleHeader
