-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.DictTables
import MostLikelyDelaunay.CounterTable

namespace MostLikelyDelaunay.DictConfigs
open FaceCost FaceCost.Code DictPrimitives DictTables RationalClearance GridCurves
open scoped DictPrimitives

abbrev Triple := ℚ×ℚ×ℚ

def numC : Code ℚ ℤ :=
  ⟨Rat.num,width,.times (.k 2) .var,fun q=>by
    have h : height (q.num:ℚ)≤height q := by
      simp only [height,Rat.num_intCast,Rat.den_intCast]
      exact max_le_max le_rfl q.den_pos
    change (height (q.num:ℚ)).log2+1+width q≤2*width q
    have a : (height (q.num:ℚ)).log2 ≤ (height q).log2 := by simp only [Nat.log2_eq_log_two]; exact Nat.log_monotone h
    change _+((height q).log2+1)≤2*((height q).log2+1);omega⟩

def ordinals : Code (List Triple) (List ℚ) where
  val xs:=(List.finRange xs.length).map (fun i=>(i.val:ℚ))
  cost xs:=8*(xs.length+1)*(width xs+4)
  cap:=let g:=P.plus .var (.k 4); .plus (.times (.k 10) (.times g g)) (.k 2)
  valid xs:=by
    have len:=length_le_width xs
    have entries (q : ℚ) (hq : q∈(List.finRange xs.length).map (fun i=>(i.val:ℚ))) : width q≤width xs+2 := by
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hq
      have b:=Nat.log2_le_self (height (i.val:ℚ))
      simp only [height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast] at b
      change (height (i.val:ℚ)).log2+1≤_
      simp only [height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
      have:=i.isLt;omega
    have out:=listWidth_bound _ _ entries
    simp only [List.length_map,List.length_finRange] at out
    have q1:=Nat.mul_le_mul (show xs.length≤width xs+4 by omega) (show width xs+2+1≤width xs+4 by omega)
    have q2:=Nat.mul_le_mul (show xs.length+1≤width xs+4 by omega) (le_refl (width xs+4))
    change _+8*(xs.length+1)*(width xs+4)≤10*((width xs+4)*(width xs+4))+2
    rw [Nat.mul_assoc];omega

def configs : Code (ℚ × List Triple) (List Config) :=
  let items:=compose zipC (pair (compose ordinals sndC) sndC)
  mapWith items (pair (compose numC (mul (add (left fstC) (constC 2)) (left sndC))) (right sndC))

theorem configurations (r cap : ℕ) :
    configs.val ((r:ℚ),CounterTable.scales cap)=List.ofFn (fun b : CandidateTemplate.Block cap =>
      ((((r:ℤ)+2)*b.val:ℤ),CandidateTemplate.t b,CandidateTemplate.u b,CandidateTemplate.field b)) := by
  let vals:=CounterTable.scales cap
  have val : vals=List.ofFn (fun b : CandidateTemplate.Block cap=>(CandidateTemplate.t b,CandidateTemplate.u b,CandidateTemplate.field b)) := by
    rw [show vals=CounterTable.scales cap from rfl,CounterTable.scales_value]
    apply List.ext_getElem <;> simp [CandidateTemplate.t,CandidateTemplate.u,CandidateTemplate.field,CandidateTemplate.j,CandidateTemplate.k,CandidateTemplate.num]
  change (((List.finRange vals.length).map (fun i=>(i.val:ℚ))).zip vals).map
    (fun p=>((((r:ℚ)+2)*p.1).num,p.2))=_
  rw [val]
  simp only [List.length_ofFn,←List.ofFn_eq_map,List.map_ofFn,Function.comp_def,zip_fn]
  apply congrArg List.ofFn
  funext i
  change ((((r:ℚ)+2)*(i.val:ℚ)).num,_)=_
  have num : (((r:ℚ)+2)*(i.val:ℚ)).num=((r:ℤ)+2)*i.val := by
    rw [show ((r:ℚ)+2)*(i.val:ℚ)=((((r:ℤ)+2)*i.val:ℤ):ℚ) by push_cast;ring,Rat.num_intCast]
  rw [num]

end MostLikelyDelaunay.DictConfigs
