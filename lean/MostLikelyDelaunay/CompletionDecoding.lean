-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CompletionBudget
import MostLikelyDelaunay.BitArithmeticGCD

namespace MostLikelyDelaunay.CompletionDecoding

open GridCurves CompletionBudget

abbrev RawQ := ℤ × ℕ
abbrev RawPoint := RawQ × RawQ

def number : ℕ → List Bool → Option (ℕ × List Bool)
  | 0,s => some (0,s)
  | _+1,[] => none
  | k+1,b::s => do
    let (a,t) ← number k s
    return (2*a+(if b then 1 else 0),t)

private theorem digits_exact (k x : ℕ) (s : List Bool) (fit : x<2^k) :
    number k ((List.range k).map x.testBit ++ s)=some (x,s) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at fit
    simp [number,show x=0 by omega]
  | succ k ih =>
    rw [pow_succ] at fit
    have h := ih (x/2) (by omega)
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.testBit_succ,List.cons_append]
    rw [number,h]
    by_cases bit : x%2=1 <;> simp [Nat.testBit_zero,bit] <;> omega

def header (k : ℕ) : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true::s => header (k+1) s
  | false::s => number k s

private theorem header_exact (k d : ℕ) (s : List Bool) :
    header k (List.replicate d true ++ false::s)=number (k+d) s := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,header,ih]
    congr 1; omega

theorem numeral_exact (a : ℕ) (s : List Bool) : header 0 (numeral a++s)=some (a,s) := by
  simp only [numeral,List.append_assoc,List.cons_append,header_exact,Nat.zero_add]
  exact digits_exact _ _ _ Nat.lt_log2_self

def readQ : List Bool → Option (RawQ × List Bool)
  | [] => none
  | neg::s => do
    let (a,t) ← header 0 s
    let (d,u) ← header 0 t
    return ((BitArithmeticGCD.signed neg a,d),u)

def rawQ (q : ℚ) : RawQ := (q.num,q.den)
def raw (p : Point) : RawPoint := (rawQ p.1,rawQ p.2)

theorem rational_exact (q : ℚ) (s : List Bool) : readQ (rational q++s)=some (rawQ q,s) := by
  simp [rational,List.append_assoc,readQ,numeral_exact,rawQ]
  simpa using BitArithmeticGCD.restore q.num

def points : ℕ → List Bool → Option (List RawPoint × List Bool)
  | 0,_ => none
  | _+1,[] => none
  | _+1,false::s => some ([],s)
  | k+1,true::s => do
    let (x,t) ← readQ s
    let (y,u) ← readQ t
    let (rest,v) ← points k u
    return ((x,y)::rest,v)

theorem points_exact (ps : List Point) (s : List Bool) (k : ℕ) (fuel : ps.length<k) :
    points k (tape ps++s)=some (ps.map raw,s) := by
  induction ps generalizing k with
  | nil => cases k with
    | zero => omega
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h : ps.length<k := by simpa using fuel
      simp [tape,points,List.append_assoc,rational_exact,ih _ h,raw]

def readInput (s : List Bool) : Option (List RawPoint × List RawPoint) := do
  let (ps,t) ← points (s.length+1) s
  let (cs,u) ← points (s.length+1) t
  if u.isEmpty then some (ps,cs) else none

theorem input_roundtrip (ps cs : List Point) :
    readInput (tape ps ++ tape cs) = some (ps.map raw,cs.map raw) := by
  let bs := tape ps++tape cs
  let k := bs.length+1
  have bounds : ps.length<k ∧ cs.length<k := by
    have a := (list_bound ps).1
    have b := (list_bound cs).1
    dsimp [k,bs]
    rw [input_length,inputBits]
    omega
  have one := points_exact ps (tape cs) k bounds.1
  have two := points_exact cs [] k bounds.2
  simp only [List.append_nil] at two
  change (do
    let (a,t) ← points k (tape ps++tape cs)
    let (b,u) ← points k t
    if u.isEmpty then some (a,b) else none) = _
  simp [one,two]

private def fromRaw (p : RawPoint) : Point :=
  (mkRat p.1.1 p.1.2,mkRat p.2.1 p.2.2)

private theorem recover (ps : List Point) : (ps.map raw).map fromRaw=ps := by
  have h (p : Point) : fromRaw (raw p)=p := by simp [fromRaw,raw,rawQ,Rat.mkRat_self]
  simp [List.map_map,Function.comp_def,h]

theorem tape_pair_injective {ps cs qs ds : List Point}
    (same : tape ps++tape cs=tape qs++tape ds) : ps=qs ∧ cs=ds := by
  have h := congrArg readInput same
  rw [input_roundtrip,input_roundtrip] at h
  have v := Option.some.inj h
  have a := congrArg (fun p : List RawPoint × List RawPoint => p.1.map fromRaw) v
  have b := congrArg (fun p : List RawPoint × List RawPoint => p.2.map fromRaw) v
  change (ps.map raw).map fromRaw=(qs.map raw).map fromRaw at a
  change (cs.map raw).map fromRaw=(ds.map raw).map fromRaw at b
  rw [recover,recover] at a b
  exact ⟨a,b⟩

end MostLikelyDelaunay.CompletionDecoding
