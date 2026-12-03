-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredFaceIndex
import MostLikelyDelaunay.OrthogonalSweepBits

namespace MostLikelyDelaunay.GridCollarScanBits

open GridEdgeListProducer BitArithmeticWords GridRecoveredFaceIndex

def slot (w : ℕ) := 256*(w+1)

theorem comparison {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    (OrthogonalSweepBits.sameWord w a b).val=decide (a=b) ∧
    4*(OrthogonalSweepBits.sameWord w a b).cost+(ripple false w a b 0).cost+12≤slot w := by
  refine ⟨OrthogonalSweepBits.same_exact ha hb,?_⟩
  simp only [OrthogonalSweepBits.sameWord,ripple_cost,slot]
  omega

def mapRun (w : ℕ) (f : α → Meter β) : List α → Meter (List β)
  | [] => ⟨[],slot w⟩
  | a::xs =>
    let t:=f a
    let r:=mapRun w f xs
    ⟨t.val::r.val,t.cost+r.cost+slot w⟩

theorem map_spec (w : ℕ) (f : α → Meter β) (xs : List α) (c : ℕ) (cap : ∀ a∈xs,(f a).cost≤c) :
    (mapRun w f xs).val=xs.map (fun a => (f a).val) ∧
    (mapRun w f xs).cost≤(xs.length+1)*(c+slot w) := by
  induction xs with
  | nil => simp [mapRun]
  | cons a xs ih =>
    obtain ⟨v,t⟩:=ih (fun z h => cap z (.tail _ h))
    exact ⟨congrArg ((f a).val :: ·) v,by
      have := cap a (.head _)
      change _ + _ + _ ≤ (xs.length+1+1)*(c+slot w)
      rw [Nat.add_mul,Nat.one_mul];omega⟩

def indexRun (w : ℕ) (d : Arc) : List Arc → Meter ℕ
  | [] => ⟨0,slot w⟩
  | a::ds => if a=d then ⟨0,slot w⟩ else
    let r:=indexRun w d ds
    ⟨r.val+1,r.cost+slot w⟩

theorem index_spec (w : ℕ) (d : Arc) (ds : List Arc) :
    (indexRun w d ds).val=ds.idxOf d ∧ (indexRun w d ds).cost≤(ds.length+1)*slot w := by
  induction ds with
  | nil => simp [indexRun]
  | cons a ds ih =>
    obtain ⟨val,cost⟩:=ih
    by_cases h : a=d
    · subst a;simp [indexRun];nlinarith [Nat.zero_le (ds.length*slot w)]
    · simp only [indexRun,ite_eq_right h,List.idxOf_cons_ne _ h,val,List.length_cons,true_and]
      rw [Nat.add_mul,Nat.one_mul];omega

def neighbours (w u : ℕ) : Rotation → Meter (List ℕ)
  | [] => ⟨[],slot w⟩
  | (a,ns)::rs => if a=u then ⟨ns,slot w⟩ else
    let r:=neighbours w u rs
    ⟨r.val,r.cost+slot w⟩

theorem neighbours_spec (w u : ℕ) (rs : Rotation) :
    (neighbours w u rs).val=(rs.lookup u).getD [] ∧
    (neighbours w u rs).cost≤(rs.length+1)*slot w := by
  induction rs with
  | nil => simp [neighbours]
  | cons a rs ih =>
    obtain ⟨k,ns⟩:=a
    by_cases h : k=u
    · subst k;simp [neighbours];nlinarith [Nat.zero_le (rs.length*slot w)]
    · have ne : (u==k)=false := beq_false_of_ne (Ne.symm h)
      simp only [neighbours,ite_eq_right h,List.lookup_cons,ne,List.length_cons,ih.1,true_and]
      rw [Nat.add_mul,Nat.one_mul];omega

def hop (back : Bool) (rs : Rotation) (a : Arc) := if back then prev rs a else next rs a

def stepRun (back : Bool) (w : ℕ) (rs : Rotation) (a : Arc) : Meter Arc :=
  let r:=neighbours w (if back then a.1 else a.2) rs
  let ls:=r.val
  ⟨if back then (nextTo ls.reverse a.2,a.1) else (a.2,nextTo ls a.1),
   r.cost+(5*ls.length+8)*slot w⟩

def fits (rs : Rotation) (s : ℕ) := rs.length≤s ∧ ∀ z∈rs,z.2.length≤s

theorem step_spec (back : Bool) (w s : ℕ) (rs : Rotation) (safe : fits rs s) (a : Arc) :
    (stepRun back w rs a).val=hop back rs a ∧ (stepRun back w rs a).cost≤(6*s+9)*slot w := by
  have cap (u : ℕ) : ((rs.lookup u).getD []).length≤s := by
    cases l : rs.lookup u with
    | none => simp
    | some ls =>
      obtain ⟨pre,post,eq,_⟩:=List.lookup_eq_some_iff.mp l
      exact safe.2 (u,ls) (by rw [eq];simp)
  have gen (u : ℕ) := neighbours_spec w u rs
  have cost (u : ℕ) : (neighbours w u rs).cost+(5*(neighbours w u rs).val.length+8)*slot w≤(6*s+9)*slot w := by
    rw [(gen u).1]
    calc _ ≤ (rs.length+1)*slot w+(5*s+8)*slot w :=
              Nat.add_le_add (gen u).2 (Nat.mul_le_mul_right _ (by have := cap u;omega))
         _ ≤ _ := by rw [←Nat.add_mul];apply Nat.mul_le_mul_right;have := safe.1;omega
  cases back <;> exact ⟨by simp [stepRun,hop,prev,next,(gen _).1],cost _⟩

def traceRun (w : ℕ) (back : Bool) (rs : Rotation) (start : Arc) : ℕ → Arc → Meter (List Arc)
  | 0,_ => ⟨[],slot w⟩
  | k+1,d =>
    let h:=stepRun back w rs d
    if h.val=start then ⟨[d],h.cost+slot w⟩ else
      let t:=traceRun w back rs start k h.val
      ⟨d::t.val,h.cost+t.cost+slot w⟩

theorem trace_spec (w s : ℕ) (back : Bool) (rs : Rotation) (safe : fits rs s) (start : Arc) (fuel : ℕ) (d : Arc) :
    (traceRun w back rs start fuel d).val=tour (hop back rs) start fuel d ∧
    (traceRun w back rs start fuel d).val.length≤fuel ∧
    (traceRun w back rs start fuel d).cost≤(fuel+1)*((6*s+10)*slot w) := by
  induction fuel generalizing d with
  | zero => simp [traceRun,tour]; nlinarith [Nat.zero_le (s*slot w)]
  | succ fuel ih =>
    let r:=stepRun back w rs d
    obtain ⟨val,cost⟩ := step_spec back w s rs safe d
    have old:=ih r.val
    by_cases stop : r.val=start
    · change (stepRun back w rs d).val=start at stop
      simp only [traceRun,stop,ite_true,tour,←val,List.length_singleton]
      constructor
      · simp
      · constructor
        · omega
        · nlinarith [Nat.zero_le (fuel*((6*s+10)*slot w))]
    · change ¬(stepRun back w rs d).val=start at stop
      simp only [traceRun,ite_eq_right stop,tour,←val,List.length_cons]
      exact ⟨congrArg (d::·) old.1,Nat.succ_le_succ old.2.1,by
        change r.cost+(traceRun w back rs start fuel r.val).cost+slot w≤(fuel+1+1)*_
        change r.cost≤_ at cost
        have := old.2.2
        rw [Nat.add_mul,Nat.one_mul];nlinarith⟩

end MostLikelyDelaunay.GridCollarScanBits
