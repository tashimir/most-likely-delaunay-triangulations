-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.CycleHeader
import MostLikelyDelaunay.CompletionBudget

namespace MostLikelyDelaunay.UnarySiteHeader
open BitArithmeticWords CompletionBudget FaceCost GridCurves

def scanHeader : List Bool → Meter (ℕ×List Bool)
  | []=>⟨(0,[]),1⟩
  | false::bs=>⟨(0,bs),1⟩
  | true::bs=>let a:=scanHeader bs;⟨(a.val.1+1,a.val.2),a.cost+1⟩

private theorem scanHeader_le (bs : List Bool) : (scanHeader bs).val.2.length≤bs.length := by
  induction bs with
  | nil=>decide
  | cons b bs ih=>cases b <;> simp [scanHeader]; omega

private theorem scanHeader_header (bs : List Bool) (d : ℕ) :
    scanHeader (List.replicate d true++false::bs) = ⟨(d,bs),d+1⟩ := by
  induction d with
  | zero=>rfl
  | succ d ih=>simp only [List.replicate_succ,List.cons_append,scanHeader,ih]

def readNat (bs : List Bool) : Meter (ℕ×List Bool) :=
  let h:=scanHeader bs
  ⟨(h.val.1,h.val.2.drop h.val.1),h.cost+h.val.1+1⟩

private theorem nat_le (bs : List Bool) : (readNat bs).val.2.length≤bs.length := by
  change ((scanHeader bs).val.2.drop _).length≤_
  rw [List.length_drop];exact (Nat.sub_le _ _).trans (scanHeader_le bs)

private theorem nat_record (z : ℕ) (bs : List Bool) :
    readNat (numeral z++bs)=⟨(z.log2+1,bs),2*(z.log2+1)+2⟩ := by
  let d:=z.log2+1
  let tail:=(List.range d).map (fun i=>z.testBit i)
  change readNat (((List.replicate d true++[false])++tail)++bs)=_
  simp only [List.append_assoc,List.cons_append,List.nil_append,readNat,scanHeader_header]
  have size : tail.length=d := by simp [tail]
  have skip : (tail++bs).drop d=bs := by rw [←size,List.drop_left]
  rw [skip];congr 1;omega

def readQ : List Bool→Meter (ℕ×List Bool)
  | []=>⟨(1,[]),1⟩
  | _::bs=>
    let n:=readNat bs
    let d:=readNat n.val.2
    ⟨(max n.val.1 d.val.1,d.val.2),n.cost+d.cost+n.val.1+d.val.1+2⟩

private theorem rat_le (bs : List Bool) : (readQ bs).val.2.length≤bs.length := by
  cases bs with
  | nil=>decide
  | cons b bs=>
    change (readNat (readNat bs).val.2).val.2.length≤bs.length+1
    exact (nat_le _).trans ((nat_le _).trans (Nat.le_succ _))

private theorem field_width (q : ℚ) :
    max (q.num.natAbs.log2+1) (q.den.log2+1)=width q := by
  change _=(max q.num.natAbs q.den).log2+1
  rcases le_total q.num.natAbs q.den with h|h
  · have m : q.num.natAbs.log2 ≤ q.den.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_monotone (b:=2) h
    rw [max_eq_right h,max_eq_right (Nat.add_le_add_right m 1)]
  · have m : q.den.log2 ≤ q.num.natAbs.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_monotone (b:=2) h
    rw [max_eq_left h,max_eq_left (Nat.add_le_add_right m 1)]

private theorem rational_record (q : ℚ) (bs : List Bool) :
    (readQ (rational q++bs)).val=(width q,bs) ∧ (readQ (rational q++bs)).cost≤6*(width q+1) := by
  let n:=q.num.natAbs.log2+1
  let d:=q.den.log2+1
  have hn : n≤width q :=(le_max_left n d).trans_eq (field_width q)
  have hd : d≤width q :=(le_max_right n d).trans_eq (field_width q)
  simp only [rational,List.cons_append,readQ,List.append_assoc,nat_record,field_width]
  change _ ∧ 2*n+2+(2*d+2)+n+d+2≤_
  exact ⟨trivial,by omega⟩

def read : (bs : List Bool)→Meter (ℕ×ℕ)
  | []=>⟨(0,1),1⟩
  | false::_=>⟨(0,1),1⟩
  | true::bs=>
    let a:=readQ bs
    let b:=readQ a.val.2
    let t:=read b.val.2
    ⟨(t.val.1+1,a.val.1+b.val.1+2+t.val.2),
     a.cost+b.cost+t.cost+2*(t.val.1+t.val.2+a.val.1+b.val.1+4)⟩
termination_by bs=>bs.length
decreasing_by
  have h:=(rat_le (readQ bs).val.2).trans (rat_le bs)
  exact Nat.lt_succ_of_le h

def run (xs : List Point) := read (tape xs)

theorem measured (xs : List Point) :
    (run xs).val=(xs.length,width xs) ∧ (run xs).cost≤10*(width xs+1)^2 := by
  induction xs with
  | nil=>simp only [run,tape,read];decide
  | cons p ps ih=>
    let w:=width ps
    let x:=width p.1
    let y:=width p.2
    have first:=rational_record p.1 (rational p.2++tape ps)
    have sec:=rational_record p.2 (tape ps)
    change (read (true::((rational p.1++rational p.2)++tape ps))).val=_ ∧
      (read (true::((rational p.1++rational p.2)++tape ps))).cost≤_
    rw [List.append_assoc,read]
    simp only [first.1,sec.1]
    constructor
    · change ((run ps).val.1+1,x+y+2+(run ps).val.2)=(ps.length+1,x+y+1+1+w)
      rw [ih.1]
    · change _+_+(run ps).cost+2*((run ps).val.1+(run ps).val.2+x+y+4)≤10*((x+y+1+1+w)+1)^2
      rw [ih.1]
      have a : (readQ (rational p.1++(rational p.2++tape ps))).cost≤6*(x+1):=first.2
      have b : (readQ (rational p.2++tape ps)).cost≤6*(y+1):=sec.2
      have c : (run ps).cost≤10*(w+1)^2:=ih.2
      have s : ps.length≤w:=length_le_width ps
      change _+_+_+2*(ps.length+w+x+y+4)≤_
      nlinarith only [a,b,c,s,Nat.zero_le w,Nat.zero_le x,Nat.zero_le y,Nat.zero_le (w*x),
        Nat.zero_le (w*y),Nat.zero_le (x*y),Nat.zero_le (x^2),Nat.zero_le (y^2)]

end MostLikelyDelaunay.UnarySiteHeader
