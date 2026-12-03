-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GraphFields

namespace MostLikelyDelaunay.Fusion
open WordMachine TMTable GraphScan

private def states (s t : ℕ) : List (State s × State t) :=
  (0,0)::(List.finRange (s+1)).flatMap (fun i=>(List.finRange (t+1)).map (fun j=>(i,j)))

private def tag {s t} (i : State s) (j : State t) : State (states s t).length :=
  ⟨(states s t).idxOf (i,j),Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩
private def readTag (s t : ℕ) (i : State (states s t).length) :=
  (states s t)[i.val]?.getD (0,0)

private theorem decode {s t} (i : State s) (j : State t) : readTag s t (tag i j)=(i,j) := by
  have h:(i,j)∈states s t:=List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
  simp [readTag,tag,h]

private theorem zero_tag (s t : ℕ) : tag (0:State s) (0:State t)=0 := by apply Fin.ext;simp [tag,states]

def traced {t} (h : Pass t) (q : State t) : Cell→State t × Cell
  | none=>(q,none)
  | some b=>h.move q b

private def enabled {s} (q : State s) (x r w : Cell) (i : Rule s) :=
  q==i.state && x==i.readX && r==i.readR && w==i.readW

def monitor {t} (p : Machine) (h : Pass t) : Control (states p.states t).length := fun k=>
  let pair:=readTag p.states t k.1
  let row:=p.rules.find? (enabled pair.1 k.2.1 k.2.2.1 k.2.2.2)
  row.map (fun i=>
    let m:=traced h pair.2 i.emit
    ⟨tag i.next m.1,i.x,i.r,i.w,m.2⟩)

def fused {t} (p : Machine) (h : Pass t) : Machine := compile (monitor p h) p.exponent

def future (p : Machine) : List Unit→Config p.states→Word
  | [],_=>[]
  | _::ticks,c=> match p.rules.find? c.matches with
    | none=>[]
    | some i=>prepend i.emit (future p ticks (c.next i))

private theorem save (p : Machine) (ticks : List Unit) (c : Config p.states) :
    (simulate p ticks c).val=(future p ticks c).reverse++c.outRev := by
  induction ticks generalizing c with
  | nil=>rfl
  | cons u ticks ih=>
    cases hi:p.rules.find? c.matches with
    | none=>simp [simulate,future,hi]
    | some i=>
      simp only [simulate,future,hi,ih]
      cases he:i.emit <;> simp [he,prepend,Config.next,List.append_assoc]

def embed {s t} (c : Config s) (q : State t) (out : Word) :
    Config (states s t).length := ⟨tag c.state q,c.x,c.r,c.w,out⟩

private theorem observed {t} (p : Machine) (h : Pass t) (c : Config p.states) (q : State t) (out : Word) :
    (rows (monitor p h)).find? (embed c q out).matches=(p.rules.find? c.matches).map
      (fun i=>let m:=traced h q i.emit
              pack (key (embed c q out)) ⟨tag i.next m.1,i.x,i.r,i.w,m.2⟩) := by
  rw [lookup]
  simp only [monitor,key,embed,decode]
  change Option.map _ (Option.map _ (p.rules.find? c.matches))=_
  cases p.rules.find? c.matches <;> rfl

private theorem fusion {t} (p : Machine) (h : Pass t) (e : ∀ q,h.finish q=none)
    (ticks : List Unit) (c : Config p.states) (q : State t) (out : Word) :
    future (fused p h) ticks (embed c q out)=scan h q (future p ticks c) := by
  induction ticks generalizing c q out with
  | nil=>simp [future,scan,e,prepend]
  | cons u ticks ih=>
    have obs:=observed p h c q out
    cases he:p.rules.find? c.matches with
    | none=>
      simp only [he,Option.map_none] at obs
      simp only [future,fused,compile,obs,he,scan,e,prepend,Option.elim]
    | some i=>
      simp only [he,Option.map_some] at obs
      let m:=traced h q i.emit
      let out':=prepend m.2 out
      let a:Action (states p.states t).length:=⟨tag i.next m.1,i.x,i.r,i.w,m.2⟩
      have next : (embed c q out).next (pack (key (embed c q out)) a)=embed (c.next i) m.1 out' := by
        cases hm:m.2 <;> simp [embed,Config.next,a,pack,out',prepend,hm]
      simp only [future]
      have seen : (fused p h).rules.find? (embed c q out).matches=some (pack (key (embed c q out)) a) := obs
      erw [seen,he]
      change prepend m.2 (future (fused p h) ticks ((embed c q out).next (pack (key (embed c q out)) a)))=_
      erw [next,ih]
      cases ei:i.emit with
      | none=>simp only [m,ei,traced,prepend,Option.elim]
      | some b=>simp only [m,ei,traced,prepend,Option.elim,scan]

theorem execute_fused {t} (p : Machine) (h : Pass t) (e : ∀ q,h.finish q=none) (x r : Word) :
    (execute (fused p h) x r).val=scan h 0 (execute p x r).val := by
  let ticks:=(clock (base x r) p.exponent).val
  have start_eq : start (fused p h) x r=embed (start p x r) (0:State t) [] := by
    simp only [start,embed,zero_tag];rfl
  change (simulate (fused p h) ticks _).val.reverse=scan h 0 (simulate p ticks _).val.reverse
  simp only [save,start,List.append_nil,List.reverse_reverse]
  exact fusion p h e ticks (start p x r) 0 []

theorem source_fields (p : Machine) (header : Bool) (x r : Word) :
    (execute (fused p (GraphFields.pass header)) x r).val =
      if header then (GraphFields.split (execute p x r).val).1
      else (GraphFields.split (execute p x r).val).2 := by
  rw [execute_fused _ _ (fun _=>rfl),←execute_scan _ _ []]
  exact GraphFields.execute_split header _ []

end MostLikelyDelaunay.Fusion
