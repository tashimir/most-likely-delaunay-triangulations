-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.LayoutCollar
import MostLikelyDelaunay.OrthogonalVisibility

namespace MostLikelyDelaunay.LatticeNormalize
open WordMachine LayoutCode LayoutLists LayoutFrameTools BinaryOps
open Fold (call side halves invoke)
open CompileUnary (productMachine product_exact tally)

abbrev Raw := (List (ℕ×ℕ) × List N) × (List ℕ × List (ℕ×ℕ))
abbrev Chart := ((List ℕ × List ℕ) × List ℕ) × (List ℕ × List (ℕ×ℕ))

def mulU : Op (ℕ×ℕ) ℕ where
  val p := p.1*p.2
  tm := call (side true) (side false) productMachine
  run p := by
    rw [invoke]
    change (execute _ (execute _ (CompilePair.pairWord _ _) []).val
      (execute _ (CompilePair.pairWord _ _) []).val).val=_
    rw [halves,halves]; exact product_exact _ _

private def rankOp [Rep α] (leq : Op (α×α) Bool) : Op (List α × α) ℕ :=
  let takeOne := branch leq (konst ([] : List ℕ)) (konst [0])
  ((snd.pair fst).comp takeOne.flatE).comp length

private theorem counts [Rep α] (leq : Op (α×α) Bool) (xs : List α) (q : α) :
    (rankOp leq).val (xs,q)=(xs.filter (fun x=> !(leq.val (q,x)))).length := by
  change (xs.flatMap (fun x=>if leq.val (q,x) then [] else [0])).length=_
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases eq:leq.val (q,x) <;> simp [eq,ih]

theorem rational_rank {α : Type} [Rep α] (key : α→ℚ) (leq : Op (α×α) Bool)
    (h : ∀ a b,leq.val (a,b)=decide (key a≤key b)) (xs : List α) (q : α) :
    (rankOp leq).val (xs,q)=OrthogonalVisibility.rank (key q) (xs.map key) := by
  rw [counts]
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [h] at ih
    by_cases k : key x<key q
    · simp [OrthogonalVisibility.rank,h,k,not_le.mpr k,ih,Nat.add_comm]
    · simp [OrthogonalVisibility.rank,h,k,le_of_not_gt k,ih]

def pool : Op Raw (List ℕ) :=
  let ends : Op Raw (List (ℕ×ℕ)) := fst.L
  (((ends.comp (OpMap fst)).pair (ends.comp (OpMap snd))).comp app).pair snd.L |>.comp app

private def widthX : Op Raw ℕ := (snd.L.comp length).add (konst 2)
private def widthY : Op Raw ℕ := (fst.R.comp length).add (konst 1)

private def scaledX {α : Type} [Rep α] (env : Op α Raw) (q offset : Op α ℕ) : Op α ℕ :=
  let r := ((env.comp pool).pair q).comp (rankOp le)
  (((env.comp widthX).pair r).comp mulU).add offset

private def edgeRanks : Op Raw (List ℕ) :=
  let xs : Op Raw (List ℕ) := snd.L
  let i : Op (Raw×ℕ) ℕ := snd
  let q := (i.pair (fst.comp xs)).comp (nthD 0)
  (var.pair ((xs.comp length).comp range)).comp (scaledX fst q (i.add (konst 1))).mapE

private def heights : Op Raw (List ℕ) :=
  let xs : Op Raw (List N) := fst.R
  let i : Op (Raw×ℕ) ℕ := snd
  let q := (i.pair (fst.comp xs)).comp (nthD (N.mk 0))
  let r := ((fst.comp xs).pair q).comp (rankOp leOp)
  (var.pair ((xs.comp length).comp range)).comp ((((fst.comp widthY).pair r).comp mulU).add i).mapE

def normalize : Op Raw Chart :=
  let ends : Op Raw (List (ℕ×ℕ)) := fst.L
  let lo := (var.pair ends).comp (scaledX fst snd.L (konst 0)).mapE
  let hi := (var.pair ends).comp (scaledX fst snd.R ((fst.R.L.comp length).add (konst 1))).mapE
  ((lo.pair hi).pair heights).pair (edgeRanks.pair snd.R)

def datum (lo hi : Fin n→ℕ) (h : Fin n→ℕ) (c : Fin m→ℕ) (l u : Fin m→Fin n) : Raw :=
  ((List.ofFn (fun i=>(lo i,hi i)),List.ofFn (fun i=>N.mk (h i))),
   (List.ofFn c,List.ofFn (fun j=>((l j).val,(u j).val))))

private theorem nth (f : Fin n→α) [Rep α] (i : Fin n) (d : α) :
    (nthD d).val (i.val,List.ofFn f)=f i := by
  change ((List.ofFn f).drop i.val).headD d=_
  simp [List.headD_eq_head?_getD,List.head?_drop]

def spec (D : OrthogonalVisibility.Bars n m) : Chart :=
  (((List.ofFn (fun v=>OrthogonalVisibility.xbase D (D.left v)),
     List.ofFn (fun v=>OrthogonalVisibility.xbase D (D.right v)+m+1)),
     List.ofFn (fun v=>OrthogonalVisibility.ybase D (D.level v)+v.val)),
     List.ofFn (fun e=>OrthogonalVisibility.xbase D (D.column e)+e.val+1),
     List.ofFn (fun e=>((D.low e).val,(D.high e).val)))

def bars (lo hi : Fin n→ℕ) (h : Fin n→ℕ) (c : Fin m→ℕ) (l u : Fin m→Fin n) :
    OrthogonalVisibility.Bars n m := ⟨fun i=>lo i,fun i=>hi i,fun i=>h i,fun i=>c i,l,u⟩

private theorem map_indices (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i.val=g i) :
    (List.range n).map f=List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using h ⟨i,by simpa using hi⟩

theorem exact (lo hi : Fin n→ℕ) (h : Fin n→ℕ) (c : Fin m→ℕ) (l u : Fin m→Fin n) :
    normalize.val (datum lo hi h c l u) = spec (bars lo hi h c l u) := by
  let d := datum lo hi h c l u
  let b := bars lo hi h c l u
  have xp : (pool.val d).map (fun q:ℕ=>(q:ℚ))=OrthogonalVisibility.xs b := by
    change (((List.ofFn (fun i=>(lo i,hi i))).map Prod.fst ++
       (List.ofFn (fun i=>(lo i,hi i))).map Prod.snd) ++ List.ofFn c).map _=_
    simp only [List.map_append,List.map_ofFn,Function.comp_def,OrthogonalVisibility.xs,b,bars]
  have yp : d.1.2.map (fun q:N=>(q.n:ℚ))=OrthogonalVisibility.ys b := by
    change (List.ofFn (fun i=>N.mk (h i))).map _=_
    rw [List.map_ofFn];rfl
  have xr (q : ℕ) : (rankOp le).val (pool.val d,q)=OrthogonalVisibility.rank q (OrthogonalVisibility.xs b) := by
    rw [←xp]
    exact rational_rank (fun q:ℕ=>(q:ℚ)) le (fun a b=>by change decide (a≤b)=_;simp) _ _
  have yr (q : N) : (rankOp leOp).val (d.1.2,q)=OrthogonalVisibility.rank q.n (OrthogonalVisibility.ys b) := by
    rw [←yp]
    exact rational_rank (fun q:N=>(q.n:ℚ)) leOp (fun a b=>by change decide (a.n≤b.n)=_;simp) _ _
  have sx : widthX.val d=m+2 := by change (List.ofFn c).length+2=_;rw [List.length_ofFn]
  have sy : widthY.val d=n+1 := by change (List.ofFn _).length+1=_;rw [List.length_ofFn]
  have nc : d.2.1.length=m := List.length_ofFn
  have nh : d.1.2.length=n := List.length_ofFn
  have rowsH : heights.val d=List.ofFn (fun v=>OrthogonalVisibility.ybase b (b.level v)+v.val) := by
    change (List.range d.1.2.length).map (fun i=>widthY.val d*
      (rankOp leOp).val (d.1.2,(nthD (N.mk 0)).val (i,d.1.2))+i)=_
    rw [nh,sy];apply map_indices;intro i
    rw [show (nthD (N.mk 0)).val (i.val,d.1.2)=N.mk (h i) from nth _ i _,yr];rfl
  have cols : edgeRanks.val d=List.ofFn (fun e=>OrthogonalVisibility.xbase b (b.column e)+e.val+1) := by
    change (List.range d.2.1.length).map (fun i=>widthX.val d*
      (rankOp le).val (pool.val d,(nthD 0).val (i,d.2.1))+(i+1))=_
    rw [nc,sx];apply map_indices;intro i
    rw [show (nthD 0).val (i.val,d.2.1)=c i from nth _ i _,xr]
    exact (Nat.add_assoc ..).symm
  change (((d.1.1.map (fun p=>widthX.val d*(rankOp le).val (pool.val d,p.1)+0),
    d.1.1.map (fun p=>widthX.val d*(rankOp le).val (pool.val d,p.2)+(d.2.1.length+1))),heights.val d),
    edgeRanks.val d,d.2.2)=spec b
  rw [rowsH,cols,sx,nc]
  change ((( (List.ofFn (fun i=>(lo i,hi i))).map _,(List.ofFn (fun i=>(lo i,hi i))).map _),
    _),_,_)=_
  simp only [List.map_ofFn,Function.comp_def,xr,Nat.add_zero,spec,OrthogonalVisibility.xbase,Nat.add_assoc]
  rfl

end MostLikelyDelaunay.LatticeNormalize
