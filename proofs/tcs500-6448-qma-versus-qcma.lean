import OMAStatements.S_tcs500_6448_qma_versus_qcma

open OMA.S_tcs500_6448_qma_versus_qcma
open Polynomial
noncomputable section
namespace Wire
namespace Printer
open Turing StateTransition

/- 打印器只依赖多项式上界。每个 Block 有有限多个标号，拼接时把前一段的
   出口接到后一段的入口。Runs 同时记录所有栈的内容和步数上界。 -/

inductive K where
  | src | aux | tmp | num | kr | pool | reps | row | col | ka | kb | kind | buf | out
  deriving DecidableEq

open K
instance : Fintype K := Fintype.ofList [src, aux, tmp, num, kr, pool, reps, row, col, ka, kb, kind, buf, out]
  (by intro i; cases i <;> simp)

abbrev W := List Bool
abbrev Store := K → W
abbrev Reg := Bool × Option Bool
abbrev Ins (L : Type) := TM2.Stmt (fun _ : K => Bool) L Reg
abbrev Cfg (L : Type) := TM2.Cfg (fun _ : K => Bool) L Reg
def wr (s : Store) (k : K) (v : W) := Function.update s k v
def zero : Reg := (false, none)

structure Block where
  L : Type
  fin : Fintype L
  start : L
  code : {X : Type} → (L → X) → X → L → Ins X

variable {X : Type} {M : X → Ins X} {s t u : Store} {a b c : ℕ}

def Goes (M : X → Ins X) (v w : Cfg X) (n : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step M) v (some w) n)

theorem Goes.thenGo {v w z : Cfg X} (h : Goes M v w a) (g : Goes M w z b) :
    Goes M v z (a + b) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

theorem Goes.one {i : X} {r : Reg} {v : Cfg X} (h : TM2.stepAux (M i) r s = v) :
    Goes M ⟨some i, r, s⟩ v 1 :=
  ⟨⟨⟨1, show some (TM2.stepAux (M i) r s) = some v from congrArg some h⟩, le_rfl⟩⟩

def Runs (p : Block) (s t : Store) (n : ℕ) : Prop :=
  ∀ ⦃X : Type⦄ (M : X → Ins X) (e : p.L → X) (z : X), (∀ i, M (e i) = p.code e z i) →
    Goes M ⟨some (e p.start), zero, s⟩ ⟨some z, zero, t⟩ n

variable {p q : Block}

theorem Runs.bound (h : Runs p s t a) (le : a ≤ b) : Runs p s t b := by
  intro X M e z he
  obtain ⟨g⟩ := h M e z he
  exact ⟨⟨g.toEvalsTo, g.steps_le_m.trans le⟩⟩

def seq (p q : Block) : Block where
  L := p.L ⊕ q.L
  fin := by letI := p.fin; letI := q.fin; infer_instance
  start := .inl p.start
  code e z := Sum.elim (p.code (e ∘ Sum.inl) (e (.inr q.start))) (q.code (e ∘ Sum.inr) z)

theorem Runs.seq (h : Runs p s t a) (g : Runs q t u b) :
    Runs (seq p q) s u (a+b) := by
  intro X M e z he
  exact (h M (fun i => e (Sum.inl i)) (e (Sum.inr q.start)) (fun i => he (.inl i))).thenGo
    (g M (fun i => e (Sum.inr i)) z (fun i => he (.inr i)))

def loop (k : K) (p : Block) : Block where
  L := Option p.L
  fin := by letI := p.fin; infer_instance
  start := none
  code e z
    | none => .pop k (fun _ b => (false, b)) (.branch (fun r => r.2.isSome)
        (.load (fun _ => zero) (.goto (fun _ => e (some p.start))))
        (.load (fun _ => zero) (.goto (fun _ => z))))
    | some i => p.code (e ∘ some) (e none) i

variable {k : K}

theorem done (h : s k = []) : Runs (loop k p) s s 1 := by
  intro X M e z he
  apply Goes.one
  rw [he]
  simp [loop, h]

theorem more {d : Bool} {l : W} (h : s k = d :: l)
    (hp : Runs p (wr s k l) t a) (hr : Runs (loop k p) t u b) :
    Runs (loop k p) s u (1+a+b) := by
  intro X M e z he
  have step : Goes M ⟨some (e none), zero, s⟩ ⟨some (e (some p.start)), zero, wr s k l⟩ 1 := by
    apply Goes.one
    rw [he none]
    simp [loop, h, wr]
  exact (step.thenGo (hp M (fun i => e (some i)) (e none)
    (fun i => he (some i)))).thenGo (hr M e z he)

def cons (k : K) (b : Bool) : Block where
  L := Unit
  fin := inferInstance
  start := ()
  code _ z _ := .push k (fun _ => b) (.goto (fun _ => z))

theorem put (k : K) (b : Bool) (s : Store) :
    Runs (cons k b) s (wr s k (b :: s k)) 1 := by
  intro X M e z he
  apply Goes.one
  rw [he]
  rfl


-- 在两个栈之间反向传送位串，可选择加一或把各位写入输出栈。
def sweep (k j : K) (inc printBit : Bool) : Block where
  L := Unit
  fin := inferInstance
  start := ()
  code e z _ :=
    let bit := fun r : Reg => r.2.getD false
    let act : Ins _ := .push j (fun r => xor (inc && !r.1) (bit r))
      (.load (fun r => (r.1 || !(bit r), none)) (.goto (fun _ => e ())))
    .pop k (fun r b => (r.1, b)) (.branch (fun r => r.2.isSome)
      (if printBit then .push out bit act else act)
      (.load (fun _ => zero) (.goto (fun _ => z))))

def carry (inc : Bool) : Bool → W → W
  | _, [] => []
  | c, b::l => xor (inc && !c) b :: carry inc (c || !b) l

theorem sweep_run {j : K} (h : k ≠ j) (ho : k ≠ out) (hjo : j ≠ out)
    (inc pr : Bool) (s : Store) :
    Runs (sweep k j inc pr) s
      (wr (wr (wr s k []) j ((carry inc false (s k)).reverse ++ s j)) out
        ((if pr then (s k).reverse else []) ++ s out)) ((s k).length + 1) := by
  intro X M e z he
  suffices ∀ (l : W) (s : Store) (c : Bool), s k = l →
      Goes M ⟨some (e ()), (c, none), s⟩
        ⟨some z, zero, wr (wr (wr s k []) j ((carry inc c l).reverse ++ s j)) out
          ((if pr then l.reverse else []) ++ s out)⟩ (l.length + 1) from
    this _ _ false rfl
  intro l
  induction l with
  | nil =>
    intro s c hs
    apply Goes.one
    rw [he ()]
    simp [sweep, hs, carry, wr, Function.update_comm h, Function.update_comm ho]
  | cons b l ih =>
    intro s c hs
    let t := wr (wr (wr s k l) out (if pr then b :: s out else s out)) j
      (xor (inc && !c) b :: s j)
    have st : Goes M ⟨some (e ()), (c, none), s⟩ ⟨some (e ()), (c || !b, none), t⟩ 1 := by
      apply Goes.one
      rw [he ()]
      cases pr <;> simp [sweep, hs, t, wr, Ne.symm h, Ne.symm ho, hjo,
        Function.update_comm ho]
    have eq := st.thenGo (ih t (c || !b) (by simp [t, wr, h, ho]))
    rw [List.length_cons, show l.length + 1 + 1 = 1 + (l.length + 1) by omega]
    convert eq using 1
    congr 1
    funext i
    by_cases hi : i = k
    · subst i; simp [t, wr, h, ho]
    by_cases hj : i = j
    · subst i; simp [t, wr, carry, hjo]
    by_cases hu : i = out
    · subst i; cases pr <;> simp [t, wr, carry, Ne.symm hjo]
    simp [t, wr, hi, hj, hu]

theorem bits_succ (w v : ℕ) :
    bitsOfNat (w+1) v = decide (v % 2 = 1) :: bitsOfNat w (v/2) := by
  simp [bitsOfNat, List.range_succ_eq_map, Function.comp_def, Nat.testBit_zero, Nat.testBit_succ]

theorem carry_bits (inc c : Bool) (w v : ℕ) :
    carry inc c (bitsOfNat w v) = bitsOfNat w (v + (if inc && !c then 1 else 0)) := by
  induction w generalizing c v with
  | zero => rfl
  | succ w ih =>
    rw [bits_succ, carry, ih, bits_succ w (v + _)]
    have hm : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hm with hm|hm <;> cases c <;> cases inc <;>
      simp [hm]
    all_goals exact ⟨by omega, congrArg _ (by omega)⟩


def blank (n : ℕ) := List.replicate n false

def nop : Block where
  L := Unit
  fin := inferInstance
  start := ()
  code _ z _ := .goto (fun _ => z)

theorem nop_run (s : Store) : Runs nop s s 1 := by
  intro X M e z he
  apply Goes.one
  rw [he]; rfl

theorem counted {f : ℕ → W → Store} {n cost : ℕ}
    (hk : ∀ i l, f i l k = l)
    (hw : ∀ i l r, wr (f i l) k r = f i r)
    (hp : ∀ i l, Runs p (f i l) (f (i+1) l) cost) :
    Runs (loop k p) (f 0 (blank n)) (f n []) (n * (1+cost) + 1) := by
  suffices ∀ d i, Runs (loop k p) (f i (blank d)) (f (i+d) []) (d*(1+cost)+1) from
    by simpa using this n 0
  intro d
  induction d with
  | zero => intro i; simpa [blank] using (done (p := p) (hk i []))
  | succ d ih =>
    intro i
    rw [Nat.succ_mul, show d*(1+cost)+(1+cost)+1 = 1+cost+(d*(1+cost)+1) by omega,
      show i+d.succ = i+1+d by omega]
    exact more (by rw [hk]; exact List.replicate_succ)
      (by rw [hw]; exact hp i (blank d)) (ih (i+1))

theorem move {j : K} (h : k ≠ j) (b : Bool) (s : Store) :
    Runs (loop k (cons j b)) s
      (wr (wr s k []) j (List.replicate (s k).length b ++ s j)) ((s k).length * 2 + 1) := by
  generalize hx : s k = l
  induction l generalizing s with
  | nil => 
    convert done (p := cons j b) hx using 1
    · funext i; by_cases e : i = k <;> by_cases f : i = j <;> simp_all only [wr, List.length_nil, List.replicate_zero,List.nil_append, Function.update_apply, ite_true, ite_false]
    · rfl
  | cons d l ih =>
    have g := put j b (wr s k l)
    let t := wr (wr s k l) j (b :: (wr s k l) j)
    have e := more hx g (ih (s := t) (by simp [t, wr, h]))
    rw [List.length_cons, show (l.length+1)*2+1 = 1+1+(l.length*2+1) by omega]
    convert e using 1
    funext i
    by_cases hi : i = j
    · subst i; simp [t, wr, Ne.symm h, List.replicate_add, List.append_assoc]
    by_cases e : i = k <;> simp [t, wr, hi, e, h]

def clear (k : K) := loop k nop

theorem clean (k : K) (s : Store) :
    Runs (clear k) s (wr s k []) ((s k).length * 2 + 1) := by
  generalize hx : s k = l
  induction l generalizing s with
  | nil => 
    convert done (p := nop) hx using 1 <;> first | rfl | rw [← hx]; exact Function.update_eq_self _ _
  | cons d l ih =>
    have e := more hx (nop_run (wr s k l)) (ih (s := wr s k l) (by simp [wr]))
    simpa [wr, clear, Nat.succ_mul, add_assoc, add_left_comm, add_comm] using e

def dup := loop src (seq (cons aux false) (cons tmp false))

theorem dup_run (s : Store) : Runs dup s
    (wr (wr (wr s src []) aux (blank (s src).length ++ s aux)) tmp
      (blank (s src).length ++ s tmp)) ((s src).length * 3 + 1) := by
  unfold dup
  generalize hx : s src = l
  induction l generalizing s with
  | nil =>
    have := done (p := seq (cons aux false) (cons tmp false)) hx
    convert this using 1
    funext i; cases i <;> simp [wr, blank, hx]
    rfl
  | cons d l ih =>
    have g := (put aux false (wr s src l)).seq (put tmp false _)
    have e := more hx g (ih (s := wr (wr (wr s src l) aux
        (false :: (wr s src l) aux)) tmp (false :: s tmp)) (by simp [wr]))
    rw [List.length_cons, show (l.length+1)*3+1 = 1+(1+1)+(l.length*3+1) by omega]
    convert e using 1
    funext i; cases i <;> simp [wr, blank, List.replicate_add]


def Ready (s : Store) (n : ℕ) : Prop :=
  s src = blank n ∧ s aux = [] ∧ s tmp = [] ∧ s num = []

def monoGen (v : ℕ → ℕ) := ∃ (p : Block) (d : Polynomial ℕ),
  ∀ n s, Ready s n → Runs p s (wr s num (blank (v n))) (d.eval n)

theorem monoConst (m : ℕ) : monoGen (fun _ => m) := by
  induction m with
  | zero =>
    refine ⟨nop, 1, fun n s h => ?_⟩
    have he : wr s num (blank 0) = s := by
      change Function.update s num [] = s
      rw [← h.2.2.2]; simp
    rw [he, eval_one]
    exact nop_run _
  | succ m ih =>
    obtain ⟨p,d,h⟩ := ih
    refine ⟨seq p (cons num false), d+1, fun n s hs => ?_⟩
    simpa [wr, blank, List.replicate_succ] using (h n s hs).seq (put num false _)

def extendN := seq dup (loop aux (cons src false))

theorem extend_run (n : ℕ) (s : Store) (hs : s src = blank n) (ha : s aux = []) :
    Runs extendN s (wr s tmp (blank n ++ s tmp)) (n*3+1+(n*2+1)) := by
  have g := (dup_run s).seq (move (k:=aux) (j:=src) (by decide) false _)
  convert g using 1
  · rfl
  · funext i; cases i <;> simp [wr, hs, ha, blank]
  · simp [wr, hs, ha, blank]

theorem monoMul {v : ℕ → ℕ} (h : monoGen v) (r : Polynomial ℕ) (hr : ∀ n, r.eval n = v n) :
    monoGen (fun n => v n * n) := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨seq p (seq (loop num extendN) (loop tmp (cons num false))),
    d + (r*(1+(X*3+1+(X*2+1)))+1 + (r*X*2+1)), fun n s hs => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hs
  let f := fun (i : ℕ) (l : W) => wr (wr s tmp (blank (i*n))) num l
  have hc : Runs (loop num extendN) (f 0 (blank (v n))) (f (v n) [])
      (v n * (1+(n*3+1+(n*2+1)))+1) := by
    apply counted (f := f)
    · simp [f,wr]
    · simp [f,wr]
    · intro i l
      convert extend_run n (f i l) (by simp [f,wr,h1]) (by simp [f,wr,h2]) using 1
      funext k; cases k <;> simp [f,wr,blank,add_mul,add_comm (i*n) n]
  have he : f 0 (blank (v n)) = wr s num (blank (v n)) := by
    funext k; cases k <;> simp [f,wr,blank,h3]
  rw [he] at hc
  have g := (hp n s ⟨h1,h2,h3,h4⟩).seq (hc.seq (move (k:=tmp) (j:=num) (by decide) false _))
  convert g using 1
  · funext k; cases k <;> simp [f,wr,blank,h3]
  · simp [f,wr,blank,hr]

def Generate (r : Polynomial ℕ) (k : K) (b : Bool) := ∃ (p : Block) (d : Polynomial ℕ),
  ∀ n s, Ready s n → Runs p s (wr s k (List.replicate (r.eval n) b ++ s k)) (d.eval n)

theorem genMono {r : Polynomial ℕ} (h : monoGen (fun n => r.eval n)) (k : K) (b : Bool)
    (hk : k ≠ num) : Generate r k b := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨seq p (loop num (cons k b)), d + (r*2+1), fun n s hs => ?_⟩
  convert (hp n s hs).seq (move (Ne.symm hk) b _) using 1
  · simp [wr, blank, hk, ← hs.2.2.2]
  · simp [wr, blank]

theorem generate (r : Polynomial ℕ) (k : K) (b : Bool)
    (h1 : k ≠ src) (h2 : k ≠ aux) (h3 : k ≠ tmp) (h4 : k ≠ num) : Generate r k b := by
  induction r using Polynomial.induction_on with
  | C m => exact genMono (by simpa using monoConst m) k b h4
  | add r t hr ht =>
    obtain ⟨p,d,hp⟩ := hr
    obtain ⟨q,e,hq⟩ := ht
    refine ⟨seq q p, e+d, fun n s hs => ?_⟩
    have h := (hq n s hs).seq (hp n _ (by
      simpa [Ready, wr, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using hs))
    simpa [wr, List.replicate_add, -List.replicate_append_replicate] using h
  | monomial i m _ =>
    apply genMono _ k b h4
    generalize i+1 = a
    induction a with
    | zero => simpa using monoConst m
    | succ a ih =>
      simpa only [pow_succ, ← mul_assoc, eval_mul, eval_X] using
        (monoMul ih (C m * X^a) (fun _ => rfl))


theorem carry_off (l : W) (c : Bool) : carry false c l = l := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp [carry, ih]

theorem bits_len (w v : ℕ) : (bitsOfNat w v).length = w := by simp [bitsOfNat]
theorem bits_zero (w : ℕ) : bitsOfNat w 0 = blank w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [bits_succ]; simp [ih,blank,List.replicate_succ]

def emit (k : K) (inc : Bool) := seq (sweep k buf false (!inc)) (sweep buf k inc false)

theorem emit_run {k : K} (hb : k ≠ buf) (ho : k ≠ out) {s : Store} (hs : s buf = [])
    {w v : ℕ} (h : s k = (bitsOfNat w v).reverse) (inc : Bool) :
    Runs (emit k inc) s
      (wr (wr s k (bitsOfNat w (v + if inc then 1 else 0)).reverse) out
        ((if inc then [] else bitsOfNat w v) ++ s out)) (w+1+(w+1)) := by
  have g := (sweep_run hb ho (by decide) false (!inc) s).seq
    (sweep_run (Ne.symm hb) (by decide) ho inc false _)
  convert g using 1
  · rfl
  · funext i
    by_cases h1 : i = out
    · subst i; cases inc <;> simp [wr, ho, h]
    by_cases h2 : i = k
    · subst i; simp [wr, ho, hb, hs, h, carry_off, carry_bits]
    by_cases h3 : i = buf
    · subst i; simp [wr, Ne.symm hb, hs]
    simp [wr,h1,h2,h3]
  · simp [wr, hs, carry_off, h, bits_len]

def tab {α : Type} (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | i+1 => f i ++ tab f i

abbrev Shape (A : Type) := ℕ → A → Store
def Good (s : Store) (n : ℕ) := Ready s n ∧ s buf = []
def Print {A : Type} (r : Shape A) (f : ℕ → A → W) :=
  ∃ (p : Block) (d : Polynomial ℕ), ∀ n a o, Good (r n a) n →
    Runs p (wr (r n a) out o) (wr (r n a) out (f n a ++ o)) (d.eval n)

variable {A : Type} {r : Shape A} {f g : ℕ → A → W}

theorem cat (h : Print r f) (i : Print r g) : Print r (fun n a => f n a ++ g n a) := by
  obtain ⟨p,d,hp⟩ := h
  obtain ⟨q,e,hq⟩ := i
  refine ⟨seq q p,e+d,fun n a o hs => ?_⟩
  simpa using (hq n a o hs).seq (hp n a _ hs)

theorem atom (w : Polynomial ℕ) (k : K) (hb : k ≠ buf) (ho : k ≠ out)
    {v : A → ℕ} (h : ∀ n a, r n a k = (bitsOfNat (w.eval n) (v a)).reverse) :
    Print r (fun n a => bitsOfNat (w.eval n) (v a)) := by
  refine ⟨emit k false,w+1+(w+1),fun n a o hs => ?_⟩
  have g := emit_run hb ho (s:=wr (r n a) out o) (by simp [wr,hs.2])
    (w:=w.eval n) (v:=v a) (by simp [wr,ho,h]) false
  simpa [wr, ← h, Function.update_comm (Ne.symm ho)] using g

def extend (r : Shape A) (k j : K) (w : Polynomial ℕ) : Shape (A × ℕ × W) :=
  fun n a => wr (wr (r n a.1) k (bitsOfNat (w.eval n) a.2.1).reverse) j a.2.2

def Free (k : K) := k ≠ src ∧ k ≠ aux ∧ k ≠ tmp ∧ k ≠ num ∧ k ≠ buf ∧ k ≠ out

set_option maxHeartbeats 1000000 in
theorem times (k j : K) (w m : Polynomial ℕ) (hk : Free k) (hj : Free j) (ne : k ≠ j)
    (he : ∀ n a, r n a k = [] ∧ r n a j = []) {F : ℕ → A → ℕ → W}
    (H : Print (extend r k j w) (fun n a => F n a.1 a.2.1)) :
    Print r (fun n a => tab (F n a) (m.eval n)) := by
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := hk
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := hj
  obtain ⟨p,d,hp⟩ := H
  obtain ⟨q,e,hq⟩ := generate w k false k1 k2 k3 k4
  obtain ⟨b,l,hb⟩ := generate m j false j1 j2 j3 j4
  refine ⟨seq (seq q b) (seq (loop j (seq p (emit k true))) (clear k)),
    e+l+(m*(1+(d+(w+1+(w+1))))+1+(w*2+1)), fun n a o hs => ?_⟩
  let st := fun (i : ℕ) (u : W) => wr (extend r k j w n (a,i,u)) out (tab (F n a) i ++ o)
  have hc : Runs (loop j (seq p (emit k true))) (st 0 (blank (m.eval n))) (st (m.eval n) [])
      (m.eval n * (1+(d.eval n+(w.eval n+1+(w.eval n+1))))+1) := by
    apply counted (f:=st)
    · simp [st,extend,wr,j6]
    · simp [st,extend,wr, Function.update_comm (Ne.symm j6)]
    intro i u
    have hg : Good (extend r k j w n (a,i,u)) n := by
      simpa [Good,Ready,extend,wr,Ne.symm k1,Ne.symm k2,Ne.symm k3,Ne.symm k4,Ne.symm k5,
        Ne.symm j1,Ne.symm j2,Ne.symm j3,Ne.symm j4,Ne.symm j5] using hs
    have hh := hp n (a,i,u) (tab (F n a) i ++ o) hg
    have g := hh.seq (emit_run k5 k6 (by simp [wr,hg.2])
      (w:=w.eval n) (v:=i) (by simp [extend,wr,k6,ne]) true)
    convert g using 1
    · funext y
      by_cases ho : y = out
      · subst y; simp [st,tab,wr]
      by_cases hy : y = k
      · subst y; simp [st,extend,wr,k6,ne]
      by_cases z : y = j <;> simp [st,extend,wr,ho,hy,z,j6,Ne.symm ne]
  obtain ⟨hk0,hj0⟩ := he n a
  have first := (hq n (wr (r n a) out o) (by simpa [Ready,wr] using hs.1)).seq
    (hb n _ (by simpa [Ready,wr,Ne.symm k1,Ne.symm k2,Ne.symm k3,Ne.symm k4] using hs.1))
  have init : Runs (seq q b) (wr (r n a) out o) (st 0 (blank (m.eval n))) (e.eval n+l.eval n) := by
    convert first using 1
    simp [st,extend,wr,tab,blank,bits_zero,k6,j6,Ne.symm ne,hk0,hj0,
      Function.update_comm k6, Function.update_comm j6]
  convert init.seq (hc.seq (clean k _)) using 1
  · funext y
    by_cases h : y = k
    · subst y; simp [wr, k6, hk0]
    by_cases h' : y = j
    · subst y; simp [st,extend,wr,j6,Ne.symm ne,hj0]
    by_cases h'' : y = out
    · subst y; simp [st,wr, Ne.symm k6]
    simp [st,extend,wr,h,h',h'']
  · simp [st,extend,wr,k6,ne,bits_len]


def single (k : K) (l : W) : Store := wr (fun _ => []) k l
def base : Shape Unit := fun n _ => single src (blank n)
-- 每一层列出三种门及所有线号对，整个模板重复 d 层。
def layer (d : ℕ) := tab (fun a => tab (fun b => tab (fun k => [(k,a,b)]) 3) d) d
def schedule (d : ℕ) := tab (fun _ => layer d) d
def wordsOf (w : ℕ) (l : List Gate) :=
  (l.map (fun g => bitsOfNat w g.1 ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2)).flatten

theorem words_tab (w : ℕ) (f : ℕ → List Gate) (d : ℕ) :
    wordsOf w (tab f d) = tab (fun i => wordsOf w (f i)) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [tab, wordsOf, List.map_append, List.flatten_append] at ih ⊢; rw [ih]

theorem tab_len {B : Type} {f : ℕ → List B} (d : ℕ) (h : ∀ i, (f i).length = a) :
    (tab f d).length = d*a := by
  induction d with
  | zero => simp [tab]
  | succ d ih => rw [tab, List.length_append, h, ih, Nat.succ_mul, add_comm]

theorem sched_len (d : ℕ) : (schedule d).length = d*(d*(d*3)) := by
  apply tab_len
  intro i; apply tab_len
  intro i; apply tab_len
  intro i; rfl

set_option maxHeartbeats 800000 in
theorem print_schedule (w d : Polynomial ℕ) :
    Print base (fun n _ => wordsOf (w.eval n) (schedule (d.eval n))) := by
  simp only [schedule, layer, words_tab]
  apply times kr reps w d (by unfold Free; decide) (by unfold Free; decide) (by decide)
    (by intros; simp [base,single,wr])
  apply times ka row w d (by unfold Free; decide) (by unfold Free; decide) (by decide)
    (by intros; simp [extend,base,single,wr])
  apply times kb col w d (by unfold Free; decide) (by unfold Free; decide) (by decide)
    (by intros; simp [extend,base,single,wr])
  conv => arg 2; ext n a; arg 2; rw [← eval_C (x := n) (a := (3 : ℕ))]
  apply times kind pool w (C 3) (by unfold Free; decide) (by unfold Free; decide) (by decide)
    (by intros; simp [extend,base,single,wr])
  simp [wordsOf]
  apply cat
  · apply atom w kind (by decide) (by decide)
    simp [extend,wr]
  apply cat
  · apply atom w ka (by decide) (by decide)
    simp [extend,wr]
  apply atom w kb (by decide) (by decide)
  simp [extend,wr]

def computer (p : Block) : FinTM2 where
  K := K
  k₀ := src
  k₁ := out
  Γ _ := Bool
  Λ := Option p.L
  ΛFin := by letI := p.fin; infer_instance
  main := some p.start
  σ := Reg
  initialState := zero
  m
    | none => .halt
    | some i => p.code some none i

theorem poly_of_runs {F : W → W} (p : Block) (d : Polynomial ℕ)
    (H : ∀ x, Runs p (single src x) (single out (F x)) (d.eval x.length)) :
    PolyTime F := by
  have hh : ∀ x : W, Nonempty (TM2OutputsInTime (computer p) x (some (F x))
      ((d+1).eval x.length)) := by
    intro x
    have a := H x (X:=Option p.L) (computer p).m some none (fun _ => rfl)
    have b : Goes (X:=Option p.L) (computer p).m ⟨some none, zero, single out (F x)⟩
        ⟨none,zero,single out (F x)⟩ 1 := Goes.one rfl
    rw [eval_add,eval_one]
    have ini : initList (computer p) x =
        (⟨some (some p.start),zero,single src x⟩ : Cfg (Option p.L)) := by
      unfold initList; congr 1; funext k; change K at k; cases k <;> rfl
    have fin : haltList (computer p) (F x) =
        (⟨none,zero,single out (F x)⟩ : Cfg (Option p.L)) := by
      unfold haltList; congr 1; funext k; change K at k; cases k <;> rfl
    unfold TM2OutputsInTime
    erw [Option.map_some, ini, fin]
    exact a.thenGo b
  let c : TM2ComputableInPolyTime (id : W → W) (id : W → W) F :=
    { tm := computer p
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := d+1
      outputsFun := fun x => by
        change TM2OutputsInTime (computer p) (x.map id) (some ((F x).map id)) ((d+1).eval x.length)
        erw [List.map_id, List.map_id]
        exact Classical.choice (hh x) }
  exact ⟨c, fun _ => inferInstanceAs (Finite Bool)⟩

def beginPrint := seq (loop src (cons aux false)) (loop aux (cons src false))
theorem begin_run (x : W) : Runs beginPrint (single src x) (wr (base x.length ()) out [])
    (x.length*2+1+(x.length*2+1)) := by
  convert (move (k:=src) (j:=aux) (by decide) false (single src x)).seq
    (move (k:=aux) (j:=src) (by decide) false _) using 1
  · rfl
  · funext k; cases k <;> simp [base,single,wr,blank]
  · simp [single,wr]

theorem print_poly (w d : Polynomial ℕ) :
    PolyTime (fun x => encodeGates (w.eval x.length) (schedule (d.eval x.length))) := by
  obtain ⟨p,t,hp⟩ := print_schedule w d
  obtain ⟨q,v,hq⟩ := generate (d*(d*(d*C 3))) out true (by decide) (by decide) (by decide) (by decide)
  apply poly_of_runs (seq (seq (seq (seq beginPrint p) (cons out false)) q) (clear src))
    (X*2+1+(X*2+1)+t+1+v+(X*2+1))
  intro x
  have h := (begin_run x).seq (hp x.length () [] (by simp [Good,Ready,base,single,wr]))
  have g := (h.seq (put out false _)).seq
    (hq x.length _ (by simp [Ready,wr,base,single]))
  convert g.seq (clean src _) using 1
  · funext i; cases i <;> simp [wr,base,single,encodeGates,sched_len,wordsOf]
  · simp [wr,base,single,blank]
end Printer
open Printer


abbrev V (m : ℕ) := Fin m → Bool
abbrev Op (m : ℕ) := QState m → QState m
variable {m n c d e w : ℕ} {F G : Op m}

theorem run_append (l r : List Gate) (ψ : QState m) :
    runGates m (l ++ r) ψ = runGates m r (runGates m l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨k,a,b⟩ := g
    simp only [List.cons_append,runGates]
    split_ifs <;> apply ih

def Small (m : ℕ) (g : Gate) := g.1 < 3 ∧ g.2.1 < m ∧ g.2.2 < m

def Realizes (c : ℕ) (F : Op m) := ∃ l : List Gate,
    l.length ≤ c ∧ (∀ g ∈ l, Small m g) ∧ runGates m l = F

theorem rid (m : ℕ) : Realizes 0 (id : Op m) := ⟨[],le_rfl,by simp,rfl⟩

theorem Realizes.seq (h : Realizes c F) (g : Realizes d G) : Realizes (c+d) (G ∘ F) := by
  obtain ⟨l,hl,sl,rfl⟩ := h
  obtain ⟨r,hr,sr,rfl⟩ := g
  exact ⟨l++r, by simpa using Nat.add_le_add hl hr,
    fun x hx => (List.mem_append.mp hx).elim (sl x) (sr x), funext (run_append l r)⟩

theorem Realizes.bound (h : Realizes c F) (le : c ≤ d) : Realizes d F := by
  obtain ⟨l,hl,hs,hf⟩ := h
  exact ⟨l,hl.trans le,hs,hf⟩

theorem Realizes.iter (h : Realizes c F) (r : ℕ) : Realizes (r*c) (F^[r]) := by
  induction r with
  | zero => simpa using rid m
  | succ r ih =>
    rw [Nat.succ_mul,Function.iterate_succ']
    exact ih.seq h

theorem rh (a : Fin m) : Realizes 1 (applyH a) :=
  ⟨[(0,a.val,a.val)],le_rfl,by simp [Small],by simp [runGates]⟩
theorem rt (a : Fin m) : Realizes 1 (applyT a) :=
  ⟨[(2,a.val,a.val)],le_rfl,by simp [Small],by simp [runGates]⟩
theorem rc (a b : Fin m) : Realizes 1 (applyCNOT a b) :=
  ⟨[(1,a.val,b.val)],le_rfl,by simp [Small],by simp [runGates]⟩

def Fits (w : ℕ) (l : List Gate) (F : Op m) :=
  ∃ r, r.length = l.length ∧ wordsOf w r = wordsOf w l ∧ runGates m r = F

theorem Fits.seq {l r : List Gate} (h : Fits w l F) (g : Fits w r G) :
    Fits w (l++r) (G ∘ F) := by
  obtain ⟨a,ha,sa,rfl⟩ := h
  obtain ⟨b,hb,sb,rfl⟩ := g
  refine ⟨a++b,by simp [ha,hb],?_,funext (run_append a b)⟩
  simp only [wordsOf,List.map_append,List.flatten_append] at sa sb ⊢
  rw [sa,sb]

/- 门类型只编码低 w 位。加上 3 * 2^w 后，编码不变，但 runGates 会跳过该门。
   因此可逐层选取一个需要的门，未用的整层也可以全部关闭。 -/
theorem dormant (w m : ℕ) (l : List Gate) : Fits w l (id : Op m) := by
  induction l with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons g l ih =>
    obtain ⟨k,a,b⟩ := g
    let j := k + 3 * 2^w
    have hj : 2 < j := by have : 0 < 2^w := by positivity
                          unfold j; omega
    have h : bitsOfNat w j = bitsOfNat w k := by
      apply List.map_congr_left
      intro i hi
      have e : j % 2^w = k % 2^w := Nat.add_mul_mod_self_right _ _ _
      have h := congrArg (fun z : ℕ => z.testBit i) e
      simpa [Nat.testBit_mod_two_pow, List.mem_range.mp hi] using h
    have ha : Fits w [(k,a,b)] (id : Op m) := by
      refine ⟨[(j,a,b)],rfl,by simp [wordsOf,h],?_⟩
      funext ψ
      simp only [runGates,id_eq]
      split_ifs <;> first | rfl | omega
    exact ha.seq ih

theorem in_tab {A : Type} {f : ℕ → List A} {x : A} {i d : ℕ} (hi : i < d)
    (hx : x ∈ f i) : x ∈ tab f d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [tab,List.mem_append]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact Or.inl hx
    · exact Or.inr (ih h)

theorem fits_layer {g : Gate} (hd : m ≤ d) (hg : Small m g) (w : ℕ) :
    Fits w (layer d) (runGates m [g]) := by
  have hm : g ∈ layer d := in_tab (hg.2.1.trans_le hd)
    (in_tab (hg.2.2.trans_le hd) (in_tab hg.1 (by simp)))
  obtain ⟨u,v,h⟩ := List.append_of_mem hm
  rw [h]
  have ha : Fits w [g] (runGates m [g]) := ⟨_,rfl,rfl,rfl⟩
  exact (dormant w m u).seq (ha.seq (dormant w m v))

theorem compile_list (hd : m ≤ d) (w : ℕ) (l : List Gate) (hl : l.length ≤ n)
    (hs : ∀ g ∈ l, Small m g) :
    Fits w (tab (fun _ => layer d) n) (runGates m l) := by
  induction n generalizing l with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    subst l; exact dormant _ _ _
  | succ n ih =>
    cases l with
    | nil => exact dormant _ _ _
    | cons g l =>
      rw [tab,show runGates m (g::l) = runGates m l ∘ runGates m [g] from
        funext (run_append [g] l)]
      exact (fits_layer hd (hs _ (by simp)) _).seq
        (ih l (by simpa using hl) (fun a ha => hs a (by simp [ha])))

theorem uniform (D : Polynomial ℕ) (M : ℕ → ℕ) (T : ∀ n, Op (M n))
    (hm : ∀ n, M n ≤ D.eval n) (ht : ∀ n, Realizes (D.eval n) (T n)) :
    ∃ f : W → W, ∃ l : ℕ → List Gate, ∃ p : Polynomial ℕ, PolyTime f ∧
      (∀ n, f (List.replicate n true) = encodeGates (p.eval n+1) (l n)) ∧
      (∀ n, M n ≤ p.eval n+1 ∧ (l n).length ≤ p.eval n+1) ∧
      ∀ n, runGates (M n) (l n) = T n := by
  let p := D + D*(D*(D*C 3))
  have h : ∀ n, Fits ((p+1).eval n) (schedule (D.eval n)) (T n) := by
    intro n
    obtain ⟨l,hl,hs,hf⟩ := ht n
    rw [← hf]; exact compile_list (hm n) _ _ hl hs
  unfold Fits at h
  choose l hl hs ht' using h
  refine ⟨_,l,p,print_poly (p+1) D,?_,?_,ht'⟩
  · intro n
    have he := hs n
    simp only [eval_add,eval_one] at he
    simp only [List.length_replicate,eval_add,eval_one,encodeGates, hl]
    exact congrArg (_ ++ ·) he.symm
  · intro n
    have := hm n
    rw [hl,sched_len]
    simp [p]; omega


open scoped ComplexConjugate
abbrev R := (Real.sqrt 2 : ℂ)
def zeta := Complex.exp (Complex.I * Real.pi / 4)
theorem R2 : R^2 = 2 := by
  unfold R
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num
theorem R0 : R ≠ 0 := by
  have := R2
  intro h
  rw [h] at this
  norm_num at this

theorem z4 : zeta^4 = -1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul, show (↑(4:ℕ) : ℂ) * (Complex.I * ↑Real.pi / 4) =
    ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

theorem z8 : zeta^8 = 1 := by rw [show 8=4*2 by rfl, pow_mul,z4]; norm_num

theorem zconj : conj zeta = zeta^7 := by
  have e : zeta * conj zeta = 1 := by
    unfold zeta
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp [map_div₀,show conj (4:ℂ) = 4 by exact map_ofNat _ _]
    ring_nf
    exact Complex.exp_zero
  calc
    _ = zeta^8 * conj zeta := by rw [z8,one_mul]
    _ = zeta^7 := by rw [pow_succ,mul_assoc,e,mul_one]

theorem zsum : zeta + zeta^7 = R := by
  rw [← zconj]
  have hz : zeta = ↑(Real.cos (Real.pi/4)) + ↑(Real.sin (Real.pi/4)) * Complex.I := by
    rw [← Complex.exp_ofReal_mul_I]
    unfold zeta
    push_cast
    ring_nf
  rw [hz,Real.cos_pi_div_four,Real.sin_pi_div_four]
  simp [show conj (2:ℂ) = 2 by exact map_ofNat _ _]
  unfold R
  ring

def phase (a : Fin m) (n : ℕ) : Op m :=
  fun ψ v => if v a then zeta^n * ψ v else ψ v

theorem rPhase (a : Fin m) (n : ℕ) : Realizes n (phase a n) := by
  induction n with
  | zero =>
    rw [show phase a 0 = id by funext ψ v; simp [phase]]
    exact rid _
  | succ n ih =>
    have eq : phase a (n+1) = applyT a ∘ phase a n := by
      funext ψ v
      simp only [Function.comp_apply, phase, applyT, zeta, pow_succ]
      split <;> ring
    rw [eq]
    exact ih.seq (rt a)

def swapB (a : Fin m) (v : V m) := Function.update v a (!(v a))
def negBit (a : Fin m) : Op m := fun ψ v => ψ (swapB a v)
def proj (a : Fin m) (b : Bool) : Op m := fun ψ v => if v a = b then ψ v else 0
def twice (a : Fin m) (b : Bool) : Op m := fun ψ v => if v a = b then 2 * ψ v else 0

theorem sdiv (x : ℂ) : x / R = x * R / 2 := by
  field_simp [R0]
  linear_combination -x * R2

theorem rNeg (a : Fin m) : Realizes 6 (negBit a) := by
  have eq : negBit a = applyH a ∘ phase a 4 ∘ applyH a := by
    funext ψ v
    cases h : v a <;> simp [negBit, swapB, applyH, phase, h, z4, sdiv] <;>
      ring_nf <;> rw [R2] <;> ring
  rw [eq]
  exact (rh a).seq ((rPhase a 4).seq (rh a))

/- 同一根线上执行受控非门把 (u,v) 映到 (u,u)，再施加 H 得到 (√2 u,0)。
   rProj 在两个这样的操作之间插入振幅为 1/2 的电路，恰好消去缩放。 -/
def rootProj (a : Fin m) : Op m := fun ψ v => if v a then 0 else R * ψ v

theorem upd_same {v : V m} {a : Fin m} {b : Bool} (h : v a = b) : Function.update v a b = v := by
  rw [← h]; simp

theorem rRoot (a : Fin m) : Realizes 2 (rootProj a) := by
  have eq : rootProj a = applyH a ∘ applyCNOT a a := by
    funext ψ v
    cases h : v a <;> simp [rootProj, applyH, applyCNOT, h, sdiv, upd_same h]
    ring
  rw [eq]
  exact (rc a a).seq (rh a)

theorem rProj (a : Fin m) : Realizes 15 (proj a false) := by
  have eq : proj a false = rootProj a ∘ applyH a ∘ phase a 7 ∘ applyH a ∘
      phase a 1 ∘ applyH a ∘ rootProj a := by
    funext ψ v
    cases h : v a with
    | true => simp [proj, rootProj, h]
    | false =>
      simp [proj, rootProj, h, applyH, phase]
      rw [upd_same h]
      field_simp [R0]
      ring_nf
      rw [z8]
      ring_nf
      linear_combination -(ψ v) * zsum
  rw [eq]
  exact (rRoot a).seq ((rh a).seq ((rPhase a 1).seq ((rh a).seq
    ((rPhase a 7).seq ((rh a).seq (rRoot a))))))

theorem rTwice (a : Fin m) : Realizes 16 (twice a true) := by
  have eq : twice a true = negBit a ∘ rootProj a ∘ rootProj a ∘ negBit a := by
    funext ψ v
    cases h : v a <;> simp [twice,negBit,rootProj,swapB,h,upd_same h]
    ring_nf
    rw [R2]
  rw [eq]
  exact (rNeg a).seq ((rRoot a).seq ((rRoot a).seq (rNeg a)))


def pair (x y : QState m) := ∑ v, conj (x v) * y v
def mass (x : QState m) := ∑ v, Complex.normSq (x v)
def Adj (F G : Op m) := ∀ x y, pair (F x) y = pair x (G y)
def Hom (F : Op m) := ∀ (c : ℂ) x, F (fun v => c*x v) = fun v => c * F x v

theorem reindex {α : Type} [Fintype α] (f : α → α) (h : Function.Involutive f) (g : α → ℂ) :
    ∑ i, g (f i) = ∑ i, g i := Equiv.sum_comp (⟨f,f,h,h⟩ : α ≃ α) g

theorem paired (a : Fin m) {f g : V m → ℂ}
    (h : ∀ v, f (Function.update v a false) + f (Function.update v a true) =
        g (Function.update v a false) + g (Function.update v a true)) :
    ∑ v, f v = ∑ v, g v := by
  have inv : Function.Involutive (swapB a) := by
    intro v; simp [swapB]
  have e : ∑ v, (f v + f (swapB a v)) = ∑ v, (g v + g (swapB a v)) := by
    apply Finset.sum_congr rfl
    intro v _
    have hh := h v
    cases he : v a <;> rw [upd_same he] at hh <;> simp [swapB, he] <;>
      first | exact hh | rwa [add_comm,add_comm (g v)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, reindex _ inv f, reindex _ inv g] at e
  linear_combination (norm := ring) (1/2:ℂ) * e

theorem adjH (a : Fin m) : Adj (applyH a) (applyH a) := by
  intro x y
  apply paired a
  intro v
  simp [applyH,map_div₀]
  ring

def cnotV (a b : Fin m) (v : V m) := Function.update v b (xor (v b) (v a))

theorem adjC {a b : Fin m} (h : a ≠ b) : Adj (applyCNOT a b) (applyCNOT a b) := by
  have inv : Function.Involutive (cnotV a b) := by
    intro v; simp [cnotV,h]
  intro x y
  change ∑ v, conj (x (cnotV a b v)) * y v = ∑ v, conj (x v) * y (cnotV a b v)
  rw [← reindex _ inv (fun v => conj (x v) * y (cnotV a b v))]
  simp [inv _]

def backC (a : Fin m) : Op m :=
  fun ψ v => if v a then 0 else ψ v + ψ (Function.update v a true)

theorem adjSame (a : Fin m) : Adj (applyCNOT a a) (backC a) := by
  intro x y
  apply paired a
  intro v
  simp [applyCNOT,backC]
  ring

theorem adjT (a : Fin m) : Adj (applyT a) (phase a 7) := by
  intro x y
  apply Finset.sum_congr rfl
  intro v _
  change conj (if v a then zeta * x v else x v) * y v = _
  cases h : v a <;> simp [phase,h,zconj]
  ring

def slice (x : QState (m+m)) (t : V m) : QState m := fun v => x (Fin.append v t)
def Lifts (n : ℕ) (F : Op m) :=
  ∃ G : Op (m+m), Realizes n G ∧ ∀ x t, slice (G x) t = F (slice x t)

theorem Lifts.seq (h : Lifts c F) (g : Lifts d G) : Lifts (c+d) (G ∘ F) := by
  obtain ⟨A,ha,ea⟩ := h
  obtain ⟨B,hb,eb⟩ := g
  exact ⟨B ∘ A,ha.seq hb,by intros; simp [ea,eb]⟩

theorem Lifts.bound (h : Lifts c F) (e : c ≤ d) : Lifts d F := by
  obtain ⟨A,ha,ea⟩ := h
  exact ⟨A,ha.bound e,ea⟩

theorem upL (v t : V m) (a : Fin m) (b : Bool) :
    Function.update (Fin.append v t) (a.castAdd m) b = Fin.append (Function.update v a b) t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases h : j = a
    · subst j; simp
    · have he : j.castAdd m ≠ a.castAdd m := by simpa using h
      simp [h,he]
  · have he : j.natAdd m ≠ a.castAdd m := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne he, Fin.append_right, Fin.append_right]

theorem liftH (a : Fin m) : Lifts 1 (applyH a) := by
  refine ⟨_,rh (a.castAdd m),?_⟩
  intro x t; funext v; simp [slice,applyH,upL]
theorem liftT (a : Fin m) : Lifts 1 (applyT a) := by
  refine ⟨_,rt (a.castAdd m),?_⟩
  intro x t; funext v; simp [slice,applyT]
theorem liftC (a b : Fin m) : Lifts 1 (applyCNOT a b) := by
  refine ⟨_,rc (a.castAdd m) (b.castAdd m),?_⟩
  intro x t; funext v; simp [slice,applyCNOT,upL]

theorem liftBack (a : Fin m) : Lifts 3 (backC a) := by
  have eq : backC a = applyH a ∘ applyCNOT a a ∘ applyH a := by
    funext ψ v
    cases h : v a <;> simp [backC, applyH, applyCNOT,h,sdiv,upd_same h]
  rw [eq]
  exact (liftH a).seq ((liftC a a).seq (liftH a))


def Built (c : ℕ) (F : Op m) := Lifts c F ∧ ∃ G, Lifts c G ∧ Adj F G

theorem builtId (m c : ℕ) : Built c (id : Op m) := by
  have h : Lifts c (id : Op m) := ⟨id,(rid _).bound (Nat.zero_le _),fun _ _ => rfl⟩
  exact ⟨h,id,h,fun _ _ => rfl⟩

theorem Built.seq (h : Built c F) (g : Built d G) : Built (c+d) (G ∘ F) := by
  obtain ⟨ha,A,ha',ea⟩ := h
  obtain ⟨hb,B,hb',eb⟩ := g
  refine ⟨ha.seq hb,A ∘ B,by rw [add_comm]; exact hb'.seq ha',?_⟩
  intro x y; rw [Function.comp_apply,eb,ea]; rfl

theorem gateBuilt (m : ℕ) (g : Gate) : Built 7 (runGates m [g]) := by
  rcases g with ⟨k,a,b⟩
  by_cases ha : a < m
  · let i : Fin m := ⟨a,ha⟩
    have hH : Built 7 (applyH i) :=
      ⟨(liftH i).bound (by decide),_,(liftH i).bound (by decide),adjH i⟩
    have hT : Built 7 (applyT i) :=
      ⟨(liftT i).bound (by decide),phase i 7,
        ⟨_,rPhase (i.castAdd m) 7,by intros; funext v; simp [slice,phase]⟩,adjT i⟩
    have hC (j : Fin m) : Built 7 (applyCNOT i j) := by
      refine ⟨(liftC i j).bound (by decide),?_⟩
      by_cases h : i = j
      · subst j; exact ⟨_,(liftBack i).bound (by decide),adjSame i⟩
      exact ⟨_,(liftC i j).bound (by decide),adjC h⟩
    rw [show runGates m [(k,a,b)] =
          if k=0 then applyH i else if k=1 then
            (if hb : b < m then applyCNOT i ⟨b,hb⟩ else id)
          else if k=2 then applyT i else id by
            funext ψ; simp [runGates,ha,i]; split_ifs <;> rfl]
    split_ifs <;> first | exact hH | exact hT | apply hC | apply builtId
  rw [show runGates m [(k,a,b)] = id by funext ψ; simp [runGates,ha]]
  exact builtId _ _

theorem built (m : ℕ) (l : List Gate) : Built (l.length*7) (runGates m l) := by
  induction l with
  | nil => exact builtId m _
  | cons g l ih =>
    rw [show runGates m (g::l) = runGates m l ∘ runGates m [g] from
      funext (run_append [g] l),List.length_cons,Nat.succ_mul,add_comm]
    exact (gateBuilt m g).seq ih

def ket (v : V m) : QState m := fun u => if u=v then 1 else 0

theorem pair_ket (v : V m) (x : QState m) : pair (ket v) x = x v := by
  simp [pair,ket]

theorem flip_pair (x y : QState m) : conj (pair x y) = pair y x := by
  simp [pair, map_sum, mul_comm]

theorem Adj.rev (h : Adj F G) : Adj G F := by
  intro x y
  rw [← flip_pair,← h,flip_pair]

theorem Adj.hom (h : Adj F G) : Hom F := by
  intro a x
  funext v
  rw [← pair_ket v (F (fun i => a*x i)),← h.rev,← pair_ket v (F x),← h.rev]
  simp only [pair,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem Hom.zero (h : Hom F) : F 0 = 0 := by
  simpa using! h 0 0

theorem mass_scale (a : ℂ) (x : QState m) :
    mass (fun v => a * x v) = Complex.normSq a * mass x := by
  simp [mass, map_mul, Finset.mul_sum]

theorem mass_ket (v : V m) : mass (ket v) = 1 := by simp [mass,ket]

theorem mass_nn (x : QState m) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem pair_self (x : QState m) : pair x x = ↑(mass x) := by
  simp [mass,pair,Complex.normSq_eq_conj_mul_self]

theorem cs (x y : QState m) : ‖pair x y‖ ^ 2 ≤ mass x * mass y := by
  have h : ‖pair x y‖ ≤ ∑ v, ‖x v‖ * ‖y v‖ := by
    unfold pair
    apply (norm_sum_le _ _).trans
    simp
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [Complex.sq_norm, mass] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => ‖x v‖) (fun v => ‖y v‖)


section Amplification
variable {p : V m → Prop} {x y : QState m} {a : Fin m}

def Legal (p : V m → Prop) (x : QState m) := ∀ v, ¬ p v → x v = 0
open scoped Classical in
def cut (p : V m → Prop) : Op m := fun x v => if p v then x v else 0
def see (a : Fin m) (F : Op m) := proj a true ∘ F

/- 设 P 是合法输入投影，Q 是接受投影，G 是 F 的伴随。一次迭代为 2 P G Q F。
   在合法输入上用两次 Cauchy–Schwarz 即可控制迭代，无需对 F 作酉性假设。 -/
def pulse (p : V m → Prop) (a : Fin m) (F G : Op m) : Op m :=
  cut p ∘ G ∘ twice a true ∘ F

theorem legal_cut (p : V m → Prop) (x : QState m) : Legal p (cut p x) := by
  intro v h; simp [cut,h]

theorem Legal.drop (h : Legal p x) (y : QState m) : pair x (cut p y) = pair x y := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases he : p v
  · simp [cut, he]
  · simp [h v he]

theorem Adj.seq {U T : Op m} (hf : Adj F G) (hu : Adj U T) : Adj (U ∘ F) (G ∘ T) := by
  intro x y; simp only [Function.comp_apply,hu _ _,hf _ _]

theorem Adj.iter (h : Adj F G) (n : ℕ) : Adj (F^[n]) (G^[n]) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    rw [Function.iterate_succ' F, Function.iterate_succ G]
    exact ih.seq h

theorem adjCut (p : V m → Prop) : Adj (cut p) (cut p) := by
  intro x y; apply Finset.sum_congr rfl; intro v _
  by_cases h : p v <;> simp [cut,h]

theorem adjSee (a : Fin m) : Adj (proj a true) (proj a true) := by
  intro x y; apply Finset.sum_congr rfl; intro v _
  cases h : v a <;> simp [proj,h]

theorem adjTwice (a : Fin m) : Adj (twice a true) (twice a true) := by
  intro x y; apply Finset.sum_congr rfl; intro v _
  cases h : v a <;> simp [twice,h,show conj (2:ℂ) = 2 by exact map_ofNat _ _]
  ring

theorem adjPulse (h : Adj F G) (p : V m → Prop) (a : Fin m) :
    Adj (pulse p a F G) (G ∘ twice a true ∘ F ∘ cut p) :=
  h.seq ((adjTwice a).seq (h.rev.seq (adjCut p)))

theorem pulse_pair (h : Adj F G) (hy : Legal p y) (a : Fin m) (x : QState m) :
    pair y (pulse p a F G x) = 2 * pair (see a F y) (see a F x) := by
  simp only [pulse,Function.comp_apply,hy.drop,← h _ _]
  unfold pair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases he : v a <;> simp [see,proj,twice,he]
  ring

theorem norm_mass (x : QState m) : ‖pair x x‖ = mass x := by
  rw [pair_self,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (mass_nn x)]

theorem pulse_bounds (h : Adj F G) (hx : Legal p x) (a : Fin m) :
    let y := pulse p a F G x
    4 * mass (see a F x)^2 ≤ mass x * mass y ∧
    mass y ^ 2 ≤ 4 * mass (see a F y) * mass (see a F x) := by
  let y := pulse p a F G x
  have hy : Legal p y := legal_cut _ _
  have l := cs x y
  have ex : pair x y = _ := pulse_pair h hx a x
  rw [ex,norm_mul,norm_mass,show ‖(2:ℂ)‖ = 2 by norm_num] at l
  have r := cs (see a F y) (see a F x)
  have ey : pair y y = _ := pulse_pair h hy a x
  have ee := congrArg norm ey
  rw [norm_mass,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ee
  constructor
  · change _ ≤ mass x * mass y
    nlinarith only [l]
  · change mass y ^ 2 ≤ 4 * mass (see a F y) * mass (see a F x)
    rw [ee]
    nlinarith only [r]

theorem grow_num {b t u v : ℝ} (hb : 0 < b) (_ht : 0 ≤ t) (hu : 0 ≤ u)
    (hr : 2*t ≤ 3*b) (h1 : 4*b^2 ≤ t*u) (h2 : u^2 ≤ 4*v*b) :
    2*u ≤ 3*v ∧ (3/2)*b ≤ v := by
  have e : 8*b ≤ 3*u := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [h1,mul_le_mul_of_nonneg_right hr hu]
  have g : 2*u ≤ 3*v := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [h2,mul_le_mul_of_nonneg_right e hu]
  exact ⟨g,by linarith⟩

theorem grow (h : Adj F G) (hx : Legal p x) (hm : mass x = 1)
    (hb : 2/3 ≤ mass (see a F x)) (r : ℕ) :
    (3/2:ℝ)^r * (2/3) ≤ mass (see a F ((pulse p a F G)^[r] x)) := by
  suffices ∀ i, let y := (pulse p a F G)^[i] x
      Legal p y ∧ 2*mass y ≤ 3*mass (see a F y) ∧
      (3/2:ℝ)^i * (2/3) ≤ mass (see a F y) from (this r).2.2
  intro i
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨hx,by linarith,hb⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl,hr,hi⟩ := ih
    obtain ⟨g1,g2⟩ := pulse_bounds h hl a
    obtain ⟨e,f⟩ := grow_num (lt_of_lt_of_le (by positivity) hi)
      (mass_nn _) (mass_nn _) hr g1 g2
    refine ⟨legal_cut _ _,e,?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 3/2)).trans f

theorem normed_bound {B D : Op m} (h : Adj B D) (hx : Legal p x)
    (hs : ∀ y, Legal p y → mass y = 1 → mass (B y) ≤ 1/3) :
    3 * mass (B x) ≤ mass x := by
  by_cases hz : mass x = 0
  · have he : x = 0 := by
      funext v
      have hv := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => Complex.normSq_nonneg (x v))).mp hz v (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.mp hv
    rw [he,h.hom.zero]
    simp [mass]
  have hm := lt_of_le_of_ne (mass_nn x) (Ne.symm hz)
  let c : ℂ := (↑(Real.sqrt (mass x)) : ℂ)⁻¹
  have hc : Complex.normSq c = (mass x)⁻¹ := by
    simp [c, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hm.le]
  have e := hs (fun v => c*x v) (by intro v hv; simp [hx v hv])
    (by rw [mass_scale,hc,inv_mul_cancel₀ hz])
  rw [h.hom c, mass_scale,hc,inv_mul_le_iff₀ hm] at e
  linarith

theorem shrink (h : Adj F G) (hx : Legal p x) (hm : mass x = 1)
    (hs : ∀ y, Legal p y → mass y = 1 → mass (see a F y) ≤ 1/3) (r : ℕ) :
    mass (see a F ((pulse p a F G)^[r] x)) ≤ 1/3 := by
  have bnd {y : QState m} (hy : Legal p y) : 3*mass (see a F y) ≤ mass y := normed_bound (h.seq (adjSee a)) hy hs
  have small (i : ℕ) : let y := (pulse p a F G)^[i] x
      Legal p y ∧ mass y ≤ 1 := by
    induction i with
    | zero => exact ⟨hx,hm.le⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hl,hi⟩ := ih
      have hy : Legal p (pulse p a F G ((pulse p a F G)^[i] x)) := legal_cut _ _
      refine ⟨hy,?_⟩
      have g := (pulse_bounds h hl a).2
      have l := bnd hl
      have u := bnd hy
      have li : 3*mass (see a F ((pulse p a F G)^[i] x)) ≤ 1 := l.trans hi
      have e := mul_le_mul u li (mul_nonneg (by norm_num) (mass_nn _)) (mass_nn _)
      nlinarith only [g,e]
  have l := bnd (small r).1
  linarith [(small r).2]


-- 总接受值放大到 2^m 倍阈值后，至少有一列对应的合法基态达到阈值。
theorem extract_column {B D : Op m} (h : Adj B D) (hx : Legal p x) (hm : mass x = 1)
    (hl : (2:ℝ)^m * (2/3) ≤ mass (B x)) :
    ∃ v, p v ∧ 2/3 ≤ mass (B (ket v)) := by
  classical
  by_contra! he
  have pos : 0 < mass (B x) := lt_of_lt_of_le (by positivity) hl
  let z := cut p (D (B x))
  have eu (v : V m) : Complex.normSq (z v) < (2/3) * mass (B x) := by
    by_cases hv : p v
    · have hv' : z v = pair (B (ket v)) (B x) := by rw [h,pair_ket]; simp [z,cut,hv]
      rw [hv',Complex.normSq_eq_norm_sq]
      exact (cs _ _).trans_lt (mul_lt_mul_of_pos_right (he v hv) pos)
    · simp [z,cut,hv]; positivity
  have hz : mass z < (2:ℝ)^m * ((2/3)*mass (B x)) := by
    apply (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => eu v)).trans_le
    simp [V]
  have gt := cs x z
  have ez : pair x z = pair (B x) (B x) := by rw [h x (B x)]; exact hx.drop _
  rw [ez,norm_mass,hm,one_mul] at gt
  nlinarith only [gt,hz,mul_le_mul_of_nonneg_right hl pos.le]

theorem amplified (h : Adj F G) (hx : Legal p x) (hm : mass x = 1)
    (hb : 2/3 ≤ mass (see a F x)) :
    ∃ v, p v ∧ 2/3 ≤ mass (see a F ((pulse p a F G)^[2*m] (ket v))) := by
  apply extract_column (((adjPulse h p a).iter (2*m)).seq (h.seq (adjSee a))) hx hm
  apply le_trans _ (grow h hx hm hb (2*m))
  rw [pow_mul]
  gcongr
  norm_num


end Amplification

def prob (x : QState m) := ∑ v : V m, if h : 0 < m then
  (if v ⟨0,h⟩ then Complex.normSq (x v) else 0) else 0

theorem prob_eq (x : QState m) (hm : 0 < m) :
    prob x = mass (proj ⟨0,hm⟩ true x) := by
  apply Finset.sum_congr rfl
  intro v _
  cases h : v ⟨0,hm⟩ <;> simp [hm,proj,h]

theorem prob_empty (x : QState 0) : prob x = 0 := by simp [prob]

theorem sum_pair {α : Type} [AddCommMonoid α] (f : V (m+m) → α) :
    ∑ v, f v = ∑ t : V m, ∑ u : V m, f (Fin.append u t) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv m m) f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem mass_split (x : QState (m+m)) : mass x = ∑ t : V m, mass (slice x t) :=
  sum_pair _

theorem prob_split (x : QState (m+m)) (hm : 0 < m) :
    prob x = ∑ t : V m, mass (proj ⟨0,hm⟩ true (slice x t)) := by
  rw [prob_eq _ (by omega),mass_split]
  apply Finset.sum_congr rfl
  intro t _
  have he : (⟨0,by omega⟩ : Fin (m+m)) = Fin.castAdd m (⟨0,hm⟩ : Fin m) := rfl
  simp only [he]
  congr 1
  funext v
  simp only [proj,slice,Fin.append_left]

theorem upR (v t : V m) (a : Fin m) (b : Bool) :
    Function.update (Fin.append v t) (Fin.natAdd m a) b = Fin.append v (Function.update t a b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : j.castAdd m ≠ Fin.natAdd m a := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    rw [Function.update_of_ne h,Fin.append_left,Fin.append_left]
  · by_cases h : j = a
    · subst j; rw [Function.update_self,Fin.append_right,Function.update_self]
    have he : Fin.natAdd m j ≠ Fin.natAdd m a := by
      intro e; apply h; exact Fin.ext (by have := congrArg Fin.val e; simp_all)
    rw [Function.update_of_ne he,Fin.append_right,Fin.append_right,Function.update_of_ne h]

def toggle (s : Finset (Fin m)) (v t : V m) : V m :=
  fun i => if i ∈ s then xor (t i) (v i) else t i

def tag (s : Finset (Fin m)) (v : V m) : V m := fun i => if i ∈ s then v i else false

theorem toggle_zero (s : Finset (Fin m)) (v t : V m) :
    toggle s v t = (fun _ => false) ↔ t = tag s v := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> cases hv : v i <;> cases ht : t i <;> simp [toggle,tag,hi,hv,ht]

def Copies (s : Finset (Fin m)) (C : Op (m+m)) :=
  ∀ x v t, C x (Fin.append v t) = x (Fin.append v (toggle s v t))

theorem copier (s : Finset (Fin m)) :
    ∃ C, Realizes s.card C ∧ Copies s C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id,rid _,?_⟩
    intro x v t
    rw [show toggle ∅ v t = t by funext i; simp [toggle]]; rfl
  | @insert a s ha ih =>
    obtain ⟨C,hc,he⟩ := ih
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨_,hc.seq (rc (a.castAdd m) (Fin.natAdd m a)),?_⟩
    intro x v t
    simp only [Function.comp_apply,applyCNOT,Fin.append_right,Fin.append_left,upR,he _ _ _]
    have eq : toggle s v (Function.update t a (xor (t a) (v a))) = toggle (insert a s) v t := by
      funext i
      by_cases e : i = a
      · subst i; simp [toggle,ha]
      simp [toggle,e]
    rw [eq]

def matchesTag (s : Finset (Fin m)) (t v : V m) := ∀ i ∈ s, v i = t i

def checkBit (a : Fin m) :=
  applyCNOT (Fin.natAdd m a) (a.castAdd m) ∘
    proj (a.castAdd m) false ∘ applyCNOT (Fin.natAdd m a) (a.castAdd m)

theorem check_run (a : Fin m) (x : QState (m+m)) (t v : V m) :
    checkBit a x (Fin.append v t) = if v a = t a then x (Fin.append v t) else 0 := by
  simp only [checkBit,Function.comp_apply,applyCNOT,proj,Fin.append_right,Fin.append_left,
    upL,Function.update_self,Function.update_idem]
  cases h : v a <;> cases e : t a <;> simp [upd_same h]

theorem checker (s : Finset (Fin m)) :
    ∃ P : Op (m+m), Realizes (s.card*17) P ∧
      ∀ x t, slice (P x) t = cut (matchesTag s t) (slice x t) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id,by simpa using rid (m+m),?_⟩
    intro x t; funext v; simp [cut,matchesTag]
  | @insert a s ha ih =>
    obtain ⟨P,hp,he⟩ := ih
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have hc : Realizes 17 (checkBit a) :=
      (rc _ _).seq ((rProj _).seq (rc _ _))
    refine ⟨_,hp.seq hc,?_⟩
    intro x t; funext v
    change checkBit a (P x) (Fin.append v t) = _
    rw [check_run]
    change (if v a = t a then slice (P x) t v else 0) = _
    rw [he]
    have iff : matchesTag (insert a s) t v ↔ v a = t a ∧ matchesTag s t v := by simp [matchesTag]
    by_cases h : v a = t a <;> by_cases g : matchesTag s t v <;> simp [cut,h,g,iff]

theorem pulseCircuit {U D : Op (m+m)} (s : Finset (Fin m)) (a : Fin m)
    (hu : Realizes c U) (hd : Realizes c D)
    (eu : ∀ x t, slice (U x) t = F (slice x t))
    (ed : ∀ x t, slice (D x) t = G (slice x t)) :
    ∃ A : Op (m+m), Realizes (c+(16+(c+s.card*17))) A ∧
      ∀ x t, slice (A x) t = pulse (matchesTag s t) a F G (slice x t) := by
  obtain ⟨P,hp,ep⟩ := checker s
  refine ⟨_,hu.seq ((rTwice (a.castAdd m)).seq (hd.seq hp)),?_⟩
  have et (x : QState (m+m)) (t : V m) :
      slice (twice (a.castAdd m) true x) t = twice a true (slice x t) := by
    funext v; simp [twice,slice]
  intro x t
  simp only [Function.comp_apply,pulse,eu,ed,ep,et]

theorem iter_slice {U : Op (m+m)} {H : V m → Op m}
    (h : ∀ x t, slice (U x) t = H t (slice x t)) (r : ℕ) (x : QState (m+m)) (t : V m) :
    slice (U^[r] x) t = (H t)^[r] (slice x t) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply',h,ih,Function.iterate_succ_apply']


def ok (m k : ℕ) (x : W) (v : V m) :=
  ∀ i : Fin m, k ≤ i.val → v i = x.getD (i.val-k) false

def basis (m k : ℕ) (x w : W) : V m :=
  fun i => if i.val < k then w.getD i.val false else x.getD (i.val-k) false

variable {k : ℕ} {x : W}

theorem basis_ok (m k : ℕ) (x w : W) : ok m k x (basis m k x w) := by
  intro i hi; simp [basis,not_lt.mpr hi]

theorem classical_ket (m k : ℕ) (x w : W) :
    classicalInput m k x w = ket (basis m k x w) := by
  funext v
  simp only [classicalInput,ket,funext_iff,basis]

theorem basis_exists (hk : k ≤ m) {v : V m} (hv : ok m k x v) :
    ∃ w : W, w.length = k ∧ basis m k x w = v := by
  refine ⟨List.ofFn (fun i : Fin k => v (i.castLE hk)),by simp,?_⟩
  funext i; unfold basis
  split
  · next hi => rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]; rfl
  · next hi => exact (hv i (le_of_not_gt hi)).symm

theorem is_q (y : QState m) : IsQuantumInput m k x y ↔ Legal (ok m k x) y ∧ mass y = 1 := by
  unfold IsQuantumInput Legal ok mass
  simp only [not_forall]
  simp

theorem basis_append (hn : k + x.length ≤ m) (w : W) :
    basis (m+m) k x w = Fin.append (basis m k x w) (fun _ => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]
    simp only [basis,Fin.val_natAdd,if_neg (show ¬ m+j.val < k by omega)]
    exact List.getD_eq_default _ _ (by omega)

theorem q_slices (hn : k + x.length ≤ m) {y : QState (m+m)}
    (hy : IsQuantumInput (m+m) k x y) :
    ∃ z : QState m, IsQuantumInput m k x z ∧ ∀ v t : V m,
      y (Fin.append v t) = if t = (fun _ => false) then z v else 0 := by
  obtain ⟨hl,hm⟩ := (is_q _).mp hy
  let z := slice y (fun _ => false)
  have he (v t : V m) :
      y (Fin.append v t) = if t = (fun _ => false) then z v else 0 := by
    split
    · next h => subst t; rfl
    next h =>
      apply hl; intro ho
      apply h; funext i
      have e := ho (Fin.natAdd m i) (by simp; omega)
      rw [Fin.append_right, List.getD_eq_default _ _ (by simp; omega)] at e
      exact e
  refine ⟨z, (is_q _).mpr ⟨?_,?_⟩,he⟩
  · intro v hv
    apply hl; intro ho
    apply hv; intro i hi
    simpa only [Fin.append_left,Fin.val_castAdd] using ho (i.castAdd m) hi
  · rw [mass_split] at hm
    have g (t : V m) : mass (slice y t) = if t = (fun _ => false) then mass z else 0 := by
      split
      · next h => subst t; rfl
      · next h => simp [mass,slice,he,h]
    simpa [g] using hm

def dataSet (m k : ℕ) := Finset.univ.filter (fun i : Fin m => k ≤ i.val)

theorem matches_ok {v : V m} (hv : ok m k x v) :
    matchesTag (dataSet m k) (tag (dataSet m k) v) = ok m k x := by
  funext u; apply propext
  constructor
  · intro h i hi
    have e : i ∈ dataSet m k := by simp [dataSet,hi]
    exact (h i e).trans (by simp [tag,e,hv i hi])
  intro h i hi
  have e : k ≤ i.val := (Finset.mem_filter.mp hi).2
  simp [tag,hi,h i e,hv i e]

theorem copy_ket {s : Finset (Fin m)} {C : Op (m+m)} (hc : Copies s C)
    (v t : V m) :
    slice (C (ket (Fin.append v (fun _ => false)))) t =
      if t = tag s v then ket v else 0 := by
  funext u
  have inj : Fin.append u (toggle s u t) = Fin.append v (fun _ => false) ↔
      u = v ∧ toggle s u t = fun _ => false := by
    constructor
    · intro h
      exact ⟨funext (fun i => by simpa only [Fin.append_left] using congrFun h (i.castAdd m)),
        funext (fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i))⟩
    · rintro ⟨rfl,h⟩; rw [h]
  simp only [slice,hc _ _ _,ket,inj,toggle_zero]
  by_cases h : u = v
  · subst u; by_cases e : t = tag s v <;> simp [e,ket]
  by_cases e : t = tag s v <;> simp [h,e,ket]

theorem copy_all {C : Op (m+m)} (hc : Copies Finset.univ C)
    {y : QState (m+m)} {z : QState m}
    (hy : ∀ v t : V m, y (Fin.append v t) = if t = (fun _ => false) then z v else 0)
    (t : V m) : slice (C y) t = fun v => z t * ket t v := by
  funext v
  simp only [slice,hc _ _ _,hy,toggle_zero,ket]
  have e : tag Finset.univ v = v := by funext i; simp [tag]
  rw [e]; by_cases h : t = v
  · subst t; simp
  simp [h,Ne.symm h]


theorem basis_quantum (m k : ℕ) (x w : W) : IsQuantumInput m k x (classicalInput m k x w) := by
  rw [is_q,classical_ket]
  refine ⟨?_,mass_ket _⟩
  intro v h
  have e : v ≠ basis m k x w := by rintro rfl; exact h (basis_ok _ _ _ _)
  simp [ket,e]

theorem copied_value (hm : 0 < m) (hn : k + x.length ≤ m)
    {C U : Op (m+m)} {s : Finset (Fin m)} (hc : Copies s C)
    (H : V m → Op m) (hu : ∀ y t, slice (U y) t = H t (slice y t))
    (hz : ∀ t, H t 0 = 0) (w : W) :
    prob ((U ∘ C) (classicalInput (m+m) k x w)) =
      mass (see ⟨0,hm⟩ (H (tag s (basis m k x w))) (classicalInput m k x w)) := by
  rw [classical_ket,classical_ket,basis_append hn,prob_split _ hm]
  simp only [Function.comp_apply,hu,copy_ket hc]
  rw [Finset.sum_eq_single (tag s (basis m k x w))]
  · simp [see]
  · intro t _ ht; simp [ht,hz,mass,proj]
  · simp

def budget (m c : ℕ) := m + (2*m * (c+(16+(c+m*17))) + c)

def QuantumAt (Y N : W → Prop) (n k : ℕ) (U : Op m) :=
  ∀ x : W, x.length = n →
    (Y x → ∃ y, IsQuantumInput m k x y ∧ 2/3 ≤ prob (U y)) ∧
    (N x → ∀ y, IsQuantumInput m k x y → prob (U y) ≤ 1/3)

def ClassAt (Y N : W → Prop) (n k : ℕ) (U : Op m) :=
  ∀ x : W, x.length = n →
    (Y x → ∃ w : W, w.length = k ∧ 2/3 ≤ prob (U (classicalInput m k x w))) ∧
    (N x → ∀ w : W, w.length = k → prob (U (classicalInput m k x w)) ≤ 1/3)

variable {Y N : W → Prop}

-- 只复制输入和补零位。每次迭代都对照副本检查，从而实现依赖输入的投影。
theorem qToC (hn : k+n ≤ m) (hf : Built c F) (h : QuantumAt Y N n k F) :
    ∃ U : Op (m+m), Realizes (budget m c) U ∧ ClassAt Y N n k U := by
  by_cases hm : 0 < m
  · let a : Fin m := ⟨0,hm⟩
    let s := dataSet m k
    obtain ⟨⟨U,hu,eu⟩,G,⟨D,hd,ed⟩,ha⟩ := hf
    obtain ⟨C,hc,ec⟩ := copier s
    obtain ⟨A,hA,eA⟩ := pulseCircuit s a hu hd eu ed
    have hs : s.card ≤ m := by simpa using Finset.card_le_univ s
    let T := U ∘ (A^[2*m])
    let H := fun t => F ∘ (pulse (matchesTag s t) a F G)^[2*m]
    have et : ∀ y t, slice (T y) t = H t (slice y t) := by
      intro y t
      simp only [T,H,Function.comp_apply,eu]
      rw [iter_slice (H:=fun t => pulse (matchesTag s t) a F G) eA]
    have hz (t : V m) : H t 0 = 0 :=
      (((adjPulse ha (matchesTag s t) a).iter (2*m)).seq ha).hom.zero
    refine ⟨T ∘ C, (hc.seq ((hA.iter (2*m)).seq hu)).bound ?_,?_⟩
    · unfold budget; gcongr
    intro x hx
    have hn' : k + x.length ≤ m := by omega
    have val (w : W) :
        prob ((T ∘ C) (classicalInput (m+m) k x w)) =
        mass (see a F ((pulse (ok m k x) a F G)^[2*m] (ket (basis m k x w)))) := by
      rw [copied_value hm hn' ec H et hz, classical_ket]
      unfold H s
      rw [matches_ok (basis_ok m k x w)]
      rfl
    constructor
    · intro hy
      obtain ⟨y,hi,hb⟩ := (h x hx).1 hy
      obtain ⟨hl,h1⟩ := (is_q _).mp hi
      rw [prob_eq _ hm] at hb
      obtain ⟨v,hv,hacc⟩ := amplified (a:=a) ha hl h1 hb
      obtain ⟨w,hw,he⟩ := basis_exists (by omega) hv
      exact ⟨w,hw,by rw [val,he]; exact hacc⟩
    · intro hno w _
      rw [val]
      have hi := (is_q _).mp (basis_quantum m k x w)
      rw [classical_ket] at hi
      apply shrink ha hi.1 hi.2
      intro y hl h1
      have hh := (h x hx).2 hno y ((is_q _).mpr ⟨hl,h1⟩)
      rw [prob_eq _ hm] at hh
      exact hh
  · obtain rfl : m = 0 := by omega
    refine ⟨id,(rid _).bound (Nat.zero_le _),?_⟩
    intro x hx
    constructor
    · intro hy
      obtain ⟨y,_,hb⟩ := (h x hx).1 hy
      rw [prob_empty] at hb
      norm_num at hb
    · intro _ w _
      rw [prob_empty]; norm_num

-- 复制全部基态位，副本区分各个分支，接受值即各经典见证接受值的加权和。
theorem cToQ (hn : k+n ≤ m) (hf : Built c F) (h : ClassAt Y N n k F) :
    ∃ U : Op (m+m), Realizes (budget m c) U ∧ QuantumAt Y N n k U := by
  by_cases hm : 0 < m
  · let a : Fin m := ⟨0,hm⟩
    obtain ⟨⟨U,hu,eu⟩,G,_,ha⟩ := hf
    obtain ⟨C,hc,ec⟩ := copier (Finset.univ : Finset (Fin m))
    refine ⟨U ∘ C,(hc.seq hu).bound (by simp [budget]),?_⟩
    intro x hx
    have hn' : k + x.length ≤ m := by omega
    constructor
    · intro hy
      obtain ⟨w,_,hb⟩ := (h x hx).1 hy
      refine ⟨_,basis_quantum (m+m) k x w,?_⟩
      rw [copied_value hm hn' ec (fun _ => F) eu (fun _ => ha.hom.zero)]
      rw [prob_eq _ hm] at hb
      exact hb
    · intro hno y hi
      obtain ⟨z,hz,he⟩ := q_slices hn' hi
      obtain ⟨hl,h1⟩ := (is_q _).mp hz
      rw [prob_split _ hm]
      have hsum : ∑ t, Complex.normSq (z t) * (1/3) = 1/3 := by
        rw [← Finset.sum_mul, show ∑ t, Complex.normSq (z t) = 1 from h1,one_mul]
      apply le_trans _ hsum.le
      apply Finset.sum_le_sum
      intro t _
      rw [Function.comp_apply,eu,copy_all ec he]
      change mass (see a F (fun v => z t * ket t v)) ≤ _
      rw [show see a F (fun v => z t * ket t v) =
          (fun v => z t * see a F (ket t) v) from (ha.seq (adjSee a)).hom (z t) (ket t),
        mass_scale]
      by_cases ht : ok m k x t
      · obtain ⟨w,hw,hev⟩ := basis_exists (by omega) ht
        have hb := (h x hx).2 hno w hw
        rw [classical_ket,hev,prob_eq _ hm] at hb
        exact mul_le_mul_of_nonneg_left hb (Complex.normSq_nonneg _)
      simp [hl t ht]
  · obtain rfl : m = 0 := by omega
    refine ⟨id,(rid _).bound (Nat.zero_le _),?_⟩
    intro x hx
    constructor
    · intro hy
      obtain ⟨w,_,hb⟩ := (h x hx).1 hy
      rw [prob_empty] at hb
      norm_num at hb
    · intro _ y _
      rw [prob_empty]; norm_num


def sizeBound (b : Polynomial ℕ) :=
  (b+b) + (b + (2*b * (b*7 + (16+(b*7+b*17))) + b*7))

theorem assemble (M K : ℕ → ℕ) (l : ℕ → List Gate) (p : Polynomial ℕ)
    (h : ∀ n, K n + n ≤ M n ∧ M n ≤ p.eval n + 1 ∧ K n ≤ p.eval n + 1 ∧
      (l n).length ≤ p.eval n+1)
    (T : ∀ n, Op (M n + M n)) (ht : ∀ n, Realizes (budget (M n) ((l n).length*7)) (T n)) :
    ∃ f : W → W, ∃ r : ℕ → List Gate, ∃ q : Polynomial ℕ, PolyTime f ∧
      (∀ n, f (List.replicate n true) = encodeGates (q.eval n+1) (r n)) ∧
      (∀ n, K n+n ≤ M n+M n ∧ M n+M n ≤ q.eval n+1 ∧ K n ≤ q.eval n+1 ∧
        (r n).length ≤ q.eval n+1) ∧
      ∀ n, runGates (M n+M n) (r n) = T n := by
  have eq (n : ℕ) : (sizeBound (p+1)).eval n =
      (p.eval n+1+(p.eval n+1)) + budget (p.eval n+1) ((p.eval n+1)*7) := by
    simp [sizeBound,budget]
  have hm (n : ℕ) : M n + M n ≤ (sizeBound (p+1)).eval n := by
    rw [eq]; have := h n; omega
  have hu (n : ℕ) : Realizes ((sizeBound (p+1)).eval n) (T n) := by
    apply (ht n).bound
    rw [eq]; apply le_add_left
    obtain ⟨_,hm,_,hl⟩ := h n
    unfold budget; gcongr
  obtain ⟨f,r,q,hf,hr,hb,he⟩ := uniform _ _ T hm hu
  exact ⟨f,r,q,hf,hr,fun n => by have := h n; have := hb n; omega,he⟩

theorem forward (h : InQMA Y N) : InQCMA Y N := by
  obtain ⟨_,M,K,l,p,_,_,hb,hs⟩ := h
  have h (n : ℕ) : QuantumAt Y N n (K n) (runGates (M n) (l n)) := by
    intro x hx
    subst n
    exact hs x
  choose T ht hs' using fun n => qToC (hb n).1 (built (M n) (l n)) (h n)
  obtain ⟨f,r,q,hf,hr,hb',he⟩ := assemble M K l p hb T ht
  refine ⟨f,fun n => M n+M n,K,r,q,hf,hr,hb',?_⟩
  intro x
  have hx := hs' x.length x rfl
  rw [← he] at hx
  exact hx

theorem backward (h : InQCMA Y N) : InQMA Y N := by
  obtain ⟨_,M,K,l,p,_,_,hb,hs⟩ := h
  have h (n : ℕ) : ClassAt Y N n (K n) (runGates (M n) (l n)) := by
    intro x hx
    subst n
    exact hs x
  choose T ht hs' using fun n => cToQ (hb n).1 (built (M n) (l n)) (h n)
  obtain ⟨f,r,q,hf,hr,hb',he⟩ := assemble M K l p hb T ht
  refine ⟨f,fun n => M n+M n,K,r,q,hf,hr,hb',?_⟩
  intro x
  have hx := hs' x.length x rfl
  rw [← he] at hx
  exact hx

end Wire
end

theorem OMA.solution : type_of% @OMA.S_tcs500_6448_qma_versus_qcma.main := by
  intro Y N _
  exact ⟨Wire.forward, Wire.backward⟩

