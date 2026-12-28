import OMAStatements.S_tcs500_0036_bpp_versus_bqp

/-!
本证明针对题设的具体定义。门的三个自然数参数可以任意大，编码只保留低位。
给索引加上 2^w 不改变 w 位编码，却能让该门在运行时被跳过。

* LengthAdvice 用同位 CNOT 和上述编码性质构造不可数多个语言。
* CellSim 把有限栈机表示为可数个局部规则系统，并给出多项式规模的 NAND 模拟。
* QSim 实现随机位和 NAND，再将电路嵌入固定的完整门表。
* PrintCircuit 构造实际的有限控制 TM2 并证明其生成门表的时间界。
* Inclusion 把随机字符串的计数界转为两侧的接受概率界。
-/

open Turing OMA.S_tcs500_0036_bpp_versus_bqp
namespace LengthAdvice

def gen (xs : List Bool) :=
  true :: false :: true :: false :: false :: List.replicate (3 * xs.length) false

-- 每消费一个输入位就在输出栈压入三个零。输入耗尽时补上固定前缀。
abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop false (fun _ o => o.isSome) (.branch id
    (.push true (fun _ => false) (.push true (fun _ => false)
      (.push true (fun _ => false) (.goto (fun _ => ())))))
    (.push true (fun _ => false) (.push true (fun _ => false)
      (.push true (fun _ => true) (.push true (fun _ => false)
        (.push true (fun _ => true) .halt))))))

def cfg (xs ys : List Bool) (s : Bool) (l : Option Unit) : machine.Cfg :=
  ⟨l,s,fun k : Bool => if k then ys else xs⟩

theorem ce {a b : TM2.Cfg (fun _ : Bool => Bool) Unit Bool} (l : a.l = b.l)
    (v : a.var = b.var) (h : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a; cases b; simp_all [funext_iff]

theorem run (xs ys : List Bool) (s : Bool) :
    (flip bind machine.step)^[xs.length+1] (some (cfg xs ys s (some ()))) =
      some (cfg [] (gen xs ++ ys) false none) := by
  induction xs generalizing ys s with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    apply congrArg some
    refine ce rfl rfl ?_
    intro b
    cases b <;> rfl
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : machine.step (cfg (x :: xs) ys s (some ())) =
        some (cfg xs (false :: false :: false :: ys) true (some ())) := by
      apply congrArg some
      refine ce rfl rfl ?_
      intro b
      cases b <;> rfl
    change (flip bind machine.step)^[xs.length+1] (machine.step (cfg (x :: xs) ys s (some ()))) = _
    rw [e, ih]
    simp [gen, Nat.mul_succ, List.replicate_add]

theorem pt : PolyTime gen := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => {
              steps := a.length + 1
              steps_le_m := by simp
              evals_in_steps := ?_ } }, fun _ => (inferInstance : Finite Bool)⟩
  change (flip bind machine.step)^[a.length + 1]
      (some (initList machine (a.map (id : Bool → Bool)))) =
      some (haltList machine ((gen a).map (id : Bool → Bool)))
  simp only [List.map_id]
  have e : initList machine a = cfg a [] false (some ()) := by
    refine ce rfl rfl ?_
    intro b; cases b <;> rfl
  rw [e, run, List.append_nil]
  apply congrArg some
  refine ce rfl rfl ?_
  intro b; cases b <;> rfl

-- 目标位 0 和 2^(n+1) 的低 n+1 位相同。后者越界，执行时整扇门被跳过。
def gates (A : ℕ → Bool) (n : ℕ) : List Gate :=
  [(1,0,if A n then 0 else 2^(n+1))]

lemma encoding (A : ℕ → Bool) (n : ℕ) :
    gen (List.replicate n true) = encodeGates (n+1) (gates A n) := by
  have z : bitsOfNat (n+1) 0 = List.replicate (n+1) false := by
    simp [bitsOfNat, List.map_const']
  have p : bitsOfNat (n+1) (2^(n+1)) = List.replicate (n+1) false := by
    unfold bitsOfNat
    trans (List.range (n+1)).map (fun _ => false)
    · apply List.map_congr_left
      intro i hi
      exact Nat.testBit_two_pow_of_ne (Nat.ne_of_gt (List.mem_range.mp hi))
    · simp [List.map_const']
  have o : bitsOfNat (n+1) 1 = true :: List.replicate n false := by
    unfold bitsOfNat
    rw [List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.testBit_succ, List.map_const']
  cases h : A n <;> simp [gen, encodeGates, gates, h, z, p, o,
    show n + (n+1 + (n+1)) = 3*n+2 by omega] <;> rfl

-- 同位 CNOT 在输出首位为 true 时读取原首位为 false 的振幅。
-- 因此 A n 可以指定是否翻转长度 n 上的判定，且不会改变生成器输出。
def family (A : ℕ → Bool) : Lang := fun x => x.getD 0 false ≠ A x.length

open Classical in
lemma prob (A : ℕ → Bool) (x : List Bool) :
    accProb (x.length+1) (gates A x.length) x =
      if family A x then 1 else 0 := by
  let u : Fin (x.length+1) → Bool := fun i => x.getD i false
  let i : Fin (x.length+1) := 0
  have ci : u i = x.getD 0 false := rfl
  have initE (v : Fin (x.length+1) → Bool) :
      init _ x v = if v = u then 1 else 0 := by
    simp [init, funext_iff, u]
  have hr (v : Fin (x.length+1) → Bool) (hv : v i = true) :
      runGates _ (gates A x.length) (init (x.length+1) x) v =
      init _ x (Function.update v i (!(A x.length))) := by
    cases he : A x.length
    · have hb : ¬ 2^(x.length+1) < x.length+1 := Nat.not_lt.mpr
        (Nat.le_of_lt Nat.lt_two_pow_self)
      simp [gates, he, runGates, hb]
      rw [← hv, Function.update_eq_self]
    · simp [gates, he, runGates, applyCNOT, i]
  unfold accProb
  simp only [dif_pos (Nat.succ_pos _)]
  rw [Finset.sum_eq_single (Function.update u i true)]
  · change (if Function.update u i true i then _ else _) = _
    rw [if_pos (Function.update_self ..), hr _ (Function.update_self ..),
      Function.update_idem, initE]
    change Complex.normSq (if Function.update u i (!(A x.length)) = u then 1 else 0) = _
    simp only [Function.update_eq_iff, ci, family, implies_true, and_true]
    rcases Bool.eq_false_or_eq_true (A x.length) with h|h <;>
      simp [h]
  · intro v _ hv
    change (if v i then _ else _) = _
    split
    next h =>
      rw [hr _ h, initE, if_neg, Complex.normSq_zero]
      intro e
      apply hv
      rw [← e, Function.update_idem, ← h, Function.update_eq_self]
    · rfl
  · simp

theorem member (A : ℕ → Bool) : InBQP (family A) := by
  classical
  refine ⟨gen, fun n => n+1, gates A, Polynomial.X, pt, ?_, ?_, ?_⟩
  · intro n; simpa using encoding A n
  · intro n; simp [gates]
  · intro x
    rw [prob]
    by_cases h : family A x <;> norm_num [h]

theorem injective : Function.Injective family := by
  intro A B h
  funext n
  have he := congrFun h (List.replicate n false)
  simp only [family, List.length_replicate] at he
  cases ha : A n <;> cases hb : B n <;> simp [ha,hb] at he ⊢

theorem many : Uncountable {L : Lang // InBQP L} := by
  let f : (ℕ → Bool) → {L : Lang // InBQP L} := fun A => ⟨family A, member A⟩
  have hf : Function.Injective f := fun _ _ h => injective (congrArg Subtype.val h)
  have hu : Uncountable (ℕ → Bool) := by
    apply not_countable_iff.mp
    intro hc
    obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n,hn⟩ := hg (fun n => !(g n n))
    have en : g n n = !(g n n) := congrFun hn n
    cases h : g n n <;> simp [h] at en
  exact hf.uncountable

theorem gap (hc : Countable {L : Lang // InBPP L}) :
    ∃ L : Lang, InBQP L ∧ ¬ InBPP L := by
  by_contra! h
  let f : {L : Lang // InBQP L} → {L : Lang // InBPP L} := fun L => ⟨L, h _ L.property⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : {L : Lang // InBPP L} => x.val) e)
  exact (not_countable_iff.mpr many) hf.countable

-- 固定 f 和随机位数多项式后，互斥的两个答案不能同时获得至少 2/3 的票数。
abbrev PredF := {g : List Bool → Prop // ∃ f, PolyTime f ∧ ∀ x, g x ↔ f x = [true]}

theorem bppCountable (hc : Countable PredF) :
    Countable {L : Lang // InBPP L} := by
  classical
  have hp : Countable (Polynomial ℕ) := Cardinal.mk_le_aleph0_iff.mp (by simp)
  have hw : ∀ L : {L : Lang // InBPP L}, ∃ f, ∃ p : Polynomial ℕ, PolyTime f ∧
      ∀ x : List Bool, 2 * 2 ^ Polynomial.eval x.length p ≤
        3 * ((words (Polynomial.eval x.length p)).filter fun r =>
          (f (pair x r) = [true]) ↔ L.val x).card := fun L => L.property
  choose f p hf h using hw
  let F : {L : Lang // InBPP L} → PredF × Polynomial ℕ :=
    fun L => (⟨fun x => f L x = [true],f L,hf L,fun _ => Iff.rfl⟩, p L)
  suffices Function.Injective F from this.countable
  intro L M e
  have ef : ∀ x, (f L x = [true]) = (f M x = [true]) := fun x =>
    congrArg (fun t : PredF × Polynomial ℕ => t.1.val x) e
  have ep : p L = p M := congrArg Prod.snd e
  apply Subtype.ext
  funext x
  have a := h L x
  have b := h M x
  simp only [ef, ep] at a
  let n := (p M).eval x.length
  have c : (words n).card ≤ 2^n := by
    unfold words
    exact Finset.card_image_le.trans (by simp)
  have d := Finset.card_filter_add_card_filter_not (s := words n)
    (fun r => f M (pair x r) = [true])
  unfold n at c d
  have pos : 0 < 2^((p M).eval x.length) := by positivity
  apply propext
  by_cases hl : L.val x <;> by_cases hm : M.val x <;>
    simp only [hl,hm,iff_true,iff_false] at a b ⊢ <;> first | trivial | omega

end LengthAdvice

namespace CellSim
open Turing.TM2
open scoped Classical
noncomputable section

-- 一个查询从当前栈深出发，逐步移到栈顶、前一格或后一格。
-- 指令树的深度控制查询长度，故每条局部规则都可以用有限查找表表达。
abbrev PathIdx := List (Option Bool)

def move (i : ℕ) : Option Bool → ℕ
  | none => 0
  | some false => i - 1
  | some true => i+1

def paths : ℕ → Finset PathIdx
  | 0 => {[]}
  | r+1 => insert [] (Finset.univ.biUnion fun b : Option Bool =>
      (paths r).image (b :: ·))

lemma extendPath {r : ℕ} {p : PathIdx} (hp : p ∈ paths r) (b : Option Bool) :
    p ++ [b] ∈ paths (r+1) := by
  induction r generalizing p with
  | zero =>
    simp [paths] at hp
    subst p
    simp [paths]
  | succ r ih =>
    simp [paths] at hp
    rcases hp with rfl | ⟨a,q,hq,rfl⟩
    · simp only [List.nil_append, paths, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨b,[],Or.inl rfl,rfl⟩
    · rw [paths]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _, Finset.mem_image.mpr ⟨_,ih hq,rfl⟩⟩)

abbrev Sys := Σ d k : ℕ, (Bool × Option Bool → Fin d) ×
  (Fin k → PathIdx) × ((Fin k → Fin d) → Fin d) × (Fin d × Fin d → Bool)

def run (s : Sys) (x : List Bool) : ℕ → ℕ → Fin s.1
  | 0, i => s.2.2.1 (decide (i=0), x[i]?)
  | t+1, i => s.2.2.2.2.1 fun j => run s x t ((s.2.2.2.1 j).foldl move i)

def answer (s : Sys) (x : List Bool) (t : ℕ) : Bool :=
  s.2.2.2.2.2 (run s x t 0, run s x t 1)

section
variable {K Λ σ : Type} {Γ : K → Type}

abbrev Letter (Γ : K → Type) (Λ σ : Type) :=
  Bool × Option Λ × σ × (∀ k, Option (Γ k))

def readAt (c : Cfg Γ Λ σ) (i : ℕ) : Letter Γ Λ σ :=
  (decide (i=0), c.l, c.var, fun k => (c.stk k)[i]?)

def near (c d : Cfg Γ Λ σ) (i j r : ℕ) : Prop :=
  ∀ p ∈ paths r, readAt c (p.foldl move i) = readAt d (p.foldl move j)

variable {c d : Cfg Γ Λ σ} {i j r : ℕ}

lemma here (h : near c d i j r) : readAt c i = readAt d j :=
  h [] (by cases r <;> simp [paths])

lemma sub (h : near c d i j (r+1)) (b : Option Bool) :
    near c d (move i b) (move j b) r := by
  intro p hp
  apply h (b :: p)
  simpa [paths] using hp

lemma monoNear (h : near c d i j r) {s : ℕ} (hs : s ≤ r) : near c d i j s := by
  induction s generalizing i j r with
  | zero =>
    intro p hp
    simp [paths] at hp
    subst p; exact here h
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      intro p hp
      simp [paths] at hp
      rcases hp with rfl | ⟨b,q,hq,rfl⟩
      · exact here h
      exact ih (sub h b) (by omega) q hq

def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .pop _ _ q | .peek _ _ q | .load _ q => depth q + 1
  | .branch _ q q' => max (depth q) (depth q')
  | .goto _ | .halt => 0

variable [DecidableEq K]

lemma auxNear (q : Stmt Γ Λ σ) (h : near c d i j (depth q)) :
    readAt (stepAux q c.var c.stk) i = readAt (stepAux q d.var d.stk) j := by
  induction q generalizing c d with
  | goto f | halt =>
    have he := here h
    simp only [readAt, Prod.mk.injEq] at he
    simp [readAt, he.1, he.2.2.1, he.2.2.2]
  | branch f q t ih ik =>
    have he := here h
    simp only [readAt, Prod.mk.injEq] at he
    simp only [stepAux]
    rw [show f c.var = f d.var by rw [he.2.2.1]]
    cases f d.var
    · exact ik (monoNear h (le_max_right ..))
    · exact ih (monoNear h (le_max_left ..))
  | load f q ih =>
    refine ih (c := {c with var := f c.var}) (d := {d with var := f d.var}) ?_
    intro p hp
    have e := monoNear h (Nat.le_succ _) p hp
    simp only [readAt, Prod.mk.injEq] at e ⊢
    exact ⟨e.1,e.2.1,congrArg f e.2.2.1,e.2.2.2⟩
  | peek k f q ih =>
    refine ih (c := {c with var := f c.var (c.stk k).head?})
      (d := {d with var := f d.var (d.stk k).head?}) ?_
    intro p hp
    have e := monoNear h (Nat.le_succ _) p hp
    have e0 := here (sub h none)
    simp only [readAt, Prod.mk.injEq, move] at e e0 ⊢
    exact ⟨e.1,e.2.1,by rw [e.2.2.1, List.head?_eq_getElem?, List.head?_eq_getElem?,
      congrFun e0.2.2.2 k],e.2.2.2⟩
  | pop k f q ih =>
    refine ih (c := {c with var := f c.var (c.stk k).head?, stk := Function.update c.stk k (c.stk k).tail})
      (d := {d with var := f d.var (d.stk k).head?, stk := Function.update d.stk k (d.stk k).tail}) ?_
    intro p hp
    have e := monoNear h (Nat.le_succ _) p hp
    have e0 := here (sub h none)
    simp only [readAt, Prod.mk.injEq, move] at e e0 ⊢
    refine ⟨e.1,e.2.1,by rw [e.2.2.1, List.head?_eq_getElem?, List.head?_eq_getElem?,
      congrFun e0.2.2.2 k],?_⟩
    funext a
    by_cases ha : a = k
    · subst a
      simp only [Function.update_self, List.getElem?_tail]
      have es := h (p ++ [some true]) (extendPath hp _)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, move, readAt,
        Prod.mk.injEq] at es
      exact congrFun es.2.2.2 k
    · simp only [Function.update_of_ne ha]; exact congrFun e.2.2.2 a
  | push k f q ih =>
    refine ih (c := {c with stk := Function.update c.stk k (f c.var :: c.stk k)})
      (d := {d with stk := Function.update d.stk k (f d.var :: d.stk k)}) ?_
    intro p hp
    have e := monoNear h (Nat.le_succ _) p hp
    simp only [readAt, Prod.mk.injEq] at e ⊢
    refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
    funext a
    by_cases ha : a = k
    · subst a
      have es := h (p ++ [some false]) (by exact extendPath hp _)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, move, readAt,
        Prod.mk.injEq] at es
      have ec := congrFun es.2.2.2 k
      have ez := e.1
      simp only [Function.update_self, e.2.2.1]
      cases hi : p.foldl move i <;> cases hj : p.foldl move j <;>
        simp [hi,hj] at ez ec ⊢; assumption
    · simp only [Function.update_of_ne ha]; exact congrFun e.2.2.2 a

end

lemma factor {A B C : Type} [Nonempty C] (g : A → B) (f : A → C)
    (h : ∀ a b, g a = g b → f a = f b) : ∃ k : B → C, ∀ a, k (g a) = f a := by
  have h' : ∀ b, ∃ c, ∀ a, g a = b → c = f a := by
    intro b
    by_cases e : ∃ a, g a = b
    · obtain ⟨a,rfl⟩ := e
      exact ⟨f a,fun x hx => h _ _ hx.symm⟩
    · exact ⟨Classical.arbitrary _,fun a ha => (e ⟨a,ha⟩).elim⟩
  choose k hk using h'
  exact ⟨k,fun a => hk _ a rfl⟩

abbrev TC (m : FinTM2) := Cfg m.Γ m.Λ m.σ

def advance (m : FinTM2) (c : TC m) : TC m :=
  (m.step c).getD c

lemma radius (m : FinTM2) :
    ∃ r, ∀ (c d : TC m) i j, near c d i j r →
      readAt (advance m c) i = readAt (advance m d) j := by
  let := m.ΛFin
  refine ⟨Finset.univ.sup (fun l => depth (m.m l)),?_⟩
  rintro ⟨a,v,S⟩ ⟨b,w,T⟩ i j h
  obtain e : a = b := congrArg (fun t => t.2.1) (here h)
  subst b
  cases a with
  | none => exact here h
  | some a => exact auxNear (m.m a) (monoNear h
      (Finset.le_sup (f := fun l => depth (m.m l)) (Finset.mem_univ a)))

lemma halt_adv (m : FinTM2) (x : List (m.Γ m.k₀)) (z : List (m.Γ m.k₁)) (t : ℕ)
    (h : TM2OutputsInTime m x (some z) t) :
    (advance m)^[t] (initList m x) = haltList m z := by
  have aux : ∀ n (c : TC m), (flip bind m.step)^[n] (some c) = some (haltList m z) →
      (advance m)^[n] c = haltList m z := by
    intro n
    induction n with
    | zero => intro c e; exact Option.some.inj e
    | succ n ih =>
      intro c he
      rw [Function.iterate_succ_apply] at he ⊢
      change (flip bind m.step)^[n] (m.step c) = _ at he
      unfold advance at *
      cases e : m.step c with
      | none =>
        rw [e, Function.iterate_fixed (show flip bind m.step none = none from rfl)] at he
        contradiction
      | some d =>
        rw [e] at he
        exact ih d he
  have he := aux h.steps (initList m x) h.evals_in_steps
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h.steps_le_m
  rw [hb, Nat.add_comm]
  refine (Function.iterate_add_apply (advance m) b h.steps (initList m x)).trans ?_
  rw [he]
  exact Function.iterate_fixed (show advance m (haltList m z) = haltList m z from rfl) _

lemma machineSys {f} (hf : PolyTime f) :
    ∃ s : Sys, ∃ t : Polynomial ℕ, ∀ x, answer s x (t.eval x.length) = true ↔ f x = [true] := by
  obtain ⟨c,hc⟩ := hf
  let m := c.tm
  let := m.kFin
  let := m.ΛFin
  let := m.σFin
  let : ∀ k, Fintype (m.Γ k) := fun k => @Fintype.ofFinite _ (hc k)
  let A := Letter m.Γ m.Λ m.σ
  let d := Fintype.card A
  let e : A ≃ Fin d := Fintype.equivFin A
  let read := fun (v : TC m) i => e (readAt v i)
  let : Nonempty (Fin d) := ⟨read (initList m []) 0⟩
  obtain ⟨r,hr⟩ := radius m
  let ps := paths r
  let k := Fintype.card ps
  let b : Fin k ≃ ps := (Fintype.equivFin ps).symm
  let P : Fin k → PathIdx := fun j => (b j).val
  let ini : List Bool → TC m := fun x => initList m (x.map c.inputAlphabet.invFun)
  obtain ⟨I,hI⟩ := factor (fun z : List Bool × ℕ => (decide (z.2=0), z.1[z.2]?))
      (fun z => read (ini z.1) z.2) (by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨hij,hxy⟩ := Prod.mk.inj h
    apply e.injective.eq_iff.mpr
    refine Prod.ext hij (Prod.ext rfl (Prod.ext rfl ?_))
    funext a
    by_cases ha : a = m.k₀
    · subst a
      simp [readAt, ini, initList, List.getElem?_map, show x[i]? = y[j]? from hxy]
    · simp [readAt, ini, initList, ha])
  obtain ⟨N,hN⟩ := factor (fun z : TC m × ℕ => fun j => read z.1 ((P j).foldl move z.2))
      (fun z => read (advance m z.1) z.2) (by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    apply congrArg e
    apply hr
    intro p hp
    obtain ⟨l,hl⟩ := b.surjective ⟨p,hp⟩
    have he : P l = p := congrArg Subtype.val hl
    simpa only [he] using e.injective (congrFun h l))
  let out : List Bool → TC m := fun y => haltList m (y.map c.outputAlphabet.invFun)
  obtain ⟨O,hO⟩ := factor (fun y => (read (out y) 0, read (out y) 1))
      (fun y => decide (y = [true])) (by
    intro y z h
    have hget (i : ℕ) (hi : i = 0 ∨ i = 1) : y[i]? = z[i]? := by
      have hi' : read (out y) i = read (out z) i := by
        rcases hi with rfl|rfl
        · exact (Prod.mk.inj h).1
        · exact (Prod.mk.inj h).2
      have hj := congrArg (fun v => v.2.2.2 m.k₁) (e.injective hi')
      simp [readAt, out, haltList, List.getElem?_map] at hj
      exact Option.map_injective c.outputAlphabet.symm.injective hj
    have h0 := hget 0 (Or.inl rfl)
    have h1 := hget 1 (Or.inr rfl)
    rcases y with _|⟨u,_|⟨a,xs⟩⟩ <;> rcases z with _|⟨v,_|⟨b,ys⟩⟩ <;>
      simp_all only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
        Option.some.injEq, reduceCtorEq, List.cons.injEq, and_true, and_false, decide_false])
  let s : Sys := ⟨d,k,I,P,N,O⟩
  refine ⟨s,c.time,fun x => ?_⟩
  have H (t i : ℕ) : run s x t i = read ((advance m)^[t] (ini x)) i := by
    induction t generalizing i with
    | zero => exact hI (x,i)
    | succ t ih =>
      rw [run, Function.iterate_succ_apply']
      simp only [ih]
      exact hN ((advance m)^[t] (ini x),i)
  have hx : (advance m)^[c.time.eval x.length] (ini x) = out (f x) :=
    halt_adv _ _ _ _ (c.outputsFun x)
  unfold answer
  rw [H,H,hx]
  change O _ = true ↔ _
  rw [hO, decide_eq_true_iff]

theorem few : Countable LengthAdvice.PredF := by
  have hp : Countable (Polynomial ℕ) := Cardinal.mk_le_aleph0_iff.mp (by simp)
  have hs : Countable Sys := by unfold Sys; infer_instance
  have h : ∀ g : LengthAdvice.PredF, ∃ z : Sys × Polynomial ℕ, ∀ x,
      g.val x ↔ answer z.1 x (z.2.eval x.length) = true := by
    rintro ⟨g,f,hf,hg⟩
    obtain ⟨s,t,ht⟩ := machineSys hf
    exact ⟨(s,t), fun x => (hg x).trans (ht x).symm⟩
  choose z hz using h
  suffices Function.Injective z from this.countable
  intro g g' e
  apply Subtype.ext
  funext x
  exact propext ((hz g x).trans (e ▸ (hz g' x).symm))

theorem strict : ∃ L : Lang, InBQP L ∧ ¬ InBPP L :=
  LengthAdvice.gap (LengthAdvice.bppCountable few)

-- 每一步把一个 NAND 的结果放到新线上。S、T 是可同时读取的信号集合。
abbrev Bank (X : Type) := Set (X → Bool)
def negAnd {X : Type} (a b : X → Bool) := fun x => !(a x && b x)

inductive Build {X : Type} : Bank X → ℕ → Bank X → Prop
  | done {S T n} : T ⊆ S → Build S n T
  | add {S T n} {a b : X → Bool} : a ∈ S → b ∈ S →
      Build (insert (negAnd a b) S) n T → Build S (n+1) T

namespace Build
variable {X : Type} {S T U : Bank X} {n k : ℕ} {a b : X → Bool}

lemma mono (h : Build S n T) {S' T' : Bank X} {n' : ℕ}
    (hs : S ⊆ S') (ht : T' ⊆ T) (hn : n ≤ n') : Build S' n' T' := by
  induction h generalizing S' n' with
  | done h => exact .done (ht.trans (h.trans hs))
  | add ha hb h ih =>
    cases n' with
    | zero => omega
    | succ n' => exact .add (hs ha) (hs hb) (ih (Set.insert_subset_insert hs) ht (by omega))

lemma seq (h : Build S n T) (g : Build T k U) : Build S (n+k) U := by
  induction h with
  | done h => exact g.mono h (Set.Subset.refl _) (by omega)
  | add ha hb h ih => rw [Nat.succ_add]; exact .add ha hb (ih g)

lemma keep (h : Build S n T) : Build S n (S ∪ T) := by
  induction h with
  | done h => exact .done (Set.union_subset (Set.Subset.refl _) h)
  | add ha hb h ih =>
    exact .add ha hb (ih.mono (Set.Subset.refl _)
      (Set.union_subset_union (Set.subset_insert ..) (Set.Subset.refl _)) le_rfl)

lemma both (h : Build S n T) (g : Build S k U) : Build S (n+k) (T ∪ U) :=
  h.keep.seq ((g.mono Set.subset_union_left (Set.Subset.refl _) le_rfl).keep.mono
    (Set.Subset.refl _) (Set.union_subset_union Set.subset_union_right (Set.Subset.refl _)) le_rfl)

lemma collect {I : Type} (s : Finset I) (F : I → Bank X)
    (h : ∀ i ∈ s, Build S n (F i)) :
    Build S (s.card*n) {a | ∃ i ∈ s, a ∈ F i} := by
  induction s using Finset.induction_on with
  | empty => exact .done (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    apply ((h i (by simp)).both (ih fun j hj => h j (by simp [hj]))).mono
      (Set.Subset.refl _) _ le_rfl
    rintro a ⟨j,hj,ha⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl ha
    · exact Or.inr ⟨j,hj,ha⟩

lemma nand (h : Build S n {a}) (g : Build S k {b}) :
    Build S (n+k+1) {negAnd a b} :=
  (h.both g).seq (.add (a := a) (b := b) (by simp) (by simp) (.done (by simp)))

lemma inv (h : Build S n {a}) : Build S (n+1) {fun x => !(a x)} := by
  have e : (fun x => !(a x)) = negAnd a a := by funext x; simp [negAnd]
  rw [e]
  exact h.seq (.add (a := a) (b := a) rfl rfl (.done (by simp)))

lemma conj (h : Build S n {a}) (g : Build S k {b}) :
    Build S (n+k+2) {fun x => a x && b x} := by
  simpa [negAnd] using (h.nand g).inv

lemma every {I : Type} (s : Finset I) (P : X → I → Prop)
    (h : ∀ i ∈ s, Build S n {fun x => decide (P x i)}) (h0 : (fun _ => false) ∈ S) :
    Build S (1+s.card*(n+2)) {fun x => decide (∀ i ∈ s, P x i)} := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : Build S 0 {fun _ => false} := .done (Set.singleton_subset_iff.mpr h0)
    simpa using hz.inv
  | @insert i s hi ih =>
    have he := (h i (by simp)).conj (ih fun j hj => h j (by simp [hj]))
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul,
      show 1 + (s.card * (n+2) + (n+2)) = n + (1+s.card*(n+2)) + 2 by omega]
    simpa [Finset.forall_mem_insert] using he

end Build

def tests {X A : Type} [DecidableEq A] (g : X → A) : Bank X :=
  {a | ∃ i, a = fun x => decide (g x = i)}

def tableCost (I A : Type) [Fintype I] [Fintype A] :=
  1 + Fintype.card (I → A) * ((1 + Fintype.card I * 2 + 1) + 2) + 1

lemma table {X I A : Type} [DecidableEq A] [Fintype I] [Fintype A] {S : Bank X}
    (h0 : (fun _ => false) ∈ S) (u : X → I → A) (hu : ∀ i, tests (fun x => u x i) ⊆ S)
    (f : (I → A) → Bool) :
    Build S (tableCost I A) {fun x => f (u x)} := by
  let P : X → (I → A) → Prop := fun x y => ¬(u x = y ∧ f y = true)
  have hp (y : I → A) : Build S (1+Fintype.card I * 2 + 1) {fun x => @decide (P x y) (Classical.propDecidable _)} := by
    by_cases he : f y = false
    · have hz : Build S 0 {fun _ => false} := .done (Set.singleton_subset_iff.mpr h0)
      simpa [P,he] using (hz.inv.mono (Set.Subset.refl _) (Set.Subset.refl _)
        (show 0+1 ≤ 1+Fintype.card I * 2+1 by omega))
    · have he : f y = true := by simpa using he
      have h := Build.every (S := S) (n := 0) Finset.univ (fun x i => u x i = y i)
        (fun i _ => .done (Set.singleton_subset_iff.mpr (hu i ⟨y i, by funext x; apply Bool.eq_iff_iff.mpr; simp⟩))) h0
      have heq : (fun x => @decide (P x y) (Classical.propDecidable _)) =
          (fun x => !(decide (∀ i ∈ (Finset.univ : Finset I), u x i = y i))) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [P,he,funext_iff]
      rw [heq]
      have e := h.inv
      simp only [Finset.card_univ,zero_add] at e
      convert e using 2
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
  have h := (Build.every Finset.univ P (fun y _ => hp y) h0).inv
  simpa [tableCost, P] using h

abbrev Input (n r : ℕ) := {x : List Bool // x.length = n} × {x : List Bool // x.length = r}
def raw {n r : ℕ} (x : Input n r) := x.1.val ++ x.2.val
def dataIn {n r : ℕ} (x : Input n r) := pair x.1.val x.2.val
def start (n r : ℕ) : Bank (Input n r) :=
  {a | ∃ j < n+r+1, a = fun x => (raw x).getD j false}

lemma raw_len {n r} (x : Input n r) : (raw x).length = n+r := by
  simp [raw, x.1.property, x.2.property]

lemma twice (x : List Bool) (i : ℕ) :
    (x.flatMap fun b => [b,b])[i]? = x[i/2]? := by
  induction x generalizing i with
  | nil => simp
  | cons a x ih =>
    rcases i with _|_|i
    · rfl
    · rfl
    simp [show (i+1+1)/2 = i/2+1 by omega, ih]

lemma twiceLen (x : List Bool) : (x.flatMap fun b => [b,b]).length = 2*x.length := by
  induction x <;> simp [*, Nat.mul_succ]

lemma din_len {n r} (x : Input n r) : (dataIn x).length = 2*n+2+r := by
  simp [dataIn,pair,x.1.property,x.2.property]; omega

lemma hz (n r) : (fun _ => false) ∈ start n r := by
  refine ⟨n+r,by omega,?_⟩
  funext x
  simp [List.getD, List.getElem?_eq_none (show (raw x).length ≤ n+r from (raw_len x).le)]

lemma input_wire (n r i : ℕ) :
    ∃ a ∈ start n r, ∃ g : Bool → Option Bool, ∀ x, (dataIn x)[i]? = g (a x) := by
  by_cases hi : i < 2*n
  · refine ⟨_,⟨i/2,by omega,rfl⟩,some,fun x => ?_⟩
    simp only [dataIn, pair, List.getElem?_append, List.length_append, show [false,true].length = 2 from rfl, twiceLen,
      x.1.property, hi, if_pos (show i < 2*n+2 by omega), twice, raw, List.getD]
    simp [x.1.property, show i/2 < n by omega]
  by_cases hj : i < 2*n+2
  · refine ⟨_,hz n r,fun _ => [false,true][i-2*n]?,fun x => ?_⟩
    simp only [dataIn, pair, List.getElem?_append, List.length_append, twiceLen,
      show [false,true].length = 2 from rfl, x.1.property, if_pos hj, if_neg hi]
  by_cases hk : i < 2*n+2+r
  · let j := i-(2*n+2)
    refine ⟨_,⟨n+j,by unfold j; omega,rfl⟩,some,fun x => ?_⟩
    have he : j < x.2.val.length := by rw [x.2.property]; unfold j; omega
    simp only [dataIn, pair, List.getElem?_append, List.length_append, twiceLen,
      show [false,true].length = 2 from rfl, x.1.property, if_neg hj, raw, List.getD]
    change x.2.val[j]? = _
    simp [List.getElem?_eq_getElem he]
  refine ⟨_,hz n r,fun _ => none,fun x => List.getElem?_eq_none ?_⟩
  rw [din_len]; omega

lemma unary {X : Type} {S : Bank X} {a : X → Bool}
    (h : a ∈ S) (h0 : (fun _ => false) ∈ S) (g : Bool → Bool) :
    Build S 1 {fun x => g (a x)} := by
  have ha : Build S 0 {a} := .done (Set.singleton_subset_iff.mpr h)
  have hb : Build S 0 {fun _ => false} := .done (Set.singleton_subset_iff.mpr h0)
  have he : g = (fun _ => false) ∨ g = (fun _ => true) ∨ g = id ∨ g = Bool.not := by
    cases hf : g false <;> cases ht : g true <;>
      simp [funext_iff,Bool.forall_bool,hf,ht]
  rcases he with rfl|rfl|rfl|rfl
  · exact .done (Set.singleton_subset_iff.mpr h0)
  · exact hb.inv
  · exact .done (Set.singleton_subset_iff.mpr h)
  · exact ha.inv

lemma testAll {X : Type} {S : Bank X} {d c : ℕ} (g : X → Fin d)
    (h : ∀ i, Build S c {fun x => decide (g x = i)}) :
    Build S (d*c) (tests g) := by
  have he := Build.collect Finset.univ (fun i => {fun x => decide (g x = i)}) (fun i _ => h i)
  simpa [tests] using he

def rad (s : Sys) := Finset.univ.sup fun j => (s.2.2.2.1 j).length

lemma bound (s : Sys) (i : ℕ) (j : Fin s.2.1) :
    (s.2.2.2.1 j).foldl move i ≤ i + rad s := by
  have aux (p : PathIdx) (i : ℕ) : p.foldl move i ≤ i+p.length := by
    induction p generalizing i with
    | nil => simp
    | cons a p ih =>
      simp only [List.foldl_cons,List.length_cons]
      have h := ih (move i a)
      have : move i a ≤ i+1 := by
        cases a with
        | none => simp [move]
        | some b => cases b <;> simp [move]; omega
      omega
  exact (aux _ _).trans (Nat.add_le_add_left
    (Finset.le_sup (f := fun j => (s.2.2.2.1 j).length) (Finset.mem_univ j)) _)

def layer (n r : ℕ) (s : Sys) (t l : ℕ) : Bank (Input n r) :=
  {a | ∃ i ∈ Finset.range l, a ∈ tests (fun x => run s (dataIn x) t i)}

def unitCost (s : Sys) := s.1 * (tableCost (Fin s.2.1) (Fin s.1) + 1)
def cost (s : Sys) (t : ℕ) :=
  (t+1)*((2+t*rad s)*unitCost s) + tableCost Bool (Fin s.1)

lemma layers (n r : ℕ) (s : Sys) (t l : ℕ) :
    Build (start n r) ((t+1)*((l+t*rad s)*unitCost s)) (layer n r s t l) := by
  induction t generalizing l with
  | zero =>
    simp only [zero_add,zero_mul,add_zero,one_mul]
    unfold layer
    have h (i : ℕ) : Build (start n r) (unitCost s)
        (tests (fun x => run s (dataIn x) 0 i)) := by
      apply testAll
      intro y
      obtain ⟨a,ha,g,hg⟩ := input_wire n r i
      simp only [run,hg]
      exact (unary ha (hz n r) (fun b => decide (s.2.2.1 (decide (i=0), g b) = y))).mono
        (Set.Subset.refl _) (Set.Subset.refl _) (by omega)
    simpa only [Finset.card_range] using Build.collect (Finset.range l) _ (fun i _ => h i)
  | succ t ih =>
    let S := start n r ∪ layer n r s t (l+rad s)
    have h (i : ℕ) (hi : i ∈ Finset.range l) : Build S (unitCost s)
        (tests (fun x => run s (dataIn x) (t+1) i)) := by
      apply testAll
      intro y
      let u := fun x : Input n r => fun j => run s (dataIn x) t ((s.2.2.2.1 j).foldl move i)
      have hu : ∀ j, tests (fun x => u x j) ⊆ S := by
        intro j a ha
        exact Or.inr ⟨_,Finset.mem_range.mpr ((bound s i j).trans_lt
          (Nat.add_lt_add_right (Finset.mem_range.mp hi) _)), ha⟩
      exact (table (S := S) (Or.inl (hz n r)) u hu
        (fun b => decide (s.2.2.2.2.1 b = y))).mono (Set.Subset.refl _) (Set.Subset.refl _)
          (Nat.le_succ _)
    have he := Build.collect (Finset.range l) _ h
    rw [Finset.card_range] at he
    apply ((ih (l+rad s)).keep.seq he).mono (Set.Subset.refl _) (Set.Subset.refl _)
    rw [Nat.succ_mul t (rad s),show l + (t*rad s+rad s) = l+rad s+t*rad s by omega,
      Nat.succ_mul (t+1)]
    gcongr
    omega

lemma simulate (n r : ℕ) (s : Sys) (t : ℕ) :
    Build (start n r) (cost s t) {fun x => answer s (dataIn x) t} := by
  apply (layers n r s t 2).keep.seq
  let u := fun x : Input n r => fun b : Bool => run s (dataIn x) t (if b then 1 else 0)
  apply table (Or.inl (hz n r)) u _ (fun v => s.2.2.2.2.2 (v false,v true))
  intro b a ha
  exact Or.inr ⟨if b then 1 else 0,by cases b <;> decide,ha⟩
end
end CellSim

namespace QSim
open CellSim
open scoped Classical
noncomputable section
abbrev Bits (m : ℕ) := Fin m → Bool
variable {m : ℕ}

theorem cat (l g : List Gate) (ψ : QState m) :
    runGates m (l++g) ψ = runGates m g (runGates m l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨k,i,j⟩
    simp only [List.cons_append,runGates]
    split_ifs <;> apply ih

def Prog (n : ℕ) (F : QState m → QState m) :=
  ∃ l : List Gate, l.length ≤ n ∧ runGates m l = F

lemma seq {a b : ℕ} {F G : QState m → QState m}
    (h : Prog a F) (g : Prog b G) : Prog (a+b) (fun ψ => G (F ψ)) := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := g
  exact ⟨l++r, by simp; omega, funext (cat l r)⟩

lemma H (t : Fin m) : Prog 1 (applyH t) := by
  exact ⟨[(0,t,0)],le_rfl,by funext ψ; simp [runGates,t.isLt]⟩

lemma CX (a t : Fin m) : Prog 1 (applyCNOT a t) := by
  exact ⟨[(1,a,t)],le_rfl,by funext ψ; simp [runGates,a.isLt,t.isLt]⟩

def z := Complex.exp (Complex.I * Real.pi / 4)
def w (b : Bool) := if b then z else 1

lemma z4 : z^4 = -1 := by
  unfold z
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

lemma zNorm : Complex.normSq z = 1 := by
  have he := congrArg Complex.normSq z4
  simp only [map_pow, Complex.normSq_neg, map_one] at he
  have hn := Complex.normSq_nonneg z
  nlinarith [sq_nonneg (Complex.normSq z - 1),sq_nonneg (Complex.normSq z ^ 2 - 1),
    show (Complex.normSq z ^ 2)^2 = 1^2 by convert he using 1 <;> ring]

lemma Tp (t : Fin m) (n : ℕ) : Prog n (fun ψ v => w (v t)^n * ψ v) := by
  induction n with
  | zero => exact ⟨[],le_rfl,by funext ψ v; simp [runGates]⟩
  | succ n ih =>
    have t1 : Prog 1 (applyT t) :=
      ⟨[(2,t,0)],le_rfl,by funext ψ; simp [runGates,t.isLt]⟩
    convert seq ih t1 using 1
    funext ψ v
    simp only [applyT, w, z, pow_succ]
    split <;> ring

def tog (a t : Fin m) (v : Bits m) := Function.update v t (xor (v t) (v a))
lemma double {a t : Fin m} (ha : a ≠ t) (v : Bits m) : tog a t (tog a t v) = v := by
  simp [tog, Function.update_of_ne ha]

lemma twist {n} {W : Bits m → ℂ} {a t : Fin m} (ha : a ≠ t)
    (h : Prog n (fun ψ v => W v * ψ v)) :
    Prog (1+n+1) (fun ψ v => W (tog a t v) * ψ v) := by
  convert seq (seq (CX a t) h) (CX a t) using 1
  funext ψ v
  change _ = W (tog a t v) * ψ (tog a t (tog a t v))
  rw [double ha]

-- 对目标位施加相位，在两个取值之间的相位比恰为 NAND 对应的符号。
-- 剩余的公共相位模长为 1，后面用测量期望跟踪每个经典可逆步骤。
def phase (a b c : Bool) :=
  w (xor (xor c a) b) * (w (xor c b)^3 * (w (xor c a)^3 * w c^5))

lemma phases {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t) :
    Prog 20 (fun ψ v => phase (v a) (v b) (v t) * ψ v) := by
  have h := seq (seq (seq (Tp t 5) (twist ha (Tp t 3))) (twist hb (Tp t 3)))
    (twist ha (twist hb (Tp t 1)))
  convert h using 1
  funext ψ v
  simp [phase,tog,Function.update_of_ne hb,mul_assoc]

lemma phase_norm (a b : Bool) : Complex.normSq (phase a b false) = 1 := by
  have hw (u) : Complex.normSq (w u) = 1 := by cases u <;> simp [w,zNorm]
  simp only [phase,map_mul,map_pow,hw,one_pow,one_mul]

lemma phase_sign (a b : Bool) :
    phase a b true = (if a && b then 1 else -1) * phase a b false := by
  have h := z4
  cases a <;> cases b <;> norm_num [phase,w] <;>
    ring_nf <;>
    simp [show z^12 = -1 by rw [show 12 = 4*3 by decide, pow_mul,h]; norm_num,
      show z^8 = 1 by rw [show 8 = 4*2 by decide, pow_mul,h]; norm_num,h]

def flipAt (t : Fin m) (B : Bits m → Bool) (v : Bits m) :=
  Function.update v t (xor (v t) (B v))

def D (a b t : Fin m) (ψ : QState m) : QState m :=
  fun v => phase (v a) (v b) (v t) * ψ v

lemma nandGate {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t) (ψ : QState m) (v : Bits m) :
    Complex.normSq (applyH t (D a b t (applyH t ψ)) v) =
      Complex.normSq (ψ (flipAt t (fun u => !(u a && u b)) v)) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  suffices applyH t (D a b t (applyH t ψ)) v =
      phase (v a) (v b) false * ψ (flipAt t (fun u => !(u a && u b)) v) by
    rw [this,map_mul,phase_norm,one_mul]
  simp only [D,applyH,flipAt,Function.update_self,Function.update_idem,
    Function.update_of_ne ha,Function.update_of_ne hb,phase_sign]
  cases hc : v a && v b <;> cases ht : v t <;> norm_num <;>
    field_simp <;> rw [hs] <;> ring

def avg (ψ : QState m) (J : Bits m → ℝ) := ∑ v, Complex.normSq (ψ v) * J v

def Act (n : ℕ) (f : Bits m → Bits m) :=
  ∃ gs : List Gate, gs.length ≤ n ∧
    ∀ ψ J, avg (runGates m gs ψ) J = avg ψ (fun v => J (f v))

lemma actOf {f : Bits m → Bits m} {F : QState m → QState m} {n}
    (hf : Function.Involutive f) (p : Prog n F)
    (he : ∀ ψ v, Complex.normSq (F ψ v) = Complex.normSq (ψ (f v))) : Act n f := by
  obtain ⟨l,hl,rfl⟩ := p
  refine ⟨l,hl,fun ψ J => ?_⟩
  unfold avg
  rw [← Equiv.sum_comp hf.toPerm (fun v => Complex.normSq (ψ v) * J (f v))]
  exact Finset.sum_congr rfl fun v _ => by
    change _ = Complex.normSq (ψ (f v)) * J (f (f v))
    rw [hf v, he]

lemma chain {f g : Bits m → Bits m} {n k} (h : Act n f) (h' : Act k g) :
    Act (n+k) (g ∘ f) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := h'
  exact ⟨a++b, by simp; omega,fun ψ J => by rw [cat,eb,ea];rfl⟩

lemma deliver (a o : Fin m) : ∃ f : Bits m → Bits m, Act 2 f ∧ ∀ v, f v o = v a := by
  by_cases h : a = o
  · exact ⟨id,⟨[],by simp,fun _ _ => rfl⟩,by simp [h]⟩
  have ha : Act 1 (tog a o) := actOf (double h) (CX a o) (fun _ _ => rfl)
  have hb : Act 1 (tog o a) := actOf (double (Ne.symm h)) (CX o a) (fun _ _ => rfl)
  exact ⟨_,chain hb ha,by intro v; simp [tog, Function.update_of_ne (Ne.symm h)]; cases v o <;> cases v a <;> rfl⟩

def put (a b t : Fin m) := flipAt t (fun v => !(v a && v b))

lemma putAct {a b t : Fin m} (ha : a ≠ t) (hb : b ≠ t) : Act 22 (put a b t) := by
  apply actOf _ (seq (seq (H t) (phases ha hb)) (H t)) (nandGate ha hb)
  intro v
  simp [flipAt, Function.update_of_ne ha, Function.update_of_ne hb]

def holds {X : Type} (v : X → Bits m) (p : ℕ) (S : Bank X) :=
  (∀ a ∈ S, ∃ i : Fin m, i.val < p ∧ ∀ x, v x i = a x) ∧
  ∀ i : Fin m, p ≤ i.val → ∀ x, v x i = false

lemma compile {X : Type} {S T : Bank X} {n : ℕ} (o : Fin m)
    (h : Build S n T) (u : X → Bool) (hu : u ∈ T)
    {v : X → Bits m} {p} (hv : holds v p S) (hp : p+n ≤ m) :
    ∃ f, Act (22*n+2) f ∧ ∀ x, f (v x) o = u x := by
  induction h generalizing p v with
  | done h =>
    obtain ⟨i,_,hi⟩ := hv.1 _ (h hu)
    obtain ⟨f,⟨g,hg,eg⟩,hf⟩ := deliver i o
    exact ⟨f,⟨g,by omega,eg⟩,fun x => (hf _).trans (hi x)⟩
  | @add S T n a b ha hb h ih =>
    obtain ⟨i,hi,ei⟩ := hv.1 a ha
    obtain ⟨j,hj,ej⟩ := hv.1 b hb
    let t : Fin m := ⟨p,by omega⟩
    have it : i ≠ t := Fin.ne_of_val_ne (by change i.val ≠ p; omega)
    have jt : j ≠ t := Fin.ne_of_val_ne (by change j.val ≠ p; omega)
    have hn : holds (put i j t ∘ v) (p+1) (insert (negAnd a b) S) := by
      constructor
      · rintro w (rfl|hw)
        · exact ⟨t,Nat.lt_succ_self _,fun x => by
            simp [put,flipAt,hv.2 t le_rfl,ei,ej,negAnd]⟩
        obtain ⟨k,hk,ek⟩ := hv.1 _ hw
        have kt : k ≠ t := Fin.ne_of_val_ne (by change k.val ≠ p; omega)
        exact ⟨k,by omega,fun x => by simp [put,flipAt,Function.update_of_ne kt,ek]⟩
      · intro k hk x
        have kt : k ≠ t := Fin.ne_of_val_ne (by change k.val ≠ p; omega)
        simp [put,flipAt,Function.update_of_ne kt,hv.2 k (by omega)]
    obtain ⟨f,hf,ef⟩ := ih hu hn (by omega)
    rw [show 22*(n+1)+2 = 22+(22*n+2) by omega]
    exact ⟨_,chain (putAct it jt) hf,ef⟩

lemma memWords (r : ℕ) (x : List Bool) : x ∈ words r ↔ x.length = r := by
  simp only [words,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,rfl⟩; simp
  · rintro rfl
    refine ⟨x.get,?_⟩
    rw [← List.ofFn_eq_map, List.ofFn_get]

lemma wordsStep (r : ℕ) (J : List Bool → ℝ) :
    ∑ y ∈ words (r+1), J y =
      ∑ y ∈ words r, (J (y++[false]) + J (y++[true])) := by
  rw [show (∑ y ∈ words r, (J (y++[false]) + J (y++[true]))) =
      ∑ x ∈ (words r ×ˢ (Finset.univ : Finset Bool)), J (x.1++[x.2]) by
        rw [Finset.sum_product]; simp [add_comm]]
  symm
  apply Finset.sum_bij (fun x _ => x.1++[x.2])
  · simp [memWords]
  · rintro ⟨x,b⟩ _ ⟨y,c⟩ _ h
    have e := congrArg List.reverse h
    simp at e
    exact Prod.ext e.2 e.1
  · intro y hy
    rw [memWords] at hy
    induction y using List.reverseRecOn with
    | nil => simp at hy
    | append_singleton y b ih =>
      exact ⟨(y,b), by simpa [memWords] using hy,rfl⟩
  · intros; rfl

lemma wordsZero : words 0 = {[]} := by ext x; simp [memWords]

lemma wc (r : ℕ) : ((words r).card : ℝ) = 2^r := by
  induction r with
  | zero => simp [wordsZero]
  | succ r ih =>
    have h := wordsStep r (fun _ => 1)
    simp [ih] at h
    rw [pow_succ]; linarith

def fill (m : ℕ) (x : List Bool) : Bits m := fun i => x.getD i false
lemma blank (x : List Bool) (i : Fin m) (hi : x.length ≤ i.val) : fill m x i = false := by
  simp [fill,List.getD,List.getElem?_eq_none hi]

lemma snoc (x : List Bool) (i : Fin m) (hi : x.length = i.val) (b : Bool) :
    fill m (x++[b]) = Function.update (fill m x) i b := by
  funext j
  by_cases e : j = i
  · subst j; simp [fill,List.getD,← hi]
  rw [Function.update_of_ne e]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e) with h|h
  · simp [fill,List.getD,List.getElem?_append,hi,h]
  · rw [blank _ _ (by simp; omega), blank _ _ (by omega)]

def toggle (i : Fin m) (v : Bits m) := Function.update v i (!(v i))

lemma splitH (i : Fin m) (ψ : QState m)
    (hz : ∀ v : Bits m, v i = true → ψ v = 0) (J : Bits m → ℝ) :
    avg (applyH i ψ) J =
      avg ψ (fun v => (J (Function.update v i false)+J (Function.update v i true))/2) := by
  have flip : Function.Involutive (toggle i) := fun v => by simp [toggle]
  have he (v) : Complex.normSq (applyH i ψ v) =
      (Complex.normSq (ψ v) + Complex.normSq (ψ (toggle i v))) / 2 := by
    have hw := hz (Function.update v i true) (Function.update_self ..)
    have hr : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
    simp only [applyH,hw,mul_zero,add_zero,map_div₀,hr,toggle]
    cases h : v i
    · simp only [Bool.not_false,hw, map_zero, add_zero]
      rw [← h,Function.update_eq_self]
    · simp [hz v h]
  unfold avg
  simp only [he,add_div,add_mul,Finset.sum_add_distrib]
  rw [← Equiv.sum_comp flip.toPerm
    (fun v => Complex.normSq (ψ (toggle i v)) / 2 * J v)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  change _ + Complex.normSq (ψ (toggle i (toggle i v))) / 2 * J (toggle i v) = _
  rw [flip v]
  cases h : v i
  · simp only [toggle,h,Bool.not_false]
    rw [← h,Function.update_eq_self];ring
  · simp [hz v h]

lemma coins (m n r : ℕ) (h : n+r ≤ m) :
    ∃ l : List Gate, l.length ≤ r ∧ ∀ x : List Bool, x.length = n →
    (∀ i : Fin m, n+r ≤ i.val → ∀ v : Bits m, v i = true →
      runGates m l (init m x) v = 0) ∧
    ∀ J, avg (runGates m l (init m x)) J =
      (∑ y ∈ words r, J (fill m (x++y))) / 2^r := by
  induction r with
  | zero =>
    refine ⟨[],le_rfl,fun x hx => ⟨?_,?_⟩⟩
    · intro i hi v hv
      simp only [runGates,init]
      rw [if_neg]
      intro e
      exact (by decide : true ≠ false) (hv.symm.trans ((e i).trans (blank x i (by omega))))
    intro J
    have e (v : Bits m) : init m x v = if v = fill m x then 1 else 0 := by
      simp [init,fill,funext_iff]
    simp [runGates,avg,e,wordsZero,ite_mul]
  | succ r ih =>
    obtain ⟨g,hg,eg⟩ := ih (by omega)
    let t : Fin m := ⟨n+r,by omega⟩
    obtain ⟨l,hl,el⟩ := H t
    refine ⟨g++l,by simp;omega,fun x hx => ?_⟩
    obtain ⟨hz,ha⟩ := eg x hx
    simp only [cat,el]
    constructor
    · intro i hi v hv
      have hit : i ≠ t := Fin.ne_of_val_ne (by change i.val ≠ n+r; omega)
      have e (b) := hz i (by omega) (Function.update v t b) (by
        rw [Function.update_of_ne hit];exact hv)
      simp [applyH,e]
    intro J
    rw [splitH t _ (hz t le_rfl), ha, wordsStep r (fun y => J (fill m (x++y))),pow_succ]
    rw [← Finset.sum_div, div_div, mul_comm (2:ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    have eq : (x++y).length = t.val := by simp [t,hx,(memWords _ _).mp hy]
    simp only [← List.append_assoc,snoc _ t eq]

lemma circuit (n r k m : ℕ) (hm : n+r+1+k ≤ m)
    (u : Input n r → Bool) (hu : Build (start n r) k {u}) :
    ∃ l : List Gate, l.length ≤ r+22*k+2 ∧ ∀ x : List Bool, ∀ hx : x.length = n,
      accProb m l x = (∑ y ∈ words r,
        if h : y.length = r then (if u (⟨x,hx⟩,⟨y,h⟩) then (1:ℝ) else 0) else 0) / 2^r := by
  let o : Fin m := ⟨0,by omega⟩
  let v := fun x : Input n r => fill m (raw x)
  have hv : holds v (n+r+1) (start n r) := by
    constructor
    · rintro a ⟨i,hi,rfl⟩
      exact ⟨⟨i,by omega⟩,hi,fun _ => rfl⟩
    · intro i hi x
      exact blank _ _ (by rw [raw_len];omega)
  obtain ⟨f,⟨g,hg,eg⟩,hf⟩ := compile o hu u (by simp) hv hm
  obtain ⟨a,ha,ea⟩ := coins m n r (by omega)
  refine ⟨a++g,by simp;omega,fun x hx => ?_⟩
  let J := fun z : Bits m => if z o then (1:ℝ) else 0
  have e : accProb m (a++g) x = avg (runGates m (a++g) (init m x)) J := by
    unfold accProb avg
    simp only [dif_pos (show 0 < m by omega),J,o,mul_ite,mul_one,mul_zero]
  rw [e,cat,eg,(ea x hx).2]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  have hy' := (memWords _ _).mp hy
  rw [dif_pos hy',← hf]
  rfl

-- 每轮枚举所有三元组。每个实际门占用一轮，同轮的其余位置全部禁用。
-- 逆序枚举使生成器可按正序增加计数器并向输出栈压入字段。
def tmpl (s : ℕ) :=
  let loop := (List.range s).reverse
  loop.flatMap fun _ => loop.flatMap fun k => loop.flatMap fun a =>
    loop.map fun b => ((k,a,b) : Gate)
def block (s : ℕ) :=
  let loop := (List.range s).reverse
  loop.flatMap fun k => loop.flatMap fun a => loop.map fun b => ((k,a,b) : Gate)

lemma tlen (s) : (tmpl s).length = s^4 := by
  simp [tmpl, pow_succ, mul_assoc]

def code (w : ℕ) (g : Gate) :=
  bitsOfNat w g.1 ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2

lemma off (w a : ℕ) : bitsOfNat w (a + 2^w) = bitsOfNat w a := by
  unfold bitsOfNat
  apply List.map_congr_left
  intro i hi
  have e : (a+2^w) % 2^w = a % 2^w := by simp
  have he := congrArg (fun v : ℕ => v.testBit i) e
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hi), Bool.true_and, Bool.and_true] using he

def pads (s w : ℕ) (l gs : List Gate) : Prop :=
  ∃ q : List Gate, q.map (code w) = l.map (code w) ∧
    ∀ ψ, runGates s q ψ = runGates s gs ψ

lemma combine {s w} {l g l' g'} (h : pads s w l g) (e : pads s w l' g') :
    pads s w (l++l') (g++g') := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := e
  exact ⟨a++b,by simp [ha,hb],fun ψ => by rw [cat,cat,ea,eb]⟩

lemma skipAll {s w} (hs : s ≤ w) (l : List Gate) : pads s w l [] := by
  refine ⟨l.map (fun g => (g.1,g.2.1+2^w,g.2.2)),?_,?_⟩
  · simp [List.map_map,Function.comp_def,code,off]
  · intro ψ
    induction l with
    | nil => rfl
    | cons a l ih =>
      have h : ¬ a.2.1+2^w < s := by have := Nat.lt_two_pow_self (n := w); omega
      simp only [List.map_cons,runGates,dif_neg h]
      exact ih

lemma singleBlock {s w} (hs : s ≤ w) (hl : 3 ≤ s) (g : Gate) :
    pads s w (block s) [g] := by
  rcases g with ⟨k,a,b⟩
  by_cases h : k < 3 ∧ a < s ∧ (k = 1 → b < s)
  · let j := if k=1 then b else 0
    have e : (k,a,j) ∈ block s := by
      have hj : j < s := by unfold j;split <;> grind
      simp [block,hj,h.2.1,show k<s by omega]
    obtain ⟨l,r,he⟩ := List.append_of_mem e
    have u : pads s w [(k,a,j)] [(k,a,b)] := by
      refine ⟨_,rfl,fun ψ => ?_⟩
      by_cases hk : k=1 <;> simp [j,hk,runGates]
    rw [he]
    simpa using combine (skipAll hs l) (combine u (skipAll hs r))
  · obtain ⟨q,hq,eq⟩ := skipAll hs (block s)
    refine ⟨q,hq,fun ψ => ?_⟩
    rw [eq]
    simp only [runGates]
    split_ifs <;> first | rfl | omega

lemma padList {s w} (hs : s ≤ w) (hl : 3 ≤ s) (gs : List Gate) (h : gs.length ≤ s) :
    ∃ q, encodeGates w (tmpl s) = encodeGates w q ∧ q.length = s^4 ∧
      ∀ ψ, runGates s q ψ = runGates s gs ψ := by
  have aux (l : List ℕ) (g : List Gate) (hg : g.length ≤ l.length) :
      pads s w (l.flatMap (fun _ => block s)) g := by
    induction l generalizing g with
    | nil =>
      have eg : g = [] := List.eq_nil_of_length_eq_zero (by simpa using hg)
      subst g
      exact skipAll hs _
    | cons a l ih =>
      cases g with
      | nil => exact skipAll hs _
      | cons b g => exact combine (singleBlock hs hl b) (ih g (by simpa using hg))
  obtain ⟨q,hq,eq⟩ := aux (List.range s).reverse gs (by simpa)
  change q.map (code w) = (tmpl s).map (code w) at hq
  have he := congrArg List.length hq
  simp only [List.length_map] at he
  refine ⟨q,?_,he.trans (tlen s),eq⟩
  change _ ++ _ ++ ((tmpl s).map (code w)).flatten =
    _ ++ _ ++ (q.map (code w)).flatten
  rw [hq,he]

end
end QSim

namespace PrintCircuit
open Turing.TM2 QSim
open scoped Classical

-- 一组固定的布尔栈。每条指令均有有限控制。
inductive R where
  | inp | out | tmp | acc | work | size | width | l0 | l1 | l2 | l3 | i | j | k
  deriving DecidableEq
instance : Fintype R := ⟨{.inp,.out,.tmp,.acc,.work,.size,.width,.l0,.l1,.l2,.l3,.i,.j,.k}, by
  intro r; cases r <;> simp⟩

open R
abbrev W := List Bool
abbrev St := R → W
abbrev wr (s : St) (a : R) (x : W) := Function.update s a x

inductive C where
  | push (a : R) (b : Bool)
  | skip
  | seq (p q : C)
  | loop (a : R) (carry : Bool) (p q : C)

-- 普通循环弹出一位并按其值分支。进位循环在第一个 0 处写入 1 并退出。
inductive E : C → St → St → ℕ → Prop
  | push {s a b} : E (.push a b) s (wr s a (b::s a)) 1
  | skip {s} : E .skip s s 1
  | seq {p q s u t n k} : E p s u n → E q u t k → E (C.seq p q) s t (n+k)
  | stop {a c p q s} : s a = [] → E (.loop a c p q) s s 1
  | endC {a p q s l} : s a = false::l → E (.loop a true p q) s (wr s a (true::l)) 1
  | step {a c p q s u t l n k b} : s a = b::l → (c = false ∨ b = true) →
      E (if b then p else q) (wr s a l) u n → E (.loop a c p q) u t k →
      E (.loop a c p q) s t (n+k+1)
  | le {p s t n k} : E p s t n → n ≤ k → E p s t k

abbrev Ins (A : Type) := Stmt (fun _ : R => Bool) A (Option Bool)
abbrev Mac (A : Type) := A → Ins A
abbrev Conf (A : Type) := Cfg (fun _ : R => Bool) A (Option Bool)
variable {A : Type}
def go (x : A) : Ins A := .load (fun _ => none) (.goto (fun _ => x))
def test (a : R) (c : Bool) (x y z : A) : Ins A :=
  .pop a (fun _ v => v) (.branch Option.isSome
    (.branch (fun v => v.getD false) (go x)
      (if c then .push a (fun _ => true) (go z) else go y))
    (go z))

-- 从标签 x 到 z 的程序段在大机器中的实现。序列共享中间标签，
-- 循环体的两个出口都返回测试标签。
def matchC (M : Mac A) : C → A → A → Prop
  | .push a b, x, z => M x = .push a (fun _ => b) (go z)
  | .skip, x, z => M x = go z
  | .seq p q, x, z => ∃ y, matchC M p x y ∧ matchC M q y z
  | .loop a c p q, x, z =>
    ∃ y w, M x = test a c y w z ∧ matchC M p y x ∧ matchC M q w x

lemma assemble (p : C) : ∃ (L : Type) (_ : Fintype L) (start : L),
    ∀ (A : Type) (e : L → A) (z : A), ∃ m : L → Ins A, ∀ M : Mac A,
      (∀ i, M (e i) = m i) → matchC M p (e start) z := by
  induction p with
  | skip =>
    exact ⟨Unit,inferInstance,(),fun _ _ z => ⟨fun _ => go z,fun _ h => h ()⟩⟩
  | push a b =>
    exact ⟨Unit,inferInstance,(),fun _ _ z =>
      ⟨fun _ => .push a (fun _ => b) (go z),fun _ h => h ()⟩⟩
  | seq p q hp hq =>
    obtain ⟨L,fl,u,hp⟩ := hp
    obtain ⟨B,fb,v,hq⟩ := hq
    refine ⟨L ⊕ B,inferInstance,.inl u,fun A e z => ?_⟩
    obtain ⟨m,hm⟩ := hp A (fun i => e (.inl i)) (e (.inr v))
    obtain ⟨n,hn⟩ := hq A (fun i => e (.inr i)) z
    exact ⟨Sum.elim m n,fun M h => ⟨_,hm M (fun i => h (.inl i)),hn M (fun i => h (.inr i))⟩⟩
  | loop a c p q hp hq =>
    obtain ⟨L,fl,u,hp⟩ := hp
    obtain ⟨B,fb,v,hq⟩ := hq
    refine ⟨Option (L ⊕ B),inferInstance,none,fun A e z => ?_⟩
    obtain ⟨m,hm⟩ := hp A (fun i => e (some (.inl i))) (e none)
    obtain ⟨n,hn⟩ := hq A (fun i => e (some (.inr i))) (e none)
    let r := test a c (e (some (.inl u))) (e (some (.inr v))) z
    refine ⟨fun i => i.elim r (Sum.elim m n),fun M h => ?_⟩
    exact ⟨_,_,h none,hm M (fun i => h (some (.inl i))),hn M (fun i => h (some (.inr i)))⟩

def atL (x : A) (s : St) : Option (Conf A) := some ⟨some x,none,s⟩
def Reach (M : Mac A) (x z : A) (s t : St) (n : ℕ) :=
  ∃ i ≤ n, (flip bind (step M))^[i] (atL x s) = atL z t

lemma link {M : Mac A} {x y z s u t n k} (a : Reach M x y s u n)
    (b : Reach M y z u t k) : Reach M x z s t (n+k) := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,ei,ej]⟩

lemma sound {p s t n} (h : E p s t n) (M : Mac A) {x z : A}
    (e : matchC M p x z) : Reach M x z s t n := by
  induction h generalizing x z with
  | push | skip =>
    refine ⟨1,le_rfl,?_⟩
    simp only [matchC] at e
    simp [atL,flip,e,go]
  | seq _ _ ih ik =>
    obtain ⟨y,hy,hz⟩ := e
    exact link (ih hy) (ik hz)
  | stop he =>
    obtain ⟨y,w,ex,_,_⟩ := e
    refine ⟨1,le_rfl,?_⟩
    simp [atL,flip,ex,test,go,he]
  | endC he =>
    obtain ⟨y,w,ex,_,_⟩ := e
    refine ⟨1,le_rfl,?_⟩
    simp [atL,flip,ex,test,go,he,wr]
  | @step a c p q s u t l n k b hs hc _ _ ih ik =>
    have last := ik e
    obtain ⟨y,w,ex,ey,ew⟩ := e
    have mid : matchC M (if b then p else q) (if b then y else w) x := by
      cases b <;> assumption
    rw [Nat.add_comm (n+k)]
    refine link ?_ (link (ih mid) last)
    refine ⟨1,le_rfl,?_⟩
    cases b <;> simp_all only [Bool.false_eq_true,or_false] <;>
      simp [atL,flip,test,go,wr, *]
  | le _ h ih =>
    obtain ⟨i,hi,ei⟩ := ih e
    exact ⟨i,hi.trans h,ei⟩

def onlySt (a : R) (l : W) : St := fun b => if b = a then l else []

lemma poly {p : C} {f : W → W} (t : Polynomial ℕ)
    (h : ∀ x, E p (onlySt inp x) (onlySt out (f x)) (t.eval x.length)) : PolyTime f := by
  obtain ⟨L,fl,u,hp⟩ := assemble p
  obtain ⟨m,hm⟩ := hp (Option L) some none
  let M : Mac (Option L) := fun a => a.elim .halt m
  have em := hm M (fun _ => rfl)
  let tm : FinTM2 := { K := R, k₀ := inp, k₁ := out, Γ := fun _ => Bool, Λ := Option L, main := some u, σ := Option Bool, initialState := none, m := M }
  have run (x : W) : Nonempty (TM2OutputsInTime tm (x.map (Equiv.refl Bool).invFun)
      (some ((f x).map (Equiv.refl Bool).invFun)) ((t+1 : Polynomial ℕ).eval x.length)) := by
    obtain ⟨i,hi,ei⟩ := sound (h x) M em
    constructor
    refine {steps := i+1,steps_le_m := by simp [hi],evals_in_steps := ?_}
    change (flip bind (step M))^[i+1] (some (initList tm (x.map id))) =
      some (haltList tm ((f x).map id))
    simp only [List.map_id]
    have hs : some (initList tm x) = atL (some u) (onlySt inp x) := by
      simp [initList,tm,atL]
      rfl
    refine (congrArg ((flip bind (step M))^[i+1]) hs).trans ?_
    rw [Function.iterate_succ_apply',ei]
    change some (⟨none,none,onlySt out (f x)⟩ : Conf (Option L)) = some (haltList tm (f x))
    simp [haltList,tm]
    rfl
  exact ⟨{tm := tm,inputAlphabet := Equiv.refl Bool,outputAlphabet := Equiv.refl Bool, time := t+1,outputsFun := fun x => Classical.choice (run x)},fun _ => (inferInstance : Finite Bool)⟩

lemma E.finish {p s t n t' k} (h : E p s t n) (e : t = t') (c : n ≤ k) :
    E p s t' k := e ▸ h.le c

lemma comm {a b : R} (h : a ≠ b) (s : St) (x y : W) :
    Function.update (Function.update s a x) b y = Function.update (Function.update s b y) a x := by
  funext r
  by_cases e : r = a
  · subst r; simp [h]
  · simp [e,Function.update_apply]

lemma cancel {s : St} {a x} (h : s a = x) : wr s a x = s := by
  subst x; exact Function.update_eq_self ..

def moveTo (a b : R) (f : Bool → Bool) :=
  C.loop a false (.push b (f true)) (.push b (f false))

def dupTo (a b c : R) (f : Bool → Bool) :=
  C.loop a false (C.seq (.push b true) (.push c (f true))) (C.seq (.push b false) (.push c (f false)))

lemma moveE {a b : R} (hab : a ≠ b) (f : Bool → Bool) (s : St) :
    E (moveTo a b f) s (wr (wr s a []) b ((s a).reverse.map f ++ s b)) (2*(s a).length+1) := by
  generalize he : s a = x
  induction x generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,mul_zero,zero_add,
      cancel he,wr,Function.update_eq_self]
    exact .stop he
  | cons d x ih =>
    let t := wr (wr s a x) b (f d :: s b)
    have step : E (if d then C.push b (f true) else C.push b (f false))
        (wr s a x) t 1 := by
      unfold t
      rw [← Function.update_of_ne (Ne.symm hab) x s]
      cases d <;> exact .push
    have ih' := ih t (by simp [t,wr,hab])
    apply (E.step he (Or.inl rfl) step ih').finish
    · simp only [t,wr,Function.update_self]
      rw [← comm hab]
      simp
    · simp; omega

lemma dupE {a b c : R} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Bool → Bool) (s : St) :
    E (dupTo a b c f) s
      (wr (wr (wr s a []) b ((s a).reverse ++ s b)) c ((s a).reverse.map f ++ s c))
      (3*(s a).length+1) := by
  generalize he : s a = x
  induction x generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,mul_zero,zero_add,
      cancel he,wr,Function.update_eq_self]
    exact .stop he
  | cons d x ih =>
    let t := wr (wr (wr s a x) b (d :: s b)) c (f d :: s c)
    have step : E (if d then C.seq (.push b true) (.push c (f true))
        else C.seq (.push b false) (.push c (f false))) (wr s a x) t (1+1) := by
      have h : E (C.seq (.push b d) (.push c (f d))) (wr s a x) _ _ :=
        E.seq E.push E.push
      simp only [wr,Function.update_of_ne (Ne.symm hab),Function.update_of_ne (Ne.symm hac),
        Function.update_of_ne (Ne.symm hbc)] at h
      cases d <;> exact h
    have ih' := ih t (by simp [t,wr,hab,hac])
    apply (E.step he (Or.inl rfl) step ih').finish
    · simp only [t,wr,Function.update_self,Function.update_of_ne hbc]
      rw [← comm hac, ← comm hab]
      simp only [Function.update_idem]
      rw [← comm hbc]
      simp
    · simp; omega

def copyTo (a b : R) (f : Bool → Bool) := C.seq (moveTo a tmp id) (dupTo tmp a b f)

lemma copyE {a b : R} (ha : tmp ≠ a) (hb : tmp ≠ b) (hab : a ≠ b)
    (f : Bool → Bool) (s : St) (hs : s tmp = []) :
    E (copyTo a b f) s (wr s b ((s a).map f ++ s b)) (5*(s a).length+2) := by
  apply ((moveE (Ne.symm ha) id s).seq (dupE ha hb hab f _)).finish
  · simp only [wr,Function.update_self, Function.update_of_ne (Ne.symm ha),
      Function.update_of_ne (Ne.symm hb),Function.update_of_ne (Ne.symm hab),
      Function.update_idem,hs,List.map_id,List.append_nil,List.reverse_reverse]
    rw [comm (Ne.symm ha)]
    simp only [Function.update_idem]
    rw [show Function.update s tmp [] = s from cancel hs,Function.update_eq_self]
  · simp [wr,hs];omega

def clearR (a : R) := C.loop a false .skip .skip
lemma clearE (a : R) (s : St) : E (clearR a) s (wr s a []) (2*(s a).length+1) := by
  generalize he : s a = x
  induction x generalizing s with
  | nil =>
    rw [cancel he]
    exact .stop he
  | cons b l ih =>
    apply (E.step he (Or.inl rfl) (p := .skip) (q := .skip)
      (by simp; exact E.skip) (ih (wr s a l) (by simp [wr]))).finish
    · simp [wr]
    · simp; omega

abbrev ones (n : ℕ) := List.replicate n true
def repeatC (p : C) (a : R) := C.loop a false p p
lemma repStep {s a b l p u v n k} (hs : s a = b::l)
    (h : E p (wr s a l) u n) (h' : E (repeatC p a) u v k) :
    E (repeatC p a) s v (n+k+1) :=
  E.step hs (Or.inl rfl) (by simpa using h) h'

def timesX := repeatC (copyTo inp acc (fun _ => true)) work

lemma timesE (s : St) (ht : s tmp = []) :
    E timesX s (wr (wr s work []) acc (ones ((s work).length * (s inp).length) ++ s acc))
      ((s work).length*(5*(s inp).length+3)+1) := by
  generalize he : s work = x
  induction x generalizing s with
  | nil =>
    rw [cancel he]
    simp only [List.length_nil, Nat.zero_mul, zero_add,ones,List.replicate_zero,List.nil_append,
      wr,Function.update_eq_self]
    exact E.stop he
  | cons b x ih =>
    let t := wr (wr s work x) acc (ones (s inp).length ++ s acc)
    have h : E (copyTo inp acc (fun _ => true)) (wr s work x) t (5*(s inp).length+2) := by
      have e := copyE (a := inp) (b := acc) (by decide) (by decide) (by decide)
        (fun _ => true) (wr s work x) (by exact ht)
      simpa [t,wr,ones,List.map_const'] using e
    have hh := ih t (by exact ht) (by rfl)
    apply (repStep he h hh).finish
    · rw [List.length_cons, Nat.succ_mul x.length]
      funext r
      cases r <;> first | rfl | simp only [t,wr,ones,Function.update_self,
        Function.update_of_ne (show inp ≠ acc by decide),Function.update_of_ne (show inp ≠ work by decide),
        List.replicate_add,List.append_assoc]
    · change 5*(s inp).length + 2 + (x.length * (5*(s inp).length+3)+1)+1 ≤ _
      rw [List.length_cons,Nat.succ_mul x.length];omega

def plusOne : ℕ → C
  | 0 => .skip
  | c+1 => C.seq (plusOne c) (.push work true)

lemma plusE (c : ℕ) (s : St) :
    E (plusOne c) s (wr s work (ones c ++ s work)) (c+1) := by
  induction c with
  | zero =>
    simp [ones,wr]; exact E.skip
  | succ c ih =>
    apply (ih.seq (E.push (a := work) (b := true))).finish
    · simp [wr,ones,List.replicate_succ]
    · omega

def scale : ℕ → C
  | 0 => .skip
  | d+1 => C.seq (scale d) (C.seq timesX (moveTo acc work id))

open Polynomial in
noncomputable def tc (c : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | d+1 => tc c d + (Polynomial.C c * X^d * (5*X+3) + 1 +
      (2*(Polynomial.C c * X^d * X)+1))

lemma scaleE (c d : ℕ) (s : St) (ht : s tmp = []) (ha : s acc = [])
    (hw : s work = ones c) :
    E (scale d) s (wr s work (ones (c*(s inp).length^d))) ((tc c d).eval (s inp).length) := by
  induction d with
  | zero =>
    simp [tc,← hw,wr]
    exact E.skip
  | succ d ih =>
    let u := wr s work (ones (c*(s inp).length^d))
    let v := wr (wr u work []) acc (ones ((u work).length*(u inp).length) ++ u acc)
    have h := timesE u (by exact ht)
    have h' := moveE (a := acc) (b := work) (by decide) id v
    apply (ih.seq (h.seq h')).finish
    · simp [v,u,wr,ha,ones,pow_succ,mul_assoc]
      funext r
      cases r <;> first | rfl | exact ha.symm
    · simp [v,u,wr,ones,ha,tc]

def Pre (s : St) := s tmp = [] ∧ s acc = [] ∧ s work = []

def Makes (p : Polynomial ℕ) (a : R) := ∃ q : C, ∃ t : Polynomial ℕ, ∀ s : St, Pre s →
  E q s (wr s a (ones (p.eval (s inp).length) ++ s a)) (t.eval (s inp).length)

open Polynomial in
lemma makeE (p : Polynomial ℕ) (a : R) (ha : a ≠ inp) (ht : a ≠ tmp)
    (hac : a ≠ acc) (hw : a ≠ work) : Makes p a := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    obtain ⟨m,t,h⟩ := ih
    obtain ⟨n,u,g⟩ := ik
    refine ⟨C.seq m n,t+u,fun s hs => ?_⟩
    let v := wr s a (ones (p.eval (s inp).length) ++ s a)
    have hv : Pre v := by
      simpa [Pre,v,wr,Ne.symm ht,Ne.symm hac,Ne.symm hw] using hs
    apply ((h s hs).seq (g v hv)).finish
    · simp [v,wr,Ne.symm ha,ones,← List.append_assoc,add_comm]
    · simp [v,wr,Ne.symm ha]
  | monomial d c =>
    refine ⟨C.seq (plusOne c) (C.seq (scale d) (moveTo work a id)),
      (Polynomial.C c+1)+(tc c d+(2*(Polynomial.C c*X^d)+1)),fun s hs => ?_⟩
    obtain ⟨h1,h2,h3⟩ := hs
    let u := wr s work (ones c ++ s work)
    have he := scaleE c d u (by exact h1) (by exact h2)
      (by simp [u,wr,h3])
    let v := wr u work (ones (c*(u inp).length^d))
    have hv := moveE (Ne.symm hw) id v
    apply ((plusE c s).seq (he.seq hv)).finish
    · simp [v,u,wr,hw,ones,Polynomial.eval_monomial]
      rw [show Function.update s work [] = s from cancel h3]
    · simp [v,u,wr,ones]

def carry (a : R) := C.loop a true (.push tmp false) .skip
def inc (a : R) := C.seq (carry a) (moveTo tmp a id)

lemma bitsNext (w d : ℕ) : bitsOfNat (w+1) d =
    decide (d % 2 = 1) :: bitsOfNat w (d/2) := by
  unfold bitsOfNat
  rw [List.range_succ_eq_map]
  simp [List.map_map,Function.comp_def,Nat.testBit_succ,Nat.testBit_zero]

lemma carryE {a : R} (h : tmp ≠ a) (w d : ℕ) (s : St) (hs : s a = bitsOfNat w d) :
    ∃ r ≤ w, ∃ l, List.replicate r false ++ l = bitsOfNat w (d+1) ∧
      E (carry a) s (wr (wr s a l) tmp (List.replicate r false ++ s tmp)) (2*w+1) := by
  induction w generalizing d s with
  | zero =>
    have e : s a = [] := hs
    exact ⟨0,le_rfl,[],rfl,by rw [cancel e];simp [wr];exact E.stop e⟩
  | succ w ih =>
    rw [bitsNext] at hs ⊢
    by_cases he : d%2 = 1
    · simp only [he,decide_true] at hs
      let t := wr (wr s a (bitsOfNat w (d/2))) tmp (false::s tmp)
      obtain ⟨r,hr,l,hl,eh⟩ := ih (d/2) t (by simp [t,wr,Ne.symm h])
      refine ⟨r+1,by omega,l,?_,?_⟩
      · rw [List.replicate_succ,List.cons_append,hl,
          show (d+1)/2 = d/2+1 by omega,decide_eq_false (by omega : ¬(d+1)%2=1)]
      have ep : E (.push tmp false) (wr s a (bitsOfNat w (d/2))) t 1 := by
        simpa only [t,wr,Function.update_of_ne h] using
          (E.push (s := wr s a (bitsOfNat w (d/2))) (a := tmp) (b := false))
      apply (E.step (c := true) (p := .push tmp false) (q := .skip) hs (Or.inr rfl) ep eh).finish
      · simp only [t,wr,Function.update_self]
        rw [← comm (Ne.symm h),Function.update_idem,Function.update_idem,
          List.replicate_add,List.append_assoc]
        rfl
      · omega
    · simp only [decide_eq_false he] at hs
      refine ⟨0,Nat.zero_le _,true::bitsOfNat w (d/2),?_,?_⟩
      · simp [show (d+1)/2 = d/2 by omega,show (d+1)%2=1 by omega]
      · apply (E.endC (p := .push tmp false) (q := .skip) hs).finish
        · simp only [List.replicate_zero,List.nil_append,wr]
          rw [comm (Ne.symm h),Function.update_eq_self]
        · omega

lemma incE {a : R} (h : tmp ≠ a) (w d : ℕ) (s : St) (ht : s tmp = [])
    (hs : s a = bitsOfNat w d) :
    E (inc a) s (wr s a (bitsOfNat w (d+1))) (4*w+2) := by
  obtain ⟨r,hr,l,hl,eh⟩ := carryE h w d s hs
  apply (eh.seq (moveE h id _)).finish
  · simp only [wr,ht,Function.update_self,Function.update_idem,
      Function.update_of_ne (Ne.symm h),List.append_nil,List.reverse_replicate,List.map_id,hl]
    rw [comm (Ne.symm h),Function.update_idem,show Function.update s tmp [] = s from cancel ht]
  · simp [wr,ht];omega

def frame (s : St) (a b : R) (x y z : W) := wr (wr (wr s a x) b y) out z
-- 栈 a 记录剩余轮数，栈 b 保存当前索引的低位优先二进制表示。
def enumC (a b : R) (p : C) :=
  C.seq (copyTo size a id) (C.seq (copyTo width b (fun _ => false)) (C.seq (.push b false)
    (C.seq (repeatC (C.seq p (inc b)) a) (clearR b))))
def batch (n : ℕ) (f : ℕ → W) := (List.range n).reverse.flatMap f

def ecost (n w t : ℕ) :=
  (5*n+2) + ((5*w+2) + (1 + ((n*(t+(4*(w+1)+2)+1)+1) + (2*(w+1)+1))))

structure Separated (a b : R) : Prop where
  oa : out ≠ a
  ob : out ≠ b
  ta : tmp ≠ a
  tb : tmp ≠ b
  sa : size ≠ a
  wb : width ≠ b
  wa : width ≠ a
  ab : a ≠ b

set_option maxHeartbeats 1200000 in
lemma enumE {a b : R} (hd : Separated a b) {p : C} (s : St) (n w t : ℕ)
    (hs : (s size).length = n) (hw : (s width).length = w)
    (ht : s tmp = []) (ha : s a = []) (hb : s b = []) (f : ℕ → W)
    (h : ∀ d x z, E p (frame s a b x (bitsOfNat (w+1) d) z)
      (frame s a b x (bitsOfNat (w+1) d) (f d ++ z)) t) :
    E (enumC a b p) s (wr s out (batch n f ++ s out)) (ecost n w t) := by
  let F := fun x d => frame s a b x (bitsOfNat (w+1) d)
  have get (x d z) : F x d z a = x := by
    simp [F,frame,wr,Ne.symm hd.oa,hd.ab]
  have getB (x d z) : F x d z b = bitsOfNat (w+1) d := by
    simp [F,frame,wr,Ne.symm hd.ob]
  have loop (x : W) (d : ℕ) (z : W) :
      E (repeatC (C.seq p (inc b)) a) (F x d z)
        (F [] (d+x.length) (((List.range' d x.length).reverse.flatMap f) ++ z))
        (x.length*(t+(4*(w+1)+2)+1)+1) := by
    induction x generalizing d z with
    | nil =>
      simp only [List.length_nil, Nat.zero_mul,zero_add,add_zero,List.range'_zero,
        List.reverse_nil,List.flatMap_nil,List.nil_append]
      exact E.stop (get _ _ _)
    | cons v x ih =>
      have e0 : wr (F (v::x) d z) a x = F x d z := by
        unfold F frame wr
        rw [← comm (Ne.symm hd.oa), ← comm hd.ab, Function.update_idem]
      have e1 : E (C.seq p (inc b)) (wr (F (v::x) d z) a x)
          (F x (d+1) (f d ++ z)) (t+(4*(w+1)+2)) := by
        rw [e0]
        apply ((h d x z).seq (incE hd.tb (w+1) d (F x d (f d ++ z))
          (by simp [F,frame,wr,hd.ta,hd.tb,ht]) (getB ..))).finish
        · unfold F frame wr
          rw [← comm (Ne.symm hd.ob),Function.update_idem]
        · exact le_rfl
      apply (repStep (get _ _ _) e1 (ih (d+1) (f d++z))).finish
      · rw [List.length_cons,List.range'_succ]
        simp [show d+1+x.length = d+(x.length+1) by omega]
      · rw [List.length_cons,Nat.succ_mul x.length];omega
  have e0 : E (copyTo size a id) s (wr s a (s size)) (5*n+2) := by
    simpa [ha,hs] using copyE (by decide : tmp ≠ size) hd.ta hd.sa id s ht
  let u := wr s a (s size)
  let v := wr u b (List.replicate w false)
  have e1 : E (copyTo width b (fun _ => false)) u v (5*w+2) := by
    have e := copyE (by decide : tmp ≠ width) hd.tb hd.wb (fun _ => false) u
      (by simp [u,wr,hd.ta,ht])
    simpa [u,v,wr,hd.wa,Ne.symm hd.ab,hb,hw,List.map_const'] using e
  have e2 : E (.push b false) v (F (s size) 0 (s out)) 1 := by
    apply (E.push (a := b) (b := false) (s := v)).finish
    · have ez : bitsOfNat (w+1) 0 = false :: List.replicate w false := by
        simp [bitsOfNat,List.map_const',List.replicate_succ]
      unfold F frame
      rw [ez]
      simp only [v,u,wr,Function.update_self,Function.update_idem]
      rw [← comm hd.ob,← comm hd.oa,Function.update_eq_self]
    · exact le_rfl
  have e3 := loop (s size) 0 (s out)
  rw [hs,zero_add,← List.range_eq_range'] at e3
  have e4 := clearE b (F [] n (batch n f ++ s out))
  rw [getB,show (bitsOfNat (w+1) n).length = w+1 by simp [bitsOfNat]] at e4
  apply (e0.seq (e1.seq (e2.seq (e3.seq e4)))).finish
  · unfold F frame wr
    rw [← comm (Ne.symm hd.ob),Function.update_idem,
      show Function.update s a [] = s from cancel ha, show Function.update s b [] = s from cancel hb]
  · exact le_rfl

def send := C.seq (copyTo k out id) (C.seq (copyTo j out id) (copyTo i out id))
def sendTime (w : ℕ) := (5*w+2)+((5*w+2)+(5*w+2))

lemma sendE (s : St) (w a b c : ℕ) (ht : s tmp = []) (hi : s i = bitsOfNat w a)
    (hj : s j = bitsOfNat w b) (hk : s k = bitsOfNat w c) :
    E send s (wr s out (code w (a,b,c) ++ s out)) (sendTime w) := by
  have h (r : R) (hr : tmp ≠ r) (ho : r ≠ out) (v : St) (h : v tmp = []) :=
    copyE hr (by decide : tmp ≠ out) ho id v h
  have h1 := h k (by decide) (by decide) s ht
  let t := wr s out ((s k).map id ++ s out)
  have h2 := h j (by decide) (by decide) t ht
  let u := wr t out ((t j).map id ++ t out)
  have h3 := h i (by decide) (by decide) u ht
  apply (h1.seq (h2.seq h3)).finish
  · simp [t,u,wr,hi,hj,hk,code]
  · simp [t,u,wr,hi,hj,hk,sendTime,bitsOfNat]

def emit := enumC l0 work (enumC l1 i (enumC l2 j (enumC l3 k send)))
def pay (n w : ℕ) := ecost n w (ecost n w (ecost n w (ecost n w (sendTime (w+1)))))

lemma framed {s a b x y z p l t}
    (h : E p (frame s a b x y z)
      (wr (frame s a b x y z) out (l ++ frame s a b x y z out)) t) :
    E p (frame s a b x y z) (frame s a b x y (l ++ z)) t := by
  simpa only [frame,wr,Function.update_idem,Function.update_self] using h

def allBits (n w : ℕ) :=
  batch n fun _ => batch n fun d => batch n fun e => batch n fun f => code (w+1) (d,e,f)

lemma allBits_eq (n w : ℕ) :
    ((tmpl n).map (code (w+1))).flatten = allBits n w := by
  rw [← List.flatMap_def]
  simp only [tmpl,allBits,batch,List.flatMap_assoc,List.flatMap_map]

def prep (x : W) (n w : ℕ) := wr (wr (onlySt inp x) size (ones n)) width (ones w)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1400000 in
lemma emitE (x : W) (n w : ℕ) :
    E emit (prep x n w) (wr (prep x n w) out (allBits n w)) (pay n w) := by
  have hs : (prep x n w size).length = n := List.length_replicate ..
  have hw : (prep x n w width).length = w := List.length_replicate ..
  have e : allBits n w = allBits n w ++ prep x n w out := (List.append_nil _).symm
  rw [e]
  unfold emit allBits pay
  refine enumE (a := l0) (b := work) (by constructor <;> decide) _ n w _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hs
  · exact hw
  · rfl
  · rfl
  · rfl
  intro d l z
  apply framed
  refine enumE (a := l1) (b := i) (by constructor <;> decide) _ n w _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hs
  · exact hw
  · rfl
  · rfl
  · rfl
  intro a l' z'
  apply framed
  refine enumE (a := l2) (b := j) (by constructor <;> decide) _ n w _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hs
  · exact hw
  · rfl
  · rfl
  · rfl
  intro b l'' z''
  apply framed
  refine enumE (a := l3) (b := k) (by constructor <;> decide) _ n w _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact hs
  · exact hw
  · rfl
  · rfl
  · rfl
  intro c l''' z'''
  apply framed
  exact sendE _ _ _ _ _ rfl rfl rfl rfl

def finishUp := C.seq (.push out false) (C.seq (moveTo width out id) (C.seq (clearR size) (clearR inp)))

def bitsOut (n : ℕ) := encodeGates (n^4+1) (tmpl n)

lemma finishE (x : W) (n : ℕ) :
    E finishUp (wr (prep x n (n^4)) out (allBits n (n^4))) (onlySt out (bitsOut n))
      (1+((2*n^4+1)+((2*n+1)+(2*x.length+1)))) := by
  let v := wr (prep x n (n^4)) out (allBits n (n^4))
  let u := wr v out (false :: v out)
  have h1 := moveE (a := width) (b := out) (by decide) id u
  let t := wr (wr u width []) out ((u width).reverse.map id ++ u out)
  have h2 := clearE size t
  have h3 := clearE inp (wr t size [])
  apply ((E.push (s := v) (a := out) (b := false)).seq (h1.seq (h2.seq h3))).finish
  · funext r
    cases r <;> first | rfl | skip
    change (ones (n^4)).reverse.map id ++ (false :: allBits n (n^4)) = bitsOut n
    simp only [bitsOut,ones,encodeGates,tlen,← allBits_eq,List.reverse_replicate,List.map_id]
    rw [List.append_assoc]
    rfl
  · change 1+((2*(ones (n^4)).length+1)+((2*(ones n).length+1)+(2*x.length+1))) ≤ _
    simp [ones]

noncomputable def pCost (n w t : Polynomial ℕ) :=
  (5*n+2) + ((5*w+2) + (1 + ((n*(t+(4*(w+1)+2)+1)+1) + (2*(w+1)+1))))

lemma eval_pCost (n w t : Polynomial ℕ) (x : ℕ) :
    (pCost n w t).eval x = ecost (n.eval x) (w.eval x) (t.eval x) := by
  simp [pCost,ecost]

noncomputable def pPay (n w : Polynomial ℕ) :=
  let t := 5*(w+1)+2
  pCost n w (pCost n w (pCost n w (pCost n w (t+(t+t)))))

lemma eval_pPay (n w : Polynomial ℕ) (x : ℕ) :
    (pPay n w).eval x = pay (n.eval x) (w.eval x) := by
  simp [pPay,eval_pCost,pay,sendTime]

lemma printer (p : Polynomial ℕ) : PolyTime (fun x => bitsOut (p.eval x.length)) := by
  obtain ⟨a,t,ha⟩ := makeE p size (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,u,hb⟩ := makeE (p^4) width (by decide) (by decide) (by decide) (by decide)
  apply poly (p := C.seq a (C.seq b (C.seq emit finishUp)))
    (t+(u+(pPay p (p^4)+(1+((2*p^4+1)+((2*p+1)+(2*Polynomial.X+1)))))))
  intro x
  let n := p.eval x.length
  let v := wr (onlySt inp x) size (ones n)
  have e1 : E a (onlySt inp x) v (t.eval x.length) := by
    have e := ha (onlySt inp x) ⟨rfl,rfl,rfl⟩
    change E a _ (wr (onlySt inp x) size (ones n ++ [])) (t.eval x.length) at e
    rwa [List.append_nil] at e
  have e2 : E b v (prep x n (n^4)) (u.eval x.length) := by
    have e := hb v ⟨rfl,rfl,rfl⟩
    change E b v (wr v width (ones ((p^4).eval x.length) ++ [])) (u.eval x.length) at e
    rw [List.append_nil,Polynomial.eval_pow] at e
    exact e
  apply (e1.seq (e2.seq ((emitE x n (n^4)).seq (finishE x n)))).le
  simp [n,eval_pPay]

end PrintCircuit

namespace Inclusion
open CellSim QSim PrintCircuit
open scoped Classical
noncomputable section

def votes (f : List Bool → List Bool) (r : ℕ) (x : List Bool) :=
  ((words r).filter fun y => f (pair x y) = [true]).card

lemma ratio {L : Prop} {f : List Bool → List Bool} {r : ℕ} {x : List Bool}
    (h : 2 * 2^r ≤ 3 * ((words r).filter fun y => (f (pair x y) = [true]) ↔ L).card) :
    (L → (2:ℝ)/3 ≤ (votes f r x : ℝ)/2^r) ∧
    (¬ L → (votes f r x : ℝ)/2^r ≤ 1/3) := by
  have hr : (0:ℝ) < 2^r := by positivity
  unfold votes
  constructor
  · intro l
    simp only [l,iff_true] at h
    rw [div_le_div_iff₀ (by norm_num) hr,mul_comm _ (3:ℝ)]
    exact_mod_cast h
  · intro l
    simp only [l,iff_false] at h
    have hw : (words r).card = 2^r := by exact_mod_cast wc r
    have he := Finset.card_filter_add_card_filter_not (s := words r)
      (fun y => f (pair x y) = [true])
    rw [div_le_div_iff₀ hr (by norm_num),one_mul]
    exact_mod_cast (show ((words r).filter fun y => f (pair x y) = [true]).card * 3 ≤ 2^r by omega)

def capacity (s : Sys) (T p : Polynomial ℕ) :=
  let t := T.comp (2*Polynomial.X+2+p)
  let k := (t+1)*((2+t*Polynomial.C (rad s))*Polynomial.C (unitCost s)) +
      Polynomial.C (tableCost Bool (Fin s.1))
  Polynomial.X+p+22*k+3

lemma capEval (s : Sys) (T p : Polynomial ℕ) (n : ℕ) :
    (capacity s T p).eval n = n+p.eval n+22*cost s (T.eval (2*n+2+p.eval n))+3 := by
  simp [capacity,Polynomial.eval_comp,cost]

lemma fourth (m : ℕ) : m ≤ m^4+1 := by
  have e := Nat.le_self_pow (by decide : 4 ≠ 0) m
  omega

lemma uniform {f : List Bool → List Bool} (s : Sys) (T : Polynomial ℕ)
    (hf : ∀ x, answer s x (T.eval x.length) = true ↔ f x = [true])
    (n r m : ℕ) (hm : m = n+r+22*cost s (T.eval (2*n+2+r))+3) :
    ∃ q : List Gate, bitsOut m = encodeGates (m^4+1) q ∧ q.length = m^4 ∧
      ∀ x : List Bool, x.length = n → accProb m q x = (votes f r x : ℝ) / 2^r := by
  let t := T.eval (2*n+2+r)
  let u : Input n r → Bool := fun z => answer s (dataIn z) t
  change m = n+r+22*cost s t+3 at hm
  obtain ⟨l,hl,el⟩ := circuit n r (cost s t) m (by omega) u (simulate n r s t)
  obtain ⟨q,hq,hq',eq⟩ := padList (fourth m) (by omega) l (by omega)
  refine ⟨q,hq,hq',fun x hx => ?_⟩
  have ea : accProb m q x = accProb m l x := by simp only [accProb,eq]
  rw [ea,el x hx]
  congr 1
  unfold votes
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro y hy
  have ey := (memWords _ _).mp hy
  rw [dif_pos ey]
  let z : Input n r := (⟨x,hx⟩,⟨y,ey⟩)
  have h := hf (dataIn z)
  rw [din_len] at h
  exact if_congr h rfl rfl

theorem incl (L : Lang) (h : InBPP L) : InBQP L := by
  obtain ⟨f,p,hf,he⟩ := h
  obtain ⟨s,T,hT⟩ := machineSys hf
  let c := capacity s T p
  have H (n : ℕ) := uniform s T hT n (p.eval n) (c.eval n) (capEval s T p n)
  choose q hq hlen hprob using H
  refine ⟨_,fun n => c.eval n,q,c^4,printer c,?_,?_,?_⟩
  · intro n
    simp only [List.length_replicate,Polynomial.eval_pow]
    exact hq n
  · intro n
    simp only [Polynomial.eval_pow,hlen]
    exact ⟨by unfold c; rw [capEval];omega, fourth _, Nat.le_succ _⟩
  · intro x
    rw [hprob x.length x rfl]
    exact ratio (f := f) (x := x) (r := p.eval x.length) (he x)
end
end Inclusion

theorem OMA.solution : type_of% @OMA.S_tcs500_0036_bpp_versus_bqp.main :=
  ⟨Inclusion.incl, CellSim.strict⟩

