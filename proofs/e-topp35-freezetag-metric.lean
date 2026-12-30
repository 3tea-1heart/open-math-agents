import OMAStatements.S_e_topp35_freezetag_metric
import Mathlib

/- 
每轮让每个已醒机器人依次唤醒一批近邻。只比较二进制位数。
若某一批不足 k 个，所有球中剩余的机器人都很少，此时用最优调度
在短时间段内能唤醒的机器人数量来估计剩余轮数。

下面的栈程序模拟及一元算术引理改编自工作区 prg-ac0-parity 的
Prg.Machine 部分。本文件只依赖上游声明与 Mathlib。
-/
noncomputable section
open Finset OMA.S_e_topp35_freezetag_metric
namespace Freeze
def lead (x : List Bool) := (x.takeWhile id).length
namespace Machine
open Turing
abbrev L := List Bool
abbrev Mem := ℕ → L
abbrev Pred := Option Bool → Bool
inductive Cmd where
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | test (i : ℕ) (p : Pred) (a b : Cmd)
  | seq (a b : Cmd)
  | loop (i : ℕ) (a : Cmd)

open Cmd Function
inductive Run : Cmd → Mem → Mem → ℕ → Prop
  | push (s : Mem) (i b) : Run (.push i b) s (update s i (b :: s i)) 1
  | pop (s : Mem) (i) : Run (.pop i) s (update s i (s i).tail) 1
  | yes {i : ℕ} {p : Pred} {a b : Cmd} {s u : Mem} {n : ℕ} (h : p (s i).head? = true) (r : Run a s u n) :
      Run (.test i p a b) s u (n+1)
  | no {i : ℕ} {p : Pred} {a b : Cmd} {s u : Mem} {n : ℕ} (h : p (s i).head? = false) (r : Run b s u n) :
      Run (.test i p a b) s u (n+1)
  | seq {a b s v u n m} (r : Run a s v n) (t : Run b v u m) :
      Run (.seq a b) s u (n+m+1)
  | done {i a} {s : Mem} (h : s i = []) : Run (.loop i a) s s 1
  | step {i a} {s v u : Mem} {n m} (h : s i ≠ []) (r : Run a s v n)
      (t : Run (.loop i a) v u m) : Run (.loop i a) s u (n+m+1)
  | mono {a s v n m} (r : Run a s v n) (h : n ≤ m) : Run a s v m

def limit : Cmd → ℕ
  | .push i _ | .pop i => i
  | .test i _ a b => max i (max (limit a) (limit b))
  | .seq a b => max (limit a) (limit b)
  | .loop i a => max i (limit a)

abbrev Code := List Cmd

open scoped Classical in
def points : Cmd → Code → Finset Code
  | .push i b, k => {push i b :: k}
  | .pop i, k => {pop i :: k}
  | .test i p a b, k => insert (test i p a b :: k) (points a k ∪ points b k)
  | .seq a b, k => insert (seq a b :: k) (points a (b::k) ∪ points b k)
  | .loop i a, k => insert (loop i a :: k) (points a (loop i a :: k))

theorem here (a : Cmd) (k : Code) : a::k ∈ points a k := by
  classical
  cases a <;> simp [points]

variable (N : ℕ) (P : Finset Code)
abbrev K (N : ℕ) := Fin (N+1)
abbrev Z (N : ℕ) := fun _ : K N => Bool
abbrev Conf := TM2.Cfg (Z N) P (Option Bool)
abbrev St := TM2.Stmt (Z N) P (Option Bool)
def atReg (i : ℕ) : K N := Fin.ofNat _ i
theorem atReg_eq {i : ℕ} (h : i ≤ N) : (atReg N i).val = i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

open scoped Classical in
def loc (k : Code) : Option P := if h : k ∈ P then some ⟨k,h⟩ else none
def conf (k : Code) (s : Mem) : Conf N P := ⟨loc P k,none,fun i => s i.val⟩

def jump (k : Code) : St N P :=
  .load (fun _ => none) (match loc P k with
    | some l => .goto (fun _ => l)
    | none => .halt)
def instr : Code → St N P
  | [] => .halt
  | .push i b :: k => .push (atReg N i) (fun _ => b) (jump N P k)
  | .pop i :: k => .pop (atReg N i) (fun _ _ => none) (jump N P k)
  | .test i p a b :: k => .peek (atReg N i) (fun _ x => x)
      (.branch p (jump N P (a::k)) (jump N P (b::k)))
  | .seq a b :: k => jump N P (a::b::k)
  | .loop i a :: k => .peek (atReg N i) (fun _ x => x)
      (.branch Option.isSome (jump N P (a :: loop i a :: k)) (jump N P k))
def prog (l : P) := instr N P l.val

def advance : Option (Conf N P) → Option (Conf N P) := flip bind (TM2.step (prog N P))
def Goes (x y : Conf N P) (n : ℕ) :=
  ∃ j ≤ n, (advance N P)^[j] (some x) = some y
variable {N P}
theorem Goes.one {x y : Conf N P} (h : TM2.step (prog N P) x = some y) : Goes N P x y 1 :=
  ⟨1,le_rfl,h⟩
theorem Goes.thenGo {x y z : Conf N P} {n m : ℕ} (h : Goes N P x y n) (g : Goes N P y z m) :
    Goes N P x z (n+m) := by
  obtain ⟨i,hi,hx⟩ := h
  obtain ⟨j,hj,hy⟩ := g
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,hx,hy]⟩
theorem Goes.mono {x y : Conf N P} {n m : ℕ} (h : Goes N P x y n) (hm : n ≤ m) :
    Goes N P x y m := by
  obtain ⟨i,hi,hx⟩ := h
  exact ⟨i,hi.trans hm,hx⟩

theorem jump_ok (k : Code) (x : Option Bool) (s : Mem) :
    TM2.stepAux (jump N P k) x (fun i => s i.val) = conf N P k s := by
  unfold jump conf
  cases loc P k <;> rfl

theorem upd_eq {i : ℕ} (hi : i ≤ N) (s : Mem) (v : L) :
    update (fun j : K N => s j.val) (atReg N i) v =
      fun j => update s i v j.val := by
  funext j
  by_cases h : j = atReg N i
  · subst j; simp [atReg_eq N hi]
  · have hj : j.val ≠ i := fun e => h (Fin.ext (e.trans (atReg_eq N hi).symm))
    rw [update_of_ne h, update_of_ne hj]

theorem first {k : Code} {v : Conf N P} {s : Mem}
    (hk : k ∈ P) (h : TM2.stepAux (instr N P k) none (fun j => s j.val) = v) :
    Goes N P (conf N P k s) v 1 := by
  apply Goes.one
  simp only [conf,loc,dif_pos hk,TM2.step,prog,h]

theorem loopTest {i : ℕ} {a : Cmd} {k : Code} {s : Mem}
    (hk : loop i a :: k ∈ P) (hi : i ≤ N) :
    Goes N P (conf N P (loop i a :: k) s)
      (conf N P (if s i = [] then k else a :: loop i a :: k) s) 1 := by
  apply first hk
  simp only [instr, TM2.stepAux, atReg_eq N hi, jump_ok]
  cases s i <;> simp

-- 每个控制点用剩余指令表标识。程序只访问 points 中的控制点和 limit 以内的栈。
theorem simulation {c : Cmd} {s v : Mem} {m : ℕ} (h : Run c s v m)
    (hn : limit c ≤ N) (k : Code) (hk : points c k ⊆ P) :
    Goes N P (conf N P (c::k) s) (conf N P k v) m := by
  classical
  induction h generalizing k with
  | push s i b =>
    apply first (hk (here _ _))
    change i ≤ N at hn
    simp only [instr,TM2.stepAux,atReg_eq N hn,upd_eq hn, jump_ok]
  | pop s i =>
    apply first (hk (here _ _))
    change i ≤ N at hn
    simp only [instr,TM2.stepAux,atReg_eq N hn,upd_eq hn, jump_ok]
  | @yes i p a b s u n h _ ih =>
    have h₀ := hk (here _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    have H : Goes N P (conf N P (test i p a b::k) s) (conf N P (a::k) s) 1 := by
      apply first h₀
      simp only [instr,TM2.stepAux,atReg_eq N hn.1,h,cond_true,jump_ok]
    exact (H.thenGo (ih hn.2.1 k hk.2.1)).mono (by omega)
  | @no i p a b s u n h _ ih =>
    have h₀ := hk (here _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    have H : Goes N P (conf N P (test i p a b::k) s) (conf N P (b::k) s) 1 := by
      apply first h₀
      simp only [instr,TM2.stepAux,atReg_eq N hn.1,h,cond_false,jump_ok]
    exact (H.thenGo (ih hn.2.2 k hk.2.2)).mono (by omega)
  | @seq a b s v u n m _ _ ih jh =>
    have H : Goes N P (conf N P (seq a b::k) s) (conf N P (a::b::k) s) 1 :=
      first (hk (here _ _)) (jump_ok _ _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    exact ((H.thenGo (ih hn.1 _ hk.2.1)).thenGo (jh hn.2 _ hk.2.2)).mono (by omega)
  | @done i a s h =>
    have h' := loopTest (s := s) (hk (here _ _)) (le_trans (le_max_left _ _) hn)
    rwa [if_pos h] at h'
  | @step i a s v u n m h _ _ ih jh =>
    have H := loopTest (s := s) (hk (here _ _)) (le_trans (le_max_left _ _) hn)
    rw [if_neg h] at H
    have hk' : points a (loop i a :: k) ⊆ P := by
      simp only [points,insert_subset_iff] at hk
      exact hk.2
    exact ((H.thenGo (ih (le_trans (le_max_right _ _) hn) _ hk')).thenGo
      (jh hn k hk)).mono (by omega)
  | mono _ h ih => exact (ih hn k hk).mono h

open scoped Classical in
def labels (c : Cmd) := insert ([] : Code) (points c [])
theorem entry (c : Cmd) : [c] ∈ labels c := by
  classical
  exact mem_insert_of_mem (here c [])

def machine (c : Cmd) : FinTM2 where
  K := K (limit c + 1)
  k₀ := 0
  k₁ := 1
  Γ := Z (limit c + 1)
  Λ := ↥(labels c)
  main := ⟨[c],entry c⟩
  σ := Option Bool
  initialState := none
  m := prog (limit c + 1) (labels c)

def single (i : ℕ) (x : L) : Mem := fun j => if j = i then x else []

theorem poly (f : L → L) (c : Cmd) (p : Polynomial ℕ)
    (h : ∀ x, Run c (single 0 x) (single 1 (f x)) (p.eval x.length)) : PolyTime f := by
  classical
  let N := limit c + 1
  let P := labels c
  have hlast : [] ∈ P := mem_insert_self _ _
  have he (x : L) : initList (machine c) x = conf N P [c] (single 0 x) := by
    simp only [initList,conf,loc,dif_pos (show [c] ∈ P from entry c)]
    congr 1
    funext i
    change K N at i
    by_cases hi : i = 0
    · subst i; rfl
    · simp [machine,hi,single,N,show i.val ≠ 0 from fun h => hi (Fin.ext h)]
  have hh (x : L) : TM2.step (prog N P) (conf N P [] (single 1 x)) =
      some (haltList (machine c) x) := by
    simp only [conf,loc,dif_pos hlast,TM2.step,prog,instr,TM2.stepAux,haltList]
    congr 2
    funext i
    by_cases hi : i = 1
    · subst i; rfl
    · simp [single,machine,N,hi,show i.val ≠ 1 from fun h => hi (Fin.ext h)]
  let aux : TM2ComputableAux Bool Bool :=
    { tm := machine c, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _ }
  have hr (x : L) : Nonempty (TM2OutputsInTime (machine c) x (some (f x))
      ((p+1).eval x.length)) := by
    obtain ⟨j,hj,heq⟩ := simulation (N := N) (P := P) (h x) (Nat.le_succ _) []
      (subset_insert _ _)
    refine ⟨{ steps := j+1, steps_le_m := by simpa using Nat.succ_le_succ hj,
              evals_in_steps := ?_ }⟩
    change (advance N P)^[j+1] (some (initList (machine c) x)) = _
    rw [he,Function.iterate_succ_apply',heq]
    exact hh _
  let cert : TM2ComputableInPolyTime (id : L → L) id f :=
    { toTM2ComputableAux := aux, time := p+1, outputsFun := fun x => by
        change TM2OutputsInTime (machine c) (x.map id) (some ((f x).map id)) ((p+1).eval x.length)
        erw [List.map_id,List.map_id]
        exact Classical.choice (hr x) }
  exact ⟨cert,fun _ => inferInstanceAs (Finite Bool)⟩

abbrev wr (s : Mem) (i : ℕ) (x : L) := update s i x

theorem write {s u : Mem} {i : ℕ} {x : L} (h : u i = x) (g : ∀ j, j ≠ i → u j = s j) :
    u = wr s i x := by
  funext j
  by_cases e : j = i
  · subst j; simpa [wr] using h
  · rw [g j e,wr,update_of_ne e]

def clear (i : ℕ) := loop i (pop i)
theorem clearRun (i : ℕ) (s : Mem) :
    Run (clear i) s (wr s i []) (2*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have h' : wr s i [] = s := by rw [wr,← h,update_eq_self]
    rw [h']
    exact Run.done h
  | cons b l ih =>
    have H := ih (update s i (s i).tail) (by simp [h])
    rw [wr,update_idem] at H
    exact (Run.step (by simp [h]) (Run.pop s i) H).mono (by simp;omega)

def readPush (i j : ℕ) := test i (fun x => x.getD false) (push j true) (push j false)
theorem readPushRun (i j : ℕ) (s : Mem) (b : Bool) (l : L) (h : s i = b::l) :
    Run (readPush i j) s (wr s j (b::s j)) 2 := by
  cases b
  · exact Run.no (by simp [h]) (Run.push _ _ _)
  · exact Run.yes (by simp [h]) (Run.push _ _ _)

def move (i j : ℕ) := loop i (seq (readPush i j) (pop i))
theorem moveRun (s : Mem) {i j : ℕ} (hij : i ≠ j) :
    Run (move i j) s (wr (wr s i []) j ((s i).reverse ++ s j)) (5*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have hu : wr (wr s i []) j ([].reverse ++ s j) = s := by
      simp only [List.reverse_nil,List.nil_append,wr]
      simp only [← h,update_eq_self]
    rw [hu]
    exact Run.done h
  | cons b l ih =>
    let v := wr (wr s j (b::s j)) i l
    have h₁ : Run (seq (readPush i j) (pop i)) s v 4 := by
      have := Run.seq (readPushRun i j s b l h) (Run.pop _ i)
      simpa [v,wr,h,update_of_ne hij] using this
    have H := ih v (by simp [v,wr])
    have e : wr (wr v i []) j (l.reverse ++ v j) =
        wr (wr s i []) j ((b::l).reverse ++ s j) := by
      funext r
      by_cases h₁ : r = j
      · subst r; simp [wr,v,update_of_ne hij.symm]
      by_cases h₂ : r = i
      · subst r; simp [wr,v,update_of_ne hij]
      simp [wr,v,update_of_ne h₁,update_of_ne h₂]
    rw [e] at H
    exact (Run.step (by simp [h]) h₁ H).mono (by simp;omega)

def transfer (i j t : ℕ) := seq (move i t) (move t j)
theorem transRun (s : Mem) {i j t : ℕ} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (ht : s t = []) : Run (transfer i j t) s (wr (wr s i []) j (s i ++ s j))
      (10*(s i).length+3) := by
  have h := Run.seq (moveRun s hit) (moveRun _ hjt.symm)
  simp only [wr,update_self,update_of_ne hjt,update_of_ne hij.symm,ht,List.append_nil,
    List.reverse_reverse,List.length_reverse, update_idem] at h
  have h' : update (update s i []) t [] = update s i [] := by
    have hh : (update s i [] : Mem) t = [] := by simp [update_of_ne hit.symm,ht]
    exact (congrArg (update (update s i []) t) hh.symm).trans (update_eq_self _ _)
  rw [h'] at h
  exact h.mono (by omega)

def splitMove (i j k : ℕ) := loop i (seq (seq (readPush i j) (readPush i k)) (pop i))
theorem splitRun (s : Mem) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Run (splitMove i j k) s
      (wr (wr (wr s i []) j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k))
      (8*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have hu : wr (wr (wr s i []) j ([].reverse ++ s j)) k ([].reverse ++ s k) = s := by
      simp only [List.reverse_nil,List.nil_append,wr]
      simp only [← h,update_eq_self]
    rw [hu]
    exact Run.done h
  | cons b l ih =>
    let v := wr (wr (wr s j (b::s j)) k (b::s k)) i l
    have h₁ : Run (seq (seq (readPush i j) (readPush i k)) (pop i)) s v 7 := by
      have := Run.seq (Run.seq (readPushRun i j s b l h)
        (readPushRun i k _ b l (by simp [wr,update_of_ne hij,h]))) (Run.pop _ i)
      simpa [v,wr,h,update_of_ne hij,update_of_ne hik,update_of_ne hjk.symm] using this
    have H := ih v (by simp [v,wr])
    have e : wr (wr (wr v i []) j (l.reverse ++ v j)) k (l.reverse ++ v k) =
        wr (wr (wr s i []) j ((b::l).reverse ++ s j)) k ((b::l).reverse ++ s k) := by
      funext r
      by_cases h₁ : r = j
      · subst r; simp [wr,v,update_of_ne hij.symm,update_of_ne hjk]
      by_cases h₂ : r = i
      · subst r; simp [wr,v,update_of_ne hij,update_of_ne hik]
      by_cases h₃ : r = k
      · subst r; simp [wr,v,update_of_ne hik.symm]
      simp [wr,v,update_of_ne h₁,update_of_ne h₂,update_of_ne h₃]
    rw [e] at H
    exact (Run.step (by simp [h]) h₁ H).mono (by simp;omega)

def copy (i j t : ℕ) := seq (move i t) (splitMove t i j)
theorem copyRun (s : Mem) {i j t : ℕ} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (ht : s t = []) (hj : s j = []) : Run (copy i j t) s (wr s j (s i))
      (13*(s i).length+3) := by
  have h := Run.seq (moveRun s hit) (splitRun _ hit.symm hjt.symm hij)
  simp only [wr,update_self,update_of_ne hjt,update_of_ne hij.symm,update_of_ne hit,ht,hj,
    List.append_nil,List.reverse_reverse,List.length_reverse,update_idem] at h
  have h' : update (update s i []) t [] = update s i [] := by
    have hh : (update s i [] : Mem) t = [] := by simp [update_of_ne hit.symm,ht]
    exact (congrArg (update (update s i []) t) hh.symm).trans (update_eq_self _ _)
  rw [h',update_idem,update_eq_self] at h
  exact h.mono (by omega)

theorem Run.growth {c : Cmd} {s u : Mem} {n : ℕ} (r : Run c s u n) (i : ℕ) :
    (u i).length ≤ (s i).length + n := by
  induction r with
  | push s j b =>
    by_cases e : i = j
    · subst j; simp
    · simp [update_of_ne e]
  | pop s j =>
    by_cases e : i = j
    · subst j; simp; omega
    · simp [update_of_ne e]
  | _ => omega

structure Ctx (α : Type) where
  size : α → ℕ
  num : ℕ
  val : α → Mem

variable {α β : Type} {A : Ctx α} {B : Ctx β} {f g : α → L} {u v : α → ℕ}
abbrev Pol := Polynomial ℕ
open Polynomial
def Small (A : Ctx α) (u : α → ℕ) := ∃ p : Pol, ∀ x, u x ≤ p.eval (A.size x)
def Ready (A : Ctx α) (x : α) (j : ℕ) (s : Mem) :=
  (∀ i, i < A.num → s i = A.val x i) ∧ (∀ i, j ≤ i → s i = [])
-- 目标栈 j 及其上方的临时栈初始为空。执行后只有栈 j 的内容改变。
def WC (A : Ctx α) (f : α → L) := ∀ j, A.num ≤ j → ∃ (c : Cmd) (p : Pol),
  ∀ x s, Ready A x j s → Run c s (wr s j (f x)) (p.eval (A.size x))

theorem Ready.wr {x : α} {j : ℕ} {s : Mem} (h : Ready A x j s)
    (hj : A.num ≤ j) (l : L) : Ready A x (j+1) (update s j l) := by
  exact ⟨fun i hi => by rw [update_of_ne (by omega : i ≠ j),h.1 i hi],
    fun i hi => by rw [update_of_ne (by omega : i ≠ j),h.2 i (by omega)]⟩

theorem WC.small (h : WC A f) : Small A (fun x => (f x).length) := by
  obtain ⟨c,p,r⟩ := h A.num le_rfl
  refine ⟨p,fun x => ?_⟩
  let s : Mem := fun i => if i < A.num then A.val x i else []
  have hs : Ready A x A.num s := ⟨fun i hi => if_pos hi,fun i hi => if_neg (by omega)⟩
  simpa [wr,s] using (r x s hs).growth A.num

def Extends (A : Ctx α) (B : Ctx β) (e : β → α) :=
  A.num ≤ B.num ∧ (∀ x, B.size x = A.size (e x)) ∧ ∀ x i, i < A.num → B.val x i = A.val (e x) i

theorem WC.lift {e : β → α} (h : WC A f) (he : Extends A B e) :
    WC B (fun x => f (e x)) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j (he.1.trans hj)
  refine ⟨c,p,fun x s hs => ?_⟩
  rw [he.2.1]
  exact r _ _ ⟨fun i hi => (hs.1 i (hi.trans_le he.1)).trans (he.2.2 x i hi),hs.2⟩

theorem varWC (i : ℕ) (hi : i < A.num) (hf : ∀ x, A.val x i = f x)
    (hb : Small A (fun x => (f x).length)) : WC A f := by
  obtain ⟨p,hp⟩ := hb
  intro j hj
  refine ⟨copy i j (j+1),C 13*p+C 3,fun x s hs => ?_⟩
  have h := copyRun s (by omega : i ≠ j) (by omega : i ≠ j+1) (by omega)
    (hs.2 _ (by omega)) (hs.2 _ le_rfl)
  rw [hs.1 _ hi,hf] at h
  exact h.mono (by simp; have := hp x; omega)

theorem emptyWC (A : Ctx α) : WC A (fun _ => []) := by
  intro j hj
  refine ⟨clear j,1,fun x s h => ?_⟩
  simpa [h.2 j le_rfl] using clearRun j s

theorem WC.cons (b : Bool) (h : WC A f) : WC A (fun x => b :: f x) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j hj
  refine ⟨seq c (push j b),p+1+1,fun x s hs => ?_⟩
  simpa [wr] using Run.seq (r x s hs) (Run.push _ j b)

theorem WC.tail (h : WC A f) : WC A (fun x => (f x).tail) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j hj
  refine ⟨seq c (pop j),p+1+1,fun x s hs => ?_⟩
  simpa [wr] using Run.seq (r x s hs) (Run.pop _ j)

theorem undo (s : Mem) (i : ℕ) (v : L) (h : s i = []) : wr (wr s i v) i [] = s := by
  rw [wr,wr,update_idem,← h,update_eq_self]

theorem WC.branch {z : α → L} (p : Pred) (h : WC A z) (hf : WC A f) (hg : WC A g) :
    WC A (fun x => if p (z x).head? then f x else g x) := by
  intro j hj
  obtain ⟨a,r,ha⟩ := h j hj
  obtain ⟨b,u,hb⟩ := hf j hj
  obtain ⟨c,v,hc⟩ := hg j hj
  obtain ⟨q,hq⟩ := h.small
  refine ⟨seq a (test j p (seq (clear j) b) (seq (clear j) c)),r+C 2*q+u+v+C 4,fun x s hs => ?_⟩
  have he := clearRun j (wr s j (z x))
  rw [undo s j _ (hs.2 _ le_rfl),wr,update_self] at he
  have hq' := hq x
  dsimp only at hq' ⊢
  by_cases hh : p (z x).head? = true
  · rw [if_pos hh]
    exact (Run.seq (ha x s hs) (Run.yes (p := p) (i := j) (b := seq (clear j) c) (by simpa [wr] using hh)
      (he.seq (hb x s hs)))).mono (by simp;omega)
  · rw [if_neg hh]
    exact (Run.seq (ha x s hs) (Run.no (p := p) (i := j) (a := seq (clear j) b) (by simpa [wr] using hh)
      (he.seq (hc x s hs)))).mono (by simp;omega)

theorem WC.rev (h : WC A f) : WC A (fun x => (f x).reverse) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h (j+1) (by omega)
  obtain ⟨q,hq⟩ := h.small
  refine ⟨seq c (move (j+1) j),p+C 5*q+C 2,fun x s hs => ?_⟩
  have hr := r x s ⟨hs.1,fun i hi => hs.2 i (by omega)⟩
  have hh := Run.seq hr (moveRun _ (by omega : j+1 ≠ j))
  rw [undo s _ _ (hs.2 _ (by omega))] at hh
  simp only [wr,update_self,update_of_ne (by omega : j ≠ j+1),hs.2 _ le_rfl,List.append_nil] at hh
  exact hh.mono (by simp;have := hq x;dsimp only at this;omega)

def body (j : ℕ) (c : Cmd) :=
  seq (seq (seq c (clear j)) (transfer (j+2) j (j+3))) (pop (j+1))
def state (s : Mem) (j : ℕ) (u w : L) := wr (wr s j u) (j+1) w

theorem bodyRun {j : ℕ} {c : Cmd} {s : Mem} {x w y : L} {r d : ℕ}
    (h₂ : s (j+2) = []) (h₃ : s (j+3) = [])
    (hx : x.length ≤ d) (hy : y.length ≤ d)
    (h : Run c (state s j x w) (wr (state s j x w) (j+2) y) r) :
    Run (body j c) (state s j x w) (state s j y w.tail) (r+12*d+8) := by
  let a := wr (state s j x w) (j+2) y
  let b := wr a j []
  have ht : b (j+3) = [] := by simp [b,a,state,wr,update_of_ne,h₃]
  have H := ((h.seq (clearRun j a)).seq (transRun b (by omega : j+2 ≠ j)
    (by omega : j+2 ≠ j+3) (by omega : j ≠ j+3) ht)).seq (Run.pop _ (j+1))
  have hx' : a j = x := by simp [a,state,wr]
  have hy' : b (j+2) = y := by simp [b,a,wr]
  have hb : b j = [] := by simp [b,wr]
  rw [hx',hy',hb,List.append_nil] at H
  have eq : wr (wr b (j+2) []) j y = state s j y w := by
    funext i
    by_cases h₀ : i = j
    · subst i; simp [wr,state]
    by_cases h₁ : i = j+1
    · subst i; simp [wr,state,b,a]
    by_cases h₂' : i = j+2
    · subst i; simp [wr,state,h₂]
    simp [b,a,state,wr,update_of_ne h₀,update_of_ne h₁,update_of_ne h₂']
  rw [eq] at H
  have eq' : update (state s j y w) (j+1) ((state s j y w) (j+1)).tail = state s j y w.tail := by
    simp [state,wr]
  rw [eq'] at H
  exact H.mono (by omega)

theorem repeatRun {j : ℕ} {c : Cmd} {s : Mem} {w : L} {r d : ℕ} {v : ℕ → L}
    (h₁ : s (j+1) = []) (h₂ : s (j+2) = []) (h₃ : s (j+3) = [])
    (hv : ∀ i ≤ w.length, (v i).length ≤ d)
    (h : ∀ i < w.length,
      Run c (state s j (v i) (w.drop i)) (wr (state s j (v i) (w.drop i)) (j+2) (v (i+1))) r) :
    Run (loop (j+1) (body j c)) (state s j (v 0) w) (wr s j (v w.length))
      (w.length*(r+12*d+9)+1) := by
  suffices hh : ∀ n i, i+n = w.length →
      Run (loop (j+1) (body j c)) (state s j (v i) (w.drop i)) (wr s j (v w.length))
        (n*(r+12*d+9)+1) by simpa using hh w.length 0 (by simp)
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [Nat.add_zero] at hi
    subst i
    have he : state s j (v w.length) (List.drop w.length w) = wr s j (v w.length) := by
      rw [state,List.drop_length]
      have h' : wr s j (v w.length) (j+1) = [] := by simp [wr,h₁]
      exact (congrArg (update (wr s j (v w.length)) (j+1)) h'.symm).trans (update_eq_self _ _)
    rw [he,Nat.zero_mul,zero_add]
    exact Run.done (by simp [wr,h₁])
  | succ n ih =>
    intro i hi
    have hi' : i < w.length := by omega
    have hne : state s j (v i) (w.drop i) (j+1) ≠ [] := by
      simp [state,wr,hi']
    have H := bodyRun h₂ h₃ (hv i hi'.le) (hv (i+1) hi') (h i hi')
    rw [List.tail_drop] at H
    exact (Run.step hne H (ih (i+1) (by omega))).mono (by rw [Nat.succ_mul n];omega)

-- 循环按字长计次。若累积结果始终有多项式长度界，整个循环也有多项式时间界。
theorem WC.iter {w : α → L} (v : α → ℕ → L)
    (hw : WC A w) (hv : WC A (fun x => v x 0))
    (hb : ∃ q : Pol, ∀ x i, i ≤ (w x).length → (v x i).length ≤ q.eval (A.size x))
    (step : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < (w (e y)).length) →
      WC B (fun y => (w (e y)).drop (i y)) → WC B (fun y => v (e y) (i y)) →
      WC B (fun y => v (e y) (i y+1))) :
    WC A (fun x => v x (w x).length) := by
  obtain ⟨q,hq⟩ := hb
  obtain ⟨z,hz⟩ := hw.small
  intro j hj
  let β := (x : α) × (Fin (w x).length × Mem)
  let e := fun y : β => y.1
  let i := fun y : β => y.2.1.val
  let B : Ctx β := ⟨fun y => A.size (e y),j+2,
    fun y => state (fun k => if k < A.num then A.val (e y) k else y.2.2 k) j (v (e y) (i y)) ((w (e y)).drop (i y))⟩
  have hi (y : β) : i y < (w (e y)).length := y.2.1.isLt
  have he : Extends A B e := by
    refine ⟨by dsimp [B]; omega,fun _ => rfl,fun y a ha => ?_⟩
    simp [B,state,wr,ha,update_of_ne (by omega : a ≠ j),update_of_ne (by omega : a ≠ j+1)]
  have hclock : WC B (fun y => (w (e y)).drop (i y)) :=
    varWC (j+1) (by simp [B]) (by simp [B,state,wr])
      ⟨z,fun y => by simpa [B] using (Nat.sub_le (w (e y)).length (i y)).trans (hz (e y))⟩
  have hacc : WC B (fun y => v (e y) (i y)) :=
    varWC j (by simp [B]) (by simp [B,state,wr]) ⟨q,fun y => hq _ _ (hi y).le⟩
  obtain ⟨c,r,hc⟩ := step he i hi hclock hacc (j+2) le_rfl
  obtain ⟨a,pa,ha⟩ := hv j hj
  obtain ⟨b,pb,hh⟩ := hw (j+1) (by omega)
  refine ⟨seq (seq a b) (loop (j+1) (body j c)),
    pa+pb+1+(z*(r+C 12*q+C 9)+1)+1,fun x s hs => ?_⟩
  have init := (ha x s hs).seq (hh x _ (hs.wr hj (v x 0)))
  have hstep (u : ℕ) (hu : u < (w x).length) :
      let Y := state s j (v x u) ((w x).drop u)
      Run c Y (wr Y (j+2) (v x (u+1))) (r.eval (A.size x)) := by
    refine hc ⟨x,⟨u,hu⟩,s⟩ _ ⟨?_,?_⟩
    · intro k hk
      change k < j+2 at hk
      by_cases h₀ : k = j
      · subst k; simp [B,state,wr,e,i]
      by_cases h₁ : k = j+1
      · subst k; simp [B,state,wr,e,i]
      -- 保留输入区与临时栈之间各栈原有的内容。
      simp [B,state,wr,e,i,update_of_ne h₀,update_of_ne h₁]
      intro hlt; exact hs.1 _ hlt
    · intro k hk
      simp [state,wr,update_of_ne (by omega : k ≠ j),update_of_ne (by omega : k ≠ j+1),
        hs.2 k (by omega)]
  have hrun := repeatRun (s := s) (j := j) (v := v x) (w := w x)
    (hs.2 _ (by omega)) (hs.2 _ (by omega)) (hs.2 _ (by omega)) (hq x) hstep
  refine (init.seq hrun).mono ?_
  simp only [eval_add,eval_mul,eval_C,eval_one]
  dsimp only at hz
  have := Nat.mul_le_mul_right (r.eval (A.size x)+12*q.eval (A.size x)+9) (hz x)
  omega
end Machine
namespace Machine
open Turing Function Cmd Polynomial
variable {α β : Type} {A : Ctx α} {B : Ctx β} {f g : α → L} {u v : α → ℕ}

def num (n : ℕ) : L := List.replicate n true
def NC (A : Ctx α) (u : α → ℕ) := WC A (fun x => num (u x))
def BC (A : Ctx α) (b : α → Bool) := WC A (fun x => [b x])
variable {b : α → Bool}

theorem NC.lift {e : β → α} (h : NC A u) (he : Extends A B e) : NC B (fun y => u (e y)) :=
  WC.lift (f := fun x => num (u x)) h he

theorem NC.small (h : NC A u) : Small A u := by
  simpa only [num,List.length_replicate] using (WC.small h)

theorem NC.eq (h : NC A u) (he : ∀ x, u x = v x) : NC A v := funext he ▸ h
theorem BC.eq {b' : α → Bool} (h : BC A b) (he : ∀ x, b x = b' x) : BC A b' := funext he ▸ h
theorem WC.eq (h : WC A f) (he : ∀ x, f x = g x) : WC A g := funext he ▸ h

theorem NC.inc (h : NC A u) : NC A (fun x => u x+1) := by
  simpa only [NC,num,List.replicate_succ] using (WC.cons true h)

theorem NC.dec (h : NC A u) : NC A (fun x => u x-1) := by
  simpa only [NC,num,List.tail_replicate] using (WC.tail h)

theorem cn (A : Ctx α) (n : ℕ) : NC A (fun _ => n) := by
  induction n with
  | zero => exact emptyWC A
  | succ n ih => exact ih.inc

theorem cb (A : Ctx α) (b : Bool) : BC A (fun _ => b) := WC.cons b (emptyWC A)

theorem BC.pick (h : BC A b) (hf : WC A f) (hg : WC A g) :
    WC A (fun x => if b x then f x else g x) :=
  WC.branch (fun x => x.getD false) h hf hg

theorem BC.iteN (h : BC A b) (hf : NC A u) (hg : NC A v) :
    NC A (fun x => if b x then u x else v x) := by
  apply WC.eq (h.pick hf hg)
  intro x
  dsimp only
  split <;> rfl

theorem BC.val (h : BC A b) : NC A (fun x => (b x).toNat) :=
  (h.iteN (cn A 1) (cn A 0)).eq (fun x => by cases b x <;> rfl)

theorem BC.iteB {a c : α → Bool} (h : BC A b) (ha : BC A a) (hc : BC A c) :
    BC A (fun x => if b x then a x else c x) := by
  apply WC.eq (h.pick ha hc)
  intro x
  dsimp only
  split <;> rfl

theorem byClock (hu : NC A u) (a : α → ℕ → ℕ)
    (h₀ : NC A (fun x => a x 0))
    (hb : ∃ q : Pol, ∀ x i, i ≤ u x → a x i ≤ q.eval (A.size x))
    (hs : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B (fun y => u (e y) - i y) →
        NC B (fun y => a (e y) (i y)) → NC B (fun y => a (e y) (i y+1))) :
    NC A (fun x => a x (u x)) := by
  have hh := WC.iter (A := A) (w := fun x => num (u x)) (fun x i => num (a x i))
    hu h₀ (by simpa only [num,List.length_replicate] using hb)
  simp only [num,List.length_replicate,List.drop_replicate] at hh
  exact hh (fun he i hi hw ha => hs he i hi hw ha)

theorem NC.sub (hu : NC A u) (hv : NC A v) : NC A (fun x => u x - v x) := by
  obtain ⟨p,hp⟩ := hu.small
  exact byClock hv (fun x i => u x - i) hu
    ⟨p,fun x i _ => (Nat.sub_le _ _).trans (hp x)⟩
    fun _ _ _ _ ha => ha.dec.eq (fun _ => by simp [Nat.sub_sub])

theorem NC.add (hu : NC A u) (hv : NC A v) : NC A (fun x => u x + v x) := by
  obtain ⟨p,hp⟩ := hu.small
  obtain ⟨q,hq⟩ := hv.small
  exact byClock hv (fun x i => u x + i) hu
    ⟨p+q,fun x i hi => by rw [eval_add]; exact Nat.add_le_add (hp x) (hi.trans (hq x))⟩
    fun _ _ _ _ ha => ha.inc

theorem NC.mul (hu : NC A u) (hv : NC A v) : NC A (fun x => u x * v x) := by
  obtain ⟨p,hp⟩ := hu.small
  obtain ⟨q,hq⟩ := hv.small
  exact byClock hv (fun x i => u x * i) (by simpa using cn A 0)
    ⟨p*q,fun x i hi => by rw [eval_mul]; exact Nat.mul_le_mul (hp x) (hi.trans (hq x))⟩
    fun he _ _ _ ha => (ha.add (hu.lift he)).eq (fun _ => by simp [Nat.mul_succ])

theorem NC.pow (hu : NC A u) (k : ℕ) : NC A (fun x => (u x)^k) := by
  induction k with
  | zero => simpa using cn A 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu

theorem NC.le (hu : NC A u) (hv : NC A v) : BC A (fun x => decide (u x ≤ v x)) := by
  apply WC.eq (WC.branch Option.isSome (hu.sub hv) (cb A false) (cb A true))
  intro x
  change (if (num (u x - v x)).head?.isSome then [false] else [true]) = [decide (u x ≤ v x)]
  by_cases h : u x ≤ v x
  · simp [num,Nat.sub_eq_zero_of_le h,h]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show u x - v x ≠ 0 by omega)
    simp [num,hi,List.replicate_succ,h]

theorem NC.equal (hu : NC A u) (hv : NC A v) : BC A (fun x => decide (u x = v x)) := by
  apply BC.eq ((hu.le hv).iteB (hv.le hu) (cb A false))
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  split <;> simp_all <;> omega

theorem NC.sum (hu : NC A u) (g : α → ℕ → ℕ)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B i → NC B (fun y => g (e y) (i y))) :
    NC A (fun x => ∑ i ∈ range (u x), g x i) := by
  obtain ⟨p,hp⟩ := hu.small
  let β := (x : α) × Fin (u x)
  let e := fun y : β => y.1
  let i := fun y : β => y.2.val
  let B : Ctx β := ⟨fun y => A.size (e y),A.num+1,
    fun y => wr (A.val (e y)) A.num (num (i y))⟩
  have H : Extends A B e :=
    ⟨Nat.le_succ _,fun _ => rfl,fun _ _ h => update_of_ne h.ne _ _⟩
  have hlt (y : β) : i y < u (e y) := y.2.isLt
  have hi : NC B i :=
    varWC A.num (by simp [B]) (by simp [B,wr])
      ⟨p,fun y => by simpa [B,num] using (hlt y).le.trans (hp (e y))⟩
  obtain ⟨q,hq⟩ := (hg H i hlt hi).small
  refine byClock hu (fun x j => ∑ a ∈ range j, g x a) (by simpa using cn A 0)
    ⟨p*q,?_⟩ ?_
  · intro x j hj
    rw [eval_mul]
    calc
      _ ≤ ∑ _ ∈ range j, q.eval (A.size x) := sum_le_sum fun a ha =>
        hq ⟨x,⟨a,(mem_range.mp ha).trans_le hj⟩⟩
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (q.eval (A.size x)) (hj.trans (hp x))
  · intro δ D e' he j hj hclock ha
    have hj' : NC D j := ((hu.lift he).sub hclock).eq (fun y => by have := hj y;omega)
    simpa only [sum_range_succ] using ha.add (hg he j hj hj')

theorem countCut {n q : ℕ} (hq : q ≤ n) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ i, P i ↔ i < q) :
    (∑ i ∈ range n, (decide (P i)).toNat) = q := by
  have he : (range n).filter P = range q := by
    ext i
    simp only [mem_filter,mem_range,hp]
    omega
  rw [← card_range q,← he,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

theorem NC.div (hu : NC A u) (hv : NC A v) (hpos : ∀ x, 0 < v x) :
    NC A (fun x => u x / v x) := by
  apply NC.eq (hu.sum (fun x i => (decide ((i+1)*v x ≤ u x)).toNat)
    (fun he _ _ hi => ((hi.inc.mul (hv.lift he)).le (hu.lift he)).val))
  intro x
  apply countCut (Nat.div_le_self _ _) (fun i => (i+1)*v x ≤ u x)
  intro i
  rw [← Nat.le_div_iff_mul_le (hpos x)]
  omega

theorem NC.mod (hu : NC A u) (hv : NC A v) (hpos : ∀ x, 0 < v x) :
    NC A (fun x => u x % v x) := by
  apply NC.eq (hu.sub (hv.mul (hu.div hv hpos)))
  intro x
  have := Nat.div_add_mod (u x) (v x)
  omega

theorem NC.sqrt (hu : NC A u) : NC A (fun x => Nat.sqrt (u x)) := by
  apply NC.eq (hu.sum (fun x i => (decide ((i+1)*(i+1) ≤ u x)).toNat)
    (fun he _ _ hi => ((hi.inc.mul hi.inc).le (hu.lift he)).val))
  intro x
  apply countCut (Nat.sqrt_le_self _) (fun i => (i+1)*(i+1) ≤ u x)
  intro i
  rw [← Nat.le_sqrt]
  omega

theorem NC.divpow {w : α → ℕ} (hu : NC A u) (hv : NC A v) (hw : NC A w)
    (hpos : ∀ x, 0 < v x) : NC A (fun x => u x / (v x)^(w x)) := by
  obtain ⟨p,hp⟩ := hu.small
  refine byClock hw (fun x i => u x / v x^i) (by simpa using hu)
    ⟨p,fun x _ _ => (Nat.div_le_self _ _).trans (hp x)⟩ ?_
  intro δ D e he i hi hclock ha
  simpa only [Nat.div_div_eq_div_mul,pow_succ] using ha.div (hv.lift he) (fun y => hpos (e y))

theorem WC.len (h : WC A f) : NC A (fun x => (f x).length) := by
  obtain ⟨p,hp⟩ := h.small
  refine WC.iter (fun _ i => num i) h (emptyWC A) ⟨p,?_⟩ ?_
  · intro x i hi
    simpa [num] using hi.trans (hp x)
  · intro δ D e he i hi hw ha
    exact NC.inc (u := i) ha

theorem WC.leading (h : WC A f) : NC A (fun x => lead (f x)) := by
  obtain ⟨p,hp⟩ := h.small
  let a := fun x i => num (lead (((f x).reverse.take i).reverse))
  have h' : WC A (fun x => a x (f x).reverse.length) := by
    refine WC.iter a h.rev (emptyWC A) ⟨p,?_⟩ ?_
    · intro x i _
      simp only [a,num,List.length_replicate,lead]
      apply le_trans (List.takeWhile_sublist id).length_le
      simpa using le_trans (min_le_right i (f x).length) (hp x)
    · intro δ D e he i hi hw ha
      apply WC.eq (WC.branch (fun b => b.getD false) hw (ha.cons true) (emptyWC D))
      intro y
      have h₀ := hi y
      dsimp only [a]
      rw [List.drop_eq_getElem_cons h₀,List.take_succ_eq_append_getElem h₀,List.reverse_append]
      cases eq : (f (e y)).reverse[i y] <;>
        simp [lead,num,List.replicate_succ]
  simpa only [a,NC,List.take_length,List.reverse_reverse] using h'

theorem WC.drop (h : WC A f) (hu : NC A u) :
    WC A (fun x => (f x).drop (u x)) := by
  obtain ⟨p,hp⟩ := h.small
  have h' : WC A (fun x => (f x).drop (num (u x)).length) := by
    refine WC.iter (fun x i => (f x).drop i) (w := fun x => num (u x)) hu
      (by simpa using h) ⟨p,?_⟩ ?_
    · intro x i _
      simpa using (Nat.sub_le (f x).length i).trans (hp x)
    · intro δ D e he i hi hw ha
      simpa only [List.tail_drop] using ha.tail
  simpa [num] using h'

theorem WC.read (h : WC A f) (hu : NC A u) : BC A (fun x => (f x).getD (u x) false) := by
  apply WC.eq (WC.branch (fun b => b.getD false) (h.drop hu) (cb A true) (cb A false))
  intro x
  simp only [List.head?_drop,List.getD_eq_getElem?_getD]
  cases (f x)[u x]?.getD false <;> rfl

theorem tabulate (hu : NC A u) (g : α → ℕ → Bool)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, NC B i → BC B (fun y => g (e y) (i y))) :
    WC A (fun x => List.ofFn (fun j : Fin (u x) => g x j)) := by
  let l := fun x => List.ofFn (fun j : Fin (u x) => g x j)
  let a := fun x i => (l x).drop (u x - i)
  have hl (x) : (l x).length = u x := List.length_ofFn
  obtain ⟨p,hp⟩ := hu.small
  have h : WC A (fun x => a x (num (u x)).length) := by
    refine WC.iter a (w := fun x => num (u x)) hu ?_ ⟨p,?_⟩ ?_
    · apply WC.eq (emptyWC A)
      intro x
      simp [a,← hl x]
    · intro x i _
      simp only [a,List.length_drop,hl]
      exact (Nat.sub_le _ _).trans (hp x)
    · intro δ D e he i hi hw ha
      simp only [num,List.length_replicate,List.drop_replicate] at hi hw
      have hrem : NC D (fun y => u (e y) - i y) := hw
      let j := fun y => u (e y) - i y - 1
      have hj : NC D j := hrem.dec
      apply WC.eq ((hg he j hj).pick (ha.cons true) (ha.cons false))
      intro y
      have hy := hi y
      have hj' : j y < (l (e y)).length := by rw [hl];unfold j;omega
      have hj'' : (l (e y))[j y] = g (e y) (j y) := by simp [l]
      dsimp only [a]
      rw [show u (e y) - (i y+1) = j y by unfold j;omega,
        List.drop_eq_getElem_cons hj',hj'',show j y+1 = u (e y) - i y by unfold j;omega]
      cases g (e y) (j y) <;> rfl
  simpa [a,num,l] using h

def input : Ctx L := ⟨List.length,1,single 0⟩

theorem idWC : WC input (fun x => x) :=
  varWC 0 (Nat.zero_lt_succ 0) (fun _ => rfl) ⟨X,fun x => by simp [input]⟩

theorem toPoly {f : L → L} (h : WC input f) : PolyTime f := by
  obtain ⟨c,p,r⟩ := h 1 le_rfl
  refine poly f (seq c (clear 0)) (p+C 2*X+C 2) ?_
  intro x
  have hs : Ready input x 1 (single 0 x) :=
    ⟨fun _ _ => rfl,fun i hi => if_neg (by omega)⟩
  have h' := (r x _ hs).seq (clearRun 0 _)
  have he : wr (wr (single 0 x) 1 (f x)) 0 [] = single 1 (f x) := by
    funext i
    by_cases h₀ : i = 0
    · subst i; simp [single,wr]
    by_cases h₁ : i = 1
    · subst i; simp [single,wr]
    simp [single,wr,h₀,h₁,update_of_ne]
  rw [he] at h'
  exact h'.mono (by simp [input,single,wr];omega)


theorem Extends.trans {δ : Type} {D : Ctx δ} {e : β → α} {a : δ → β}
    (h : Extends A B e) (g : Extends B D a) : Extends A D (fun z => e (a z)) :=
  ⟨h.1.trans g.1,fun z => (g.2.1 z).trans (h.2.1 _),
    fun z j hj => (g.2.2 z j (hj.trans_le h.1)).trans (h.2.2 _ j hj)⟩

theorem BC.lift {e : β → α} (h : BC A b) (he : Extends A B e) : BC B (fun y => b (e y)) :=
  WC.lift (f := fun x => [b x]) h he

theorem BC.inv (h : BC A b) : BC A (fun x => !(b x)) :=
  (h.iteB (cb A false) (cb A true)).eq fun x => by cases b x <;> rfl

theorem BC.or' {a : α → Bool} (h : BC A b) (g : BC A a) :
    BC A (fun x => b x || a x) :=
  (h.iteB (cb A true) g).eq fun x => by cases b x <;> rfl

theorem BC.and' {a : α → Bool} (h : BC A b) (g : BC A a) :
    BC A (fun x => b x && a x) :=
  (h.iteB g (cb A false)).eq fun x => by cases b x <;> rfl

theorem WC.append (hf : WC A f) (hg : WC A g) : WC A (fun x => f x ++ g x) := by
  obtain ⟨p,hp⟩ := hf.small
  obtain ⟨q,hq⟩ := hg.small
  let a := fun x i => ((f x).reverse.take i).reverse ++ g x
  have H : WC A (fun x => a x (f x).reverse.length) := by
    refine WC.iter a hf.rev (by simpa [a] using hg) ⟨p+q,?_⟩ ?_
    · intro x i _
      simp only [a,List.length_append,List.length_reverse,List.length_take,eval_add]
      exact Nat.add_le_add ((min_le_right _ _).trans (hp x)) (hq x)
    · intro δ D e he i hi hw ha
      apply WC.eq (WC.branch (fun b => b.getD false) hw (ha.cons true) (ha.cons false))
      intro y
      dsimp only [a]
      rw [List.drop_eq_getElem_cons (hi y),List.take_succ_eq_append_getElem (hi y),
        List.reverse_append]
      cases (f (e y)).reverse[i y]'(hi y) <;> rfl
  simpa only [a,List.take_length,List.reverse_reverse] using H

theorem WC.times (h : WC A f) (hu : NC A u) (F : L → L)
    (hl : ∀ x, (F x).length ≤ x.length)
    (hs : ∀ {δ : Type} {D : Ctx δ} {z : δ → L}, WC D z → WC D (fun x => F (z x))) :
    WC A (fun x => F^[u x] (f x)) := by
  obtain ⟨p,hp⟩ := h.small
  have hh : WC A (fun x => F^[(num (u x)).length] (f x)) := by
    refine WC.iter (w := fun x => num (u x)) (fun x i => F^[i] (f x)) hu h ⟨p,?_⟩ ?_
    · intro x i hi
      clear hi
      induction i with
      | zero => exact hp _
      | succ i ih => rw [iterate_succ_apply']; exact (hl _).trans ih
    · intro δ D e he i hi hw ha
      simpa only [iterate_succ_apply'] using hs ha
  simpa only [num,List.length_replicate] using hh

theorem NC.concat (hu : NC A u) (g : α → ℕ → L)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B i → WC B (fun y => g (e y) (i y))) :
    WC A (fun x => (List.range (u x)).flatMap (g x)) := by
  obtain ⟨q,hq⟩ := (hu.sum (fun x i => (g x i).length)
    (fun he i hi h => (hg he i hi h).len)).small
  let a := fun x i => (List.range i).flatMap (g x)
  have hh : WC A (fun x => a x (num (u x)).length) := by
    refine WC.iter a (w := fun x => num (u x)) hu (emptyWC A) ⟨q,?_⟩ ?_
    · intro x i hi
      simp only [num,List.length_replicate] at hi
      have ha (j) : (a x j).length = ∑ k ∈ range j, (g x k).length := by
        induction j with
        | zero => simp [a]
        | succ j ih =>
          simp only [a,List.range_succ,List.flatMap_append,List.flatMap_singleton,
            List.length_append,sum_range_succ] at *
          rw [ih]
      rw [ha]
      exact (sum_le_sum_of_subset (range_mono hi)).trans (hq x)
    · intro δ D e he i hi hw ha
      simp only [num,List.length_replicate,List.drop_replicate] at hi hw
      have hi' := ((hu.lift he).sub (show NC D (fun y => u (e y) - i y) from hw)).eq
        (v := i) (fun y => by have := hi y; omega)
      simpa only [a,List.range_succ,List.flatMap_append,List.flatMap_singleton] using
        ha.append (hg he i hi hi')
  simpa only [num,List.length_replicate] using hh

theorem NC.maxRange (hu : NC A u) (g : α → ℕ → ℕ)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B i → NC B (fun y => g (e y) (i y))) :
    NC A (fun x => (range (u x)).sup (g x)) := by
  obtain ⟨p,hp⟩ := (hu.sum g hg).small
  refine byClock hu (fun x i => (range i).sup (g x)) (by simpa using cn A 0)
    ⟨p,?_⟩ ?_
  · intro x i hi
    refine le_trans (Finset.sup_le fun j hj => ?_) (hp x)
    exact single_le_sum (f := g x) (fun _ _ => Nat.zero_le _) (range_mono hi hj)
  · intro δ D e he i hi hw ha
    have hi' : NC D i := ((hu.lift he).sub hw).eq (fun y => by have := hi y;omega)
    have hb := hg he i hi hi'
    apply NC.eq ((hb.le ha).iteN ha hb)
    intro y
    simp only [range_add_one,sup_insert,decide_eq_true_eq]
    split <;> omega

theorem NC.size (hu : NC A u) : NC A (fun x => (u x).size) := by
  apply NC.eq (hu.sum (fun x i => (decide (1 ≤ u x / 2^i)).toNat)
    (fun he _ _ hi => ((cn _ 1).le ((hu.lift he).divpow (cn _ 2) hi (by simp))).val))
  intro x
  apply countCut (Nat.size_le.mpr Nat.lt_two_pow_self) (fun i => 1 ≤ u x / 2^i)
  intro i
  rw [Nat.le_div_iff_mul_le (by positivity),one_mul,Nat.lt_size]

theorem NC.bit (hu : NC A u) (hv : NC A v) :
    BC A (fun x => (u x).testBit (v x)) := by
  apply BC.eq (((hu.divpow (cn A 2) hv (by simp)).mod (cn A 2) (by simp)).equal (cn A 1))
  simp [Nat.testBit_eq_decide_div_mod_eq]

theorem bits_form (n : ℕ) : n.bits = (List.range n.size).map n.testBit := by
  apply List.ext_getElem
  · simp [Nat.size_eq_bits_len]
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,Nat.testBit_eq_inth]
  simp [List.getI,hi]

theorem NC.enc (hu : NC A u) : WC A (fun x => encNat (u x)) := by
  simp only [encNat,bits_form,List.flatMap_map]
  exact (hu.size.concat _ (fun he _ _ hi =>
    WC.cons true ((hu.lift he).bit hi))).append (WC.cons false (cb A false))

-- 只扫描每个数中标志位所在的偶数位置。
def scan (x : L) : ℕ → ℕ
  | 0 => 0
  | i+1 => let j := scan x i
           if x.getD (2*j) false then j+1 else j

def width (x : L) := scan x x.length
def beyond (x : L) := x.drop (2*width x+2)

theorem WC.widthC (h : WC A f) : NC A (fun x => width (f x)) := by
  obtain ⟨q,hq⟩ := h.small
  refine byClock h.len (fun x i => scan (f x) i) (cn _ 0) ⟨q,?_⟩ ?_
  · intro x i hi
    have H : scan (f x) i ≤ i := by
      clear hi
      induction i with
      | zero => exact le_rfl
      | succ i ih => simp only [scan]; split <;> omega
    exact H.trans (hi.trans (hq x))
  · intro δ D e he i hi hw ha
    exact ((h.lift he).read ((cn D 2).mul ha)).iteN ha.inc ha

theorem beyondC (h : WC A f) : WC A (fun x => beyond (f x)) :=
  h.drop (((cn A 2).mul h.widthC).add (cn A 2))

def bitsOf (x : L) (i j : ℕ) :=
  width (beyond^[lead x * i + j] (x.drop (lead x + 1)))

theorem WC.bitsOfC (h : WC A f) (hi : NC A u) (hj : NC A v) :
    NC A (fun x => bitsOf (f x) (u x) (v x)) :=
  ((h.drop h.leading.inc).times ((h.leading.mul hi).add hj) beyond
    (by intro x; simp [beyond]) (fun hh => beyondC hh)).widthC


def frame (l t : L) : L := l.flatMap (fun b => [true,b]) ++ [false,false] ++ t

theorem frame_flag (l t : L) (i : ℕ) (hi : i ≤ l.length) :
    (frame l t).getD (2*i) false = decide (i < l.length) := by
  induction l generalizing i with
  | nil => simp only [List.length_nil,Nat.le_zero] at hi; subst i; rfl
  | cons b l ih =>
    cases i with
    | zero => simp [frame,List.getD_eq_getElem?_getD]
    | succ i =>
      rw [Nat.mul_succ]
      simpa [frame,List.getD_eq_getElem?_getD] using ih i (by simpa using hi)

theorem read_frame (l t : L) :
    width (frame l t) = l.length ∧ beyond (frame l t) = t := by
  have hh (i) : scan (frame l t) i = min i l.length := by
    induction i with
    | zero => simp [scan]
    | succ i ih =>
      simp only [scan,ih,frame_flag _ _ _ (min_le_right _ _),decide_eq_true_eq]
      split <;> omega
  have hl : (l.flatMap (fun b => [true,b])).length = 2*l.length := by
    clear hh
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  have hw : width (frame l t) = l.length := by
    rw [width,hh,min_eq_right]
    simp only [frame,List.length_append,hl]
    omega
  refine ⟨hw,?_⟩
  rw [beyond,hw]
  unfold frame
  rw [show 2*l.length+2 = (l.flatMap (fun b => [true,b]) ++ [false,false]).length by simp [hl],
    List.drop_left]

theorem skip_row {n : ℕ} (a : Fin n → ℕ) (t : L) :
    beyond^[n] ((List.ofFn (fun j => encNat (a j))).flatten ++ t) = t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,iterate_succ_apply]
    rw [show beyond (encNat (a 0) ++ ((List.ofFn fun j : Fin n => encNat (a j.succ)).flatten ++ t)) =
      _ from (read_frame _ _).2]
    exact ih _

theorem read_row {n : ℕ} (a : Fin n → ℕ) (t : L) (j : Fin n) :
    width (beyond^[j.val] ((List.ofFn (fun l => encNat (a l))).flatten ++ t)) = (a j).size := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc]
    cases j using Fin.cases with
    | zero =>
      rw [← Nat.size_eq_bits_len]
      exact (read_frame _ _).1
    | succ j =>
      rw [Fin.val_succ,iterate_succ_apply]
      exact (congrArg (fun l => width (beyond^[j.val] l)) (read_frame (a 0).bits
        ((List.ofFn fun l : Fin n => encNat (a l.succ)).flatten ++ t)).2).trans
        (ih (fun l => a l.succ) j)

theorem read_rows {m n : ℕ} (d : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) :
    width (beyond^[n*i.val+j.val]
      (List.ofFn (fun l => (List.ofFn (fun k => encNat (d l k))).flatten)).flatten) =
        (d i j).size := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.mul_zero,zero_add]
      exact read_row _ _ _
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,add_right_comm,iterate_add_apply,skip_row]
      exact ih (fun l => d l.succ) i

theorem lead_metric {n : ℕ} (d : Fin n → Fin n → ℕ) : lead (encMetric d) = n := by
  have hl (r : ℕ) (t : L) : lead (List.replicate r true ++ [false] ++ t) = r := by
    induction r with
    | zero => rfl
    | succ r ih => simp [lead,List.replicate_succ] at *
  exact hl _ _

theorem get_metric {n : ℕ} (d : Fin n → Fin n → ℕ) (i j : Fin n) :
    bitsOf (encMetric d) i j = (d i j).size := by
  rw [bitsOf,lead_metric]
  unfold encMetric
  rw [show n+1 = (List.replicate n true ++ [false]).length by simp,List.drop_left]
  exact read_rows d i j

end Machine
open Machine
abbrev Bag := Finset ℕ
abbrev Events := List (ℕ × ℕ)
def scale (x : L) := (range (lead x)).sup (bitsOf x 0)
def near (x : L) (k c v : ℕ) : Bool :=
  decide (k ≤ 1) || decide (bitsOf x c v = 0) || decide (bitsOf x c v + k ≤ scale x)

def pool (x : L) (S : Bag) (k c r : ℕ) :=
  (List.range r).filter fun v => !(decide (v ∈ S)) && near x k c v

def centerScore (x : L) (S : Bag) (k : ℕ) :=
  (range (lead x)).sup fun c =>
    if k ≤ (pool x S k c (lead x)).length then c+1 else 0

def quota (x : L) (S : Bag) :=
  (range (lead x+1)).sup fun k => if 1 ≤ centerScore x S k then k else 0

def center (x : L) (S : Bag) := centerScore x S (quota x S) - 1

def batch (x : L) (S : Bag) :=
  (pool x S (quota x S) (center x S) (lead x)).take (quota x S)

def groupOf (x : L) (A S : Bag) (i : ℕ) :=
  if i ∈ A then batch x S else []

def inner (x : L) (A : Bag) : ℕ → Bag
  | 0 => A
  | i+1 => let S := inner x A i
           S ∪ (groupOf x A S i).toFinset

def stage (x : L) : ℕ → Bag
  | 0 => {0}
  | r+1 => inner x (stage x r) (lead x)

def part (x : L) (A : Bag) (m : ℕ) : Events :=
  (List.range m).flatMap fun i =>
    (groupOf x A (inner x A i) i).map fun v => (i,v)

def plan (x : L) (r : ℕ) : Events :=
  (List.range r).flatMap fun j => part x (stage x j) (lead x)
def algorithm (x : L) := encSched (plan x (lead x))


theorem groupBound (x : L) (A S : Bag) (i v : ℕ)
    (h : v ∈ groupOf x A S i) : v < lead x ∧ v ∉ S := by
  unfold groupOf at h
  split at h
  · have hv := List.mem_of_mem_take h
    simp only [pool,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not] at hv
    exact ⟨hv.1,hv.2.1⟩
  · simp at h

theorem innerBound {x : L} {A : Bag} {n : ℕ} (hn : lead x ≤ n)
    (ha : A ⊆ range n) (i : ℕ) : inner x A i ⊆ range n := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    exact union_subset ih fun v hv =>
      mem_range.mpr ((groupBound _ _ _ _ _ (List.mem_toFinset.mp hv)).1.trans_le hn)

theorem stageBound (x : L) (n : ℕ) (hn : lead x ≤ n) (h : 0 < n) (i : ℕ) :
    stage x i ⊆ range n := by
  induction i with
  | zero => simpa [stage]
  | succ i ih => exact innerBound hn ih _

def chosen (x : L) (S : Bag) (v : ℕ) : Bool :=
  (!(decide (v ∈ S)) && near x (quota x S) (center x S) v) &&
    decide ((pool x S (quota x S) (center x S) v).length+1 ≤ quota x S)

theorem batch_filter (x : L) (S : Bag) :
    batch x S = (List.range (lead x)).filter (chosen x S) := by
  let k := quota x S
  let c := center x S
  have h (r : ℕ) : (pool x S k c r).take k = (List.range r).filter (chosen x S) := by
    induction r with
    | zero => simp [pool]
    | succ r ih =>
      simp only [pool,List.range_succ,List.filter_append,List.take_append] at *
      rw [ih]
      congr 1
      change ([r].filter fun v => !(decide (v ∈ S)) && near x k c v).take
        (k - (pool x S k c r).length) = [r].filter (chosen x S)
      by_cases hk : (pool x S k c r).length+1 ≤ k
      · obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero
          (show k - (pool x S k c r).length ≠ 0 by omega)
        rw [ht]
        simp [List.filter_singleton,chosen,← show quota x S = k from rfl,
          ← show center x S = c from rfl] at *
        simp only [hk,decide_true,Bool.and_true]
        cases (!decide (r ∈ S) && near x (quota x S) (center x S) r) <;> simp
      · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ (pool x S k c r).length)]
        simp [chosen,show (pool x S (quota x S) (center x S) r).length+1 ≤ quota x S ↔ False
          from iff_false_intro hk]
  exact h _

namespace Machine
open Polynomial
variable {α β : Type} {A : Ctx α} {B : Ctx β} {f : α → L} {u v : α → ℕ}
  {S T : α → Bag}

def SC (A : Ctx α) (S : α → Bag) :=
  ∀ ⦃β : Type⦄ ⦃B : Ctx β⦄ ⦃e : β → α⦄, Extends A B e →
    ∀ i : β → ℕ, NC B i → BC B (fun y => decide (i y ∈ S (e y)))

theorem SC.lift {e : β → α} (h : SC A S) (he : Extends A B e) :
    SC B (fun y => S (e y)) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ hd _ hi => h (he.trans hd) _ hi

theorem SC.mem (h : SC A S) (hi : NC A u) : BC A (fun x => decide (u x ∈ S x)) :=
  h (e := id) ⟨le_rfl,fun _ => rfl,fun _ _ _ => rfl⟩ _ hi

def mask (n : ℕ) (s : Bag) := List.ofFn fun i : Fin n => decide (i.val ∈ s)

theorem SC.maskC (hs : SC A S) (hn : NC A u) : WC A (fun x => mask (u x) (S x)) :=
  tabulate hn (fun x i => decide (i ∈ S x)) fun he _ hi => hs he _ hi

theorem ofMask (h : WC A (fun x => mask (u x) (S x))) (hb : ∀ x, S x ⊆ range (u x)) :
    SC A S := by
  intro δ D e he i hi
  apply BC.eq ((h.lift he).read hi)
  intro y
  by_cases hy : i y < u (e y)
  · simp [mask,List.getD_eq_getElem?_getD,hy]
  · have hn : i y ∉ S (e y) := fun H => hy (mem_range.mp (hb _ H))
    simp [mask,List.getD_eq_getElem?_getD,hy,hn]

theorem iterS (hn : NC A u) (ht : NC A v) (a : α → ℕ → Bag)
    (h₀ : SC A (fun x => a x 0)) (hb : ∀ x i, a x i ⊆ range (u x))
    (hs : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, NC B i → SC B (fun y => a (e y) (i y)) →
        SC B (fun y => a (e y) (i y+1))) :
    SC A (fun x => a x (v x)) := by
  obtain ⟨p,hp⟩ := hn.small
  have H : WC A (fun x => mask (u x) (a x (num (v x)).length)) := by
    refine WC.iter (w := fun x => num (v x)) (fun x i => mask (u x) (a x i))
      ht (h₀.maskC hn) ⟨p,fun x i _ => by simpa [mask] using hp x⟩ ?_
    intro δ D e he i hi hw ha
    simp only [num,List.length_replicate,List.drop_replicate] at hi hw
    have hi' : NC D i := ((ht.lift he).sub
      (show NC D (fun y => v (e y) - i y) from hw)).eq (fun y => by have := hi y;omega)
    exact (hs he i hi' (ofMask ha (fun _ => hb _ _))).maskC (hn.lift he)
  simp only [num,List.length_replicate] at H
  exact ofMask H (fun _ => hb _ _)

theorem WC.nearC {k c : α → ℕ} (h : WC A f) (hk : NC A k) (hc : NC A c) (hv : NC A v) :
    BC A (fun x => near (f x) (k x) (c x) (v x)) := by
  have hm : NC A (fun x => scale (f x)) :=
    h.leading.maxRange _ (fun he _ _ hi => (h.lift he).bitsOfC (cn _ 0) hi)
  have hd := h.bitsOfC hc hv
  exact ((hk.le (cn A 1)).or' (hd.equal (cn A 0))).or' ((hd.add hk).le hm)

theorem lenFilter (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ i ∈ range n, (p i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,sum_range_succ]
    cases h : p n <;> simp [h]

theorem WC.poolC {k c : α → ℕ} (h : WC A f) (hs : SC A S) (hk : NC A k)
    (hc : NC A c) (hv : NC A v) :
    NC A (fun x => (pool (f x) (S x) (k x) (c x) (v x)).length) := by
  simp only [pool,lenFilter]
  exact hv.sum _ fun he _ _ hi => ((hs he _ hi).inv.and'
    ((h.lift he).nearC (hk.lift he) (hc.lift he) hi)).val

theorem WC.scoreC (h : WC A f) (hs : SC A S) (hk : NC A u) :
    NC A (fun x => centerScore (f x) (S x) (u x)) := by
  refine h.leading.maxRange _ ?_
  intro δ D e he i _ hi
  have hl := (h.lift he).poolC (hs.lift he) (hk.lift he) hi (h.leading.lift he)
  simpa only [decide_eq_true_eq] using (((hk.lift he).le hl).iteN hi.inc (cn D 0))

theorem WC.quotaC (h : WC A f) (hs : SC A S) :
    NC A (fun x => quota (f x) (S x)) := by
  refine h.leading.inc.maxRange _ ?_
  intro δ D e he i _ hi
  have hc := (h.lift he).scoreC (hs.lift he) hi
  simpa only [decide_eq_true_eq] using (((cn D 1).le hc).iteN hi (cn D 0))

theorem WC.chosenC (h : WC A f) (hs : SC A S) (hi : NC A u) :
    BC A (fun x => chosen (f x) (S x) (u x)) := by
  have hk := h.quotaC hs
  have hc := (h.scoreC hs hk).dec
  exact ((hs.mem hi).inv.and' (h.nearC hk hc hi)).and' ((h.poolC hs hk hc hi).inc.le hk)

theorem WC.innerC (h : WC A f) (hs : SC A S) (hb : ∀ x, S x ⊆ range (lead (f x)+1))
    (hi : NC A u) : SC A (fun x => inner (f x) (S x) (u x)) := by
  refine iterS h.leading.inc hi (fun x => inner (f x) (S x)) hs
    (fun x => innerBound (Nat.le_succ _) (hb x)) ?_
  intro δ D e he i hI ha γ G a hd j hj
  have hf := h.lift (he.trans hd)
  have h1 := ha hd j hj
  have h2 := (hs he i hI).lift hd
  have h3 := hj.inc.le hf.leading
  have h4 := hf.chosenC (ha.lift hd) hj
  apply BC.eq (h1.or' (h2.and' (h3.and' h4)))
  intro z
  simp only [inner,groupOf,batch_filter]
  apply Bool.eq_iff_iff.mpr
  split <;> simp_all only [mem_union,List.mem_toFinset,List.mem_filter,List.mem_range,
    List.not_mem_nil,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Nat.succ_le_iff,true_and,false_and,or_false]

theorem WC.stageC (h : WC A f) (hi : NC A u) : SC A (fun x => stage (f x) (u x)) := by
  refine iterS h.leading.inc hi (fun x => stage (f x)) ?_
    (fun x => stageBound _ _ (Nat.le_succ _) (Nat.succ_pos _)) ?_
  · intro δ D e he i hI
    simpa only [stage,mem_singleton] using hI.equal (cn D 0)
  · intro δ D e he i _ ha
    exact (h.lift he).innerC ha (fun y => stageBound _ _ (Nat.le_succ _) (Nat.succ_pos _) _)
      (h.leading.lift he)


def dump (l : Events) : L :=
  l.flatMap fun e => true :: encNat e.1 ++ encNat e.2

theorem dump_range (m : ℕ) (F : ℕ → Events) :
    dump ((List.range m).flatMap F) =
      (List.range m).flatMap (fun i => dump (F i)) := by
  simp [dump,List.flatMap_assoc]

theorem dump_group (x : L) (A S : Bag) (i : ℕ) :
    dump ((groupOf x A S i).map (fun v => (i,v))) =
      if i ∈ A then (List.range (lead x)).flatMap fun v =>
        if chosen x S v then true :: encNat i ++ encNat v else []
      else [] := by
  rw [groupOf,batch_filter]
  split
  · generalize List.range (lead x) = l
    induction l with
    | nil => simp [dump]
    | cons a l ih =>
      cases ha : chosen x S a <;> simp [dump,ha] at * <;> exact ih
  · rfl

theorem WC.dumpC (h : WC A f) (hs : SC A S) (ht : SC A T) (hi : NC A u) :
    WC A (fun x => dump ((groupOf (f x) (S x) (T x) (u x)).map (fun v => (u x,v)))) := by
  simp only [dump_group]
  have H := h.leading.concat (fun x v => if chosen (f x) (T x) v then
      true :: encNat (u x) ++ encNat v else [])
    (fun he _ _ hj => ((h.lift he).chosenC (ht.lift he) hj).pick
      (WC.cons true ((hi.lift he).enc.append hj.enc)) (emptyWC _))
  simpa only [decide_eq_true_eq] using (hs.mem hi).pick H (emptyWC A)

theorem poly_algorithm : PolyTime algorithm := by
  apply toPoly
  change WC input (fun x => dump (plan x (lead x)) ++ [false])
  refine WC.append ?_ (cb input false)
  simp only [plan,dump_range,part]
  refine idWC.leading.concat _ ?_
  intro δ D e he i _ hi
  have h := idWC.lift he
  have ha := h.stageC hi
  refine h.leading.concat _ ?_
  intro γ G a hd j _ hj
  have g := h.lift hd
  exact g.dumpC (ha.lift hd) (g.innerC (ha.lift hd)
    (fun _ => stageBound _ _ (Nat.le_succ _) (Nat.succ_pos _) _) hj) hj
end Machine

theorem quota_ge {x : L} {S : Bag} {c k : ℕ}
    (hc : c < lead x) (hk : k ≤ (pool x S k c (lead x)).length) : k ≤ quota x S := by
  have hb : k ≤ lead x := hk.trans (by simpa [pool] using
    (List.length_filter_le (fun v => !(decide (v ∈ S)) && near x k c v) (List.range (lead x))))
  have h : 1 ≤ centerScore x S k := by
    unfold centerScore
    apply le_trans _ (le_sup (f := fun c => if k ≤ (pool x S k c (lead x)).length
      then c+1 else 0) (mem_range.mpr hc))
    rw [if_pos hk];omega
  unfold quota
  apply le_trans _ (le_sup (f := fun l => if 1 ≤ centerScore x S l then l else 0)
    (mem_range.mpr (Nat.lt_succ_of_le hb)))
  rw [if_pos h]

theorem quota_spec (x : L) (S : Bag) (hn : 0 < lead x) :
    center x S < lead x ∧ (batch x S).length = quota x S := by
  by_cases h : quota x S = 0
  · have hc := Finset.sup_le (s := range (lead x))
      (f := fun c => if 0 ≤ (pool x S 0 c (lead x)).length then c+1 else 0)
      (a := lead x) (fun c h => by simp; exact mem_range.mp h)
    change centerScore x S 0 ≤ lead x at hc
    simp [center,batch,h]
    omega
  obtain ⟨k,_,he⟩ := exists_mem_eq_sup (range (lead x+1))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (fun k => if 1 ≤ centerScore x S k then k else 0)
  change quota x S = _ at he
  split at he
  case isFalse => contradiction
  rename_i H
  rw [← he] at H
  obtain ⟨c,hc,hc'⟩ := exists_mem_eq_sup (range (lead x)) ⟨0,mem_range.mpr hn⟩
    (fun c => if quota x S ≤ (pool x S (quota x S) c (lead x)).length then c+1 else 0)
  change centerScore x S (quota x S) = _ at hc'
  split at hc'
  case isFalse => omega
  rename_i hk
  have hcc : center x S = c := by simp [center,hc']
  exact ⟨hcc.symm ▸ mem_range.mp hc,by rw [batch,hcc,List.length_take,min_eq_left hk]⟩


theorem batch_nodup (x : L) (S : Bag) : (batch x S).Nodup :=
  (List.nodup_range.filter _).take

theorem innerMono (x : L) (A : Bag) : Monotone (inner x A) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem stageMono (x : L) : Monotone (stage x) :=
  monotone_nat_of_le_succ fun i => innerMono x (stage x i) (Nat.zero_le (lead x))

theorem stage_pos (x : L) (r : ℕ) : 1 ≤ (stage x r).card :=
  (show 1 ≤ (stage x 0).card by simp [stage]).trans
    (card_le_card (stageMono x (Nat.zero_le _)))

def Rich (x : L) (S : Bag) (k : ℕ) := ∃ c, c < lead x ∧ k ≤ (pool x S k c (lead x)).length

theorem Rich.smaller {x : L} {S T : Bag} {k : ℕ} (h : Rich x T k)
    (hst : S ⊆ T) : Rich x S k := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,h.trans ?_⟩
  have hs : (pool x T k c (lead x)).toFinset ⊆ (pool x S k c (lead x)).toFinset := by
    intro i hi
    simp [pool] at hi ⊢
    exact ⟨hi.1,fun h => hi.2.1 (hst h),hi.2.2⟩
  simpa only [pool,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    using card_le_card hs

theorem Rich.one {x : L} {S : Bag} (h : S.card < lead x) : Rich x S 1 := by
  obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (range (lead x)).card by simpa)
  refine ⟨v,mem_range.mp hv,List.length_pos_of_mem (a := v) ?_⟩
  simp [pool,near,hn,mem_range.mp hv]

theorem expand {x : L} {A : Bag} {k : ℕ} (ha : A ⊆ range (lead x))
    (h : Rich x (inner x A (lead x)) k) :
    (k+1)*A.card ≤ (inner x A (lead x)).card := by
  have hh (m : ℕ) (hm : m ≤ lead x) :
      k*(A ∩ range m).card + A.card ≤ (inner x A m).card := by
    induction m with
    | zero => simp [inner]
    | succ m ih =>
      have h₀ := ih (by omega)
      let B := inner x A m
      by_cases hi : m ∈ A
      · have he : A ∩ range (m+1) = insert m (A ∩ range m) := by
          ext j
          simp only [range_add_one,mem_inter,mem_insert]
          by_cases hj : j = m
          · simp [hj,hi]
          · simp [hj]
        have hd : Disjoint B (batch x B).toFinset := by
          refine disjoint_left.mpr fun v hv hv' => ?_
          have hv'' : v ∈ groupOf x A B m := by simpa [groupOf,hi] using hv'
          exact (groupBound _ _ _ _ _ hv'').2 hv
        obtain ⟨c,hc,hk⟩ := h.smaller (innerMono x A (show m ≤ lead x by omega))
        have hq : k ≤ quota x B := quota_ge hc hk
        rw [he,card_insert_of_notMem (by simp),Nat.mul_succ]
        change _ ≤ (B ∪ (groupOf x A B m).toFinset).card
        rw [groupOf,if_pos hi,card_union_of_disjoint hd,
          List.toFinset_card_of_nodup (batch_nodup _ _),(quota_spec _ _ (by omega)).2]
        change _ ≤ B.card at h₀
        omega
      · have he : A ∩ range (m+1) = A ∩ range m := by
          ext j
          simp only [range_add_one,mem_inter,mem_insert]
          by_cases hj : j = m
          · simp [hj,hi]
          · simp [hj]
        rw [he]
        exact h₀.trans (card_le_card (innerMono x A (Nat.le_succ _)))
  simpa only [inter_eq_left.mpr ha,Nat.succ_mul] using hh (lead x) le_rfl

theorem expanding {x : L} (hn : 0 < lead x) (r t k : ℕ)
    (h : Rich x (stage x (r+t)) k) :
    (k+1)^t * (stage x r).card ≤ (stage x (r+t)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp := ih (h.smaller (stageMono x (Nat.le_succ _)))
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ hp).trans
      (expand (stageBound x _ le_rfl hn (r+t)) h)

theorem finish_by {x : L} (hn : 0 < lead x) (r t : ℕ)
    (h : lead x ≤ 2^t * (stage x r).card) : stage x (r+t) = range (lead x) := by
  apply eq_of_subset_of_card_le (stageBound _ _ le_rfl hn _)
  rw [card_range]
  by_contra! hh
  exact hh.not_ge (h.trans (expanding hn r t 1 (Rich.one hh)))

theorem complete_stage {x : L} (hn : 0 < lead x) :
    stage x (lead x) = range (lead x) := by
  simpa using finish_by hn 0 (lead x) (by simpa [stage] using
    (Nat.lt_two_pow_self (n := lead x)).le)


section Metric
variable {n : ℕ} [NeZero n] {d : Fin n → Fin n → ℕ}
def radius (d : Fin n → Fin n → ℕ) := univ.sup (d 0)

theorem radial (d : Fin n → Fin n → ℕ) (i : Fin n) : d 0 i ≤ radius d :=
  le_sup (mem_univ i)

theorem diam (hd : IsFiniteMetric d) (a b : Fin n) : d a b ≤ 2 * radius d := by
  have h := hd.2.2 a 0 b
  rw [hd.2.1 a 0] at h
  have := radial d a
  have := radial d b
  omega

theorem scale_eq (d : Fin n → Fin n → ℕ) :
    scale (encMetric d) = (radius d).size := by
  unfold scale
  rw [lead_metric]
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    let i : Fin n := ⟨j,mem_range.mp hj⟩
    change bitsOf (encMetric d) (0 : Fin n).val i.val ≤ _
    rw [get_metric]
    exact Nat.size_le.mpr ((radial d i).trans_lt (Nat.size_le.mp le_rfl))
  · obtain ⟨j,_,hj⟩ := exists_mem_eq_sup univ univ_nonempty (d 0)
    change radius d = _ at hj
    rw [hj,← get_metric]
    exact le_sup (f := bitsOf (encMetric d) 0) (mem_range.mpr j.isLt)

theorem two_size_bound (r : ℕ) (hr : 0 < r) : 2^r.size ≤ 2*r := by
  have hh : 0 < r.size := Nat.lt_size.mpr (by rw [pow_zero];omega)
  have h := Nat.lt_size.mp (show r.size - 1 < r.size by omega)
  simpa only [← pow_succ',Nat.sub_add_cancel hh] using Nat.mul_le_mul_left 2 h

theorem near_dist (hd : IsFiniteMetric d) (c v : Fin n) (k : ℕ)
    (h : near (encMetric d) k c v = true) : k * d c v ≤ 2 * radius d := by
  simp only [near,Bool.or_eq_true,decide_eq_true_eq,get_metric,scale_eq] at h
  rcases h with (h|h)|h
  · simpa using (Nat.mul_le_mul_right (d c v) h).trans (by simpa using diam hd c v)
  · have := Nat.size_le.mp h.le
    simp at this
    simp [this]
  · by_cases h₀ : radius d = 0
    · have := diam hd c v
      simp [h₀] at this
      simp [this]
    calc
      _ ≤ 2^k * 2^(d c v).size :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.size_le.mp le_rfl).le
      _ = 2^((d c v).size+k) := by rw [add_comm,pow_add]
      _ ≤ 2^(radius d).size := Nat.pow_le_pow_right (by decide) h
      _ ≤ _ := two_size_bound _ (Nat.pos_of_ne_zero h₀)

theorem pair_dist (hd : IsFiniteMetric d) (S : Bag) (v w : Fin n)
    (hv : v.val ∈ batch (encMetric d) S) (hw : w.val ∈ batch (encMetric d) S) :
    d v w ≤ 4*radius d / quota (encMetric d) S := by
  let x := encMetric d
  have hn : 0 < lead x := by rw [show x = _ from rfl,lead_metric]; exact NeZero.pos n
  have hc := quota_spec x S hn
  let c : Fin n := ⟨center x S,by rw [← lead_metric d];exact hc.1⟩
  have hh (i : Fin n) (hi : i.val ∈ batch x S) :
      quota x S * d c i ≤ 2*radius d := by
    apply near_dist hd
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).2).2
  have hp : 0 < quota x S := hc.2 ▸ List.length_pos_of_mem hv
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [mul_comm]
  have h := hd.2.2 v c w
  rw [hd.2.1 v c] at h
  exact (Nat.mul_le_mul_left (quota x S) h).trans (by
    rw [mul_add]
    have := hh v hv
    have := hh w hw
    omega)

def move (d : Fin n → Fin n → ℕ) (s : SwarmState n) (u v : Fin n) : SwarmState n :=
  { pos := fun i => if i = u ∨ i = v then v else s.pos i
    time := fun i => if i = u ∨ i = v then s.time u + d (s.pos u) v else s.time i
    awake := fun i => if i = v then true else s.awake i }

omit [NeZero n] in
theorem step_eq {s : SwarmState n} {u v : Fin n}
    (hu : s.awake u = true) (hv : s.awake v = false) :
    stepState d s (u.val,v.val) = some (move d s u v) := by
  simp [stepState,move,hu,hv]

omit [NeZero n] in
theorem join_run {s t w : SwarmState n} {p q : Events}
    (h : runSched d s p = some t) (g : runSched d t q = some w) :
    runSched d s (p++q) = some w := by
  induction p generalizing s with
  | nil => simp [runSched] at h;exact h.symm ▸ g
  | cons a l ih =>
    simp only [List.cons_append,runSched] at h ⊢
    cases he : stepState d s a <;> simp [he] at h ⊢
    exact ih h

def Matches (s : SwarmState n) (S : Bag) := ∀ i, s.awake i = true ↔ i.val ∈ S

omit [NeZero n] in
theorem batch_run (d : Fin n → Fin n → ℕ) (u : Fin n) (l : List ℕ)
    (s : SwarmState n) (S : Bag) (hs : Matches s S) (hu : u.val ∈ S)
    (hnd : l.Nodup) (hl : ∀ j ∈ l, j < n ∧ j ∉ S)
    (D b t : ℕ) (hd : ∀ v : Fin n, v.val ∈ l → d (s.pos u) v ≤ D)
    (hp : ∀ v w : Fin n, v.val ∈ l → w.val ∈ l → d v w ≤ b)
    (ht : ∀ i, s.time i ≤ t) (hc : s.time u + D + l.length*b ≤ t) :
    ∃ w, runSched d s (l.map fun v => (u.val,v)) = some w ∧
      Matches w (S ∪ l.toFinset) ∧ (∀ i, w.time i ≤ t) ∧
      ∀ i : Fin n, i ≠ u → i.val ∈ S → w.time i = s.time i := by
  induction l generalizing s S D with
  | nil => exact ⟨s,rfl,by simpa,ht,fun _ _ _ => rfl⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    let v : Fin n := ⟨a,ha.1⟩
    have hv : s.awake v = false := Bool.eq_false_iff.mpr (fun h => ha.2 ((hs v).mp h))
    let z := move d s u v
    have hz : Matches z (insert a S) := by
      intro i
      by_cases h : i = v
      · subst i; simp [z,move,v]
      · have hi : i.val ≠ a := fun e => h (Fin.ext e)
        simp [z,move,h,hi,hs i]
    have hcost : s.time u + d (s.pos u) v + b + l.length*b ≤ t := by
      have := hd v (by simp [v])
      rw [List.length_cons,Nat.succ_mul] at hc
      omega
    rw [List.nodup_cons] at hnd
    have hl' (j) (hj : j ∈ l) : j < n ∧ j ∉ insert a S := by
      have h := hl j (by simp [hj])
      exact ⟨h.1,by simp [h.2,show j ≠ a from fun e => hnd.1 (e ▸ hj)]⟩
    have hzt (i) : z.time i ≤ t := by
      simp only [z,move]
      split
      · omega
      · exact ht _
    obtain ⟨w,hw,hws,hwt,hwu⟩ := ih z (insert a S) hz (mem_insert_of_mem hu)
      hnd.2 hl' b (by
        intro i hi
        simpa [z,move] using hp v i (by simp [v]) (by simp [hi]))
      (fun i j hi hj => hp i j (by simp [hi]) (by simp [hj])) hzt
      (by simpa [z,move] using hcost)
    refine ⟨w,?_,?_,hwt,?_⟩
    · rw [List.map_cons,runSched,step_eq ((hs u).mpr hu) hv]
      exact hw
    · simpa [union_insert,insert_union] using hws
    · intro i hi h
      rw [hwu i hi (mem_insert_of_mem h)]
      have hiv : i ≠ v := fun e => ha.2 (show v.val ∈ S from e ▸ h)
      simp [z,move,hi,hiv]


theorem part_next (x : L) (A : Bag) (m : ℕ) :
    part x A (m+1) = part x A m ++
      (groupOf x A (inner x A m) m).map (fun v => (m,v)) := by
  simp [part,List.range_succ]

theorem round_run (hd : IsFiniteMetric d) (s : SwarmState n) (A : Bag)
    (hs : Matches s A) (t : ℕ) (ht : ∀ i, s.time i ≤ t) (m : ℕ) (hm : m ≤ n) :
    ∃ w, runSched d s (part (encMetric d) A m) = some w ∧
      Matches w (inner (encMetric d) A m) ∧
      (∀ i, w.time i ≤ t + 6*radius d) ∧
      ∀ i : Fin n, m ≤ i.val → i.val ∈ A → w.time i ≤ t := by
  induction m with
  | zero =>
    exact ⟨s,rfl,hs,fun i => (ht i).trans (Nat.le_add_right _ _),fun i _ _ => ht i⟩
  | succ m ih =>
    obtain ⟨z,hz,hzs,hzt,hzu⟩ := ih (by omega)
    let x := encMetric d
    let B := inner x A m
    rw [part_next,inner]
    by_cases hi : m ∈ A
    · simp only [groupOf,if_pos hi]
      let u : Fin n := ⟨m,hm⟩
      have hab : A ⊆ B := innerMono x A (Nat.zero_le m)
      have hl (j) (hj : j ∈ batch x B) : j < n ∧ j ∉ B := by
        have h := groupBound x A B m j (by simpa [groupOf,hi])
        simpa [x,lead_metric] using h
      have hn : 0 < lead x := by simp [x,lead_metric,NeZero.pos]
      have hc : z.time u + 2*radius d + (batch x B).length * (4*radius d / quota x B)
          ≤ t+6*radius d := by
        rw [(quota_spec _ _ hn).2]
        have := hzu u le_rfl hi
        have := Nat.mul_div_le (4*radius d) (quota x B)
        omega
      obtain ⟨w,hw,hws,hwt,hwu⟩ := batch_run d u (batch x B) z B hzs (hab hi)
        (batch_nodup _ _) hl (2*radius d) (4*radius d / quota x B) _
        (fun v _ => diam hd _ v) (pair_dist hd B) hzt hc
      refine ⟨w,join_run hz hw,hws,hwt,?_⟩
      intro i h hj
      have hne : i ≠ u := fun e => (show m < i.val from h).ne (congrArg Fin.val e.symm)
      rw [hwu i hne (hab hj)]
      exact hzu i (by omega) hj
    · simp only [groupOf,if_neg hi,List.map_nil,List.append_nil,List.toFinset_nil,union_empty]
      exact ⟨z,hz,hzs,hzt,fun i h => hzu i (by omega)⟩

theorem plan_next (x : L) (r : ℕ) :
    plan x (r+1) = plan x r ++ part x (stage x r) (lead x) := by
  simp [plan,List.range_succ]

theorem plan_run (hd : IsFiniteMetric d) (r : ℕ) :
    ∃ w, runSched d (initState n) (plan (encMetric d) r) = some w ∧
      Matches w (stage (encMetric d) r) ∧ ∀ i, w.time i ≤ r*(6*radius d) := by
  induction r with
  | zero =>
    refine ⟨initState n,rfl,fun i => ?_,fun i => Nat.zero_le _⟩
    simp [initState,stage]
  | succ r ih =>
    obtain ⟨s,hs,hm,ht⟩ := ih
    obtain ⟨w,hw,hwm,hwt,_⟩ := round_run hd s _ hm _ ht (lead (encMetric d))
      (lead_metric d).le
    rw [plan_next,Nat.succ_mul]
    exact ⟨w,join_run hs hw,hwm,hwt⟩

theorem plan_stable {x : L} {r t : ℕ} (hr : stage x r = range (lead x))
    (ht : r ≤ t) : plan x t = plan x r := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have he (m : ℕ) : groupOf x (stage x i) (inner x (stage x i) m) m = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have h := groupBound _ _ _ _ _ hv
      have ha : v ∈ stage x r := hr.symm ▸ mem_range.mpr h.1
      exact h.2 (innerMono x (stage x i) (Nat.zero_le m) (stageMono x hi ha))
    rw [plan_next,ih]
    simp [part,he]

def answer (d : Fin n → Fin n → ℕ) := plan (encMetric d) (lead (encMetric d))

theorem answer_valid (hd : IsFiniteMetric d) : ValidSched d (answer d) := by
  obtain ⟨w,h,hm,_⟩ := plan_run hd (lead (encMetric d))
  refine ⟨w,h,fun i => (hm i).mpr ?_⟩
  rw [complete_stage (by rw [lead_metric];exact NeZero.pos _),lead_metric]
  exact mem_range.mpr i.isLt

theorem answer_time (hd : IsFiniteMetric d) {r : ℕ}
    (h : stage (encMetric d) r = range (lead (encMetric d))) :
    makespan d (answer d) ≤ r*(6*radius d) := by
  have hh (t) : makespan d (plan (encMetric d) t) ≤ t*(6*radius d) := by
    obtain ⟨w,hw,_,ht⟩ := plan_run hd t
    unfold makespan
    rw [hw]
    exact Finset.sup_le (fun i _ => ht i)
  unfold answer
  rcases le_total r (lead (encMetric d)) with he|he
  · rw [plan_stable h he]; exact hh r
  · exact (hh _).trans (Nat.mul_le_mul_right _ he)

theorem optimum (hd : IsFiniteMetric d) :
    ∃ w : SwarmState n, (∃ l, runSched d (initState n) l = some w) ∧
      (∀ i, w.awake i = true) ∧ ∀ i, w.time i ≤ optMakespan d := by
  have hh : {m : ℕ | ∃ l, ValidSched d l ∧ makespan d l = m}.Nonempty :=
    ⟨_,answer d,answer_valid hd,rfl⟩
  obtain ⟨l,⟨w,hw,ha⟩,he⟩ := Nat.sInf_mem hh
  refine ⟨w,⟨l,hw⟩,ha,fun i => ?_⟩
  unfold optMakespan
  rw [← he,makespan,hw]
  exact le_sup (mem_univ i)


-- b 记录首次被唤醒的时刻。对每个分界 t，记录跨越它的移动的终点。
-- 已经跨过分界的机器人此后不会再跨一次。
def crossed (s : SwarmState n) (b : Fin n → ℕ) (t : ℕ) :=
  univ.filter fun i => s.awake i = true ∧ b i < t ∧ t ≤ s.time i

def reaches (d : Fin n → Fin n → ℕ) (C : Finset (Fin n)) (t : ℕ)
    (i : Fin n) (a : ℕ) := t ≤ a → ∃ c ∈ C, t + d c i ≤ a

def Cover (d : Fin n → Fin n → ℕ) (s : SwarmState n) (b : Fin n → ℕ) (t : ℕ) :=
  ∃ C : Finset (Fin n), C.card ≤ (crossed s b t).card + 1 ∧
    ∀ i, s.awake i = true →
      reaches d C t i (b i) ∧ reaches d C t (s.pos i) (s.time i)

def Record (d : Fin n → Fin n → ℕ) (s : SwarmState n) (b : Fin n → ℕ) :=
  (∀ i, s.awake i = true → b i ≤ s.time i ∧ d 0 i ≤ b i ∧ d 0 (s.pos i) ≤ s.time i) ∧
  ∀ t, Cover d s b t

omit [NeZero n] in
theorem reaches.more {C E : Finset (Fin n)} {t a : ℕ} {i : Fin n}
    (h : reaches d C t i a) (he : C ⊆ E) : reaches d E t i a := by
  intro ht
  obtain ⟨c,hc,h⟩ := h ht
  exact ⟨c,he hc,h⟩

omit [NeZero n] in
theorem move_mono (d : Fin n → Fin n → ℕ) {s : SwarmState n} {v : Fin n}
    (hv : s.awake v = false) (u i : Fin n) (hi : s.awake i = true) :
    s.time i ≤ (move d s u v).time i := by
  have hn : i ≠ v := by rintro rfl; simp [hi] at hv
  by_cases h : i = u
  · subst i; simp [move]
  · simp [move,h,hn]

theorem record_move (hd : IsFiniteMetric d) {s : SwarmState n} {u v : Fin n}
    {b : Fin n → ℕ} (hr : Record d s b) (hu : s.awake u = true) (hv : s.awake v = false) :
    Record d (move d s u v) (Function.update b v (s.time u + d (s.pos u) v)) := by
  let a := s.time u + d (s.pos u) v
  let z := move d s u v
  let b' := Function.update b v a
  have huv : u ≠ v := by rintro rfl; simp [hu] at hv
  have ho : d 0 v ≤ a :=
    (hd.2.2 0 (s.pos u) v).trans (Nat.add_le_add_right (hr.1 u hu).2.2 _)
  constructor
  · intro i hi
    by_cases h : i = v
    · subst i; simpa [move] using ho
    · have hi' : s.awake i = true := by simpa [move,h] using hi
      simp only [Function.update_of_ne h]
      refine ⟨(hr.1 i hi').1.trans (move_mono d hv u i hi'),(hr.1 i hi').2.1,?_⟩
      by_cases hiu : i = u
      · subst i;simpa [move] using ho
      · simpa [move,hiu,h] using (hr.1 i hi').2.2
  intro t
  obtain ⟨C,hc,hcov⟩ := hr.2 t
  let E := if s.time u < t ∧ t ≤ a then insert v C else C
  have hce : C ⊆ E := by unfold E; split; exact subset_insert _ _; exact Subset.rfl
  have hinc : crossed s b t ⊆ crossed z b' t := by
    intro i hi
    simp only [crossed,mem_filter,mem_univ,true_and] at hi ⊢
    have hn : i ≠ v := by rintro rfl; simp [hv] at hi
    exact ⟨by simpa [z,move,hn] using hi.1,
      by simpa [b',hn] using hi.2.1,hi.2.2.trans (move_mono d hv u i hi.1)⟩
  have hcard : E.card ≤ (crossed z b' t).card + 1 := by
    unfold E
    split
    next h =>
      have hn : u ∉ crossed s b t := by simp [crossed,h.1.not_ge]
      have hi : u ∈ crossed z b' t := by
        simp [crossed,z,move,b',huv,hu,(hr.1 u hu).1.trans_lt h.1,show t ≤ s.time u +
          d (s.pos u) v from h.2]
      have hh := card_le_card (insert_subset hi hinc)
      rw [card_insert_of_notMem hn] at hh
      have := card_insert_le v C
      omega
    next => exact hc.trans (Nat.add_le_add_right (card_le_card hinc) _)
  have hre : reaches d E t v a := by
    intro ht
    by_cases h : s.time u < t
    · exact ⟨v,by simp [E,h,ht],by simpa [hd.1]⟩
    obtain ⟨c,hcc,hct⟩ := (hcov u hu).2 (by omega)
    refine ⟨c,hce hcc,?_⟩
    have := hd.2.2 c (s.pos u) v
    unfold a; omega
  refine ⟨E,hcard,?_⟩
  intro i hi
  by_cases h : i = v
  · subst i
    simp only [move,Function.update_self,or_true,if_true]
    exact ⟨hre,hre⟩
  have hi' : s.awake i = true := by simpa [move,h] using hi
  simp only [Function.update_of_ne h]
  refine ⟨(hcov i hi').1.more hce,?_⟩
  by_cases h' : i = u
  · subst i;simpa [move,a] using hre
  · simpa [move,h,h'] using (hcov i hi').2.more hce

theorem record_of_run (hd : IsFiniteMetric d) {s w : SwarmState n} {l : Events}
    (h : runSched d s l = some w) (hs : ∃ b, Record d s b) :
    ∃ b, Record d w b := by
  induction l generalizing s with
  | nil => simp [runSched] at h; exact h ▸ hs
  | cons e l ih =>
    obtain ⟨b,hb⟩ := hs
    rw [runSched] at h
    by_cases hu : e.1 < n
    · by_cases hv : e.2 < n
      · let u : Fin n := ⟨e.1,hu⟩
        let v : Fin n := ⟨e.2,hv⟩
        by_cases he : s.awake u = true ∧ s.awake v = false
        · have heq : stepState d s e = some (move d s u v) := step_eq he.1 he.2
          rw [heq,Option.bind_some] at h
          exact ih h ⟨_,record_move hd hb he.1 he.2⟩
        · simp [stepState,hu,hv,show ¬(s.awake ⟨e.1,hu⟩ = true ∧
            s.awake ⟨e.2,hv⟩ = false) from he] at h
      · simp [stepState,hu,hv] at h
    · simp [stepState,hu] at h

theorem best_record (hd : IsFiniteMetric d) :
    ∃ (w : SwarmState n) (b : Fin n → ℕ), Record d w b ∧
      (∀ i, w.awake i = true) ∧ ∀ i, w.time i ≤ optMakespan d := by
  obtain ⟨w,⟨l,hl⟩,ha,ht⟩ := optimum hd
  have init : Record d (initState n) (fun _ => 0) := by
    have hi (i : Fin n) (h : (initState n).awake i = true) : i = 0 :=
      Fin.ext (by simpa [initState] using h)
    constructor
    · intro i h; rw [hi i h];simp [initState,hd.1]
    · intro t
      refine ⟨{0},by simp,fun i h => ?_⟩
      rw [hi i h]
      simp [initState,reaches,hd.1]
  obtain ⟨b,hb⟩ := record_of_run hd hl ⟨_,init⟩
  exact ⟨w,b,hb,ha,ht⟩

theorem rad_opt (hd : IsFiniteMetric d) : radius d ≤ optMakespan d := by
  obtain ⟨w,b,hb,ha,ht⟩ := best_record hd
  exact Finset.sup_le fun i _ => (hb.1 i (ha i)).2.1.trans ((hb.1 i (ha i)).1.trans (ht i))


def window (d : Fin n → Fin n → ℕ) (k : ℕ) := radius d / 2^k + 1

theorem window_near (c v : Fin n) (k : ℕ) (h : d c v < window d k) :
    near (encMetric d) k c v = true := by
  simp only [near,Bool.or_eq_true,decide_eq_true_eq,get_metric,scale_eq]
  unfold window at h
  by_cases hz : d c v = 0
  · left;right; simp [hz]
  right
  have he : 2^k ≤ radius d :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mp
      (show 1 ≤ radius d / 2^k by omega) |>.trans' (by simp)
  have hk := Nat.lt_size.mpr he
  have hm : d c v * 2^k ≤ radius d :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
  have hl : d c v < 2^((radius d).size - k) := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2^k)
    rw [← pow_add,Nat.sub_add_cancel hk.le]
    exact hm.trans_lt (Nat.size_le.mp le_rfl)
  have := Nat.size_le.mpr hl
  omega

def early (b : Fin n → ℕ) (t : ℕ) := univ.filter fun i => b i < t

theorem sparse_step {S : Bag} {k : ℕ} (hs : ¬Rich (encMetric d) S k)
    {s : SwarmState n} {b : Fin n → ℕ} (ha : ∀ i, s.awake i = true)
    (hr : Record d s b) (t : ℕ) :
    (early b (t+window d k)).card ≤
      (early b t).card + S.card + ((early b t).card+1)*k := by
  let x := encMetric d
  obtain ⟨C,hc,hcov⟩ := hr.2 t
  have hcc : C.card ≤ (early b t).card+1 := by
    refine hc.trans (Nat.add_le_add_right (card_le_card ?_) 1)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2.1⟩
  let ball := fun c : Fin n => (pool x S k c.val (lead x)).toFinset
  have hb (c : Fin n) : (ball c).card ≤ k := by
    have hcn : c.val < lead x := by simp [x,lead_metric]
    have h : (pool x S k c.val (lead x)).length < k :=
      lt_of_not_ge (fun he => hs ⟨_,hcn,he⟩)
    simpa only [ball,pool,List.toFinset_card_of_nodup (List.nodup_range.filter _)] using h.le
  have hu : (C.biUnion ball).card ≤ ((early b t).card+1)*k := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _c ∈ C, k := sum_le_sum (fun c _ => hb c)
      _ = C.card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcc
  let ids := fun (a : Finset (Fin n)) => a.image Fin.val
  have hsub : ids (early b (t+window d k)) ⊆
      (ids (early b t) ∪ S) ∪ C.biUnion ball := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_cases he : b i < t
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _,he⟩)))
    by_cases hS : i.val ∈ S
    · exact mem_union_left _ (mem_union_right _ hS)
    obtain ⟨c,hc,hd⟩ := (hcov i (ha i)).1 (le_of_not_gt he)
    have h₀ := (mem_filter.mp hi).2
    have h₁ := window_near c i k (d := d) (by omega)
    apply mem_union_right
    exact mem_biUnion.mpr ⟨c,hc,by simp [ball,pool,x,lead_metric,i.isLt,hS,h₁]⟩
  have hids (a : Finset (Fin n)) : (ids a).card = a.card :=
    card_image_of_injective _ Fin.val_injective
  rw [← hids (early b (t+window d k))]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans (by rw [hids])) hu

def epochs (d : Fin n → Fin n → ℕ) (k : ℕ) := optMakespan d / window d k + 1

theorem sparse_size (hd : IsFiniteMetric d) {S : Bag} {k : ℕ}
    (hp : 1 ≤ S.card) (hs : ¬ Rich (encMetric d) S k) :
    n ≤ 2^((2*k+3)*epochs d k) * S.card := by
  obtain ⟨w,b,hr,ha,ht⟩ := best_record hd
  have bound (j : ℕ) : (early b (j*window d k)).card ≤ 2^((2*k+3)*j) * S.card := by
    induction j with
    | zero => simp [early]
    | succ j ih =>
      rw [Nat.succ_mul,Nat.mul_succ,pow_add,mul_comm (2^((2*k+3)*j)),mul_assoc]
      let m := 2^((2*k+3)*j)*S.card
      have hm : S.card ≤ m :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have h1 : 1 ≤ m := hp.trans hm
      apply (sparse_step hs ha hr _).trans
      refine le_trans ?_ (Nat.mul_le_mul_right m (Nat.lt_two_pow_self (n := 2*k+3)).le)
      change _ ≤ m at ih
      nlinarith [Nat.mul_le_mul_right k (Nat.add_le_add ih h1)]
  have he : early b (epochs d k * window d k) = univ := by
    ext i
    simp only [early,mem_filter,mem_univ,true_and,iff_true]
    have h := (hr.1 i (ha i)).1.trans (ht i)
    exact h.trans_lt (by
      rw [epochs,← Nat.div_lt_iff_lt_mul (show 0 < window d k from Nat.succ_pos _)]
      omega)
  simpa only [he,card_univ,Fintype.card_fin] using bound (epochs d k)

theorem epochs_cost (hd : IsFiniteMetric d) (k : ℕ) :
    epochs d k * radius d ≤ (2^k+1) * optMakespan d := by
  have hw : radius d ≤ window d k * 2^k := by
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp
      (Nat.lt_succ_self (radius d / 2^k))).le
  rw [epochs,Nat.succ_mul,Nat.succ_mul]
  refine Nat.add_le_add ?_ (rad_opt hd)
  calc
    _ ≤ optMakespan d / window d k * (window d k * 2^k) := Nat.mul_le_mul_left _ hw
    _ = 2^k * (optMakespan d / window d k * window d k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)


-- j 只出现在分析中。同一个调度同时满足下列所有界。
def blockSize (j : ℕ) := 2^(j+1)
def firstRounds (n j : ℕ) := Nat.log 2 n / (j+1) + 1

theorem eventually_sparse {x : L} (hn : 0 < lead x) (j : ℕ) :
    ¬ Rich x (stage x (firstRounds (lead x) j)) (blockSize j) := by
  let r := firstRounds (lead x) j
  intro h
  have he : (blockSize j + 1)^r ≤ (stage x r).card := by
    simpa [stage] using expanding hn 0 r (blockSize j) (by simpa [r] using h)
  have hu : (stage x r).card ≤ lead x := by
    simpa using card_le_card (stageBound x _ le_rfl hn r)
  have hpow : Nat.log 2 (lead x) < r*(j+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp (Nat.lt_succ_self _)
  have hh : lead x < (blockSize j+1)^r := by
    calc
      _ < 2^(Nat.log 2 (lead x)+1) := Nat.lt_pow_succ_log_self (by decide) _
      _ ≤ 2^(r*(j+1)) := Nat.pow_le_pow_right (by decide) hpow
      _ = blockSize j ^ r := by rw [mul_comm r,pow_mul,blockSize]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _
  exact hh.not_ge (he.trans hu)

def overhead (j : ℕ) := 1 + (2*blockSize j+3)*(2^(blockSize j)+1)
def bound (n j : ℕ) := 6 * (Nat.log 2 n / (j+1) + overhead j)

theorem approximation (hd : IsFiniteMetric d) (j : ℕ) :
    makespan d (answer d) ≤ bound n j * optMakespan d := by
  let x := encMetric d
  let k := blockSize j
  let r := firstRounds n j
  let t := (2*k+3)*epochs d k
  have he : lead x = n := lead_metric d
  have hn : 0 < lead x := he.symm ▸ NeZero.pos n
  have hs : ¬ Rich x (stage x r) k := by
    simpa only [he] using eventually_sparse hn j
  have h : stage x (r+t) = range (lead x) :=
    finish_by hn r t (he.le.trans (sparse_size hd (stage_pos x r) hs))
  apply (answer_time hd h).trans
  calc
    _ = 6 * (r*radius d + (2*k+3)*(epochs d k * radius d)) := by unfold t; ring
    _ ≤ 6 * (r*optMakespan d + (2*k+3)*((2^k+1)*optMakespan d)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left r (rad_opt hd))
        (Nat.mul_le_mul_left _ (epochs_cost hd k)))
    _ = bound n j * optMakespan d := by unfold bound overhead r firstRounds k; ring
end Metric

def factor (n : ℕ) := sInf (Set.range (bound n))

theorem approx_factor {n : ℕ} [NeZero n] {d : Fin n → Fin n → ℕ} (hd : IsFiniteMetric d) :
    makespan d (answer d) ≤ factor n * optMakespan d := by
  obtain ⟨j,hj⟩ := Nat.sInf_mem (Set.range_nonempty (bound n))
  rw [factor,← hj]
  exact approximation hd j

open Filter

theorem sublog :
    Tendsto (fun n : ℕ => (factor n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (12 / (ε * Real.log 2))
  have hj' : 12 ≤ (j+1 : ℕ) * (ε * Real.log 2) := by
    push_cast
    have := (div_lt_iff₀ (mul_pos hε hl)).mp hj
    linarith [mul_pos hε hl]
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    ht.eventually (eventually_gt_atTop (12 * (overhead j : ℝ) / ε))] with n hn hbig
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hcost := (div_lt_iff₀ hε).mp hbig
  have hlb : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  let q := Nat.log 2 n / (j+1)
  have hq : (q : ℝ) * ↑(j+1 : ℕ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) (j+1)
  have hq' : 12 * (q : ℝ) ≤ Real.log (n : ℝ) * ε := by
    calc
      _ = (q : ℝ) * 12 := mul_comm _ _
      _ ≤ (q : ℝ) * (↑(j+1 : ℕ) * (ε * Real.log 2)) := mul_le_mul_of_nonneg_left hj' (by positivity)
      _ = ((q : ℝ) * ↑(j+1 : ℕ) * Real.log 2) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hq hl.le).trans hlb) hε.le
  have hf : factor n ≤ bound n j := Nat.sInf_le (Set.mem_range_self j)
  have hb : (factor n : ℝ) ≤ 6 * ((q : ℝ) + (overhead j : ℝ)) := by
    exact_mod_cast (show factor n ≤ 6*(q+overhead j) from hf)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hln]
  linarith

end Freeze

open Freeze

theorem OMA.solution : type_of% @OMA.S_e_topp35_freezetag_metric.main := by
  refine ⟨algorithm,(fun n => (factor n : ℝ)),Machine.poly_algorithm,sublog,?_⟩
  intro n d hn hd
  let : NeZero n := ⟨by omega⟩
  refine ⟨answer d,rfl,answer_valid hd,?_⟩
  change (makespan d (answer d) : ℝ) ≤ (factor n : ℝ) * (optMakespan d : ℝ)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (approx_factor hd)

