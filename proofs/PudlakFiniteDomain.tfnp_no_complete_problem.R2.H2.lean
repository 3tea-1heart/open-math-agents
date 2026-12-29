import OMAReductions.R_PudlakFiniteDomain_tfnp_no_complete_problem_R2
import Mathlib

/-! A single polynomial-time evaluator for the first bit of a bounded decoder. -/

-- Credit: @billylubanski with Codex (gpt-6.3-astra).
-- Pudlak, Incompleteness in the finite domain, Lemma 5.5.
-- Package the query separately from a clocked machine computing the first
-- output bit. The clock is a polynomial in the original input length.
-- Both the projection and the evaluator are independent of that polynomial.

-- Unconditional compiler, instance construction and universal machine
-- by @nijv, with name compression by @Ciphore. No complexity assumption is used.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7be464f55f9c332651cc2986cd11db54558513ee/proofs/PudlakFiniteDomain.tfnp_no_complete_problem.variants.exists_of_NP_eq_coNP.lean#L2-L5622 (via LTS Wiki)
section Compiler
open Bool renaming and_eq_true → qc
open Finset renaming sum_range_succ → qo
open Fintype renaming equivFin → qb,card → qm
open Function renaming update → z9,update_self → zv,iterate_succ_apply → x2,update_idem → x5,update_of_ne → xc,iterate_add_apply → xi
open List renaming replicate → z0,head?_cons → z2,tail_cons → z3,length_cons → z4,head?_nil → z5,tail_nil → z6,append_assoc → z7,singleton_append → za,nil_append → zb,cons_append → zc,replicate_succ → zd,reverse_cons → ze,length_append → zf,append_nil → zg,length_nil → zh,replicate_zero → zi,length_reverse → zj,getElem?_append_left → zk,reverse_nil → zl,reverse_reverse → zn,length_replicate → zo,eq_nil_of_length_eq_zero → zu,map_cons → x3,flatten_cons → x4,idxOf_lt_length_of_mem → x7,map_nil → x8,flatten_nil → x9,map → xa,map_append → xd,reverse_append → xf,map_id → xm,length → xn,reverse_replicate → xp,flatMap_append → xq,replicate_add → xt,getElem?_append_right → xu,mem_finRange → xw,finRange → xx,flatMap_nil → xz,mem_append → q1,length_singleton → q2,getElem_idxOf → q5,mem_map → q7,flatMap_cons → q9,getElem_map → qa,range → qf,mem_dedup → qg,mem_cons → qh,reverse_singleton → qn,length_finRange → qp,mem_cons_self → qs,map_singleton → qt,range_succ → qx,length_map → qy
open Nat renaming mul_le_mul_left → x0,zero_add → x6,add_comm → xe,strong_induction_on → xh,mul_succ → xj,add_zero → xo,zero_mul → q6,add_sub_cancel_left → qk,lt_trans → ql,pow_le_pow_left → qr,le_add_right → qv,mul_le_mul → qz,add_le_add → j0
open Option renaming isSome → z1,getD → z8,map_eq_none_iff → zp,map_eq_some_iff → xb,bind_some → xg,map_some → xl,bind_none → xy,bind_eq_some_iff → q0,map → q4,map_none → qd,getD_some → qu
open Option.some renaming injEq → q8,inj → qw
open Polynomial renaming eval_add → zm,eval_X → zq,C → zt,eval_C → zx,eval_mul → zz,X → x1,eval_pow → xk,eval_zero → q3,eval_eq_sum_range → qe,induction_on' → qi,eval_monomial → qj,eval_one → qq
namespace PudlakMod1

open Computability Turing ComplexityTheory

inductive FlatInstr where
  | jump (next : ℕ)
  | push (stk : ℕ) (bit : Bool) (next : ℕ)
  | pop (stk : ℕ) (onEmpty onFalse onTrue : ℕ)
  | halt

structure FlatCfg where
  pc : Option ℕ
  stks : List (List Bool)

def getStk : List (List Bool) → ℕ → List Bool
  | [], _ => []
  | s :: _, 0 => s
  | _ :: ss, k + 1 => getStk ss k

def pushStk : List (List Bool) → ℕ → Bool → List (List Bool)
  | [], 0, b => [[b]]
  | s :: ss, 0, b => (b :: s) :: ss
  | [], k + 1, b => [] :: pushStk [] k b
  | s :: ss, k + 1, b => s :: pushStk ss k b

def popStk : List (List Bool) → ℕ → Option Bool × List (List Bool)
  | [], 0 => (none, [])
  | [] :: ss, 0 => (none, [] :: ss)
  | (b :: s) :: ss, 0 => (some b, s :: ss)
  | [], k + 1 =>
    let p := popStk [] k
    (p.1, [] :: p.2)
  | s :: ss, k + 1 =>
    let p := popStk ss k
    (p.1, s :: p.2)

@[simp]
lemma getStk_nil (k : ℕ) : getStk [] k = [] := by
  cases k <;> rfl

lemma getStk_pushStk_self (stks : List (List Bool)) (k : ℕ) (b : Bool) :
    getStk (pushStk stks k b) k = b :: getStk stks k := by
  induction k generalizing stks with
  | zero => cases stks <;> rfl
  | succ k ih => cases stks <;> exact ih _

lemma getStk_pushStk_ne (stks : List (List Bool)) {k j : ℕ} (b : Bool) (hne : j ≠ k) :
    getStk (pushStk stks k b) j = getStk stks j := by
  induction k generalizing stks j with
  | zero =>
    cases j with
    | zero => exact (hne rfl).elim
    | succ j => cases stks <;> rfl
  | succ k ih =>
    cases j with
    | zero => cases stks <;> rfl
    | succ j =>
      have hne' : j ≠ k := fun h => hne (congr_arg Nat.succ h)
      cases stks <;> exact ih _ hne'

lemma fst_popStk (stks : List (List Bool)) (k : ℕ) :
    (popStk stks k).1 = (getStk stks k).head? := by
  induction k generalizing stks with
  | zero =>
    rcases stks with _ | ⟨_ | ⟨b, s⟩, ss⟩ <;> rfl
  | succ k ih =>
    cases stks with
    | nil => exact ih []
    | cons s ss => simp only [popStk, getStk]; exact ih ss

lemma getStk_popStk_self (stks : List (List Bool)) (k : ℕ) :
    getStk (popStk stks k).2 k = (getStk stks k).tail := by
  induction k generalizing stks with
  | zero =>
    rcases stks with _ | ⟨_ | ⟨b, s⟩, ss⟩ <;> rfl
  | succ k ih =>
    cases stks with
    | nil => exact ih []
    | cons s ss => simp only [popStk, getStk]; exact ih ss

lemma getStk_popStk_ne (stks : List (List Bool)) {k j : ℕ} (hne : j ≠ k) :
    getStk (popStk stks k).2 j = getStk stks j := by
  induction k generalizing stks j with
  | zero =>
    cases j with
    | zero => exact (hne rfl).elim
    | succ j =>
      rcases stks with _ | ⟨_ | ⟨b, s⟩, ss⟩ <;> rfl
  | succ k ih =>
    cases j with
    | zero =>
      cases stks <;> simp [popStk, getStk]
    | succ j =>
      have hne' : j ≠ k := fun h => hne (congr_arg Nat.succ h)
      cases stks with
      | nil => exact ih [] hne'
      | cons s ss => simp only [popStk, getStk]; exact ih ss hne'

def flatStep (prog : List FlatInstr) (c : FlatCfg) : FlatCfg :=
  match c.pc with
  | none => c
  | some idx =>
    match prog[idx]? with
    | none => ⟨none, c.stks⟩
    | some .halt => ⟨none, c.stks⟩
    | some (.jump next) => ⟨some next, c.stks⟩
    | some (.push k b next) => ⟨some next, pushStk c.stks k b⟩
    | some (.pop k onE onF onT) =>
      let res := popStk c.stks k
      match res.1 with
      | none => ⟨some onE, res.2⟩
      | some false => ⟨some onF, res.2⟩
      | some true => ⟨some onT, res.2⟩

lemma flatStep_halted (prog : List FlatInstr) (stks : List (List Bool)) (t : ℕ) :
    (flatStep prog)^[t] ⟨none, stks⟩ = ⟨none, stks⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma flatStep_add (prog : List FlatInstr) (t₁ t₂ : ℕ) (c₀ c₁ c₂ : FlatCfg)
    (h₁ : (flatStep prog)^[t₁] c₀ = c₁)
    (h₂ : (flatStep prog)^[t₂] c₁ = c₂) :
    (flatStep prog)^[t₁ + t₂] c₀ = c₂ := by
  rw [xe, xi, h₁, h₂]

def FlatReachesIn (prog : List FlatInstr) (c₁ c₂ : FlatCfg) (budget : ℕ) : Prop :=
  ∃ t ≤ budget, (flatStep prog)^[t] c₁ = c₂

lemma FlatReachesIn.refl (prog : List FlatInstr) (c : FlatCfg) :
    FlatReachesIn prog c c 0 := ⟨0, le_rfl, rfl⟩

lemma FlatReachesIn.step {prog : List FlatInstr} {c₁ c₂ : FlatCfg}
    (h : flatStep prog c₁ = c₂) : FlatReachesIn prog c₁ c₂ 1 :=
  ⟨1, le_rfl, h⟩

lemma FlatReachesIn.trans {prog : List FlatInstr} {c₁ c₂ c₃ : FlatCfg} {b₁ b₂ : ℕ}
    (h₁ : FlatReachesIn prog c₁ c₂ b₁) (h₂ : FlatReachesIn prog c₂ c₃ b₂) :
    FlatReachesIn prog c₁ c₃ (b₁ + b₂) := by
  obtain ⟨t₁, ht₁, he₁⟩ := h₁
  obtain ⟨t₂, ht₂, he₂⟩ := h₂
  exact ⟨t₁ + t₂, by omega, flatStep_add prog t₁ t₂ c₁ c₂ c₃ he₁ he₂⟩

lemma FlatReachesIn.mono {prog : List FlatInstr} {c₁ c₂ : FlatCfg} {b₁ b₂ : ℕ}
    (h : FlatReachesIn prog c₁ c₂ b₁) (hb : b₁ ≤ b₂) : FlatReachesIn prog c₁ c₂ b₂ := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht.trans hb, he⟩

lemma FlatReachesIn.to_exact_halted {prog : List FlatInstr} {c₀ : FlatCfg}
    {stks : List (List Bool)} {B : ℕ}
    (h : FlatReachesIn prog c₀ ⟨none, stks⟩ B) :
    (flatStep prog)^[B] c₀ = ⟨none, stks⟩ := by
  obtain ⟨t, ht, he⟩ := h
  have hrem : B = t + (B - t) := by omega
  rw [hrem]
  exact flatStep_add prog t (B - t) c₀ ⟨none, stks⟩ ⟨none, stks⟩ he
    (flatStep_halted prog stks (B - t))

def flatEval (prog : List FlatInstr) (inp : List Bool) (steps : ℕ) : Bool :=
  let c := (flatStep prog)^[steps] ⟨some 0, [inp]⟩
  c.pc.isNone && ((getStk c.stks 0).head?.getD false)

/- ### Micro-code emitters for pushing and popping unary-indexed symbols -/

lemma getElem?_append_singleton {α : Type*} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  rw [xu le_rfl, Nat.sub_self]
  rfl

def emitPushFalses (base stk : ℕ) : ℕ → ℕ → List FlatInstr → ℕ × List FlatInstr
  | 0, afterPc, code => (afterPc, code)
  | r + 1, afterPc, code =>
    let (nextPc, code') := emitPushFalses base stk r afterPc code
    let myPc := base + code'.length
    (myPc, code' ++ [.push stk false nextPc])

def emitPushSym (base stk r afterPc : ℕ) (code : List FlatInstr) : ℕ × List FlatInstr :=
  let (falsesPc, code') := emitPushFalses base stk r afterPc code
  let myPc := base + code'.length
  (myPc, code' ++ [.push stk true falsesPc])

lemma emitPushFalses_prefix (base stk r afterPc : ℕ) (code : List FlatInstr) :
    ∃ ext, (emitPushFalses base stk r afterPc code).2 = code ++ ext := by
  induction r generalizing afterPc code with
  | zero => exact ⟨[], by simp [emitPushFalses]⟩
  | succ r ih =>
    dsimp only [emitPushFalses]
    obtain ⟨ext, hext⟩ := ih afterPc code
    exact ⟨ext ++ [.push stk false (emitPushFalses base stk r afterPc code).1],
      by rw [hext, z7]⟩

lemma emitPushSym_prefix (base stk r afterPc : ℕ) (code : List FlatInstr) :
    ∃ ext, (emitPushSym base stk r afterPc code).2 = code ++ ext := by
  dsimp only [emitPushSym]
  obtain ⟨ext, hext⟩ := emitPushFalses_prefix base stk r afterPc code
  exact ⟨ext ++ [.push stk true (emitPushFalses base stk r afterPc code).1],
    by rw [hext, z7]⟩

lemma replicate_false_cons_comm (r : ℕ) (s : List Bool) :
    z0 r false ++ false :: s = false :: (z0 r false ++ s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [zd, zc]
    rw [ih]

lemma pushStk_iter_false (prog : List FlatInstr) (base stk : ℕ) :
    ∀ (r afterPc : ℕ) (code : List FlatInstr) (stks : List (List Bool)),
      (∀ i < (emitPushFalses base stk r afterPc code).2.length,
        prog[base + i]? = (emitPushFalses base stk r afterPc code).2[i]?) →
      ∃ stks',
        FlatReachesIn prog ⟨some (emitPushFalses base stk r afterPc code).1, stks⟩
          ⟨some afterPc, stks'⟩ r ∧
        getStk stks' stk = z0 r false ++ getStk stks stk ∧
        ∀ j, j ≠ stk → getStk stks' j = getStk stks j
  | 0, afterPc, _, stks, _ =>
    ⟨stks, FlatReachesIn.refl _ _, by simp, fun _ _ => rfl⟩
  | r + 1, afterPc, code, stks, hprog => by
    dsimp only [emitPushFalses] at hprog ⊢
    let res := emitPushFalses base stk r afterPc code
    have hlen_lt : res.2.length < (res.2 ++ [FlatInstr.push stk false res.1]).length := by simp
    have hmy : prog[base + res.2.length]? = some (.push stk false res.1) := by
      rw [hprog res.2.length hlen_lt]
      exact getElem?_append_singleton res.2 _
    have hstep1 : flatStep prog ⟨some (base + res.2.length), stks⟩ =
        ⟨some res.1, pushStk stks stk false⟩ := by
      change (match prog[base + res.2.length]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push k b next) => _ | some (.pop _ _ _ _) => _) = _
      rw [hmy]
    have hprog_inner : ∀ i < res.2.length, prog[base + i]? = res.2[i]? := by
      intro i hi
      rw [hprog i (ql hi hlen_lt), zk hi]
    obtain ⟨stks', hreach, hself, hother⟩ :=
      pushStk_iter_false prog base stk r afterPc code (pushStk stks stk false) hprog_inner
    refine ⟨stks', ?_, ?_, ?_⟩
    · have htr := (FlatReachesIn.step hstep1).trans hreach
      simpa [xe] using htr
    · rw [hself, getStk_pushStk_self, zd, zc,
        replicate_false_cons_comm]
    · intro j hj
      rw [hother j hj, getStk_pushStk_ne _ _ hj]

lemma emitPushSym_spec (prog : List FlatInstr) (base stk r afterPc : ℕ)
    (code : List FlatInstr) (stks : List (List Bool))
    (hprog : ∀ i < (emitPushSym base stk r afterPc code).2.length,
      prog[base + i]? = (emitPushSym base stk r afterPc code).2[i]?) :
    ∃ stks',
      FlatReachesIn prog ⟨some (emitPushSym base stk r afterPc code).1, stks⟩
        ⟨some afterPc, stks'⟩ (r + 1) ∧
      getStk stks' stk = (z0 r false ++ [true]) ++ getStk stks stk ∧
      ∀ j, j ≠ stk → getStk stks' j = getStk stks j := by
  dsimp only [emitPushSym] at hprog ⊢
  let res := emitPushFalses base stk r afterPc code
  have hlen_lt : res.2.length < (res.2 ++ [FlatInstr.push stk true res.1]).length := by simp
  have hmy : prog[base + res.2.length]? = some (.push stk true res.1) := by
    rw [hprog res.2.length hlen_lt]
    exact getElem?_append_singleton res.2 _
  have hstep1 : flatStep prog ⟨some (base + res.2.length), stks⟩ =
      ⟨some res.1, pushStk stks stk true⟩ := by
    change (match prog[base + res.2.length]? with
      | none => _ | some .halt => _ | some (.jump _) => _
      | some (.push k b next) => _ | some (.pop _ _ _ _) => _) = _
    rw [hmy]
  have hprog_inner : ∀ i < res.2.length, prog[base + i]? = res.2[i]? := by
    intro i hi
    rw [hprog i (ql hi hlen_lt), zk hi]
  obtain ⟨stks', hreach, hself, hother⟩ :=
    pushStk_iter_false prog base stk r afterPc code (pushStk stks stk true) hprog_inner
  refine ⟨stks', ?_, ?_, ?_⟩
  · have htr := (FlatReachesIn.step hstep1).trans hreach
    simpa [xe] using htr
  · rw [hself, getStk_pushStk_self, z7, za]
  · intro j hj
    rw [hother j hj, getStk_pushStk_ne _ _ hj]

def emitPopChain (base stk emptyPc : ℕ) : List ℕ → List FlatInstr → ℕ × List FlatInstr
  | [], code => (emptyPc, code)
  | t :: ts, code =>
    let (restPc, code') := emitPopChain base stk emptyPc ts code
    let myPc := base + code'.length
    (myPc, code' ++ [.pop stk emptyPc restPc t])

lemma emitPopChain_prefix (base stk emptyPc : ℕ) (targets : List ℕ) (code : List FlatInstr) :
    ∃ ext, (emitPopChain base stk emptyPc targets code).2 = code ++ ext := by
  induction targets generalizing code with
  | nil => exact ⟨[], by simp [emitPopChain]⟩
  | cons t ts ih =>
    dsimp only [emitPopChain]
    obtain ⟨ext, hext⟩ := ih code
    exact ⟨ext ++ [.pop stk emptyPc (emitPopChain base stk emptyPc ts code).1 t],
      by rw [hext, z7]⟩

lemma emitPopChain_empty (prog : List FlatInstr) (base stk emptyPc : ℕ) :
    ∀ (targets : List ℕ) (code : List FlatInstr) (stks : List (List Bool)),
      getStk stks stk = [] →
      (∀ i < (emitPopChain base stk emptyPc targets code).2.length,
        prog[base + i]? = (emitPopChain base stk emptyPc targets code).2[i]?) →
      ∃ stks',
        FlatReachesIn prog ⟨some (emitPopChain base stk emptyPc targets code).1, stks⟩
          ⟨some emptyPc, stks'⟩ 1 ∧
        getStk stks' stk = [] ∧
        ∀ j, j ≠ stk → getStk stks' j = getStk stks j
  | [], _, stks, hemp, _ =>
    ⟨stks, (FlatReachesIn.refl _ _).mono (by omega), hemp, fun _ _ => rfl⟩
  | t :: ts, code, stks, hemp, hprog => by
    dsimp only [emitPopChain] at hprog ⊢
    let res := emitPopChain base stk emptyPc ts code
    have hlen_lt : res.2.length < (res.2 ++ [FlatInstr.pop stk emptyPc res.1 t]).length := by simp
    have hmy : prog[base + res.2.length]? = some (.pop stk emptyPc res.1 t) := by
      rw [hprog res.2.length hlen_lt]
      exact getElem?_append_singleton res.2 _
    have hfst : (popStk stks stk).1 = none := by rw [fst_popStk, hemp]; rfl
    refine ⟨(popStk stks stk).2, FlatReachesIn.step ?_, ?_, ?_⟩
    · change (match prog[base + res.2.length]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [hmy]
      dsimp only
      rw [hfst]
    · rw [getStk_popStk_self, hemp]; rfl
    · intro j hj; exact getStk_popStk_ne stks hj

lemma emitPopChain_sym (prog : List FlatInstr) (base stk emptyPc : ℕ) :
    ∀ (targets : List ℕ) (idx : ℕ) (hidx : idx < targets.length)
      (code : List FlatInstr) (stks : List (List Bool)) (restBits : List Bool),
      getStk stks stk = (z0 idx false ++ [true]) ++ restBits →
      (∀ i < (emitPopChain base stk emptyPc targets code).2.length,
        prog[base + i]? = (emitPopChain base stk emptyPc targets code).2[i]?) →
      ∃ stks',
        FlatReachesIn prog ⟨some (emitPopChain base stk emptyPc targets code).1, stks⟩
          ⟨some targets[idx], stks'⟩ (idx + 1) ∧
        getStk stks' stk = restBits ∧
        ∀ j, j ≠ stk → getStk stks' j = getStk stks j
  | [], _, hidx, _, _, _, _, _ => by simp at hidx
  | t :: ts, 0, _, code, stks, restBits, hstk, hprog => by
    dsimp only [emitPopChain] at hprog ⊢
    let res := emitPopChain base stk emptyPc ts code
    have hlen_lt : res.2.length < (res.2 ++ [FlatInstr.pop stk emptyPc res.1 t]).length := by simp
    have hmy : prog[base + res.2.length]? = some (.pop stk emptyPc res.1 t) := by
      rw [hprog res.2.length hlen_lt]
      exact getElem?_append_singleton res.2 _
    simp only [zi, zb, za] at hstk
    have hfst : (popStk stks stk).1 = some true := by rw [fst_popStk, hstk]; rfl
    refine ⟨(popStk stks stk).2, FlatReachesIn.step ?_, ?_, ?_⟩
    · change (match prog[base + res.2.length]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [hmy]
      dsimp only
      rw [hfst]
      rfl
    · rw [getStk_popStk_self, hstk]; rfl
    · intro j hj; exact getStk_popStk_ne stks hj
  | t :: ts, idx + 1, hidx, code, stks, restBits, hstk, hprog => by
    dsimp only [emitPopChain] at hprog ⊢
    let res := emitPopChain base stk emptyPc ts code
    have hlen_lt : res.2.length < (res.2 ++ [FlatInstr.pop stk emptyPc res.1 t]).length := by simp
    have hmy : prog[base + res.2.length]? = some (.pop stk emptyPc res.1 t) := by
      rw [hprog res.2.length hlen_lt]
      exact getElem?_append_singleton res.2 _
    rw [zd, zc, zc] at hstk
    have hfst : (popStk stks stk).1 = some false := by rw [fst_popStk, hstk]; rfl
    have hstep1 : flatStep prog ⟨some (base + res.2.length), stks⟩ =
        ⟨some res.1, (popStk stks stk).2⟩ := by
      change (match prog[base + res.2.length]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [hmy]
      dsimp only
      rw [hfst]
    have hstk' : getStk (popStk stks stk).2 stk =
        (z0 idx false ++ [true]) ++ restBits := by
      rw [getStk_popStk_self, hstk]; rfl
    have hprog_inner : ∀ i < res.2.length, prog[base + i]? = res.2[i]? := by
      intro i hi
      rw [hprog i (ql hi hlen_lt), zk hi]
    have hidx' : idx < ts.length := by simp at hidx; omega
    obtain ⟨stks', hreach, hself, hother⟩ :=
      emitPopChain_sym prog base stk emptyPc ts idx hidx' code
        (popStk stks stk).2 restBits hstk' hprog_inner
    refine ⟨stks', ?_, hself, ?_⟩
    · have htr := (FlatReachesIn.step hstep1).trans hreach
      simpa [xe] using htr
    · intro j hj
      rw [hother j hj, getStk_popStk_ne stks hj]

/- ### Full compiler from `FinTM2` to `List FlatInstr` -/

section CompileFinTM2

open scoped Classical

noncomputable section

def stmtPushedSyms (M : FinTM2) {nσ : ℕ} (eσ : M.σ ≃ Fin nσ) (k : M.K) :
    TM2.Stmt M.Γ M.Λ M.σ → List (M.Γ k)
  | .push k' f q =>
    (if h : k' = k then (xx nσ).map (fun i => h ▸ f (eσ.symm i)) else []) ++
      stmtPushedSyms M eσ k q
  | .peek _ _ q => stmtPushedSyms M eσ k q
  | .pop _ _ q => stmtPushedSyms M eσ k q
  | .load _ q => stmtPushedSyms M eσ k q
  | .branch _ q₁ q₂ => stmtPushedSyms M eσ k q₁ ++ stmtPushedSyms M eσ k q₂
  | .goto _ => []
  | .halt => []

lemma mem_stmtPushedSyms_push (M : FinTM2) {nσ : ℕ} (eσ : M.σ ≃ Fin nσ)
    (k : M.K) (f : M.σ → M.Γ k) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) :
    f v ∈ stmtPushedSyms M eσ k (.push k f q) := by
  simp only [stmtPushedSyms, ↓reduceDIte, q1, q7]
  left
  exact ⟨eσ v, xw _, by simp⟩

def encodeSymList {α : Type*} (syms : List α) (L : List α) : List Bool :=
  L.flatMap (fun a => z0 (syms.idxOf a) false ++ [true])

@[simp]
lemma encodeSymList_nil {α : Type*} (syms : List α) : encodeSymList syms [] = [] := rfl

lemma encodeSymList_cons {α : Type*} (syms : List α) (a : α) (L : List α) :
    encodeSymList syms (a :: L) =
      (z0 (syms.idxOf a) false ++ [true]) ++ encodeSymList syms L := rfl

def stmtDepth {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 1
  | .halt => 1

def compileSymBranches {α : Type*}
    (compileOne : α → List FlatInstr → ℕ × List FlatInstr) :
    List α → List FlatInstr → List ℕ × List FlatInstr
  | [], code => ([], code)
  | a :: as, code =>
    let (pc_a, code₁) := compileOne a code
    let (pcs, code₂) := compileSymBranches compileOne as code₁
    (pc_a :: pcs, code₂)

lemma compileSymBranches_length {α : Type*}
    (compileOne : α → List FlatInstr → ℕ × List FlatInstr)
    (as : List α) (code : List FlatInstr) :
    (compileSymBranches compileOne as code).1.length = as.length := by
  induction as generalizing code with
  | nil => rfl
  | cons a as ih => simp [compileSymBranches, ih]

lemma compileSymBranches_prefix {α : Type*}
    (compileOne : α → List FlatInstr → ℕ × List FlatInstr)
    (hpref : ∀ a c, ∃ ext, (compileOne a c).2 = c ++ ext)
    (as : List α) (code : List FlatInstr) :
    ∃ ext, (compileSymBranches compileOne as code).2 = code ++ ext := by
  induction as generalizing code with
  | nil => exact ⟨[], by simp [compileSymBranches]⟩
  | cons a as ih =>
    dsimp only [compileSymBranches]
    obtain ⟨ext₁, hext₁⟩ := hpref a code
    obtain ⟨ext₂, hext₂⟩ := ih (compileOne a code).2
    exact ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, z7]⟩

lemma compileSymBranches_spec {α : Type*} (prog : List FlatInstr) (base : ℕ)
    (compileOne : α → List FlatInstr → ℕ × List FlatInstr)
    (hpref : ∀ a c, ∃ ext, (compileOne a c).2 = c ++ ext) :
    ∀ (as : List α) (idx : ℕ) (hidx : idx < as.length) (code : List FlatInstr),
      (∀ i < (compileSymBranches compileOne as code).2.length,
        prog[base + i]? = (compileSymBranches compileOne as code).2[i]?) →
      ∃ c_sub,
        (compileSymBranches compileOne as code).1[idx]'(by rw [compileSymBranches_length]; exact hidx) =
          (compileOne as[idx] c_sub).1 ∧
        ∀ i < (compileOne as[idx] c_sub).2.length,
          prog[base + i]? = (compileOne as[idx] c_sub).2[i]?
  | [], _, hidx, _, _ => by simp at hidx
  | a :: as, 0, _, code, hprog => by
    dsimp only [compileSymBranches, List.getElem_cons_zero] at hprog ⊢
    obtain ⟨ext₂, hext₂⟩ := compileSymBranches_prefix compileOne hpref as (compileOne a code).2
    refine ⟨code, rfl, ?_⟩
    intro i hi
    have hlen : i < (compileSymBranches compileOne as (compileOne a code).2).2.length := by
      rw [hext₂, zf]
      omega
    rw [hprog i hlen]
    conv_lhs => rw [hext₂]
    exact zk hi
  | a :: as, idx + 1, hidx, code, hprog => by
    dsimp only [compileSymBranches] at hprog ⊢
    have hidx' : idx < as.length := by simp at hidx; omega
    exact compileSymBranches_spec prog base compileOne hpref as idx hidx'
      (compileOne a code).2 hprog

def compileStmt (M : FinTM2)
    {nK : ℕ} (eK : M.K ≃ Fin nK) (syms : ∀ k, List (M.Γ k))
    (trampPc : M.Λ → M.σ → ℕ) (epiloguePc base : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → M.σ → List FlatInstr → ℕ × List FlatInstr
  | .halt, _, code => (epiloguePc, code)
  | .goto f, v, code => (trampPc (f v) v, code)
  | .load a q, v, code => compileStmt M eK syms trampPc epiloguePc base q (a v) code
  | .branch f q₁ q₂, v, code =>
    if f v then
      compileStmt M eK syms trampPc epiloguePc base q₁ v code
    else
      compileStmt M eK syms trampPc epiloguePc base q₂ v code
  | .push k f q, v, code =>
    let (afterPc, code₁) := compileStmt M eK syms trampPc epiloguePc base q v code
    let stk := 2 + (eK k).val
    let r := (syms k).idxOf (f v)
    emitPushSym base stk r afterPc code₁
  | .pop k f q, v, code =>
    let stk := 2 + (eK k).val
    let (emptyPc, code₁) := compileStmt M eK syms trampPc epiloguePc base q (f v none) code
    let (targets, code₂) := compileSymBranches
      (fun a c => compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c)
      (syms k) code₁
    emitPopChain base stk emptyPc targets code₂
  | .peek k f q, v, code =>
    let stk := 2 + (eK k).val
    let (emptyPc, code₁) := compileStmt M eK syms trampPc epiloguePc base q (f v none) code
    let (targets, code₂) := compileSymBranches
      (fun a c =>
        let (afterPc, c₁) := compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c
        emitPushSym base stk ((syms k).idxOf a) afterPc c₁)
      (syms k) code₁
    emitPopChain base stk emptyPc targets code₂

lemma compileStmt_prefix (M : FinTM2)
    {nK : ℕ} (eK : M.K ≃ Fin nK) (syms : ∀ k, List (M.Γ k))
    (trampPc : M.Λ → M.σ → ℕ) (epiloguePc base : ℕ) :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (code : List FlatInstr),
      ∃ ext, (compileStmt M eK syms trampPc epiloguePc base q v code).2 = code ++ ext
  | .halt, _, _ => ⟨[], by simp [compileStmt]⟩
  | .goto _, _, _ => ⟨[], by simp [compileStmt]⟩
  | .load a q, v, code => compileStmt_prefix M eK syms trampPc epiloguePc base q (a v) code
  | .branch f q₁ q₂, v, code => by
    dsimp only [compileStmt]
    split_ifs
    · exact compileStmt_prefix M eK syms trampPc epiloguePc base q₁ v code
    · exact compileStmt_prefix M eK syms trampPc epiloguePc base q₂ v code
  | .push k f q, v, code => by
    dsimp only [compileStmt]
    obtain ⟨ext₁, hext₁⟩ := compileStmt_prefix M eK syms trampPc epiloguePc base q v code
    obtain ⟨ext₂, hext₂⟩ := emitPushSym_prefix base (2 + (eK k).val) ((syms k).idxOf (f v))
      (compileStmt M eK syms trampPc epiloguePc base q v code).1
      (compileStmt M eK syms trampPc epiloguePc base q v code).2
    exact ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, z7]⟩
  | .pop k f q, v, code => by
    dsimp only [compileStmt]
    obtain ⟨ext₁, hext₁⟩ := compileStmt_prefix M eK syms trampPc epiloguePc base q (f v none) code
    obtain ⟨ext₂, hext₂⟩ := compileSymBranches_prefix
      (fun a c => compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c)
      (fun a c => compileStmt_prefix M eK syms trampPc epiloguePc base q (f v (some a)) c)
      (syms k) (compileStmt M eK syms trampPc epiloguePc base q (f v none) code).2
    obtain ⟨ext₃, hext₃⟩ := emitPopChain_prefix base (2 + (eK k).val) _ _ _
    exact ⟨ext₁ ++ ext₂ ++ ext₃, by rw [hext₃, hext₂, hext₁]; simp only [z7]⟩
  | .peek k f q, v, code => by
    dsimp only [compileStmt]
    obtain ⟨ext₁, hext₁⟩ := compileStmt_prefix M eK syms trampPc epiloguePc base q (f v none) code
    have hbr : ∀ a c, ∃ ext,
        (let p := compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c
         emitPushSym base (2 + (eK k).val) ((syms k).idxOf a) p.1 p.2).2 = c ++ ext := by
      intro a c
      obtain ⟨e₁, he₁⟩ := compileStmt_prefix M eK syms trampPc epiloguePc base q (f v (some a)) c
      obtain ⟨e₂, he₂⟩ := emitPushSym_prefix base (2 + (eK k).val) ((syms k).idxOf a) _ _
      exact ⟨e₁ ++ e₂, by dsimp only; rw [he₂, he₁, z7]⟩
    obtain ⟨ext₂, hext₂⟩ := compileSymBranches_prefix _ hbr (syms k) _
    obtain ⟨ext₃, hext₃⟩ := emitPopChain_prefix base (2 + (eK k).val) _ _ _
    exact ⟨ext₁ ++ ext₂ ++ ext₃, by rw [hext₃, hext₂, hext₁]; simp only [z7]⟩

def cfgTargetPc (M : FinTM2) (trampPc : M.Λ → M.σ → ℕ) (epiloguePc : ℕ) (c : M.Cfg) : ℕ :=
  match c.l with
  | some l => trampPc l c.var
  | none => epiloguePc

def SimStacks (M : FinTM2) {nK : ℕ} (eK : M.K ≃ Fin nK) (syms : ∀ k, List (M.Γ k))
    (S : ∀ k, List (M.Γ k)) (stks : List (List Bool)) : Prop :=
  getStk stks 0 = [] ∧ getStk stks 1 = [] ∧
  (∀ k, ∀ a ∈ S k, a ∈ syms k) ∧
  (∀ k, getStk stks (2 + (eK k).val) = encodeSymList (syms k) (S k))

lemma compileStmt_spec (M : FinTM2) (prog : List FlatInstr)
    {nσ nK : ℕ} (eσ : M.σ ≃ Fin nσ) (eK : M.K ≃ Fin nK)
    (syms : ∀ k, List (M.Γ k)) (W : ℕ)
    (hW : ∀ k, (syms k).length ≤ W)
    (trampPc : M.Λ → M.σ → ℕ) (epiloguePc base : ℕ) :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (code : List FlatInstr)
      (S : ∀ k, List (M.Γ k)) (stks : List (List Bool)),
      (∀ k a, a ∈ stmtPushedSyms M eσ k q → a ∈ syms k) →
      SimStacks M eK syms S stks →
      (∀ i < (compileStmt M eK syms trampPc epiloguePc base q v code).2.length,
        prog[base + i]? = (compileStmt M eK syms trampPc epiloguePc base q v code).2[i]?) →
      ∃ stks',
        FlatReachesIn prog ⟨some (compileStmt M eK syms trampPc epiloguePc base q v code).1, stks⟩
          ⟨some (cfgTargetPc M trampPc epiloguePc (TM2.stepAux q v S)), stks'⟩
          ((2 * W + 2) * stmtDepth q) ∧
        SimStacks M eK syms (TM2.stepAux q v S).stk stks'
  | .halt, _, _, _, stks, _, hsim, _ =>
    ⟨stks, (FlatReachesIn.refl _ _).mono (by omega), hsim⟩
  | .goto _, _, _, _, stks, _, hsim, _ =>
    ⟨stks, (FlatReachesIn.refl _ _).mono (by omega), hsim⟩
  | .load a q, v, code, S, stks, hpush, hsim, hprog => by
    dsimp only [compileStmt, TM2.stepAux, stmtDepth] at hprog ⊢
    obtain ⟨stks', hreach, hsim'⟩ :=
      compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
        q (a v) code S stks hpush hsim hprog
    exact ⟨stks', hreach.mono (x0 _ (by omega)), hsim'⟩
  | .branch f q₁ q₂, v, code, S, stks, hpush, hsim, hprog => by
    dsimp only [compileStmt, TM2.stepAux, stmtDepth] at hprog ⊢
    cases hfv : f v with
    | true =>
      simp only [hfv, ↓reduceIte, cond_true] at hprog ⊢
      have hp1 : ∀ k a, a ∈ stmtPushedSyms M eσ k q₁ → a ∈ syms k :=
        fun k a ha => hpush k a (by simp [stmtPushedSyms, ha])
      obtain ⟨stks', hreach, hsim'⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q₁ v code S stks hp1 hsim hprog
      exact ⟨stks', hreach.mono (x0 _ (by omega)), hsim'⟩
    | false =>
      simp only [hfv, Bool.false_eq_true, ↓reduceIte, cond_false] at hprog ⊢
      have hp2 : ∀ k a, a ∈ stmtPushedSyms M eσ k q₂ → a ∈ syms k :=
        fun k a ha => hpush k a (by simp [stmtPushedSyms, ha])
      obtain ⟨stks', hreach, hsim'⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q₂ v code S stks hp2 hsim hprog
      exact ⟨stks', hreach.mono (x0 _ (by omega)), hsim'⟩
  | .push k f q, v, code, S, stks, hpush, hsim, hprog => by
    dsimp only [compileStmt, TM2.stepAux, stmtDepth] at hprog ⊢
    let sub := compileStmt M eK syms trampPc epiloguePc base q v code
    let stk := 2 + (eK k).val
    let r := (syms k).idxOf (f v)
    obtain ⟨stks₁, hreach₁, hself₁, hother₁⟩ :=
      emitPushSym_spec prog base stk r sub.1 sub.2 stks hprog
    have hfv_mem : f v ∈ syms k :=
      hpush k (f v) (mem_stmtPushedSyms_push M eσ k f q v)
    have hr_lt : r < (syms k).length := x7 hfv_mem
    have hr_le : r + 1 ≤ 2 * W + 2 := by have := hW k; omega
    have hsim₁ : SimStacks M eK syms (z9 S k (f v :: S k)) stks₁ := by
      refine ⟨(hother₁ 0 (by omega)).trans hsim.1, (hother₁ 1 (by omega)).trans hsim.2.1, ?_, ?_⟩
      · intro k' a ha
        by_cases hk' : k' = k
        · subst hk'
          rw [zv, qh] at ha
          exact ha.elim (fun h => h ▸ hfv_mem) (hsim.2.2.1 k' a)
        · rw [xc hk'] at ha
          exact hsim.2.2.1 k' a ha
      · intro k'
        by_cases hk' : k' = k
        · subst hk'
          rw [zv, hself₁, hsim.2.2.2 k', encodeSymList_cons]
        · rw [xc hk',
            hother₁ (2 + (eK k').val) (fun heq => hk' (eK.injective (Fin.ext (by omega))))]
          exact hsim.2.2.2 k'
    obtain ⟨ext_p, hext_p⟩ := emitPushSym_prefix base stk r sub.1 sub.2
    have hprog_sub : ∀ i < sub.2.length, prog[base + i]? = sub.2[i]? := by
      intro i hi
      have hlen : i < (emitPushSym base stk r sub.1 sub.2).2.length := by
        rw [hext_p, zf]; omega
      rw [hprog i hlen, hext_p, zk hi]
    have hp_q : ∀ k' a, a ∈ stmtPushedSyms M eσ k' q → a ∈ syms k' :=
      fun k' a ha => hpush k' a (by simp [stmtPushedSyms, ha])
    obtain ⟨stks₂, hreach₂, hsim₂⟩ :=
      compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
        q v code (z9 S k (f v :: S k)) stks₁ hp_q hsim₁ hprog_sub
    refine ⟨stks₂, (hreach₁.trans hreach₂).mono ?_, hsim₂⟩
    rw [xj]
    omega
  | .pop k f q, v, code, S, stks, hpush, hsim, hprog => by
    dsimp only [compileStmt, TM2.stepAux, stmtDepth] at hprog ⊢
    let stk := 2 + (eK k).val
    let subNone := compileStmt M eK syms trampPc epiloguePc base q (f v none) code
    let compOne := fun a c => compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c
    let branches := compileSymBranches compOne (syms k) subNone.2
    have hp_q : ∀ k' a, a ∈ stmtPushedSyms M eσ k' q → a ∈ syms k' :=
      fun k' a ha => hpush k' a (by simp [stmtPushedSyms, ha])
    have hpref_one : ∀ a c, ∃ ext, (compOne a c).2 = c ++ ext :=
      fun a c => compileStmt_prefix M eK syms trampPc epiloguePc base q (f v (some a)) c
    obtain ⟨ext_pop, hext_pop⟩ := emitPopChain_prefix base stk subNone.1 branches.1 branches.2
    have hprog_br : ∀ i < branches.2.length, prog[base + i]? = branches.2[i]? := by
      intro i hi
      have hlen : i < (emitPopChain base stk subNone.1 branches.1 branches.2).2.length := by
        rw [hext_pop, zf]; omega
      rw [hprog i hlen, hext_pop, zk hi]
    cases hSk : S k with
    | nil =>
      have hemp_stk : getStk stks stk = [] := by
        rw [hsim.2.2.2 k, hSk]; rfl
      obtain ⟨stks₁, hreach₁, hself₁, hother₁⟩ :=
        emitPopChain_empty prog base stk subNone.1 branches.1 branches.2 stks hemp_stk hprog
      obtain ⟨ext_br, hext_br⟩ := compileSymBranches_prefix compOne hpref_one (syms k) subNone.2
      have hprog_none : ∀ i < subNone.2.length, prog[base + i]? = subNone.2[i]? := by
        intro i hi
        have hlen : i < branches.2.length := by
          dsimp [branches]; rw [hext_br, zf]; omega
        rw [hprog_br i hlen]
        dsimp [branches]
        rw [hext_br, zk hi]
      have hsim₁ : SimStacks M eK syms (z9 S k []) stks₁ := by
        refine ⟨(hother₁ 0 (by omega)).trans hsim.1, (hother₁ 1 (by omega)).trans hsim.2.1, ?_, ?_⟩
        · intro k' a ha
          by_cases hk' : k' = k
          · subst hk'; simp at ha
          · rw [xc hk'] at ha; exact hsim.2.2.1 k' a ha
        · intro k'
          by_cases hk' : k' = k
          · subst hk'; rw [zv, hself₁]; rfl
          · rw [xc hk',
              hother₁ (2 + (eK k').val) (fun heq => hk' (eK.injective (Fin.ext (by omega))))]
            exact hsim.2.2.2 k'
      obtain ⟨stks₂, hreach₂, hsim₂⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q (f v none) code (z9 S k []) stks₁ hp_q hsim₁ hprog_none
      simp only [z5, z6]
      refine ⟨stks₂, (hreach₁.trans hreach₂).mono ?_, hsim₂⟩
      rw [xj]; omega
    | cons a rest =>
      have ha_mem : a ∈ syms k := hsim.2.2.1 k a (hSk ▸ qs)
      let idx := (syms k).idxOf a
      have hidx_lt : idx < (syms k).length := x7 ha_mem
      have hidx_br : idx < branches.1.length := by
        dsimp [branches]; rwa [compileSymBranches_length]
      have hget_a : (syms k)[idx] = a := q5 hidx_lt
      have hstk_enc : getStk stks stk =
          (z0 idx false ++ [true]) ++ encodeSymList (syms k) rest := by
        rw [hsim.2.2.2 k, hSk, encodeSymList_cons]
      obtain ⟨stks₁, hreach₁, hself₁, hother₁⟩ :=
        emitPopChain_sym prog base stk subNone.1 branches.1 idx hidx_br branches.2
          stks (encodeSymList (syms k) rest) hstk_enc hprog
      obtain ⟨c_sub, htarget_eq, hprog_sub⟩ :=
        compileSymBranches_spec prog base compOne hpref_one (syms k) idx hidx_lt subNone.2 hprog_br
      have hsim₁ : SimStacks M eK syms (z9 S k rest) stks₁ := by
        refine ⟨(hother₁ 0 (by omega)).trans hsim.1, (hother₁ 1 (by omega)).trans hsim.2.1, ?_, ?_⟩
        · intro k' x hx
          by_cases hk' : k' = k
          · subst hk'
            rw [zv] at hx
            exact hsim.2.2.1 k' x (hSk ▸ List.mem_cons_of_mem _ hx)
          · rw [xc hk'] at hx; exact hsim.2.2.1 k' x hx
        · intro k'
          by_cases hk' : k' = k
          · subst hk'; rw [zv, hself₁]
          · rw [xc hk',
              hother₁ (2 + (eK k').val) (fun heq => hk' (eK.injective (Fin.ext (by omega))))]
            exact hsim.2.2.2 k'
      rw [htarget_eq] at hreach₁
      dsimp only [compOne] at hreach₁ hprog_sub
      rw [hget_a] at hreach₁ hprog_sub
      obtain ⟨stks₂, hreach₂, hsim₂⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q (f v (some a)) c_sub (z9 S k rest) stks₁ hp_q hsim₁ hprog_sub
      simp only [z2, z3]
      refine ⟨stks₂, (hreach₁.trans hreach₂).mono ?_, hsim₂⟩
      have hleW : idx ≤ W := by have := hW k; omega
      rw [xj]; omega
  | .peek k f q, v, code, S, stks, hpush, hsim, hprog => by
    dsimp only [compileStmt, TM2.stepAux, stmtDepth] at hprog ⊢
    let stk := 2 + (eK k).val
    let subNone := compileStmt M eK syms trampPc epiloguePc base q (f v none) code
    let compOne := fun a c =>
      let p := compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c
      emitPushSym base stk ((syms k).idxOf a) p.1 p.2
    let branches := compileSymBranches compOne (syms k) subNone.2
    have hp_q : ∀ k' a, a ∈ stmtPushedSyms M eσ k' q → a ∈ syms k' :=
      fun k' a ha => hpush k' a (by simp [stmtPushedSyms, ha])
    have hpref_one : ∀ a c, ∃ ext, (compOne a c).2 = c ++ ext := by
      intro a c
      obtain ⟨e₁, he₁⟩ := compileStmt_prefix M eK syms trampPc epiloguePc base q (f v (some a)) c
      obtain ⟨e₂, he₂⟩ := emitPushSym_prefix base stk ((syms k).idxOf a) _ _
      exact ⟨e₁ ++ e₂, by dsimp only [compOne]; rw [he₂, he₁, z7]⟩
    obtain ⟨ext_pop, hext_pop⟩ := emitPopChain_prefix base stk subNone.1 branches.1 branches.2
    have hprog_br : ∀ i < branches.2.length, prog[base + i]? = branches.2[i]? := by
      intro i hi
      have hlen : i < (emitPopChain base stk subNone.1 branches.1 branches.2).2.length := by
        rw [hext_pop, zf]; omega
      rw [hprog i hlen, hext_pop, zk hi]
    cases hSk : S k with
    | nil =>
      have hemp_stk : getStk stks stk = [] := by
        rw [hsim.2.2.2 k, hSk]; rfl
      obtain ⟨stks₁, hreach₁, hself₁, hother₁⟩ :=
        emitPopChain_empty prog base stk subNone.1 branches.1 branches.2 stks hemp_stk hprog
      obtain ⟨ext_br, hext_br⟩ := compileSymBranches_prefix compOne hpref_one (syms k) subNone.2
      have hprog_none : ∀ i < subNone.2.length, prog[base + i]? = subNone.2[i]? := by
        intro i hi
        have hlen : i < branches.2.length := by
          dsimp [branches]; rw [hext_br, zf]; omega
        rw [hprog_br i hlen]
        dsimp [branches]
        rw [hext_br, zk hi]
      have hsim₁ : SimStacks M eK syms S stks₁ := by
        refine ⟨(hother₁ 0 (by omega)).trans hsim.1, (hother₁ 1 (by omega)).trans hsim.2.1,
          hsim.2.2.1, ?_⟩
        intro k'
        by_cases hk' : k' = k
        · subst hk'; rw [hself₁, hSk]; rfl
        · rw [hother₁ (2 + (eK k').val) (fun heq => hk' (eK.injective (Fin.ext (by omega))))]
          exact hsim.2.2.2 k'
      obtain ⟨stks₂, hreach₂, hsim₂⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q (f v none) code S stks₁ hp_q hsim₁ hprog_none
      simp only [z5]
      refine ⟨stks₂, (hreach₁.trans hreach₂).mono ?_, hsim₂⟩
      rw [xj]; omega
    | cons a rest =>
      have ha_mem : a ∈ syms k := hsim.2.2.1 k a (hSk ▸ qs)
      let idx := (syms k).idxOf a
      have hidx_lt : idx < (syms k).length := x7 ha_mem
      have hidx_br : idx < branches.1.length := by
        dsimp [branches]; rwa [compileSymBranches_length]
      have hget_a : (syms k)[idx] = a := q5 hidx_lt
      have hstk_enc : getStk stks stk =
          (z0 idx false ++ [true]) ++ encodeSymList (syms k) rest := by
        rw [hsim.2.2.2 k, hSk, encodeSymList_cons]
      obtain ⟨stks₁, hreach₁, hself₁, hother₁⟩ :=
        emitPopChain_sym prog base stk subNone.1 branches.1 idx hidx_br branches.2
          stks (encodeSymList (syms k) rest) hstk_enc hprog
      obtain ⟨c_sub, htarget_eq, hprog_sub⟩ :=
        compileSymBranches_spec prog base compOne hpref_one (syms k) idx hidx_lt subNone.2 hprog_br
      rw [htarget_eq] at hreach₁
      dsimp only [compOne] at hreach₁ hprog_sub
      rw [hget_a] at hreach₁ hprog_sub
      let subSome := compileStmt M eK syms trampPc epiloguePc base q (f v (some a)) c_sub
      obtain ⟨stks₂, hreach_push, hself₂, hother₂⟩ :=
        emitPushSym_spec prog base stk idx subSome.1 subSome.2 stks₁ hprog_sub
      have hsim₂ : SimStacks M eK syms S stks₂ := by
        refine ⟨(hother₂ 0 (by omega)).trans ((hother₁ 0 (by omega)).trans hsim.1),
          (hother₂ 1 (by omega)).trans ((hother₁ 1 (by omega)).trans hsim.2.1),
          hsim.2.2.1, ?_⟩
        intro k'
        by_cases hk' : k' = k
        · subst hk'
          rw [hself₂, hself₁, hSk, encodeSymList_cons]
        · have hne_k : 2 + (eK k').val ≠ stk :=
            fun heq => hk' (eK.injective (Fin.ext (by omega)))
          rw [hother₂ _ hne_k, hother₁ _ hne_k, hsim.2.2.2 k']
      obtain ⟨ext_ps, hext_ps⟩ := emitPushSym_prefix base stk idx subSome.1 subSome.2
      have hprog_some : ∀ i < subSome.2.length, prog[base + i]? = subSome.2[i]? := by
        intro i hi
        have hlen : i < (emitPushSym base stk idx subSome.1 subSome.2).2.length := by
          rw [hext_ps, zf]; omega
        rw [hprog_sub i hlen, hext_ps, zk hi]
      obtain ⟨stks₃, hreach₃, hsim₃⟩ :=
        compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
          q (f v (some a)) c_sub S stks₂ hp_q hsim₂ hprog_some
      simp only [z2]
      refine ⟨stks₃, ((hreach₁.trans hreach_push).trans hreach₃).mono ?_, hsim₃⟩
      have hleW : idx < W := lt_of_lt_of_le hidx_lt (hW k)
      rw [xj]; omega

/- ### Prologue, Trampolines, Epilogue, and Full Machine Simulation -/

lemma le_foldr_max_of_mem : ∀ {l : List ℕ} {x init : ℕ}, x ∈ l → x ≤ l.foldr max init
  | [], _, _, h => by simp at h
  | _ :: _, _, _, h => by
    simp only [List.foldr_cons]
    rcases qh.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact (le_foldr_max_of_mem hmem).trans (Nat.le_max_right _ _)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [x2]; exact ih

lemma initList_stk_self (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk M.k₀ = s := by
  simp [initList]

lemma initList_stk_ne (M : FinTM2) (s : List (M.Γ M.k₀)) {k : M.K} (hk : k ≠ M.k₀) :
    (initList M s).stk k = [] := by
  simp [initList, hk]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma prologueRev_spec (prog : List FlatInstr)
    (h0 : prog[0]? = some (.pop 0 3 1 2))
    (h1 : prog[1]? = some (.push 1 false 0))
    (h2 : prog[2]? = some (.push 1 true 0)) :
    ∀ (xs : List Bool) (stks : List (List Bool)),
      getStk stks 0 = xs →
      ∃ stks',
        FlatReachesIn prog ⟨some 0, stks⟩ ⟨some 3, stks'⟩ (2 * xs.length + 1) ∧
        getStk stks' 0 = [] ∧
        getStk stks' 1 = xs.reverse ++ getStk stks 1 ∧
        ∀ j, 2 ≤ j → getStk stks' j = getStk stks j
  | [], stks, hxs => by
    have hfst : (popStk stks 0).1 = none := by rw [fst_popStk, hxs]; rfl
    have hstep : flatStep prog ⟨some 0, stks⟩ = ⟨some 3, (popStk stks 0).2⟩ := by
      change (match prog[0]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [h0]; dsimp only; rw [hfst]
    refine ⟨(popStk stks 0).2, FlatReachesIn.step hstep, ?_, ?_, ?_⟩
    · rw [getStk_popStk_self, hxs]; rfl
    · simp only [zl, zb]
      exact getStk_popStk_ne stks (by omega)
    · intro j hj; exact getStk_popStk_ne stks (by omega)
  | b :: xs, stks, hxs => by
    have hfst : (popStk stks 0).1 = some b := by rw [fst_popStk, hxs]; rfl
    let stks₁ := (popStk stks 0).2
    have hstep0 : flatStep prog ⟨some 0, stks⟩ = ⟨some (if b then 2 else 1), stks₁⟩ := by
      change (match prog[0]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [h0]; dsimp only; rw [hfst]; cases b <;> rfl
    have hstep1 : flatStep prog ⟨some (if b then 2 else 1), stks₁⟩ =
        ⟨some 0, pushStk stks₁ 1 b⟩ := by
      cases b
      · change (match prog[1]? with
          | none => _ | some .halt => _ | some (.jump _) => _
          | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
        rw [h1]
      · change (match prog[2]? with
          | none => _ | some .halt => _ | some (.jump _) => _
          | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
        rw [h2]
    have hxs' : getStk (pushStk stks₁ 1 b) 0 = xs := by
      rw [getStk_pushStk_ne _ _ (by omega), getStk_popStk_self, hxs]; rfl
    obtain ⟨stks', hreach, hs0, hs1, hsj⟩ :=
      prologueRev_spec prog h0 h1 h2 xs (pushStk stks₁ 1 b) hxs'
    refine ⟨stks', ?_, hs0, ?_, ?_⟩
    · have htr := ((FlatReachesIn.step hstep0).trans (FlatReachesIn.step hstep1)).trans hreach
      refine htr.mono ?_
      simp only [z4]; omega
    · rw [hs1, getStk_pushStk_self, getStk_popStk_ne stks (by omega),
        ze, z7, za]
    · intro j hj
      rw [hsj j hj, getStk_pushStk_ne _ _ (by omega), getStk_popStk_ne stks (by omega)]

lemma prologueEnc_spec (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool)
    {nK : ℕ} (eK : M.K ≃ Fin nK) (syms : ∀ k, List (M.Γ k))
    (prog : List FlatInstr) (base startPc W : ℕ)
    (hW0 : (syms M.k₀).length ≤ W)
    (hmemF : eIn.symm false ∈ syms M.k₀)
    (hmemT : eIn.symm true ∈ syms M.k₀)
    (cF cT : List FlatInstr)
    (hprogF : ∀ i < (emitPushSym base (2 + (eK M.k₀).val)
        ((syms M.k₀).idxOf (eIn.symm false)) 3 cF).2.length,
      prog[base + i]? = (emitPushSym base (2 + (eK M.k₀).val)
        ((syms M.k₀).idxOf (eIn.symm false)) 3 cF).2[i]?)
    (hprogT : ∀ i < (emitPushSym base (2 + (eK M.k₀).val)
        ((syms M.k₀).idxOf (eIn.symm true)) 3 cT).2.length,
      prog[base + i]? = (emitPushSym base (2 + (eK M.k₀).val)
        ((syms M.k₀).idxOf (eIn.symm true)) 3 cT).2[i]?)
    (h3 : prog[3]? = some (.pop 1 startPc
      (emitPushSym base (2 + (eK M.k₀).val) ((syms M.k₀).idxOf (eIn.symm false)) 3 cF).1
      (emitPushSym base (2 + (eK M.k₀).val) ((syms M.k₀).idxOf (eIn.symm true)) 3 cT).1)) :
    ∀ (xs acc : List Bool) (stks : List (List Bool)),
      getStk stks 0 = [] →
      getStk stks 1 = xs →
      getStk stks (2 + (eK M.k₀).val) = encodeSymList (syms M.k₀) (acc.map eIn.symm) →
      (∀ j, j ≠ 1 → j ≠ 2 + (eK M.k₀).val → getStk stks j = []) →
      ∃ stks',
        FlatReachesIn prog ⟨some 3, stks⟩ ⟨some startPc, stks'⟩ ((W + 2) * xs.length + 1) ∧
        getStk stks' 0 = [] ∧
        getStk stks' 1 = [] ∧
        getStk stks' (2 + (eK M.k₀).val) =
          encodeSymList (syms M.k₀) ((xs.reverse ++ acc).map eIn.symm) ∧
        (∀ j, j ≠ 2 + (eK M.k₀).val → getStk stks' j = [])
  | [], acc, stks, hs0, hs1, hsk0, hsj => by
    have hfst : (popStk stks 1).1 = none := by rw [fst_popStk, hs1]; rfl
    have hstep : flatStep prog ⟨some 3, stks⟩ = ⟨some startPc, (popStk stks 1).2⟩ := by
      change (match prog[3]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [h3]; dsimp only; rw [hfst]
    refine ⟨(popStk stks 1).2, (FlatReachesIn.step hstep).mono (by simp), ?_, ?_, ?_, ?_⟩
    · rw [getStk_popStk_ne stks (by omega), hs0]
    · rw [getStk_popStk_self, hs1]; rfl
    · simp only [zl, zb]
      rw [getStk_popStk_ne stks (by omega), hsk0]
    · intro j hj
      by_cases hj1 : j = 1
      · subst hj1; rw [getStk_popStk_self, hs1]; rfl
      · rw [getStk_popStk_ne stks hj1, hsj j hj1 hj]
  | b :: xs, acc, stks, hs0, hs1, hsk0, hsj => by
    let stk₀ := 2 + (eK M.k₀).val
    let rF := (syms M.k₀).idxOf (eIn.symm false)
    let rT := (syms M.k₀).idxOf (eIn.symm true)
    have hfst : (popStk stks 1).1 = some b := by rw [fst_popStk, hs1]; rfl
    let stks₁ := (popStk stks 1).2
    have hpush_branch : ∃ stks₂,
        FlatReachesIn prog ⟨some 3, stks⟩ ⟨some 3, stks₂⟩ (W + 2) ∧
        getStk stks₂ 0 = [] ∧
        getStk stks₂ 1 = xs ∧
        getStk stks₂ stk₀ = encodeSymList (syms M.k₀) ((b :: acc).map eIn.symm) ∧
        (∀ j, j ≠ 1 → j ≠ stk₀ → getStk stks₂ j = []) := by
      cases b with
      | false =>
        have hstep3 : flatStep prog ⟨some 3, stks⟩ =
            ⟨some (emitPushSym base stk₀ rF 3 cF).1, stks₁⟩ := by
          change (match prog[3]? with
            | none => _ | some .halt => _ | some (.jump _) => _
            | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
          rw [h3]; dsimp only; rw [hfst]
        obtain ⟨stks₂, hrp, hself, hother⟩ :=
          emitPushSym_spec prog base stk₀ rF 3 cF stks₁ hprogF
        have hrF_lt : rF < (syms M.k₀).length := x7 hmemF
        refine ⟨stks₂, ((FlatReachesIn.step hstep3).trans hrp).mono (by omega), ?_, ?_, ?_, ?_⟩
        · rw [hother 0 (by omega), getStk_popStk_ne stks (by omega), hs0]
        · rw [hother 1 (by omega), getStk_popStk_self, hs1]; rfl
        · rw [hself, getStk_popStk_ne stks (by omega), hsk0, x3, encodeSymList_cons]
        · intro j hj1 hj0
          rw [hother j hj0, getStk_popStk_ne stks hj1, hsj j hj1 hj0]
      | true =>
        have hstep3 : flatStep prog ⟨some 3, stks⟩ =
            ⟨some (emitPushSym base stk₀ rT 3 cT).1, stks₁⟩ := by
          change (match prog[3]? with
            | none => _ | some .halt => _ | some (.jump _) => _
            | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
          rw [h3]; dsimp only; rw [hfst]
        obtain ⟨stks₂, hrp, hself, hother⟩ :=
          emitPushSym_spec prog base stk₀ rT 3 cT stks₁ hprogT
        have hrT_lt : rT < (syms M.k₀).length := x7 hmemT
        refine ⟨stks₂, ((FlatReachesIn.step hstep3).trans hrp).mono (by omega), ?_, ?_, ?_, ?_⟩
        · rw [hother 0 (by omega), getStk_popStk_ne stks (by omega), hs0]
        · rw [hother 1 (by omega), getStk_popStk_self, hs1]; rfl
        · rw [hself, getStk_popStk_ne stks (by omega), hsk0, x3, encodeSymList_cons]
        · intro j hj1 hj0
          rw [hother j hj0, getStk_popStk_ne stks hj1, hsj j hj1 hj0]
    obtain ⟨stks₂, hr_one, hs2_0, hs2_1, hs2_k0, hs2_j⟩ := hpush_branch
    obtain ⟨stks', hr_rest, hf0, hf1, hfk0, hfj⟩ :=
      prologueEnc_spec M eIn eK syms prog base startPc W hW0 hmemF hmemT cF cT hprogF hprogT h3
        xs (b :: acc) stks₂ hs2_0 hs2_1 hs2_k0 hs2_j
    refine ⟨stks', (hr_one.trans hr_rest).mono ?_, hf0, hf1, ?_, hfj⟩
    · simp only [z4]
      have hring : (W + 2) + ((W + 2) * xs.length + 1) = (W + 2) * (xs.length + 1) + 1 := by ring
      omega
    · simpa [ze, z7] using hfk0

/-- Main compiler theorem: any `FinTM2` with `Bool` input/output alphabets compiles to a
    `List FlatInstr` program simulating its bounded runs with linear overhead. -/
theorem exists_compiled_flatProg (M : FinTM2)
    (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool) :
    ∃ (prog : List FlatInstr) (C_init C_step : ℕ),
      ∀ (inp : List Bool) (res : Bool) (t : ℕ),
        TM2OutputsInTime M (inp.map eIn.symm) (some [eOut.symm res]) t →
        ∀ steps, C_init * (inp.length + 1) + C_step * (t + 1) ≤ steps →
          flatEval prog inp steps = res := by
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  let nΛ := qm M.Λ
  let nσ := qm M.σ
  let nK := qm M.K
  let eΛ : M.Λ ≃ Fin nΛ := qb M.Λ
  let eσ : M.σ ≃ Fin nσ := qb M.σ
  let eK : M.K ≃ Fin nK := qb M.K
  let ePair : M.Λ × M.σ ≃ Fin (nΛ * nσ) := (Equiv.prodCongr eΛ eσ).trans finProdFinEquiv
  let syms : ∀ k, List (M.Γ k) := fun k =>
    ((if h0 : k = M.k₀ then [h0 ▸ eIn.symm false, h0 ▸ eIn.symm true] else []) ++
      (if h1 : k = M.k₁ then [h1 ▸ eOut.symm false, h1 ▸ eOut.symm true] else []) ++
      ((xx nΛ).flatMap (fun j => stmtPushedSyms M eσ k (M.m (eΛ.symm j))))).dedup
  let W : ℕ := ((xx nK).map (fun i => (syms (eK.symm i)).length)).foldr max 0
  have hW : ∀ k, (syms k).length ≤ W := by
    intro k
    refine le_foldr_max_of_mem ?_
    rw [q7]
    exact ⟨eK k, xw _, by rw [eK.symm_apply_apply]⟩
  have hmem_in : ∀ b : Bool, eIn.symm b ∈ syms M.k₀ := by
    intro b
    simp only [syms, qg, q1, ↓reduceDIte]
    left; left; cases b <;> simp
  have hmem_out : ∀ b : Bool, eOut.symm b ∈ syms M.k₁ := by
    intro b
    simp only [syms, qg, q1, ↓reduceDIte]
    left; right; cases b <;> simp
  have hmem_push : ∀ (l : M.Λ) (k : M.K) (a : M.Γ k),
      a ∈ stmtPushedSyms M eσ k (M.m l) → a ∈ syms k := by
    intro l k a ha
    simp only [syms, qg, q1, List.mem_flatMap]
    right
    exact ⟨eΛ l, xw _, by simpa using ha⟩
  let base : ℕ := 4 + nΛ * nσ
  let trampPc : M.Λ → M.σ → ℕ := fun l v => 4 + (ePair (l, v)).val
  let stk₀ : ℕ := 2 + (eK M.k₀).val
  let stk₁ : ℕ := 2 + (eK M.k₁).val
  let rF : ℕ := (syms M.k₀).idxOf (eIn.symm false)
  let rT : ℕ := (syms M.k₀).idxOf (eIn.symm true)
  let pInF := emitPushSym base stk₀ rF 3 []
  let pInT := emitPushSym base stk₀ rT 3 pInF.2
  let haltPc : ℕ := base + pInT.2.length
  let cHalt : List FlatInstr := pInT.2 ++ [.halt]
  let outFalsePc : ℕ := base + cHalt.length
  let cOutF : List FlatInstr := cHalt ++ [.push 0 false haltPc]
  let outTruePc : ℕ := base + cOutF.length
  let cOutT : List FlatInstr := cOutF ++ [.push 0 true haltPc]
  let outTargets : List ℕ := (syms M.k₁).map (fun s => if eOut s then outTruePc else outFalsePc)
  let pEp := emitPopChain base stk₁ outFalsePc outTargets cOutT
  let epiloguePc : ℕ := pEp.1
  let pairs : List (M.Λ × M.σ) := (xx (nΛ * nσ)).map ePair.symm
  let compLV : M.Λ × M.σ → List FlatInstr → ℕ × List FlatInstr :=
    fun lv c => compileStmt M eK syms trampPc epiloguePc base (M.m lv.1) lv.2 c
  let pBodies := compileSymBranches compLV pairs pEp.2
  let prologue : List FlatInstr :=
    [.pop 0 3 1 2, .push 1 false 0, .push 1 true 0,
     .pop 1 (trampPc M.main M.initialState) pInF.1 pInT.1]
  let tramps : List FlatInstr := pBodies.1.map FlatInstr.jump
  let prog : List FlatInstr := prologue ++ tramps ++ pBodies.2
  have htramps_len : tramps.length = nΛ * nσ := by
    simp [tramps, pBodies, compileSymBranches_length, pairs]
  have hpre_len : (prologue ++ tramps).length = base := by
    simp only [prologue, zf, z4, zh, htramps_len, base]
  have hprog_body : ∀ i < pBodies.2.length, prog[base + i]? = pBodies.2[i]? := by
    intro i hi
    dsimp only [prog]
    rw [← hpre_len, xu (qv _ _),
      qk]
  have hpref_lv : ∀ lv c, ∃ ext, (compLV lv c).2 = c ++ ext :=
    fun lv c => compileStmt_prefix M eK syms trampPc epiloguePc base (M.m lv.1) lv.2 c
  obtain ⟨ext_bodies, hext_bodies⟩ := compileSymBranches_prefix compLV hpref_lv pairs pEp.2
  have hprog_ep : ∀ i < pEp.2.length, prog[base + i]? = pEp.2[i]? := by
    intro i hi
    have hlen : i < pBodies.2.length := by
      dsimp only [pBodies]; rw [hext_bodies, zf]; omega
    rw [hprog_body i hlen]
    dsimp only [pBodies]
    rw [hext_bodies, zk hi]
  obtain ⟨ext_ep, hext_ep⟩ := emitPopChain_prefix base stk₁ outFalsePc outTargets cOutT
  have hprog_outT : ∀ i < cOutT.length, prog[base + i]? = cOutT[i]? := by
    intro i hi
    have hlen : i < pEp.2.length := by
      dsimp only [pEp]; rw [hext_ep, zf]; omega
    rw [hprog_ep i hlen]
    dsimp only [pEp]
    rw [hext_ep, zk hi]
  have hprog_outF : ∀ i < cOutF.length, prog[base + i]? = cOutF[i]? := by
    intro i hi
    have hlen : i < cOutT.length := by simp only [cOutT, zf, q2]; omega
    rw [hprog_outT i hlen]; dsimp [cOutT]; exact zk hi
  have hprog_halt : ∀ i < cHalt.length, prog[base + i]? = cHalt[i]? := by
    intro i hi
    have hlen : i < cOutF.length := by simp only [cOutF, zf, q2]; omega
    rw [hprog_outF i hlen]; dsimp [cOutF]; exact zk hi
  have hprog_inT : ∀ i < pInT.2.length, prog[base + i]? = pInT.2[i]? := by
    intro i hi
    have hlen : i < cHalt.length := by simp only [cHalt, zf, q2]; omega
    rw [hprog_halt i hlen]; dsimp [cHalt]; exact zk hi
  obtain ⟨ext_inT, hext_inT⟩ := emitPushSym_prefix base stk₀ rT 3 pInF.2
  have hprog_inF : ∀ i < pInF.2.length, prog[base + i]? = pInF.2[i]? := by
    intro i hi
    have hlen : i < pInT.2.length := by
      dsimp only [pInT]; rw [hext_inT, zf]; omega
    rw [hprog_inT i hlen]
    dsimp only [pInT]
    rw [hext_inT, zk hi]
  have hprog0 : prog[0]? = some (.pop 0 3 1 2) := rfl
  have hprog1 : prog[1]? = some (.push 1 false 0) := rfl
  have hprog2 : prog[2]? = some (.push 1 true 0) := rfl
  have hprog3 : prog[3]? = some (.pop 1 (trampPc M.main M.initialState) pInF.1 pInT.1) := rfl
  have hprog_tramp : ∀ (l : M.Λ) (v : M.σ),
      prog[trampPc l v]? =
        some (.jump (pBodies.1[(ePair (l, v)).val]'(by
          simp only [pBodies, compileSymBranches_length, pairs, qy, qp]
          exact (ePair (l, v)).isLt))) := by
    intro l v
    let pIdx := (ePair (l, v)).val
    have hpIdx : pIdx < tramps.length := by rw [htramps_len]; exact (ePair (l, v)).isLt
    have hpre_lt : 4 + pIdx < (prologue ++ tramps).length := by
      rw [zf]
      have hpro4 : prologue.length = 4 := rfl
      omega
    dsimp only [prog, trampPc]
    rw [zk hpre_lt]
    have hpro4 : prologue.length = 4 := rfl
    rw [← hpro4, xu (qv _ _),
      qk]
    rw [List.getElem?_eq_getElem hpIdx]
    simp only [tramps, qa]
    rfl
  have hhalt_at : prog[haltPc]? = some .halt := by
    dsimp only [haltPc]
    rw [hprog_halt pInT.2.length (by simp [cHalt])]
    exact getElem?_append_singleton pInT.2 .halt
  have houtF_at : prog[outFalsePc]? = some (.push 0 false haltPc) := by
    dsimp only [outFalsePc]
    rw [hprog_outF cHalt.length (by simp [cOutF])]
    exact getElem?_append_singleton cHalt _
  have houtT_at : prog[outTruePc]? = some (.push 0 true haltPc) := by
    dsimp only [outTruePc]
    rw [hprog_outT cOutF.length (by simp [cOutT])]
    exact getElem?_append_singleton cOutF _
  let maxD : ℕ := ((xx nΛ).map (fun i => stmtDepth (M.m (eΛ.symm i)))).foldr max 1
  have hmaxD : ∀ l : M.Λ, stmtDepth (M.m l) ≤ maxD := by
    intro l
    refine le_foldr_max_of_mem ?_
    rw [q7]
    exact ⟨eΛ l, xw _, by rw [eΛ.symm_apply_apply]⟩
  let stepBudget : ℕ := 1 + (2 * W + 2) * maxD
  have hsim_steps : ∀ (n : ℕ) (c c_end : M.Cfg) (stks : List (List Bool)),
      (flip bind M.step)^[n] (some c) = some c_end →
      SimStacks M eK syms c.stk stks →
      ∃ stks',
        FlatReachesIn prog ⟨some (cfgTargetPc M trampPc epiloguePc c), stks⟩
          ⟨some (cfgTargetPc M trampPc epiloguePc c_end), stks'⟩ (stepBudget * n) ∧
        SimStacks M eK syms c_end.stk stks' := by
    intro n
    induction n with
    | zero =>
      intro c c_end stks hrun hsim
      injection hrun with hce
      subst hce
      exact ⟨stks, FlatReachesIn.refl _ _, hsim⟩
    | succ n ih =>
      intro c c_end stks hrun hsim
      rw [x2] at hrun
      rcases c with ⟨optL, v, S⟩
      cases optL with
      | none =>
        change (flip bind M.step)^[n] none = some c_end at hrun
        rw [iterate_bind_none] at hrun
        cases hrun
      | some l =>
        change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some c_end at hrun
        let pIdx := (ePair (l, v)).val
        have hpIdx_pairs : pIdx < pairs.length := by
          simp only [pairs, qy, qp]
          exact (ePair (l, v)).isLt
        have hstep_tr : flatStep prog
            ⟨some (cfgTargetPc M trampPc epiloguePc ⟨some l, v, S⟩), stks⟩ =
            ⟨some (pBodies.1[pIdx]'(by rw [compileSymBranches_length]; exact hpIdx_pairs)),
             stks⟩ := by
          dsimp only [cfgTargetPc]
          change (match prog[trampPc l v]? with
            | none => _ | some .halt => _ | some (.jump _) => _
            | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
          rw [hprog_tramp l v]
        obtain ⟨c_sub, hbody_eq, hprog_sub⟩ :=
          compileSymBranches_spec prog base compLV hpref_lv pairs pIdx hpIdx_pairs pEp.2 hprog_body
        have hpairs_get : pairs[pIdx] = (l, v) := by
          simp only [pairs, qa, List.getElem_finRange]
          exact ePair.symm_apply_apply (l, v)
        rw [hbody_eq] at hstep_tr
        dsimp only [compLV] at hstep_tr hprog_sub
        rw [hpairs_get] at hstep_tr hprog_sub
        obtain ⟨stks₁, hreach_body, hsim₁⟩ :=
          compileStmt_spec M prog eσ eK syms W hW trampPc epiloguePc base
            (M.m l) v c_sub S stks (hmem_push l) hsim hprog_sub
        have h1step : FlatReachesIn prog
            ⟨some (cfgTargetPc M trampPc epiloguePc ⟨some l, v, S⟩), stks⟩
            ⟨some (cfgTargetPc M trampPc epiloguePc (TM2.stepAux (M.m l) v S)), stks₁⟩
            stepBudget := by
          refine ((FlatReachesIn.step hstep_tr).trans hreach_body).mono ?_
          dsimp only [stepBudget]
          exact Nat.add_le_add_left (x0 _ (hmaxD l)) 1
        obtain ⟨stks₂, hreach_rest, hsim₂⟩ := ih (TM2.stepAux (M.m l) v S) c_end stks₁ hrun hsim₁
        refine ⟨stks₂, (h1step.trans hreach_rest).mono ?_, hsim₂⟩
        rw [xj, xe]
  refine ⟨prog, W + 6, stepBudget + W + 3, ?_⟩
  intro inp res t hout
  rcases hout with ⟨⟨n, heval⟩, hn_le⟩
  obtain ⟨stks_rev, hrev_reach, hrev0, hrev1, hrev_ge2⟩ :=
    prologueRev_spec prog hprog0 hprog1 hprog2 inp [inp] rfl
  simp only [getStk, zg] at hrev1
  have hrev_k0 : getStk stks_rev stk₀ = encodeSymList (syms M.k₀) ([].map eIn.symm) := by
    rw [hrev_ge2 stk₀ (by dsimp [stk₀]; omega)]
    have hstk0_eq : stk₀ = (eK M.k₀).val + 2 := by dsimp [stk₀]; omega
    rw [hstk0_eq]; rfl
  have hrev_other : ∀ j, j ≠ 1 → j ≠ stk₀ → getStk stks_rev j = [] := by
    intro j hj1 hjk0
    by_cases hj0 : j = 0
    · subst hj0; exact hrev0
    · rw [hrev_ge2 j (by omega)]
      rcases j with _ | _ | j'
      · omega
      · omega
      · rfl
  obtain ⟨stks_init, henc_reach, hi0, hi1, hik0, hi_other⟩ :=
    prologueEnc_spec M eIn eK syms prog base (trampPc M.main M.initialState) W
      (hW M.k₀) (hmem_in false) (hmem_in true) [] pInF.2
      hprog_inF hprog_inT hprog3 inp.reverse [] stks_rev hrev0 hrev1 hrev_k0 hrev_other
  rw [zn, zg] at hik0
  rw [zj] at henc_reach
  have hsim_init : SimStacks M eK syms (initList M (inp.map eIn.symm)).stk stks_init := by
    refine ⟨hi0, hi1, ?_, ?_⟩
    · intro k a ha
      by_cases hk : k = M.k₀
      · subst hk
        rw [initList_stk_self, q7] at ha
        obtain ⟨b, _, rfl⟩ := ha
        exact hmem_in b
      · rw [initList_stk_ne M _ hk] at ha; simp at ha
    · intro k
      by_cases hk : k = M.k₀
      · subst hk; rw [initList_stk_self, hik0]
      · rw [initList_stk_ne M _ hk, encodeSymList_nil]
        exact hi_other (2 + (eK k).val) (fun heq => hk (eK.injective (Fin.ext (by omega))))
  have htarget_init : cfgTargetPc M trampPc epiloguePc (initList M (inp.map eIn.symm)) =
      trampPc M.main M.initialState := rfl
  rw [← htarget_init] at henc_reach
  obtain ⟨stks_halt, hrun_reach, hsim_halt⟩ :=
    hsim_steps n (initList M (inp.map eIn.symm)) (haltList M [eOut.symm res]) stks_init
      heval hsim_init
  have htarget_halt : cfgTargetPc M trampPc epiloguePc (haltList M [eOut.symm res]) =
      epiloguePc := rfl
  rw [htarget_halt] at hrun_reach
  let idxOut := (syms M.k₁).idxOf (eOut.symm res)
  have hidxOut_lt : idxOut < (syms M.k₁).length := x7 (hmem_out res)
  have hidxOut_targ : idxOut < outTargets.length := by simp [outTargets, hidxOut_lt]
  have hstk1_halt : getStk stks_halt stk₁ = (z0 idxOut false ++ [true]) ++ [] := by
    have hh := hsim_halt.2.2.2 M.k₁
    rw [haltList_stk_self] at hh
    exact hh
  obtain ⟨stks_ep, hep_reach, _, hep_other⟩ :=
    emitPopChain_sym prog base stk₁ outFalsePc outTargets idxOut hidxOut_targ cOutT
      stks_halt [] hstk1_halt hprog_ep
  have houtTarg_eq : outTargets[idxOut] = if res then outTruePc else outFalsePc := by
    dsimp [outTargets]
    rw [qa, q5 hidxOut_lt, eOut.apply_symm_apply]
  rw [houtTarg_eq] at hep_reach
  have hpush_out : flatStep prog ⟨some (if res then outTruePc else outFalsePc), stks_ep⟩ =
      ⟨some haltPc, pushStk stks_ep 0 res⟩ := by
    cases res
    · change (match prog[outFalsePc]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [houtF_at]
    · change (match prog[outTruePc]? with
        | none => _ | some .halt => _ | some (.jump _) => _
        | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
      rw [houtT_at]
  have hhalt_step : flatStep prog ⟨some haltPc, pushStk stks_ep 0 res⟩ =
      ⟨none, pushStk stks_ep 0 res⟩ := by
    change (match prog[haltPc]? with
      | none => _ | some .halt => _ | some (.jump _) => _
      | some (.push _ _ _) => _ | some (.pop _ _ _ _) => _) = _
    rw [hhalt_at]
  have htot_reach : FlatReachesIn prog ⟨some 0, [inp]⟩ ⟨none, pushStk stks_ep 0 res⟩
      ((W + 6) * (inp.length + 1) + (stepBudget + W + 3) * (t + 1)) := by
    have hc := ((((hrev_reach.trans henc_reach).trans hrun_reach).trans hep_reach).trans
      (FlatReachesIn.step hpush_out)).trans (FlatReachesIn.step hhalt_step)
    refine hc.mono ?_
    have hidxW : idxOut ≤ W := le_of_lt (lt_of_lt_of_le hidxOut_lt (hW M.k₁))
    have hstep_nt : stepBudget * n ≤ stepBudget * t := x0 _ hn_le
    have hring_init : (2 * inp.length + 1) + ((W + 2) * inp.length + 1) =
        (W + 4) * inp.length + 2 := by ring
    have hle_init : (W + 4) * inp.length + 2 ≤ (W + 6) * (inp.length + 1) := by
      have : (W + 6) * (inp.length + 1) = (W + 4) * inp.length + 2 * inp.length + W + 6 := by ring
      omega
    have hle_step : stepBudget * t + (idxOut + 1) + 1 + 1 ≤ (stepBudget + W + 3) * (t + 1) := by
      have : (stepBudget + W + 3) * (t + 1) =
          stepBudget * t + stepBudget + W * t + W + 3 * t + 3 := by ring
      omega
    omega
  intro steps hsteps
  have hexact := (htot_reach.mono hsteps).to_exact_halted
  dsimp [flatEval]
  rw [hexact]
  have hstk0_ep : getStk stks_ep 0 = [] := by
    rw [hep_other 0 (by dsimp [stk₁]; omega), hsim_halt.1]
  simp [getStk_pushStk_self, hstk0_ep]

end

end CompileFinTM2

end PudlakMod1

namespace PudlakMod3

open Computability Turing BitstringEncoding ComplexityTheory

noncomputable section

/- ### Shared Reachability & List Helpers -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.refl {σ : Type} (f : σ → Option σ) (a : σ) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [xi, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using qi with
  | add p q hp hq =>
    simp only [zm]
    exact j0 hp hq
  | monomial n c =>
    simp only [qj]
    exact x0 _ (qr h _)

lemma replicate_append_cons {α : Type*} (k : ℕ) (x : α) (xs : List α) :
    z0 k x ++ x :: xs = z0 (k + 1) x ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [zd, zc, ih]

lemma delimit_eq_flatMap (xs : List Bool) :
    delimit xs = xs.flatMap (fun b => [true, b]) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [delimit, ih, q9, zc, zb]

/- ### BitstringEncoding Equations for `List Bool` and Pairs -/

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_list_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [zc, bitEncode_list_cons, ih]

lemma length_bitEncode_list (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [bitEncode_list_cons]
    simp only [z4, ih]
    omega

lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

lemma bitEncode_pair (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  rw [bitEncode_pair, zf, length_delimit, length_bitEncode_list,
    length_bitEncode_list]
  omega


/- ### Horner Polynomial Evaluation in Unary -/

def hornerAcc : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, n, acc => hornerAcc cs n (n * acc + c)

def polyCoeffsRev (P : Polynomial ℕ) : List ℕ :=
  ((qf (P.natDegree + 1)).map P.coeff).reverse

lemma hornerAcc_range_rev (f : ℕ → ℕ) :
    ∀ (k n acc : ℕ),
      hornerAcc (((qf k).map f).reverse) n acc =
        acc * n ^ k + ∑ i ∈ Finset.range k, f i * n ^ i
  | 0, _, acc => by simp [hornerAcc]
  | k + 1, n, acc => by
    rw [qx, xd, qt, xf,
      qn, za, hornerAcc,
      hornerAcc_range_rev f k n (n * acc + f k), qo]
    ring

lemma hornerAcc_polyCoeffsRev (P : Polynomial ℕ) (n : ℕ) :
    hornerAcc (polyCoeffsRev P) n 0 = P.eval n := by
  dsimp [polyCoeffsRev]
  rw [hornerAcc_range_rev P.coeff (P.natDegree + 1) n 0, q6, x6,
    qe]

def encodeCoeffs (cs : List ℕ) : List Bool :=
  (cs.map (fun c => z0 c true ++ [false])).flatten

def hornerTotalPoly : List ℕ → Polynomial ℕ → Polynomial ℕ
  | [], _ => 1
  | c :: cs, accP =>
    accP * (zt 3 * x1 + zt 4) +
      zt (c + 5) +
      hornerTotalPoly cs (x1 * accP + zt c)

/- ### Machine 3B: `isPolyTime_mkInstanceBits` -/

section InstanceEncoder

def mkInstanceBits (progBits : List Bool) (p_m p_t : Polynomial ℕ) (x : List Bool) : List Bool :=
  delimit progBits ++ delimit x ++
    delimit (z0 (p_m.eval x.length) true) ++
    z0 (p_t.eval x.length) true

private def mkEncStk (s0 s1 s2 s3 s4 s5 s6 : List Bool) : Fin 7 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6

private lemma upd_enc0 (s0 s0' s1 s2 s3 s4 s5 s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 0 s0' = mkEncStk s0' s1 s2 s3 s4 s5 s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc1 (s0 s1 s1' s2 s3 s4 s5 s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 1 s1' = mkEncStk s0 s1' s2 s3 s4 s5 s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc2 (s0 s1 s2 s2' s3 s4 s5 s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 2 s2' = mkEncStk s0 s1 s2' s3 s4 s5 s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc3 (s0 s1 s2 s3 s3' s4 s5 s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 3 s3' = mkEncStk s0 s1 s2 s3' s4 s5 s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc4 (s0 s1 s2 s3 s4 s4' s5 s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 4 s4' = mkEncStk s0 s1 s2 s3 s4' s5 s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc5 (s0 s1 s2 s3 s4 s5 s5' s6 : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 5 s5' = mkEncStk s0 s1 s2 s3 s4 s5' s6 := by
  funext i; fin_cases i <;> rfl

private lemma upd_enc6 (s0 s1 s2 s3 s4 s5 s6 s6' : List Bool) :
    z9 (mkEncStk s0 s1 s2 s3 s4 s5 s6) 6 s6' = mkEncStk s0 s1 s2 s3 s4 s5 s6' := by
  funext i; fin_cases i <;> rfl

private def pushBitsStmt {Λ : Type} (stk : Fin 7) :
    List Bool → TM2.Stmt (fun _ : Fin 7 => Bool) Λ (Bool × Option Bool) →
      TM2.Stmt (fun _ : Fin 7 => Bool) Λ (Bool × Option Bool)
  | [], q => q
  | b :: bs, q => pushBitsStmt stk bs (.push stk (fun _ => b) q)

private abbrev el0 : Fin 12 := ⟨0, by decide⟩
private abbrev el1 : Fin 12 := ⟨1, by decide⟩
private abbrev el2 : Fin 12 := ⟨2, by decide⟩
private abbrev el3 : Fin 12 := ⟨3, by decide⟩
private abbrev el4 : Fin 12 := ⟨4, by decide⟩
private abbrev el5 : Fin 12 := ⟨5, by decide⟩
private abbrev el6 : Fin 12 := ⟨6, by decide⟩
private abbrev el7 : Fin 12 := ⟨7, by decide⟩
private abbrev el8 : Fin 12 := ⟨8, by decide⟩
private abbrev el9 : Fin 12 := ⟨9, by decide⟩
private abbrev el10 : Fin 12 := ⟨10, by decide⟩
private abbrev el11 : Fin 12 := ⟨11, by decide⟩

private def encProg (progBits : List Bool) (p_m p_t : Polynomial ℕ) :
    Fin 12 → TM2.Stmt (fun _ : Fin 7 => Bool) (Fin 12) (Bool × Option Bool)
  | ⟨0, _⟩ =>
    .pop 0 (fun _ o => (false, o))
      (.branch (fun v => v.2.isSome)
        (.pop 0 (fun _ o => (false, o))
          (.push 6 (fun v => v.2.getD false)
            (.push 1 (fun _ => true)
              (.pop 0 (fun _ _ => (false, none))
                (.goto (fun _ => el0))))))
        (pushBitsStmt 2 (encodeCoeffs (polyCoeffsRev p_t))
          (.load (fun _ => (false, none)) (.goto (fun _ => el1)))))
  | ⟨1, _⟩ =>
    .peek 2 (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) (.goto (fun _ => el2)))
        (.branch (fun v => v.1)
          (.load (fun _ => (true, none)) (.goto (fun _ => el9)))
          (.load (fun _ => (false, none)) (.goto (fun _ => el7)))))
  | ⟨2, _⟩ =>
    .pop 3 (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.load (fun v => (v.1, none)) (.goto (fun _ => el3)))
        (.load (fun v => (v.1, none)) (.goto (fun _ => el5))))
  | ⟨3, _⟩ =>
    .pop 1 (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push 5 (fun _ => true)
          (.push 4 (fun _ => true)
            (.load (fun v => (v.1, none)) (.goto (fun _ => el3)))))
        (.load (fun v => (v.1, none)) (.goto (fun _ => el4))))
  | ⟨4, _⟩ =>
    .pop 5 (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push 1 (fun _ => true)
          (.load (fun v => (v.1, none)) (.goto (fun _ => el4))))
        (.load (fun v => (v.1, none)) (.goto (fun _ => el2))))
  | ⟨5, _⟩ =>
    .pop 4 (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push 3 (fun _ => true)
          (.load (fun v => (v.1, none)) (.goto (fun _ => el5))))
        (.load (fun v => (v.1, none)) (.goto (fun _ => el6))))
  | ⟨6, _⟩ =>
    .pop 2 (fun v o => (v.1, o))
      (.branch (fun v => v.2.getD false)
        (.push 3 (fun _ => true)
          (.load (fun v => (v.1, none)) (.goto (fun _ => el6))))
        (.load (fun v => (v.1, none)) (.goto (fun _ => el1))))
  | ⟨7, _⟩ =>
    .pop 3 (fun _ o => (false, o))
      (.branch (fun v => v.2.isSome)
        (.push 0 (fun _ => false)
          (.push 0 (fun _ => true)
            (.push 0 (fun _ => true)
              (.load (fun _ => (false, none)) (.goto (fun _ => el7))))))
        (.load (fun _ => (true, none)) (.goto (fun _ => el8))))
  | ⟨8, _⟩ =>
    .push 0 (fun _ => false)
      (.push 0 (fun _ => false)
        (.push 0 (fun _ => true)
          (pushBitsStmt 2 (encodeCoeffs (polyCoeffsRev p_m))
            (.load (fun _ => (true, none)) (.goto (fun _ => el1))))))
  | ⟨9, _⟩ =>
    .pop 3 (fun _ o => (true, o))
      (.branch (fun v => v.2.isSome)
        (.push 0 (fun _ => false)
          (.push 0 (fun _ => true)
            (.push 0 (fun _ => true)
              (.push 0 (fun _ => false)
                (.push 0 (fun _ => true)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => (true, none)) (.goto (fun _ => el9)))))))))
        (.load (fun _ => (false, none)) (.goto (fun _ => el10))))
  | ⟨10, _⟩ =>
    .pop 1 (fun _ o => (false, o))
      (.branch (fun v => v.2.isSome)
        (.load (fun _ => (false, none)) (.goto (fun _ => el10)))
        (.push 0 (fun _ => false)
          (.push 0 (fun _ => false)
            (.push 0 (fun _ => true)
              (.load (fun _ => (false, none)) (.goto (fun _ => el11)))))))
  | ⟨_ + 11, _⟩ =>
    .pop 6 (fun _ o => (false, o))
      (.branch (fun v => v.2.isSome)
        (.push 0 (fun _ => false)
          (.push 0 (fun v => v.2.getD false)
            (.push 0 (fun _ => true)
              (.push 0 (fun _ => false)
                (.push 0 (fun _ => true)
                  (.push 0 (fun _ => true)
                    (.load (fun _ => (false, none)) (.goto (fun _ => el11)))))))))
        (pushBitsStmt 0 (bitEncode (delimit progBits))
          (.load (fun _ => (false, none)) .halt)))

private def encTM (progBits : List Bool) (p_m p_t : Polynomial ℕ) : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 12
  main := el0
  σ := Bool × Option Bool
  initialState := (false, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := encProg progBits p_m p_t

private def encCfg (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (l : Option (Fin 12)) (v : Bool × Option Bool)
    (s0 s1 s2 s3 s4 s5 s6 : List Bool) : (encTM progBits p_m p_t).Cfg :=
  ⟨l, v, mkEncStk s0 s1 s2 s3 s4 s5 s6⟩

private lemma stepAux_pushBitsStmt {Λ : Type} (stk : Fin 7) (bs : List Bool)
    (q : TM2.Stmt (fun _ : Fin 7 => Bool) Λ (Bool × Option Bool))
    (v : Bool × Option Bool) (S : Fin 7 → List Bool) :
    TM2.stepAux (pushBitsStmt stk bs q) v S =
      TM2.stepAux q v (z9 S stk (bs ++ S stk)) := by
  induction bs generalizing q with
  | nil => simp [pushBitsStmt]
  | cons b bs ih =>
    rw [pushBitsStmt, ih]
    simp only [TM2.stepAux, x5, zv, zc]

private lemma enc_unpack (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (xs accN accX : List Bool) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el0) (false, none) (bitEncode xs) accN [] [] [] [] accX)
      (some (encCfg progBits p_m p_t (some el1) (false, none)
        [] (z0 xs.length true ++ accN) (encodeCoeffs (polyCoeffsRev p_t))
        [] [] [] (xs.reverse ++ accX)))
      (xs.length + 1) := by
  induction xs generalizing accN accX with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el0) (false, none) _) = _
    dsimp only [encProg, el0, bitEncode_list_nil, TM2.stepAux, mkEncStk, z1, cond]
    rw [upd_enc0, stepAux_pushBitsStmt]
    simp only [mkEncStk, zg, upd_enc2, TM2.stepAux]
    rfl
  | cons b xs ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el0) (false, none)
          (bitEncode (b :: xs)) accN [] [] [] [] accX) =
        some (encCfg progBits p_m p_t (some el0) (false, none)
          (bitEncode xs) (true :: accN) [] [] [] [] (b :: accX)) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el0) (false, none) _) = _
      simp only [encProg, el0, bitEncode_list_cons, TM2.stepAux, mkEncStk,
        z2, z3, z1, z8, cond_true,
        upd_enc0, upd_enc6, upd_enc1]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: accN) (b :: accX))
    rw [replicate_append_cons] at htr
    have hrev : xs.reverse ++ b :: accX = (b :: xs).reverse ++ accX := by
      simp [ze, z7]
    rw [hrev] at htr
    exact htr.mono (by simp only [z4]; omega)

private lemma enc_copyN (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 cStk s3 s4 s5 s6 : List Bool) (k : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el3) (pass, none) s0 (z0 k true) cStk s3 s4 s5 s6)
      (some (encCfg progBits p_m p_t (some el4) (pass, none) s0 [] cStk s3
        (z0 k true ++ s4) (z0 k true ++ s5) s6))
      (k + 1) := by
  induction k generalizing s4 s5 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el3) (pass, none) _) = _
    simp only [encProg, el3, zi, zb, TM2.stepAux, mkEncStk,
      z5, z6, z1, cond_false, upd_enc1]
    rfl
  | succ k ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el3) (pass, none)
          s0 (true :: z0 k true) cStk s3 s4 s5 s6) =
        some (encCfg progBits p_m p_t (some el3) (pass, none)
          s0 (z0 k true) cStk s3 (true :: s4) (true :: s5) s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el3) (pass, none) _) = _
      simp only [encProg, el3, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc1, upd_enc5, upd_enc4]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s4) (true :: s5))
    rw [replicate_append_cons, replicate_append_cons] at htr
    rw [zd]
    exact htr.mono (by omega)

private lemma enc_restoreN (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 s1 cStk s3 s4 s6 : List Bool) (k : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el4) (pass, none) s0 s1 cStk s3 s4 (z0 k true) s6)
      (some (encCfg progBits p_m p_t (some el2) (pass, none)
        s0 (z0 k true ++ s1) cStk s3 s4 [] s6))
      (k + 1) := by
  induction k generalizing s1 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el4) (pass, none) _) = _
    simp only [encProg, el4, zi, zb, TM2.stepAux, mkEncStk,
      z5, z6, z1, cond_false, upd_enc5]
    rfl
  | succ k ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el4) (pass, none)
          s0 s1 cStk s3 s4 (true :: z0 k true) s6) =
        some (encCfg progBits p_m p_t (some el4) (pass, none)
          s0 (true :: s1) cStk s3 s4 (z0 k true) s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el4) (pass, none) _) = _
      simp only [encProg, el4, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc5, upd_enc1]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s1))
    rw [replicate_append_cons] at htr
    rw [zd]
    exact htr.mono (by omega)

private lemma enc_mulLoop (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 cStk s4 s6 : List Bool) (n acc : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el2) (pass, none)
        s0 (z0 n true) cStk (z0 acc true) s4 [] s6)
      (some (encCfg progBits p_m p_t (some el5) (pass, none)
        s0 (z0 n true) cStk [] (z0 (n * acc) true ++ s4) [] s6))
      (acc * (2 * n + 3) + 1) := by
  induction acc generalizing s4 with
  | zero =>
    simp only [zi, Nat.mul_zero, zb, q6, x6]
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el2) (pass, none) _) = _
    simp only [encProg, TM2.stepAux, mkEncStk, z5, z6,
      z1, cond_false, upd_enc3]
    rfl
  | succ acc ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el2) (pass, none)
          s0 (z0 n true) cStk (true :: z0 acc true) s4 [] s6) =
        some (encCfg progBits p_m p_t (some el3) (pass, none)
          s0 (z0 n true) cStk (z0 acc true) s4 [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el2) (pass, none) _) = _
      simp only [encProg, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc3]
      rfl
    have hcopy := enc_copyN progBits p_m p_t pass s0 cStk (z0 acc true) s4 [] s6 n
    rw [zg] at hcopy
    have hrest := enc_restoreN progBits p_m p_t pass s0 [] cStk (z0 acc true)
      (z0 n true ++ s4) s6 n
    rw [zg] at hrest
    have hsub := ((RIn.single h1).trans hcopy).trans hrest
    have hfull := hsub.trans (ih (z0 n true ++ s4))
    rw [zd]
    have hrep_mul : z0 (n * acc) true ++ (z0 n true ++ s4) =
        z0 (n * (acc + 1)) true ++ s4 := by
      rw [← z7, ← xt, xj, xe]
    rw [hrep_mul] at hfull
    refine hfull.mono ?_
    have hring : 1 + (n + 1) + (n + 1) + (acc * (2 * n + 3) + 1) =
        (acc + 1) * (2 * n + 3) + 1 := by ring
    omega

private lemma enc_move4to3 (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 s1 cStk s3 s6 : List Bool) (k : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el5) (pass, none)
        s0 s1 cStk s3 (z0 k true) [] s6)
      (some (encCfg progBits p_m p_t (some el6) (pass, none)
        s0 s1 cStk (z0 k true ++ s3) [] [] s6))
      (k + 1) := by
  induction k generalizing s3 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el5) (pass, none) _) = _
    simp only [encProg, el5, zi, zb, TM2.stepAux, mkEncStk,
      z5, z6, z1, cond_false, upd_enc4]
    rfl
  | succ k ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el5) (pass, none)
          s0 s1 cStk s3 (true :: z0 k true) [] s6) =
        some (encCfg progBits p_m p_t (some el5) (pass, none)
          s0 s1 cStk (true :: s3) (z0 k true) [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el5) (pass, none) _) = _
      simp only [encProg, el5, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc4, upd_enc3]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s3))
    rw [replicate_append_cons] at htr
    rw [zd]
    exact htr.mono (by omega)

private lemma enc_addCoeff (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 s1 restC s3 s6 : List Bool) (c : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el6) (pass, none)
        s0 s1 (z0 c true ++ false :: restC) s3 [] [] s6)
      (some (encCfg progBits p_m p_t (some el1) (pass, none)
        s0 s1 restC (z0 c true ++ s3) [] [] s6))
      (c + 1) := by
  induction c generalizing s3 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el6) (pass, none) _) = _
    simp only [encProg, el6, zi, zb, TM2.stepAux, mkEncStk,
      z2, z3, z8, cond_false, upd_enc2]
    rfl
  | succ c ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el6) (pass, none)
          s0 s1 (true :: (z0 c true ++ false :: restC)) s3 [] [] s6) =
        some (encCfg progBits p_m p_t (some el6) (pass, none)
          s0 s1 (z0 c true ++ false :: restC) (true :: s3) [] [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el6) (pass, none) _) = _
      simp only [encProg, el6, TM2.stepAux, mkEncStk, z2, z3,
        z8, cond_true, upd_enc2, upd_enc3]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: s3))
    rw [replicate_append_cons] at htr
    rw [zd, zc]
    exact htr.mono (by omega)

private lemma enc_hornerRun (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (pass : Bool) (s0 s6 : List Bool) (n : ℕ) :
    ∀ (cs : List ℕ) (accP : Polynomial ℕ),
      RIn (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el1) (pass, none)
          s0 (z0 n true) (encodeCoeffs cs)
          (z0 (accP.eval n) true) [] [] s6)
        (some (encCfg progBits p_m p_t (some (if pass then el9 else el7)) (pass, none)
          s0 (z0 n true) []
          (z0 (hornerAcc cs n (accP.eval n)) true) [] [] s6))
        ((hornerTotalPoly cs accP).eval n)
  | [], accP => by
    simp only [encodeCoeffs, x8, x9, hornerAcc, hornerTotalPoly,
      qq]
    cases pass <;> {
      refine RIn.single ?_
      change some (TM2.stepAux (encProg progBits p_m p_t el1) _ _) = _
      simp only [encProg, TM2.stepAux, mkEncStk, z5, z1,
        cond_false, cond_true]
      rfl
    }
  | c :: cs, accP => by
    have hc_eq : encodeCoeffs (c :: cs) =
        z0 c true ++ false :: encodeCoeffs cs := by
      simp [encodeCoeffs, z7]
    have hpeek : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el1) (pass, none)
          s0 (z0 n true) (encodeCoeffs (c :: cs))
          (z0 (accP.eval n) true) [] [] s6) =
        some (encCfg progBits p_m p_t (some el2) (pass, none)
          s0 (z0 n true) (encodeCoeffs (c :: cs))
          (z0 (accP.eval n) true) [] [] s6) := by
      rw [hc_eq]
      change some (TM2.stepAux (encProg progBits p_m p_t el1) (pass, none) _) = _
      cases c <;> {
        simp only [encProg, zi, zd, zb,
          zc, TM2.stepAux, mkEncStk, z2, z1, cond_true]
        rfl
      }
    have hmul := enc_mulLoop progBits p_m p_t pass s0 (encodeCoeffs (c :: cs)) [] s6 n (accP.eval n)
    rw [zg] at hmul
    have hmv := enc_move4to3 progBits p_m p_t pass s0 (z0 n true)
      (encodeCoeffs (c :: cs)) [] s6 (n * accP.eval n)
    rw [zg] at hmv
    have hadd := enc_addCoeff progBits p_m p_t pass s0 (z0 n true)
      (encodeCoeffs cs) (z0 (n * accP.eval n) true) s6 c
    rw [← hc_eq, ← xt, xe c _] at hadd
    let accP' := x1 * accP + zt c
    have heval' : accP'.eval n = n * accP.eval n + c := by
      simp [accP']
    rw [← heval'] at hadd
    have hih := enc_hornerRun progBits p_m p_t pass s0 s6 n cs accP'
    have h1234 := (((RIn.single hpeek).trans hmul).trans hmv).trans hadd
    have htot := h1234.trans hih
    rw [heval'] at htot
    dsimp only [accP'] at htot
    refine htot.mono ?_
    simp only [hornerTotalPoly, zm, zz,
      zq, zx]
    have hring : 1 + (accP.eval n * (2 * n + 3) + 1) + (n * accP.eval n + 1) + (c + 1) =
        accP.eval n * (3 * n + 3) + (c + 4) := by ring
    have hmono_mul : accP.eval n * (3 * n + 3) ≤ accP.eval n * (3 * n + 4) :=
      x0 _ (by omega)
    omega

private lemma enc_emitPt (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (s0 s1 s6 : List Bool) (k : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el7) (false, none)
        s0 s1 [] (z0 k true) [] [] s6)
      (some (encCfg progBits p_m p_t (some el8) (true, none)
        (bitEncode (z0 k true) ++ s0) s1 [] [] [] [] s6))
      (k + 1) := by
  induction k generalizing s0 with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el7) (false, none) _) = _
    simp only [encProg, el7, zi, bitEncode_list_nil, zb,
      TM2.stepAux, mkEncStk, z5, z6, z1, cond_false, upd_enc3]
    rfl
  | succ k ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el7) (false, none)
          s0 s1 [] (true :: z0 k true) [] [] s6) =
        some (encCfg progBits p_m p_t (some el7) (false, none)
          (true :: true :: false :: s0) s1 [] (z0 k true) [] [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el7) (false, none) _) = _
      simp only [encProg, el7, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc3, upd_enc0]
      rfl
    have htr := (RIn.single h1).trans (ih (true :: true :: false :: s0))
    have hbe : bitEncode (z0 k true) ++ true :: true :: false :: s0 =
        bitEncode (z0 (k + 1) true) ++ s0 := by
      have hrep1 : z0 (k + 1) true = z0 k true ++ [true] := by
        simpa using (replicate_append_cons k true []).symm
      rw [hrep1, bitEncode_list_append, z7]
      rfl
    rw [hbe] at htr
    rw [zd]
    exact htr.mono (by omega)

private lemma enc_emitPm_aux (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (s1 s6 : List Bool) :
    ∀ (m : ℕ) (acc0 : List Bool),
      RIn (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el9) (true, none)
          acc0 s1 [] (z0 m true) [] [] s6)
        (some (encCfg progBits p_m p_t (some el10) (false, none)
          (bitEncode ((z0 m true).flatMap (fun b => [true, b])) ++ acc0)
          s1 [] [] [] [] s6))
        (m + 1)
  | 0, acc0 => by
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el9) (true, none) _) = _
    simp only [encProg, el9, zi, xz, bitEncode_list_nil,
      zb, TM2.stepAux, mkEncStk, z5, z6,
      z1, cond_false, upd_enc3]
    rfl
  | m + 1, acc0 => by
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el9) (true, none)
          acc0 s1 [] (true :: z0 m true) [] [] s6) =
        some (encCfg progBits p_m p_t (some el9) (true, none)
          (true :: true :: false :: true :: true :: false :: acc0)
          s1 [] (z0 m true) [] [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el9) (true, none) _) = _
      simp only [encProg, el9, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc3, upd_enc0]
      rfl
    have htr := (RIn.single h1).trans
      (enc_emitPm_aux progBits p_m p_t s1 s6 m
        (true :: true :: false :: true :: true :: false :: acc0))
    have hbe : bitEncode ((z0 m true).flatMap (fun b => [true, b])) ++
        true :: true :: false :: true :: true :: false :: acc0 =
        bitEncode ((z0 (m + 1) true).flatMap (fun b => [true, b])) ++ acc0 := by
      have hrep1 : z0 (m + 1) true = z0 m true ++ [true] := by
        simpa using (replicate_append_cons m true []).symm
      rw [hrep1, xq, bitEncode_list_append, z7]
      rfl
    rw [hbe] at htr
    rw [zd]
    exact htr.mono (by omega)

private lemma enc_emitPm (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (s0 s1 s6 : List Bool) (k : ℕ) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el9) (true, none)
        (true :: false :: false :: s0) s1 [] (z0 k true) [] [] s6)
      (some (encCfg progBits p_m p_t (some el10) (false, none)
        (bitEncode (delimit (z0 k true)) ++ s0) s1 [] [] [] [] s6))
      (k + 1) := by
  have hh := enc_emitPm_aux progBits p_m p_t s1 s6 k (true :: false :: false :: s0)
  rw [delimit_eq_flatMap (z0 k true), bitEncode_list_append, z7]
  exact hh

private lemma enc_drainN (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (s0 s1 s6 : List Bool) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el10) (false, none) s0 s1 [] [] [] [] s6)
      (some (encCfg progBits p_m p_t (some el11) (false, none)
        (true :: false :: false :: s0) [] [] [] [] [] s6))
      (s1.length + 1) := by
  induction s1 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el10) (false, none) _) = _
    simp only [encProg, el10, TM2.stepAux, mkEncStk, z5, z6,
      z1, cond_false, upd_enc1, upd_enc0]
    rfl
  | cons b s1 ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el10) (false, none) s0 (b :: s1) [] [] [] [] s6) =
        some (encCfg progBits p_m p_t (some el10) (false, none) s0 s1 [] [] [] [] s6) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el10) (false, none) _) = _
      simp only [encProg, el10, TM2.stepAux, mkEncStk, z2, z3,
        z1, cond_true, upd_enc1]
      rfl
    have htr := (RIn.single h1).trans ih
    exact htr.mono (by simp only [z4]; omega)

private lemma enc_emitX (progBits : List Bool) (p_m p_t : Polynomial ℕ)
    (s0 xRev : List Bool) :
    RIn (encTM progBits p_m p_t).step
      (encCfg progBits p_m p_t (some el11) (false, none) s0 [] [] [] [] [] xRev)
      (some (haltList (encTM progBits p_m p_t)
        (bitEncode (delimit progBits) ++
          bitEncode (xRev.reverse.flatMap (fun b => [true, b])) ++ s0)))
      (xRev.length + 1) := by
  induction xRev generalizing s0 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (encProg progBits p_m p_t el11) (false, none) _) = _
    dsimp only [encProg, el11, TM2.stepAux, mkEncStk, z1, cond]
    rw [upd_enc6, stepAux_pushBitsStmt]
    simp only [mkEncStk, upd_enc0, TM2.stepAux, zl, xz,
      bitEncode_list_nil, zg]
    dsimp [haltList, encTM]
    congr 2; funext i; fin_cases i <;> rfl
  | cons b xr ih =>
    have h1 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el11) (false, none) s0 [] [] [] [] [] (b :: xr)) =
        some (encCfg progBits p_m p_t (some el11) (false, none)
          (true :: true :: false :: true :: b :: false :: s0) [] [] [] [] [] xr) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el11) (false, none) _) = _
      simp only [encProg, el11, TM2.stepAux, mkEncStk, z2, z3,
        z1, z8, cond_true, upd_enc6, upd_enc0]
      rfl
    have htr := (RIn.single h1).trans
      (ih (true :: true :: false :: true :: b :: false :: s0))
    have hrev : (b :: xr).reverse.flatMap (fun c => [true, c]) =
        xr.reverse.flatMap (fun c => [true, c]) ++ [true, b] := by
      rw [ze, xq]
      rfl
    rw [hrev, bitEncode_list_append, z7, z7]
    have htb : bitEncode [true, b] ++ s0 =
        true :: true :: false :: true :: b :: false :: s0 := rfl
    rw [htb]
    have hlen_cons : (b :: xr).length = xr.length + 1 := rfl
    simp only [z7] at htr ⊢
    exact htr.mono (by omega)

theorem isPolyTime_mkInstanceBits (progBits : List Bool) (p_m p_t : Polynomial ℕ) :
    IsPolyTime (mkInstanceBits progBits p_m p_t) := by
  let timePoly : Polynomial ℕ :=
    zt 3 * x1 + zt 10 +
      hornerTotalPoly (polyCoeffsRev p_t) 0 + p_t +
      hornerTotalPoly (polyCoeffsRev p_m) 0 + p_m
  have hout : ∀ x : List Bool,
      Nonempty (TM2OutputsInTime (encTM progBits p_m p_t)
        (xa (Equiv.refl Bool).invFun (bitEncode x))
        (some (xa (Equiv.refl Bool).invFun (bitEncode (mkInstanceBits progBits p_m p_t x))))
        (timePoly.eval (bitEncode x).length)) := by
    intro x
    have hinit : initList (encTM progBits p_m p_t) (bitEncode x) =
        encCfg progBits p_m p_t (some el0) (false, none) (bitEncode x) [] [] [] [] [] [] := by
      dsimp [initList, encTM, encCfg]
      congr 1; funext i; fin_cases i <;> rfl
    have s_unp := enc_unpack progBits p_m p_t x [] []
    simp only [zg] at s_unp
    have s_ht := enc_hornerRun progBits p_m p_t false [] x.reverse x.length (polyCoeffsRev p_t) 0
    simp only [q3, zi, hornerAcc_polyCoeffsRev] at s_ht
    have s_ept := enc_emitPt progBits p_m p_t [] (z0 x.length true) x.reverse
      (p_t.eval x.length)
    rw [zg] at s_ept
    have hstep8 : (encTM progBits p_m p_t).step
        (encCfg progBits p_m p_t (some el8) (true, none)
          (bitEncode (z0 (p_t.eval x.length) true))
          (z0 x.length true) [] [] [] [] x.reverse) =
        some (encCfg progBits p_m p_t (some el1) (true, none)
          (true :: false :: false :: bitEncode (z0 (p_t.eval x.length) true))
          (z0 x.length true) (encodeCoeffs (polyCoeffsRev p_m)) [] [] [] x.reverse) := by
      change some (TM2.stepAux (encProg progBits p_m p_t el8) (true, none) _) = _
      dsimp only [encProg, el8, TM2.stepAux]
      rw [upd_enc0, upd_enc0, upd_enc0, stepAux_pushBitsStmt]
      simp only [mkEncStk, zg, upd_enc2, TM2.stepAux]
      rfl
    have s_hm := enc_hornerRun progBits p_m p_t true
      (true :: false :: false :: bitEncode (z0 (p_t.eval x.length) true))
      x.reverse x.length (polyCoeffsRev p_m) 0
    simp only [q3, zi, hornerAcc_polyCoeffsRev] at s_hm
    have s_epm := enc_emitPm progBits p_m p_t
      (bitEncode (z0 (p_t.eval x.length) true))
      (z0 x.length true) x.reverse (p_m.eval x.length)
    have s_dr := enc_drainN progBits p_m p_t
      (bitEncode (delimit (z0 (p_m.eval x.length) true)) ++
        bitEncode (z0 (p_t.eval x.length) true))
      (z0 x.length true) x.reverse
    rw [zo] at s_dr
    have s_ex := enc_emitX progBits p_m p_t
      (true :: false :: false ::
        (bitEncode (delimit (z0 (p_m.eval x.length) true)) ++
          bitEncode (z0 (p_t.eval x.length) true)))
      x.reverse
    rw [zn, zj] at s_ex
    have hout_eq : bitEncode (delimit progBits) ++
        bitEncode (x.flatMap (fun b => [true, b])) ++
        (true :: false :: false ::
          (bitEncode (delimit (z0 (p_m.eval x.length) true)) ++
            bitEncode (z0 (p_t.eval x.length) true))) =
        bitEncode (mkInstanceBits progBits p_m p_t x) := by
      dsimp [mkInstanceBits]
      rw [bitEncode_list_append, bitEncode_list_append, bitEncode_list_append,
        delimit_eq_flatMap x, bitEncode_list_append]
      simp only [z7, bitEncode_list_cons, bitEncode_list_nil, zc,
        zb]
    rw [hout_eq] at s_ex
    have hcomb := ((((((s_unp.trans s_ht).trans s_ept).trans (RIn.single hstep8)).trans
      s_hm).trans s_epm).trans s_dr).trans s_ex
    rw [← hinit] at hcomb
    obtain ⟨steps, hsteps, heval⟩ := hcomb
    have hx_le : x.length ≤ (bitEncode x).length := by
      rw [length_bitEncode_list]; omega
    have h1 := poly_eval_mono (hornerTotalPoly (polyCoeffsRev p_t) 0) hx_le
    have h2 := poly_eval_mono p_t hx_le
    have h3 := poly_eval_mono (hornerTotalPoly (polyCoeffsRev p_m) 0) hx_le
    have h4 := poly_eval_mono p_m hx_le
    have heval' : (flip bind (encTM progBits p_m p_t).step)^[steps]
        (some (initList (encTM progBits p_m p_t) (xa (Equiv.refl Bool).invFun (bitEncode x)))) =
        q4 (haltList (encTM progBits p_m p_t))
          (some (xa (Equiv.refl Bool).invFun (bitEncode (mkInstanceBits progBits p_m p_t x)))) :=
      ((congrArg (fun l : List Bool =>
          (flip bind (encTM progBits p_m p_t).step)^[steps]
            (some (initList (encTM progBits p_m p_t) l)))
        (xm (bitEncode x))).trans heval).trans
        (congrArg (fun l : List Bool => some (haltList (encTM progBits p_m p_t) l))
          (xm (bitEncode (mkInstanceBits progBits p_m p_t x))).symm)
    refine ⟨⟨⟨steps, heval'⟩, hsteps.trans ?_⟩⟩
    simp only [timePoly, zm, zz, zq,
      zx]
    omega
  exact ⟨{
    tm := encTM progBits p_m p_t
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

end InstanceEncoder

end

end PudlakMod3

namespace PudlakMod2

open Computability Turing BitstringEncoding ComplexityTheory

noncomputable section

/- ### 1. Core `FlatInstr` / `rawRun` / `U` definitions (matching Modules 1 and 3) -/

open PudlakMod1 (FlatInstr FlatCfg getStk pushStk popStk flatStep flatStep_halted flatEval)
open PudlakMod3 (mkInstanceBits)

def unary (n : ℕ) : List Bool :=
  z0 n true ++ [false]

def decodeUnary : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (decodeUnary rest).map fun p => (p.1 + 1, p.2)
  | [] => none

@[simp]
lemma decodeUnary_unary (n : ℕ) (rest : List Bool) :
    decodeUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, zd, zc, decodeUnary]
    change q4 (fun p => (p.1 + 1, p.2)) (decodeUnary (unary n ++ rest)) = some (n + 1, rest)
    rw [ih]; rfl

@[simp]
lemma decodeUnary_unary_nil (n : ℕ) :
    decodeUnary (unary n) = some (n, []) := by
  simpa using decodeUnary_unary n []

lemma decodeUnary_len {bs rest : List Bool} {n : ℕ}
    (h : decodeUnary bs = some (n, rest)) : n + 1 + rest.length = bs.length := by
  induction bs generalizing n with
  | nil => cases h
  | cons b bs ih =>
    cases b
    · simp only [decodeUnary, q8, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp; omega
    · simp only [decodeUnary, xb] at h
      rcases h with ⟨⟨m, r'⟩, hm, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have := ih hm; simp; omega

def encodeInstr : FlatInstr → List Bool
  | .halt => [false, false]
  | .jump next => [false, true] ++ unary next
  | .push stk bit next => [true, false, bit] ++ unary stk ++ unary next
  | .pop stk onE onF onT =>
    [true, true] ++ unary stk ++ unary onE ++ unary onF ++ unary onT

def decodeInstr : List Bool → Option FlatInstr
  | false :: false :: _ => some .halt
  | false :: true :: r => (decodeUnary r).map fun p => .jump p.1
  | true :: false :: b :: r =>
    (decodeUnary r).bind fun p1 =>
      (decodeUnary p1.2).map fun p2 => .push p1.1 b p2.1
  | true :: true :: r =>
    (decodeUnary r).bind fun p1 =>
      (decodeUnary p1.2).bind fun p2 =>
        (decodeUnary p2.2).bind fun p3 =>
          (decodeUnary p3.2).map fun p4 => .pop p1.1 p2.1 p3.1 p4.1
  | _ => none

@[simp]
lemma decodeInstr_encodeInstr (ins : FlatInstr) :
    decodeInstr (encodeInstr ins) = some ins := by
  cases ins <;> simp [encodeInstr, decodeInstr, z7]

def encodeProg (prog : List FlatInstr) : List Bool :=
  (prog.map (fun ins => delimit (encodeInstr ins))).flatten

def fetchBlock : List Bool → ℕ → Option (Option (List Bool))
  | [], _ => some none
  | b :: rest, 0 => (undelimit (b :: rest)).map fun p => some p.1
  | b :: rest, k + 1 => (undelimit (b :: rest)).bind fun p => fetchBlock p.2 k

lemma delimit_encodeInstr_cons (ins : FlatInstr) :
    ∃ b tail, delimit (encodeInstr ins) = b :: tail := by
  cases ins <;> exact ⟨true, _, rfl⟩

lemma fetchBlock_encodeProg (prog : List FlatInstr) (idx : ℕ) :
    fetchBlock (encodeProg prog) idx = some (prog[idx]?.map encodeInstr) := by
  induction prog generalizing idx with
  | nil => simp [encodeProg, fetchBlock]
  | cons ins ps ih =>
    obtain ⟨b, tail, hdel⟩ := delimit_encodeInstr_cons ins
    have henc : encodeProg (ins :: ps) = b :: (tail ++ encodeProg ps) := by
      simp only [encodeProg, x3, x4, hdel, zc]
    have hund : undelimit (b :: (tail ++ encodeProg ps)) = some (encodeInstr ins, encodeProg ps) := by
      rw [← zc, ← hdel, undelimit_delimit]
    cases idx with
    | zero =>
      rw [henc, fetchBlock, hund]; rfl
    | succ k =>
      rw [henc, fetchBlock, hund]; exact ih k

def rawRun (progBits : List Bool) : ℕ → ℕ → List (List Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, pc, stks =>
    match fetchBlock progBits pc with
    | none => false
    | some none => (getStk stks 0).head?.getD false
    | some (some blk) =>
      match decodeInstr blk with
      | none => false
      | some .halt => (getStk stks 0).head?.getD false
      | some (.jump next) => rawRun progBits fuel next stks
      | some (.push k b next) => rawRun progBits fuel next (pushStk stks k b)
      | some (.pop k onE onF onT) =>
        let res := popStk stks k
        match res.1 with
        | none => rawRun progBits fuel onE res.2
        | some false => rawRun progBits fuel onF res.2
        | some true => rawRun progBits fuel onT res.2

lemma rawRun_encodeProg (prog : List FlatInstr) (t pc : ℕ) (stks : List (List Bool)) :
    rawRun (encodeProg prog) t pc stks =
      let c := (flatStep prog)^[t] ⟨some pc, stks⟩
      c.pc.isNone && ((getStk c.stks 0).head?.getD false) := by
  induction t generalizing pc stks with
  | zero => rfl
  | succ fuel ih =>
    rw [x2]
    simp only [rawRun, fetchBlock_encodeProg, flatStep]
    rcases hp : prog[pc]? with _ | ins
    · simp [flatStep_halted]
    · cases ins with
      | halt => simp [flatStep_halted]
      | jump next => simpa using ih next stks
      | push k b next => simpa using ih next (pushStk stks k b)
      | pop k onE onF onT =>
        simp only [xl, decodeInstr_encodeInstr]
        cases hres : (popStk stks k).1 with
        | none => exact ih onE (popStk stks k).2
        | some bit =>
          cases bit
          · exact ih onF (popStk stks k).2
          · exact ih onT (popStk stks k).2

def parseZ (z : List Bool) : Option (List Bool × List Bool × List Bool × List Bool) :=
  match undelimit z with
  | none => none
  | some (progBits, r1) =>
    match undelimit r1 with
    | none => none
    | some (x, r2) =>
      match undelimit r2 with
      | none => none
      | some (mStr, tStr) => some (progBits, x, mStr, tStr)

def U (zy : List Bool × List Bool) : Bool :=
  match parseZ zy.1 with
  | none => false
  | some (progBits, x, mStr, tStr) =>
    if zy.2.length ≤ mStr.length then
      rawRun progBits tStr.length 0 [bitEncode (x, zy.2)]
    else
      false

theorem U_mkInstanceBits (prog : List FlatInstr) (p_m p_t : Polynomial ℕ) (x y : List Bool) :
    U (mkInstanceBits (encodeProg prog) p_m p_t x, y) =
      (decide (y.length ≤ p_m.eval x.length) &&
        flatEval prog (bitEncode (x, y)) (p_t.eval x.length)) := by
  have hp : parseZ (mkInstanceBits (encodeProg prog) p_m p_t x) =
      some (encodeProg prog, x,
        z0 (p_m.eval x.length) true,
        z0 (p_t.eval x.length) true) := by
    simp [parseZ, mkInstanceBits, z7]
  simp only [U, hp, zo]
  by_cases hle : y.length ≤ p_m.eval x.length
  · simp [hle, rawRun_encodeProg, flatEval]
  · simp [hle]

/- ### 2. Bank Encoding Algebra -/

def encodeBank (stks : List (List Bool)) : List Bool :=
  (stks.map delimit).flatten

def dropStks (stks : List (List Bool)) : ℕ → List (List Bool)
  | 0 => stks
  | k + 1 => match stks with
    | [] => []
    | _ :: ss => dropStks ss k

def skipAcc (stks : List (List Bool)) : ℕ → List Bool → List Bool
  | 0, acc => acc
  | k + 1, acc => match stks with
    | [] => skipAcc [] k (false :: acc)
    | s :: ss => skipAcc ss k ((delimit s).reverse ++ acc)

@[simp]
lemma dropStks_nil (k : ℕ) : dropStks [] k = [] := by
  cases k <;> rfl

lemma popStk_nil_fst (k : ℕ) : (popStk [] k).1 = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popStk, ih]

lemma skipAcc_restore_push (stks : List (List Bool)) (k : ℕ) (acc : List Bool) (b : Bool) :
    (skipAcc stks k acc).reverse ++ encodeBank (pushStk (dropStks stks k) 0 b) =
      acc.reverse ++ encodeBank (pushStk stks k b) := by
  induction k generalizing stks acc with
  | zero => simp [skipAcc, dropStks]
  | succ k ih =>
    cases stks with
    | nil =>
      simp only [skipAcc, dropStks]
      have h := ih [] (false :: acc)
      rw [dropStks_nil] at h
      rw [h]
      simp [encodeBank, pushStk, delimit, z7]
    | cons s ss =>
      simp only [skipAcc, dropStks]
      rw [ih ss ((delimit s).reverse ++ acc)]
      simp [encodeBank, pushStk, xf, z7]

lemma popStk_dropStks_fst (stks : List (List Bool)) (k : ℕ) :
    (popStk (dropStks stks k) 0).1 = (popStk stks k).1 := by
  induction k generalizing stks with
  | zero => simp [dropStks]
  | succ k ih =>
    cases stks with
    | nil => simp [dropStks, popStk, popStk_nil_fst]
    | cons s ss => simp [dropStks, popStk, ih ss]

lemma skipAcc_restore_pop (stks : List (List Bool)) (k : ℕ) (acc : List Bool) :
    (skipAcc stks k acc).reverse ++ encodeBank (popStk (dropStks stks k) 0).2 =
      acc.reverse ++ encodeBank (popStk stks k).2 := by
  induction k generalizing stks acc with
  | zero => simp [skipAcc, dropStks]
  | succ k ih =>
    cases stks with
    | nil =>
      simp only [skipAcc, dropStks]
      have h := ih [] (false :: acc)
      rw [dropStks_nil] at h
      rw [h]
      simp [encodeBank, popStk, delimit, z7]
    | cons s ss =>
      simp only [skipAcc, dropStks]
      rw [ih ss ((delimit s).reverse ++ acc)]
      simp [encodeBank, popStk, xf, z7]

lemma skipAcc_len_bound (stks : List (List Bool)) (k : ℕ) (acc : List Bool) :
    (skipAcc stks k acc).length + (encodeBank (dropStks stks k)).length ≤
      acc.length + (encodeBank stks).length + k := by
  induction k generalizing stks acc with
  | zero => simp [skipAcc, dropStks]
  | succ k ih =>
    cases stks with
    | nil =>
      have h := ih [] (false :: acc)
      simp only [encodeBank, x8, x9, zh,
        z4, skipAcc, dropStks, dropStks_nil] at h ⊢
      omega
    | cons s ss =>
      have h := ih ss ((delimit s).reverse ++ acc)
      simp only [encodeBank, x3, x4, zf,
        zj, skipAcc, dropStks] at h ⊢
      omega

lemma encodeBank_push_len (stks : List (List Bool)) (k : ℕ) (b : Bool) :
    (encodeBank (pushStk stks k b)).length ≤ (encodeBank stks).length + k + 3 := by
  induction k generalizing stks with
  | zero =>
    cases stks with
    | nil => simp [encodeBank, pushStk, delimit]
    | cons s ss =>
      simp [encodeBank, pushStk, delimit, zf]
  | succ k ih =>
    cases stks with
    | nil =>
      have h := ih []
      simp only [encodeBank, x8, x9, zh] at h
      simp only [encodeBank, pushStk, x3, x4, zf,
        delimit, z4, zh]
      omega
    | cons s ss =>
      have h := ih ss
      simp only [encodeBank, pushStk, x3, x4, zf] at h ⊢
      omega

lemma encodeBank_pop_len (stks : List (List Bool)) (k : ℕ) :
    (encodeBank (popStk stks k).2).length ≤ (encodeBank stks).length + k := by
  induction k generalizing stks with
  | zero =>
    cases stks with
    | nil => simp [popStk]
    | cons s ss =>
      cases s with
      | nil => simp [popStk]
      | cons b s' =>
        simp [encodeBank, popStk, delimit, zf]; omega
  | succ k ih =>
    cases stks with
    | nil =>
      have h := ih []
      simp only [encodeBank, x8, x9, zh] at h
      simp only [encodeBank, popStk, x3, x4, zf,
        delimit, z4, zh]
      omega
    | cons s ss =>
      have h := ih ss
      simp only [encodeBank, popStk, x3, x4, zf] at h ⊢
      omega

/- ### 3. Step-reachability and BitstringEncoding Helpers -/

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.refl {σ : Type} (f : σ → Option σ) (a : σ) : RIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [xi, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl
lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_list_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma length_bitEncode_list (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [bitEncode_list_cons]; simp only [z4, ih]; omega

lemma bitEncode_pair (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

lemma length_bitEncode_pair (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  rw [bitEncode_pair, zf, length_delimit, length_bitEncode_list,
    length_bitEncode_list]
  omega

lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

lemma delimit_append (xs ys : List Bool) :
    delimit (xs ++ ys) = xs.flatMap (fun b => [true, b]) ++ delimit ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [delimit, ih]

lemma delimit_bitEncode_y_step (b : Bool) (ys : List Bool) :
    ([true, true, true, b, true, false] ++ delimit (bitEncode ys)) =
      delimit (bitEncode (b :: ys)) := by
  rfl

lemma delimit_bitEncode_pair_step (b : Bool) (xs : List Bool) (tail : List Bool) :
    [true, true, true, true, true, true, true, b, true, true, true, false] ++
      ((delimit (bitEncode xs)).flatMap (fun c => [true, c]) ++ tail) =
      (delimit (bitEncode (b :: xs))).flatMap (fun c => [true, c]) ++ tail := by
  rw [delimit_bitEncode_cons]
  simp [q9]

/- ### 4. The Universal Evaluator FinTM2 `uTM` -/

section UTM

private abbrev uσ := Bool × Bool × Option Bool
private def uInitVar : uσ := (false, false, none)

private def mkUStk (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) : Fin 10 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7
  | 8 => s8
  | 9 => s9

private lemma upd_u0 (s0 s0' s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 0 s0' =
      mkUStk s0' s1 s2 s3 s4 s5 s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u1 (s0 s1 s1' s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 1 s1' =
      mkUStk s0 s1' s2 s3 s4 s5 s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u2 (s0 s1 s2 s2' s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 2 s2' =
      mkUStk s0 s1 s2' s3 s4 s5 s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u3 (s0 s1 s2 s3 s3' s4 s5 s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 3 s3' =
      mkUStk s0 s1 s2 s3' s4 s5 s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u4 (s0 s1 s2 s3 s4 s4' s5 s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 4 s4' =
      mkUStk s0 s1 s2 s3 s4' s5 s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u5 (s0 s1 s2 s3 s4 s5 s5' s6 s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 5 s5' =
      mkUStk s0 s1 s2 s3 s4 s5' s6 s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u6 (s0 s1 s2 s3 s4 s5 s6 s6' s7 s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 6 s6' =
      mkUStk s0 s1 s2 s3 s4 s5 s6' s7 s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u7 (s0 s1 s2 s3 s4 s5 s6 s7 s7' s8 s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 7 s7' =
      mkUStk s0 s1 s2 s3 s4 s5 s6 s7' s8 s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s8' s9 : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 8 s8' =
      mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8' s9 := by
  funext i; fin_cases i <;> rfl

private lemma upd_u9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s9' : List Bool) :
    z9 (mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) 9 s9' =
      mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9' := by
  funext i; fin_cases i <;> rfl

private def pushBitsU {Λ : Type} (stk : Fin 10) :
    List Bool → TM2.Stmt (fun _ : Fin 10 => Bool) Λ uσ →
      TM2.Stmt (fun _ : Fin 10 => Bool) Λ uσ
  | [], q => q
  | b :: bs, q => pushBitsU stk bs (.push stk (fun _ => b) q)

private lemma stepAux_pushBitsU {Λ : Type} (stk : Fin 10) (bs : List Bool)
    (q : TM2.Stmt (fun _ : Fin 10 => Bool) Λ uσ)
    (v : uσ) (S : Fin 10 → List Bool) :
    TM2.stepAux (pushBitsU stk bs q) v S =
      TM2.stepAux q v (z9 S stk (bs ++ S stk)) := by
  induction bs generalizing q with
  | nil => simp [pushBitsU]
  | cons b bs ih =>
    rw [pushBitsU, ih]
    simp only [TM2.stepAux, x5, zv, zc]

end UTM

section UTMProg

private abbrev ul0 : Fin 41 := ⟨0, by decide⟩
private abbrev ul1 : Fin 41 := ⟨1, by decide⟩
private abbrev ul2 : Fin 41 := ⟨2, by decide⟩
private abbrev ul3 : Fin 41 := ⟨3, by decide⟩
private abbrev ul4 : Fin 41 := ⟨4, by decide⟩
private abbrev ul5 : Fin 41 := ⟨5, by decide⟩
private abbrev ul6 : Fin 41 := ⟨6, by decide⟩
private abbrev ul7 : Fin 41 := ⟨7, by decide⟩
private abbrev ul8 : Fin 41 := ⟨8, by decide⟩
private abbrev ul9 : Fin 41 := ⟨9, by decide⟩
private abbrev ul10 : Fin 41 := ⟨10, by decide⟩
private abbrev ul11 : Fin 41 := ⟨11, by decide⟩
private abbrev ul12 : Fin 41 := ⟨12, by decide⟩
private abbrev ul13 : Fin 41 := ⟨13, by decide⟩
private abbrev ul14 : Fin 41 := ⟨14, by decide⟩
private abbrev ul15 : Fin 41 := ⟨15, by decide⟩
private abbrev ul16 : Fin 41 := ⟨16, by decide⟩
private abbrev ul17 : Fin 41 := ⟨17, by decide⟩
private abbrev ul18 : Fin 41 := ⟨18, by decide⟩
private abbrev ul19 : Fin 41 := ⟨19, by decide⟩
private abbrev ul20 : Fin 41 := ⟨20, by decide⟩
private abbrev ul21 : Fin 41 := ⟨21, by decide⟩
private abbrev ul22 : Fin 41 := ⟨22, by decide⟩
private abbrev ul23 : Fin 41 := ⟨23, by decide⟩
private abbrev ul24 : Fin 41 := ⟨24, by decide⟩
private abbrev ul25 : Fin 41 := ⟨25, by decide⟩
private abbrev ul26 : Fin 41 := ⟨26, by decide⟩
private abbrev ul27 : Fin 41 := ⟨27, by decide⟩
private abbrev ul28 : Fin 41 := ⟨28, by decide⟩
private abbrev ul29 : Fin 41 := ⟨29, by decide⟩
private abbrev ul30 : Fin 41 := ⟨30, by decide⟩
private abbrev ul31 : Fin 41 := ⟨31, by decide⟩
private abbrev ul32 : Fin 41 := ⟨32, by decide⟩ -- read output bit from s5
private abbrev ul33 : Fin 41 := ⟨33, by decide⟩ -- drainAll s0..s9, push v.2.1 to s0, halt
private abbrev ul34 : Fin 41 := ⟨34, by decide⟩ -- skipBank
private abbrev ul35 : Fin 41 := ⟨35, by decide⟩ -- skip inner block of s5 -> s6
private abbrev ul36 : Fin 41 := ⟨36, by decide⟩ -- restoreBank s6 -> s5 -> ul16
private abbrev ul37 : Fin 41 := ⟨37, by decide⟩ -- move s2 -> s7, drain s3, s9 -> ul36
private abbrev ul38 : Fin 41 := ⟨38, by decide⟩ -- move s3 -> s7, drain s2, s9 -> ul36
private abbrev ul39 : Fin 41 := ⟨39, by decide⟩ -- move s9 -> s7, drain s2, s3 -> ul36
private abbrev ul40 : Fin 41 := ⟨40, by decide⟩ -- abort -> ul33 with false

private def uProg : Fin 41 → TM2.Stmt (fun _ : Fin 10 => Bool) (Fin 41) uσ
  -- ul0: unpack delimit (bitEncode z) from s0 -> s6 (z.reverse)
  | ⟨0, _⟩ =>
    .pop 0 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 0 (fun _ _ => uInitVar)
            (.pop 0 (fun _ _ => uInitVar)
              (.pop 0 (fun _ o => (false, false, o))
                (.push 6 (fun v => v.2.2.getD false)
                  (.pop 0 (fun _ _ => uInitVar)
                    (.pop 0 (fun _ _ => uInitVar)
                      (.goto (fun _ => ul0))))))))
          (.load (fun _ => uInitVar) (.goto (fun _ => ul1))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul1: rev s6 -> s2 (z)
  | ⟨1, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 2 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul1))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul2))))
  -- ul2: unpack bitEncode y from s0 -> s6 (y.reverse)
  | ⟨2, _⟩ =>
    .pop 0 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.pop 0 (fun _ o => (false, false, o))
          (.push 6 (fun v => v.2.2.getD false)
            (.pop 0 (fun _ _ => uInitVar)
              (.goto (fun _ => ul2)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul3))))
  -- ul3: rev s6 -> s9 (y)
  | ⟨3, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 9 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul3))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul4))))
  -- ul4: undelimit z on s2 -> s6 (progBits.reverse)
  | ⟨4, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 2 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.push 6 (fun v => v.2.2.getD false)
                (.load (fun _ => uInitVar) (.goto (fun _ => ul4))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40)))))
          (.load (fun _ => uInitVar) (.goto (fun _ => ul5))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul5: rev s6 -> s1 (progBits)
  | ⟨5, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 1 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul5))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul6))))
  -- ul6: undelimit r1 on s2 -> s6 (x.reverse)
  | ⟨6, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 2 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.push 6 (fun v => v.2.2.getD false)
                (.load (fun _ => uInitVar) (.goto (fun _ => ul6))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40)))))
          (.load (fun _ => uInitVar) (.goto (fun _ => ul7))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul7: rev s6 -> s8 (x)
  | ⟨7, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 8 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul7))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul8))))
  -- ul8: undelimit r2 on s2 -> s6 (mStr.reverse)
  | ⟨8, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 2 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.push 6 (fun v => v.2.2.getD false)
                (.load (fun _ => uInitVar) (.goto (fun _ => ul8))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40)))))
          (.load (fun _ => uInitVar) (.goto (fun _ => ul9))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul9: move s2 (tStr) -> s4
  | ⟨9, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 4 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul9))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul10))))
  -- ul10: move s6 (mStr.reverse) -> s3
  | ⟨10, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 3 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul10))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul11))))
  -- ul11: move s8 (x) -> s2 (x.reverse)
  | ⟨11, _⟩ =>
    .pop 8 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 2 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul11))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul12))))
  -- ul12: compare s9 (y) vs s3 (mStr), copy s9 -> s6 (y.reverse)
  | ⟨12, _⟩ =>
    .pop 9 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 6 (fun v => v.2.2.getD false)
          (.pop 3 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.load (fun _ => uInitVar) (.goto (fun _ => ul12)))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul13))))
  -- ul13: drain s3, then push false onto s5
  | ⟨13, _⟩ =>
    .pop 3 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun _ => uInitVar) (.goto (fun _ => ul13)))
        (.push 5 (fun _ => false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul14)))))
  -- ul14: pop s6 (y.reverse), push [true, true, true, b, true, false] onto s5
  | ⟨14, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (pushBitsU 5 [true, true, true, true, true, false]
            (.load (fun _ => uInitVar) (.goto (fun _ => ul14))))
          (pushBitsU 5 [true, true, true, false, true, false]
            (.load (fun _ => uInitVar) (.goto (fun _ => ul14)))))
        (pushBitsU 5 [true, false]
          (.load (fun _ => uInitVar) (.goto (fun _ => ul15)))))
  -- ul15: pop s2 (x.reverse), push [true, true, true, true, true, true, true, b, true, true, true, false] onto s5
  | ⟨15, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (pushBitsU 5 [true, true, true, true, true, true, true, true, true, true, true, false]
            (.load (fun _ => uInitVar) (.goto (fun _ => ul15))))
          (pushBitsU 5 [true, true, true, true, true, true, true, false, true, true, true, false]
            (.load (fun _ => uInitVar) (.goto (fun _ => ul15)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul16))))
  -- ul16: rawRun step: pop fuel s4
  | ⟨16, _⟩ =>
    .pop 4 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun _ => uInitVar) (.goto (fun _ => ul17)))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul17: fetchBlock outer loop
  | ⟨17, _⟩ =>
    .peek 1 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.pop 7 (fun _ o => (false, false, o))
          (.branch (fun v => v.2.2.isSome)
            (.load (fun _ => uInitVar) (.goto (fun _ => ul19)))
            (.load (fun _ => uInitVar) (.goto (fun _ => ul18)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul32))))
  -- ul18: read block undelimit from s1 into s6 and s8
  | ⟨18, _⟩ =>
    .pop 1 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 6 (fun _ => true)
            (.pop 1 (fun _ o => (false, false, o))
              (.branch (fun v => v.2.2.isSome)
                (.push 6 (fun v => v.2.2.getD false)
                  (.push 8 (fun v => v.2.2.getD false)
                    (.load (fun _ => uInitVar) (.goto (fun _ => ul18)))))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
          (.push 6 (fun _ => false)
            (.load (fun _ => uInitVar) (.goto (fun _ => ul20)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul19: skip block undelimit from s1 into s6
  | ⟨19, _⟩ =>
    .pop 1 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 6 (fun _ => true)
            (.pop 1 (fun _ o => (false, false, o))
              (.branch (fun v => v.2.2.isSome)
                (.push 6 (fun v => v.2.2.getD false)
                  (.load (fun _ => uInitVar) (.goto (fun _ => ul19))))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
          (.push 6 (fun _ => false)
            (.load (fun _ => uInitVar) (.goto (fun _ => ul17)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul20: restore s6 -> s1
  | ⟨20, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 1 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul20))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul21))))
  -- ul21: rev s8 -> s0 (blk)
  | ⟨21, _⟩ =>
    .pop 8 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 0 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul21))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul22))))
  -- ul22: decodeInstr blk on s0
  | ⟨22, _⟩ =>
    .pop 0 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 0 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.branch (fun v => v.2.2.getD false)
                (.load (fun _ => (true, false, none)) (.goto (fun _ => ul27)))
                (.pop 0 (fun _ o => (false, false, o))
                  (.branch (fun v => v.2.2.isSome)
                    (.load (fun v => (false, v.2.2.getD false, none)) (.goto (fun _ => ul25)))
                    (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40)))))
          (.pop 0 (fun _ o => (false, false, o))
            (.branch (fun v => v.2.2.isSome)
              (.branch (fun v => v.2.2.getD false)
                (.load (fun _ => uInitVar) (.goto (fun _ => ul23)))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul32))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul23: read unary next from s0 -> s7 (for jump)
  | ⟨23, _⟩ =>
    .pop 0 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 7 (fun _ => true)
            (.load (fun _ => uInitVar) (.goto (fun _ => ul23))))
          (.load (fun _ => uInitVar) (.goto (fun _ => ul24))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul24: drain s0 -> ul16
  | ⟨24, _⟩ =>
    .pop 0 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun _ => uInitVar) (.goto (fun _ => ul24)))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul16))))
  -- ul25: read unary k from s0 -> s8 (for push, preserve v.1=false, v.2.1=pushBit)
  | ⟨25, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 8 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul25))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul26))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul26: read unary next from s0 -> s7 (for push)
  | ⟨26, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 7 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul26))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul31))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul27: read unary k from s0 -> s8 (for pop, v.1=true)
  | ⟨27, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 8 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul27))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul28))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul28: read unary onE from s0 -> s2
  | ⟨28, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 2 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul28))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul29))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul29: read unary onF from s0 -> s3
  | ⟨29, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 3 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul29))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul30))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul30: read unary onT from s0 -> s9
  | ⟨30, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 9 (fun _ => true)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul30))))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul31))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul31: drain s0 (preserving v.1, v.2.1) -> ul34
  | ⟨31, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul31)))
        (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul34))))
  -- ul32: read output bit from s5 -> ul33
  | ⟨32, _⟩ =>
    .pop 5 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.pop 5 (fun _ o => (false, false, o))
            (.load (fun v => (false, v.2.2.getD false, none)) (.goto (fun _ => ul33))))
          (.load (fun _ => (false, false, none)) (.goto (fun _ => ul33))))
        (.load (fun _ => (false, false, none)) (.goto (fun _ => ul33))))
  -- ul33: drain s0..s9, then push v.2.1 onto s0 and halt
  | ⟨33, _⟩ =>
    .pop 0 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
        (.pop 1 (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
            (.pop 2 (fun v o => (v.1, v.2.1, o))
              (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                (.pop 3 (fun v o => (v.1, v.2.1, o))
                  (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                    (.pop 4 (fun v o => (v.1, v.2.1, o))
                      (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                        (.pop 5 (fun v o => (v.1, v.2.1, o))
                          (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                            (.pop 6 (fun v o => (v.1, v.2.1, o))
                              (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                                (.pop 7 (fun v o => (v.1, v.2.1, o))
                                  (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                                    (.pop 8 (fun v o => (v.1, v.2.1, o))
                                      (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                                        (.pop 9 (fun v o => (v.1, v.2.1, o))
                                          (.branch (fun v => v.2.2.isSome) (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul33)))
                                            (.push 0 (fun v => v.2.1) (.load (fun _ => uInitVar) .halt)))))))))))))))))))))
  -- ul34: skipBank (s8 counter, s5 bank, s6 acc)
  | ⟨34, _⟩ =>
    .pop 8 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.pop 5 (fun v o => (v.1, v.2.1, o))
          (.branch (fun v => v.2.2.isSome)
            (.branch (fun v => v.2.2.getD false)
              (.push 6 (fun _ => true)
                (.pop 5 (fun v o => (v.1, v.2.1, o))
                  (.branch (fun v => v.2.2.isSome)
                    (.push 6 (fun v => v.2.2.getD false)
                      (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul35))))
                    (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
              (.push 6 (fun _ => false)
                (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul34)))))
            (.push 6 (fun _ => false)
              (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul34))))))
        (.branch (fun v => v.1)
          -- pop
          (.pop 5 (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.branch (fun v => v.2.2.getD false)
                (.pop 5 (fun v o => (v.1, v.2.1, o))
                  (.branch (fun v => v.2.2.isSome)
                    (.branch (fun v => v.2.2.getD false)
                      (.load (fun _ => uInitVar) (.goto (fun _ => ul39)))
                      (.load (fun _ => uInitVar) (.goto (fun _ => ul38))))
                    (.load (fun _ => uInitVar) (.goto (fun _ => ul40)))))
                (.push 5 (fun _ => false)
                  (.load (fun _ => uInitVar) (.goto (fun _ => ul37)))))
              (.load (fun _ => uInitVar) (.goto (fun _ => ul37)))))
          -- push
          (.peek 5 (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push 5 (fun v => v.2.1)
                (.push 5 (fun _ => true)
                  (.load (fun _ => uInitVar) (.goto (fun _ => ul36)))))
              (.push 5 (fun _ => false)
                (.push 5 (fun v => v.2.1)
                  (.push 5 (fun _ => true)
                    (.load (fun _ => uInitVar) (.goto (fun _ => ul36))))))))))
  -- ul35: skip inner block of s5 -> s6
  | ⟨35, _⟩ =>
    .pop 5 (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.branch (fun v => v.2.2.getD false)
          (.push 6 (fun _ => true)
            (.pop 5 (fun v o => (v.1, v.2.1, o))
              (.branch (fun v => v.2.2.isSome)
                (.push 6 (fun v => v.2.2.getD false)
                  (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul35))))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))))
          (.push 6 (fun _ => false)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => ul34)))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul40))))
  -- ul36: restoreBank s6 -> s5 -> ul16
  | ⟨36, _⟩ =>
    .pop 6 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 5 (fun v => v.2.2.getD false)
          (.load (fun _ => uInitVar) (.goto (fun _ => ul36))))
        (.load (fun _ => uInitVar) (.goto (fun _ => ul16))))
  -- ul37: move s2 -> s7, drain s3, s9 -> ul36
  | ⟨37, _⟩ =>
    .pop 2 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 7 (fun v => v.2.2.getD false) (.load (fun _ => uInitVar) (.goto (fun _ => ul37))))
        (.pop 3 (fun _ o => (false, false, o))
          (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul37)))
            (.pop 9 (fun _ o => (false, false, o))
              (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul37)))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul36))))))))
  -- ul38: move s3 -> s7, drain s2, s9 -> ul36
  | ⟨38, _⟩ =>
    .pop 3 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 7 (fun v => v.2.2.getD false) (.load (fun _ => uInitVar) (.goto (fun _ => ul38))))
        (.pop 2 (fun _ o => (false, false, o))
          (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul38)))
            (.pop 9 (fun _ o => (false, false, o))
              (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul38)))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul36))))))))
  -- ul39: move s9 -> s7, drain s2, s3 -> ul36
  | ⟨39, _⟩ =>
    .pop 9 (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push 7 (fun v => v.2.2.getD false) (.load (fun _ => uInitVar) (.goto (fun _ => ul39))))
        (.pop 2 (fun _ o => (false, false, o))
          (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul39)))
            (.pop 3 (fun _ o => (false, false, o))
              (.branch (fun v => v.2.2.isSome) (.load (fun _ => uInitVar) (.goto (fun _ => ul39)))
                (.load (fun _ => uInitVar) (.goto (fun _ => ul36))))))))
  -- ul40: abort
  | ⟨40, _⟩ =>
    .load (fun _ => (false, false, none)) (.goto (fun _ => ul33))
  | ⟨_ + 41, h⟩ => absurd h (by omega)

private def uTM : FinTM2 where
  K := Fin 10
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 41
  ΛFin := inferInstance
  main := ul0
  σ := uσ
  σFin := inferInstance
  initialState := uInitVar
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := uProg

private def uCfg (l : Option (Fin 41)) (v : uσ)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) : uTM.Cfg :=
  ⟨l, v, mkUStk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9⟩

end UTMProg

section UTMLemmas

private lemma eq_delimit_append_of_undelimit :
    ∀ (l a b : List Bool), undelimit l = some (a, b) → l = delimit a ++ b
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, a, b, h => by
    simp only [undelimit, q8, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | [true], _, _, h => by simp [undelimit] at h
  | true :: c :: rest, a, b, h => by
    simp only [undelimit, xb] at h
    rcases h with ⟨⟨a', b'⟩, h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rw [eq_delimit_append_of_undelimit rest a' b' h1]
    rfl

private lemma u_drainAll (outB : Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul33) (false, outB, none) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9)
      (some (haltList uTM [outB]))
      (s0.length + s1.length + s2.length + s3.length + s4.length +
        s5.length + s6.length + s7.length + s8.length + s9.length + 1) := by
  generalize hn : s0.length + s1.length + s2.length + s3.length + s4.length +
    s5.length + s6.length + s7.length + s8.length + s9.length = n
  induction n generalizing s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 with
  | zero =>
    have h0 : s0 = [] := zu (by omega)
    have h1 : s1 = [] := zu (by omega)
    have h2 : s2 = [] := zu (by omega)
    have h3 : s3 = [] := zu (by omega)
    have h4 : s4 = [] := zu (by omega)
    have h5 : s5 = [] := zu (by omega)
    have h6 : s6 = [] := zu (by omega)
    have h7 : s7 = [] := zu (by omega)
    have h8 : s8 = [] := zu (by omega)
    have h9 : s9 = [] := zu (by omega)
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
    simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5,
      upd_u6, upd_u7, upd_u8, upd_u9]
    have hstk : mkUStk [outB] [] [] [] [] [] [] [] [] [] = (haltList uTM [outB]).stk := by
      funext i; fin_cases i <;> rfl
    exact congrArg (Option.some ∘ TM2.Cfg.mk none uInitVar) hstk
  | succ n ih =>
    cases s0 with
    | cons c0 s0' =>
      have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
          (c0 :: s0') s1 s2 s3 s4 s5 s6 s7 s8 s9) =
          some (uCfg (some ul33) (false, outB, none) s0' s1 s2 s3 s4 s5 s6 s7 s8 s9) := by
        change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
        simp only [uProg, ul33, TM2.stepAux, mkUStk, z2, z3,
          z1, cond_true, upd_u0]; rfl
      exact ((RIn.single hstep).trans (ih s0' s1 s2 s3 s4 s5 s6 s7 s8 s9
        (by simp [z4] at hn ⊢; omega))).mono (by omega)
    | nil => cases s1 with
      | cons c1 s1' =>
        have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
            [] (c1 :: s1') s2 s3 s4 s5 s6 s7 s8 s9) =
            some (uCfg (some ul33) (false, outB, none) [] s1' s2 s3 s4 s5 s6 s7 s8 s9) := by
          change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
          simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, cond_false, cond_true, upd_u0, upd_u1]; rfl
        exact ((RIn.single hstep).trans (ih [] s1' s2 s3 s4 s5 s6 s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
      | nil => cases s2 with
        | cons c2 s2' =>
          have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
              [] [] (c2 :: s2') s3 s4 s5 s6 s7 s8 s9) =
              some (uCfg (some ul33) (false, outB, none) [] [] s2' s3 s4 s5 s6 s7 s8 s9) := by
            change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
            simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
              z6, z3, z1, cond_false, cond_true,
              upd_u0, upd_u1, upd_u2]; rfl
          exact ((RIn.single hstep).trans (ih [] [] s2' s3 s4 s5 s6 s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
        | nil => cases s3 with
          | cons c3 s3' =>
            have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                [] [] [] (c3 :: s3') s4 s5 s6 s7 s8 s9) =
                some (uCfg (some ul33) (false, outB, none) [] [] [] s3' s4 s5 s6 s7 s8 s9) := by
              change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
              simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                z6, z3, z1, cond_false, cond_true,
                upd_u0, upd_u1, upd_u2, upd_u3]; rfl
            exact ((RIn.single hstep).trans (ih [] [] [] s3' s4 s5 s6 s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
          | nil => cases s4 with
            | cons c4 s4' =>
              have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                  [] [] [] [] (c4 :: s4') s5 s6 s7 s8 s9) =
                  some (uCfg (some ul33) (false, outB, none) [] [] [] [] s4' s5 s6 s7 s8 s9) := by
                change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                  z6, z3, z1, cond_false, cond_true,
                  upd_u0, upd_u1, upd_u2, upd_u3, upd_u4]; rfl
              exact ((RIn.single hstep).trans (ih [] [] [] [] s4' s5 s6 s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
            | nil => cases s5 with
              | cons c5 s5' =>
                have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                    [] [] [] [] [] (c5 :: s5') s6 s7 s8 s9) =
                    some (uCfg (some ul33) (false, outB, none) [] [] [] [] [] s5' s6 s7 s8 s9) := by
                  change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                  simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                    z6, z3, z1, cond_false, cond_true,
                    upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5]; rfl
                exact ((RIn.single hstep).trans (ih [] [] [] [] [] s5' s6 s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
              | nil => cases s6 with
                | cons c6 s6' =>
                  have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                      [] [] [] [] [] [] (c6 :: s6') s7 s8 s9) =
                      some (uCfg (some ul33) (false, outB, none) [] [] [] [] [] [] s6' s7 s8 s9) := by
                    change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                    simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                      z6, z3, z1, cond_false, cond_true,
                      upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5, upd_u6]; rfl
                  exact ((RIn.single hstep).trans (ih [] [] [] [] [] [] s6' s7 s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
                | nil => cases s7 with
                  | cons c7 s7' =>
                    have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                        [] [] [] [] [] [] [] (c7 :: s7') s8 s9) =
                        some (uCfg (some ul33) (false, outB, none) [] [] [] [] [] [] [] s7' s8 s9) := by
                      change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                      simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                        z6, z3, z1, cond_false, cond_true,
                        upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5, upd_u6, upd_u7]; rfl
                    exact ((RIn.single hstep).trans (ih [] [] [] [] [] [] [] s7' s8 s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
                  | nil => cases s8 with
                    | cons c8 s8' =>
                      have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                          [] [] [] [] [] [] [] [] (c8 :: s8') s9) =
                          some (uCfg (some ul33) (false, outB, none) [] [] [] [] [] [] [] [] s8' s9) := by
                        change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                        simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                          z6, z3, z1, cond_false, cond_true,
                          upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5, upd_u6, upd_u7, upd_u8]; rfl
                      exact ((RIn.single hstep).trans (ih [] [] [] [] [] [] [] [] s8' s9 (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
                    | nil => cases s9 with
                      | cons c9 s9' =>
                        have hstep : uTM.step (uCfg (some ul33) (false, outB, none)
                            [] [] [] [] [] [] [] [] [] (c9 :: s9')) =
                            some (uCfg (some ul33) (false, outB, none) [] [] [] [] [] [] [] [] [] s9') := by
                          change some (TM2.stepAux (uProg ul33) (false, outB, none) _) = _
                          simp only [uProg, ul33, TM2.stepAux, mkUStk, z5, z2,
                            z6, z3, z1, cond_false, cond_true,
                            upd_u0, upd_u1, upd_u2, upd_u3, upd_u4, upd_u5, upd_u6, upd_u7, upd_u8,
                            upd_u9]; rfl
                        exact ((RIn.single hstep).trans (ih [] [] [] [] [] [] [] [] [] s9' (by simp [zh, z4] at hn ⊢; omega))).mono (by omega)
                      | nil =>
                        simp at hn

private lemma u_abort (v : uσ) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul40) v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9)
      (some (haltList uTM [false]))
      (s0.length + s1.length + s2.length + s3.length + s4.length +
        s5.length + s6.length + s7.length + s8.length + s9.length + 2) := by
  have h1 : uTM.step (uCfg (some ul40) v s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      some (uCfg (some ul33) (false, false, none) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) := rfl
  exact ((RIn.single h1).trans (u_drainAll false s0 s1 s2 s3 s4 s5 s6 s7 s8 s9)).mono (by omega)

private lemma u_readOut32 (s0 s1 s2 s3 s4 s6 s7 s8 s9 : List Bool) (stks : List (List Bool)) :
    RIn uTM.step (uCfg (some ul32) uInitVar s0 s1 s2 s3 s4 (encodeBank stks) s6 s7 s8 s9)
      (some (haltList uTM [(getStk stks 0).head?.getD false]))
      (s0.length + s1.length + s2.length + s3.length + s4.length +
        (encodeBank stks).length + s6.length + s7.length + s8.length + s9.length + 2) := by
  cases stks with
  | nil =>
    have h1 : uTM.step (uCfg (some ul32) uInitVar s0 s1 s2 s3 s4 [] s6 s7 s8 s9) =
        some (uCfg (some ul33) (false, false, none) s0 s1 s2 s3 s4 [] s6 s7 s8 s9) := by
      change some (TM2.stepAux (uProg ul32) uInitVar _) = _
      simp only [uProg, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u5]; rfl
    exact ((RIn.single h1).trans (u_drainAll false s0 s1 s2 s3 s4 [] s6 s7 s8 s9)).mono (by simp [encodeBank]; omega)
  | cons s ss =>
    cases s with
    | nil =>
      have h1 : uTM.step (uCfg (some ul32) uInitVar s0 s1 s2 s3 s4 (false :: encodeBank ss) s6 s7 s8 s9) =
          some (uCfg (some ul33) (false, false, none) s0 s1 s2 s3 s4 (encodeBank ss) s6 s7 s8 s9) := by
        change some (TM2.stepAux (uProg ul32) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, cond_false, upd_u5]; rfl
      refine ((RIn.single h1).trans (u_drainAll false s0 s1 s2 s3 s4 (encodeBank ss) s6 s7 s8 s9)).mono ?_
      simp [encodeBank, delimit]; omega
    | cons b s' =>
      have h1 : uTM.step (uCfg (some ul32) uInitVar s0 s1 s2 s3 s4
            (true :: b :: delimit s' ++ encodeBank ss) s6 s7 s8 s9) =
          some (uCfg (some ul33) (false, b, none) s0 s1 s2 s3 s4
            (delimit s' ++ encodeBank ss) s6 s7 s8 s9) := by
        change some (TM2.stepAux (uProg ul32) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk,
          z1, z8, upd_u5]; rfl
      have hbank : encodeBank ((b :: s') :: ss) = true :: b :: delimit s' ++ encodeBank ss := by
        simp [encodeBank, delimit]
      rw [hbank]
      refine ((RIn.single h1).trans
        (u_drainAll b s0 s1 s2 s3 s4 (delimit s' ++ encodeBank ss) s6 s7 s8 s9)).mono ?_
      simp [zf]; omega

/- ### Phase A Lemmas -/

private lemma u_ul0 (z rest0 acc6 : List Bool) :
    RIn uTM.step (uCfg (some ul0) uInitVar (delimit (bitEncode z) ++ rest0) [] [] [] [] [] acc6 [] [] [])
      (some (uCfg (some ul1) uInitVar rest0 [] [] [] [] [] (z.reverse ++ acc6) [] [] []))
      (z.length + 1) := by
  induction z generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul0) uInitVar _) = _
    simp only [uProg, ul0, bitEncode_list_nil, delimit, za, TM2.stepAux,
      mkUStk, z2, z3, z1, z8, cond_true, cond_false,
      upd_u0]
    rfl
  | cons b zs ih =>
    have h1 : uTM.step (uCfg (some ul0) uInitVar
          (delimit (bitEncode (b :: zs)) ++ rest0) [] [] [] [] [] acc6 [] [] []) =
        some (uCfg (some ul0) uInitVar
          (delimit (bitEncode zs) ++ rest0) [] [] [] [] [] (b :: acc6) [] [] []) := by
      change some (TM2.stepAux (uProg ul0) uInitVar _) = _
      rw [delimit_bitEncode_cons]
      simp only [uProg, ul0, zc, TM2.stepAux, mkUStk, z2,
        z3, z1, z8, cond_true, upd_u0, upd_u6]
      rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul1 (s0 s2 s6 : List Bool) :
    RIn uTM.step (uCfg (some ul1) uInitVar s0 [] s2 [] [] [] s6 [] [] [])
      (some (uCfg (some ul2) uInitVar s0 [] (s6.reverse ++ s2) [] [] [] [] [] [] []))
      (s6.length + 1) := by
  induction s6 generalizing s2 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul1) uInitVar _) = _
    simp only [uProg, ul1, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul1) uInitVar s0 [] s2 [] [] [] (b :: xs) [] [] []) =
        some (uCfg (some ul1) uInitVar s0 [] (b :: s2) [] [] [] xs [] [] []) := by
      change some (TM2.stepAux (uProg ul1) uInitVar _) = _
      simp only [uProg, ul1, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u2]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s2))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul2 (y s2 acc6 : List Bool) :
    RIn uTM.step (uCfg (some ul2) uInitVar (bitEncode y) [] s2 [] [] [] acc6 [] [] [])
      (some (uCfg (some ul3) uInitVar [] [] s2 [] [] [] (y.reverse ++ acc6) [] [] []))
      (y.length + 1) := by
  induction y generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul2) uInitVar _) = _
    simp only [uProg, ul2, bitEncode_list_nil, TM2.stepAux, mkUStk, z5,
      z6, z1, cond_false, upd_u0]; rfl
  | cons b ys ih =>
    have h1 : uTM.step (uCfg (some ul2) uInitVar (bitEncode (b :: ys)) [] s2 [] [] [] acc6 [] [] []) =
        some (uCfg (some ul2) uInitVar (bitEncode ys) [] s2 [] [] [] (b :: acc6) [] [] []) := by
      change some (TM2.stepAux (uProg ul2) uInitVar _) = _
      simp only [uProg, ul2, bitEncode_list_cons, TM2.stepAux, mkUStk, z2,
        z3, z1, z8, cond_true, upd_u0, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul3 (s2 s6 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul3) uInitVar [] [] s2 [] [] [] s6 [] [] s9)
      (some (uCfg (some ul4) uInitVar [] [] s2 [] [] [] [] [] [] (s6.reverse ++ s9)))
      (s6.length + 1) := by
  induction s6 generalizing s9 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul3) uInitVar _) = _
    simp only [uProg, ul3, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul3) uInitVar [] [] s2 [] [] [] (b :: xs) [] [] s9) =
        some (uCfg (some ul3) uInitVar [] [] s2 [] [] [] xs [] [] (b :: s9)) := by
      change some (TM2.stepAux (uProg ul3) uInitVar _) = _
      simp only [uProg, ul3, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u9]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s9))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

/- ### Phase B Lemmas -/

private lemma u_ul4_some (blk rest acc6 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul4) uInitVar [] [] (delimit blk ++ rest) [] [] [] acc6 [] [] s9)
      (some (uCfg (some ul5) uInitVar [] [] rest [] [] [] (blk.reverse ++ acc6) [] [] s9))
      (blk.length + 1) := by
  induction blk generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul4) uInitVar _) = _
    simp only [uProg, ul4, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false, upd_u2]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul4) uInitVar [] [] (delimit (b :: bs) ++ rest) [] [] [] acc6 [] [] s9) =
        some (uCfg (some ul4) uInitVar [] [] (delimit bs ++ rest) [] [] [] (b :: acc6) [] [] s9) := by
      change some (TM2.stepAux (uProg ul4) uInitVar _) = _
      simp only [uProg, ul4, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u2, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul4_none (s2 acc6 s9 : List Bool) (h : undelimit s2 = none) :
    RIn uTM.step (uCfg (some ul4) uInitVar [] [] s2 [] [] [] acc6 [] [] s9)
      (some (haltList uTM [false]))
      (2 * s2.length + acc6.length + s9.length + 3) := by
  generalize hn : s2.length = n
  induction n using xh generalizing s2 acc6 with
  | h n ih =>
    cases s2 with
    | nil =>
      have h1 : uTM.step (uCfg (some ul4) uInitVar [] [] [] [] [] [] acc6 [] [] s9) =
          some (uCfg (some ul40) uInitVar [] [] [] [] [] [] acc6 [] [] s9) := by
        change some (TM2.stepAux (uProg ul4) uInitVar _) = _
        simp only [uProg, ul4, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u2]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] [] [] acc6 [] [] s9)).mono (by simp; omega)
    | cons hd tl =>
      cases hd with
      | false => simp [undelimit] at h
      | true =>
        cases tl with
        | nil =>
          have h1 : uTM.step (uCfg (some ul4) uInitVar [] [] [true] [] [] [] acc6 [] [] s9) =
              some (uCfg (some ul40) uInitVar [] [] [] [] [] [] acc6 [] [] s9) := by
            change some (TM2.stepAux (uProg ul4) uInitVar _) = _
            simp only [uProg, ul4, TM2.stepAux, mkUStk, z2, z5,
              z3, z6, z1, z8, cond_true, cond_false, upd_u2]; rfl
          exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] [] [] acc6 [] [] s9)).mono (by simp; omega)
        | cons b tl' =>
          have hnone : undelimit tl' = none := by
            simp only [undelimit, zp] at h; exact h
          have h1 : uTM.step (uCfg (some ul4) uInitVar [] [] (true :: b :: tl') [] [] [] acc6 [] [] s9) =
              some (uCfg (some ul4) uInitVar [] [] tl' [] [] [] (b :: acc6) [] [] s9) := by
            change some (TM2.stepAux (uProg ul4) uInitVar _) = _
            simp only [uProg, ul4, TM2.stepAux, mkUStk, z2, z3,
              z1, z8, cond_true, upd_u2, upd_u6]; rfl
          have htr := (RIn.single h1).trans (ih tl'.length (by subst hn; simp) tl' (b :: acc6) hnone rfl)
          refine htr.mono ?_
          have hlen1 : (b :: acc6).length = acc6.length + 1 := rfl
          have hlen2 : (true :: b :: tl').length = tl'.length + 2 := rfl
          omega

private lemma u_ul5 (s1 s2 s6 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul5) uInitVar [] s1 s2 [] [] [] s6 [] [] s9)
      (some (uCfg (some ul6) uInitVar [] (s6.reverse ++ s1) s2 [] [] [] [] [] [] s9))
      (s6.length + 1) := by
  induction s6 generalizing s1 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul5) uInitVar _) = _
    simp only [uProg, ul5, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul5) uInitVar [] s1 s2 [] [] [] (b :: xs) [] [] s9) =
        some (uCfg (some ul5) uInitVar [] (b :: s1) s2 [] [] [] xs [] [] s9) := by
      change some (TM2.stepAux (uProg ul5) uInitVar _) = _
      simp only [uProg, ul5, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u1]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s1))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul6_some (s1 blk rest acc6 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul6) uInitVar [] s1 (delimit blk ++ rest) [] [] [] acc6 [] [] s9)
      (some (uCfg (some ul7) uInitVar [] s1 rest [] [] [] (blk.reverse ++ acc6) [] [] s9))
      (blk.length + 1) := by
  induction blk generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul6) uInitVar _) = _
    simp only [uProg, ul6, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false, upd_u2]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul6) uInitVar [] s1 (delimit (b :: bs) ++ rest) [] [] [] acc6 [] [] s9) =
        some (uCfg (some ul6) uInitVar [] s1 (delimit bs ++ rest) [] [] [] (b :: acc6) [] [] s9) := by
      change some (TM2.stepAux (uProg ul6) uInitVar _) = _
      simp only [uProg, ul6, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u2, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul6_none (s1 s2 acc6 s9 : List Bool) (h : undelimit s2 = none) :
    RIn uTM.step (uCfg (some ul6) uInitVar [] s1 s2 [] [] [] acc6 [] [] s9)
      (some (haltList uTM [false]))
      (s1.length + 2 * s2.length + acc6.length + s9.length + 3) := by
  generalize hn : s2.length = n
  induction n using xh generalizing s2 acc6 with
  | h n ih =>
    cases s2 with
    | nil =>
      have h1 : uTM.step (uCfg (some ul6) uInitVar [] s1 [] [] [] [] acc6 [] [] s9) =
          some (uCfg (some ul40) uInitVar [] s1 [] [] [] [] acc6 [] [] s9) := by
        change some (TM2.stepAux (uProg ul6) uInitVar _) = _
        simp only [uProg, ul6, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u2]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] [] [] acc6 [] [] s9)).mono (by simp; omega)
    | cons hd tl =>
      cases hd with
      | false => simp [undelimit] at h
      | true =>
        cases tl with
        | nil =>
          have h1 : uTM.step (uCfg (some ul6) uInitVar [] s1 [true] [] [] [] acc6 [] [] s9) =
              some (uCfg (some ul40) uInitVar [] s1 [] [] [] [] acc6 [] [] s9) := by
            change some (TM2.stepAux (uProg ul6) uInitVar _) = _
            simp only [uProg, ul6, TM2.stepAux, mkUStk, z2, z5,
              z3, z6, z1, z8, cond_true, cond_false, upd_u2]; rfl
          exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] [] [] acc6 [] [] s9)).mono (by simp; omega)
        | cons b tl' =>
          have hnone : undelimit tl' = none := by
            simp only [undelimit, zp] at h; exact h
          have h1 : uTM.step (uCfg (some ul6) uInitVar [] s1 (true :: b :: tl') [] [] [] acc6 [] [] s9) =
              some (uCfg (some ul6) uInitVar [] s1 tl' [] [] [] (b :: acc6) [] [] s9) := by
            change some (TM2.stepAux (uProg ul6) uInitVar _) = _
            simp only [uProg, ul6, TM2.stepAux, mkUStk, z2, z3,
              z1, z8, cond_true, upd_u2, upd_u6]; rfl
          have htr := (RIn.single h1).trans (ih tl'.length (by subst hn; simp) tl' (b :: acc6) hnone rfl)
          refine htr.mono ?_
          have hlen1 : (b :: acc6).length = acc6.length + 1 := rfl
          have hlen2 : (true :: b :: tl').length = tl'.length + 2 := rfl
          omega

private lemma u_ul7 (s1 s2 s6 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul7) uInitVar [] s1 s2 [] [] [] s6 [] s8 s9)
      (some (uCfg (some ul8) uInitVar [] s1 s2 [] [] [] [] [] (s6.reverse ++ s8) s9))
      (s6.length + 1) := by
  induction s6 generalizing s8 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul7) uInitVar _) = _
    simp only [uProg, ul7, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul7) uInitVar [] s1 s2 [] [] [] (b :: xs) [] s8 s9) =
        some (uCfg (some ul7) uInitVar [] s1 s2 [] [] [] xs [] (b :: s8) s9) := by
      change some (TM2.stepAux (uProg ul7) uInitVar _) = _
      simp only [uProg, ul7, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u8]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s8))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul8_some (s1 blk rest acc6 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul8) uInitVar [] s1 (delimit blk ++ rest) [] [] [] acc6 [] s8 s9)
      (some (uCfg (some ul9) uInitVar [] s1 rest [] [] [] (blk.reverse ++ acc6) [] s8 s9))
      (blk.length + 1) := by
  induction blk generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul8) uInitVar _) = _
    simp only [uProg, ul8, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false, upd_u2]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul8) uInitVar [] s1 (delimit (b :: bs) ++ rest) [] [] [] acc6 [] s8 s9) =
        some (uCfg (some ul8) uInitVar [] s1 (delimit bs ++ rest) [] [] [] (b :: acc6) [] s8 s9) := by
      change some (TM2.stepAux (uProg ul8) uInitVar _) = _
      simp only [uProg, ul8, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u2, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: acc6))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul8_none (s1 s2 acc6 s8 s9 : List Bool) (h : undelimit s2 = none) :
    RIn uTM.step (uCfg (some ul8) uInitVar [] s1 s2 [] [] [] acc6 [] s8 s9)
      (some (haltList uTM [false]))
      (s1.length + 2 * s2.length + acc6.length + s8.length + s9.length + 3) := by
  generalize hn : s2.length = n
  induction n using xh generalizing s2 acc6 with
  | h n ih =>
    cases s2 with
    | nil =>
      have h1 : uTM.step (uCfg (some ul8) uInitVar [] s1 [] [] [] [] acc6 [] s8 s9) =
          some (uCfg (some ul40) uInitVar [] s1 [] [] [] [] acc6 [] s8 s9) := by
        change some (TM2.stepAux (uProg ul8) uInitVar _) = _
        simp only [uProg, ul8, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u2]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] [] [] acc6 [] s8 s9)).mono (by simp; omega)
    | cons hd tl =>
      cases hd with
      | false => simp [undelimit] at h
      | true =>
        cases tl with
        | nil =>
          have h1 : uTM.step (uCfg (some ul8) uInitVar [] s1 [true] [] [] [] acc6 [] s8 s9) =
              some (uCfg (some ul40) uInitVar [] s1 [] [] [] [] acc6 [] s8 s9) := by
            change some (TM2.stepAux (uProg ul8) uInitVar _) = _
            simp only [uProg, ul8, TM2.stepAux, mkUStk, z2, z5,
              z3, z6, z1, z8, cond_true, cond_false, upd_u2]; rfl
          exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] [] [] acc6 [] s8 s9)).mono (by simp; omega)
        | cons b tl' =>
          have hnone : undelimit tl' = none := by
            simp only [undelimit, zp] at h; exact h
          have h1 : uTM.step (uCfg (some ul8) uInitVar [] s1 (true :: b :: tl') [] [] [] acc6 [] s8 s9) =
              some (uCfg (some ul8) uInitVar [] s1 tl' [] [] [] (b :: acc6) [] s8 s9) := by
            change some (TM2.stepAux (uProg ul8) uInitVar _) = _
            simp only [uProg, ul8, TM2.stepAux, mkUStk, z2, z3,
              z1, z8, cond_true, upd_u2, upd_u6]; rfl
          have htr := (RIn.single h1).trans (ih tl'.length (by subst hn; simp) tl' (b :: acc6) hnone rfl)
          refine htr.mono ?_
          have hlen1 : (b :: acc6).length = acc6.length + 1 := rfl
          have hlen2 : (true :: b :: tl').length = tl'.length + 2 := rfl
          omega

private lemma u_ul9 (s1 s2 s4 s6 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul9) uInitVar [] s1 s2 [] s4 [] s6 [] s8 s9)
      (some (uCfg (some ul10) uInitVar [] s1 [] [] (s2.reverse ++ s4) [] s6 [] s8 s9))
      (s2.length + 1) := by
  induction s2 generalizing s4 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul9) uInitVar _) = _
    simp only [uProg, ul9, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u2]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul9) uInitVar [] s1 (b :: xs) [] s4 [] s6 [] s8 s9) =
        some (uCfg (some ul9) uInitVar [] s1 xs [] (b :: s4) [] s6 [] s8 s9) := by
      change some (TM2.stepAux (uProg ul9) uInitVar _) = _
      simp only [uProg, ul9, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u2, upd_u4]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s4))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul10 (s1 s3 s4 s6 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul10) uInitVar [] s1 [] s3 s4 [] s6 [] s8 s9)
      (some (uCfg (some ul11) uInitVar [] s1 [] (s6.reverse ++ s3) s4 [] [] [] s8 s9))
      (s6.length + 1) := by
  induction s6 generalizing s3 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul10) uInitVar _) = _
    simp only [uProg, ul10, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul10) uInitVar [] s1 [] s3 s4 [] (b :: xs) [] s8 s9) =
        some (uCfg (some ul10) uInitVar [] s1 [] (b :: s3) s4 [] xs [] s8 s9) := by
      change some (TM2.stepAux (uProg ul10) uInitVar _) = _
      simp only [uProg, ul10, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u3]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s3))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul11 (s1 s2 s3 s4 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul11) uInitVar [] s1 s2 s3 s4 [] [] [] s8 s9)
      (some (uCfg (some ul12) uInitVar [] s1 (s8.reverse ++ s2) s3 s4 [] [] [] [] s9))
      (s8.length + 1) := by
  induction s8 generalizing s2 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul11) uInitVar _) = _
    simp only [uProg, ul11, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u8]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul11) uInitVar [] s1 s2 s3 s4 [] [] [] (b :: xs) s9) =
        some (uCfg (some ul11) uInitVar [] s1 (b :: s2) s3 s4 [] [] [] xs s9) := by
      change some (TM2.stepAux (uProg ul11) uInitVar _) = _
      simp only [uProg, ul11, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u8, upd_u2]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s2))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul12_ok (s1 s2 s3 s4 acc6 s9 : List Bool) (hle : s9.length ≤ s3.length) :
    ∃ s3', s3'.length = s3.length - s9.length ∧
      RIn uTM.step (uCfg (some ul12) uInitVar [] s1 s2 s3 s4 [] acc6 [] [] s9)
        (some (uCfg (some ul13) uInitVar [] s1 s2 s3' s4 [] (s9.reverse ++ acc6) [] [] []))
        (s9.length + 1) := by
  induction s9 generalizing s3 acc6 with
  | nil =>
    refine ⟨s3, by simp, RIn.single ?_⟩
    change some (TM2.stepAux (uProg ul12) uInitVar _) = _
    simp only [uProg, ul12, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u9]; rfl
  | cons b ys ih =>
    cases s3 with
    | nil => simp at hle
    | cons c3 s3' =>
      have h1 : uTM.step (uCfg (some ul12) uInitVar [] s1 s2 (c3 :: s3') s4 [] acc6 [] [] (b :: ys)) =
          some (uCfg (some ul12) uInitVar [] s1 s2 s3' s4 [] (b :: acc6) [] [] ys) := by
        change some (TM2.stepAux (uProg ul12) uInitVar _) = _
        simp only [uProg, ul12, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u9, upd_u6, upd_u3]; rfl
      obtain ⟨s3'', hlen, htr⟩ := ih s3' (b :: acc6) (by simp at hle; omega)
      refine ⟨s3'', by simp at hlen ⊢; omega, ?_⟩
      have hc := (RIn.single h1).trans htr
      simp only [ze, z7, za]
      refine hc.mono ?_
      have : (b :: ys).length = ys.length + 1 := rfl
      omega

private lemma u_ul12_fail (s1 s2 s3 s4 acc6 s9 : List Bool) (hlt : s3.length < s9.length) :
    RIn uTM.step (uCfg (some ul12) uInitVar [] s1 s2 s3 s4 [] acc6 [] [] s9)
      (some (haltList uTM [false]))
      (s1.length + s2.length + s3.length + s4.length + acc6.length + s9.length + 4) := by
  induction s3 generalizing acc6 s9 with
  | nil =>
    cases s9 with
    | nil => simp at hlt
    | cons b ys =>
      have h1 : uTM.step (uCfg (some ul12) uInitVar [] s1 s2 [] s4 [] acc6 [] [] (b :: ys)) =
          some (uCfg (some ul40) uInitVar [] s1 s2 [] s4 [] (b :: acc6) [] [] ys) := by
        change some (TM2.stepAux (uProg ul12) uInitVar _) = _
        simp only [uProg, ul12, TM2.stepAux, mkUStk, z2, z5,
          z3, z6, z1, z8, cond_true, cond_false,
          upd_u9, upd_u6, upd_u3]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] s1 s2 [] s4 [] (b :: acc6) [] [] ys)).mono
        (by simp; omega)
  | cons c3 s3' ih =>
    cases s9 with
    | nil => simp at hlt
    | cons b ys =>
      have h1 : uTM.step (uCfg (some ul12) uInitVar [] s1 s2 (c3 :: s3') s4 [] acc6 [] [] (b :: ys)) =
          some (uCfg (some ul12) uInitVar [] s1 s2 s3' s4 [] (b :: acc6) [] [] ys) := by
        change some (TM2.stepAux (uProg ul12) uInitVar _) = _
        simp only [uProg, ul12, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u9, upd_u6, upd_u3]; rfl
      refine ((RIn.single h1).trans (ih (b :: acc6) ys (by simp at hlt; omega))).mono ?_
      have h1' : (b :: acc6).length = acc6.length + 1 := rfl
      have h2' : (c3 :: s3').length = s3'.length + 1 := rfl
      have h3' : (b :: ys).length = ys.length + 1 := rfl
      omega

private lemma u_ul13 (s1 s2 s3 s4 s6 : List Bool) :
    RIn uTM.step (uCfg (some ul13) uInitVar [] s1 s2 s3 s4 [] s6 [] [] [])
      (some (uCfg (some ul14) uInitVar [] s1 s2 [] s4 [false] s6 [] [] []))
      (s3.length + 1) := by
  induction s3 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul13) uInitVar _) = _
    simp only [uProg, ul13, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u3, upd_u5]; rfl
  | cons c3 s3' ih =>
    have h1 : uTM.step (uCfg (some ul13) uInitVar [] s1 s2 (c3 :: s3') s4 [] s6 [] [] []) =
        some (uCfg (some ul13) uInitVar [] s1 s2 s3' s4 [] s6 [] [] []) := by
      change some (TM2.stepAux (uProg ul13) uInitVar _) = _
      simp only [uProg, ul13, TM2.stepAux, mkUStk, z2, z3,
        z1, cond_true, upd_u3]; rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)

/- ### Phase C Lemmas -/

private lemma u_ul14 (s1 s2 s4 yRev ysuf : List Bool) :
    RIn uTM.step (uCfg (some ul14) uInitVar [] s1 s2 [] s4 (delimit (bitEncode ysuf)) yRev [] [] [])
      (some (uCfg (some ul15) uInitVar [] s1 s2 [] s4
        ([true, false] ++ delimit (bitEncode (yRev.reverse ++ ysuf))) [] [] [] []))
      (yRev.length + 1) := by
  induction yRev generalizing ysuf with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul14) uInitVar _) = _
    dsimp only [uProg, ul14, zl, zb, TM2.stepAux, mkUStk,
      z5, z6, z1, cond_false]
    rw [upd_u6, stepAux_pushBitsU]
    simp only [mkUStk, upd_u5, TM2.stepAux, zc, zb]
    rfl
  | cons b yr ih =>
    have hstep : uTM.step (uCfg (some ul14) uInitVar [] s1 s2 [] s4
          (delimit (bitEncode ysuf)) (b :: yr) [] [] []) =
        some (uCfg (some ul14) uInitVar [] s1 s2 [] s4
          (delimit (bitEncode (b :: ysuf))) yr [] [] []) := by
      cases b
      · change some (TM2.stepAux (uProg ul14) uInitVar _) = _
        dsimp only [uProg, ul14, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, cond_false]
        rw [upd_u6, stepAux_pushBitsU]
        simp only [mkUStk, upd_u5, TM2.stepAux, delimit_bitEncode_cons, zc,
          zb]
        rfl
      · change some (TM2.stepAux (uProg ul14) uInitVar _) = _
        dsimp only [uProg, ul14, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true]
        rw [upd_u6, stepAux_pushBitsU]
        simp only [mkUStk, upd_u5, TM2.stepAux, delimit_bitEncode_cons, zc,
          zb]
        rfl
    have htr := (RIn.single hstep).trans (ih (b :: ysuf))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul15 (s1 s4 xRev xsuf y : List Bool) :
    RIn uTM.step (uCfg (some ul15) uInitVar [] s1 xRev [] s4
        ((delimit (bitEncode xsuf)).flatMap (fun c => [true, c]) ++ delimit (bitEncode y))
        [] [] [] [])
      (some (uCfg (some ul16) uInitVar [] s1 [] [] s4
        ((delimit (bitEncode (xRev.reverse ++ xsuf))).flatMap (fun c => [true, c]) ++
          delimit (bitEncode y))
        [] [] [] []))
      (xRev.length + 1) := by
  induction xRev generalizing xsuf with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul15) uInitVar _) = _
    simp only [uProg, ul15, zl, zb, TM2.stepAux, mkUStk,
      z5, z6, z1, cond_false, upd_u2]; rfl
  | cons b xr ih =>
    have hstep : uTM.step (uCfg (some ul15) uInitVar [] s1 (b :: xr) [] s4
          ((delimit (bitEncode xsuf)).flatMap (fun c => [true, c]) ++ delimit (bitEncode y))
          [] [] [] []) =
        some (uCfg (some ul15) uInitVar [] s1 xr [] s4
          ((delimit (bitEncode (b :: xsuf))).flatMap (fun c => [true, c]) ++ delimit (bitEncode y))
          [] [] [] []) := by
      cases b
      · change some (TM2.stepAux (uProg ul15) uInitVar _) = _
        dsimp only [uProg, ul15, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, cond_false]
        rw [upd_u2, stepAux_pushBitsU]
        simp only [mkUStk, upd_u5, TM2.stepAux]
        rw [delimit_bitEncode_pair_step false xsuf (delimit (bitEncode y))]
        rfl
      · change some (TM2.stepAux (uProg ul15) uInitVar _) = _
        dsimp only [uProg, ul15, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true]
        rw [upd_u2, stepAux_pushBitsU]
        simp only [mkUStk, upd_u5, TM2.stepAux]
        rw [delimit_bitEncode_pair_step true xsuf (delimit (bitEncode y))]
        rfl
    have htr := (RIn.single hstep).trans (ih (b :: xsuf))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

/- ### Phase D Lemmas -/

private lemma u_ul18_some (blk rest s4 s5 acc6 s8 : List Bool) :
    RIn uTM.step (uCfg (some ul18) uInitVar [] (delimit blk ++ rest) [] [] s4 s5 acc6 [] s8 [])
      (some (uCfg (some ul20) uInitVar [] rest [] [] s4 s5 ((delimit blk).reverse ++ acc6) []
        (blk.reverse ++ s8) []))
      (blk.length + 1) := by
  induction blk generalizing acc6 s8 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul18) uInitVar _) = _
    simp only [uProg, ul18, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false,
      upd_u1, upd_u6, ze, zl, zb]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul18) uInitVar [] (delimit (b :: bs) ++ rest) [] [] s4 s5 acc6 [] s8 []) =
        some (uCfg (some ul18) uInitVar [] (delimit bs ++ rest) [] [] s4 s5 (b :: true :: acc6) []
          (b :: s8) []) := by
      change some (TM2.stepAux (uProg ul18) uInitVar _) = _
      simp only [uProg, ul18, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true,
        upd_u1, upd_u6, upd_u8]; rfl
    have htr := (RIn.single h1).trans (ih (b :: true :: acc6) (b :: s8))
    simp only [delimit, ze, z7, zc, zb]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul18_none (s1 s4 s5 acc6 s8 : List Bool) (h : undelimit s1 = none) :
    RIn uTM.step (uCfg (some ul18) uInitVar [] s1 [] [] s4 s5 acc6 [] s8 [])
      (some (haltList uTM [false]))
      (2 * s1.length + s4.length + s5.length + acc6.length + s8.length + 4) := by
  generalize hn : s1.length = n
  induction n using xh generalizing s1 acc6 s8 with
  | h n ih =>
    cases s1 with
    | nil =>
      have h1 : uTM.step (uCfg (some ul18) uInitVar [] [] [] [] s4 s5 acc6 [] s8 []) =
          some (uCfg (some ul40) uInitVar [] [] [] [] s4 s5 acc6 [] s8 []) := by
        change some (TM2.stepAux (uProg ul18) uInitVar _) = _
        simp only [uProg, ul18, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u1]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] s4 s5 acc6 [] s8 [])).mono
        (by simp; omega)
    | cons hd tl =>
      cases hd with
      | false => simp [undelimit] at h
      | true =>
        cases tl with
        | nil =>
          have h1 : uTM.step (uCfg (some ul18) uInitVar [] [true] [] [] s4 s5 acc6 [] s8 []) =
              some (uCfg (some ul40) uInitVar [] [] [] [] s4 s5 (true :: acc6) [] s8 []) := by
            change some (TM2.stepAux (uProg ul18) uInitVar _) = _
            simp only [uProg, ul18, TM2.stepAux, mkUStk, z2, z5,
              z3, z6, z1, z8, cond_true, cond_false,
              upd_u1, upd_u6]; rfl
          exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] s4 s5 (true :: acc6) [] s8 [])).mono
            (by simp; omega)
        | cons b tl' =>
          have hnone : undelimit tl' = none := by
            simp only [undelimit, zp] at h; exact h
          have h1 : uTM.step (uCfg (some ul18) uInitVar [] (true :: b :: tl') [] [] s4 s5 acc6 [] s8 []) =
              some (uCfg (some ul18) uInitVar [] tl' [] [] s4 s5 (b :: true :: acc6) [] (b :: s8) []) := by
            change some (TM2.stepAux (uProg ul18) uInitVar _) = _
            simp only [uProg, ul18, TM2.stepAux, mkUStk, z2, z3,
              z1, z8, cond_true, upd_u1, upd_u6, upd_u8]; rfl
          have htr := (RIn.single h1).trans
            (ih tl'.length (by subst hn; simp) tl' (b :: true :: acc6) (b :: s8) hnone rfl)
          refine htr.mono ?_
          have h1' : (b :: true :: acc6).length = acc6.length + 2 := rfl
          have h2' : (b :: s8).length = s8.length + 1 := rfl
          have h3' : (true :: b :: tl').length = tl'.length + 2 := rfl
          omega

private lemma u_ul19_some (blk rest s4 s5 acc6 s7 : List Bool) :
    RIn uTM.step (uCfg (some ul19) uInitVar [] (delimit blk ++ rest) [] [] s4 s5 acc6 s7 [] [])
      (some (uCfg (some ul17) uInitVar [] rest [] [] s4 s5 ((delimit blk).reverse ++ acc6) s7 [] []))
      (blk.length + 1) := by
  induction blk generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul19) uInitVar _) = _
    simp only [uProg, ul19, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false,
      upd_u1, upd_u6, ze, zl, zb]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul19) uInitVar [] (delimit (b :: bs) ++ rest) [] [] s4 s5 acc6 s7 [] []) =
        some (uCfg (some ul19) uInitVar [] (delimit bs ++ rest) [] [] s4 s5 (b :: true :: acc6) s7 [] []) := by
      change some (TM2.stepAux (uProg ul19) uInitVar _) = _
      simp only [uProg, ul19, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true,
        upd_u1, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: true :: acc6))
    simp only [delimit, ze, z7, zc, zb]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul19_none (s1 s4 s5 acc6 s7 : List Bool) (h : undelimit s1 = none) :
    RIn uTM.step (uCfg (some ul19) uInitVar [] s1 [] [] s4 s5 acc6 s7 [] [])
      (some (haltList uTM [false]))
      (2 * s1.length + s4.length + s5.length + acc6.length + s7.length + 4) := by
  generalize hn : s1.length = n
  induction n using xh generalizing s1 acc6 with
  | h n ih =>
    cases s1 with
    | nil =>
      have h1 : uTM.step (uCfg (some ul19) uInitVar [] [] [] [] s4 s5 acc6 s7 [] []) =
          some (uCfg (some ul40) uInitVar [] [] [] [] s4 s5 acc6 s7 [] []) := by
        change some (TM2.stepAux (uProg ul19) uInitVar _) = _
        simp only [uProg, ul19, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u1]; rfl
      exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] s4 s5 acc6 s7 [] [])).mono
        (by simp; omega)
    | cons hd tl =>
      cases hd with
      | false => simp [undelimit] at h
      | true =>
        cases tl with
        | nil =>
          have h1 : uTM.step (uCfg (some ul19) uInitVar [] [true] [] [] s4 s5 acc6 s7 [] []) =
              some (uCfg (some ul40) uInitVar [] [] [] [] s4 s5 (true :: acc6) s7 [] []) := by
            change some (TM2.stepAux (uProg ul19) uInitVar _) = _
            simp only [uProg, ul19, TM2.stepAux, mkUStk, z2, z5,
              z3, z6, z1, z8, cond_true, cond_false,
              upd_u1, upd_u6]; rfl
          exact ((RIn.single h1).trans (u_abort uInitVar [] [] [] [] s4 s5 (true :: acc6) s7 [] [])).mono
            (by simp; omega)
        | cons b tl' =>
          have hnone : undelimit tl' = none := by
            simp only [undelimit, zp] at h; exact h
          have h1 : uTM.step (uCfg (some ul19) uInitVar [] (true :: b :: tl') [] [] s4 s5 acc6 s7 [] []) =
              some (uCfg (some ul19) uInitVar [] tl' [] [] s4 s5 (b :: true :: acc6) s7 [] []) := by
            change some (TM2.stepAux (uProg ul19) uInitVar _) = _
            simp only [uProg, ul19, TM2.stepAux, mkUStk, z2, z3,
              z1, z8, cond_true, upd_u1, upd_u6]; rfl
          have htr := (RIn.single h1).trans
            (ih tl'.length (by subst hn; simp) tl' (b :: true :: acc6) hnone rfl)
          refine htr.mono ?_
          have h1' : (b :: true :: acc6).length = acc6.length + 2 := rfl
          have h2' : (true :: b :: tl').length = tl'.length + 2 := rfl
          omega

private lemma u_ul20 (s1 s4 s5 s6 s8 : List Bool) :
    RIn uTM.step (uCfg (some ul20) uInitVar [] s1 [] [] s4 s5 s6 [] s8 [])
      (some (uCfg (some ul21) uInitVar [] (s6.reverse ++ s1) [] [] s4 s5 [] [] s8 []))
      (s6.length + 1) := by
  induction s6 generalizing s1 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul20) uInitVar _) = _
    simp only [uProg, ul20, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul20) uInitVar [] s1 [] [] s4 s5 (b :: xs) [] s8 []) =
        some (uCfg (some ul20) uInitVar [] (b :: s1) [] [] s4 s5 xs [] s8 []) := by
      change some (TM2.stepAux (uProg ul20) uInitVar _) = _
      simp only [uProg, ul20, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u1]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s1))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul21 (s0 s1 s4 s5 s8 : List Bool) :
    RIn uTM.step (uCfg (some ul21) uInitVar s0 s1 [] [] s4 s5 [] [] s8 [])
      (some (uCfg (some ul22) uInitVar (s8.reverse ++ s0) s1 [] [] s4 s5 [] [] [] []))
      (s8.length + 1) := by
  induction s8 generalizing s0 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul21) uInitVar _) = _
    simp only [uProg, ul21, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u8]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul21) uInitVar s0 s1 [] [] s4 s5 [] [] (b :: xs) []) =
        some (uCfg (some ul21) uInitVar (b :: s0) s1 [] [] s4 s5 [] [] xs []) := by
      change some (TM2.stepAux (uProg ul21) uInitVar _) = _
      simp only [uProg, ul21, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u8, upd_u0]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s0))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul17_some_some (progBits s1_rem acc6 s4 : List Bool) (stks : List (List Bool))
    (pc : ℕ) (blk : List Bool)
    (hsplit : acc6.reverse ++ s1_rem = progBits)
    (hfetch : fetchBlock s1_rem pc = some (some blk)) :
    RIn uTM.step (uCfg (some ul17) uInitVar [] s1_rem [] [] s4 (encodeBank stks) acc6
        (z0 pc true) [] [])
      (some (uCfg (some ul22) uInitVar blk progBits [] [] s4 (encodeBank stks) [] [] [] []))
      (2 * s1_rem.length + progBits.length + 4 * blk.length + 6) := by
  induction pc generalizing s1_rem acc6 with
  | zero =>
    cases s1_rem with
    | nil => simp [fetchBlock] at hfetch
    | cons hd tl =>
      simp only [fetchBlock, xb] at hfetch
      rcases hfetch with ⟨⟨blk', rest⟩, hund, hblk⟩
      have hbeq : blk' = blk := qw hblk
      subst blk'
      have hs1 : hd :: tl = delimit blk ++ rest := eq_delimit_append_of_undelimit (hd :: tl) blk rest hund
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6 [] [] []) =
          some (uCfg (some ul18) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6 [] [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk, z2, z5,
          z6, z1, cond_true, cond_false, upd_u7]; rfl
      have h18 := u_ul18_some blk rest s4 (encodeBank stks) acc6 []
      rw [← hs1, zg] at h18
      have h20 := u_ul20 rest s4 (encodeBank stks) ((delimit blk).reverse ++ acc6) blk.reverse
      rw [xf, zn, z7, ← hs1, hsplit] at h20
      have h21 := u_ul21 [] progBits s4 (encodeBank stks) blk.reverse
      rw [zn, zg] at h21
      have hc := (((RIn.single h1).trans h18).trans h20).trans h21
      have hacc_le : acc6.length + (hd :: tl).length = progBits.length := by
        rw [← hsplit, zf, zj]
      refine hc.mono ?_
      simp only [zf, zj, length_delimit]
      omega
  | succ pc ih =>
    cases s1_rem with
    | nil => simp [fetchBlock] at hfetch
    | cons hd tl =>
      simp only [fetchBlock, q0] at hfetch
      rcases hfetch with ⟨⟨blk0, rest⟩, hund, hfetch'⟩
      have hs1 : hd :: tl = delimit blk0 ++ rest := eq_delimit_append_of_undelimit (hd :: tl) blk0 rest hund
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
            (z0 (pc + 1) true) [] []) =
          some (uCfg (some ul19) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
            (z0 pc true) [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, zd, TM2.stepAux, mkUStk, z2,
          z3, z1, cond_true, upd_u7]; rfl
      have h19 := u_ul19_some blk0 rest s4 (encodeBank stks) acc6 (z0 pc true)
      rw [← hs1] at h19
      have hsplit' : ((delimit blk0).reverse ++ acc6).reverse ++ rest = progBits := by
        rw [xf, zn, z7, ← hs1, hsplit]
      have hih := ih rest ((delimit blk0).reverse ++ acc6) hsplit' hfetch'
      have hc := ((RIn.single h1).trans h19).trans hih
      have hblk0_le : 2 * blk0.length + 1 + rest.length = (hd :: tl).length := by
        rw [hs1, zf, length_delimit]
      refine hc.mono ?_
      omega

private lemma u_ul17_some_none (s1_rem acc6 s4 : List Bool) (stks : List (List Bool)) (pc : ℕ)
    (hfetch : fetchBlock s1_rem pc = some none) :
    RIn uTM.step (uCfg (some ul17) uInitVar [] s1_rem [] [] s4 (encodeBank stks) acc6
        (z0 pc true) [] [])
      (some (haltList uTM [(getStk stks 0).head?.getD false]))
      (2 * s1_rem.length + s4.length + (encodeBank stks).length + acc6.length + pc + 4) := by
  induction pc generalizing s1_rem acc6 with
  | zero =>
    cases s1_rem with
    | nil =>
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] [] [] [] s4 (encodeBank stks) acc6 [] [] []) =
          some (uCfg (some ul32) uInitVar [] [] [] [] s4 (encodeBank stks) acc6 [] [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk, z5, z1,
          cond_false]; rfl
      exact ((RIn.single h1).trans (u_readOut32 [] [] [] [] s4 acc6 [] [] [] stks)).mono
        (by simp; omega)
    | cons hd tl =>
      simp only [fetchBlock, xb] at hfetch
      rcases hfetch with ⟨_, _, h⟩
      cases h
  | succ pc ih =>
    cases s1_rem with
    | nil =>
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] [] [] [] s4 (encodeBank stks) acc6
            (z0 (pc + 1) true) [] []) =
          some (uCfg (some ul32) uInitVar [] [] [] [] s4 (encodeBank stks) acc6
            (z0 (pc + 1) true) [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk, z5, z1,
          cond_false]; rfl
      exact ((RIn.single h1).trans
        (u_readOut32 [] [] [] [] s4 acc6 (z0 (pc + 1) true) [] [] stks)).mono
        (by simp; omega)
    | cons hd tl =>
      simp only [fetchBlock, q0] at hfetch
      rcases hfetch with ⟨⟨blk0, rest⟩, hund, hfetch'⟩
      have hs1 : hd :: tl = delimit blk0 ++ rest := eq_delimit_append_of_undelimit (hd :: tl) blk0 rest hund
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
            (z0 (pc + 1) true) [] []) =
          some (uCfg (some ul19) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
            (z0 pc true) [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, zd, TM2.stepAux, mkUStk, z2,
          z3, z1, cond_true, upd_u7]; rfl
      have h19 := u_ul19_some blk0 rest s4 (encodeBank stks) acc6 (z0 pc true)
      rw [← hs1] at h19
      have hih := ih rest ((delimit blk0).reverse ++ acc6) hfetch'
      have hc := ((RIn.single h1).trans h19).trans hih
      have hblk0_le : 2 * blk0.length + 1 + rest.length = (hd :: tl).length := by
        rw [hs1, zf, length_delimit]
      refine hc.mono ?_
      simp only [zf, zj, length_delimit]
      omega

private lemma u_ul17_none (s1_rem acc6 s4 : List Bool) (stks : List (List Bool)) (pc : ℕ)
    (hfetch : fetchBlock s1_rem pc = none) :
    RIn uTM.step (uCfg (some ul17) uInitVar [] s1_rem [] [] s4 (encodeBank stks) acc6
        (z0 pc true) [] [])
      (some (haltList uTM [false]))
      (2 * s1_rem.length + s4.length + (encodeBank stks).length + acc6.length + pc + 6) := by
  induction pc generalizing s1_rem acc6 with
  | zero =>
    cases s1_rem with
    | nil => simp [fetchBlock] at hfetch
    | cons hd tl =>
      simp only [fetchBlock, zp] at hfetch
      have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6 [] [] []) =
          some (uCfg (some ul18) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6 [] [] []) := by
        change some (TM2.stepAux (uProg ul17) uInitVar _) = _
        simp only [uProg, TM2.stepAux, mkUStk, z2, z5,
          z6, z1, cond_true, cond_false, upd_u7]; rfl
      have h18 := u_ul18_none (hd :: tl) s4 (encodeBank stks) acc6 [] hfetch
      exact ((RIn.single h1).trans h18).mono (by simp; omega)
  | succ pc ih =>
    cases s1_rem with
    | nil => simp [fetchBlock] at hfetch
    | cons hd tl =>
      rcases hund : undelimit (hd :: tl) with _ | ⟨blk0, rest⟩
      · have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
              (z0 (pc + 1) true) [] []) =
            some (uCfg (some ul19) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
              (z0 pc true) [] []) := by
          change some (TM2.stepAux (uProg ul17) uInitVar _) = _
          simp only [uProg, zd, TM2.stepAux, mkUStk, z2,
            z3, z1, cond_true, upd_u7]; rfl
        have h19 := u_ul19_none (hd :: tl) s4 (encodeBank stks) acc6 (z0 pc true) hund
        refine ((RIn.single h1).trans h19).mono ?_
        simp only [zo, z4] at h19 ⊢
        omega
      · simp only [fetchBlock, hund, xg] at hfetch
        have hs1 : hd :: tl = delimit blk0 ++ rest := eq_delimit_append_of_undelimit (hd :: tl) blk0 rest hund
        have h1 : uTM.step (uCfg (some ul17) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
              (z0 (pc + 1) true) [] []) =
            some (uCfg (some ul19) uInitVar [] (hd :: tl) [] [] s4 (encodeBank stks) acc6
              (z0 pc true) [] []) := by
          change some (TM2.stepAux (uProg ul17) uInitVar _) = _
          simp only [uProg, zd, TM2.stepAux, mkUStk, z2,
            z3, z1, cond_true, upd_u7]; rfl
        have h19 := u_ul19_some blk0 rest s4 (encodeBank stks) acc6 (z0 pc true)
        rw [← hs1] at h19
        have hih := ih rest ((delimit blk0).reverse ++ acc6) hfetch
        have hc := ((RIn.single h1).trans h19).trans hih
        have hblk0_le : 2 * blk0.length + 1 + rest.length = (hd :: tl).length := by
          rw [hs1, zf, length_delimit]
        refine hc.mono ?_
        simp only [zf, zj, length_delimit]
        omega

/- ### Unary decoding & drain helpers for ul23..ul31 -/

private lemma eq_unary_append_of_decodeUnary :
    ∀ (l : List Bool) (n : ℕ) (rest : List Bool),
      decodeUnary l = some (n, rest) → l = unary n ++ rest
  | [], _, _, h => by simp [decodeUnary] at h
  | false :: rest, n, r', h => by
    simp only [decodeUnary, q8, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: tl, n, r', h => by
    simp only [decodeUnary, xb] at h
    rcases h with ⟨⟨m, r''⟩, hm, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [eq_unary_append_of_decodeUnary tl m r'' hm]
    rfl

private lemma decodeUnary_eq_none_iff :
    ∀ (l : List Bool), decodeUnary l = none ↔ ∀ b ∈ l, b = true
  | [] => by simp [decodeUnary]
  | false :: _ => by simp [decodeUnary]
  | true :: tl => by
    simp only [decodeUnary, zp, qh, forall_eq_or_imp,
      true_and]
    exact decodeUnary_eq_none_iff tl

private lemma u_ul23_some (n : ℕ) (rest s1 s4 s5 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul23) uInitVar (unary n ++ rest) s1 [] [] s4 s5 []
        (z0 acc true) [] [])
      (some (uCfg (some ul24) uInitVar rest s1 [] [] s4 s5 [] (z0 (n + acc) true) [] []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul23) uInitVar _) = _
    simp only [uProg, ul23, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul23) uInitVar (unary (n + 1) ++ rest) s1 [] [] s4 s5 []
          (z0 acc true) [] []) =
        some (uCfg (some ul23) uInitVar (unary n ++ rest) s1 [] [] s4 s5 []
          (z0 (acc + 1) true) [] []) := by
      change some (TM2.stepAux (uProg ul23) uInitVar _) = _
      simp only [uProg, ul23, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u7]
      rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul23_none (s0 s1 s4 s5 s7 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul23) uInitVar s0 s1 [] [] s4 s5 [] s7 [] [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s4.length + s5.length + s7.length + 3) := by
  induction s0 generalizing s7 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul23) uInitVar [] s1 [] [] s4 s5 [] s7 [] []) =
        some (uCfg (some ul40) uInitVar [] s1 [] [] s4 s5 [] s7 [] []) := by
      change some (TM2.stepAux (uProg ul23) uInitVar _) = _
      simp only [uProg, ul23, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] s4 s5 [] s7 [] [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul23) uInitVar (true :: s0') s1 [] [] s4 s5 [] s7 [] []) =
          some (uCfg (some ul23) uInitVar s0' s1 [] [] s4 s5 [] (true :: s7) [] []) := by
        change some (TM2.stepAux (uProg ul23) uInitVar _) = _
        simp only [uProg, ul23, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u7]; rfl
      exact ((RIn.single h1).trans (ih (true :: s7) hnone)).mono (by simp; omega)

private lemma u_ul24 (s0 s1 s4 s5 s7 : List Bool) :
    RIn uTM.step (uCfg (some ul24) uInitVar s0 s1 [] [] s4 s5 [] s7 [] [])
      (some (uCfg (some ul16) uInitVar [] s1 [] [] s4 s5 [] s7 [] []))
      (s0.length + 1) := by
  induction s0 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul24) uInitVar _) = _
    simp only [uProg, ul24, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u0]; rfl
  | cons c0 s0' ih =>
    have h1 : uTM.step (uCfg (some ul24) uInitVar (c0 :: s0') s1 [] [] s4 s5 [] s7 [] []) =
        some (uCfg (some ul24) uInitVar s0' s1 [] [] s4 s5 [] s7 [] []) := by
      change some (TM2.stepAux (uProg ul24) uInitVar _) = _
      simp only [uProg, ul24, TM2.stepAux, mkUStk, z2, z3,
        z1, cond_true, upd_u0]; rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)

private lemma u_ul25_some (v1 v21 : Bool) (n : ℕ) (rest s1 s4 s5 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul25) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 [] []
        (z0 acc true) [])
      (some (uCfg (some ul26) (v1, v21, none) rest s1 [] [] s4 s5 [] []
        (z0 (n + acc) true) []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul25) (v1, v21, none) _) = _
    simp only [uProg, ul25, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul25) (v1, v21, none) (unary (n + 1) ++ rest) s1 [] [] s4 s5 [] []
          (z0 acc true) []) =
        some (uCfg (some ul25) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 [] []
          (z0 (acc + 1) true) []) := by
      change some (TM2.stepAux (uProg ul25) (v1, v21, none) _) = _
      simp only [uProg, ul25, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u8]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul25_none (v1 v21 : Bool) (s0 s1 s4 s5 s8 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul25) (v1, v21, none) s0 s1 [] [] s4 s5 [] [] s8 [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s4.length + s5.length + s8.length + 3) := by
  induction s0 generalizing s8 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul25) (v1, v21, none) [] s1 [] [] s4 s5 [] [] s8 []) =
        some (uCfg (some ul40) uInitVar [] s1 [] [] s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul25) (v1, v21, none) _) = _
      simp only [uProg, ul25, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] s4 s5 [] [] s8 [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul25) (v1, v21, none) (true :: s0') s1 [] [] s4 s5 [] [] s8 []) =
          some (uCfg (some ul25) (v1, v21, none) s0' s1 [] [] s4 s5 [] [] (true :: s8) []) := by
        change some (TM2.stepAux (uProg ul25) (v1, v21, none) _) = _
        simp only [uProg, ul25, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u8]; rfl
      exact ((RIn.single h1).trans (ih (true :: s8) hnone)).mono (by simp; omega)

private lemma u_ul26_some (v1 v21 : Bool) (n : ℕ) (rest s1 s4 s5 s8 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul26) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 []
        (z0 acc true) s8 [])
      (some (uCfg (some ul31) (v1, v21, none) rest s1 [] [] s4 s5 []
        (z0 (n + acc) true) s8 []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul26) (v1, v21, none) _) = _
    simp only [uProg, ul26, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul26) (v1, v21, none) (unary (n + 1) ++ rest) s1 [] [] s4 s5 []
          (z0 acc true) s8 []) =
        some (uCfg (some ul26) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 []
          (z0 (acc + 1) true) s8 []) := by
      change some (TM2.stepAux (uProg ul26) (v1, v21, none) _) = _
      simp only [uProg, ul26, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u7]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul26_none (v1 v21 : Bool) (s0 s1 s4 s5 s7 s8 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul26) (v1, v21, none) s0 s1 [] [] s4 s5 [] s7 s8 [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s4.length + s5.length + s7.length + s8.length + 3) := by
  induction s0 generalizing s7 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul26) (v1, v21, none) [] s1 [] [] s4 s5 [] s7 s8 []) =
        some (uCfg (some ul40) uInitVar [] s1 [] [] s4 s5 [] s7 s8 []) := by
      change some (TM2.stepAux (uProg ul26) (v1, v21, none) _) = _
      simp only [uProg, ul26, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] s4 s5 [] s7 s8 [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul26) (v1, v21, none) (true :: s0') s1 [] [] s4 s5 [] s7 s8 []) =
          some (uCfg (some ul26) (v1, v21, none) s0' s1 [] [] s4 s5 [] (true :: s7) s8 []) := by
        change some (TM2.stepAux (uProg ul26) (v1, v21, none) _) = _
        simp only [uProg, ul26, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u7]; rfl
      exact ((RIn.single h1).trans (ih (true :: s7) hnone)).mono (by simp; omega)

private lemma u_ul27_some (v1 v21 : Bool) (n : ℕ) (rest s1 s4 s5 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul27) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 [] []
        (z0 acc true) [])
      (some (uCfg (some ul28) (v1, v21, none) rest s1 [] [] s4 s5 [] []
        (z0 (n + acc) true) []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul27) (v1, v21, none) _) = _
    simp only [uProg, ul27, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul27) (v1, v21, none) (unary (n + 1) ++ rest) s1 [] [] s4 s5 [] []
          (z0 acc true) []) =
        some (uCfg (some ul27) (v1, v21, none) (unary n ++ rest) s1 [] [] s4 s5 [] []
          (z0 (acc + 1) true) []) := by
      change some (TM2.stepAux (uProg ul27) (v1, v21, none) _) = _
      simp only [uProg, ul27, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u8]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul27_none (v1 v21 : Bool) (s0 s1 s4 s5 s8 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul27) (v1, v21, none) s0 s1 [] [] s4 s5 [] [] s8 [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s4.length + s5.length + s8.length + 3) := by
  induction s0 generalizing s8 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul27) (v1, v21, none) [] s1 [] [] s4 s5 [] [] s8 []) =
        some (uCfg (some ul40) uInitVar [] s1 [] [] s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul27) (v1, v21, none) _) = _
      simp only [uProg, ul27, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 [] [] s4 s5 [] [] s8 [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul27) (v1, v21, none) (true :: s0') s1 [] [] s4 s5 [] [] s8 []) =
          some (uCfg (some ul27) (v1, v21, none) s0' s1 [] [] s4 s5 [] [] (true :: s8) []) := by
        change some (TM2.stepAux (uProg ul27) (v1, v21, none) _) = _
        simp only [uProg, ul27, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u8]; rfl
      exact ((RIn.single h1).trans (ih (true :: s8) hnone)).mono (by simp; omega)

private lemma u_ul28_some (v1 v21 : Bool) (n : ℕ) (rest s1 s4 s5 s8 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul28) (v1, v21, none) (unary n ++ rest) s1
        (z0 acc true) [] s4 s5 [] [] s8 [])
      (some (uCfg (some ul29) (v1, v21, none) rest s1
        (z0 (n + acc) true) [] s4 s5 [] [] s8 []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul28) (v1, v21, none) _) = _
    simp only [uProg, ul28, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul28) (v1, v21, none) (unary (n + 1) ++ rest) s1
          (z0 acc true) [] s4 s5 [] [] s8 []) =
        some (uCfg (some ul28) (v1, v21, none) (unary n ++ rest) s1
          (z0 (acc + 1) true) [] s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul28) (v1, v21, none) _) = _
      simp only [uProg, ul28, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u2]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul28_none (v1 v21 : Bool) (s0 s1 s2 s4 s5 s8 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul28) (v1, v21, none) s0 s1 s2 [] s4 s5 [] [] s8 [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s2.length + s4.length + s5.length + s8.length + 3) := by
  induction s0 generalizing s2 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul28) (v1, v21, none) [] s1 s2 [] s4 s5 [] [] s8 []) =
        some (uCfg (some ul40) uInitVar [] s1 s2 [] s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul28) (v1, v21, none) _) = _
      simp only [uProg, ul28, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 s2 [] s4 s5 [] [] s8 [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul28) (v1, v21, none) (true :: s0') s1 s2 [] s4 s5 [] [] s8 []) =
          some (uCfg (some ul28) (v1, v21, none) s0' s1 (true :: s2) [] s4 s5 [] [] s8 []) := by
        change some (TM2.stepAux (uProg ul28) (v1, v21, none) _) = _
        simp only [uProg, ul28, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u2]; rfl
      exact ((RIn.single h1).trans (ih (true :: s2) hnone)).mono (by simp; omega)

private lemma u_ul29_some (v1 v21 : Bool) (n : ℕ) (rest s1 s2 s4 s5 s8 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul29) (v1, v21, none) (unary n ++ rest) s1 s2
        (z0 acc true) s4 s5 [] [] s8 [])
      (some (uCfg (some ul30) (v1, v21, none) rest s1 s2
        (z0 (n + acc) true) s4 s5 [] [] s8 []))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul29) (v1, v21, none) _) = _
    simp only [uProg, ul29, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul29) (v1, v21, none) (unary (n + 1) ++ rest) s1 s2
          (z0 acc true) s4 s5 [] [] s8 []) =
        some (uCfg (some ul29) (v1, v21, none) (unary n ++ rest) s1 s2
          (z0 (acc + 1) true) s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul29) (v1, v21, none) _) = _
      simp only [uProg, ul29, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u3]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul29_none (v1 v21 : Bool) (s0 s1 s2 s3 s4 s5 s8 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul29) (v1, v21, none) s0 s1 s2 s3 s4 s5 [] [] s8 [])
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + s8.length + 3) := by
  induction s0 generalizing s3 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul29) (v1, v21, none) [] s1 s2 s3 s4 s5 [] [] s8 []) =
        some (uCfg (some ul40) uInitVar [] s1 s2 s3 s4 s5 [] [] s8 []) := by
      change some (TM2.stepAux (uProg ul29) (v1, v21, none) _) = _
      simp only [uProg, ul29, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 s2 s3 s4 s5 [] [] s8 [])).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul29) (v1, v21, none) (true :: s0') s1 s2 s3 s4 s5 [] [] s8 []) =
          some (uCfg (some ul29) (v1, v21, none) s0' s1 s2 (true :: s3) s4 s5 [] [] s8 []) := by
        change some (TM2.stepAux (uProg ul29) (v1, v21, none) _) = _
        simp only [uProg, ul29, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u3]; rfl
      exact ((RIn.single h1).trans (ih (true :: s3) hnone)).mono (by simp; omega)

private lemma u_ul30_some (v1 v21 : Bool) (n : ℕ) (rest s1 s2 s3 s4 s5 s8 : List Bool) (acc : ℕ) :
    RIn uTM.step (uCfg (some ul30) (v1, v21, none) (unary n ++ rest) s1 s2 s3 s4 s5 [] [] s8
        (z0 acc true))
      (some (uCfg (some ul31) (v1, v21, none) rest s1 s2 s3 s4 s5 [] [] s8
        (z0 (n + acc) true)))
      (n + 1) := by
  induction n generalizing acc with
  | zero =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul30) (v1, v21, none) _) = _
    simp only [uProg, ul30, unary, zi, zb, za,
      TM2.stepAux, mkUStk, z2, z3, z1, z8,
      cond_true, cond_false, upd_u0, x6]; rfl
  | succ n ih =>
    have h1 : uTM.step (uCfg (some ul30) (v1, v21, none) (unary (n + 1) ++ rest) s1 s2 s3 s4 s5
          [] [] s8 (z0 acc true)) =
        some (uCfg (some ul30) (v1, v21, none) (unary n ++ rest) s1 s2 s3 s4 s5 [] [] s8
          (z0 (acc + 1) true)) := by
      change some (TM2.stepAux (uProg ul30) (v1, v21, none) _) = _
      simp only [uProg, ul30, unary, zd, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true, upd_u0, upd_u9]; rfl
    have htr := (RIn.single h1).trans (ih (acc + 1))
    have heq : n + (acc + 1) = n + 1 + acc := by omega
    rw [heq] at htr
    exact htr.mono (by omega)

private lemma u_ul30_none (v1 v21 : Bool) (s0 s1 s2 s3 s4 s5 s8 s9 : List Bool) (h : decodeUnary s0 = none) :
    RIn uTM.step (uCfg (some ul30) (v1, v21, none) s0 s1 s2 s3 s4 s5 [] [] s8 s9)
      (some (haltList uTM [false]))
      (2 * s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + s8.length + s9.length + 3) := by
  induction s0 generalizing s9 with
  | nil =>
    have h1 : uTM.step (uCfg (some ul30) (v1, v21, none) [] s1 s2 s3 s4 s5 [] [] s8 s9) =
        some (uCfg (some ul40) uInitVar [] s1 s2 s3 s4 s5 [] [] s8 s9) := by
      change some (TM2.stepAux (uProg ul30) (v1, v21, none) _) = _
      simp only [uProg, ul30, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u0]; rfl
    exact ((RIn.single h1).trans (u_abort uInitVar [] s1 s2 s3 s4 s5 [] [] s8 s9)).mono (by simp; omega)
  | cons b s0' ih =>
    cases b with
    | false => simp [decodeUnary] at h
    | true =>
      have hnone : decodeUnary s0' = none := by
        simp only [decodeUnary, zp] at h; exact h
      have h1 : uTM.step (uCfg (some ul30) (v1, v21, none) (true :: s0') s1 s2 s3 s4 s5 [] [] s8 s9) =
          some (uCfg (some ul30) (v1, v21, none) s0' s1 s2 s3 s4 s5 [] [] s8 (true :: s9)) := by
        change some (TM2.stepAux (uProg ul30) (v1, v21, none) _) = _
        simp only [uProg, ul30, TM2.stepAux, mkUStk, z2, z3,
          z1, z8, cond_true, upd_u0, upd_u9]; rfl
      exact ((RIn.single h1).trans (ih (true :: s9) hnone)).mono (by simp; omega)

private lemma u_ul31 (v1 v21 : Bool) (s0 s1 s2 s3 s4 s5 s7 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul31) (v1, v21, none) s0 s1 s2 s3 s4 s5 [] s7 s8 s9)
      (some (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4 s5 [] s7 s8 s9))
      (s0.length + 1) := by
  induction s0 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul31) (v1, v21, none) _) = _
    simp only [uProg, ul31, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u0]; rfl
  | cons c0 s0' ih =>
    have h1 : uTM.step (uCfg (some ul31) (v1, v21, none) (c0 :: s0') s1 s2 s3 s4 s5 [] s7 s8 s9) =
        some (uCfg (some ul31) (v1, v21, none) s0' s1 s2 s3 s4 s5 [] s7 s8 s9) := by
      change some (TM2.stepAux (uProg ul31) (v1, v21, none) _) = _
      simp only [uProg, ul31, TM2.stepAux, mkUStk, z2, z3,
        z1, cond_true, upd_u0]; rfl
    exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)

/- ### Bank skip/restore & target-branch selection lemmas (ul34..ul39) -/

private lemma u_ul35_skip (v1 v21 : Bool) (s1 s2 s3 s4 s' rest5 acc6 s7 s8 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul35) (v1, v21, none) [] s1 s2 s3 s4 (delimit s' ++ rest5) acc6 s7 s8 s9)
      (some (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4 rest5 ((delimit s').reverse ++ acc6) s7 s8 s9))
      (s'.length + 1) := by
  induction s' generalizing acc6 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul35) (v1, v21, none) _) = _
    simp only [uProg, ul35, delimit, za, TM2.stepAux, mkUStk,
      z2, z3, z1, z8, cond_true, cond_false,
      upd_u5, upd_u6, ze, zl, zb]; rfl
  | cons b bs ih =>
    have h1 : uTM.step (uCfg (some ul35) (v1, v21, none) [] s1 s2 s3 s4
          (delimit (b :: bs) ++ rest5) acc6 s7 s8 s9) =
        some (uCfg (some ul35) (v1, v21, none) [] s1 s2 s3 s4
          (delimit bs ++ rest5) (b :: true :: acc6) s7 s8 s9) := by
      change some (TM2.stepAux (uProg ul35) (v1, v21, none) _) = _
      simp only [uProg, ul35, delimit, zc, TM2.stepAux, mkUStk,
        z2, z3, z1, z8, cond_true,
        upd_u5, upd_u6]; rfl
    have htr := (RIn.single h1).trans (ih (b :: true :: acc6))
    simp only [delimit, ze, z7, zc, zb]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul34_loop (v1 v21 : Bool) (s1 s2 s3 s4 s7 s9 : List Bool)
    (k : ℕ) (stks_rem : List (List Bool)) (acc6 : List Bool) :
    RIn uTM.step (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
        (encodeBank stks_rem) acc6 s7 (z0 k true) s9)
      (some (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
        (encodeBank (dropStks stks_rem k)) (skipAcc stks_rem k acc6) s7 [] s9))
      ((encodeBank stks_rem).length + k) := by
  induction k generalizing stks_rem acc6 with
  | zero =>
    rw [dropStks, skipAcc]
    exact (RIn.refl uTM.step _).mono (by omega)
  | succ k ih =>
    cases stks_rem with
    | nil =>
      have h1 : uTM.step (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
            [] acc6 s7 (z0 (k + 1) true) s9) =
          some (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
            [] (false :: acc6) s7 (z0 k true) s9) := by
        change some (TM2.stepAux (uProg ul34) (v1, v21, none) _) = _
        simp only [uProg, ul34, zd, TM2.stepAux, mkUStk, z2,
          z5, z3, z6, z1, cond_true, cond_false,
          upd_u8, upd_u5, upd_u6]; rfl
      have htr := (RIn.single h1).trans (ih [] (false :: acc6))
      rw [dropStks_nil] at htr
      rw [dropStks, skipAcc]
      refine htr.mono ?_
      have henc0 : (encodeBank []).length = 0 := rfl
      rw [henc0]; omega
    | cons s ss =>
      cases s with
      | nil =>
        have h1 : uTM.step (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
              (false :: encodeBank ss) acc6 s7 (z0 (k + 1) true) s9) =
            some (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
              (encodeBank ss) (false :: acc6) s7 (z0 k true) s9) := by
          change some (TM2.stepAux (uProg ul34) (v1, v21, none) _) = _
          simp only [uProg, ul34, zd, TM2.stepAux, mkUStk, z2,
            z3, z1, z8, cond_true, cond_false,
            upd_u8, upd_u5, upd_u6]; rfl
        have htr := (RIn.single h1).trans (ih ss (false :: acc6))
        have hbank : encodeBank ([] :: ss) = false :: encodeBank ss := by simp [encodeBank, delimit]
        rw [hbank, dropStks, skipAcc]
        refine htr.mono ?_
        simp only [z4]
        omega
      | cons b s' =>
        have h1 : uTM.step (uCfg (some ul34) (v1, v21, none) [] s1 s2 s3 s4
              (true :: b :: delimit s' ++ encodeBank ss) acc6 s7 (z0 (k + 1) true) s9) =
            some (uCfg (some ul35) (v1, v21, none) [] s1 s2 s3 s4
              (delimit s' ++ encodeBank ss) (b :: true :: acc6) s7 (z0 k true) s9) := by
          change some (TM2.stepAux (uProg ul34) (v1, v21, none) _) = _
          simp only [uProg, ul34, zd, TM2.stepAux, mkUStk, z2,
            z3, z1, z8, cond_true, upd_u8, upd_u5, upd_u6]; rfl
        have h35 := u_ul35_skip v1 v21 s1 s2 s3 s4 s' (encodeBank ss) (b :: true :: acc6)
          s7 (z0 k true) s9
        have hih := ih ss ((delimit s').reverse ++ b :: true :: acc6)
        have hc := ((RIn.single h1).trans h35).trans hih
        have hbank : encodeBank ((b :: s') :: ss) = true :: b :: delimit s' ++ encodeBank ss := by
          simp [encodeBank, delimit]
        rw [hbank, dropStks, skipAcc]
        have hrev : (delimit s').reverse ++ b :: true :: acc6 = (delimit (b :: s')).reverse ++ acc6 := by
          simp [delimit, ze, z7]
        rw [hrev] at hc
        refine hc.mono ?_
        simp only [z4, zf, length_delimit]
        omega

private lemma u_ul36 (s1 s4 s5 s6 s7 : List Bool) :
    RIn uTM.step (uCfg (some ul36) uInitVar [] s1 [] [] s4 s5 s6 s7 [] [])
      (some (uCfg (some ul16) uInitVar [] s1 [] [] s4 (s6.reverse ++ s5) [] s7 [] []))
      (s6.length + 1) := by
  induction s6 generalizing s5 with
  | nil =>
    refine RIn.single ?_
    change some (TM2.stepAux (uProg ul36) uInitVar _) = _
    simp only [uProg, ul36, TM2.stepAux, mkUStk, z5, z6,
      z1, cond_false, upd_u6]; rfl
  | cons b xs ih =>
    have h1 : uTM.step (uCfg (some ul36) uInitVar [] s1 [] [] s4 s5 (b :: xs) s7 [] []) =
        some (uCfg (some ul36) uInitVar [] s1 [] [] s4 (b :: s5) xs s7 [] []) := by
      change some (TM2.stepAux (uProg ul36) uInitVar _) = _
      simp only [uProg, ul36, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u6, upd_u5]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s5))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)

private lemma u_ul37 (s1 s2 s3 s4 s5 s6 s7 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul37) uInitVar [] s1 s2 s3 s4 s5 s6 s7 [] s9)
      (some (uCfg (some ul36) uInitVar [] s1 [] [] s4 s5 s6 (s2.reverse ++ s7) [] []))
      (s2.length + s3.length + s9.length + 1) := by
  induction s2 generalizing s7 with
  | cons b s2' ih =>
    have h1 : uTM.step (uCfg (some ul37) uInitVar [] s1 (b :: s2') s3 s4 s5 s6 s7 [] s9) =
        some (uCfg (some ul37) uInitVar [] s1 s2' s3 s4 s5 s6 (b :: s7) [] s9) := by
      change some (TM2.stepAux (uProg ul37) uInitVar _) = _
      simp only [uProg, ul37, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u2, upd_u7]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s7))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)
  | nil =>
    induction s3 with
    | cons c3 s3' ih =>
      have h1 : uTM.step (uCfg (some ul37) uInitVar [] s1 [] (c3 :: s3') s4 s5 s6 s7 [] s9) =
          some (uCfg (some ul37) uInitVar [] s1 [] s3' s4 s5 s6 s7 [] s9) := by
        change some (TM2.stepAux (uProg ul37) uInitVar _) = _
        simp only [uProg, ul37, TM2.stepAux, mkUStk, z5, z2,
          z6, z3, z1, cond_false, cond_true, upd_u2, upd_u3]; rfl
      exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
    | nil =>
      induction s9 with
      | cons c9 s9' ih =>
        have h1 : uTM.step (uCfg (some ul37) uInitVar [] s1 [] [] s4 s5 s6 s7 [] (c9 :: s9')) =
            some (uCfg (some ul37) uInitVar [] s1 [] [] s4 s5 s6 s7 [] s9') := by
          change some (TM2.stepAux (uProg ul37) uInitVar _) = _
          simp only [uProg, ul37, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, cond_false, cond_true,
            upd_u2, upd_u3, upd_u9]; rfl
        exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
      | nil =>
        refine RIn.single ?_
        change some (TM2.stepAux (uProg ul37) uInitVar _) = _
        simp only [uProg, ul37, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u2, upd_u3, upd_u9, zl, zb]; rfl

private lemma u_ul38 (s1 s2 s3 s4 s5 s6 s7 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul38) uInitVar [] s1 s2 s3 s4 s5 s6 s7 [] s9)
      (some (uCfg (some ul36) uInitVar [] s1 [] [] s4 s5 s6 (s3.reverse ++ s7) [] []))
      (s2.length + s3.length + s9.length + 1) := by
  induction s3 generalizing s7 with
  | cons b s3' ih =>
    have h1 : uTM.step (uCfg (some ul38) uInitVar [] s1 s2 (b :: s3') s4 s5 s6 s7 [] s9) =
        some (uCfg (some ul38) uInitVar [] s1 s2 s3' s4 s5 s6 (b :: s7) [] s9) := by
      change some (TM2.stepAux (uProg ul38) uInitVar _) = _
      simp only [uProg, ul38, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u3, upd_u7]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s7))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)
  | nil =>
    induction s2 with
    | cons c2 s2' ih =>
      have h1 : uTM.step (uCfg (some ul38) uInitVar [] s1 (c2 :: s2') [] s4 s5 s6 s7 [] s9) =
          some (uCfg (some ul38) uInitVar [] s1 s2' [] s4 s5 s6 s7 [] s9) := by
        change some (TM2.stepAux (uProg ul38) uInitVar _) = _
        simp only [uProg, ul38, TM2.stepAux, mkUStk, z5, z2,
          z6, z3, z1, cond_false, cond_true, upd_u3, upd_u2]; rfl
      exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
    | nil =>
      induction s9 with
      | cons c9 s9' ih =>
        have h1 : uTM.step (uCfg (some ul38) uInitVar [] s1 [] [] s4 s5 s6 s7 [] (c9 :: s9')) =
            some (uCfg (some ul38) uInitVar [] s1 [] [] s4 s5 s6 s7 [] s9') := by
          change some (TM2.stepAux (uProg ul38) uInitVar _) = _
          simp only [uProg, ul38, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, cond_false, cond_true,
            upd_u3, upd_u2, upd_u9]; rfl
        exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
      | nil =>
        refine RIn.single ?_
        change some (TM2.stepAux (uProg ul38) uInitVar _) = _
        simp only [uProg, ul38, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u3, upd_u2, upd_u9, zl, zb]; rfl

private lemma u_ul39 (s1 s2 s3 s4 s5 s6 s7 s9 : List Bool) :
    RIn uTM.step (uCfg (some ul39) uInitVar [] s1 s2 s3 s4 s5 s6 s7 [] s9)
      (some (uCfg (some ul36) uInitVar [] s1 [] [] s4 s5 s6 (s9.reverse ++ s7) [] []))
      (s2.length + s3.length + s9.length + 1) := by
  induction s9 generalizing s7 with
  | cons b s9' ih =>
    have h1 : uTM.step (uCfg (some ul39) uInitVar [] s1 s2 s3 s4 s5 s6 s7 [] (b :: s9')) =
        some (uCfg (some ul39) uInitVar [] s1 s2 s3 s4 s5 s6 (b :: s7) [] s9') := by
      change some (TM2.stepAux (uProg ul39) uInitVar _) = _
      simp only [uProg, ul39, TM2.stepAux, mkUStk, z2, z3,
        z1, z8, cond_true, upd_u9, upd_u7]; rfl
    have htr := (RIn.single h1).trans (ih (b :: s7))
    simp only [ze, z7, za]
    exact htr.mono (by simp only [z4]; omega)
  | nil =>
    induction s2 with
    | cons c2 s2' ih =>
      have h1 : uTM.step (uCfg (some ul39) uInitVar [] s1 (c2 :: s2') s3 s4 s5 s6 s7 [] []) =
          some (uCfg (some ul39) uInitVar [] s1 s2' s3 s4 s5 s6 s7 [] []) := by
        change some (TM2.stepAux (uProg ul39) uInitVar _) = _
        simp only [uProg, ul39, TM2.stepAux, mkUStk, z5, z2,
          z6, z3, z1, cond_false, cond_true, upd_u9, upd_u2]; rfl
      exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
    | nil =>
      induction s3 with
      | cons c3 s3' ih =>
        have h1 : uTM.step (uCfg (some ul39) uInitVar [] s1 [] (c3 :: s3') s4 s5 s6 s7 [] []) =
            some (uCfg (some ul39) uInitVar [] s1 [] s3' s4 s5 s6 s7 [] []) := by
          change some (TM2.stepAux (uProg ul39) uInitVar _) = _
          simp only [uProg, ul39, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, cond_false, cond_true,
            upd_u9, upd_u2, upd_u3]; rfl
        exact ((RIn.single h1).trans ih).mono (by simp only [z4]; omega)
      | nil =>
        refine RIn.single ?_
        change some (TM2.stepAux (uProg ul39) uInitVar _) = _
        simp only [uProg, ul39, TM2.stepAux, mkUStk, z5, z6,
          z1, cond_false, upd_u9, upd_u2, upd_u3, zl, zb]; rfl

private lemma u_ul34_push (b : Bool) (s1 s4 s7 : List Bool) (stks : List (List Bool)) (k : ℕ) :
    RIn uTM.step (uCfg (some ul34) (false, b, none) [] s1 [] [] s4
        (encodeBank stks) [] s7 (z0 k true) [])
      (some (uCfg (some ul16) uInitVar [] s1 [] [] s4 (encodeBank (pushStk stks k b)) [] s7 [] []))
      (2 * (encodeBank stks).length + 2 * k + 3) := by
  have hloop := u_ul34_loop false b s1 [] [] s4 s7 [] k stks []
  have hlen := skipAcc_len_bound stks k []
  rw [zh, x6] at hlen
  have hstep : uTM.step (uCfg (some ul34) (false, b, none) [] s1 [] [] s4
        (encodeBank (dropStks stks k)) (skipAcc stks k []) s7 [] []) =
      some (uCfg (some ul36) uInitVar [] s1 [] [] s4
        (encodeBank (pushStk (dropStks stks k) 0 b)) (skipAcc stks k []) s7 [] []) := by
    cases hd : dropStks stks k with
    | nil =>
      change some (TM2.stepAux (uProg ul34) (false, b, none) _) = _
      simp only [uProg, ul34, encodeBank, x8, x9, pushStk,
        TM2.stepAux, mkUStk, z5, z6, z1, cond_false, upd_u8, upd_u5]; rfl
    | cons s0 ss =>
      have hne : encodeBank (s0 :: ss) ≠ [] := by cases s0 <;> simp [encodeBank, delimit]
      obtain ⟨hd0, tl0, hhd⟩ := List.exists_cons_of_ne_nil hne
      change some (TM2.stepAux (uProg ul34) (false, b, none) _) = _
      simp only [uProg, ul34, pushStk]
      have hbk : encodeBank ((b :: s0) :: ss) = true :: b :: encodeBank (s0 :: ss) := by
        simp [encodeBank, delimit]
      rw [hbk, hhd]
      simp only [TM2.stepAux, mkUStk, z5, z2, z6,
        z1, cond_false, cond_true, upd_u8, upd_u5]; rfl
  have hrest := u_ul36 s1 s4 (encodeBank (pushStk (dropStks stks k) 0 b)) (skipAcc stks k []) s7
  rw [skipAcc_restore_push, zl, zb] at hrest
  exact ((hloop.trans (RIn.single hstep)).trans hrest).mono (by omega)

private lemma u_ul34_pop (s1 s4 : List Bool) (stks : List (List Bool)) (k onE onF onT : ℕ) :
    let res := popStk stks k
    let nextPc := match res.1 with | none => onE | some false => onF | some true => onT
    RIn uTM.step (uCfg (some ul34) (true, false, none) [] s1
        (z0 onE true) (z0 onF true) s4
        (encodeBank stks) [] [] (z0 k true) (z0 onT true))
      (some (uCfg (some ul16) uInitVar [] s1 [] [] s4
        (encodeBank res.2) [] (z0 nextPc true) [] []))
      (2 * (encodeBank stks).length + 2 * k + onE + onF + onT + 4) := by
  have hloop := u_ul34_loop true false s1 (z0 onE true) (z0 onF true) s4
    [] (z0 onT true) k stks []
  have hlen := skipAcc_len_bound stks k []
  rw [zh, x6] at hlen
  have hfst : (popStk (dropStks stks k) 0).1 = (popStk stks k).1 := popStk_dropStks_fst stks k
  cases hdrop : dropStks stks k with
  | nil =>
    have hres_none : (popStk stks k).1 = none := by rw [← hfst, hdrop]; rfl
    have hstep : uTM.step (uCfg (some ul34) (true, false, none) [] s1
          (z0 onE true) (z0 onF true) s4
          (encodeBank (dropStks stks k)) (skipAcc stks k []) [] [] (z0 onT true)) =
        some (uCfg (some ul37) uInitVar [] s1
          (z0 onE true) (z0 onF true) s4
          (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] []
          (z0 onT true)) := by
      rw [hdrop]
      change some (TM2.stepAux (uProg ul34) (true, false, none) _) = _
      simp only [uProg, ul34, encodeBank, x8, x9, popStk,
        TM2.stepAux, mkUStk, z5, z6, z1, cond_true, cond_false,
        upd_u8, upd_u5]; rfl
    have h37 := u_ul37 s1 (z0 onE true) (z0 onF true) s4
      (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] (z0 onT true)
    rw [xp, zg] at h37
    have h36 := u_ul36 s1 s4 (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k [])
      (z0 onE true)
    rw [skipAcc_restore_pop, zl, zb] at h36
    simp only [hres_none]
    refine (((hloop.trans (RIn.single hstep)).trans h37).trans h36).mono ?_
    simp only [zo]; omega
  | cons s0 ss =>
    cases s0 with
    | nil =>
      have hres_none : (popStk stks k).1 = none := by rw [← hfst, hdrop]; rfl
      have hstep : uTM.step (uCfg (some ul34) (true, false, none) [] s1
            (z0 onE true) (z0 onF true) s4
            (encodeBank (dropStks stks k)) (skipAcc stks k []) [] [] (z0 onT true)) =
          some (uCfg (some ul37) uInitVar [] s1
            (z0 onE true) (z0 onF true) s4
            (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] []
            (z0 onT true)) := by
        rw [hdrop]
        change some (TM2.stepAux (uProg ul34) (true, false, none) _) = _
        simp only [uProg, ul34, encodeBank, x3, x4, delimit,
          za, popStk, TM2.stepAux, mkUStk, z5, z2,
          z6, z3, z1, z8, cond_true, cond_false,
          upd_u8, upd_u5]; rfl
      have h37 := u_ul37 s1 (z0 onE true) (z0 onF true) s4
        (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] (z0 onT true)
      rw [xp, zg] at h37
      have h36 := u_ul36 s1 s4 (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k [])
        (z0 onE true)
      rw [skipAcc_restore_pop, zl, zb] at h36
      simp only [hres_none]
      refine (((hloop.trans (RIn.single hstep)).trans h37).trans h36).mono ?_
      simp only [zo]; omega
    | cons b s0' =>
      have hres_some : (popStk stks k).1 = some b := by rw [← hfst, hdrop]; rfl
      cases b with
      | false =>
        have hstep : uTM.step (uCfg (some ul34) (true, false, none) [] s1
              (z0 onE true) (z0 onF true) s4
              (encodeBank (dropStks stks k)) (skipAcc stks k []) [] [] (z0 onT true)) =
            some (uCfg (some ul38) uInitVar [] s1
              (z0 onE true) (z0 onF true) s4
              (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] []
              (z0 onT true)) := by
          rw [hdrop]
          change some (TM2.stepAux (uProg ul34) (true, false, none) _) = _
          simp only [uProg, ul34, encodeBank, x3, x4, delimit,
            zc, popStk, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, z8, cond_true, cond_false,
            upd_u8, upd_u5]; rfl
        have h38 := u_ul38 s1 (z0 onE true) (z0 onF true) s4
          (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] (z0 onT true)
        rw [xp, zg] at h38
        have h36 := u_ul36 s1 s4 (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k [])
          (z0 onF true)
        rw [skipAcc_restore_pop, zl, zb] at h36
        simp only [hres_some]
        refine (((hloop.trans (RIn.single hstep)).trans h38).trans h36).mono ?_
        simp only [zo]; omega
      | true =>
        have hstep : uTM.step (uCfg (some ul34) (true, false, none) [] s1
              (z0 onE true) (z0 onF true) s4
              (encodeBank (dropStks stks k)) (skipAcc stks k []) [] [] (z0 onT true)) =
            some (uCfg (some ul39) uInitVar [] s1
              (z0 onE true) (z0 onF true) s4
              (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] []
              (z0 onT true)) := by
          rw [hdrop]
          change some (TM2.stepAux (uProg ul34) (true, false, none) _) = _
          simp only [uProg, ul34, encodeBank, x3, x4, delimit,
            zc, popStk, TM2.stepAux, mkUStk, z5, z2,
            z6, z3, z1, z8, cond_true, cond_false,
            upd_u8, upd_u5]; rfl
        have h39 := u_ul39 s1 (z0 onE true) (z0 onF true) s4
          (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k []) [] (z0 onT true)
        rw [xp, zg] at h39
        have h36 := u_ul36 s1 s4 (encodeBank (popStk (dropStks stks k) 0).2) (skipAcc stks k [])
          (z0 onT true)
        rw [skipAcc_restore_pop, zl, zb] at h36
        simp only [hres_some]
        refine (((hloop.trans (RIn.single hstep)).trans h39).trans h36).mono ?_
        simp only [zo]; omega

/- ### Full `rawRun` Simulation Lemma -/

private lemma u_rawRun (progBits s4 : List Bool) (pc : ℕ) (stks : List (List Bool))
    (hpc : pc ≤ progBits.length) :
    RIn uTM.step (uCfg (some ul16) uInitVar [] progBits [] [] s4 (encodeBank stks) []
        (z0 pc true) [] [])
      (some (haltList uTM [rawRun progBits s4.length pc stks]))
      ((s4.length + 1) * (2 * (encodeBank stks).length + 2 * s4.length * (progBits.length + 3) +
        15 * progBits.length + 40)) := by
  induction s4 generalizing pc stks with
  | nil =>
    have h1 : uTM.step (uCfg (some ul16) uInitVar [] progBits [] [] [] (encodeBank stks) []
          (z0 pc true) [] []) =
        some (uCfg (some ul40) uInitVar [] progBits [] [] [] (encodeBank stks) []
          (z0 pc true) [] []) := by
      change some (TM2.stepAux (uProg ul16) uInitVar _) = _
      simp only [uProg, TM2.stepAux, mkUStk, z5, z6,
        z1, cond_false, upd_u4]; rfl
    simp only [zh, rawRun]
    refine ((RIn.single h1).trans
      (u_abort uInitVar [] progBits [] [] [] (encodeBank stks) [] (z0 pc true) [] [])).mono ?_
    simp only [zh, zo]; omega
  | cons bf fuel ih =>
    have h1 : uTM.step (uCfg (some ul16) uInitVar [] progBits [] [] (bf :: fuel) (encodeBank stks) []
          (z0 pc true) [] []) =
        some (uCfg (some ul17) uInitVar [] progBits [] [] fuel (encodeBank stks) []
          (z0 pc true) [] []) := by
      change some (TM2.stepAux (uProg ul16) uInitVar _) = _
      simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
        z1, cond_true, upd_u4]; rfl
    simp only [z4, rawRun]
    let M := 2 * (encodeBank stks).length + 2 * (fuel.length + 1) * (progBits.length + 3) +
      15 * progBits.length + 40
    have hM_mul : ∀ A B, A ≤ M → B ≤ (fuel.length + 1) * M → A + B ≤ (fuel.length + 2) * M := by
      intro A B hA hB
      have : M + (fuel.length + 1) * M = (fuel.length + 2) * M := by ring
      omega
    have hM_one : ∀ A, A ≤ M → A ≤ (fuel.length + 2) * M := by
      intro A hA
      have : M ≤ (fuel.length + 2) * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    have hf_le : fuel.length ≤ 2 * (fuel.length + 1) * (progBits.length + 3) := by
      have hpos : 0 < progBits.length + 3 := by omega
      have hmul : 2 * (fuel.length + 1) ≤ 2 * (fuel.length + 1) * (progBits.length + 3) :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    rcases hfb : fetchBlock progBits pc with _ | _ | blk
    · have h17 := u_ul17_none progBits [] fuel stks pc hfb
      refine ((RIn.single h1).trans h17).mono (hM_one _ ?_)
      simp only [zh]; dsimp [M]; omega
    · have h17 := u_ul17_some_none progBits [] fuel stks pc hfb
      refine ((RIn.single h1).trans h17).mono (hM_one _ ?_)
      simp only [zh]; dsimp [M]; omega
    · have h17 := u_ul17_some_some progBits progBits [] fuel stks pc blk (by simp) hfb
      have hblk_le : blk.length ≤ progBits.length := by
        clear h1 h17 ih hpc M hM_mul hM_one hf_le
        induction pc generalizing progBits with
        | zero =>
          cases progBits with
          | nil => simp [fetchBlock] at hfb
          | cons hd tl =>
            simp only [fetchBlock, xb] at hfb
            rcases hfb with ⟨⟨b', r'⟩, hund, hblk⟩
            have hbeq : b' = blk := qw hblk
            subst b'
            have hs1 := eq_delimit_append_of_undelimit (hd :: tl) blk r' hund
            have hl := congrArg xn hs1
            simp only [zf, length_delimit] at hl
            omega
        | succ pc ihp =>
          cases progBits with
          | nil => simp [fetchBlock] at hfb
          | cons hd tl =>
            simp only [fetchBlock, q0] at hfb
            rcases hfb with ⟨⟨b0, r0⟩, hund, hfb'⟩
            have hs1 := eq_delimit_append_of_undelimit (hd :: tl) b0 r0 hund
            have hl := congrArg xn hs1
            simp only [zf, length_delimit] at hl
            have hle := ihp r0 hfb'
            omega
      cases blk with
      | nil =>
        have h22 : uTM.step (uCfg (some ul22) uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []) =
            some (uCfg (some ul40) uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []) := by
          change some (TM2.stepAux (uProg ul22) uInitVar _) = _
          simp only [uProg, TM2.stepAux, mkUStk, z5, z6,
            z1, cond_false, upd_u0]; rfl
        refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans
          (u_abort uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []))).mono (hM_one _ ?_)
        simp only [zh] at h17 ⊢; dsimp [M]; omega
      | cons b0 blk1 =>
        cases blk1 with
        | nil =>
          have h22 : uTM.step (uCfg (some ul22) uInitVar [b0] progBits [] [] fuel (encodeBank stks) [] [] [] []) =
              some (uCfg (some ul40) uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []) := by
            cases b0 <;> (
              change some (TM2.stepAux (uProg ul22) uInitVar _) = _
              simp only [uProg, TM2.stepAux, mkUStk, z2, z5,
                z3, z6, z1, z8, cond_true, cond_false, upd_u0]; rfl)
          have hchain := (((RIn.single h1).trans h17).trans ((RIn.single h22).trans
            (u_abort uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []))).mono
            (hM_one _ (by simp only [zh, z4] at h17 hblk_le ⊢; dsimp [M]; omega))
          cases b0 <;> exact hchain
        | cons b1 blk2 =>
          cases b0 with
          | false =>
            cases b1 with
            | false =>
              have h22 : uTM.step (uCfg (some ul22) uInitVar (false :: false :: blk2) progBits [] [] fuel
                    (encodeBank stks) [] [] [] []) =
                  some (uCfg (some ul32) uInitVar blk2 progBits [] [] fuel (encodeBank stks) [] [] [] []) := by
                change some (TM2.stepAux (uProg ul22) uInitVar _) = _
                simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
                  z1, z8, cond_true, cond_false, upd_u0]; rfl
              have h32 := u_readOut32 blk2 progBits [] [] fuel [] [] [] [] stks
              refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans h32)).mono (hM_one _ ?_)
              simp only [z4, zh] at h17 hblk_le ⊢; dsimp [M]; omega
            | true =>
              have h22 : uTM.step (uCfg (some ul22) uInitVar (false :: true :: blk2) progBits [] [] fuel
                    (encodeBank stks) [] [] [] []) =
                  some (uCfg (some ul23) uInitVar blk2 progBits [] [] fuel (encodeBank stks) [] [] [] []) := by
                change some (TM2.stepAux (uProg ul22) uInitVar _) = _
                simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
                  z1, z8, cond_true, cond_false, upd_u0]; rfl
              rcases hdu : decodeUnary blk2 with _ | ⟨next, rest2⟩
              · have h23 := u_ul23_none blk2 progBits fuel (encodeBank stks) [] hdu
                simp only [decodeInstr, hdu, qd]
                refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans h23)).mono (hM_one _ ?_)
                simp only [z4, zh] at h17 hblk_le ⊢; dsimp [M]; omega
              · have hlen := decodeUnary_len hdu
                have hblk2 := eq_unary_append_of_decodeUnary blk2 next rest2 hdu
                have hnext_le : next ≤ progBits.length := by simp at hblk_le; omega
                have h23 := u_ul23_some next rest2 progBits fuel (encodeBank stks) 0
                rw [← hblk2, xo] at h23
                have h24 := u_ul24 rest2 progBits fuel (encodeBank stks) (z0 next true)
                have hih := ih next stks hnext_le
                simp only [decodeInstr, hdu, xl]
                have hc := ((((RIn.single h1).trans h17).trans (RIn.single h22)).trans
                  (h23.trans h24)).trans hih
                have hmul_rhs : 2 * (encodeBank stks).length +
                    2 * fuel.length * (progBits.length + 3) + 15 * progBits.length + 40 ≤ M := by
                  dsimp [M]
                  have h2mul : 2 * (fuel.length + 1) * (progBits.length + 3) =
                      2 * fuel.length * (progBits.length + 3) + 2 * (progBits.length + 3) := by ring
                  omega
                refine hc.mono (hM_mul _ _ ?_ (x0 (fuel.length + 1) hmul_rhs))
                simp only [z4] at h17 hblk_le ⊢; dsimp [M]; omega
          | true =>
            cases b1 with
            | false =>
              cases blk2 with
              | nil =>
                have h22 : uTM.step (uCfg (some ul22) uInitVar [true, false] progBits [] [] fuel
                      (encodeBank stks) [] [] [] []) =
                    some (uCfg (some ul40) uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []) := by
                  change some (TM2.stepAux (uProg ul22) uInitVar _) = _
                  simp only [uProg, TM2.stepAux, mkUStk, z2, z5,
                    z3, z6, z1, z8, cond_true, cond_false,
                    upd_u0]; rfl
                refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans
                  (u_abort uInitVar [] progBits [] [] fuel (encodeBank stks) [] [] [] []))).mono (hM_one _ ?_)
                simp only [zh, z4] at h17 hblk_le ⊢; dsimp [M]; omega
              | cons bPush blk3 =>
                have h22 : uTM.step (uCfg (some ul22) uInitVar (true :: false :: bPush :: blk3) progBits
                      [] [] fuel (encodeBank stks) [] [] [] []) =
                    some (uCfg (some ul25) (false, bPush, none) blk3 progBits [] [] fuel
                      (encodeBank stks) [] [] [] []) := by
                  change some (TM2.stepAux (uProg ul22) uInitVar _) = _
                  simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
                    z1, z8, cond_true, cond_false, upd_u0]; rfl
                rcases hdu1 : decodeUnary blk3 with _ | ⟨k, rest3⟩
                · have h25 := u_ul25_none false bPush blk3 progBits fuel (encodeBank stks) [] hdu1
                  simp only [decodeInstr, hdu1, xy]
                  refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans h25)).mono (hM_one _ ?_)
                  simp only [z4, zh] at h17 hblk_le ⊢; dsimp [M]; omega
                · have hlen1 := decodeUnary_len hdu1
                  have hblk3 := eq_unary_append_of_decodeUnary blk3 k rest3 hdu1
                  have h25 := u_ul25_some false bPush k rest3 progBits fuel (encodeBank stks) 0
                  rw [← hblk3, xo] at h25
                  rcases hdu2 : decodeUnary rest3 with _ | ⟨next, rest4⟩
                  · have h26 := u_ul26_none false bPush rest3 progBits fuel (encodeBank stks) []
                      (z0 k true) hdu2
                    simp only [decodeInstr, hdu1, xg, hdu2, qd]
                    refine (((((RIn.single h1).trans h17).trans (RIn.single h22)).trans h25).trans
                      h26).mono (hM_one _ ?_)
                    simp only [z4, zh, zo] at h17 hblk_le ⊢
                    dsimp [M]; omega
                  · have hlen2 := decodeUnary_len hdu2
                    have hrest3 := eq_unary_append_of_decodeUnary rest3 next rest4 hdu2
                    have hk_le : k ≤ progBits.length := by simp at hblk_le; omega
                    have hnext_le : next ≤ progBits.length := by simp at hblk_le; omega
                    have h26 := u_ul26_some false bPush next rest4 progBits fuel (encodeBank stks)
                      (z0 k true) 0
                    rw [← hrest3, xo] at h26
                    have h31 := u_ul31 false bPush rest4 progBits [] [] fuel (encodeBank stks)
                      (z0 next true) (z0 k true) []
                    have h34 := u_ul34_push bPush progBits fuel (z0 next true) stks k
                    have hih := ih next (pushStk stks k bPush) hnext_le
                    have hpush_len := encodeBank_push_len stks k bPush
                    have hmul_rhs : 2 * (encodeBank (pushStk stks k bPush)).length +
                        2 * fuel.length * (progBits.length + 3) + 15 * progBits.length + 40 ≤ M := by
                      dsimp [M]
                      have h2mul : 2 * (fuel.length + 1) * (progBits.length + 3) =
                          2 * fuel.length * (progBits.length + 3) + 2 * (progBits.length + 3) := by ring
                      omega
                    simp only [decodeInstr, hdu1, xg, hdu2, xl]
                    have hc := (((((((RIn.single h1).trans h17).trans (RIn.single h22)).trans
                      h25).trans h26).trans h31).trans h34).trans hih
                    refine hc.mono (hM_mul _ _ ?_ (x0 (fuel.length + 1) hmul_rhs))
                    simp only [z4] at h17 hblk_le ⊢; dsimp [M]; omega
            | true =>
              have h22 : uTM.step (uCfg (some ul22) uInitVar (true :: true :: blk2) progBits [] [] fuel
                    (encodeBank stks) [] [] [] []) =
                  some (uCfg (some ul27) (true, false, none) blk2 progBits [] [] fuel
                    (encodeBank stks) [] [] [] []) := by
                change some (TM2.stepAux (uProg ul22) uInitVar _) = _
                simp only [uProg, TM2.stepAux, mkUStk, z2, z3,
                  z1, z8, cond_true, upd_u0]; rfl
              rcases hdu1 : decodeUnary blk2 with _ | ⟨k, r1⟩
              · have h27 := u_ul27_none true false blk2 progBits fuel (encodeBank stks) [] hdu1
                simp only [decodeInstr, hdu1, xy]
                refine (((RIn.single h1).trans h17).trans ((RIn.single h22).trans h27)).mono (hM_one _ ?_)
                simp only [z4, zh] at h17 hblk_le ⊢; dsimp [M]; omega
              · have hlen1 := decodeUnary_len hdu1
                have hblk2 := eq_unary_append_of_decodeUnary blk2 k r1 hdu1
                have h27 := u_ul27_some true false k r1 progBits fuel (encodeBank stks) 0
                rw [← hblk2, xo] at h27
                rcases hdu2 : decodeUnary r1 with _ | ⟨onE, r2⟩
                · have h28 := u_ul28_none true false r1 progBits [] fuel (encodeBank stks)
                    (z0 k true) hdu2
                  simp only [decodeInstr, hdu1, xg, hdu2, xy]
                  refine (((((RIn.single h1).trans h17).trans (RIn.single h22)).trans h27).trans
                    h28).mono (hM_one _ ?_)
                  simp only [z4, zh, zo] at h17 hblk_le ⊢
                  dsimp [M]; omega
                · have hlen2 := decodeUnary_len hdu2
                  have hr1 := eq_unary_append_of_decodeUnary r1 onE r2 hdu2
                  have h28 := u_ul28_some true false onE r2 progBits fuel (encodeBank stks)
                    (z0 k true) 0
                  rw [← hr1, xo] at h28
                  rcases hdu3 : decodeUnary r2 with _ | ⟨onF, r3⟩
                  · have h29 := u_ul29_none true false r2 progBits (z0 onE true) [] fuel
                      (encodeBank stks) (z0 k true) hdu3
                    simp only [decodeInstr, hdu1, xg, hdu2, hdu3, xy]
                    refine ((((((RIn.single h1).trans h17).trans (RIn.single h22)).trans h27).trans
                      h28).trans h29).mono (hM_one _ ?_)
                    simp only [z4, zh, zo] at h17 hblk_le ⊢
                    dsimp [M]; omega
                  · have hlen3 := decodeUnary_len hdu3
                    have hr2 := eq_unary_append_of_decodeUnary r2 onF r3 hdu3
                    have h29 := u_ul29_some true false onF r3 progBits (z0 onE true)
                      fuel (encodeBank stks) (z0 k true) 0
                    rw [← hr2, xo] at h29
                    rcases hdu4 : decodeUnary r3 with _ | ⟨onT, r4⟩
                    · have h30 := u_ul30_none true false r3 progBits (z0 onE true)
                        (z0 onF true) fuel (encodeBank stks) (z0 k true) [] hdu4
                      simp only [decodeInstr, hdu1, xg, hdu2, hdu3, hdu4, qd]
                      refine (((((((RIn.single h1).trans h17).trans (RIn.single h22)).trans h27).trans
                        h28).trans h29).trans h30).mono (hM_one _ ?_)
                      simp only [z4, zh, zo] at h17 hblk_le ⊢
                      dsimp [M]; omega
                    · have hlen4 := decodeUnary_len hdu4
                      have hr3 := eq_unary_append_of_decodeUnary r3 onT r4 hdu4
                      have hk_le : k ≤ progBits.length := by simp at hblk_le; omega
                      have honE_le : onE ≤ progBits.length := by simp at hblk_le; omega
                      have honF_le : onF ≤ progBits.length := by simp at hblk_le; omega
                      have honT_le : onT ≤ progBits.length := by simp at hblk_le; omega
                      have h30 := u_ul30_some true false onT r4 progBits (z0 onE true)
                        (z0 onF true) fuel (encodeBank stks) (z0 k true) 0
                      rw [← hr3, xo] at h30
                      have h31 := u_ul31 true false r4 progBits (z0 onE true)
                        (z0 onF true) fuel (encodeBank stks) [] (z0 k true)
                        (z0 onT true)
                      have h34 := u_ul34_pop progBits fuel stks k onE onF onT
                      dsimp only at h34
                      have hpop_len := encodeBank_pop_len stks k
                      let nextPc := match (popStk stks k).1 with
                        | none => onE | some false => onF | some true => onT
                      have hnext_le : nextPc ≤ progBits.length := by
                        cases hpop : (popStk stks k).1 with
                        | none => simpa [nextPc, hpop] using honE_le
                        | some b => cases b <;> simpa [nextPc, hpop] using (by assumption)
                      have hih := ih nextPc (popStk stks k).2 hnext_le
                      have hmul_rhs : 2 * (encodeBank (popStk stks k).2).length +
                          2 * fuel.length * (progBits.length + 3) + 15 * progBits.length + 40 ≤ M := by
                        dsimp [M]
                        have h2mul : 2 * (fuel.length + 1) * (progBits.length + 3) =
                            2 * fuel.length * (progBits.length + 3) + 2 * (progBits.length + 3) := by ring
                        omega
                      simp only [decodeInstr, hdu1, xg, hdu2, hdu3, hdu4, xl]
                      have hraw_eq : rawRun progBits fuel.length nextPc (popStk stks k).2 =
                          match (popStk stks k).1 with
                          | none => rawRun progBits fuel.length onE (popStk stks k).2
                          | some false => rawRun progBits fuel.length onF (popStk stks k).2
                          | some true => rawRun progBits fuel.length onT (popStk stks k).2 := by
                        dsimp only [nextPc]
                        cases (popStk stks k).1 with
                        | none => rfl
                        | some b => cases b <;> rfl
                      rw [← hraw_eq]
                      have hc := (((((((((RIn.single h1).trans h17).trans (RIn.single h22)).trans
                        h27).trans h28).trans h29).trans h30).trans h31).trans h34).trans hih
                      refine hc.mono (hM_mul _ _ ?_ ?_)
                      · simp only [z4] at h17 hblk_le ⊢; dsimp [M]; omega
                      · exact x0 (fuel.length + 1) hmul_rhs

end UTMLemmas

theorem isPolyTime_U : IsPolyTime U := by
  let timePoly : Polynomial ℕ :=
    zt 4 * x1 ^ 3 + zt 40 * x1 ^ 2 +
      zt 200 * x1 + zt 200
  have hout : ∀ zy : List Bool × List Bool,
      Nonempty (TM2OutputsInTime uTM
        (xa (Equiv.refl Bool).invFun (bitEncode zy))
        (some (xa (Equiv.refl Bool).invFun (bitEncode (U zy))))
        (timePoly.eval (bitEncode zy).length)) := by
    rintro ⟨z, y⟩
    have hinit : initList uTM (bitEncode (z, y)) =
        uCfg (some ul0) uInitVar (delimit (bitEncode z) ++ bitEncode y) [] [] [] [] [] [] [] [] [] := by
      dsimp [initList, uTM, uCfg, bitEncode_pair]
      congr 1; funext i; fin_cases i <;> rfl
    have h0 := u_ul0 z (bitEncode y) []
    rw [zg] at h0
    have h1 := u_ul1 (bitEncode y) [] z.reverse
    rw [zn, zg] at h1
    have h2 := u_ul2 y z []
    rw [zg] at h2
    have h3 := u_ul3 z y.reverse []
    rw [zn, zg] at h3
    have hA := ((h0.trans h1).trans h2).trans h3
    let N := (bitEncode (z, y)).length
    have hz_le : z.length ≤ N := by dsimp [N]; rw [length_bitEncode_pair]; omega
    have hy_le : y.length ≤ N := by dsimp [N]; rw [length_bitEncode_pair]; omega
    have hrun_all : RIn uTM.step (initList uTM (bitEncode (z, y)))
        (some (haltList uTM [U (z, y)])) (timePoly.eval N) := by
      rw [hinit]
      rcases hu1 : undelimit z with _ | ⟨progBits, r1⟩
      · have hpz : parseZ z = none := by simp [parseZ, hu1]
        simp only [U, hpz]
        have h4 := u_ul4_none z [] y hu1
        refine (hA.trans h4).mono ?_
        simp only [timePoly, zm, zz, xk,
          zq, zx, zh, zj]
        nlinarith
      · have hz_eq := eq_delimit_append_of_undelimit z progBits r1 hu1
        have hp_le : progBits.length ≤ z.length := by
          have := congrArg xn hz_eq; simp [length_delimit] at this; omega
        have hr1_le : r1.length ≤ z.length := by
          have := congrArg xn hz_eq; simp [length_delimit] at this; omega
        have h4 := u_ul4_some progBits r1 [] y
        rw [← hz_eq, zg] at h4
        have h5 := u_ul5 [] r1 progBits.reverse y
        rw [zn, zg] at h5
        rcases hu2 : undelimit r1 with _ | ⟨x, r2⟩
        · have hpz : parseZ z = none := by simp [parseZ, hu1, hu2]
          simp only [U, hpz]
          have h6 := u_ul6_none progBits r1 [] y hu2
          refine (((hA.trans h4).trans h5).trans h6).mono ?_
          simp only [timePoly, zm, zz, xk,
            zq, zx, zh, zj]
          nlinarith
        · have hr1_eq := eq_delimit_append_of_undelimit r1 x r2 hu2
          have hx_le : x.length ≤ r1.length := by
            have := congrArg xn hr1_eq; simp [length_delimit] at this; omega
          have hr2_le : r2.length ≤ r1.length := by
            have := congrArg xn hr1_eq; simp [length_delimit] at this; omega
          have h6 := u_ul6_some progBits x r2 [] y
          rw [← hr1_eq, zg] at h6
          have h7 := u_ul7 progBits r2 x.reverse [] y
          rw [zn, zg] at h7
          rcases hu3 : undelimit r2 with _ | ⟨mStr, tStr⟩
          · have hpz : parseZ z = none := by simp [parseZ, hu1, hu2, hu3]
            simp only [U, hpz]
            have h8 := u_ul8_none progBits r2 [] x y hu3
            refine (((((hA.trans h4).trans h5).trans h6).trans h7).trans h8).mono ?_
            simp only [timePoly, zm, zz, xk,
              zq, zx, zh, zj]
            nlinarith
          · have hr2_eq := eq_delimit_append_of_undelimit r2 mStr tStr hu3
            have hm_le : mStr.length ≤ r2.length := by
              have := congrArg xn hr2_eq; simp [length_delimit] at this; omega
            have ht_le : tStr.length ≤ r2.length := by
              have := congrArg xn hr2_eq; simp [length_delimit] at this; omega
            have h8 := u_ul8_some progBits mStr tStr [] x y
            rw [← hr2_eq, zg] at h8
            have h9 := u_ul9 progBits tStr [] mStr.reverse x y
            rw [zg] at h9
            have h10 := u_ul10 progBits [] tStr.reverse mStr.reverse x y
            rw [zn, zg] at h10
            have h11 := u_ul11 progBits [] mStr tStr.reverse x y
            rw [zg] at h11
            have hB := (((((((hA.trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans
              h10).trans h11
            have hpz : parseZ z = some (progBits, x, mStr, tStr) := by
              simp [parseZ, hu1, hu2, hu3]
            simp only [U, hpz]
            by_cases hle : y.length ≤ mStr.length
            · simp only [hle, ↓reduceIte]
              obtain ⟨s3', hs3'_len, h12⟩ := u_ul12_ok progBits x.reverse mStr tStr.reverse [] y hle
              rw [zg] at h12
              have h13 := u_ul13 progBits x.reverse s3' tStr.reverse y.reverse
              have h14 := u_ul14 progBits x.reverse tStr.reverse y.reverse []
              rw [zg, zn] at h14
              have h15 := u_ul15 progBits tStr.reverse x.reverse [] y
              rw [zg, zn] at h15
              have hbank_eq : (delimit (bitEncode x)).flatMap (fun c => [true, c]) ++
                  delimit (bitEncode y) = encodeBank [bitEncode (x, y)] := by
                simp only [encodeBank, x3, x8, x4,
                  x9, zg, bitEncode_pair, delimit_append]
              have hinit_flat : ([true, false] ++ delimit (bitEncode y)) =
                  ((delimit (bitEncode ([] : List Bool))).flatMap (fun c => [true, c]) ++ delimit (bitEncode y)) := by
                simp [bitEncode_list_nil, delimit]
              rw [hinit_flat] at h14
              rw [hbank_eq] at h15
              have hraw := u_rawRun progBits tStr.reverse 0 [bitEncode (x, y)] (Nat.zero_le _)
              rw [zj] at hraw
              have hbank_len : (encodeBank [bitEncode (x, y)]).length ≤ 2 * N + 1 := by
                simp only [encodeBank, x3, x8, x4,
                  x9, zg, length_delimit, length_bitEncode_pair]
                dsimp [N]; rw [length_bitEncode_pair]; omega
              have hC := (((hB.trans h12).trans h13).trans h14).trans h15
              refine (hC.trans hraw).mono ?_
              simp only [zj, timePoly, zm, zz,
                xk, zq, zx]
              have ht_N : tStr.length ≤ N := by omega
              have hp_N : progBits.length ≤ N := by omega
              have hq1 : (tStr.length + 1) * (2 * (encodeBank [bitEncode (x, y)]).length +
                    2 * tStr.length * (progBits.length + 3) + 15 * progBits.length + 40) ≤
                  (N + 1) * (2 * (2 * N + 1) + 2 * N * (N + 3) + 15 * N + 40) := by
                apply qz (by omega)
                have : 2 * tStr.length * (progBits.length + 3) ≤ 2 * N * (N + 3) :=
                  qz (by omega) (by omega)
                omega
              have hq2 : (N + 1) * (2 * (2 * N + 1) + 2 * N * (N + 3) + 15 * N + 40) =
                  2 * N ^ 3 + 27 * N ^ 2 + 67 * N + 42 := by ring
              have h4 : 4 * N ^ 3 + 40 * N ^ 2 + 200 * N + 200 ≥
                  2 * N ^ 3 + 27 * N ^ 2 + 67 * N + 42 + 60 * N + 60 := by omega
              omega
            · simp only [hle, ↓reduceIte]
              have hlt : mStr.length < y.length := Nat.lt_of_not_le hle
              have h12 := u_ul12_fail progBits x.reverse mStr tStr.reverse [] y hlt
              refine (hB.trans h12).mono ?_
              simp only [zj, zh, timePoly, zm,
                zz, xk, zq, zx]
              nlinarith
    obtain ⟨steps, hsteps, heval⟩ := hrun_all
    have heval' : (flip bind uTM.step)^[steps]
        (some (initList uTM (xa (Equiv.refl Bool).invFun (bitEncode (z, y))))) =
        q4 (haltList uTM)
          (some (xa (Equiv.refl Bool).invFun (bitEncode (U (z, y))))) :=
      ((congrArg (fun l : List Bool => (flip bind uTM.step)^[steps] (some (initList uTM l)))
        (xm (bitEncode (z, y)))).trans heval).trans
        (congrArg (fun l : List Bool => some (haltList uTM l))
          (xm [U (z, y)]).symm)
    exact ⟨⟨⟨steps, heval'⟩, hsteps⟩⟩
  exact ⟨{
    tm := uTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timePoly
    outputsFun := fun zy => Classical.choice (hout zy)
  }⟩

end

end PudlakMod2

end Compiler

-- Transducer and list combinators by @NotoriousPyro.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7be464f55f9c332651cc2986cd11db54558513ee/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H2.lean#L7-L3018 (via LTS Wiki)
open BitstringEncoding Computability ComplexityTheory StateTransition Turing

namespace OMA.H2ScanLibrary

/- ## Section 1: `FinTM2` Subroutine Embedding and Composition Engine -/

section TM2Engine

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  letI : Fintype tm.Λ := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (Finset.mem_univ l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/- ### Universal Subroutine Frame Theorem -/

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

/- ### Composition for `Bool`-Alphabet Machines (`IsPolyTime`) -/

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {M₁ M₂ : FinTM2}
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {M₁ M₂ : FinTM2}
    (scr scr' : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]; cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]; cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩; rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

theorem tm2_comp_bool
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun | .inl () => .scratch | .inr (.inl k) => .left k | .inr (.inr k) => .right k
        invFun := fun | .scratch => .inl () | .left k => .inr (.inl k) | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  have : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1 | .inl 1 => .rev2 | .inl 2 => .done
          | .inr (.inl l) => .left l | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0 | .rev2 => .inl 1 | .done => .inl 2
          | .left l => .inr (.inl l) | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_left]; congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]; congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]; congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h; exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
        rw [hhalt_eq]; exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]; exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf; obtain ⟨m2⟩ := hg; exact tm2_comp_bool m1 m2

theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Bool, initialState := false,
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b) (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1, evals_in_steps := by cases b <;> rfl, steps_le_m := by simp } }⟩

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            mkS, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            hupd0, hupd1]; rfl
        have hrest := ih rest (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest; exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ = some ⟨some 2, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 1, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]; rfl
        exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]; rfl
        have hrest := ih (b :: acc)
        have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev_eq] at hrest; exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (List.map id (bitEncode p.1)) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
            some ⟨none, none, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, List.head?_cons, List.tail_cons]; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
            some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]; rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (List.map id (bitEncode p)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (List.map id (bitEncode p.2)) = _; rw [List.map_id]; rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Polynomial.X.eval (bitEncode p).length := by
        simp only [Polynomial.eval_X]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [List.length_append, length_delimit]; omega
      exact evalsToInTime_mono hrun hbound }⟩

theorem isPolyTime_compl {L : DecisionProblem} (hL : L ∈ P) : Lᶜ ∈ P := by
  have heq : Lᶜ = Bool.not ∘ L := by funext x; rfl
  rw [P, Set.mem_ofPred_eq, heq]
  exact isPolyTime_comp hL isPolyTime_not

end Composition

end TM2Engine

/- ## Section 2: Poly-Time Combinator Library & Leaf Primitives -/

section Combinators

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
lemma length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bitEncode_listBool_cons]; simp only [List.length_cons, ih]; omega
lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [bitEncode_listBool_cons, ih]
lemma bitEncode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair_eq, List.length_append, length_delimit]

private def delimitAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: l, acc => true :: b :: delimitAux l acc

private lemma delimitAux_false (l acc : List Bool) :
    delimitAux l (false :: acc) = delimit l ++ acc := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitAux, delimit, ih]

private lemma delimitAux_snoc (l : List Bool) (b : Bool) (acc : List Bool) :
    delimitAux (l ++ [b]) acc = delimitAux l (true :: b :: acc) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [delimitAux, ih]

private def pushConstStmt : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push () (fun _ => b) (pushConstStmt bs)

private lemma stepAux_pushConstStmt (l acc : List Bool) (v : Option Bool) :
    TM2.stepAux (pushConstStmt l) v (fun _ => acc) =
      ⟨none, none, fun _ => l.reverse ++ acc⟩ := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      simp only [pushConstStmt, TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => acc) () (b :: acc) = fun _ => b :: acc := by
        funext ⟨⟩; rfl
      rw [hupd, ih (b :: acc)]
      simp

/-- Constant functions are computable in linear (hence polynomial) time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (pushConstStmt (bitEncode c).reverse)) }
  have hrun : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some (), none, fun _ => l⟩
        (some ⟨none, none, fun _ => bitEncode c⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hstep : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => bitEncode c⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = fun _ => [] := by
            funext ⟨⟩; rfl
          erw [hupd, stepAux_pushConstStmt]; simp; rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hstep : tm.step ⟨some (), none, fun _ => b :: l⟩ =
            some ⟨some (), none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m ()) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun a => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode a).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some (), none, fun _ => bitEncode a⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode c)) =
          ⟨none, none, fun _ => bitEncode c⟩ := by
        change haltList tm (List.map id (bitEncode c)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      exact evalsToInTime_mono (hrun (bitEncode a)) (by simp) }⟩

/-- Diagonal duplication `x ↦ (x, x)` is computable in linear time. -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => (x, x)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 3, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 2))))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => 2))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l a1 a2 : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l a1 a2 []⟩
        (some ⟨some 1, none, mkS [] (l.reverse ++ a1) (l.reverse ++ a2) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS [] a1 a2 []⟩ = some ⟨some 1, none, mkS [] a1 a2 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a1 a2
        have hs : tm.step ⟨some 0, none, mkS (b :: l) a1 a2 []⟩ =
            some ⟨some 0, none, mkS l (b :: a1) (b :: a2) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1, h2]; rfl
        have hr := ih (b :: a1) (b :: a2)
        have he1 : l.reverse ++ b :: a1 = (b :: l).reverse ++ a1 := by simp
        have he2 : l.reverse ++ b :: a2 = (b :: l).reverse ++ a2 := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] s1 l acc⟩
        (some ⟨some 2, none, mkS [] s1 [] (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 [] acc⟩ =
            some ⟨some 2, none, mkS [] s1 [] (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 2, none, mkS [] l [] (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode a)) =
          ⟨some 0, none, mkS (bitEncode a) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode a)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode a) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (a, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) [] []
      have r1 := hp1 (bitEncode a).reverse (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2
      have hch := evalsToInTime_trans (evalsToInTime_trans r0 r1) r2
      rw [← hinit, ← hhalt] at hch
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (bitEncode a).length
        simp; omega) }⟩

/-- Pair swap `(a, b) ↦ (b, a)` is computable in linear time. -/
theorem isPolyTime_swap {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × β => (p.2, p.1)) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.push 3 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 3))))
        | 3 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false)
                (.push 3 (fun _ => true) (.load (fun _ => none) (.goto fun _ => 3))))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s2 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] l s2 acc⟩
        (some ⟨some 3, none, mkS [] [] s2 (false :: (l.reverse ++ acc))⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] [] s2 acc⟩ =
            some ⟨some 3, none, mkS [] [] s2 (false :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1, h3]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s2 acc
        have hs : tm.step ⟨some 2, none, mkS [] (b :: l) s2 acc⟩ =
            some ⟨some 2, none, mkS [] l s2 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih s2 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] [] l acc⟩
        (some ⟨none, none, mkS [] [] [] (delimitAux l.reverse acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] (b :: l) acc⟩ =
            some ⟨some 3, none, mkS [] [] l (true :: b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨a, b⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, b))) =
          ⟨some 0, none, mkS (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (a, b))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b, a))) =
          ⟨none, none, mkS [] [] [] (delimit (bitEncode b) ++ bitEncode a)⟩ := by
        change haltList tm (List.map id (bitEncode (b, a))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode a) (bitEncode b) []
      have r1 := hp1 (bitEncode b) (bitEncode a).reverse []
      have r2 := hp2 (bitEncode a).reverse (bitEncode b).reverse []
      have r3 := hp3 (bitEncode b).reverse (false :: bitEncode a)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a b
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (a, b)).length
        simp; omega) }⟩

/-- Conditional selector `(c, (x, y)) ↦ if c then x else y` is computable in linear time. -/
theorem isPolyTime_select {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 6, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ _ => none)
            (.pop 0 (fun _ o => o)
              (.pop 0 (fun v _ => v)
                (.branch (fun v => v == some true)
                  (.load (fun _ => none) (.goto fun _ => 1))
                  (.load (fun _ => none) (.goto fun _ => 4)))))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1))))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 2))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt))
        | 4 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ _ => none) (.goto fun _ => 4))
              (.load (fun _ => none) (.goto fun _ => 5)))
        | 5 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 5)))
              (.load (fun _ => none) (.goto fun _ => 3))) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp1 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 2, none, mkS rest (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 2, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 1, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS rest s1 []⟩
        (some ⟨some 3, none, mkS [] s1 []⟩) (rest.length + 1) := by
    intro rest; induction rest with
    | nil =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS [] s1 []⟩ = some ⟨some 3, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hs : tm.step ⟨some 2, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 2, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih s1)
  have hp3 : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩) (s1.length + 1) := by
    intro s1; induction s1 with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 3, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp4 : ∀ (l rest : List Bool),
      EvalsToInTime tm.step ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩
        (some ⟨some 5, none, mkS rest [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit [] ++ rest) [] []⟩ =
            some ⟨some 5, none, mkS rest [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hs : tm.step ⟨some 4, none, mkS (delimit (b :: l) ++ rest) [] []⟩ =
            some ⟨some 4, none, mkS (delimit l ++ rest) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, h0]; rfl
        exact evalsToInTime_step hs (ih rest)
  have hp5 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 5, none, mkS l acc []⟩
        (some ⟨some 3, none, mkS [] (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS [] acc []⟩ = some ⟨some 3, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 5, none, mkS (b :: l) acc []⟩ =
            some ⟨some 5, none, mkS l (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨c, x, y⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (c, (x, y)))) =
          ⟨some 0, none, mkS (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
        change initList tm (List.map id (bitEncode (c, (x, y)))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hlen : (bitEncode (c, (x, y))).length =
          3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
        change (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)).length = _
        simp [length_delimit]; omega
      cases c with
      | true =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
              ⟨none, none, mkS [] [] (bitEncode x)⟩ := by
            change haltList tm (List.map id (bitEncode x)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 1, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
              beq_self_eq_true, cond_true, h0]; rfl
          have r1 := hp1 (bitEncode x) (bitEncode y) []
          have r2 := hp2 (bitEncode y) (bitEncode x).reverse
          have r3 := hp3 (bitEncode x).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (true, (x, y))).length
            simp; omega)
      | false =>
          have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode y)) =
              ⟨none, none, mkS [] [] (bitEncode y)⟩ := by
            change haltList tm (List.map id (bitEncode y)) = _; rw [List.map_id]
            unfold haltList; congr 1; funext k; fin_cases k <;> rfl
          have hs0 : tm.step ⟨some 0, none, mkS (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ =
              some ⟨some 4, none, mkS (delimit (bitEncode x) ++ bitEncode y) [] []⟩ := by
            simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons, h0]; rfl
          have r4 := hp4 (bitEncode x) (bitEncode y)
          have r5 := hp5 (bitEncode y) []
          have r3 := hp3 (bitEncode y).reverse []
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r5 r3
          have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans r4 r5) r3)
          rw [← hinit, ← hhalt] at hch
          exact evalsToInTime_mono hch (by
            change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (false, (x, y))).length
            simp; omega) }⟩

/- ### `isPolyTime_mapFst`: Apply a poly-time function to the first component of a pair -/

private inductive MFStack | inp | aRev | cRev | bRev | out deriving DecidableEq
private inductive MFLabel | parseA | readC | loadM | readM | outC | outB deriving DecidableEq

private instance : Fintype MFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aRev | 2 => .cRev | 3 => .bRev | 4 => .out
      invFun := fun | .inp => 0 | .aRev => 1 | .cRev => 2 | .bRev => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype MFLabel :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun | 0 => .parseA | 1 => .readC | 2 => .loadM | 3 => .readM | 4 => .outC | 5 => .outB
      invFun := fun | .parseA => 0 | .readC => 1 | .loadM => 2 | .readM => 3 | .outC => 4 | .outB => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkMFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : MFStack, List Bool
  | .inp => s0 | .aRev => s1 | .cRev => s2 | .bRev => s3 | .out => s4

private lemma upd_MF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .inp s0' = mkMFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_aRev (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .aRev s1' = mkMFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_cRev (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .cRev s2' = mkMFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_bRev (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .bRev s3' = mkMFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_MF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkMFStk s0 s1 s2 s3 s4) .out s4' = mkMFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- Applying a poly-time function `f` to the first component of a pair `(a, c) ↦ (f a, c)` is poly-time. -/
theorem isPolyTime_mapFst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  obtain ⟨m⟩ := hf
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := MFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := MFLabel ⊕ M.Λ
      main := .inl .parseA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : MFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .parseA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aRev) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
        | .inl .readC =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .cRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readC)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
        | .inl .loadM =>
            .pop (.inl .aRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loadM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .bRev) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
        | .inl .outC =>
            .pop (.inl .cRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outC)))
                (.push (.inl .out) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
        | .inl .outB =>
            .pop (.inl .bRev) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.push (.inl .out) (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .outB))))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .parseA), (none, M.initialState), mkStk (mkMFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest (l.reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk rest acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .parseA), (none, M.initialState),
              mkStk (mkMFStk (delimit l ++ rest) (b :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .parseA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_aRev]
          rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadC : ∀ (l aR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR acc [] []) (fun _ => [])⟩
        (some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR (l.reverse ++ acc) [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState), mkStk (mkMFStk [] aR acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro aR acc
        have hs : tm.step ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk (b :: l) aR acc [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readC), (none, M.initialState), mkStk (mkMFStk l aR (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_inp, update_mkStk_inl, upd_MF_cRev]; rfl
        have hr := ih aR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .loadM), (none, M.initialState),
          mkStk (mkMFStk [] l cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), (none, M.initialState),
          mkStk (mkMFStk [] [] cR [] []) (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), (none, M.initialState),
              mkStk (mkMFStk [] [] cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .loadM), (none, M.initialState),
            mkStk (mkMFStk [] (b :: l) cR [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loadM), (none, M.initialState),
              mkStk (mkMFStk [] l cR [] []) (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loadM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_aRev, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l cR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkMFStk [] [] cR acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .outC), (none, M.initialState),
          mkStk (mkMFStk [] [] cR (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .outC), (none, M.initialState),
              mkStk (mkMFStk [] [] cR acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro cR acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkMFStk [] [] cR acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkMFStk [] [] cR (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_MF_bRev]
          dsimp only [mkStk]; congr 1
          · simp [mkMFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih cR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtC : ∀ (l bR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR acc) (fun _ => [])⟩
        (some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: (l.reverse ++ acc))) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] [] bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] bR (false :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro bR acc
        have hs : tm.step ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] (b :: l) bR acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outC), (none, M.initialState), mkStk (mkMFStk [] [] l bR (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outC)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_cRev, update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih bR (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have houtB : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] (delimitAux l.reverse acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkMFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .outB), (none, M.initialState), mkStk (mkMFStk [] [] [] l (true :: b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .outB)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkMFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_MF_bRev, update_mkStk_inl, upd_MF_out,
            update_mkStk_inl, upd_MF_out]; rfl
        have hr := ih (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + m.time + Polynomial.C 2 * outputPoly m + Polynomial.C 6
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, c⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, c))) =
          ⟨some (.inl .parseA), (none, M.initialState),
            mkStk (mkMFStk (delimit (bitEncode a) ++ bitEncode c) [] [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (f a, c))) =
          ⟨none, (none, M.initialState),
            mkStk (mkMFStk [] [] [] [] (delimit (bitEncode (f a)) ++ bitEncode c)) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkMFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have r1 := hparseA (bitEncode a) (bitEncode c) []
      have r2 := hreadC (bitEncode c) (bitEncode a).reverse []
      have r3 := hloadM (bitEncode a).reverse (bitEncode c).reverse []
      rw [hnilM] at r3
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r2 r3
      have r4 := evalsToInTime_embed (Γ_H := fun _ : MFStack => Bool)
        (fun _ => .readM) tm.m (fun _ => rfl) none
        (mkMFStk [] [] (bitEncode c).reverse [] []) (m.outputsFun a)
      have r5 := hreadM (bitEncode (f a)) (bitEncode c).reverse []
      have r6 := houtC (bitEncode c).reverse (bitEncode (f a)).reverse []
      have r7 := houtB (bitEncode (f a)).reverse (false :: bitEncode c)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse, delimitAux_false] at r5 r6 r7
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6) r7
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair a c
      have ha_le : (bitEncode a).length ≤ (bitEncode (a, c)).length := by omega
      have htm_le : m.time.eval (bitEncode a).length ≤ m.time.eval (bitEncode (a, c)).length :=
        poly_eval_mono m.time ha_le
      have hfa_le : (bitEncode (f a)).length ≤ (outputPoly m).eval (bitEncode (a, c)).length :=
        (output_length_le_outputPoly m a).trans (poly_eval_mono (outputPoly m) ha_le)
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode c).length + 1) + ((bitEncode a).length + 1) +
            m.time.eval (bitEncode a).length + ((bitEncode (f a)).length + 1) +
            ((bitEncode c).length + 1) + ((bitEncode (f a)).length + 1) ≤
          T.eval (bitEncode (a, c)).length := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hch hbd }⟩

/-- Pairing combinator: if `f` and `g` are poly-time, then `x ↦ (f x, g x)` is poly-time. -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) := by
  have h1 : IsPolyTime ((fun p : α × α => (f p.1, p.2)) ∘ (fun x : α => (x, x))) :=
    isPolyTime_comp isPolyTime_dup (isPolyTime_mapFst hf)
  have h2 : IsPolyTime ((fun p : β × α => (p.2, p.1)) ∘ (fun x : α => (f x, x))) :=
    isPolyTime_comp h1 isPolyTime_swap
  have h3 : IsPolyTime ((fun p : α × β => (g p.1, p.2)) ∘ (fun x : α => (x, f x))) :=
    isPolyTime_comp h2 (isPolyTime_mapFst hg)
  exact isPolyTime_comp h3 isPolyTime_swap

/-- Conditional combinator: `x ↦ if c x then f x else g x` is poly-time. -/
theorem isPolyTime_cond {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {f g : α → β}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair hf hg)) isPolyTime_select

theorem isPolyTime_and {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) := by
  have heq : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_const false)

theorem isPolyTime_or {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x || g x) := by
  have heq : (fun x => f x || g x) = (fun x => if f x then true else g x) := by
    funext x; cases f x <;> rfl
  rw [heq]; exact isPolyTime_cond hf (isPolyTime_const true) hg

theorem isPolyTime_beq_bool {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x == g x) := by
  have heq : (fun x => f x == g x) = (fun x => if f x then g x else !(g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq]; exact isPolyTime_cond hf hg (isPolyTime_comp hg isPolyTime_not)

/- ### `isPolyTime_listFold`: Bounded-State Fold over a `List Bool` -/

/-- Bounded fold over a `List Bool` with constant context `a : α` and accumulator `st : σ`. -/
def listFold {α σ : Type} (step : α × σ × Bool → σ) (p : α × σ × List Bool) : σ :=
  p.2.2.foldl (fun s b => step (p.1, s, b)) p.2.1

lemma listFold_eq_foldl {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (bs : List Bool) :
    listFold step (a, st, bs) = bs.foldl (fun s b => step (a, s, b)) st := rfl

private inductive LFStack | inp | aDel | aBak | st | out deriving DecidableEq
private inductive LFLabel | readA | readSt | loop | pushSt | pushA | restA | readM | drainA | revOut
  deriving DecidableEq

private instance : Fintype LFStack :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | 0 => .inp | 1 => .aDel | 2 => .aBak | 3 => .st | 4 => .out
      invFun := fun | .inp => 0 | .aDel => 1 | .aBak => 2 | .st => 3 | .out => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private instance : Fintype LFLabel :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun
        | 0 => .readA | 1 => .readSt | 2 => .loop | 3 => .pushSt | 4 => .pushA
        | 5 => .restA | 6 => .readM | 7 => .drainA | 8 => .revOut
      invFun := fun
        | .readA => 0 | .readSt => 1 | .loop => 2 | .pushSt => 3 | .pushA => 4
        | .restA => 5 | .readM => 6 | .drainA => 7 | .revOut => 8
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def mkLFStk (s0 s1 s2 s3 s4 : List Bool) : ∀ _ : LFStack, List Bool
  | .inp => s0 | .aDel => s1 | .aBak => s2 | .st => s3 | .out => s4

private lemma upd_LF_inp (s0 s0' s1 s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .inp s0' = mkLFStk s0' s1 s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aDel (s0 s1 s1' s2 s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aDel s1' = mkLFStk s0 s1' s2 s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_aBak (s0 s1 s2 s2' s3 s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .aBak s2' = mkLFStk s0 s1 s2' s3 s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_st (s0 s1 s2 s3 s3' s4 : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .st s3' = mkLFStk s0 s1 s2 s3' s4 := by
  funext k; cases k <;> rfl
private lemma upd_LF_out (s0 s1 s2 s3 s4 s4' : List Bool) :
    Function.update (mkLFStk s0 s1 s2 s3 s4) .out s4' = mkLFStk s0 s1 s2 s3 s4' := by
  funext k; cases k <;> rfl

/-- If `step` is poly-time and all intermediate accumulator states along any prefix of `bs`
have encoded bit-length bounded by `Q(|input|)`, then `listFold step` is poly-time. -/
theorem isPolyTime_listFold {α σ : Type} [BitstringEncoding α] [BitstringEncoding σ]
    (step : α × σ × Bool → σ) (hstep : IsPolyTime step) (Q : Polynomial ℕ)
    (hQ : ∀ (a : α) (st : σ) (bs pref : List Bool), pref <+: bs →
      (bitEncode (listFold step (a, st, pref))).length ≤ Q.eval (bitEncode (a, st, bs)).length) :
    IsPolyTime (listFold step) := by
  obtain ⟨m⟩ := hstep
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := LFStack ⊕ M.K
      k₀ := .inl .inp
      k₁ := .inl .out
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := LFLabel ⊕ M.Λ
      main := .inl .readA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : LFStack => Bool) (fun _ => .readM) (M.m l)
        | .inl .readA =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .aDel) (fun _ => true)
                    (.push (.inl .aDel) (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readA)))))
                (.push (.inl .aDel) (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
        | .inl .readSt =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.push (.inl .st) (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .loop =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop (.inl .inp) (fun s o => (o, s.2))
                  (.pop (.inl .inp) (fun s _ => s)
                    (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                      (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun false)
                        (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA)))
        | .inl .pushSt =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                  (.push (.inr M.k₀) (fun _ => m.inputAlphabet.invFun true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushSt))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA)))
        | .inl .pushA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aBak) (fun s => s.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.getD false))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .pushA))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
        | .inl .restA =>
            .pop (.inl .aBak) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .aDel) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .restA)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | .inl .readM =>
            .pop (.inr M.k₁) (fun s o => (o.map m.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .st) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .readM)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | .inl .drainA =>
            .pop (.inl .aDel) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .drainA))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
        | .inl .revOut =>
            .pop (.inl .st) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.inl .out) (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hreadA : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readA), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) acc [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl .readSt), (none, M.initialState),
          mkStk (mkLFStk rest ((delimit l).reverse ++ acc) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk rest (false :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_aDel]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl .readA), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) (b :: true :: acc) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih rest (b :: true :: acc)
        have he : (delimit l).reverse ++ b :: true :: acc = (delimit (b :: l)).reverse ++ acc := by
          simp [delimit, List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadSt : ∀ (l rest aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readSt), (none, M.initialState), mkStk (mkLFStk (delimit l ++ rest) aD [] acc []) (fun _ => [])⟩
        (some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit [] ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk rest aD [] acc []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append, List.nil_append,
            List.head?_cons, List.tail_cons]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest aD acc
        have hs : tm.step ⟨some (.inl .readSt), (none, M.initialState),
            mkStk (mkLFStk (delimit (b :: l) ++ rest) aD [] acc []) (fun _ => [])⟩ =
            some ⟨some (.inl .readSt), (none, M.initialState),
              mkStk (mkLFStk (delimit l ++ rest) aD [] (b :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .readSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, delimit, List.cons_append,
            List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inl, upd_LF_st]; rfl
        have hr := ih rest aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushSt : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushSt), (none, M.initialState),
          mkStk (mkLFStk inp aD [] l []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp aD [] [] []) (initList M ((delimitAux l.reverse acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp aD [] [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .pushSt), (none, M.initialState),
            mkStk (mkLFStk inp aD [] (b :: l) []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk inp aD [] l []) (initList M ((true :: b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushSt)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp aD (true :: b :: acc)
        have he : delimitAux l.reverse (true :: b :: acc) = delimitAux (b :: l).reverse acc := by
          rw [List.reverse_cons, delimitAux_snoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hpushA : ∀ (l inp bak acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .pushA), (none, M.initialState),
          mkStk (mkLFStk inp l bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .restA), (none, M.initialState),
          mkStk (mkLFStk inp [] (l.reverse ++ bak) [] [])
            (initList M ((l.reverse ++ acc).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .restA), (none, M.initialState),
              mkStk (mkLFStk inp [] bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp bak acc
        have hs : tm.step ⟨some (.inl .pushA), (none, M.initialState),
            mkStk (mkLFStk inp (b :: l) bak [] []) (initList M (acc.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .pushA), (none, M.initialState),
              mkStk (mkLFStk inp l (b :: bak) [] [])
                (initList M ((b :: acc).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl .pushA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel, update_mkStk_inl, upd_LF_aBak, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih inp (b :: bak) (b :: acc)
        have he1 : l.reverse ++ b :: bak = (b :: l).reverse ++ bak := by simp
        have he2 : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he1, he2] at hr; exact evalsToInTime_step hs hr
  have hrestA : ∀ (l inp aD : List Bool) (sM : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD l [] []) sM⟩
        (some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp (l.reverse ++ aD) [] [] []) sM⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ =
            some ⟨some (.inr M.main), (none, M.initialState), mkStk (mkLFStk inp aD [] [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD sM
        have hs : tm.step ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp aD (b :: l) [] []) sM⟩ =
            some ⟨some (.inl .restA), (none, M.initialState), mkStk (mkLFStk inp (b :: aD) l [] []) sM⟩ := by
          change some (TM2.stepAux (tm.m (.inl .restA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aBak, update_mkStk_inl, upd_LF_aDel]; rfl
        have hr := ih inp (b :: aD) sM
        have he : l.reverse ++ b :: aD = (b :: l).reverse ++ aD := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hreadM : ∀ (l inp aD acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .readM), (none, M.initialState),
          mkStk (mkLFStk inp aD [] acc []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk inp aD [] (l.reverse ++ acc) []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .loop), (none, M.initialState), mkStk (mkLFStk inp aD [] acc []) (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkStk_inr]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro inp aD acc
        have hs : tm.step ⟨some (.inl .readM), (none, M.initialState),
            mkStk (mkLFStk inp aD [] acc []) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl .readM), (none, M.initialState),
              mkStk (mkLFStk inp aD [] (b :: acc) []) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
              m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m (.inl .readM)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim]
          rw [hhd]; simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_LF_st]
          dsimp only [mkStk]; congr 1
          · simp [mkLFStk, m.outputAlphabet.apply_symm_apply]
          · funext k
            by_cases hk : k = M.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hr := ih inp aD (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hdrainA : ∀ (l st : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩
        (some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro st
        have hs : tm.step ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] (b :: l) [] st []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState), mkStk (mkLFStk [] l [] st []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .drainA)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_aDel]
        exact evalsToInTime_step hs (ih st)
  have hrevOut : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l acc) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] (l.reverse ++ acc)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkStk (mkLFStk [] [] [] [] acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] (b :: l) acc) (fun _ => [])⟩ =
            some ⟨some (.inl .revOut), (none, M.initialState), mkStk (mkLFStk [] [] [] l (b :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_LF_st, update_mkStk_inl, upd_LF_out]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hloop : ∀ (a : α) (B : ℕ) (bs : List Bool) (st : σ),
      (∀ pref : List Bool, pref <+: bs → (bitEncode (listFold step (a, st, pref))).length ≤ B) →
      EvalsToInTime tm.step
        ⟨some (.inl .loop), (none, M.initialState),
          mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩
        (some ⟨some (.inl .drainA), (none, M.initialState),
          mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode (listFold step (a, st, bs))).reverse []) (fun _ => [])⟩)
        (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) := by
    intro a B bs
    induction bs with
    | nil =>
        intro st _
        have hs : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .drainA), (none, M.initialState),
              mkStk (mkLFStk [] (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]; congr 1; congr 1; erw [update_mkStk_inl, upd_LF_inp]
        exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
    | cons b bs ih =>
        intro st hB
        let st' := step (a, st, b)
        have hstB : (bitEncode st).length ≤ B := hB [] (List.nil_prefix)
        have hst'B : (bitEncode st').length ≤ B := hB [b] ⟨bs, rfl⟩
        have hB' : ∀ pref : List Bool, pref <+: bs →
            (bitEncode (listFold step (a, st', pref))).length ≤ B := by
          intro pref hp
          rcases hp with ⟨suf, rfl⟩
          exact hB (b :: pref) ⟨suf, rfl⟩
        have hs0 : tm.step ⟨some (.inl .loop), (none, M.initialState),
            mkStk (mkLFStk (bitEncode (b :: bs)) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse []) (fun _ => [])⟩ =
            some ⟨some (.inl .pushSt), (none, M.initialState),
              mkStk (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] (bitEncode st).reverse [])
                (initList M ([false, b].map m.inputAlphabet.invFun)).stk⟩ := by
          rw [bitEncode_listBool_cons]
          change some (TM2.stepAux (tm.m (.inl .loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkLFStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp, update_mkStk_inl, upd_LF_inp,
            update_mkStk_inr, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList, Function.update, mkLFStk]
          · simp [initList, Function.update, hk]
        have r1 := hpushSt (bitEncode st).reverse (bitEncode bs) (delimit (bitEncode a)).reverse [false, b]
        rw [List.reverse_reverse, delimitAux_false, List.length_reverse] at r1
        have r2 := hpushA (delimit (bitEncode a)).reverse (bitEncode bs) [] (delimit (bitEncode st) ++ [b])
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at r2
        have harg : delimit (bitEncode a) ++ (delimit (bitEncode st) ++ [b]) = bitEncode (a, st, b) := by
          simp [bitEncode, BitstringEncoding.toEncoding]
        rw [harg] at r2
        have r3 := hrestA (delimit (bitEncode a)) (bitEncode bs) []
          (initList M ((bitEncode (a, st, b)).map m.inputAlphabet.invFun)).stk
        rw [List.append_nil] at r3
        have r4 := evalsToInTime_embed (Γ_H := fun _ : LFStack => Bool)
          (fun _ => .readM) tm.m (fun _ => rfl) none
          (mkLFStk (bitEncode bs) (delimit (bitEncode a)).reverse [] [] []) (m.outputsFun (a, st, b))
        have r5 := hreadM (bitEncode st') (bitEncode bs) (delimit (bitEncode a)).reverse []
        rw [List.append_nil] at r5
        have r6 := ih st' hB'
        have hch := evalsToInTime_step hs0 (evalsToInTime_trans (evalsToInTime_trans
          (evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2) r3) r4) r5) r6)
        have harglen : (bitEncode (a, st, b)).length ≤ (delimit (bitEncode a)).length + 2 * B + 2 := by
          have hdst := length_delimit (bitEncode st)
          rw [← harg, List.length_append, List.length_append, List.length_singleton]
          omega
        have htm : m.time.eval (bitEncode (a, st, b)).length ≤
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) :=
          poly_eval_mono m.time harglen
        have hbd :
            (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤
            (b :: bs).length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1 := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        exact evalsToInTime_mono hch (by
          change (bitEncode st).length + 1 + ((delimit (bitEncode a)).length + 1) +
              ((delimit (bitEncode a)).length + 1) + m.time.eval (bitEncode (a, st, b)).length +
              ((bitEncode st').length + 1) +
              (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
                m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) + 1 ≤ _
          exact hbd)
  let stepArgPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * Q + Polynomial.C 2
  let perIterPoly : Polynomial ℕ :=
    Polynomial.C 2 * Q + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 + m.time.comp stepArgPoly
  let T : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Q + Polynomial.C 5 + Polynomial.X * perIterPoly
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun ⟨a, st, bs⟩ => by
      let N := (bitEncode (a, st, bs)).length
      let B := Q.eval N
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (a, st, bs))) =
          ⟨some (.inl .readA), (none, M.initialState),
            mkStk (mkLFStk (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)) [] [] [] [])
              (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk, bitEncode_pair_eq]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (listFold step (a, st, bs)))) =
          ⟨none, (none, M.initialState),
            mkStk (mkLFStk [] [] [] [] (bitEncode (listFold step (a, st, bs)))) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => cases k <;> (simp [tm, mkStk, mkLFStk]; try rfl)
        | inr k => simp [tm, mkStk]
      have r1 := hreadA (bitEncode a) (delimit (bitEncode st) ++ bitEncode bs) []
      have r2 := hreadSt (bitEncode st) (bitEncode bs) (delimit (bitEncode a)).reverse []
      simp only [List.append_nil] at r1 r2
      have r3 := hloop a B bs st (fun pref hp => hQ a st bs pref hp)
      have r4 := hdrainA (delimit (bitEncode a)).reverse (bitEncode (listFold step (a, st, bs))).reverse
      have r5 := hrevOut (bitEncode (listFold step (a, st, bs))).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r4 r5
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans
        (evalsToInTime_trans r1 r2) r3) r4) r5
      rw [← hinit, ← hhalt] at hch
      have hN : N = (delimit (bitEncode a)).length + (delimit (bitEncode st)).length + 3 * bs.length := by
        change (delimit (bitEncode a) ++ (delimit (bitEncode st) ++ bitEncode bs)).length = _
        rw [List.length_append, List.length_append, length_bitEncode_listBool]; omega
      have hda_len : (delimit (bitEncode a)).length = 2 * (bitEncode a).length + 1 := length_delimit _
      have hdst_len : (delimit (bitEncode st)).length = 2 * (bitEncode st).length + 1 := length_delimit _
      have hda_le : (delimit (bitEncode a)).length ≤ N := by omega
      have hbs_le : bs.length ≤ N := by omega
      have hfin_le : (bitEncode (listFold step (a, st, bs))).length ≤ B := hQ a st bs bs (List.prefix_refl _)
      have htm_le : m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          (m.time.comp stepArgPoly).eval N := by
        rw [Polynomial.eval_comp]
        refine poly_eval_mono m.time ?_
        simp only [stepArgPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, B]
        omega
      have hper_le : 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤ perIterPoly.eval N := by
        simp only [perIterPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change 2 * B + 2 * (delimit (bitEncode a)).length + 5 +
            m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2) ≤
          2 * B + 2 * N + 5 + (m.time.comp stepArgPoly).eval N
        omega
      have hmul_le : bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
          m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) ≤ N * perIterPoly.eval N :=
        Nat.mul_le_mul hbs_le hper_le
      have hbd :
          (bitEncode a).length + 1 + ((bitEncode st).length + 1) +
            (bs.length * (2 * B + 2 * (delimit (bitEncode a)).length + 5 +
              m.time.eval ((delimit (bitEncode a)).length + 2 * B + 2)) + 1) +
            ((delimit (bitEncode a)).length + 1) +
            ((bitEncode (listFold step (a, st, bs))).length + 1) ≤ T.eval N := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change _ ≤ 2 * N + B + 5 + N * perIterPoly.eval N
        omega
      exact evalsToInTime_mono hch hbd }⟩

/- ### Leaf List & Nat Primitives -/

/-- `List.cons : Bool × List Bool → List Bool` is literally the identity on `bitEncode`! -/
theorem isPolyTime_list_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let idm := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  refine ⟨{
    tm := idm.tm
    inputAlphabet := idm.inputAlphabet
    outputAlphabet := idm.outputAlphabet
    time := idm.time
    outputsFun := fun ⟨b, l⟩ => idm.outputsFun (b, l) }⟩

/-- `List.isEmpty : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => true) (.load (fun _ => none) .halt)))
        | 1 => .pop () (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.load (fun _ => none) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => none) .halt))) }
  have hdrain : ∀ l : List Bool,
      EvalsToInTime tm.step ⟨some 1, none, fun _ => l⟩
        (some ⟨none, none, fun _ => [false]⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        have hs : tm.step ⟨some 1, none, fun _ => []⟩ = some ⟨none, none, fun _ => [false]⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => [])) = _
          simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        have hs : tm.step ⟨some 1, none, fun _ => b :: l⟩ = some ⟨some 1, none, fun _ => l⟩ := by
          change some (TM2.stepAux (tm.m 1) none (fun _ => b :: l)) = _
          simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, none, fun _ => bitEncode l⟩ := by
        change initList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l.isEmpty)) =
          ⟨none, none, fun _ => [l.isEmpty]⟩ := by
        change haltList tm (List.map id (bitEncode l.isEmpty)) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm.step ⟨some 0, none, fun _ => []⟩ = some ⟨none, none, fun _ => [true]⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => [])) = _
            simp only [tm, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm.step ⟨some 0, none, fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, none, fun _ => b :: false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm.m 0) none (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain (b :: false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `headD false : List Bool → Bool` is computable in linear time. -/
theorem isPolyTime_list_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  let tm2 : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Bool × Option Bool, initialState := (false, none),
      m := fun
        | 0 => .pop () (fun _ o => (false, o))
            (.branch (fun s => s.2.isSome)
              (.pop () (fun _ o => (o.getD false, none)) (.goto fun _ => 1))
              (.push () (fun _ => false) (.load (fun _ => (false, none)) .halt)))
        | 1 => .pop () (fun s o => (s.1, o))
            (.branch (fun s => s.2.isSome)
              (.load (fun s => (s.1, none)) (.goto fun _ => 1))
              (.push () (fun s => s.1) (.load (fun _ => (false, none)) .halt))) }
  have hdrain : ∀ (b : Bool) (l : List Bool),
      EvalsToInTime tm2.step ⟨some 1, (b, none), fun _ => l⟩
        (some ⟨none, (false, none), fun _ => [b]⟩) (l.length + 1) := by
    intro b l; induction l with
    | nil =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => []⟩ = some ⟨none, (false, none), fun _ => [b]⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => [])) = _
          simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x l ih =>
        have hs : tm2.step ⟨some 1, (b, none), fun _ => x :: l⟩ = some ⟨some 1, (b, none), fun _ => l⟩ := by
          change some (TM2.stepAux (tm2.m 1) (b, none) (fun _ => x :: l)) = _
          simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun l => by
      change EvalsToInTime tm2.step
        (initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)))
        (some (haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false)))))
        ((Polynomial.X + Polynomial.C 1).eval (bitEncode l).length)
      have hinit : initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
          ⟨some 0, (false, none), fun _ => bitEncode l⟩ := by
        change initList tm2 (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
      have hhalt : haltList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (l.headD false))) =
          ⟨none, (false, none), fun _ => [l.headD false]⟩ := by
        change haltList tm2 (List.map id (bitEncode (l.headD false))) = _; rw [List.map_id]; rfl
      rw [hinit, hhalt]
      cases l with
      | nil =>
          have hs : tm2.step ⟨some 0, (false, none), fun _ => []⟩ =
              some ⟨none, (false, none), fun _ => [false]⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => [])) = _
            simp only [tm2, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
      | cons b l =>
          rw [bitEncode_listBool_cons]
          have hs : tm2.step ⟨some 0, (false, none), fun _ => true :: b :: false :: bitEncode l⟩ =
              some ⟨some 1, (b, none), fun _ => false :: bitEncode l⟩ := by
            change some (TM2.stepAux (tm2.m 0) (false, none) (fun _ => true :: b :: false :: bitEncode l)) = _
            simp only [tm2, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1
          have hrun := evalsToInTime_step hs (hdrain b (false :: bitEncode l))
          exact evalsToInTime_mono hrun (by simp) }⟩

/-- `List.tail : List Bool → List Bool` is computable in constant time (1 step!). -/
theorem isPolyTime_list_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  let tm : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
      σ := Unit, initialState := (),
      m := fun _ => .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun l =>
      { steps := 1
        evals_in_steps := by
          cases l with
          | nil => rfl
          | cons b l =>
              have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l))) =
                  ⟨some (), (), fun _ => true :: b :: false :: bitEncode l⟩ := by
                change initList tm (List.map id (bitEncode (b :: l))) = _
                rw [List.map_id, bitEncode_listBool_cons]; rfl
              have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
                  ⟨none, (), fun _ => bitEncode l⟩ := by
                change haltList tm (List.map id (bitEncode l)) = _; rw [List.map_id]; rfl
              change tm.step (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (b :: l)))) =
                some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)))
              rw [hinit, hhalt]
              change some (TM2.stepAux (tm.m ()) () (fun _ => true :: b :: false :: bitEncode l)) = _
              simp only [tm, TM2.stepAux, List.tail_cons]
              congr 1
        steps_le_m := by simp } }⟩

/-- `List.append : List Bool × List Bool → List Bool` is computable in linear time. -/
theorem isPolyTime_list_append : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := fun _ => Bool, Λ := Fin 4, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v == some true)
              (.pop 0 (fun _ o => o)
                (.push 1 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 0))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 => .pop 2 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
              (.load (fun _ => none) (.goto fun _ => 3)))
        | 3 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 3 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 3)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 s3 : List Bool) : ∀ _ : Fin 4, List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  have h0 : ∀ s0 s0' s1 s2 s3, Function.update (mkS s0 s1 s2 s3) 0 s0' = mkS s0' s1 s2 s3 := by
    intro s0 s0' s1 s2 s3; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2 s3, Function.update (mkS s0 s1 s2 s3) 1 s1' = mkS s0 s1' s2 s3 := by
    intro s0 s1 s1' s2 s3; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2' s3, Function.update (mkS s0 s1 s2 s3) 2 s2' = mkS s0 s1 s2' s3 := by
    intro s0 s1 s2 s2' s3; funext k; fin_cases k <;> rfl
  have h3 : ∀ s0 s1 s2 s3 s3', Function.update (mkS s0 s1 s2 s3) 3 s3' = mkS s0 s1 s2 s3' := by
    intro s0 s1 s2 s3 s3'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS (delimit l ++ rest) acc [] []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) [] []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc [] []⟩ =
            some ⟨some 1, none, mkS rest acc [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hs : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc [] []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) [] []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append, mkS,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih rest (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS l s1 acc []⟩
        (some ⟨some 2, none, mkS [] s1 (l.reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS [] s1 acc []⟩ = some ⟨some 2, none, mkS [] s1 acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 1, none, mkS (b :: l) s1 acc []⟩ =
            some ⟨some 1, none, mkS l s1 (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h2]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp2 : ∀ (l s1 acc : List Bool),
      EvalsToInTime tm.step ⟨some 2, none, mkS [] s1 l acc⟩
        (some ⟨some 3, none, mkS [] s1 [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 [] acc⟩ = some ⟨some 3, none, mkS [] s1 [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h2]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro s1 acc
        have hs : tm.step ⟨some 2, none, mkS [] s1 (b :: l) acc⟩ =
            some ⟨some 2, none, mkS [] s1 l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h2, h3]; rfl
        have hr := ih s1 (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp3 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 3, none, mkS [] l [] acc⟩
        (some ⟨none, none, mkS [] [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] [] [] acc⟩ = some ⟨none, none, mkS [] [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 3, none, mkS [] (b :: l) [] acc⟩ =
            some ⟨some 3, none, mkS [] l [] (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h3]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨l1, l2⟩ => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1, l2))) =
          ⟨some 0, none, mkS (delimit (bitEncode l1) ++ bitEncode l2) [] [] []⟩ := by
        change initList tm (List.map id (bitEncode (l1, l2))) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (l1 ++ l2))) =
          ⟨none, none, mkS [] [] [] (bitEncode l1 ++ bitEncode l2)⟩ := by
        change haltList tm (List.map id (bitEncode (l1 ++ l2))) = _
        rw [List.map_id, bitEncode_listBool_append]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (bitEncode l1) (bitEncode l2) []
      have r1 := hp1 (bitEncode l2) (bitEncode l1).reverse []
      have r2 := hp2 (bitEncode l2).reverse (bitEncode l1).reverse []
      have r3 := hp3 (bitEncode l1).reverse (bitEncode l2)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1 r2 r3
      have hch := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r0 r1) r2) r3
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_pair l1 l2
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode (l1, l2)).length
        simp; omega) }⟩

/-- Exposing `Computability.encodeNat : ℕ → List Bool` as a `List Bool` is computable in linear time. -/
theorem isPolyTime_encodeNat : IsPolyTime (Computability.encodeNat : ℕ → List Bool) := by
  let tm : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ => Bool, Λ := Fin 2, main := 0,
      σ := Option Bool, initialState := none,
      m := fun
        | 0 => .pop 0 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 1 (fun _ => true)
                (.push 1 (fun v => v.getD false)
                  (.push 1 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 0)))))
              (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 => .pop 1 (fun _ o => o)
            (.branch (fun v => v.isSome)
              (.push 2 (fun v => v.getD false) (.load (fun _ => none) (.goto fun _ => 1)))
              (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool | 0 => s0 | 1 => s1 | 2 => s2
  have h0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have h1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have h2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hp0 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 0, none, mkS l acc []⟩
        (some ⟨some 1, none, mkS [] ((bitEncode l).reverse ++ acc) []⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS [] acc []⟩ = some ⟨some 1, none, mkS [] acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h0]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 0, none, mkS (b :: l) acc []⟩ =
            some ⟨some 0, none, mkS l (false :: b :: true :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h0, h1]; rfl
        have hr := ih (false :: b :: true :: acc)
        have he : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]; simp [List.append_assoc]
        rw [he] at hr; exact evalsToInTime_step hs hr
  have hp1 : ∀ (l acc : List Bool),
      EvalsToInTime tm.step ⟨some 1, none, mkS [] l acc⟩
        (some ⟨none, none, mkS [] [] (l.reverse ++ acc)⟩) (l.length + 1) := by
    intro l; induction l with
    | nil =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] [] acc⟩ = some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, h1]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hs : tm.step ⟨some 1, none, mkS [] (b :: l) acc⟩ =
            some ⟨some 1, none, mkS [] l (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, h1, h2]; rfl
        have hr := ih (b :: acc)
        have he : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
    outputsFun := fun n => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode n)) =
          ⟨some 0, none, mkS (Computability.encodeNat n) [] []⟩ := by
        change initList tm (List.map id (Computability.encodeNat n)) = _; rw [List.map_id]
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (Computability.encodeNat n))) =
          ⟨none, none, mkS [] [] (bitEncode (Computability.encodeNat n))⟩ := by
        change haltList tm (List.map id (bitEncode (Computability.encodeNat n))) = _; rw [List.map_id]
        unfold haltList; congr 1; funext k; fin_cases k <;> rfl
      have r0 := hp0 (Computability.encodeNat n) []
      have r1 := hp1 (bitEncode (Computability.encodeNat n)).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r0 r1
      have hch := evalsToInTime_trans r0 r1
      rw [← hinit, ← hhalt] at hch
      have hlen := length_bitEncode_listBool (Computability.encodeNat n)
      exact evalsToInTime_mono hch (by
        change _ ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval (Computability.encodeNat n).length
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega) }⟩

end Combinators

/- ## Section 3: Derived Poly-Time Operations (Combinatorial via `listFold`) -/

section DerivedOps

/- ### Convenience Composition Helpers -/

lemma listFold_nil {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) :
    listFold step (a, st, []) = st := rfl

lemma listFold_cons {α σ : Type} (step : α × σ × Bool → σ) (a : α) (st : σ) (b : Bool) (bs : List Bool) :
    listFold step (a, st, b :: bs) = listFold step (a, step (a, st, b), bs) := rfl

lemma isPolyTime_comp' {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => g (f x)) :=
  isPolyTime_comp hf hg

lemma isPolyTime_fst_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp hf isPolyTime_fst

lemma isPolyTime_snd_of {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp hf isPolyTime_snd

lemma isPolyTime_singleton {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) :=
  isPolyTime_comp' (isPolyTime_pair hf (isPolyTime_const ([] : List Bool))) isPolyTime_list_cons

lemma isPolyTime_cons_of {α : Type} [BitstringEncoding α] {f : α → Bool} {g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x :: g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_cons

lemma isPolyTime_append_of {α : Type} [BitstringEncoding α] {f g : α → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ g x) :=
  isPolyTime_comp' (isPolyTime_pair hf hg) isPolyTime_list_append

lemma isPolyTime_snoc_of {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x ++ [g x]) :=
  isPolyTime_append_of hf (isPolyTime_singleton hg)

lemma isPolyTime_not_of {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) :=
  isPolyTime_comp' hf isPolyTime_not

lemma isPolyTime_headD_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).headD false) :=
  isPolyTime_comp' hf isPolyTime_list_headD

lemma isPolyTime_tail_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).tail) :=
  isPolyTime_comp' hf isPolyTime_list_tail

lemma isPolyTime_isEmpty_of {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  isPolyTime_comp' hf isPolyTime_list_isEmpty

lemma length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

lemma prefix_length_le {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) : l₁.length ≤ l₂.length := by
  rcases h with ⟨t, rfl⟩; simp

/- ### 1. `delimit` and `popBlock` (Self-Delimiting Packing & Unpacking) -/

private def delimitStep (p : Bool × List Bool × Bool) : List Bool :=
  p.2.1 ++ [true, p.2.2]

private lemma listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    listFold delimitStep (a, acc, bs) ++ [false] = acc ++ delimit bs := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil, delimit]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp [delimit, List.append_assoc]

private lemma length_listFold_delimitStep (a : Bool) (acc bs : List Bool) :
    (listFold delimitStep (a, acc, bs)).length = acc.length + 2 * bs.length := by
  induction bs generalizing acc with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]; dsimp only [delimitStep]
      rw [ih (acc ++ [true, b])]; simp; omega

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have hstep : IsPolyTime delimitStep :=
    isPolyTime_append_of (isPolyTime_fst_of isPolyTime_snd)
      (isPolyTime_cons_of (isPolyTime_const true) (isPolyTime_singleton (isPolyTime_snd_of isPolyTime_snd)))
  have hfold : IsPolyTime (listFold delimitStep) := by
    refine isPolyTime_listFold delimitStep hstep (Polynomial.C 2 * Polynomial.X) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    rw [length_bitEncode_listBool, length_listFold_delimitStep,
      length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_bool,
      length_bitEncode_listBool, length_bitEncode_listBool]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have heq : delimit = fun l => listFold delimitStep (false, [], l) ++ [false] := by
    funext l; rw [listFold_delimitStep]; rfl
  rw [heq]
  exact isPolyTime_append_of
    (isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_id)) hfold)
    (isPolyTime_const [false])

private abbrev PopState := (Bool × Bool) × (List Bool × List Bool)

private def popStep (p : Bool × PopState × Bool) : PopState :=
  let done := p.2.1.1.1
  let readBit := p.2.1.1.2
  let blk := p.2.1.2.1
  let rest := p.2.1.2.2
  let b := p.2.2
  if done then ((true, false), (blk, rest ++ [b]))
  else if readBit then ((false, false), (blk ++ [b], rest))
  else if b then ((false, true), (blk, rest))
  else ((true, false), (blk, rest))

/-- Parse one self-delimiting block from a raw `List Bool`, returning `(ok, blk, rest)`. -/
def popBlock (l : List Bool) : Bool × List Bool × List Bool :=
  let st := listFold popStep (false, ((false, false), ([], [])), l)
  (st.1.1, st.2.1, st.2.2)

private lemma length_popStep_sum (a : Bool) (st : PopState) (bs : List Bool) :
    (listFold popStep (a, st, bs)).2.1.length + (listFold popStep (a, st, bs)).2.2.length ≤
      st.2.1.length + st.2.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [listFold_nil]
  | cons b bs ih =>
      rw [listFold_cons]
      have h1 := ih (popStep (a, st, b))
      have h2 : (popStep (a, st, b)).2.1.length + (popStep (a, st, b)).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        unfold popStep
        rcases st with ⟨⟨d, r⟩, ⟨blk, rest⟩⟩
        cases d <;> cases r <;> cases b <;> simp <;> omega
      simp only [List.length_cons]; omega

lemma length_popBlock_le (l : List Bool) :
    (popBlock l).2.1.length + (popBlock l).2.2.length ≤ l.length := by
  have h := length_popStep_sum false ((false, false), ([], [])) l
  simpa [popBlock] using h

lemma listFold_append (step : α × β × Bool → β) (a : α) (s : β) (l₁ l₂ : List Bool) :
    listFold step (a, s, l₁ ++ l₂) = listFold step (a, listFold step (a, s, l₁), l₂) :=
  List.foldl_append

private lemma listFold_popStep_delimit (a : Bool) (blk acc : List Bool) :
    listFold popStep (a, ((false, false), (acc, [])), delimit blk) =
      ((true, false), (acc ++ blk, [])) := by
  induction blk generalizing acc with
  | nil => simp [delimit, listFold_cons, listFold_nil, popStep]
  | cons b blk ih =>
      simp only [delimit]
      rw [listFold_cons, listFold_cons]
      dsimp only [popStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [b])]; simp [List.append_assoc]

private lemma listFold_popStep_done (a : Bool) (blk rest accR : List Bool) :
    listFold popStep (a, ((true, false), (blk, accR)), rest) =
      ((true, false), (blk, accR ++ rest)) := by
  induction rest generalizing accR with
  | nil => simp [listFold_nil]
  | cons b rest ih =>
      rw [listFold_cons]; dsimp only [popStep]
      simp only [↓reduceIte]
      rw [ih (accR ++ [b])]; simp [List.append_assoc]

lemma popBlock_delimit_append (blk rest : List Bool) :
    popBlock (delimit blk ++ rest) = (true, blk, rest) := by
  dsimp only [popBlock]
  rw [listFold_append, listFold_popStep_delimit, List.nil_append, listFold_popStep_done, List.nil_append]

theorem isPolyTime_popBlock : IsPolyTime popBlock := by
  have hSt : IsPolyTime (fun p : Bool × PopState × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hDone := isPolyTime_fst_of (isPolyTime_fst_of hSt)
  have hRead := isPolyTime_snd_of (isPolyTime_fst_of hSt)
  have hBlk := isPolyTime_fst_of (isPolyTime_snd_of hSt)
  have hRest := isPolyTime_snd_of (isPolyTime_snd_of hSt)
  have hB : IsPolyTime (fun p : Bool × PopState × Bool => p.2.2) := isPolyTime_snd_of isPolyTime_snd
  have hstep : IsPolyTime popStep := by
    unfold popStep
    exact isPolyTime_cond hDone
      (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk (isPolyTime_snoc_of hRest hB)))
      (isPolyTime_cond hRead
        (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_snoc_of hBlk hB) hRest))
        (isPolyTime_cond hB
          (isPolyTime_pair (isPolyTime_const (false, true)) (isPolyTime_pair hBlk hRest))
          (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair hBlk hRest))))
  have hfold : IsPolyTime (listFold popStep) := by
    refine isPolyTime_listFold popStep hstep (Polynomial.C 3 * Polynomial.X + Polynomial.C 15) ?_
    intro a st bs pref hp
    have hplen := prefix_length_le hp
    have hsum := length_popStep_sum a st pref
    have hstlen : (bitEncode (listFold popStep (a, st, pref))).length =
        10 + 6 * (listFold popStep (a, st, pref)).2.1.length +
          3 * (listFold popStep (a, st, pref)).2.2.length := by
      rcases listFold popStep (a, st, pref) with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    have hinplen : (bitEncode (a, st, bs)).length =
        14 + 2 * (6 * st.2.1.length + 3 * st.2.2.length + 10) + 3 * bs.length - 10 := by
      rcases st with ⟨⟨d, r⟩, ⟨b1, b2⟩⟩
      simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold popBlock
  have hrun : IsPolyTime (fun l : List Bool => listFold popStep (false, ((false, false), ([], [])), l)) :=
    isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const ((false, false), (([] : List Bool), ([] : List Bool)))) isPolyTime_id)) hfold
  exact isPolyTime_pair (isPolyTime_fst_of (isPolyTime_fst_of hrun)) (isPolyTime_snd_of hrun)

end DerivedOps
end OMA.H2ScanLibrary

namespace OMA.BoundedDecoder

open ComplexityTheory BitstringEncoding H2ScanLibrary
open PudlakMod1 (exists_compiled_flatProg flatEval)
open PudlakMod2 (U U_mkInstanceBits encodeProg isPolyTime_U)
open PudlakMod3 (mkInstanceBits isPolyTime_mkInstanceBits)

-- A bound measured in list entries, despite the bit encoding used by TM2.
lemma output_bound {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ r : Polynomial ℕ, ∀ x, (f x).length ≤ r.eval x.length := by
  obtain ⟨M⟩ := hf
  refine ⟨(outputPoly M).comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  have hb : (bitEncode (f x)).length ≤ (outputPoly M).eval (bitEncode x).length :=
    output_length_le_outputPoly M x
  rw [length_bitEncode_listBool, length_bitEncode_listBool] at hb
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

-- The padding and running-time clock depend only on the original instance,
-- even though the simulated verifier also receives a solution.
lemma bounded_program (h : List Bool × List Bool → Bool) (hh : IsPolyTime h)
    (m : Polynomial ℕ) :
    ∃ a : List Bool → List Bool, IsPolyTime a ∧
      ∀ x y : List Bool, y.length ≤ m.eval x.length → U (a x, y) = h (x, y) := by
  obtain ⟨M⟩ := hh
  obtain ⟨prog, init, step, sim⟩ :=
    exists_compiled_flatProg M.tm M.inputAlphabet M.outputAlphabet
  let B : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * m + Polynomial.C 1
  let t : Polynomial ℕ :=
    Polynomial.C init * (B + Polynomial.C 1) +
      Polynomial.C step * (M.time.comp B + Polynomial.C 1)
  refine ⟨mkInstanceBits (encodeProg prog) m t,
    isPolyTime_mkInstanceBits (encodeProg prog) m t, ?_⟩
  intro x y hy
  have hB : (bitEncode (x,y)).length ≤ B.eval x.length := by
    rw [PudlakMod3.length_bitEncode_pair]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have htime : M.time.eval (bitEncode (x,y)).length ≤ (M.time.comp B).eval x.length := by
    rw [Polynomial.eval_comp]
    exact H2ScanLibrary.poly_eval_mono M.time hB
  have enough : init * ((bitEncode (x,y)).length + 1) +
      step * (M.time.eval (bitEncode (x,y)).length + 1) ≤ t.eval x.length := by
    simp only [t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hB 1))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right htime 1))
  rw [U_mkInstanceBits, decide_eq_true hy, Bool.true_and]
  exact sim (bitEncode (x,y)) (h (x,y)) (M.time.eval (bitEncode (x,y)).length)
    (M.outputsFun (x,y)) (t.eval x.length) enough

-- The prefix encodes only the query. The rest of the code is a padded
-- program for the decoder, with its original instance already supplied.
def query (z : List Bool) : List Bool := (popBlock z).2.1
noncomputable def value (zy : List Bool × List Bool) : Bool := U ((popBlock zy.1).2.2, zy.2)

lemma query_short (z : List Bool) : (query z).length ≤ z.length :=
  (Nat.le_add_right _ _).trans (length_popBlock_le z)

lemma query_time : IsPolyTime query :=
  isPolyTime_fst_of (isPolyTime_snd_of isPolyTime_popBlock)

lemma value_time : IsPolyTime value := by
  have rest : IsPolyTime (fun z : List Bool => (popBlock z).2.2) :=
    isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_popBlock)
  have first := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) rest
  have args : IsPolyTime (fun zy : List Bool × List Bool => ((popBlock zy.1).2.2, zy.2)) :=
    isPolyTime_pair first isPolyTime_snd
  have h := isPolyTime_comp' args isPolyTime_U
  exact h

-- Stronger uniformity than the first branch requires. The projection
-- and evaluator above are fixed independently of the witness bound.
theorem code (f : List Bool → List Bool) (g : List Bool × List Bool → List Bool)
    (p : Polynomial ℕ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    ∃ e : List Bool → List Bool, IsPolyTime e ∧
      (∀ x, query (e x) = f x) ∧
      ∀ x y, y.length ≤ p.eval (f x).length → value (e x,y) = (g (x,y)).headD false := by
  obtain ⟨r, hr⟩ := output_bound hf
  obtain ⟨a, ha, hrun⟩ := bounded_program (fun xy => (g xy).headD false)
    (isPolyTime_comp' hg isPolyTime_list_headD) (p.comp r)
  refine ⟨fun x => delimit (f x) ++ a x,
    isPolyTime_append_of (isPolyTime_comp' hf isPolyTime_delimit) ha, ?_, ?_⟩
  · intro x
    simp only [query, popBlock_delimit_append]
  · intro x y hy
    simp only [value, popBlock_delimit_append]
    apply hrun
    rw [Polynomial.eval_comp]
    exact hy.trans (H2ScanLibrary.poly_eval_mono p (hr x))

end OMA.BoundedDecoder

-- One bounded fold for splitting a list at the length of another list.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7be464f55f9c332651cc2986cd11db54558513ee/proofs/ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H2.lean#L3265-L3306 (via LTS Wiki)
namespace OMA.H2ScanLibrary
open BitstringEncoding Computability ComplexityTheory StateTransition Turing
private def takeDropStep (p : Bool × (List Bool × List Bool) × Bool) : List Bool × List Bool :=
  if p.2.1.2.isEmpty then p.2.1
  else (p.2.1.1 ++ [p.2.1.2.headD false], p.2.1.2.tail)

def takeDrop (p : List Bool × List Bool) : List Bool × List Bool :=
  listFold takeDropStep (false, ([], p.2), p.1)

private lemma listFold_takeDropStep_spec (a : Bool) (acc rem u : List Bool) :
    listFold takeDropStep (a, (acc, rem), u) = (acc ++ rem.take u.length, rem.drop u.length) := by
  induction u generalizing acc rem with
  | nil => simp [listFold_nil]
  | cons _ u ih =>
      rw [listFold_cons]; dsimp only [takeDropStep]
      cases rem with
      | nil => simp [ih]
      | cons r rem =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          rw [ih (acc ++ [r]) rem]
          simp [List.append_assoc]

lemma takeDrop_eq (u l : List Bool) : takeDrop (u, l) = (l.take u.length, l.drop u.length) := by
  unfold takeDrop; rw [listFold_takeDropStep_spec]; simp

theorem isPolyTime_takeDrop : IsPolyTime takeDrop := by
  have hSt : IsPolyTime (fun p : Bool × (List Bool × List Bool) × Bool => p.2.1) := isPolyTime_fst_of isPolyTime_snd
  have hTaken := isPolyTime_fst_of hSt
  have hRem := isPolyTime_snd_of hSt
  have hstep : IsPolyTime takeDropStep := by
    unfold takeDropStep
    exact isPolyTime_cond (isPolyTime_isEmpty_of hRem) hSt
      (isPolyTime_pair (isPolyTime_snoc_of hTaken (isPolyTime_headD_of hRem)) (isPolyTime_tail_of hRem))
  have hfold : IsPolyTime (listFold takeDropStep) := by
    refine isPolyTime_listFold takeDropStep hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ?_
    intro a ⟨acc, rem⟩ bs pref _
    rw [listFold_takeDropStep_spec]
    simp only [length_bitEncode_pair, length_bitEncode_bool, length_bitEncode_listBool,
      List.length_append, List.length_take, List.length_drop,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold takeDrop
  exact isPolyTime_comp' (isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_const ([] : List Bool)) isPolyTime_snd) isPolyTime_fst)) hfold

end OMA.H2ScanLibrary

namespace OMA.BoundedDecoder

open ComplexityTheory BitstringEncoding H2ScanLibrary
open PudlakMod3 (mkInstanceBits isPolyTime_mkInstanceBits)

-- Reuse the instance constructor's unary witness budget. Two applications
-- of popBlock discard the program and the stored input, respectively.
lemma unary_time (p : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  have dropTime := isPolyTime_snd_of (isPolyTime_snd_of isPolyTime_popBlock)
  have h₀ := isPolyTime_mkInstanceBits [] p 0
  have h₁ := isPolyTime_comp' h₀ dropTime
  have h₂ := isPolyTime_comp' h₁ dropTime
  have h₃ := isPolyTime_comp' h₂ query_time
  convert h₃ using 1
  funext x
  simp only [query, mkInstanceBits, List.append_assoc, popBlock_delimit_append]

-- After discarding one bit per unit of budget, the remaining word is empty
-- exactly when the answer is short enough, including equality.
lemma guard_time (p : Polynomial ℕ) :
    IsPolyTime (fun zy : List Bool × List Bool =>
      decide (zy.2.length ≤ p.eval (query zy.1).length)) := by
  have hq := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) query_time
  have hp := isPolyTime_comp' hq (unary_time p)
  have ha := isPolyTime_pair hp isPolyTime_snd
  have hd := isPolyTime_comp' ha isPolyTime_takeDrop
  have ht := isPolyTime_isEmpty_of (isPolyTime_snd_of hd)
  have empty (s : List Bool) : s.isEmpty = decide (s.length = 0) := by
    cases s <;> simp
  convert ht using 1
  funext zy
  simp only [takeDrop_eq, empty, List.length_drop, List.length_replicate,
    Nat.sub_eq_zero_iff_le]

lemma guarded (R : List Bool × List Bool → Bool) (p : Polynomial ℕ) (b : Bool)
    (hr : IsPolyTime R) :
    IsPolyTime (fun zy : List Bool × List Bool =>
      decide (zy.2.length ≤ p.eval (query zy.1).length) && R (query zy.1, zy.2) &&
        (value zy == b)) := by
  have hq := isPolyTime_comp' (isPolyTime_fst (α := List Bool) (β := List Bool)) query_time
  have hv := isPolyTime_comp' (isPolyTime_pair hq isPolyTime_snd) hr
  have hb := isPolyTime_beq_bool value_time (isPolyTime_const b)
  exact isPolyTime_and (isPolyTime_and (guard_time p) hv) hb

theorem uniform : OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R2.H2 := by
  refine ⟨query, value, query_short, guarded, ?_⟩
  intro F G p hF hG
  obtain ⟨e, he, hq, hg⟩ := code F G p hF hG
  exact ⟨e, he, fun x => ⟨hq x, hg x⟩⟩

end OMA.BoundedDecoder

theorem OMA.solution : OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R2.H2 :=
  OMA.BoundedDecoder.uniform
