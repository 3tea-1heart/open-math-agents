import OMAStatements.S_mo_467220
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_467220.Sol

open OMA.S_mo_467220

/-! Part 1 -/

def litP (n : Nat) : Lit (n + 1) := ⟨⟨0, Nat.succ_pos n⟩, true⟩
def litN (n : Nat) : Lit (n + 1) := ⟨⟨0, Nat.succ_pos n⟩, false⟩

def U (n : Nat) : CNF3 (n + 1) := [⟨litP n, litP n, litP n⟩, ⟨litN n, litN n, litN n⟩]

def InCl : ∀ n, CNF3 n → Prop
  | 0, φ => φ = []
  | n + 1, φ => φ = [] ∨ φ = U n

def decCl : ∀ n, CNF3 n → Bool
  | 0, φ => decide (φ = [])
  | n + 1, φ => decide (φ = [] ∨ φ = U n)

theorem decCl_iff : ∀ n φ, decCl n φ = true ↔ InCl n φ := by
  intro n φ
  cases n with
  | zero => simp [decCl, InCl]
  | succ n => simp [decCl, InCl]

theorem U_unsat (n : Nat) : ¬ Satisfiable (U n) := by
  rintro ⟨α, h⟩
  cases hα : α ⟨0, Nat.succ_pos n⟩ <;>
    simp [U, evalCNF, evalClause, evalLit, litP, litN, hα] at h

theorem nil_sat (n : Nat) : Satisfiable ([] : CNF3 n) := ⟨fun _ => true, rfl⟩

open Classical in
noncomputable def red (v : Nat) (φ : CNF3 v) : CNF3 1 :=
  if Satisfiable φ then [] else U 0

theorem part1 :
    (∃ (InClass : ∀ n, CNF3 n → Prop)
       (decideClass : ∀ n, CNF3 n → Bool)
       (deg c : Nat)
       (nVars : Nat → Nat)
       (reduce : ∀ v, CNF3 v → CNF3 (nVars v)),
      (∀ n φ, decideClass n φ = true ↔ InClass n φ) ∧
      (∀ v, nVars v ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, (reduce v φ).length ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, InClass (nVars v) (reduce v φ)) ∧
      (∀ v φ, Satisfiable φ ↔ Satisfiable (reduce v φ)) ∧
      (∀ n, ∃ enum : Fin (2 ^ n) → Option (CNF3 n),
        ∀ φ, InClass n φ → ∃ idx, enum idx = some φ)) := by
  refine ⟨InCl, decCl, 0, 2, fun _ => 1, red, decCl_iff, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp
  · intro v φ
    unfold red; split_ifs <;> simp [U]
  · intro v φ
    show red v φ = [] ∨ red v φ = U 0
    unfold red; split_ifs <;> simp
  · intro v φ
    unfold red
    by_cases h : Satisfiable φ
    · rw [if_pos h]; exact ⟨fun _ => nil_sat 1, fun _ => h⟩
    · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h' => absurd h' (U_unsat 0)⟩
  · intro n
    cases n with
    | zero =>
      refine ⟨fun _ => some [], fun φ hφ => ⟨⟨0, by norm_num⟩, ?_⟩⟩
      show some [] = some φ
      rw [show φ = [] from hφ]
    | succ n =>
      refine ⟨fun i => if i.val = 0 then some [] else some (U n), fun φ hφ => ?_⟩
      have h2 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
      rcases hφ with h | h
      · exact ⟨⟨0, by omega⟩, by simp [h]⟩
      · exact ⟨⟨1, h2⟩, by simp [h]⟩

/-! Part 2 -/

theorem anyBelow_iff : ∀ (m : Nat) (f : Nat → Bool), anyBelow m f = true ↔ ∃ i < m, f i = true := by
  intro m f
  induction m with
  | zero => simp [anyBelow]
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨m, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases him : i = m
      · subst him; exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

theorem divmod_low (x w j : Nat) (hj : j < w) : x % 2 ^ w / 2 ^ j % 2 = x / 2 ^ j % 2 := by
  have : 2 ^ w = 2 ^ j * 2 ^ (w - j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 2 (by omega)

theorem getBit_next0 (w M : Nat) (b : Bool) (hw : 0 < w) :
    getBit (nextMask w M b) 0 = b := by
  unfold getBit nextMask
  rw [divmod_low _ _ _ hw]
  cases b <;> simp [Nat.mul_add_mod]

theorem getBit_nextS (w M : Nat) (b : Bool) (j : Nat) (hj : j + 1 < w) :
    getBit (nextMask w M b) (j + 1) = getBit M j := by
  unfold getBit nextMask
  rw [divmod_low _ _ _ hj]
  congr 2
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
  congr 1
  cases b <;> simp <;> omega

def enc (w : Nat) (β : Nat → Bool) (g : Nat) : Nat → Nat
  | 0 => g
  | k + 1 => nextMask w (enc w β g k) (β k)

theorem enc_bit (w : Nat) (β : Nat → Bool) (g : Nat) :
    ∀ k j, j < w → j < k → getBit (enc w β g k) j = β (k - 1 - j) := by
  intro k
  induction k with
  | zero => intro j _ h; omega
  | succ k ih =>
    intro j hw hk
    cases j with
    | zero => simp only [enc]; rw [getBit_next0 _ _ _ (by omega)]; simp
    | succ j =>
      simp only [enc]; rw [getBit_nextS _ _ _ _ hw, ih j (by omega) (by omega)]
      congr 1; omega

theorem enc_congr (w : Nat) (β β' : Nat → Bool) (g : Nat) :
    ∀ k, (∀ v < k, β v = β' v) → enc w β g k = enc w β' g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [enc]
    rw [ih (fun v hv => h v (by omega)), h k (by omega)]

theorem enc_lt (w : Nat) (β : Nat → Bool) (g : Nat) (hg : g < 2 ^ w) :
    ∀ k, enc w β g k < 2 ^ w := by
  intro k
  cases k with
  | zero => exact hg
  | succ k => exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem litWin {n : Nat} (w k : Nat) (β : Nat → Bool) (g : Nat) (l : Lit n)
    (h1 : l.var.val ≤ k) (h2 : k - l.var.val ≤ w) :
    evalLitWin k (enc w β g k) (β k) l = evalLit (fun v : Fin n => β v.val) l := by
  unfold evalLitWin evalLit
  have hv : (if (l.var.val == k) = true then β k else getBit (enc w β g k) (k - 1 - l.var.val))
      = β l.var.val := by
    by_cases hk : l.var.val = k
    · simp [hk]
    · have : (l.var.val == k) = false := by simp [hk]
      rw [this]; simp only [Bool.false_eq_true, if_false]
      rw [enc_bit w β g k _ (by omega) (by omega)]
      congr 1; omega
  simp only [hv]

theorem clauseWin {n : Nat} (w k : Nat) (β : Nat → Bool) (g : Nat) (c : Clause3 n)
    (hk : maxVar c = k) (hw : maxVar c - minVar c ≤ w) :
    evalClauseWin k (enc w β g k) (β k) c = evalClause (fun v : Fin n => β v.val) c := by
  unfold maxVar at hk hw
  unfold minVar at hw
  unfold evalClauseWin evalClause
  rw [litWin w k β g c.l1 (by omega) (by omega), litWin w k β g c.l2 (by omega) (by omega),
    litWin w k β g c.l3 (by omega) (by omega)]

theorem clause_congr {n : Nat} (β β' : Nat → Bool) (c : Clause3 n) (k : Nat)
    (hk : maxVar c < k) (h : ∀ v < k, β v = β' v) :
    evalClause (fun v : Fin n => β v.val) c = evalClause (fun v : Fin n => β' v.val) c := by
  unfold maxVar at hk
  unfold evalClause evalLit
  simp only [h c.l1.var.val (by omega), h c.l2.var.val (by omega), h c.l3.var.val (by omega)]

theorem maxVar_lt {n : Nat} (c : Clause3 n) : maxVar c < n := by
  unfold maxVar
  have := c.l1.var.isLt; have := c.l2.var.isLt; have := c.l3.var.isLt
  omega

theorem sound {n : Nat} (w : Nat) (φ : CNF3 n) (hW : IsWindowed w φ) :
    ∀ k M, dpTable w φ k M = true → ∃ β : Nat → Bool, ∃ g < 2 ^ w, M = enc w β g k ∧
      ∀ c ∈ φ, maxVar c < k → evalClause (fun v : Fin n => β v.val) c = true := by
  intro k
  induction k with
  | zero =>
    intro M hM
    simp only [dpTable, decide_eq_true_eq] at hM
    exact ⟨fun _ => false, M, hM, rfl, fun c _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro M hM
    simp only [dpTable, Bool.and_eq_true, decide_eq_true_eq] at hM
    obtain ⟨_, hany⟩ := hM
    rw [anyBelow_iff] at hany
    obtain ⟨P, _, hP⟩ := hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hP
    obtain ⟨hprev, hcase⟩ := hP
    obtain ⟨β, g, hg, hPe, hcl⟩ := ih P hprev
    have key : ∀ b : Bool, nextMask w P b = M → checkClausesAt φ k P b = true →
        ∃ β : Nat → Bool, ∃ g < 2 ^ w, M = enc w β g (k + 1) ∧
          ∀ c ∈ φ, maxVar c < k + 1 → evalClause (fun v : Fin n => β v.val) c = true := by
      intro b hM hchk
      let β' : Nat → Bool := fun v => if v = k then b else β v
      have hagree : ∀ v < k, β v = β' v := by
        intro v hv; simp only [β']; rw [if_neg (by omega)]
      have hPe' : P = enc w β' g k := hPe.trans (enc_congr w β β' g k hagree)
      refine ⟨β', g, hg, ?_, ?_⟩
      · simp only [enc]; rw [← hPe']; simp only [β', if_true]; exact hM.symm
      · intro c hc hck
        by_cases hlt : maxVar c < k
        · rw [← clause_congr β β' c k hlt hagree]; exact hcl c hc hlt
        · have hk : maxVar c = k := by omega
          unfold checkClausesAt at hchk
          rw [List.all_eq_true] at hchk
          have := hchk c hc
          rw [hk] at this; simp only [beq_self_eq_true, if_true] at this
          rw [← clauseWin w k β' g c hk (hW c hc)]
          rw [hPe'] at this
          have hb : β' k = b := by simp [β']
          rw [hb]; exact this
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key false h1 h2
    · exact key true h1 h2

theorem complete {n : Nat} (w : Nat) (φ : CNF3 n) (hW : IsWindowed w φ) (β : Nat → Bool)
    (hsat : ∀ c ∈ φ, evalClause (fun v : Fin n => β v.val) c = true) :
    ∀ k, dpTable w φ k (enc w β 0 k) = true := by
  intro k
  induction k with
  | zero => simp [dpTable, enc, Nat.two_pow_pos]
  | succ k ih =>
    simp only [dpTable, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨enc_lt w β 0 (Nat.two_pow_pos w) (k + 1), ?_⟩
    rw [anyBelow_iff]
    refine ⟨enc w β 0 k, enc_lt w β 0 (Nat.two_pow_pos w) k, ?_⟩
    have hchk : checkClausesAt φ k (enc w β 0 k) (β k) = true := by
      unfold checkClausesAt
      rw [List.all_eq_true]
      intro c hc
      by_cases hk : maxVar c = k
      · simp only [hk, beq_self_eq_true, if_true]
        rw [clauseWin w k β 0 c hk (hW c hc)]; exact hsat c hc
      · have : (maxVar c == k) = false := by simp [hk]
        simp [this]
    cases hb : β k
    · rw [hb] at hchk; simp [ih, enc, hb, hchk]
    · rw [hb] at hchk; simp [ih, enc, hb, hchk]

theorem part2 : ∀ (w n : Nat) (φ : CNF3 n),
      IsWindowed w φ → (windowedDP w φ = true ↔ Satisfiable φ) := by
  intro w n φ hW
  constructor
  · intro h
    unfold windowedDP at h
    rw [anyBelow_iff] at h
    obtain ⟨M, _, hM⟩ := h
    obtain ⟨β, g, _, _, hcl⟩ := sound w φ hW n M hM
    refine ⟨fun v => β v.val, ?_⟩
    unfold evalCNF; rw [List.all_eq_true]
    intro c hc; exact hcl c hc (maxVar_lt c)
  · rintro ⟨α, hα⟩
    let β : Nat → Bool := fun v => if h : v < n then α ⟨v, h⟩ else false
    have hβ : (fun v : Fin n => β v.val) = α := by
      funext v; simp [β, v.isLt]
    have hsat : ∀ c ∈ φ, evalClause (fun v : Fin n => β v.val) c = true := by
      rw [hβ]; unfold evalCNF at hα; rw [List.all_eq_true] at hα; exact hα
    unfold windowedDP; rw [anyBelow_iff]
    exact ⟨enc w β 0 n, enc_lt w β 0 (Nat.two_pow_pos w) n, complete w φ hW β hsat n⟩

theorem aux : type_of% @OMA.S_mo_467220.main := ⟨part1, part2⟩

end OMA.S_mo_467220.Sol

theorem OMA.solution : type_of% @OMA.S_mo_467220.main := OMA.S_mo_467220.Sol.aux
