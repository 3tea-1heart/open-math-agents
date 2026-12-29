import OMAStatements.S_mo_219521_c2

namespace OMA.P_mo_219521_c2
open OMA.S_mo_219521_c2 Equiv.Perm

/-! ### Basic facts on windows -/

lemma uniq {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) {i i' : ℕ}
    (hw : ∀ j < n, b ((i + j) % 2 ^ n) = b ((i' + j) % 2 ^ n)) : i % 2 ^ n = i' % 2 ^ n := by
  have hpos : 0 < 2 ^ n := by positivity
  obtain ⟨p, -, hp⟩ := h (fun j => b ((i + j.val) % 2 ^ n))
  have h1 := hp ⟨i % 2 ^ n, Nat.mod_lt _ hpos⟩ (fun j => by simp [Nat.add_mod])
  have h2 := hp ⟨i' % 2 ^ n, Nat.mod_lt _ hpos⟩ (fun j => by
    have := hw j.val j.isLt
    simp only [Nat.mod_add_mod]; exact this.symm)
  have := h1.trans h2.symm
  simpa using this

lemma congr_db {n : ℕ} {b b' : ℕ → Bool} (h : IsDeBruijn n b) (e : ∀ i < 2 ^ n, b' i = b i) :
    IsDeBruijn n b' := by
  have hpos : 0 < 2 ^ n := by positivity
  intro u
  have : ∀ (i : Fin (2 ^ n)) (j : Fin n),
      b' ((i.val + j.val) % 2 ^ n) = b ((i.val + j.val) % 2 ^ n) :=
    fun i j => e _ (Nat.mod_lt _ hpos)
  simp only [this]
  exact h u

/-! ### Lower bound -/

lemma exists_const {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) (a : Bool) :
    ∃ p < 2 ^ n, ∀ j < n, b ((p + j) % 2 ^ n) = a := by
  obtain ⟨p, hp, -⟩ := h (fun _ => a)
  exact ⟨p.val, p.isLt, fun j hj => hp ⟨j, hj⟩⟩

lemma const_pos {n : ℕ} {b : ℕ → Bool} (h1 : IsDeBruijn n b)
    (h2 : IsDeBruijn (n + 1) b) (a : Bool) {p : ℕ}
    (hp : ∀ j < n, b ((p + j) % 2 ^ n) = a) : p = 0 ∨ 2 ^ n ≤ p + n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hp0, hpn⟩ := hcon
  have hM : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hp' : ∀ j < n, b (p + j) = a := fun j hj => by
    have := hp j hj
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hl : b (p - 1) ≠ a := by
    intro hh
    have := uniq h1 (i := p - 1) (i' := p) (fun j hj => by
      rw [hp j hj, Nat.mod_eq_of_lt (by omega)]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hh
      · have := hp' (j - 1) (by omega)
        rwa [show p + (j - 1) = p - 1 + j by omega] at this)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hr : b (p + n) ≠ a := by
    intro hh
    have := uniq h1 (i := p + 1) (i' := p) (fun j hj => by
      rw [hp j hj, Nat.mod_eq_of_lt (by omega)]
      rcases Nat.lt_or_ge (j + 1) n with hj0 | hj0
      · have := hp' (j + 1) hj0
        rwa [show p + (j + 1) = p + 1 + j by omega] at this
      · rwa [show p + n = p + 1 + j by omega] at hh)
    rcases Nat.lt_or_ge (p + 1) (2 ^ n) with h3 | h3
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [show p + 1 = 2 ^ n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this
      omega
  obtain ⟨q, hq, hqa⟩ := exists_const h2 a
  have hq' : ∀ j < n, b ((q + 1 + j) % 2 ^ (n + 1)) = a := fun j hj => by
    have := hqa (j + 1) (by omega)
    rwa [show q + (j + 1) = q + 1 + j by omega] at this
  have hqn : b ((q + 1 + n) % 2 ^ (n + 1)) ≠ a := by
    intro hh
    have := uniq h2 (i := q + 1) (i' := q) (fun j hj => by
      rw [hqa j hj]
      rcases Nat.lt_or_ge j n with hj0 | hj0
      · exact hq' j hj0
      · rwa [show j = n by omega])
    rw [Nat.mod_eq_of_lt hq] at this
    rcases Nat.lt_or_ge (q + 1) (2 ^ (n + 1)) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at this; omega
    · rw [show q + 1 = 2 ^ (n + 1) by omega, Nat.mod_self] at this; omega
  have key := uniq h2 (i := q + 1) (i' := p) (fun j hj => by
    rw [Nat.mod_eq_of_lt (show p + j < 2 ^ (n + 1) by omega)]
    rcases Nat.lt_or_ge j n with hj0 | hj0
    · rw [hq' j hj0, hp' j hj0]
    · have : j = n := by omega
      subst this
      revert hqn hr
      cases b ((q + 1 + j) % 2 ^ (j + 1)) <;> cases b (p + j) <;> cases a <;> simp)
  rw [Nat.mod_eq_of_lt (show p < 2 ^ (n + 1) by omega)] at key
  rcases Nat.lt_or_ge (q + 1) (2 ^ (n + 1)) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at key
    apply hl
    have := hqa 0 (by omega)
    rwa [Nat.add_zero, Nat.mod_eq_of_lt hq, show q = p - 1 by omega] at this
  · rw [show q + 1 = 2 ^ (n + 1) by omega, Nat.mod_self] at key; omega

lemma prefix_const {n : ℕ} {b : ℕ → Bool} (h1 : IsDeBruijn n b)
    (h2 : IsDeBruijn (n + 1) b) : ∃ a, ∀ j < n, b j = a := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  obtain ⟨p, hp, hpa⟩ := exists_const h1 true
  obtain ⟨q, hq, hqa⟩ := exists_const h1 false
  rcases const_pos h1 h2 true hpa with h | h
  · subst h
    exact ⟨true, fun j hj => by
      have := hpa j hj
      rwa [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this⟩
  rcases const_pos h1 h2 false hqa with h' | h'
  · subst h'
    exact ⟨false, fun j hj => by
      have := hqa j hj
      rwa [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this⟩
  exfalso
  rcases le_total p q with hh | hh
  · have a1 := hpa (q - p) (by omega)
    have a2 := hqa 0 (by omega)
    rw [show p + (q - p) = q + 0 by omega, a2] at a1
    simp at a1
  · have a1 := hqa (p - q) (by omega)
    have a2 := hpa 0 (by omega)
    rw [show q + (p - q) = p + 0 by omega, a2] at a1
    simp at a1

lemma no_two {n m : ℕ} {b : ℕ → Bool} (hn : 0 < n) (hnm : n < m) (h1 : IsDeBruijn n b)
    (h2 : IsDeBruijn (n + 1) b) (h3 : IsDeBruijn m b) (h4 : IsDeBruijn (m + 1) b) : False := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  obtain ⟨a, ha⟩ := prefix_const h3 h4
  have := uniq h1 (i := 1) (i' := 0) (fun j hj => by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ha _ (by omega),
      ha _ (by omega)])
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma lower {n : ℕ → ℕ} (hn : n ∈ Admissible) (i : ℕ) : (if i = 0 then 1 else 2 * i) ≤ n i := by
  obtain ⟨hm, hpos, b, hb⟩ := hn
  have key : ∀ i, 2 * i + 1 ≤ n i ∨ (2 * i ≤ n i ∧ ∃ k < i, n (k + 1) = n k + 1) := by
    intro i
    induction i with
    | zero => left; have := hpos 0; omega
    | succ i ih =>
      have hlt : n i < n (i + 1) := hm (Nat.lt_succ_self i)
      rcases ih with h | ⟨h, k, hk, hk'⟩
      · by_cases h' : n (i + 1) = n i + 1
        · right; exact ⟨by omega, i, by omega, h'⟩
        · left; omega
      · right
        refine ⟨?_, k, by omega, hk'⟩
        by_contra hc
        have h' : n (i + 1) = n i + 1 := by omega
        exact no_two (hpos k) (hm hk) (hb k) (hk' ▸ hb (k + 1)) (hb i) (h' ▸ hb (i + 1))
  have h0 := hpos i
  split_ifs with hi
  · omega
  · rcases key i with h | ⟨h, -⟩ <;> omega

/-! ### Merging two cycles of a permutation -/

lemma merge {E : Type*} [Finite E] [DecidableEq E] (σ : Equiv.Perm E) {e e' : E}
    (h : ¬ SameCycle σ e e') :
    (∀ x y, SameCycle σ x y → SameCycle (σ * Equiv.swap e e') x y) ∧
      SameCycle (σ * Equiv.swap e e') e e' := by
  set τ := σ * Equiv.swap e e' with hτ
  have t1 : τ e = σ e' := by simp [hτ]
  have t2 : τ e' = σ e := by simp [hτ]
  have t3 : ∀ x, x ≠ e → x ≠ e' → τ x = σ x := fun x h1 h2 => by
    simp [hτ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hstep : ∀ x, SameCycle τ x (τ x) := fun x => ⟨1, by simp⟩
  have hk : ∀ k : ℕ, SameCycle τ e ((σ ^ (k + 1)) e') := by
    intro k
    induction k with
    | zero => simpa [← t1] using hstep e
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hx : (σ ^ (k + 1)) e' = e'
      · rw [hx, ← t1]; exact hstep e
      · by_cases hx' : (σ ^ (k + 1)) e' = e
        · exact absurd (SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hx'⟩) h
        · rw [← t3 _ hx' hx]; exact ih.trans (hstep _)
  have hee : SameCycle τ e e' := by
    have := hk (orderOf σ - 1)
    rwa [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at this
  have hs : ∀ x, SameCycle τ x (σ x) := by
    intro x
    by_cases h1 : x = e
    · subst h1; rw [← t2]; exact hee.trans (hstep _)
    · by_cases h2 : x = e'
      · subst h2; rw [← t1]; exact hee.symm.trans (hstep _)
      · rw [← t3 x h1 h2]; exact hstep x
  refine ⟨?_, hee⟩
  intro x y hxy
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih ⟨(k : ℤ), by simp⟩).trans (hs _)

/-! ### The extension step -/

/-- The cyclic windows of length `n + 2` of a circular word of length `2 ^ n`. -/
def c (n : ℕ) (b : ℕ → Bool) (i : ℕ) : Fin (n + 2) → Bool := fun j => b ((i + j.val) % 2 ^ n)

/-- Compatible permutations that keep the steps of the given word. -/
def P (n : ℕ) (b : ℕ → Bool) (σ : Equiv.Perm (Fin (n + 2) → Bool)) : Prop :=
  (∀ e (j : Fin (n + 1)), σ e j.castSucc = e j.succ) ∧
    ∀ i, i + 1 < 2 ^ n → σ (c n b i) = c n b (i + 1)

lemma c_mod {n : ℕ} {b : ℕ → Bool} {i i' : ℕ} (h : i % 2 ^ n = i' % 2 ^ n) : c n b i = c n b i' := by
  funext j
  simp only [c]
  rw [Nat.add_mod, h, ← Nat.add_mod]

lemma c_shift {n : ℕ} {b : ℕ → Bool} (i : ℕ) (j : Fin (n + 1)) :
    c n b (i + 1) j.castSucc = c n b i j.succ := by
  simp only [c, Fin.val_castSucc, Fin.val_succ]
  congr 2; ring

lemma c_uniq {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) {i i' : ℕ}
    (hw : ∀ j : Fin n, c n b i j.castSucc.castSucc = c n b i' j.castSucc.castSucc) :
    i % 2 ^ n = i' % 2 ^ n :=
  uniq h (fun j hj => hw ⟨j, hj⟩)

lemma c_uniq1 {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) {i i' : ℕ}
    (hw : ∀ j : Fin n, c n b i j.castSucc.succ = c n b i' j.castSucc.succ) :
    i % 2 ^ n = i' % 2 ^ n := by
  have : (i + 1) % 2 ^ n = (i' + 1) % 2 ^ n := c_uniq h (fun j => by
    rw [c_shift, c_shift]; exact hw j)
  exact Nat.ModEq.add_right_cancel' 1 this

lemma exists_P {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) : ∃ σ, P n b σ := by
  classical
  let g : (Fin (n + 1) → Bool) → Bool := fun v =>
    if hv : ∃ i, ∀ j, c n b i j.succ = v j then
      xor (c n b hv.choose 0) (c n b (hv.choose + 1) (Fin.last _)) else false
  let f : (Fin (n + 2) → Bool) → (Fin (n + 2) → Bool) := fun e =>
    Fin.snoc (α := fun _ => Bool) (fun j => e j.succ) (xor (e 0) (g (fun j => e j.succ)))
  have f1 : ∀ e (j : Fin (n + 1)), f e j.castSucc = e j.succ := fun e j => by simp [f]
  have f2 : ∀ e, f e (Fin.last _) = xor (e 0) (g (fun j => e j.succ)) := fun e => by simp [f]
  have hinj : Function.Injective f := by
    intro e e' hee
    have ht : ∀ j : Fin (n + 1), e j.succ = e' j.succ := fun j => by rw [← f1 e, ← f1 e', hee]
    have h0 : e 0 = e' 0 := by
      have := congrFun hee (Fin.last _)
      rw [f2, f2, show (fun j : Fin (n + 1) => e j.succ) = fun j => e' j.succ from funext ht] at this
      revert this; cases e 0 <;> cases e' 0 <;> simp
    funext j
    exact Fin.cases h0 ht j
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), f1, ?_⟩
  intro i _
  show f (c n b i) = _
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [f2]
    have hv : ∃ i', ∀ j, c n b i' j.succ = (fun j : Fin (n + 1) => c n b i j.succ) j :=
      ⟨i, fun _ => rfl⟩
    have hs := c_uniq1 h (fun j => hv.choose_spec j.castSucc)
    have e1 : c n b hv.choose = c n b i := c_mod hs
    have e2 : c n b (hv.choose + 1) = c n b (i + 1) := c_mod (Nat.ModEq.add_right 1 hs)
    simp only [g]
    rw [dif_pos hv, e1, e2]
    simp
  · rw [f1, c_shift]

/-- the word `x u y` -/
def mk {n : ℕ} (x : Bool) (u : Fin n → Bool) (y : Bool) : Fin (n + 2) → Bool :=
  Fin.cons (α := fun _ => Bool) x (Fin.snoc (α := fun _ => Bool) u y)

lemma mk0 {n : ℕ} (x : Bool) (u : Fin n → Bool) (y : Bool) : mk x u y 0 = x := rfl
lemma mkm {n : ℕ} (x : Bool) (u : Fin n → Bool) (y : Bool) (j : Fin n) :
    mk x u y j.castSucc.succ = u j := by simp [mk]
lemma mkl {n : ℕ} (x : Bool) (u : Fin n → Bool) (y : Bool) :
    mk x u y (Fin.last n).succ = y := by simp [mk]
lemma ext3 {n : ℕ} {e e' : Fin (n + 2) → Bool} (h0 : e 0 = e' 0)
    (hm : ∀ j : Fin n, e j.castSucc.succ = e' j.castSucc.succ)
    (hl : e (Fin.last n).succ = e' (Fin.last n).succ) : e = e' := by
  funext j
  exact Fin.cases h0 (fun j => Fin.lastCases hl hm j) j

lemma transitive {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) :
    ∃ σ, P n b σ ∧ ∀ e, SameCycle σ (c n b 0) e := by
  classical
  have hN : 0 < 2 ^ n := by positivity
  obtain ⟨σ₀, hσ₀⟩ := exists_P h
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (P n b))
    (fun σ => (Finset.univ.filter (fun e => SameCycle σ (c n b 0) e)).card) ⟨σ₀, by simpa using hσ₀⟩
  replace hσ : P n b σ := by simpa using hσ
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨hc, hf⟩ := hσ
  set O : (Fin (n + 2) → Bool) → Prop := fun e => SameCycle σ (c n b 0) e with hO
  -- two edges with the same end are in the orbit together
  have linkT : ∀ e e' : Fin (n + 2) → Bool, (∀ j : Fin (n + 1), e j.succ = e' j.succ) →
      (∀ i, i + 1 < 2 ^ n → ¬ ∀ j : Fin (n + 1), c n b i j.succ = e j.succ) → O e → O e' := by
    intro e e' ht hv he
    by_contra he'
    have hne : ¬ SameCycle σ e e' := fun hh => he' (SameCycle.trans he hh)
    obtain ⟨m1, m2⟩ := merge σ hne
    have hP : P n b (σ * Equiv.swap e e') := by
      constructor
      · intro x j
        rw [Equiv.Perm.mul_apply, hc]
        by_cases h1 : x = e
        · subst h1; rw [Equiv.swap_apply_left]; exact (ht j).symm
        · by_cases h2 : x = e'
          · subst h2; rw [Equiv.swap_apply_right]; exact ht j
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro i hi
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hf i hi]
        · intro hh; exact hv i hi (fun j => by rw [hh])
        · intro hh; exact hv i hi (fun j => by rw [hh, ht])
    have hle := hmax _ (by simpa using hP)
    refine absurd hle (not_le.mpr (Finset.card_lt_card ?_))
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e', by simpa using (m1 _ _ he).trans m2, by simpa using he'⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact m1 _ _ hx
  have linkS : ∀ e e' : Fin (n + 2) → Bool,
      (∀ j : Fin (n + 1), e j.castSucc = e' j.castSucc) →
      (∀ i, ¬ ∀ j : Fin (n + 1), c n b i j.castSucc = e j.castSucc) → O e → O e' := by
    intro e e' ht hv he
    have k1 : ∀ x (j : Fin (n + 1)), (σ⁻¹ x) j.succ = x j.castSucc := fun x j => by
      rw [← hc (σ⁻¹ x)]; simp
    have := linkT (σ⁻¹ e) (σ⁻¹ e') (fun j => by rw [k1, k1, ht])
      (fun i _ hh => hv (i + 1) (fun j => by rw [c_shift, hh, k1]))
      (by simpa [hO] using he)
    simpa [hO] using this
  have hOc' : ∀ i, i < 2 ^ n → O (c n b i) := by
    intro i
    induction i with
    | zero => intro _; exact SameCycle.refl _ _
    | succ i ih =>
      intro hi
      rw [← hf i hi]
      have := ih (by omega)
      simpa [hO] using this
  have hOc : ∀ i, O (c n b i) := fun i => by
    rw [c_mod (Nat.mod_mod i (2 ^ n)).symm]; exact hOc' _ (Nat.mod_lt _ hN)
  -- three edges of each block hang together
  have block : ∀ (e : Fin (n + 2) → Bool), O e → (∀ i, c n b i ≠ e) →
      ∀ x y, O (mk x (fun j => e j.castSucc.succ) y) := by
    intro e he hne
    set u : Fin n → Bool := fun j => e j.castSucc.succ with hu
    obtain ⟨i, hi⟩ : ∃ i, ∀ j : Fin n, c n b i j.castSucc.succ = u j := by
      obtain ⟨i, hi, -⟩ := h u
      refine ⟨i.val + 2 ^ n - 1, fun j => ?_⟩
      rw [← c_shift, ← hi j]
      simp only [c, Fin.val_castSucc]
      rw [show i.val + 2 ^ n - 1 + 1 + j.val = i.val + j.val + 2 ^ n by omega, Nat.add_mod_right]
    have hu1 : ∀ k, (∀ j : Fin n, c n b k j.castSucc.succ = u j) → c n b k = c n b i :=
      fun k hk => c_mod (c_uniq1 h (fun j => by rw [hk, hi]))
    set x0 := c n b i 0 with hx0
    set y0 := c n b i (Fin.last n).succ with hy0
    have hci : c n b i = mk x0 u y0 := ext3 rfl (fun j => by rw [mkm, hi]) (by rw [mkl])
    have hee : e = mk (e 0) u (e (Fin.last n).succ) := ext3 rfl (fun j => by rw [mkm]) (by rw [mkl])
    have LT : ∀ x x', O (mk x u (!y0)) → O (mk x' u (!y0)) := fun x x' =>
      linkT _ _ (fun j => by simp [mk]) (fun k _ hk => by
        have h1 := hu1 k (fun j => by rw [hk, mkm])
        have h2 := hk (Fin.last n)
        rw [mkl, h1] at h2
        rw [← hy0] at h2; simp at h2)
    have LS : ∀ y y', O (mk (!x0) u y) → O (mk (!x0) u y') := fun y y' =>
      linkS _ _ (fun j => by
        refine Fin.cases rfl (fun j => ?_) j
        rw [← Fin.succ_castSucc, mkm, mkm]) (fun k hk => by
        have h1 := hu1 k (fun j => by
          have := hk j.succ
          rwa [← Fin.succ_castSucc, mkm] at this)
        have h2 := hk 0
        rw [Fin.castSucc_zero, mk0, h1] at h2
        simp [← hx0] at h2)
    have hO1 : O (mk x0 u y0) := hci ▸ hOc i
    have hO2 : O (mk (!x0) u (!y0)) := by
      by_cases h1 : e (Fin.last n).succ = !y0
      · rw [hee, h1] at he; exact LT _ _ he
      · have h1' : e (Fin.last n).succ = y0 := by
          revert h1; cases e (Fin.last n).succ <;> cases y0 <;> simp
        by_cases h2 : e 0 = !x0
        · rw [hee, h2] at he; exact LS _ _ he
        · have h2' : e 0 = x0 := by revert h2; cases e 0 <;> cases x0 <;> simp
          exact absurd (by rw [hci, hee, h1', h2']) (hne i)
    intro x y
    by_cases hx : x = x0
    · by_cases hy : y = y0
      · rw [hx, hy]; exact hO1
      · have : y = !y0 := by revert hy; cases y <;> cases y0 <;> simp
        rw [this]; exact LT _ _ hO2
    · have : x = !x0 := by revert hx; cases x <;> cases x0 <;> simp
      rw [this]; exact LS _ _ hO2
  -- moving on by one letter
  have step : ∀ u : Fin n → Bool, (∀ x y, O (mk x u y)) → ∀ y, ∃ u' : Fin n → Bool,
      (∀ x z, O (mk x u' z)) ∧
      ∀ j : Fin n, u' j = Fin.snoc (α := fun _ => Bool) u y j.succ := by
    intro u hu y
    let E : Bool → Fin (n + 2) → Bool := fun z =>
      Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) u y) z
    have hE : ∀ z, O (E z) := by
      intro z
      have k1 : ∀ x (j : Fin (n + 1)), (σ⁻¹ x) j.succ = x j.castSucc := fun x j => by
        rw [← hc (σ⁻¹ x)]; simp
      have k2 : σ⁻¹ (E z) = mk ((σ⁻¹ (E z)) 0) u y :=
        ext3 rfl (fun j => by rw [mkm, k1]; simp [E]) (by rw [mkl, k1]; simp [E])
      have := hu ((σ⁻¹ (E z)) 0) y
      rw [← k2] at this
      simpa [hO] using this
    obtain ⟨z, hz⟩ : ∃ z, ∀ i, c n b i ≠ E z := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon true
      obtain ⟨i', hi'⟩ := hcon false
      have : c n b i = c n b i' := c_mod (c_uniq h (fun j => by rw [hi, hi']; simp [E]))
      rw [hi, hi'] at this
      have := congrFun this (Fin.last _)
      simp [E] at this
    refine ⟨_, block (E z) (hE z) hz, fun j => ?_⟩
    simp only [E]
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  -- the starting block
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → Bool, ∀ x y, O (mk x u₀ y) := by
    set d := c n b (2 ^ n - 1) with hd
    have hOd : O (mk (!(d 0)) (fun j => d j.castSucc.succ) (d (Fin.last n).succ)) := by
      refine linkT d _ (fun j => ?_) (fun i hi hh => ?_) (hOc _)
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [mkl]
        · rw [mkm]
      · have := c_uniq1 h (fun j => hh j.castSucc)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
    refine ⟨_, block _ hOd (fun i hi => ?_)⟩
    have h1 : c n b i = d := c_mod (c_uniq1 h (fun j => by rw [hi, mkm]))
    have h2 := congrFun hi 0
    rw [h1, mk0] at h2
    simp at h2
  have reach : ∀ (t : ℕ → Bool) (k : ℕ), k ≤ n → ∃ u : Fin n → Bool, (∀ x y, O (mk x u y)) ∧
      ∀ j : Fin n, n ≤ j.val + k → u j = t (j.val + k - n) := by
    intro t k
    induction k with
    | zero => intro _; exact ⟨u₀, hu₀, fun j hj => absurd j.isLt (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, hut⟩ := ih (by omega)
      obtain ⟨u', hu', huu⟩ := step u hu (t k)
      refine ⟨u', hu', fun j hj => ?_⟩
      rw [huu]
      by_cases hjn : j.val + 1 < n
      · rw [show j.succ = Fin.castSucc ⟨j.val + 1, hjn⟩ from rfl, Fin.snoc_castSucc,
          hut _ (by simp only; omega)]
        congr 1; simp only; omega
      · rw [show j.succ = Fin.last n from Fin.ext (by simp; omega), Fin.snoc_last]
        congr 1; omega
  intro e
  obtain ⟨u, hu, hut⟩ := reach (fun k => if hk : k < n then e (Fin.castSucc ⟨k, hk⟩).succ else false)
    n le_rfl
  have : e = mk (e 0) u (e (Fin.last n).succ) := ext3 rfl (fun j => by
    rw [mkm, hut j (by omega)]
    simp) (by rw [mkl])
  rw [this]
  exact hu _ _

lemma extend {n : ℕ} {b : ℕ → Bool} (h : IsDeBruijn n b) :
    ∃ b', IsDeBruijn (n + 2) b' ∧ ∀ i < 2 ^ n, b' i = b i := by
  classical
  obtain ⟨σ, ⟨hc, hf⟩, hσ⟩ := transitive h
  have hM : 0 < 2 ^ (n + 2) := by positivity
  have hcyc : σ.IsCycleOn ((Finset.univ : Finset (Fin (n + 2) → Bool)) : Set _) := by
    refine ⟨by simp, fun x _ y _ => (hσ x).symm.trans (hσ y)⟩
  have hcard : (Finset.univ : Finset (Fin (n + 2) → Bool)).card = 2 ^ (n + 2) := by simp
  set b' : ℕ → Bool := fun k => (σ ^ k) (c n b 0) 0 with hb'
  have hw : ∀ (j : ℕ) (hj : j < n + 2) (k : ℕ), (σ ^ k) (c n b 0) ⟨j, hj⟩ = b' (k + j) := by
    intro j
    induction j with
    | zero => intro _ k; rfl
    | succ j ih =>
      intro hj k
      have := hc ((σ ^ k) (c n b 0)) ⟨j, by omega⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ'] at this
      rw [show k + (j + 1) = k + 1 + j by omega, ← ih (by omega) (k + 1)]
      exact this.symm
  have hper : ∀ k, b' (k % 2 ^ (n + 2)) = b' k := by
    intro k
    simp only [hb']
    rw [(hcyc.pow_apply_eq_pow_apply (Finset.mem_univ (c n b 0))).mpr]
    rw [hcard]; exact Nat.mod_modEq _ _
  refine ⟨b', fun u => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, hiu⟩ := hcyc.exists_pow_eq (Finset.mem_univ (c n b 0)) (Finset.mem_univ u)
    rw [hcard] at hi
    refine ⟨⟨i, hi⟩, fun j => ?_, fun i' hi' => ?_⟩
    · simp only [hper]
      rw [← hw j.val j.isLt, hiu]
    · simp only [hper] at hi'
      have : (σ ^ i'.val) (c n b 0) = (σ ^ i) (c n b 0) := by
        rw [hiu]; funext j; rw [← hi' j, ← hw j.val j.isLt]
      rw [hcyc.pow_apply_eq_pow_apply (Finset.mem_univ _), hcard] at this
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i'.isLt hi)
  · have : ∀ i, i < 2 ^ n → (σ ^ i) (c n b 0) = c n b i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hf i hi]
    simp only [hb']
    rw [this i hi]
    simp [c, Nat.mod_eq_of_lt hi]

/-! ### The infinite sequence -/

def w0 (i : ℕ) : Bool := decide (i = 1 ∨ i = 2)

lemma w0_1 : IsDeBruijn 1 w0 := by unfold IsDeBruijn w0 ExistsUnique; decide +kernel
lemma w0_2 : IsDeBruijn 2 w0 := by unfold IsDeBruijn w0 ExistsUnique; decide +kernel

noncomputable def s : (k : ℕ) → {b : ℕ → Bool // IsDeBruijn (2 * k + 2) b}
  | 0 => ⟨w0, w0_2⟩
  | k + 1 => ⟨(extend (s k).2).choose, (extend (s k).2).choose_spec.1⟩

lemma s_succ (k i : ℕ) (hi : i < 2 ^ (2 * k + 2)) : (s (k + 1)).1 i = (s k).1 i :=
  (extend (s k).2).choose_spec.2 i hi

lemma s_le {k m : ℕ} (hkm : k ≤ m) (i : ℕ) (hi : i < 2 ^ (2 * k + 2)) :
    (s m).1 i = (s k).1 i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [s_succ m i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))), ih]

lemma s_diag (k i : ℕ) (hi : i < 2 ^ (2 * k + 2)) : (s i).1 i = (s k).1 i := by
  rcases le_total k i with h | h
  · exact s_le h i hi
  · refine (s_le h i ?_).symm
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))

end OMA.P_mo_219521_c2

open OMA.S_mo_219521_c2 OMA.P_mo_219521_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_219521_c2.main := by
  refine ⟨⟨?_, ?_, fun i => (s i).1 i, ?_⟩, fun n hn i => lower hn i⟩
  · intro i j hij
    simp only
    split_ifs <;> omega
  · intro i
    simp only
    split_ifs <;> omega
  · intro i
    rcases i with _ | k
    · exact congr_db w0_1 (fun i hi => s_diag 0 i (lt_trans hi (by norm_num)))
    · simp only [Nat.succ_ne_zero, if_false]
      exact congr_db (s k).2 (fun i hi => s_diag k i hi)
