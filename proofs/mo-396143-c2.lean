import OMAStatements.S_mo_396143_c2

namespace OMA.P_mo_396143_c2

open OMA.S_mo_396143_c2 OMA.S_mo_396143_c2.Letter

/-! ### Words read by a state machine -/

section machine

variable {σ : Type} (st : σ → Letter → σ) (s0 : σ) (good : σ → Prop)

/-- words of length `k` ending in state `s`, all prefixes good -/
def fib (k : ℕ) (s : σ) : Set (List Letter) :=
  {w | w.length = k ∧ (∀ p, p <+: w → good (p.foldl st s0)) ∧ w.foldl st s0 = s}

instance : Finite Letter :=
  Finite.of_injective (fun x : Letter => decide (x = L)) (by
    intro x y; cases x <;> cases y <;> simp)

lemma fib_finite (k : ℕ) (s : σ) : (fib st s0 good k s).Finite :=
  (List.finite_length_eq Letter k).subset (fun _ h => h.1)

lemma fib_bad (k : ℕ) (s : σ) (h : ¬ good s) : (fib st s0 good k s).ncard = 0 := by
  have : fib st s0 good k s = ∅ := by
    ext w
    simp only [fib, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, h2, h3⟩
    exact h (h3 ▸ h2 w List.prefix_rfl)
  simp [this]

lemma fib_zero_self (h : good s0) : (fib st s0 good 0 s0).ncard = 1 := by
  have : fib st s0 good 0 s0 = {[]} := by
    ext w
    simp only [fib, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_, rfl⟩
      intro p hp
      rw [List.prefix_nil.1 hp]; exact h
  simp [this]

lemma fib_zero_ne (s : σ) (h : s ≠ s0) : (fib st s0 good 0 s).ncard = 0 := by
  have : fib st s0 good 0 s = ∅ := by
    ext w
    simp only [fib, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, List.length_eq_zero_iff]
    rintro ⟨rfl, -, h3⟩
    exact h h3.symm
  simp [this]

/-- good words of length `k` whose state is sent to `s` by the letter `c` -/
def pre (k : ℕ) (c : Letter) (s : σ) : Set (List Letter) :=
  {w | w.length = k ∧ (∀ p, p <+: w → good (p.foldl st s0)) ∧ st (w.foldl st s0) c = s}

lemma fib_succ (k : ℕ) (s : σ) (h : good s) :
    (fib st s0 good (k+1) s).ncard =
      (pre st s0 good k L s).ncard + (pre st s0 good k R s).ncard := by
  have hinj : ∀ c : Letter, Function.Injective (fun w : List Letter => w ++ [c]) := by
    intro c x y hxy
    simpa using hxy
  have hu : fib st s0 good (k+1) s =
      (fun w => w ++ [L]) '' pre st s0 good k L s ∪ (fun w => w ++ [R]) '' pre st s0 good k R s := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases List.eq_nil_or_concat w with rfl | ⟨v, c, rfl⟩
      · simp at h1
      · have hv : v ∈ pre st s0 good k c s := by
          refine ⟨by simpa using h1, ?_, ?_⟩
          · intro p hp
            exact h2 p (hp.trans (by simp))
          · simpa [List.foldl_append] using h3
        cases c
        · exact Or.inl ⟨v, hv, by simp⟩
        · exact Or.inr ⟨v, hv, by simp⟩
    · have key : ∀ c, ∀ v ∈ pre st s0 good k c s, v ++ [c] ∈ fib st s0 good (k+1) s := by
        rintro c v ⟨h1, h2, h3⟩
        have h4 : (v ++ [c]).foldl st s0 = s := by simpa [List.foldl_append] using h3
        refine ⟨by simp [h1], ?_, h4⟩
        intro p hp
        rcases List.prefix_concat_iff.1 hp with h5 | h5
        · rw [h5, h4]; exact h
        · exact h2 p h5
      rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact key L v hv
      · exact key R v hv
  have hfin : ∀ c, (pre st s0 good k c s).Finite := fun c =>
    (List.finite_length_eq Letter k).subset (fun _ h => h.1)
  rw [hu, Set.ncard_union_eq ?_ ((hfin L).image _) ((hfin R).image _),
    Set.ncard_image_of_injective _ (hinj L), Set.ncard_image_of_injective _ (hinj R)]
  rw [Set.disjoint_left]
  rintro _ ⟨v, -, rfl⟩ ⟨u, -, h6⟩
  have := congrArg List.getLast? h6
  simp at this

lemma pre_eq (k : ℕ) (c : Letter) (s t : σ) (h : ∀ x, st x c = s ↔ x = t) :
    pre st s0 good k c s = fib st s0 good k t := by
  ext w; simp only [pre, fib, Set.mem_ofPred_eq, h]

lemma pre_empty (k : ℕ) (c : Letter) (s : σ) (h : ∀ x, st x c ≠ s) :
    (pre st s0 good k c s).ncard = 0 := by
  have : pre st s0 good k c s = ∅ := by
    ext w; simp [pre, h]
  simp [this]

lemma pre_two (k : ℕ) (c : Letter) (s t u : σ) (h : ∀ x, st x c = s ↔ x = t ∨ x = u) (htu : t ≠ u) :
    (pre st s0 good k c s).ncard = (fib st s0 good k t).ncard + (fib st s0 good k u).ncard := by
  rw [← Set.ncard_union_eq ?_ (fib_finite ..) (fib_finite ..)]
  · congr 1
    ext w; simp only [pre, fib, Set.mem_ofPred_eq, h, Set.mem_union]; tauto
  · rw [Set.disjoint_left]
    rintro w ⟨-, -, h1⟩ ⟨-, -, h2⟩
    exact htu (h1.symm.trans h2)

end machine

/-! ### First reading: a walk in a strip -/

/-- number of walks of length `k` from `0` to `p` -/
def c : ℕ → ℤ → ℤ
  | 0, p => if p = 0 then 1 else 0
  | k+1, p => c k (p-1) + c k (p+1)

lemma c_zero : ∀ (k : ℕ) (p : ℤ), (k:ℤ) < |p| → c k p = 0 := by
  intro k
  induction k with
  | zero => intro p hp; simp only [c]; rw [if_neg]; rintro rfl; simp at hp
  | succ k ih =>
    intro p hp
    simp only [c]
    push_cast at hp
    rw [ih, ih, add_zero] <;> (rcases abs_cases p with h | h <;> rw [lt_abs] <;> omega)

lemma c_symm : ∀ (k : ℕ) (p : ℤ), c k (-p) = c k p := by
  intro k
  induction k with
  | zero => intro p; simp [c]
  | succ k ih =>
    intro p
    simp only [c]
    rw [show -p - 1 = -(p+1) by ring, show -p + 1 = -(p-1) by ring, ih, ih, add_comm]

lemma c_choose : ∀ (k m : ℕ), c k (2*m - k) = k.choose m := by
  intro k
  induction k with
  | zero => intro m; cases m with
    | zero => simp [c]
    | succ m => simp only [c]; rw [if_neg (by push_cast; omega)]; simp
  | succ k ih =>
    intro m
    simp only [c]
    cases m with
    | zero =>
      rw [c_zero k _ (by rw [lt_abs]; push_cast; omega)]
      have := ih 0
      simp only [Nat.choose_zero_right] at this ⊢
      rw [← this]; push_cast; ring_nf
    | succ m =>
      rw [Nat.choose_succ_succ]; push_cast
      rw [← ih m, ← ih (m+1)]; push_cast; ring_nf

lemma c_mid (n m : ℕ) (p : ℤ) (h : p = 2 * m) : c (2*n) p = (2*n).choose (n+m) := by
  rw [← c_choose]; congr 1; push_cast; omega

/-- reflection sum -/
def f (a b J k : ℕ) (h : ℤ) : ℤ :=
  c k h + ∑ i ∈ Finset.range J,
    (c k (h + 2*(i+1)*(a+b+2)) + c k (h - 2*(i+1)*(a+b+2))
      - c k (2*(a+1) - h + 2*i*(a+b+2)) - c k (2*(a+1) - h - 2*(i+1)*(a+b+2)))

lemma f_succ (a b J k : ℕ) (h : ℤ) : f a b J (k+1) h = f a b J k (h-1) + f a b J k (h+1) := by
  simp only [f, c]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

lemma f_top (a b J k : ℕ) : f a b J k (a+1) = c k (a+1+2*J*(a+b+2)) := by
  induction J with
  | zero => simp [f]
  | succ J ih =>
    unfold f at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    push_cast; ring_nf

lemma f_bot (a b J k : ℕ) : f a b J k (-b-1) = c k (-b-1-2*J*(a+b+2)) := by
  induction J with
  | zero => simp [f]
  | succ J ih =>
    unfold f at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    push_cast; ring_nf

lemma f_zero (a b J : ℕ) (h : ℤ) (h1 : -b ≤ h) (h2 : h ≤ a) :
    f a b J 0 h = if h = 0 then 1 else 0 := by
  unfold f
  rw [Finset.sum_eq_zero, add_zero]
  · rfl
  · intro i _
    have h3 : (0:ℤ) ≤ i*(a+b+2) := by positivity
    simp only [c]
    rw [if_neg, if_neg, if_neg, if_neg] <;> first | rfl | (intro h4; nlinarith)

def st1 (h : ℤ) : Letter → ℤ
  | L => h + 1
  | R => h - 1

lemma strip (a b n : ℕ) : ∀ k ≤ 2*n, ∀ h : ℤ, -b-1 ≤ h → h ≤ a+1 →
    ((fib st1 0 (fun h : ℤ => -b ≤ h ∧ h ≤ a) k h).ncard : ℤ) = f a b n k h := by
  intro k
  induction k with
  | zero =>
    intro _ h h1 h2
    rcases eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      rw [fib_bad _ _ _ _ _ (by omega), f_bot, c_zero]; · simp
      have : (0:ℤ) ≤ n*(a+b+2) := by positivity
      rw [lt_abs]; right; push_cast; nlinarith
    rcases eq_or_lt_of_le h2 with h4 | h4
    · subst h4
      rw [fib_bad _ _ _ _ _ (by omega), f_top, c_zero]; · simp
      have : (0:ℤ) ≤ n*(a+b+2) := by positivity
      rw [lt_abs]; left; push_cast; nlinarith
    rw [f_zero _ _ _ _ (by omega) (by omega)]
    by_cases h0 : h = 0
    · subst h0; rw [fib_zero_self _ _ _ (by constructor <;> omega)]; simp
    · rw [fib_zero_ne _ _ _ _ h0]; simp [h0]
  | succ k ih =>
    intro hk h h1 h2
    have hn : (n:ℤ)*2 ≤ n*(a+b+2) := by gcongr; omega
    rcases eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      rw [fib_bad _ _ _ _ _ (by omega), f_bot, c_zero]; · simp
      rw [lt_abs]; right; push_cast; nlinarith
    rcases eq_or_lt_of_le h2 with h4 | h4
    · subst h4
      rw [fib_bad _ _ _ _ _ (by omega), f_top, c_zero]; · simp
      rw [lt_abs]; left; push_cast; nlinarith
    rw [fib_succ _ _ _ _ _ (by omega), f_succ, ← ih (by omega) _ (by omega) (by omega),
      ← ih (by omega) _ (by omega) (by omega),
      pre_eq _ _ _ _ _ _ (h-1) (by intro x; simp only [st1]; omega),
      pre_eq _ _ _ _ _ _ (h+1) (by intro x; simp only [st1]; omega)]
    push_cast; rfl

lemma len_count (w : List Letter) : w.length = w.count L + w.count R := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ih] <;> omega

lemma run1 (w : List Letter) : ∀ s : ℤ, w.foldl st1 s = s + w.count L - w.count R := by
  induction w with
  | nil => simp
  | cons x w ih => intro s; cases x <;> simp [ih, st1] <;> ring

lemma words1_eq (n a b : ℕ) :
    words₁ n a b = fib st1 0 (fun h : ℤ => -b ≤ h ∧ h ≤ a) (2*n) 0 := by
  ext w
  simp only [words₁, fib, Set.mem_ofPred_eq, run1, len_count w, freeL, freeR]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun p hp => ?_, by omega⟩
    have := h3 p hp
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by omega, fun p hp => ?_⟩
    have := h2 p hp
    omega

lemma part1 (n a b : ℕ) : ((words₁ n a b).ncard : ℤ) =
      (2 * n).choose n + ∑ j ∈ Finset.range n,
        (2 * ((2 * n).choose (n + (j + 1) * (a + b + 2)) : ℤ)
          - (2 * n).choose (n + (a + 1) + j * (a + b + 2))
          - (2 * n).choose (n + (b + 1) + j * (a + b + 2))) := by
  rw [words1_eq, strip a b n _ le_rfl _ (by omega) (by omega), f, c_mid n 0 _ (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c_mid n ((j+1)*(a+b+2)) _ (by push_cast; ring), ← c_symm _ (0 - _),
    c_mid n ((j+1)*(a+b+2)) _ (by push_cast; ring),
    c_mid n ((a+1) + j*(a+b+2)) _ (by push_cast; ring), ← c_symm _ (_ - _ - _),
    c_mid n ((b+1) + j*(a+b+2)) _ (by push_cast; ring)]
  simp only [← add_assoc]; ring

/-! ### Second reading: generating functions -/

open PowerSeries

/-- the inverse of `1 - X^(2(a+2))` -/
noncomputable def D (a : ℕ) : ℤ⟦X⟧ := invOfUnit (1 - (X^2)^(a+2)) 1

lemma D_mul (a : ℕ) : (1 - (X^2)^(a+2)) * D a = 1 := by
  apply mul_invOfUnit
  simp

/-- coefficient formula for the number of words of length `k` that end in state `(l,r)` -/
noncomputable def G (a l r : ℕ) : ℤ⟦X⟧ :=
  (1 - (X^2)^(a+1))^r * (1 - (X^2)^(a+1-l)) * D a^(r+1)

noncomputable def g (a k l r : ℕ) : ℤ :=
  coeff k (X^(l+r) * ((1 - X^2) * (1 + X^2)^k * G a l r))

lemma coeffB_even : ∀ k e : ℕ, coeff (2*e) ((1 + X^2 : ℤ⟦X⟧)^k) = k.choose e := by
  intro k
  induction k with
  | zero => intro e; cases e <;> simp [coeff_one]
  | succ k ih =>
    intro e
    rw [pow_succ', add_mul, one_mul, map_add, ih, coeff_X_pow_mul']
    cases e with
    | zero => simp
    | succ e =>
      rw [if_pos (by omega), show 2*(e+1)-2 = 2*e by omega, ih, Nat.choose_succ_succ]
      push_cast; ring

lemma coeffB_odd : ∀ k e : ℕ, coeff (2*e+1) ((1 + X^2 : ℤ⟦X⟧)^k) = 0 := by
  intro k
  induction k with
  | zero => intro e; simp [coeff_one]
  | succ k ih =>
    intro e
    rw [pow_succ', add_mul, one_mul, map_add, ih, coeff_X_pow_mul']
    cases e with
    | zero => simp
    | succ e => rw [if_pos (by omega), show 2*(e+1)+1-2 = 2*e+1 by omega, ih]; simp

lemma antisymm (k : ℕ) : coeff (k+1) ((1 - X^2) * (1 + X^2 : ℤ⟦X⟧)^k) = 0 := by
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  rcases Nat.even_or_odd' k with ⟨e, rfl | rfl⟩
  · rw [coeffB_odd]
    split_ifs with h
    · obtain ⟨d, rfl⟩ : ∃ d, e = d+1 := ⟨e-1, by omega⟩
      rw [show 2*(d+1)+1-2 = 2*d+1 by omega, coeffB_odd]; simp
    · simp
  · rw [if_pos (by omega), show 2*e+1+1 = 2*(e+1) by ring, coeffB_even,
      show 2*(e+1)-2 = 2*e by omega, coeffB_even,
      Nat.choose_symm_of_eq_add (show 2*e+1 = (e+1)+e by ring)]
    simp

lemma g_zero (a l r : ℕ) (hl : l ≤ a) : g a 0 l r = if l = 0 ∧ r = 0 then 1 else 0 := by
  unfold g
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h2
    have := congrArg (coeff 0) (D_mul a)
    simp at this
    simp [G, this]
  · omega
  · omega
  · rfl

lemma g_top (a k r : ℕ) : g a k (a+1) r = 0 := by simp [g, G]

lemma g_succ_pos (a k l r : ℕ) (hl : l + 1 ≤ a) :
    g a (k+1) (l+1) r = g a k l r + g a k (l+2) r := by
  obtain ⟨d, rfl⟩ : ∃ d, a = l+1+d := ⟨a-(l+1), by omega⟩
  unfold g
  rw [← coeff_succ_X_mul k, ← coeff_succ_X_mul k, ← map_add]
  congr 1
  unfold G
  rw [show l+1+d+1-(l+1) = d+1 by omega, show l+1+d+1-l = d+2 by omega,
    show l+1+d+1-(l+2) = d by omega]
  ring

lemma g_succ_zero (a k r : ℕ) :
    g a (k+1) 0 (r+1) = g a k 0 r + g a k 1 (r+1) := by
  unfold g
  rw [← coeff_succ_X_mul k, ← coeff_succ_X_mul k, ← map_add]
  congr 1
  unfold G
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  linear_combination (X^(r+1) * (1 - X^2) * (1 + X^2)^k * (1 - (X^2)^(a+1))^(r+1) * D a^(r+1)) * D_mul a

lemma g_succ_zz (a k : ℕ) : g a (k+1) 0 0 = g a k 1 0 := by
  unfold g
  rw [← coeff_succ_X_mul k, ← sub_eq_zero, ← map_sub, ← antisymm k]
  congr 1
  unfold G
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  linear_combination ((1 - X^2) * (1 + X^2)^k) * D_mul a

lemma ordered (a b : ℕ) : ∀ k l r : ℕ, l ≤ a+1 → r ≤ b →
    ((fib step (0,0) (fun s : ℕ × ℕ => s.1 ≤ a ∧ s.2 ≤ b) k (l,r)).ncard : ℤ) = g a k l r := by
  intro k
  induction k with
  | zero =>
    intro l r hl hr
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [fib_bad _ _ _ _ _ (by simp), g_top]; simp
    rw [g_zero _ _ _ (by omega)]
    split_ifs with h0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [fib_zero_self _ _ _ (by simp)]; simp
    · rw [fib_zero_ne _ _ _ _ (by simpa using h0)]; simp
  | succ k ih =>
    intro l r hl hr
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [fib_bad _ _ _ _ _ (by simp), g_top]; simp
    rw [fib_succ _ _ _ _ _ (by constructor <;> simp <;> omega)]
    rcases l with _ | l
    · rw [pre_empty _ _ _ _ L _ (by rintro ⟨x, y⟩; simp [step])]
      rcases r with _ | r
      · rw [pre_eq _ _ _ _ _ _ (1,0), g_succ_zz, ← ih _ _ (by omega) (by omega)]
        · simp
        · rintro ⟨x, y⟩; simp only [step]; split_ifs <;> simp <;> omega
      · rw [pre_two _ _ _ _ _ _ (0,r) (1,r+1), g_succ_zero, ← ih _ _ (by omega) (by omega),
          ← ih _ _ (by omega) (by omega)]
        · simp
        · rintro ⟨x, y⟩; simp only [step]; split_ifs <;> simp <;> omega
        · simp
    · rw [pre_eq _ _ _ _ _ _ (l,r), pre_eq _ _ _ _ _ _ (l+2,r), g_succ_pos _ _ _ _ (by omega),
        ← ih _ _ (by omega) (by omega), ← ih _ _ (by omega) (by omega)]
      · simp
      · rintro ⟨x, y⟩; simp only [step]; split_ifs <;> simp <;> omega
      · rintro ⟨x, y⟩; simp [step]

lemma run2 (w : List Letter) : ∀ s : ℕ × ℕ,
    ((w.foldl step s).1 : ℤ) - (w.foldl step s).2 = s.1 - s.2 + w.count L - w.count R := by
  induction w with
  | nil => simp
  | cons x w ih =>
    intro s
    rw [List.foldl_cons, ih]
    cases x
    · simp [step]; ring
    · simp only [step]; split_ifs <;> simp <;> omega

lemma words2_card (n a b : ℕ) : ((words₂ n a b).ncard : ℤ) =
    ∑ r ∈ Finset.range (min a b + 1), g a (2*n) r r := by
  have h1 : words₂ n a b = ⋃ r ∈ Finset.range (min a b + 1),
      fib step (0,0) (fun s : ℕ × ℕ => s.1 ≤ a ∧ s.2 ≤ b) (2*n) (r,r) := by
    ext w
    have h := run2 w (0,0)
    have h' := len_count w
    simp only [words₂, fib, scan, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h2, h3, h4⟩
      have h5 := h4 w List.prefix_rfl
      refine ⟨(w.foldl step (0,0)).1, by omega, by omega, h4, ?_⟩
      ext
      · rfl
      · simp at h ⊢; omega
    · rintro ⟨r, h2, h3, h4, h5⟩
      rw [h5] at h
      simp at h
      exact ⟨by omega, by omega, h4⟩
  rw [h1]
  have h2 : ∀ m, m ≤ min a b + 1 → (((⋃ r ∈ Finset.range m,
      fib step (0,0) (fun s : ℕ × ℕ => s.1 ≤ a ∧ s.2 ≤ b) (2*n) (r,r)).ncard : ℕ) : ℤ) =
      ∑ r ∈ Finset.range m, g a (2*n) r r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega), ← ordered a b _ _ _ (by omega) (by omega),
        Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm,
        Set.ncard_union_eq ?_ ?_ ?_]
      · push_cast; rfl
      · rw [Set.disjoint_left]
        intro w hw hw'
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hw
        obtain ⟨r, hr, hw⟩ := hw
        have := hw.2.2.symm.trans hw'.2.2
        simp at this
        omega
      · refine (List.finite_length_eq Letter (2*n)).subset fun w hw => ?_
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hw
        obtain ⟨r, -, hw⟩ := hw
        exact hw.1
      · exact fib_finite ..
  exact h2 _ le_rfl

lemma geom (a : ℕ) : ∀ m, m ≤ a+1 →
    (1 - X^2) * ∑ r ∈ Finset.range m, X^(r+r) * G a r r =
      (1 - (X^2)^m) * (1 - (X^2)^(a+1))^m * D a^m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, a = m+d := ⟨a-m, by omega⟩
    unfold G
    rw [show m+d+1-m = d+1 by omega]
    linear_combination (-(1 - (X^2)^m) * (1 - (X^2)^(m+d+1))^m * D (m+d)^m) * D_mul (m+d)

/-- truncated negative binomial series -/
lemma trunc (N : ℕ) (y : ℤ⟦X⟧) : ∀ B : ℕ, ∃ Q : ℤ⟦X⟧,
    (1 - y)^(B+1) * ∑ j ∈ Finset.range (N+1), ((B+j).choose j : ℤ⟦X⟧) * y^j = 1 - y^(N+1) * Q := by
  intro B
  induction B with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one, mul_one]
    exact mul_neg_geom_sum y (N+1)
  | succ B ih =>
    obtain ⟨Q, hQ⟩ := ih
    have h : ∀ M : ℕ, (1 - y) * ∑ j ∈ Finset.range (M+1), ((B+1+j).choose j : ℤ⟦X⟧) * y^j =
        ∑ j ∈ Finset.range (M+1), ((B+j).choose j : ℤ⟦X⟧) * y^j
          - ((B+1+M).choose M : ℤ⟦X⟧) * y^(M+1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih2 =>
        rw [Finset.sum_range_succ, mul_add, ih2, Finset.sum_range_succ _ (M+1)]
        have h3 : (B+1+(M+1)).choose (M+1) = (B+1+M).choose M + (B+(M+1)).choose (M+1) := by
          rw [show B+1+(M+1) = (B+1+M)+1 by ring, Nat.choose_succ_succ,
            show B+(M+1) = B+1+M by ring]
        rw [h3]; push_cast; ring
    refine ⟨Q + (1-y)^(B+1) * ((B+1+N).choose N : ℤ⟦X⟧), ?_⟩
    rw [pow_succ, mul_assoc, h N, mul_sub, hQ]; ring

lemma coeff_mid (n s : ℕ) : coeff (2*n) (((X : ℤ⟦X⟧)^2)^s * (1 + X^2)^(2*n)) = ((2*n).choose (n+s) : ℤ) := by
  rw [← pow_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [show 2*n-2*s = 2*(n-s) by omega, coeffB_even,
      Nat.choose_symm_of_eq_add (show 2*n = (n-s)+(n+s) by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma part2 (n a b : ℕ) : ((words₂ n a b).ncard : ℤ) =
      ∑ i ∈ Finset.range (min a b + 2), ∑ j ∈ Finset.range (n + 1),
        (-1) ^ i * ((min a b + 1).choose i : ℤ) * ((min a b + j).choose j : ℤ) *
          (((2 * n).choose (n + (i * (a + 1) + j * (a + 2))) : ℤ)
            - (2 * n).choose (n + (i * (a + 1) + j * (a + 2)) + (min a b + 1))) := by
  rw [words2_card]
  set B := min a b with hB
  have hBa : B ≤ a := min_le_left _ _
  have h1 : ∑ r ∈ Finset.range (B + 1), g a (2*n) r r =
      coeff (2*n) ((1 + X^2)^(2*n) *
        ((1 - (X^2)^(B+1)) * (1 - (X^2)^(a+1))^(B+1) * D a^(B+1))) := by
    rw [← geom a (B+1) (by omega), Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold g; congr 1; ring
  rw [h1]
  obtain ⟨Q, hQ⟩ := trunc n ((X^2)^(a+2)) B
  have h2 : D a^(B+1) = ∑ j ∈ Finset.range (n+1), ((B+j).choose j : ℤ⟦X⟧) * ((X^2)^(a+2))^j
      + ((X^2)^(a+2))^(n+1) * (Q * D a^(B+1)) := by
    have h3 : (1 - (X^2)^(a+2))^(B+1) * D a^(B+1) = 1 := by rw [← mul_pow, D_mul, one_pow]
    linear_combination (∑ j ∈ Finset.range (n+1), ((B+j).choose j : ℤ⟦X⟧) * ((X^2)^(a+2))^j) * h3
      - D a^(B+1) * hQ
  have h4 : (1 - (X^2)^(a+1) : ℤ⟦X⟧)^(B+1) =
      ∑ i ∈ Finset.range (B+2), (-1)^i * ((B+1).choose i : ℤ⟦X⟧) * ((X^2)^(a+1))^i := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow]; ring
  have h5 : (1 + X^2)^(2*n) * ((1 - (X^2)^(B+1)) * (1 - (X^2)^(a+1))^(B+1) * D a^(B+1)) =
      (∑ i ∈ Finset.range (B+2), ∑ j ∈ Finset.range (n+1),
        C ((-1)^i * ((B+1).choose i : ℤ) * ((B+j).choose j : ℤ)) *
          ((X^2)^(i*(a+1)+j*(a+2)) * (1 + X^2)^(2*n)
            - (X^2)^(i*(a+1)+j*(a+2)+(B+1)) * (1 + X^2)^(2*n)))
      + X^(2*(a+2)*(n+1)) * ((1 + X^2)^(2*n) * ((1 - (X^2)^(B+1)) * (1 - (X^2)^(a+1))^(B+1) *
          (Q * D a^(B+1)))) := by
    have h6 : (∑ i ∈ Finset.range (B+2), ∑ j ∈ Finset.range (n+1),
        C ((-1)^i * ((B+1).choose i : ℤ) * ((B+j).choose j : ℤ)) *
          ((X^2)^(i*(a+1)+j*(a+2)) * (1 + X^2)^(2*n)
            - (X^2)^(i*(a+1)+j*(a+2)+(B+1)) * (1 + X^2 : ℤ⟦X⟧)^(2*n))) =
        (1 + X^2)^(2*n) * (1 - (X^2)^(B+1)) * ((1 - (X^2)^(a+1))^(B+1) *
          ∑ j ∈ Finset.range (n+1), ((B+j).choose j : ℤ⟦X⟧) * ((X^2)^(a+2))^j) := by
      rw [h4, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [h6]
    conv_lhs => rw [h2]
    ring
  rw [h5, map_add, coeff_X_pow_mul', if_neg (by nlinarith), add_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, map_sub, coeff_mid, coeff_mid, add_assoc n]

/-! ### Catalan numbers -/

lemma catalan_sub (n : ℕ) : ((2*n).choose n : ℤ) - (2*n).choose (n+1) = catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n = n by omega] at h2
  rw [Nat.centralBinom] at h1
  have h3 : ((n:ℤ)+1) * (((2*n).choose n : ℤ) - (2*n).choose (n+1)) = (n+1) * catalan n := by
    zify at h1 h2
    linear_combination -h1 - h2
  exact mul_left_cancel₀ (by positivity) h3

lemma cat1 (n a : ℕ) (h : n ≤ a) : (words₁ n a 0).ncard = catalan n := by
  have h1 := part1 n a 0
  zify
  rw [h1, ← catalan_sub, sub_eq_add_neg]
  congr 1
  rcases n with _ | n
  · simp
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · rw [Nat.choose_eq_zero_of_lt (show 2*(n+1) < n+1+(0+1)*(a+0+2) by omega),
      Nat.choose_eq_zero_of_lt (show 2*(n+1) < n+1+(a+1)+0*(a+0+2) by omega)]
    simp
  · intro j _
    rw [Nat.choose_eq_zero_of_lt (show 2*(n+1) < n+1+(j+1+1)*(a+0+2) by nlinarith),
      Nat.choose_eq_zero_of_lt (show 2*(n+1) < n+1+(a+1)+(j+1)*(a+0+2) by nlinarith),
      Nat.choose_eq_zero_of_lt (show 2*(n+1) < n+1+(0+1)+(j+1)*(a+0+2) by nlinarith)]
    simp

lemma cat2 (n a : ℕ) (h : n ≤ a) : (words₂ n a 0).ncard = catalan n := by
  have h1 := part2 n a 0
  zify
  rw [h1, ← catalan_sub, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have : 1 * (a+2) ≤ j * (a+2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.choose_eq_zero_of_lt (show 2*n < n+(0*(a+1)+j*(a+2)) by omega),
      Nat.choose_eq_zero_of_lt (show 2*n < n+(0*(a+1)+j*(a+2))+(min a 0+1) by omega)]; simp
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : 1 * (a+1) ≤ i * (a+1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.choose_eq_zero_of_lt (show 2*n < n+(i*(a+1)+j*(a+2)) by omega),
      Nat.choose_eq_zero_of_lt (show 2*n < n+(i*(a+1)+j*(a+2))+(min a 0+1) by omega)]; simp
  · simp

end OMA.P_mo_396143_c2

theorem OMA.solution : type_of% @OMA.S_mo_396143_c2.main := by
  intro n a b
  refine ⟨OMA.P_mo_396143_c2.part1 n a b, OMA.P_mo_396143_c2.part2 n a b, ?_⟩
  rintro rfl h
  exact ⟨OMA.P_mo_396143_c2.cat1 n a h, OMA.P_mo_396143_c2.cat2 n a h⟩
