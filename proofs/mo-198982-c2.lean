import OMAStatements.S_mo_198982_c2
namespace OMA.P_mo_198982_c2

abbrev V := ℤ → ZMod 2

def M (f : V) : V := fun i => f (i - 1) + f (i + 1)

lemma add_self' (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma M_add (f g : V) : M (f + g) = M f + M g := by
  funext i; simp only [M, Pi.add_apply]; ring

lemma Mn_add (n : ℕ) (f g : V) : M^[n] (f + g) = M^[n] f + M^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, M_add, ih]

lemma Mn_shift (n : ℕ) (f : V) (a : ℤ) :
    M^[n] (fun x => f (x + a)) = fun x => (M^[n] f) (x + a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    congr 1
    funext i
    simp only [M]
    congr 2 <;> ring

lemma M_pow (k : ℕ) (f : V) (x : ℤ) :
    (M^[2 ^ k] f) x = f (x - 2 ^ k) + f (x + 2 ^ k) := by
  induction k generalizing f x with
  | zero => simp [M]
  | succ k ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, ih]
    have e1 : x - 2 ^ k - 2 ^ k = x - 2 ^ (k + 1) := by ring
    have e2 : x - 2 ^ k + 2 ^ k = x := by ring
    have e3 : x + 2 ^ k - 2 ^ k = x := by ring
    have e4 : x + 2 ^ k + 2 ^ k = x + 2 ^ (k + 1) := by ring
    rw [e1, e2, e3, e4]
    linear_combination add_self' (f x)

lemma coneR (k : ℕ) : ∀ (d : V) (x : ℤ), (∀ y, x - k ≤ y → y < x + k → d y = 0) →
    (M^[k] d) x = d (x + k) := by
  induction k with
  | zero => intro d x _; simp
  | succ k ih =>
    intro d x h
    push_cast at h
    rw [Function.iterate_succ_apply, ih]
    · simp only [M]
      rw [h (x + k - 1) (by omega) (by omega), zero_add]
      push_cast; congr 1; ring
    · intro y h1 h2
      simp only [M]
      rw [h _ (by omega) (by omega), h _ (by omega) (by omega), add_zero]

lemma coneL (k : ℕ) : ∀ (d : V) (x : ℤ), (∀ y, x - k < y → y ≤ x + k → d y = 0) →
    (M^[k] d) x = d (x - k) := by
  induction k with
  | zero => intro d x _; simp
  | succ k ih =>
    intro d x h
    push_cast at h
    rw [Function.iterate_succ_apply, ih]
    · simp only [M]
      rw [h (x - k + 1) (by omega) (by omega), add_zero]
      push_cast; congr 1; ring
    · intro y h1 h2
      simp only [M]
      rw [h _ (by omega) (by omega), h _ (by omega) (by omega), add_zero]

lemma zero_of_window (n : ℕ) (hn : 1 ≤ n) (d : V) (hd : M^[n] d = d)
    (h0 : ∀ y : ℤ, 0 ≤ y → y < 2 * n → d y = 0) : d = 0 := by
  have key : ∀ k : ℕ, ∀ y : ℤ, -k ≤ y → y < 2 * n + k → d y = 0 := by
    intro k
    induction k with
    | zero => intro y h1 h2; exact h0 y (by simpa using h1) (by simpa using h2)
    | succ k ih =>
      intro y h1 h2
      push_cast at h1 h2
      rcases lt_trichotomy y (-k) with h | h | h
      · have := coneL n d (y + n) (fun z a b => ih z (by omega) (by omega))
        rw [hd, ih (y + n) (by omega) (by omega)] at this
        rw [this]; congr 1; ring
      · exact ih y (by omega) (by omega)
      · by_cases h3 : y < 2 * n + k
        · exact ih y (by omega) h3
        · have := coneR n d (y - n) (fun z a b => ih z (by omega) (by omega))
          rw [hd, ih (y - n) (by omega) (by omega)] at this
          rw [this]; congr 1; ring
  funext y
  exact key y.natAbs y (by omega) (by omega)

lemma spatial (n : ℕ) (hn : 1 ≤ n) (f : V) (hf : M^[n] f = f) :
    ∃ L : ℕ, L ≠ 0 ∧ ∀ x : ℤ, f (x + L) = f x := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (i : ℕ) (t : Fin (2 * n)) => f ((t : ℕ) + (i : ℤ)))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  have hz : (fun x => f (x + i)) + (fun x => f (x + j)) = (0 : V) := by
    apply zero_of_window n hn
    · rw [Mn_add, Mn_shift, Mn_shift, hf]
    · intro y h1 h2
      have := congrFun he ⟨y.toNat, by omega⟩
      simp only [Int.toNat_of_nonneg h1] at this
      simp only [Pi.add_apply]
      rw [this, add_self']
  refine ⟨j - i, by omega, fun x => ?_⟩
  have := congrFun hz (x - i)
  simp only [Pi.add_apply, Pi.zero_apply] at this
  rw [Nat.cast_sub hlt.le]
  have e1 : x - i + i = x := by ring
  have e2 : x - i + j = x + (j - i) := by ring
  rw [e1, e2] at this
  exact (CharTwo.add_eq_zero.mp this).symm

/-- period `q * m` and all class sums zero -/
def E (q m : ℕ) : Set V := {f | (∀ x : ℤ, f (x + q * m) = f x) ∧
  ∀ r : ℤ, ∑ j ∈ Finset.range m, f (r + q * j) = 0}

lemma sum_step (h m : ℕ) (f : V) (hf : ∀ x : ℤ, f (x + (2 ^ h : ℕ) * m) = f x) (s : ℤ) :
    ∑ j ∈ Finset.range m, f (s + (2 ^ h : ℕ) + (2 ^ h : ℕ) * j)
      = ∑ j ∈ Finset.range m, f (s + (2 ^ h : ℕ) * j) := by
  have a := Finset.sum_range_succ (fun j : ℕ => f (s + (2 ^ h : ℕ) * j)) m
  have b := Finset.sum_range_succ' (fun j : ℕ => f (s + (2 ^ h : ℕ) * j)) m
  rw [a, hf] at b
  simp only [Nat.cast_zero, mul_zero, add_zero] at b
  rw [add_right_cancel b]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; push_cast; ring

lemma pow_mem_E (h m : ℕ) (f : V) (hf : ∀ x : ℤ, f (x + (2 ^ h : ℕ) * m) = f x) :
    M^[2 ^ h] f ∈ E (2 ^ h) m := by
  constructor
  · intro x
    rw [← congrFun (Mn_shift (2 ^ h) f _) x]
    exact congrArg (fun g : V => (M^[2 ^ h] g) x) (funext hf)
  · intro r
    have step := sum_step h m f hf
    have t := step (r - (2 ^ h : ℕ))
    have t2 := step r
    rw [sub_add_cancel] at t
    simp only [M_pow, Finset.sum_add_distrib]
    have u1 : ∑ j ∈ Finset.range m, f (r + (2 ^ h : ℕ) * j - 2 ^ h)
        = ∑ j ∈ Finset.range m, f (r - (2 ^ h : ℕ) + (2 ^ h : ℕ) * j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
    have u2 : ∑ j ∈ Finset.range m, f (r + (2 ^ h : ℕ) * j + 2 ^ h)
        = ∑ j ∈ Finset.range m, f (r + (2 ^ h : ℕ) + (2 ^ h : ℕ) * j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
    rw [u1, u2, t2, ← t, add_self']

lemma mem_E_of_fixed (n : ℕ) (hn : 1 ≤ n) (f : V) (hf : M^[n] f = f) :
    ∃ h m : ℕ, Odd m ∧ f ∈ E (2 ^ h) m := by
  obtain ⟨L, hL, hp⟩ := spatial n hn f hf
  obtain ⟨h, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hL
  refine ⟨h, m, hm, ?_⟩
  have hfix : M^[2 ^ h * n] f = f := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed hf _
  have e : 2 ^ h * n = 2 ^ h + 2 ^ h * (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp; ring
  rw [e, Function.iterate_add_apply] at hfix
  rw [← hfix]
  apply pow_mem_E
  intro x
  rw [← congrFun (Mn_shift _ f _) x]
  refine congrArg (fun g : V => (M^[2 ^ h * (n - 1)] g) x) (funext fun y => ?_)
  have := hp y
  push_cast at this ⊢
  exact this

lemma E_finite (q m : ℕ) (hq : 0 < q) (hm : 0 < m) : Finite (E q m) := by
  apply Finite.of_injective (fun (f : E q m) (t : Fin (q * m)) => f.1 ((t : ℕ) : ℤ))
  intro f g hfg
  apply Subtype.ext
  have hpos : (0 : ℤ) < q * m := by positivity
  have red : ∀ u ∈ E q m, ∀ x : ℤ, u (x % (q * m)) = u x := by
    intro u hu x
    have hper : Function.Periodic u ((q : ℤ) * m) := hu.1
    have := hper.int_mul (x / (q * m)) (x % (q * m))
    rw [← this]; congr 1
    simp only [Int.cast_id]
    exact Int.emod_add_ediv_mul x (q * m)
  funext x
  have h1 := Int.emod_nonneg x hpos.ne'
  have h2 := Int.emod_lt_of_pos x hpos
  have := congrFun hfg ⟨(x % (q * m)).toNat, by zify; rw [Int.toNat_of_nonneg h1]; exact h2⟩
  simp only [Int.toNat_of_nonneg h1] at this
  rwa [red _ f.2, red _ g.2] at this

lemma inj_E (h m : ℕ) (hm : Odd m) (f g : V) (hf : f ∈ E (2 ^ h) m) (hg : g ∈ E (2 ^ h) m)
    (hfg : M^[2 ^ h] f = M^[2 ^ h] g) : f = g := by
  set u : V := f + g with hu
  have h0 : M^[2 ^ h] u = 0 := by
    rw [hu, Mn_add, hfg]; funext x; exact add_self' _
  have h2 : Function.Periodic u (2 * 2 ^ h : ℤ) := by
    intro x
    have := congrFun h0 (x + 2 ^ h)
    rw [M_pow] at this
    have e1 : x + 2 ^ h - 2 ^ h = x := by ring
    have e2 : x + 2 ^ h + 2 ^ h = x + 2 * 2 ^ h := by ring
    rw [e1, e2] at this
    exact (CharTwo.add_eq_zero.mp this).symm
  have hm' : ∀ x : ℤ, u (x + (2 ^ h : ℕ) * m) = u x := by
    intro x; simp only [hu, Pi.add_apply, hf.1 x, hg.1 x]
  obtain ⟨t, rfl⟩ := hm
  have h1 : Function.Periodic u ((2 ^ h : ℕ) : ℤ) := by
    intro x
    rw [← hm' x, ← h2.nat_mul t (x + (2 ^ h : ℕ))]
    congr 1; push_cast; ring
  have hz : ∀ x, u x = 0 := by
    intro x
    have s : ∑ j ∈ Finset.range (2 * t + 1), u (x + (2 ^ h : ℕ) * j) = 0 := by
      simp only [hu, Pi.add_apply, Finset.sum_add_distrib, hf.2 x, hg.2 x, add_zero]
    have c : ∀ j ∈ Finset.range (2 * t + 1), u (x + (2 ^ h : ℕ) * j) = u x := by
      intro j _
      rw [mul_comm]; exact h1.nat_mul j x
    rw [Finset.sum_congr rfl c, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
    push_cast at s
    linear_combination s - (t : ZMod 2) * add_self' (u x)
  funext x
  exact CharTwo.add_eq_zero.mp (hz x)

lemma fixed_of_mem_E (h m : ℕ) (hm : Odd m) (f : V) (hf : f ∈ E (2 ^ h) m) :
    ∃ n : ℕ, 1 ≤ n ∧ M^[n] f = f := by
  have := E_finite (2 ^ h) m (by positivity) hm.pos
  let A : E (2 ^ h) m → E (2 ^ h) m := fun g => ⟨M^[2 ^ h] g.1, pow_mem_E h m g.1 g.2.1⟩
  have hA : Function.Injective A := fun a b hab =>
    Subtype.ext (inj_E h m hm _ _ a.2 b.2 (congrArg Subtype.val hab))
  obtain ⟨k, hk, hfix⟩ := hA.mem_periodicPts ⟨f, hf⟩
  refine ⟨2 ^ h * k, Nat.mul_pos (by positivity) hk, ?_⟩
  have sc : ∀ g : E (2 ^ h) m, (A^[k] g).1 = (M^[2 ^ h])^[k] g.1 := by
    have : Function.Semiconj (Subtype.val : E (2 ^ h) m → V) A (M^[2 ^ h]) := fun _ => rfl
    exact fun g => this.iterate_right k g
  rw [Function.iterate_mul, ← sc ⟨f, hf⟩]
  exact congrArg Subtype.val hfix

open OMA.S_mo_198982_c2

/-- the symbol as an element of the field with two elements -/
def c (w : ℤ → Bool) : V := fun i => if w i = true then 1 else 0

lemma c_inj : Function.Injective c := by
  intro v w h
  funext i
  have := congrFun h i
  simp only [c] at this
  cases hv : v i <;> cases hw : w i <;> simp_all

lemma c_rule (n : ℕ) (w : ℤ → Bool) : c (rule90^[n] w) = M^[n] (c w) := by
  have h : Function.Semiconj c rule90 M := by
    intro w
    funext i
    simp only [c, rule90, M]
    by_cases h1 : w (i - 1) = true <;> by_cases h2 : w (i + 1) = true <;> simp [h1, h2]
    exact (add_self' 1).symm
  exact h.iterate_right n w

lemma even_iff (w : ℤ → Bool) (q m : ℕ) (r : ℤ) :
    Even ((Finset.range m).filter fun j : ℕ => w (r + q * j) = true).card ↔
      ∑ j ∈ Finset.range m, c w (r + q * j) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.natCast_card_filter]
  rfl

lemma descr : periodic = {w | ∃ h m : ℕ, Odd m ∧ (∀ i : ℤ, w (i + 2 ^ h * m) = w i) ∧
      ∀ r : ℕ, r < 2 ^ h →
        Even ((Finset.range m).filter fun j : ℕ => w (r + 2 ^ h * j) = true).card} := by
  ext w
  simp only [periodic, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hw⟩
    obtain ⟨h, m, hm, hE⟩ := mem_E_of_fixed n hn (c w) (by rw [← c_rule, hw])
    refine ⟨h, m, hm, fun i => ?_, fun r _ => ?_⟩
    · have := hE.1 i
      simp only [c] at this
      push_cast at this
      cases h1 : w (i + 2 ^ h * m) <;> cases h2 : w i <;> simp_all
    · have := (even_iff w (2 ^ h) m r).mpr (hE.2 r)
      push_cast at this
      exact this
  · rintro ⟨h, m, hm, hp, hs⟩
    have hp' : ∀ x : ℤ, c w (x + (2 ^ h : ℕ) * m) = c w x := by
      intro x
      simp only [c]
      push_cast
      rw [hp]
    have base : ∀ r : ℕ, r < 2 ^ h → ∑ j ∈ Finset.range m, c w (r + (2 ^ h : ℕ) * j) = 0 := by
      intro r hr
      rw [← even_iff]
      have := hs r hr
      push_cast
      exact this
    -- class sums do not depend on the representative of the class
    have step : ∀ s : ℤ, ∑ j ∈ Finset.range m, c w (s + (2 ^ h : ℕ) + (2 ^ h : ℕ) * j)
        = ∑ j ∈ Finset.range m, c w (s + (2 ^ h : ℕ) * j) := fun s => sum_step h m _ hp' s
    have hper : Function.Periodic
        (fun s : ℤ => ∑ j ∈ Finset.range m, c w (s + (2 ^ h : ℕ) * j)) ((2 ^ h : ℕ) : ℤ) := step
    have hE : c w ∈ E (2 ^ h) m := by
      refine ⟨hp', fun r => ?_⟩
      have hpos : (0 : ℤ) < (2 ^ h : ℕ) := by positivity
      have h1 := Int.emod_nonneg r hpos.ne'
      have h2 := Int.emod_lt_of_pos r hpos
      have a := hper.int_mul (r / (2 ^ h : ℕ)) (r % (2 ^ h : ℕ))
      simp only [Int.cast_id] at a
      rw [Int.emod_add_ediv_mul] at a
      rw [a]
      have b := base (r % (2 ^ h : ℕ)).toNat (by omega)
      rwa [Int.toNat_of_nonneg h1] at b
    obtain ⟨n, hn, hf⟩ := fixed_of_mem_E h m hm (c w) hE
    exact ⟨n, hn, c_inj (by rw [c_rule, hf])⟩

/-- period `2 l + 1`, ones exactly at the residues `0` and `l` -/
def two (l : ℕ) : ℤ → Bool :=
  fun x => decide (x % (2 * l + 1) = 0 ∨ x % (2 * l + 1) = l)

lemma two_periodic (l : ℕ) (hl : 1 ≤ l) : two l ∈ periodic := by
  rw [descr]
  refine ⟨0, 2 * l + 1, ⟨l, rfl⟩, fun i => ?_, fun r hr => ?_⟩
  · simp only [two]
    push_cast
    rw [one_mul, Int.add_emod_right]
  · have hr0 : r = 0 := by simpa using hr
    subst hr0
    have : ((Finset.range (2 * l + 1)).filter fun j : ℕ =>
        two l (((0 : ℕ) : ℤ) + 2 ^ 0 * j) = true) = {0, l} := by
      ext j
      simp only [two, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_true_eq, Nat.cast_zero, zero_add, pow_zero, one_mul]
      constructor
      · rintro ⟨h1, h2⟩
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        omega
      · intro h
        refine ⟨by omega, ?_⟩
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    rw [this, Finset.card_pair (by omega)]
    exact even_two

lemma two_near (l : ℕ) (x : ℤ) (h1 : -l < x) (h2 : x < l) : two l x = decide (x = 0) := by
  simp only [two]
  congr 1
  rcases le_or_gt 0 x with h | h
  · rw [Int.emod_eq_of_lt h (by omega)]
    apply propext; omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    apply propext; omega

lemma single_not : (fun x : ℤ => decide (x = 0)) ∉ periodic := by
  rw [descr]
  rintro ⟨h, m, hm, hp, -⟩
  have := hp 0
  have pos : (0 : ℤ) < 2 ^ h * m := by have := hm.pos; positivity
  simp at this
  have := hm.pos
  omega

lemma not_sofic : ¬ IsSofic periodic := by
  rintro ⟨Q, hQ, E, hX⟩
  have hw : ∀ l : ℕ, ∃ q : ℤ → Q, ∀ i, E (q i) (two (l + 1) i) (q (i + 1)) := by
    intro l
    have := two_periodic (l + 1) (by omega)
    rw [hX] at this
    exact this
  choose q hq using hw
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hlim : ∀ i : ℤ, ∃ a : Q, ∀ᶠ l in (U : Filter ℕ), q l i = a := by
    intro i
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun l => q l i)
    refine ⟨a, ?_⟩
    have : ({a} : Set Q) ∈ U.map fun l => q l i := by rw [ha]; exact Set.mem_singleton a
    exact this
  choose p hp using hlim
  apply single_not
  rw [hX]
  refine ⟨p, fun i => ?_⟩
  have hbig : ∀ᶠ l in (U : Filter ℕ), i.natAbs ≤ l :=
    (Nat.hyperfilter_le_atTop) (Filter.eventually_ge_atTop i.natAbs)
  obtain ⟨l, h1, h2, h3⟩ := ((hp i).and ((hp (i + 1)).and hbig)).exists
  have := hq l i
  rw [h1, h2, two_near (l + 1) i (by push_cast; omega) (by push_cast; omega)] at this
  exact this

end OMA.P_mo_198982_c2

theorem OMA.solution : type_of% @OMA.S_mo_198982_c2.main :=
  ⟨OMA.P_mo_198982_c2.not_sofic, OMA.P_mo_198982_c2.descr⟩
