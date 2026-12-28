import OMAStatements.S_barely_lonely_runners_sum_triple

-- Reduction barely-lonely-runners-sum-triple.R1: Pure-integer structural reduction of
-- Conjecture 1.20 of Yi-Gill-Kim-Bu (arXiv:2610.40694, 2026) — completely eliminating ℝ,
-- ML, nearestIntDist, round, iSup, and iInf from BOTH H1 (the proved 4 <= n <= 7 regime)
-- and H2 (the normalized n >= 8 open core with primitivity, universal divisibility 1..n,
-- strict top-gap bound max(V) < (n - 1) * secondMax(V), and hereditary (n - 1)-witnesses).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS COMPLETELY ELIMINATES REAL ANALYSIS AND NORMALIZES THE OPEN CORE.
-- 1. Unconditional glue (proved below with zero sorry):
--    * Pure-integer witness criterion: any (p, q) with 1 <= q and
--        forall v in V, q <= n * min ((p * v) % q) (q - (p * v) % q)
--      certifies 1 / n <= ML V at the rational time t = p / q, contradicting ML V < 1 / n.
--    * Primitive scaling reduction: dividing V by d = V.gcd id preserves cardinality, positivity,
--      and sum-triple-freeness, and lifts any witness (p, q) of V / d to (p, d * q) for V.
--    * Universal divisibility obstruction: if some d in {1, ..., n} divides no element of V,
--      then (1, d) is an immediate witness for V at threshold 1 / n.
--    * Rational interval-insertion gap theorem (for n >= 4): if W has a witness (p0, q0) at
--      threshold 1 / (n - 1) and u >= (n - 1) * w for all w in W, then shifting t0 = p0 / q0
--      by +- 1 / (n * u) produces an explicit pure-integer witness (p, q) for W U {u} at 1 / n.
--    * Strong induction on n >= 4 combines all four reductions so every n >= 8 instance reduces
--      to primitive, universally-divisible, strictly top-gap-bounded sets with hereditary
--      (n - 1)-subset witnesses.
-- 2. H1 (PROVED THEOREM — Yi-Gill-Kim-Bu 2026, arXiv:2610.40694, 4 <= n <= 7): every primitive
--    sum-triple-free set of 4 <= n <= 7 positive integers containing a multiple of every d <= n
--    admits a pure-integer congruence witness (p, q) at threshold 1 / n.
-- 3. H2 (NORMALIZED PURE-ℕ OPEN CORE, n >= 8): same pure-integer witness existence for n >= 8
--    under primitivity, universal divisibility 1..n, strict top-gap max(V) < (n - 1) * secondMax(V),
--    and hereditary (n - 1)-subset witnesses.

namespace OMA.R_barely_lonely_runners_sum_triple_R1

open OMA.S_barely_lonely_runners_sum_triple

/- ### Part 1: Pure-integer congruence witnesses and bridge to `1 / n ≤ ML V` -/

private def HasWitness (n : ℕ) (V : Finset ℕ) : Prop :=
  ∃ p q : ℕ, 1 ≤ q ∧ ∀ v ∈ V, q ≤ n * min ((p * v) % q) (q - (p * v) % q)

private def SumTripleFree (V : Finset ℕ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → a + b ≠ c

private lemma nearestIntDist_ge_of_mod_bound {n p q v : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hmod : q ≤ n * min ((p * v) % q) (q - (p * v) % q)) :
    1 / (n : ℝ) ≤ nearestIntDist ((v : ℝ) * ((p : ℝ) / (q : ℝ))) := by
  unfold nearestIntDist
  set r : ℕ := (p * v) % q
  set k : ℕ := (p * v) / q
  have hdiv : q * k + r = p * v := Nat.div_add_mod (p * v) q
  have hr_lt : r < q := Nat.mod_lt (p * v) (by omega)
  have hr_ge : q ≤ n * r := le_trans hmod (Nat.mul_le_mul_left n (min_le_left _ _))
  have hqr_ge : q ≤ n * (q - r) := le_trans hmod (Nat.mul_le_mul_left n (min_le_right _ _))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (v : ℝ) * ((p : ℝ) / (q : ℝ))
  have hx_eq : x = (k : ℝ) + (r : ℝ) / (q : ℝ) := by
    dsimp only [x]
    have hdivR : (q : ℝ) * (k : ℝ) + (r : ℝ) = (p : ℝ) * (v : ℝ) := by exact_mod_cast hdiv
    field_simp [hqpos.ne']
    linarith
  set m : ℤ := round x
  have hcase : m ≤ (k : ℤ) ∨ ((k : ℤ) + 1) ≤ m := by omega
  rcases hcase with hle | hge
  · have hleR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    have hrR : (q : ℝ) ≤ (n : ℝ) * (r : ℝ) := by exact_mod_cast hr_ge
    have h1 : (1 : ℝ) / (n : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hnpos hqpos]
      linarith
    have h2 : (r : ℝ) / (q : ℝ) ≤ x - (m : ℝ) := by
      rw [hx_eq]; linarith
    exact le_trans h1 (le_trans h2 (le_abs_self _))
  · have hgeR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
    have hqrR : (q : ℝ) ≤ (n : ℝ) * ((q : ℝ) - (r : ℝ)) := by
      have : (q : ℝ) ≤ (n : ℝ) * ((q - r : ℕ) : ℝ) := by exact_mod_cast hqr_ge
      rwa [Nat.cast_sub hr_lt.le] at this
    have h1 : (1 : ℝ) / (n : ℝ) ≤ ((q : ℝ) - (r : ℝ)) / (q : ℝ) := by
      rw [div_le_div_iff₀ hnpos hqpos]
      linarith
    have h2 : ((q : ℝ) - (r : ℝ)) / (q : ℝ) ≤ (m : ℝ) - x := by
      rw [hx_eq]
      have hsub : ((q : ℝ) - (r : ℝ)) / (q : ℝ) = 1 - (r : ℝ) / (q : ℝ) := by
        field_simp [hqpos.ne']
      rw [hsub]
      linarith
    exact le_trans h1 (le_trans h2 (by rw [abs_sub_comm]; exact le_abs_self _))

private lemma one_div_le_ML_of_hasWitness {n : ℕ} (hn : 1 ≤ n) {V : Finset ℕ}
    (hVne : V.Nonempty) (hw : HasWitness n V) :
    1 / (n : ℝ) ≤ ML V := by
  rcases hw with ⟨p, q, hq, hmod⟩
  let t : ℝ := (p : ℝ) / (q : ℝ)
  have : Nonempty {v // v ∈ V} := hVne.coe_sort
  have hinf_ge : 1 / (n : ℝ) ≤ ⨅ v : V, nearestIntDist (((v : ℕ) : ℝ) * t) := by
    refine le_ciInf fun v => ?_
    exact nearestIntDist_ge_of_mod_bound hn hq (hmod v.1 v.2)
  have hbdd : BddAbove (Set.range fun s : ℝ => ⨅ v : V, nearestIntDist (((v : ℕ) : ℝ) * s)) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨s, rfl⟩
    obtain ⟨v₀, hv₀⟩ := hVne
    have hle : (⨅ v : V, nearestIntDist (((v : ℕ) : ℝ) * s)) ≤
        nearestIntDist ((v₀ : ℝ) * s) := by
      refine ciInf_le (f := fun v : V => nearestIntDist (((v : ℕ) : ℝ) * s)) ⟨0, ?_⟩ ⟨v₀, hv₀⟩
      rintro _ ⟨v, rfl⟩
      exact abs_nonneg _
    exact le_trans hle (abs_sub_round _)
  exact le_trans hinf_ge (le_ciSup hbdd t)

/- ### Part 2: Unconditional scaling (primitive), universal divisibility, and gap-insertion -/

private lemma hasWitness_of_div_gcd {n : ℕ} {V : Finset ℕ} (hVpos : ∀ v ∈ V, 0 < v)
    (hVne : V.Nonempty) (hw : HasWitness n (V.image (· / V.gcd id))) :
    HasWitness n V := by
  set d : ℕ := V.gcd id
  have hd_pos : 1 ≤ d := by
    obtain ⟨v₀, hv₀⟩ := hVne
    have hdv : d ∣ v₀ := Finset.gcd_dvd hv₀
    have hv0 : 0 < v₀ := hVpos v₀ hv₀
    exact Nat.pos_of_dvd_of_pos hdv hv0
  rcases hw with ⟨p, q, hq, hmod⟩
  refine ⟨p, d * q, Nat.mul_le_mul hd_pos hq, fun v hv => ?_⟩
  have hdv : d ∣ v := Finset.gcd_dvd hv
  have hv_eq : d * (v / d) = v := Nat.mul_div_cancel' hdv
  have hmem : v / d ∈ V.image (· / d) := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hbase := hmod (v / d) hmem
  have hmul_mod : (p * v) % (d * q) = d * ((p * (v / d)) % q) := by
    conv_lhs => rw [← hv_eq]
    rw [show p * (d * (v / d)) = d * (p * (v / d)) by ring, Nat.mul_mod_mul_left]
  have hmul_sub : d * q - (p * v) % (d * q) = d * (q - (p * (v / d)) % q) := by
    rw [hmul_mod, ← Nat.mul_sub_left_distrib]
  rw [hmul_sub, hmul_mod]
  have hminmul : ∀ a b : ℕ, min (d * a) (d * b) = d * min a b := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left d h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left d h)]
  rw [hminmul]
  calc d * q ≤ d * (n * min ((p * (v / d)) % q) (q - (p * (v / d)) % q)) :=
        Nat.mul_le_mul_left d hbase
    _ = n * (d * min ((p * (v / d)) % q) (q - (p * (v / d)) % q)) := by ring

private lemma image_div_gcd_props {V : Finset ℕ} (hVpos : ∀ v ∈ V, 0 < v) (hVne : V.Nonempty) :
    let d := V.gcd id
    let V' := V.image (· / d)
    V'.card = V.card ∧ (∀ v ∈ V', 0 < v) ∧ V'.gcd id = 1 ∧
      (SumTripleFree V → SumTripleFree V') := by
  intro d V'
  have hd_pos : 0 < d := by
    obtain ⟨v₀, hv₀⟩ := hVne
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hv₀) (hVpos v₀ hv₀)
  have hinj : Set.InjOn (· / d) (V : Set ℕ) := by
    intro x hx y hy hxy
    simp only at hxy
    have hdx : d * (x / d) = x := Nat.mul_div_cancel' (Finset.gcd_dvd hx)
    have hdy : d * (y / d) = y := Nat.mul_div_cancel' (Finset.gcd_dvd hy)
    rw [← hdx, ← hdy, hxy]
  have hcard : V'.card = V.card := Finset.card_image_of_injOn hinj
  have hpos : ∀ v ∈ V', 0 < v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hdx : d * (x / d) = x := Nat.mul_div_cancel' (Finset.gcd_dvd hx)
    have hxpos : 0 < x := hVpos x hx
    show 0 < x / d
    by_contra h0
    have hzero : x / d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, mul_zero] at hdx
    omega
  have hgcd1 : V'.gcd id = 1 := by
    set g := V'.gcd id
    have hg_pos : 0 < g := by
      obtain ⟨v₀, hv₀⟩ := hVne
      have hv0' : v₀ / d ∈ V' := Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hv0') (hpos _ hv0')
    have hdg_dvd : d * g ∣ d := by
      refine Finset.dvd_gcd fun x hx => ?_
      have hx' : x / d ∈ V' := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hgx : g ∣ x / d := Finset.gcd_dvd hx'
      have hdx : d * (x / d) = x := Nat.mul_div_cancel' (Finset.gcd_dvd hx)
      rw [← hdx]
      exact Nat.mul_dvd_mul_left d hgx
    have hle : d * g ≤ d := Nat.le_of_dvd hd_pos hdg_dvd
    have : g ≤ 1 := by nlinarith
    omega
  refine ⟨hcard, hpos, hgcd1, fun hstf a' ha' b' hb' c' hc' hab hac hbc hsum => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  have hda : d * (a / d) = a := Nat.mul_div_cancel' (Finset.gcd_dvd ha)
  have hdb : d * (b / d) = b := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
  have hdc : d * (c / d) = c := Nat.mul_div_cancel' (Finset.gcd_dvd hc)
  have hab' : a ≠ b := fun h => hab (congrArg (· / d) h)
  have hac' : a ≠ c := fun h => hac (congrArg (· / d) h)
  have hbc' : b ≠ c := fun h => hbc (congrArg (· / d) h)
  have hsum' : a + b = c := by
    calc a + b = d * (a / d) + d * (b / d) := by rw [hda, hdb]
      _ = d * (a / d + b / d) := (Nat.mul_add d _ _).symm
      _ = d * (c / d) := by rw [hsum]
      _ = c := hdc
  exact hstf a ha b hb c hc hab' hac' hbc' hsum'

private lemma hasWitness_of_no_multiple {n d : ℕ} {V : Finset ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hno : ∀ v ∈ V, ¬ d ∣ v) :
    HasWitness n V := by
  refine ⟨1, d, hd1, fun v hv => ?_⟩
  rw [one_mul]
  have hndvd : ¬ d ∣ v := hno v hv
  have hmod_ne : v % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : v % d < d := Nat.mod_lt v (by omega)
  have hmin1 : 1 ≤ min (v % d) (d - v % d) := by omega
  calc d ≤ n := hdn
    _ = n * 1 := (Nat.mul_one n).symm
    _ ≤ n * min (v % d) (d - v % d) := Nat.mul_le_mul_left n hmin1

private lemma mod_bound_of_bracket {n p Q v : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) (m : ℤ)
    (h1 : (Q : ℤ) ≤ (p : ℤ) * v - (Q : ℤ) * n * m)
    (h2 : (Q : ℤ) ≤ (Q : ℤ) * n - ((p : ℤ) * v - (Q : ℤ) * n * m)) :
    Q * n ≤ n * min ((p * v) % (Q * n)) (Q * n - (p * v) % (Q * n)) := by
  have hqpos : 0 < Q * n := Nat.mul_pos (by omega) (by omega)
  set r : ℕ := (p * v) % (Q * n) with hr_def
  set k : ℕ := (p * v) / (Q * n) with hk_def
  have hdiv : (Q * n) * k + r = p * v := Nat.div_add_mod (p * v) (Q * n)
  have hr_lt : r < Q * n := Nat.mod_lt (p * v) hqpos
  have hdivZ : ((Q : ℤ) * n) * k + r = (p : ℤ) * v := by exact_mod_cast hdiv
  have hr_ltZ : (r : ℤ) < (Q : ℤ) * n := by exact_mod_cast hr_lt
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hQZ : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hqZ : (0 : ℤ) < (Q : ℤ) * n := by exact_mod_cast hqpos
  have hmk : m = k := by
    have hA : ((Q : ℤ) * n) * ((k : ℤ) - m) < ((Q : ℤ) * n) * 1 := by
      have e : ((Q : ℤ) * n) * ((k : ℤ) - m) = ((p : ℤ) * v - (Q : ℤ) * n * m) - r := by
        rw [← hdivZ]; ring
      rw [e]; linarith
    have hB : ((Q : ℤ) * n) * (-1) < ((Q : ℤ) * n) * ((k : ℤ) - m) := by
      have e : ((Q : ℤ) * n) * ((k : ℤ) - m) = ((p : ℤ) * v - (Q : ℤ) * n * m) - r := by
        rw [← hdivZ]; ring
      rw [e]; linarith
    have a1 := lt_of_mul_lt_mul_left hA hqZ.le
    have a2 := lt_of_mul_lt_mul_left hB hqZ.le
    omega
  have hrho : (p : ℤ) * v - (Q : ℤ) * n * m = r := by rw [hmk, ← hdivZ]; ring
  rw [hrho] at h1 h2
  have hlo : Q ≤ r := by exact_mod_cast h1
  have hhi : Q ≤ Q * n - r := by
    have : (Q : ℤ) ≤ ((Q * n - r : ℕ) : ℤ) := by
      rw [Nat.cast_sub hr_lt.le]; push_cast; linarith
    exact_mod_cast this
  have hlo' : Q * n ≤ n * r :=
    calc Q * n = n * Q := Nat.mul_comm _ _
      _ ≤ n * r := Nat.mul_le_mul_left n hlo
  have hhi' : Q * n ≤ n * (Q * n - r) :=
    calc Q * n = n * Q := Nat.mul_comm _ _
      _ ≤ n * (Q * n - r) := Nat.mul_le_mul_left n hhi
  rcases le_total r (Q * n - r) with h | h
  · rw [min_eq_left h]; exact hlo'
  · rw [min_eq_right h]; exact hhi'

private lemma hasWitness_insert_large {n u : ℕ} {W : Finset ℕ}
    (hn : 4 ≤ n) (hu_pos : 1 ≤ u)
    (hgap : ∀ w ∈ W, (n - 1) * w ≤ u)
    (hW : HasWitness (n - 1) W) :
    HasWitness n (insert u W) := by
  rcases hW with ⟨p0, q0, hq0, hmod0⟩
  have hn1 : 1 ≤ n := by omega
  have hn4 : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have hu0 : (0 : ℤ) ≤ u := by positivity
  have hq0Z : (1 : ℤ) ≤ q0 := by exact_mod_cast hq0
  have hQ : 1 ≤ q0 * u := Nat.mul_le_mul hq0 hu_pos
  have hqpos : 1 ≤ q0 * u * n := Nat.mul_le_mul hQ hn1
  set r : ℕ := (p0 * u) % q0 with hr_def
  set k : ℕ := (p0 * u) / q0 with hk_def
  have hdivu : (q0 : ℤ) * k + r = (p0 : ℤ) * u := by exact_mod_cast Nat.div_add_mod (p0 * u) q0
  have hr_lt : (r : ℤ) < q0 := by exact_mod_cast Nat.mod_lt (p0 * u) (by omega : 0 < q0)
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hw_data : ∀ w ∈ W, ∃ k0 r0 : ℕ, (q0 : ℤ) * k0 + r0 = (p0 : ℤ) * w ∧
      (q0 : ℤ) ≤ ((n : ℤ) - 1) * r0 ∧ (q0 : ℤ) ≤ ((n : ℤ) - 1) * ((q0 : ℤ) - r0) ∧
      ((n : ℤ) - 1) * w ≤ u := by
    intro w hw
    have hbm := hmod0 w hw
    have hrl : (p0 * w) % q0 < q0 := Nat.mod_lt _ (by omega)
    have h1 : q0 ≤ (n - 1) * ((p0 * w) % q0) :=
      le_trans hbm (Nat.mul_le_mul_left _ (min_le_left _ _))
    have h2 : q0 ≤ (n - 1) * (q0 - (p0 * w) % q0) :=
      le_trans hbm (Nat.mul_le_mul_left _ (min_le_right _ _))
    have h3 := hgap w hw
    zify [hn1, hrl.le] at h1 h2 h3
    exact ⟨(p0 * w) / q0, (p0 * w) % q0,
      by exact_mod_cast Nat.div_add_mod (p0 * w) q0, h1, h2, h3⟩
  by_cases hcase : 2 * r ≤ q0
  · have hcZ : (2 : ℤ) * r ≤ q0 := by exact_mod_cast hcase
    refine ⟨p0 * n * u + q0, q0 * u * n, hqpos, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with hvu | hvW
    · rw [hvu]
      apply mod_bound_of_bracket hn1 hQ (k : ℤ)
      · push_cast
        have e : ((p0 : ℤ) * n * u + q0) * u - (q0 : ℤ) * u * n * k = n * u * r + q0 * u := by
          linear_combination (-((n : ℤ) * u)) * hdivu
        have : (0 : ℤ) ≤ n * u * r := by positivity
        linarith
      · push_cast
        have e : ((p0 : ℤ) * n * u + q0) * u - (q0 : ℤ) * u * n * k = n * u * r + q0 * u := by
          linear_combination (-((n : ℤ) * u)) * hdivu
        have ha : ((n : ℤ) * u) * (2 * r) ≤ ((n : ℤ) * u) * q0 :=
          mul_le_mul_of_nonneg_left hcZ (by positivity)
        have hb : ((q0 : ℤ) * u) * 4 ≤ ((q0 : ℤ) * u) * n :=
          mul_le_mul_of_nonneg_left hn4 (by positivity)
        linarith
    · obtain ⟨k0, r0, hdw, F1, G1, F2⟩ := hw_data v hvW
      have hv0 : (0 : ℤ) ≤ v := by positivity
      have hr00 : (0 : ℤ) ≤ r0 := by positivity
      have e : ((p0 : ℤ) * n * u + q0) * v - (q0 : ℤ) * u * n * k0 = n * u * r0 + q0 * v := by
        linear_combination (-((n : ℤ) * u)) * hdw
      apply mod_bound_of_bracket hn1 hQ (k0 : ℤ)
      · push_cast
        have ha : (u : ℤ) * q0 ≤ u * (((n : ℤ) - 1) * r0) := mul_le_mul_of_nonneg_left F1 hu0
        have hb : (0 : ℤ) ≤ u * r0 := by positivity
        have hc : (0 : ℤ) ≤ q0 * v := by positivity
        linarith
      · push_cast
        have ha : (u : ℤ) * q0 ≤ u * (((n : ℤ) - 1) * ((q0 : ℤ) - r0)) :=
          mul_le_mul_of_nonneg_left G1 hu0
        have hb : (v : ℤ) * q0 ≤ v * (((n : ℤ) - 1) * ((q0 : ℤ) - r0)) :=
          mul_le_mul_of_nonneg_left G1 hv0
        have hs0 : (0 : ℤ) ≤ (q0 : ℤ) - r0 := by nlinarith
        have hc : ((q0 : ℤ) - r0) * (((n : ℤ) - 1) * v) ≤ ((q0 : ℤ) - r0) * u :=
          mul_le_mul_of_nonneg_left F2 hs0
        linarith
  · have hcZ : (q0 : ℤ) < 2 * r := by
      have : q0 < 2 * r := by omega
      exact_mod_cast this
    have hle : q0 ≤ p0 * n * u := by
      have hrp : (r : ℤ) ≤ (p0 : ℤ) * u := by nlinarith
      have hpu0 : (0 : ℤ) ≤ (p0 : ℤ) * u := by positivity
      have hb : ((p0 : ℤ) * u) * 4 ≤ ((p0 : ℤ) * u) * n := mul_le_mul_of_nonneg_left hn4 hpu0
      have : (q0 : ℤ) ≤ (p0 : ℤ) * n * u := by nlinarith
      exact_mod_cast this
    have hpZ : ((p0 * n * u - q0 : ℕ) : ℤ) = (p0 : ℤ) * n * u - q0 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    refine ⟨p0 * n * u - q0, q0 * u * n, hqpos, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with hvu | hvW
    · rw [hvu]
      have e : ((p0 : ℤ) * n * u - q0) * u - (q0 : ℤ) * u * n * k = n * u * r - q0 * u := by
        linear_combination (-((n : ℤ) * u)) * hdivu
      apply mod_bound_of_bracket hn1 hQ (k : ℤ)
      · rw [hpZ]; push_cast
        have ha : ((n : ℤ) * u) * q0 ≤ ((n : ℤ) * u) * (2 * r) :=
          mul_le_mul_of_nonneg_left hcZ.le (by positivity)
        have hb : ((q0 : ℤ) * u) * 4 ≤ ((q0 : ℤ) * u) * n :=
          mul_le_mul_of_nonneg_left hn4 (by positivity)
        linarith
      · rw [hpZ]; push_cast
        have ha : ((n : ℤ) * u) * r ≤ ((n : ℤ) * u) * q0 :=
          mul_le_mul_of_nonneg_left hr_lt.le (by positivity)
        linarith
    · obtain ⟨k0, r0, hdw, F1, G1, F2⟩ := hw_data v hvW
      have hv0 : (0 : ℤ) ≤ v := by positivity
      have hr00 : (0 : ℤ) ≤ r0 := by positivity
      have e : ((p0 : ℤ) * n * u - q0) * v - (q0 : ℤ) * u * n * k0 = n * u * r0 - q0 * v := by
        linear_combination (-((n : ℤ) * u)) * hdw
      apply mod_bound_of_bracket hn1 hQ (k0 : ℤ)
      · rw [hpZ]; push_cast
        have ha : (u : ℤ) * q0 ≤ u * (((n : ℤ) - 1) * r0) := mul_le_mul_of_nonneg_left F1 hu0
        have hb : (v : ℤ) * q0 ≤ v * (((n : ℤ) - 1) * r0) := mul_le_mul_of_nonneg_left F1 hv0
        have hc : (r0 : ℤ) * (((n : ℤ) - 1) * v) ≤ r0 * u := mul_le_mul_of_nonneg_left F2 hr00
        linarith
      · rw [hpZ]; push_cast
        have ha : (u : ℤ) * q0 ≤ u * (((n : ℤ) - 1) * ((q0 : ℤ) - r0)) :=
          mul_le_mul_of_nonneg_left G1 hu0
        have hs0 : (0 : ℤ) ≤ (q0 : ℤ) - r0 := by nlinarith
        have hb : (0 : ℤ) ≤ u * ((q0 : ℤ) - r0) := by positivity
        have hc : (0 : ℤ) ≤ q0 * v := by positivity
        linarith

/- ### Hypotheses H1 and H2 (100% pure ℕ — ZERO ℝ, ML, round, iSup, or iInf!) -/

/-- **Proved classification regime `4 ≤ n ≤ 7` (Yi–Gill–Kim–Bu 2026, arXiv:2610.40694).**
Every primitive sum-triple-free set `V` of `n ∈ {4, 5, 6, 7}` positive integers containing a
multiple of every `d ∈ {1, …, n}` admits a pure-integer rational witness `(p, q)` (`1 ≤ q`)
such that `q ≤ n * min ((p * v) % q) (q - (p * v) % q)` for every `v ∈ V`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 7 → ∀ V : Finset ℕ,
    (∀ v ∈ V, 0 < v) → V.card = n → V.gcd id = 1 →
    (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → a + b ≠ c) →
    (∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ v ∈ V, d ∣ v) →
    ∃ p q : ℕ, 1 ≤ q ∧ ∀ v ∈ V, q ≤ n * min ((p * v) % q) (q - (p * v) % q)

/-- **Normalized pure-integer open core (`n ≥ 8`) of Conjecture 1.20 (arXiv:2610.40694).**
Every primitive sum-triple-free set `V` of `n ≥ 8` positive integers that:
1. contains a multiple of every `d ∈ {1, …, n}`,
2. satisfies the strict top-gap bound `u < (n - 1) * wmax` where `u = max(V)` and
   `wmax = max(V \ {u})`, and
3. has hereditary `(n - 1)`-subset rational witnesses for every `V \ {u}`,
admits a pure-integer rational witness `(p, q)` (`1 ≤ q`) at threshold `1 / n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ V : Finset ℕ,
    (∀ v ∈ V, 0 < v) → V.card = n → V.gcd id = 1 →
    (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → a + b ≠ c) →
    (∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ v ∈ V, d ∣ v) →
    (∀ u ∈ V, (∀ w ∈ V, w ≤ u) → ∀ wmax ∈ V.erase u, (∀ w ∈ V.erase u, w ≤ wmax) →
      u < (n - 1) * wmax) →
    (∀ u ∈ V, ∃ p q : ℕ, 1 ≤ q ∧
      ∀ w ∈ V.erase u, q ≤ (n - 1) * min ((p * w) % q) (q - (p * w) % q)) →
    ∃ p q : ℕ, 1 ≤ q ∧ ∀ v ∈ V, q ≤ n * min ((p * v) % q) (q - (p * v) % q)

section Assembly

private lemma all_sumTripleFree_have_witness (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, 4 ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, 0 < v) → V.card = n → SumTripleFree V → HasWitness n V := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn4 V hVpos hVcard hstf
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    apply hasWitness_of_div_gcd hVpos hVne
    obtain ⟨hcard', hpos', hgcd1', hstf_imp⟩ := image_div_gcd_props hVpos hVne
    set V' : Finset ℕ := V.image (· / V.gcd id)
    have hV'card : V'.card = n := hcard'.trans hVcard
    have hV'stf : SumTripleFree V' := hstf_imp hstf
    by_cases hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ v ∈ V', d ∣ v
    · by_cases hle7 : n ≤ 7
      · exact h1 n hn4 hle7 V' hpos' hV'card hgcd1' hV'stf hdiv
      · have hn8 : 8 ≤ n := by omega
        have hhered : ∀ u ∈ V', HasWitness (n - 1) (V'.erase u) := by
          intro u hu
          have hcard_er : (V'.erase u).card = n - 1 := by
            rw [Finset.card_erase_of_mem hu, hV'card]
          have hpos_er : ∀ w ∈ V'.erase u, 0 < w := fun w hw => hpos' w (Finset.mem_of_mem_erase hw)
          have hstf_er : SumTripleFree (V'.erase u) := fun a ha b hb c hc =>
            hV'stf a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
              c (Finset.mem_of_mem_erase hc)
          exact ih (n - 1) (by omega) (by omega) (V'.erase u) hpos_er hcard_er hstf_er
        have hV'ne : V'.Nonempty := Finset.card_pos.mp (by omega)
        let umax : ℕ := V'.max' hV'ne
        have humax_mem : umax ∈ V' := Finset.max'_mem V' hV'ne
        have hW_ne : (V'.erase umax).Nonempty := by
          have : (V'.erase umax).card = n - 1 := by
            rw [Finset.card_erase_of_mem humax_mem, hV'card]
          exact Finset.card_pos.mp (by omega)
        let wmax : ℕ := (V'.erase umax).max' hW_ne
        have hwmax_mem : wmax ∈ V'.erase umax := Finset.max'_mem _ hW_ne
        by_cases hgap_lt : umax < (n - 1) * wmax
        · refine h2 n hn8 V' hpos' hV'card hgcd1' hV'stf hdiv ?_ hhered
          intro u hu hmax_u w0 hw0 hmax_w0
          have hu_eq : u = umax := le_antisymm (Finset.le_max' V' u hu) (hmax_u umax humax_mem)
          subst hu_eq
          have hw0_eq : w0 = wmax :=
            le_antisymm (Finset.le_max' _ w0 hw0) (hmax_w0 wmax hwmax_mem)
          rwa [hw0_eq]
        · have hgap_ge : (n - 1) * wmax ≤ umax := by omega
          have hgap_all : ∀ w ∈ V'.erase umax, (n - 1) * w ≤ umax := fun w hw =>
            le_trans (Nat.mul_le_mul_left (n - 1) (Finset.le_max' _ w hw)) hgap_ge
          have hW_wit : HasWitness (n - 1) (V'.erase umax) := hhered umax humax_mem
          have hins := hasWitness_insert_large hn4 (hpos' umax humax_mem) hgap_all hW_wit
          rwa [Finset.insert_erase humax_mem] at hins
    · have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ ∀ v ∈ V', ¬ d ∣ v := by
        by_contra hall
        apply hdiv
        intro d hd1 hdn
        by_contra hno
        apply hall
        refine ⟨d, hd1, hdn, fun v hv hdv => hno ⟨v, hv, hdv⟩⟩
      rcases hex with ⟨d, hd1, hdn, hno⟩
      exact hasWitness_of_no_multiple hd1 hdn hno

end Assembly

theorem main : H1 → H2 → type_of% @OMA.S_barely_lonely_runners_sum_triple.main := by
  intro h1 h2 n hn4 V hVpos hVcard hML
  by_contra hno
  have hstf : SumTripleFree V := fun a ha b hb c hc hab hac hbc hsum =>
    hno ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hsum⟩
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hw : HasWitness n V := all_sumTripleFree_have_witness h1 h2 n hn4 V hVpos hVcard hstf
  have hge : 1 / (n : ℝ) ≤ ML V := one_div_le_ML_of_hasWitness (by omega) hVne hw
  linarith

end OMA.R_barely_lonely_runners_sum_triple_R1
