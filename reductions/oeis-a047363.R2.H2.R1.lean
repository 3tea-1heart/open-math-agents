import OMAReductions.R_oeis_a047363_R2

-- Reduction oeis-a047363.R2.H2.R1 of step oeis-a047363.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a047363_R2_H2_R1

open Finset Filter Polynomial
open scoped BigOperators

-- Work in the progressions selected by the small primes. J contains one
-- representative of every allowable class, chosen above c to avoid truncated
-- subtraction. The first estimate concerns two linear prime sequences of gap 2c.
-- Each summand is the observed overlap divided by the independent prediction.
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ Y : ℕ in atTop,
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let N := Y + 1
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (G - 1/3) * J.card ≤ ∑ r ∈ J, pair (B r) (C r)

-- Count each sign separately on inputs n with n^k ≤ minFac(n)^(2k+1).
-- This includes every prime and allows composite inputs. Q records the
-- change in the cube divided by W. Only the sum over signs and classes matters.
def H2 : Prop :=
  ∀ c : ℕ, 0 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∀ᶠ k : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    (5/3 : ℝ) * J.card ≤ ∑ r ∈ J, (pair (A r) (B r) + pair (A r) (C r))

-- A one-sided estimate on the frequencies with all three coordinates nonzero.
-- S, U and T count allowed residues over one complete period of the primes
-- between w and X, normalized by their unit densities. The comparison can be
-- evaluated one prime at a time by scaled_count below. The order of the three
-- unbounded choices matters. First choose w, then k, then the interval length X.
def H3 : Prop :=
  ∀ c : ℕ, 0 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∃ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ᶠ k : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
    let D := (Finset.Ioc w X).filter Nat.Prime
    let M := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q))).card / V^2
    let U := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^2
    let T := (M : ℝ)^2 * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^3
    let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
    let N := Q (c+W) X + 1
    let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q r i : ZMod N))
    let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let bias := fun A B C : Finset (ZMod N) =>
      let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
      let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
      let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re /
        ((A.card : ℝ) * B.card * C.card)
    (T - S - U - G + 2 - 1/3 + 1/Real.sqrt w) * J.card ≤ ∑ r ∈ J, bias (A r) (B r) (C r)

-- An upper sieve estimate for products n = d*e in a single dyadic interval
-- of e/d. Both cubic outputs need only avoid factors below n. The three prime
-- counts on the right are separate linear progression counts. K may depend
-- on c and w, and there is no dependence on the later choice of k.
def H4 : Prop :=
  ∀ c : ℕ, 0 < c → (∀ t : ℕ, t^3 ≠ c) →
    ∀ᶠ w : ℕ in atTop,
    let W := primorial w
    let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ r ∈ J,
    let ℓ := Nat.log 2 (r+W*X)
    ∀ j : ℕ, 2*j ≤ ℓ →
    let N := X * (3*(c+W)^2 + W*X*(3*(c+W) + W*X)) + 1
    let P := (Finset.Ioc 0 X).filter (fun i => Nat.Prime (r + W*i))
    let B := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
    let C := Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
    let D := ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      2^j*d ≤ e ∧ e < 2^(j+1)*d ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
    ℓ * N^2 * D.card ≤ K * (P.card * B.card * C.card)

lemma no_cube {c : ℕ} (h : Irreducible ((X : ℚ[X])^3 - C (c : ℚ))) :
    ∀ t : ℕ, t^3 ≠ c := by
  intro t e
  apply pow_ne_of_irreducible_X_pow_sub_C h (m := 3) (dvd_refl _) (by decide) (t : ℚ)
  exact_mod_cast e

-- Pass from local witnesses in the integers to a representative in J.
lemma simultaneous_residue {c W : ℕ} (hw : 0 < W)
    (avoid : ∀ q : ℕ, q.Prime → ∃ r : ℤ,
      ¬(q : ℤ) ∣ r ∧ ¬(q : ℤ) ∣ (r ^ 3 - (c : ℤ)) ∧ ¬(q : ℤ) ∣ (r ^ 3 + (c : ℤ))) :
    ((Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)).Nonempty := by
  classical
  have choices (q : ℕ) : ∃ z : ℤ, q.Prime →
      ¬(q : ℤ) ∣ z ∧ ¬(q : ℤ) ∣ (z^3 - (c : ℤ)) ∧ ¬(q : ℤ) ∣ (z^3 + (c : ℤ)) := by
    by_cases h : q.Prime
    · obtain ⟨z,hz⟩ := avoid _ h
      exact ⟨z, fun _ => hz⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose z good using choices
  let a := fun q => (z q % (q : ℤ)).toNat
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset a id W.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun p hp q hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  let v := u + W * (c+1)
  let r := c+1 + ((v-(c+1)) % W)
  have big : c < r := by dsimp [r]; omega
  have bound : r ≤ c+W := by
    have rem := Nat.mod_lt (v-(c+1)) hw
    dsimp [r]
    omega
  have rv : r ≡ v [MOD W] := by
    have rem : (v-(c+1)) % W ≡ v-(c+1) [MOD W] := Nat.mod_mod _ _
    have le : c+1 ≤ v := by
      have h := Nat.mul_le_mul_right (c+1) hw
      dsimp [v]
      omega
    simpa only [r, Nat.add_sub_of_le le] using rem.add_left (c+1)
  have cube : c ≤ r^3 := big.le.trans (Nat.le_self_pow (by decide) r)
  have key (q : ℕ) (hq : q.Prime) (hd : q ∣ W) :
      ¬ q ∣ r ∧ ¬ q ∣ r^3-c ∧ ¬ q ∣ r^3+c := by
    have first : r ≡ u [MOD q] := by
      have h0 : W * (c+1) ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left hd _)
      apply (Nat.ModEq.of_dvd hd rv).trans
      simpa [v] using h0.add_left u
    have e : (r : ℤ) ≡ z q [ZMOD (q : ℤ)] := by
      refine (Int.natCast_modEq_iff.mpr
        (first.trans (hu q (Nat.mem_primeFactors.mpr ⟨hq,hd,hw.ne'⟩)))).trans ?_
      have pos : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      dsimp [a]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos)]
      exact Int.emod_emod _ _
    obtain ⟨h1,h2,h3⟩ := good q hq
    refine ⟨fun h => h1 (e.dvd_iff.mp (by exact_mod_cast h)),?_,?_⟩
    · intro h
      apply h2
      apply ((e.pow 3).sub (Int.ModEq.refl (c : ℤ))).dvd_iff.mp
      have t : (q : ℤ) ∣ ((r^3 - c : ℕ) : ℤ) := by exact_mod_cast h
      rwa [Nat.cast_sub cube, Nat.cast_pow] at t
    intro h
    apply h3
    apply ((e.pow 3).add (Int.ModEq.refl (c : ℤ))).dvd_iff.mp
    exact_mod_cast h
  exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨big,bound⟩,Nat.coprime_of_dvd (fun q hq h hd => (key _ hq hd).1 h),
    Nat.coprime_of_dvd (fun q hq h hd => (key _ hq hd).2.1 h),
    Nat.coprime_of_dvd (fun q hq h hd => (key _ hq hd).2.2 h)⟩⟩

lemma prime_term {a W : ℕ} (hw : 0 < W) (ha : a.Coprime W) (L : ℕ) :
    ∃ i : ℕ, L < i ∧ Nat.Prime (a + W*i) := by
  obtain ⟨p,gt,prime,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (a + W*L) hw.ne' ha
  have hp : a ≤ p := by omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hp).mp eq.symm
  have h : a + W*i = p := by omega
  refine ⟨i,?_,h.symm ▸ prime⟩
  by_contra! le
  have t := Nat.mul_le_mul_left W le
  omega

lemma code_facts {r W : ℕ} (hw : 0 < W) (Q : ℕ → ℕ)
    (eq : ∀ i, Q i = i * (3*r^2 + W*i*(3*r + W*i))) :
    Monotone Q ∧ (∀ i, i ≤ Q i) ∧ ∀ i, r^3 + W * Q i = (r + W*i)^3 := by
  refine ⟨?_,?_,?_⟩
  · intro i j le
    rw [eq, eq]
    gcongr
  · intro i
    rw [eq]
    by_cases h : i = 0
    · simp [h]
    have pos : 1 ≤ 3*r^2 + W*i*(3*r+W*i) := by
      have : 0 < i := Nat.pos_of_ne_zero h
      exact Nat.succ_le_of_lt (by positivity)
    simpa using Nat.mul_le_mul_left i pos
  intro i
  rw [eq]
  ring

lemma prime_rough {n : ℕ} (hn : Nat.Prime n) (k : ℕ) :
    n^k ≤ n.minFac^(2*k+1) := by
  rw [hn.minFac_eq]
  exact Nat.pow_le_pow_right hn.pos (by omega)

-- A composite passing the input cutoff belongs to a narrow range of ratios.
-- Its smaller factor d can be taken to be its least prime factor.
lemma balanced_factors {n k : ℕ} (lo : 1 < n) (comp : ¬ n.Prime)
    (sift : n^k ≤ n.minFac^(2*k+1)) :
    ∃ d e, 2 ≤ d ∧ d ≤ e ∧ e^k ≤ d^(k+1) ∧ d*e = n ∧ d ≤ n.minFac := by
  let d := n.minFac
  let e := n / d
  have hd : 2 ≤ d := (Nat.minFac_prime lo.ne').two_le
  have de : d*e = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨d,e,hd,Nat.minFac_le_div (by omega) comp,?_,de,le_rfl⟩
  apply Nat.le_of_mul_le_mul_left (c := d^k) _ (pow_pos (show 0 < d by omega) k)
  rw [← mul_pow, de, ← pow_add, show k+(k+1) = 2*k+1 by omega]
  exact sift

lemma excess_of_pair {c r W X k i : ℕ} (hw : 0 < W) (rc : c < r)
    (lo : 0 < i) (hi : i ≤ X) (comp : ¬ (r+W*i).Prime)
    (sift : (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))
    (pm : Nat.Prime ((r+W*i)^3-c)) (pp : Nat.Prime ((r+W*i)^3+c)) :
    ∃ z ∈ ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      d ≤ e ∧ e^k ≤ d^(k+1) ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac), (z.1*z.2-r)/W = i := by
  let n := r+W*i
  have gt : r < n := Nat.lt_add_of_pos_right (Nat.mul_pos hw lo)
  have cap : n ≤ r+W*X := Nat.add_le_add_left (Nat.mul_le_mul_left W hi) r
  have nn : 1 < n := by omega
  obtain ⟨d,e,hd,le,ratio,de,m⟩ := balanced_factors nn comp sift
  have ub : e ≤ n := (Nat.le_mul_of_pos_left e (show 0 < d by omega)).trans de.le
  have cube : 2*n ≤ n^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n from nn).trans (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  have v : W ∣ n-r := by simp [n]
  refine ⟨(d,e),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hd,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,ub.trans cap⟩⟩,?_⟩,?_⟩
  · change d ≤ e ∧ e^k ≤ d^(k+1) ∧ r < d*e ∧ d*e ≤ r+W*X ∧ W ∣ d*e-r ∧
      d ≤ (d*e).minFac ∧ d*e ≤ ((d*e)^3-c).minFac ∧ d*e ≤ ((d*e)^3+c).minFac
    change Nat.Prime (n^3-c) at pm
    change Nat.Prime (n^3+c) at pp
    rw [de,pm.minFac_eq,pp.minFac_eq]
    exact ⟨le,ratio,gt,cap,v,m,by omega,by omega⟩
  change (d*e-r)/W = i
  rw [de,show n-r = W*i from Nat.add_sub_cancel_left _ _,Nat.mul_div_cancel_left _ hw]

lemma input_nonempty {r W : ℕ} (hw : 0 < W) (hr : r.Coprime W)
    (Q Y : ℕ → ℕ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q i : ZMod (Y X + 1)))).Nonempty := by
  obtain ⟨i,hi,hp⟩ := prime_term hw hr 0
  filter_upwards [eventually_ge_atTop i] with X hX
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi,hX⟩,prime_rough hp k⟩)⟩

lemma output_nonempty {a W : ℕ} (hw : 0 < W) (ha : a.Coprime W)
    (Q : ℕ → ℕ) (large : ∀ i, i ≤ Q i) :
    ∀ᶠ X : ℕ in atTop, (Finset.univ.filter (fun x : ZMod (Q X + 1) => Nat.Prime (a + W*x.val))).Nonempty := by
  obtain ⟨i,_,hp⟩ := prime_term hw ha 0
  filter_upwards [eventually_ge_atTop i] with X hX
  refine ⟨(i : ZMod (Q X + 1)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rwa [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (hX.trans (large X)))]

-- Dirichlet's theorem applies to each progression separately. Taking a finite
-- conjunction gives positive denominators in all classes at the chosen scale.
lemma all_nonempty {c W : ℕ} (hw : 0 < W) (Q : ℕ → ℕ → ℕ) (Y : ℕ → ℕ) (k : ℕ)
    (large : ∀ i, i ≤ Y i) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W),
      (((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
        (fun i => (Q r i : ZMod (Y X + 1)))).Nonempty ∧
      (Finset.univ.filter (fun x : ZMod (Y X + 1) => Nat.Prime (r^3-c + W*x.val))).Nonempty ∧
      (Finset.univ.filter (fun x : ZMod (Y X + 1) => Nat.Prime (r^3+c + W*x.val))).Nonempty := by
  apply (Filter.eventually_all_finset _).mpr
  intro r mem
  obtain ⟨_,hr,hm,hp⟩ := Finset.mem_filter.mp mem
  exact (input_nonempty hw hr (Q r) Y k).and
    ((output_nonempty hw hm Y large).and (output_nonempty hw hp Y large))

-- On the chosen grid the quotient values never wrap modulo Y+1. Strict
-- growth of the cubes therefore preserves the count of all prime inputs.
lemma code_lower {W r X k Y : ℕ} (hw : 0 < W) (Q : ℕ → ℕ)
    (mono : Monotone Q) (cap : Q X ≤ Y)
    (cube : ∀ i, r^3 + W * Q i = (r + W*i)^3) :
    ((Finset.Ioc 0 X).filter (fun i => Nat.Prime (r + W*i))).card ≤
      (((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
        (fun i => (Q i : ZMod (Y+1)))).card := by
  apply Finset.card_le_card_of_injOn (fun i => (Q i : ZMod (Y+1)))
  · intro i h
    obtain ⟨m,hp⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,prime_rough hp _⟩)
  intro i hi j hj eq
  have f := congrArg ZMod.val eq
  change (Q i : ZMod (Y+1)).val = (Q j : ZMod (Y+1)).val at f
  have vi : Q i ≤ Y := (mono (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).2).trans cap
  have vj : Q j ≤ Y := (mono (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).2).trans cap
  rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le vi),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_le vj)] at f
  have e : (r + W*i)^3 = (r + W*j)^3 := by rw [← cube,← cube,f]
  have inj : StrictMono (fun x : ℕ => (r+W*x)^3) := by
    intro x y lt
    exact Nat.pow_lt_pow_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt hw) _) (by decide)
  exact inj.injective e

-- In the absence of a prime witness above W, cover the whole intersection
-- by coding the surviving factor pairs back into the same grid.
lemma cover_composites {c r W Y X k : ℕ} (hw : 0 < W) (rc : c < r)
    (Q : ℕ → ℕ) (mono : Monotone Q) (cap : Q X ≤ Y)
    (cube : ∀ i, r^3 + W * Q i = (r + W*i)^3)
    (no : ∀ n : ℕ, W < n → n.Prime → c < n^3 → (n^3-c).Prime → (n^3+c).Prime → False) :
    ((((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
      (fun i => (Q i : ZMod (Y + 1)))) ∩
      (Finset.univ.filter (fun x : ZMod (Y + 1) => Nat.Prime (r^3 - c + W*x.val))) ∩
      (Finset.univ.filter (fun x : ZMod (Y + 1) => Nat.Prime (r^3 + c + W*x.val)))).card ≤
    (((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      d ≤ e ∧ e^k ≤ d^(k+1) ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)).card := by
  let E := ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      d ≤ e ∧ e^k ≤ d^(k+1) ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
  let f := fun z : ℕ × ℕ => (Q ((z.1*z.2-r)/W) : ZMod (Y+1))
  apply le_trans _ (Finset.card_image_le (s := E) (f := f))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hab,hc'⟩ := Finset.mem_inter.mp hx
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hab
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp ha
  obtain ⟨interval,sift⟩ := Finset.mem_filter.mp hi
  obtain ⟨lo,upper⟩ := Finset.mem_Ioc.mp interval
  have val : x.val = Q i := by rw [← e,ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ((mono upper).trans cap))]
  have pm := (Finset.mem_filter.mp hb).2
  have pp := (Finset.mem_filter.mp hc').2
  rw [val] at pm pp
  have lt : c < r^3 := rc.trans_le (Nat.le_self_pow (by decide) _)
  have le := Nat.mul_le_mul_left W lo
  have small : W < r+W*i := by omega
  have big : c < (r+W*i)^3 := by rw [← cube]; omega
  have minus : Nat.Prime ((r+W*i)^3-c) := by
    rwa [← cube i,show r^3+W*Q i-c = r^3-c+W*Q i by omega]
  have plus : Nat.Prime ((r+W*i)^3+c) := by rwa [← cube i,add_right_comm]
  have comp : ¬ Nat.Prime (r+W*i) := fun h => no _ small h big minus plus
  obtain ⟨z,hz,eq⟩ := excess_of_pair hw rc lo upper comp sift minus plus
  refine Finset.mem_image.mpr ⟨z,hz,?_⟩
  dsimp only [f]
  rwa [eq]

-- Finite Fourier identities with unnormalized transforms on a cyclic group.
lemma fourier_reverse {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) :
    ∑ a, ZMod.dft f a * ZMod.stdAddChar (x*a) = (N : ℂ) * f x := by
  have h := congrFun (ZMod.dft_dft f) (-x)
  rw [ZMod.dft_apply] at h
  simpa only [mul_neg,neg_neg,smul_eq_mul,mul_comm] using h

lemma pair_transform {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    ∑ a, ZMod.dft f a * ZMod.dft g (-a) = (N : ℂ) * ∑ x, f x * g x := by
  simp_rw [ZMod.dft_apply g, mul_neg, neg_neg, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp_rw [← mul_assoc,← Finset.sum_mul]
  rw [fourier_reverse,mul_assoc]

lemma triple_transform {N : ℕ} [NeZero N] (f g h : ZMod N → ℂ) :
    ∑ a, ∑ b, ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) =
      (N : ℂ)^2 * ∑ x, f x * g x * h x := by
  simp_rw [ZMod.dft_apply h, mul_neg, neg_neg, smul_eq_mul, Finset.mul_sum,
    mul_add, AddChar.map_add_eq_mul]
  calc
    _ = ∑ x, ∑ a, ∑ b, ZMod.dft f a * ZMod.dft g b *
          (ZMod.stdAddChar (x*a) * ZMod.stdAddChar (x*b) * h x) := by
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro x _
      calc
        _ = (∑ a, ZMod.dft f a * ZMod.stdAddChar (x*a)) *
            (∑ b, ZMod.dft g b * ZMod.stdAddChar (x*b)) * h x := by
          rw [Finset.sum_mul_sum]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          ring
        _ = _ := by rw [fourier_reverse, fourier_reverse]; ring

-- The three zero-coordinate lines meet only at the origin, counted three times.
lemma separate_lines {N : ℕ} [NeZero N] (F : ZMod N → ZMod N → ℂ) :
    ∑ a, ∑ b, F a b =
      (∑ b, F 0 b) + (∑ a, F a 0) + (∑ a, F a (-a)) - 2 * F 0 0 +
        ∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then F a b else 0 := by
  have split (a b) : F a b = (if a = 0 then F a b else 0) +
      (if b = 0 then F a b else 0) + (if b = -a then F a b else 0) -
      (if a = 0 then if b = 0 then 2 * F a b else 0 else 0) +
      (if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then F a b else 0) := by
    by_cases h : a = 0
    · subst a
      by_cases k : b = 0 <;> simp [k]
      ring
    by_cases k : b = 0
    · subst b
      simp [h]
    by_cases e : b = -a <;> simp [h,k,e]
  have col : (∑ a, ∑ b, if a = 0 then F a b else 0) = ∑ b, F 0 b := by
    rw [Finset.sum_comm]
    simp
  have origin : (∑ a, ∑ b, if a = 0 then if b = 0 then 2 * F a b else 0 else 0) =
      2 * F 0 0 := by
    rw [Finset.sum_comm]
    simp
  conv_lhs =>
    arg 2
    ext a
    arg 2
    ext b
    rw [split a b]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, col, origin,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma off_lines {N : ℕ} [NeZero N] (f g h : ZMod N → ℂ) :
    (N : ℂ)^2 * (∑ x, f x * g x * h x) =
      (∑ x, f x) * (N * ∑ x, g x * h x) +
      (∑ x, g x) * (N * ∑ x, f x * h x) +
      (∑ x, h x) * (N * ∑ x, f x * g x) -
      2 * ((∑ x, f x) * (∑ x, g x) * (∑ x, h x)) +
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0) := by
  let F := fun a b => ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b))
  have first : ∑ b, F 0 b = (∑ x, f x) * (N * ∑ x, g x * h x) := by
    rw [← pair_transform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp [F,ZMod.dft_apply_zero,mul_assoc]
  have second : ∑ a, F a 0 = (∑ x, g x) * (N * ∑ x, f x * h x) := by
    rw [← pair_transform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp [F,ZMod.dft_apply_zero]; ring
  have third : ∑ a, F a (-a) = (∑ x, h x) * (N * ∑ x, f x * g x) := by
    rw [← pair_transform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp [F,ZMod.dft_apply_zero]; ring
  have origin : F 0 0 = (∑ x, f x) * (∑ x, g x) * (∑ x, h x) := by
    simp [F,ZMod.dft_apply_zero]
  rw [← triple_transform]
  change ∑ a, ∑ b, F a b = _
  rw [separate_lines F, first, second, third, origin]

lemma count_off_lines {N : ℕ} [NeZero N] (A B C : Finset (ZMod N)) :
    let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
    let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
    let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
    (N : ℝ)^2 * (A ∩ B ∩ C).card =
      A.card * ((N : ℝ) * (B ∩ C).card) +
      B.card * ((N : ℝ) * (A ∩ C).card) +
      C.card * ((N : ℝ) * (A ∩ B).card) -
      2 * ((A.card : ℝ) * B.card * C.card) +
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re := by
  intro f g h
  let I := fun (D : Finset (ZMod N)) x => if x ∈ D then (1 : ℂ) else 0
  have one (D : Finset (ZMod N)) : ∑ x, I D x = (D.card : ℂ) := by
    simp [I]
  have two (D E : Finset (ZMod N)) : ∑ x, I D x * I E x = ((D ∩ E).card : ℂ) := by
    rw [← one]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hd : x ∈ D <;> by_cases he : x ∈ E <;> simp [I,hd,he]
  have three : ∑ x, I A x * I B x * I C x = ((A ∩ B ∩ C).card : ℂ) := by
    rw [← two]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [I,ha,hb]
  have eq := off_lines (I A) (I B) (I C)
  rw [three,two,two,two,one,one,one] at eq
  have realEq := congrArg Complex.re eq
  simpa only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,show (2 : ℂ).re = 2 by norm_num,pow_two,zero_mul,mul_zero,
    sub_zero,zero_add,add_zero] using realEq

-- Divide the exact identity by the product of the three cardinalities.
-- Subtracting two from the sum of the pair ratios and the remaining signed
-- Fourier term gives the normalized triple intersection.
lemma normalized_identity {N : ℕ} [NeZero N] (A B C : Finset (ZMod N))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) :
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    let bias := fun A B C : Finset (ZMod N) =>
      let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
      let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
      let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re /
        ((A.card : ℝ) * B.card * C.card)
    pair B C + (pair A B + pair A C) + bias A B C =
      2 + (N : ℝ)^2 * (A ∩ B ∩ C).card / ((A.card : ℝ) * B.card * C.card) := by
  intro pair bias
  have pa : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have pb : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  have pc : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
  dsimp only [pair,bias]
  rw [count_off_lines A B C]
  field_simp
  ring

-- The three allowed deficits add to less than one. Once w ≥ 144^2, the
-- surplus 1/√w covers four times the elementary product error 36/w.
lemma ample_slack {w : ℕ} (hw : 20736 ≤ w) :
    4 * (36/(w : ℝ)) ≤ 1 / Real.sqrt w := by
  have wt : (20736 : ℝ) ≤ w := by exact_mod_cast hw
  have wp : (0 : ℝ) < w := by linarith
  have wq := Real.sq_sqrt wp.le
  have sp : 0 < Real.sqrt w := Real.sqrt_pos.2 wp
  have b : 144 ≤ Real.sqrt w := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right b sp.le]

lemma average_transfer {N : ℕ} [NeZero N] (J : Finset ℕ)
    (A B C : ℕ → Finset (ZMod N)) (w : ℕ) (G R : ℝ) (hw : 20736 ≤ w)
    (g : 1-36/(w : ℝ) ≤ G) (u : -2 * (36/(w : ℝ)) ≤ R)
    (supp : ∀ r ∈ J, (A r).Nonempty ∧ (B r).Nonempty ∧ (C r).Nonempty) :
    let pair := fun U V : Finset (ZMod N) =>
      (N : ℝ) * (U ∩ V).card / ((U.card : ℝ) * V.card)
    let bias := fun A B C : Finset (ZMod N) =>
      let f := fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0
      let g := fun x : ZMod N => if x ∈ B then (1 : ℂ) else 0
      let h := fun x : ZMod N => if x ∈ C then (1 : ℂ) else 0
      (∑ a, ∑ b, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a then
          ZMod.dft f a * ZMod.dft g b * ZMod.dft h (-(a+b)) else 0).re /
        ((A.card : ℝ) * B.card * C.card)
    (G - 1/3) * J.card ≤ ∑ r ∈ J, pair (B r) (C r) →
    (5/3 : ℝ) * J.card ≤ ∑ r ∈ J, (pair (A r) (B r) + pair (A r) (C r)) →
    (R - 1/3 + 1/Real.sqrt w) * J.card ≤ ∑ r ∈ J, bias (A r) (B r) (C r) →
    (36/(w : ℝ)) * J.card ≤ ∑ r ∈ J, (N : ℝ)^2 * (A r ∩ B r ∩ C r).card /
      (((A r).card : ℝ) * (B r).card * (C r).card) := by
  intro pair bias gap single remn
  have eq := Finset.sum_congr (s₁ := J) rfl fun r h =>
    normalized_identity (A r) (B r) (C r) (supp r h).1 (supp r h).2.1 (supp r h).2.2
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at eq
  rw [Finset.sum_add_distrib] at single
  have j : 0 ≤ (J.card : ℝ) := Nat.cast_nonneg _
  dsimp only [pair,bias] at gap single remn
  linarith only [eq,gap,single,remn,mul_le_mul_of_nonneg_right g j,mul_le_mul_of_nonneg_right u j,
    mul_le_mul_of_nonneg_right (ample_slack hw) j]

-- The mean lower bound of 36/w forces a class strictly above 1/w.
lemma heavy_class {N : ℕ} [NeZero N] (J : Finset ℕ)
    (A B C : ℕ → Finset (ZMod N)) (j : J.Nonempty) {w : ℕ} (wp : 0 < w)
    (full : ∀ r ∈ J, (A r).Nonempty ∧ (B r).Nonempty ∧ (C r).Nonempty)
    (h : (36/(w : ℝ)) * J.card ≤ ∑ r ∈ J, (N : ℝ)^2 * (A r ∩ B r ∩ C r).card /
      (((A r).card : ℝ) * (B r).card * (C r).card)) :
    ∃ r ∈ J, (A r).card * (B r).card * (C r).card <
      w * N^2 * (A r ∩ B r ∩ C r).card := by
  by_contra! no
  have pos : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr j
  have le (r) (hr : r ∈ J) : (N : ℝ)^2 * (A r ∩ B r ∩ C r).card /
      (((A r).card : ℝ) * (B r).card * (C r).card) ≤ 1 / (w : ℝ) := by
    obtain ⟨ha,hb,hc⟩ := full r hr
    have pa := Finset.card_pos.mpr ha
    have pb := Finset.card_pos.mpr hb
    have pc := Finset.card_pos.mpr hc
    have b : (w : ℝ) * (N : ℝ)^2 * (A r ∩ B r ∩ C r).card ≤
        ((A r).card : ℝ) * (B r).card * (C r).card := by exact_mod_cast no r hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have contra := h.trans (Finset.sum_le_sum le)
  rw [Finset.sum_const,nsmul_eq_mul] at contra
  field_simp at contra
  linarith

-- The local analysis uses only the degree bound and the sign symmetry
-- of the roots. No convergence of a singular series is required.
lemma root_limit (c q : ℕ) (hq : q.Prime) :
    ((Finset.range q).filter (fun x => x^3 % q = c % q)).card ≤ 3 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let P : (ZMod q)[X] := X^3 - C (c : ZMod q)
  have pn : P ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  let U := (Finset.range q).filter (fun x => x^3 % q = c % q)
  let B := U.image (fun x : ℕ => (x : ZMod q))
  have inj : Set.InjOn (fun x : ℕ => (x : ZMod q)) (U : Set ℕ) := by
    intro x hx y hy e
    have f := congrArg ZMod.val e
    change (x : ZMod q).val = (y : ZMod q).val at f
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at f
  have sub : B.val ⊆ P.roots := by
    intro z hz
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (show z ∈ B from hz)
    subst z
    apply (Polynomial.mem_roots pn).mpr
    have e := (ZMod.natCast_eq_natCast_iff (x^3) c q).mpr (Finset.mem_filter.mp hx).2
    simp only [Nat.cast_pow] at e
    simp [Polynomial.IsRoot,P,e]
  have h : B.card ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots sub
  rw [show P.natDegree = 3 from natDegree_X_pow_sub_C] at h
  exact (Finset.card_image_of_injOn inj).symm.le.trans h

lemma product_floor (F : ℕ → ℝ) (S : Finset ℕ) (h : ∀ q ∈ S, 0 ≤ F q ∧ F q ≤ 1) :
    1 - (∑ q ∈ S, (1 - F q)) ≤ ∏ q ∈ S, F q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS (q) (hq : q ∈ S) := h q (Finset.mem_insert_of_mem hq)
    have le := Finset.prod_le_one (fun q hq => (hS q hq).1) (fun q hq => (hS q hq).2)
    have mul := mul_nonneg (sub_nonneg.mpr (h a (Finset.mem_insert_self _ _)).2)
      (sub_nonneg.mpr le)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    linarith only [ih hS, mul]

lemma telescope {w Y : ℕ} :
    (∑ q ∈ Finset.Ioc w Y, (36 / ((q : ℝ) - 1) - 36 / q)) ≤ 36/(w : ℝ) := by
  rcases le_total w Y with h | h
  · have eq : Finset.Ioc w Y = Finset.Ico (w+1) (Y+1) := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_Ioc]
      omega
    have s := Finset.sum_Ico_sub (fun i : ℕ => -(36 / ((i : ℝ) - 1))) (Nat.succ_le_succ h)
    simp only [Nat.cast_succ,add_sub_cancel_right,neg_sub_neg] at s
    rw [eq,s]
    exact sub_le_self _ (by positivity)
  rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
  positivity

lemma bounded_product {w Y : ℕ} (hw : 576 ≤ w) (F : ℕ → ℝ)
    (h : ∀ q : ℕ, w < q → q.Prime →
      (0 ≤ F q ∧ F q ≤ 1) ∧ 1 - F q ≤ 36 / ((q : ℝ)-1) - 36/q) :
    let D := (Finset.Ioc w Y).filter Nat.Prime
    1 - 36/(w : ℝ) ≤ (∏ q ∈ D, F q) ∧ (∏ q ∈ D, F q) ≤ 1 := by
  intro D
  have ok (q) (hq : q ∈ D) := h q (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    (Finset.mem_filter.mp hq).2
  refine ⟨?_,Finset.prod_le_one (fun q hq => (ok q hq).1.1) (fun q hq => (ok q hq).1.2)⟩
  have cost : (∑ q ∈ D, (1-F q)) ≤ 36/(w : ℝ) := by
    apply le_trans _ (telescope (w := w) (Y := Y))
    apply (Finset.sum_le_sum (s := D) (fun q hq => (ok q hq).2)).trans
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro q hq _
    have ql := (Finset.mem_Ioc.mp hq).1
    have qp : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  linarith only [product_floor F D (fun q hq => (ok q hq).1),cost]

lemma small_loss {q y : ℝ} (hq : 576 < q) (hy : 0 ≤ y) (hu : y*q ≤ 6) :
    (0 ≤ 1-y^2 ∧ 1-y^2 ≤ 1) ∧ 1 - (1-y^2) ≤ 36/(q-1) - 36/q := by
  have pos : 0 < q := by linarith
  have less : 0 < q-1 := by linarith
  have le := (le_div_iff₀ pos).mpr hu
  have ub : y ≤ 1 := le.trans ((div_le_iff₀ pos).mpr (by linarith))
  refine ⟨⟨by nlinarith,by nlinarith [sq_nonneg y]⟩,?_⟩
  rw [sub_sub_cancel]
  have l := pow_le_pow_left₀ hy le 2
  apply l.trans
  field_simp
  linarith

lemma gap_product {w : ℕ} (hw : 576 ≤ w) (Y : ℕ) :
    let D := (Finset.Ioc w Y).filter Nat.Prime
    1 - 36/(w : ℝ) ≤ (∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)) ∧
      (∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)) ≤ 1 := by
  apply bounded_product (Y := Y) hw (fun q => 1 - (1 / ((q : ℝ) - 1))^2)
  intro q hq _
  have h : (576 : ℝ) < q := by exact_mod_cast hw.trans_lt hq
  have p : 0 < (q : ℝ) - 1 := by linarith
  apply small_loss h (div_nonneg (by norm_num) p.le)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ p).mpr (by linarith)

lemma local_factor {q d : ℝ} (hq : 576 < q) (lo : 0 ≤ d) (hi : d ≤ 3) :
    (q^2 * (q - 1 - 2*d) / (q - 1)^3) =
      (q * (q - 1 - d) / (q - 1)^2)^2 * (1 - (d/(q - 1 - d))^2) ∧
    (0 ≤ 1 - (d/(q - 1 - d))^2 ∧ 1 - (d/(q - 1 - d))^2 ≤ 1) ∧
    1 - (1 - (d/(q - 1 - d))^2) ≤ 36/(q-1) - 36/q := by
  have p : 0 < q-1 := by linarith
  have a : 0 < q-1-d := by linarith
  constructor
  · field_simp
    ring
  apply small_loss hq (div_nonneg lo a.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ a).mpr
  nlinarith

-- Write the triple product as the square of the single product times a
-- correction. For t = 36/w the estimate is uniform in the single product S
-- because (1-t)S² - 2S + 1 + 2t = (1-2t)(S-1)² + t(S-2)².
lemma model_floor (c w Y : ℕ) (hw : 576 ≤ w) :
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let ρ := fun q : ℕ => (((Finset.range q).filter (fun x => x^3 % q = c % q)).card : ℝ)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := ∏ q ∈ D, ((q : ℝ) * ((q : ℝ) - 1 - ρ q) / ((q : ℝ) - 1)^2)
    let T := ∏ q ∈ D, ((q : ℝ)^2 * ((q : ℝ) - 1 - 2*ρ q) / ((q : ℝ) - 1)^3)
    (-2 : ℝ) * (36/(w : ℝ)) ≤ T - 2*S - G + 2 := by
  intro D ρ G S T
  let E := fun q : ℕ => 1 - (ρ q / ((q : ℝ) - 1 - ρ q))^2
  have facts (q : ℕ) (h : w < q) (prime : q.Prime) :=
    local_factor (q := (q : ℝ)) (d := ρ q)
      (by exact_mod_cast hw.trans_lt h) (Nat.cast_nonneg _) (by dsimp only [ρ]; exact_mod_cast root_limit c q prime)
  have le : 1 - 36/(w : ℝ) ≤ ∏ q ∈ D, E q :=
    (bounded_product (Y := Y) hw E (fun q h prime => (facts q h prime).2)).1
  have eq : T = S^2 * ∏ q ∈ D, E q := by
    dsimp only [S,T]
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro q hq
    obtain ⟨interval,p⟩ := Finset.mem_filter.mp hq
    exact (facts q (Finset.mem_Ioc.mp interval).1 p).1
  have lo := mul_le_mul_of_nonneg_left le (sq_nonneg S)
  have one : G ≤ 1 := (gap_product hw Y).2
  rw [eq]
  have t : 0 ≤ 36 / (w : ℝ) := by positivity
  have wt : (576 : ℝ) ≤ w := by exact_mod_cast hw
  have small : 36/(w : ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have t' : 0 ≤ 1 - 2*(36/(w : ℝ)) := by linarith
  linarith only [lo,one,mul_nonneg t' (sq_nonneg (S-1)),mul_nonneg t (sq_nonneg (S-2))]

lemma residue_filter {q : ℕ} [NeZero q] (P : ZMod q → Prop) [DecidablePred P] :
    ((Finset.range q).filter (fun x : ℕ => P (x : ZMod q))).card =
    (Finset.univ.filter P).card := by
  refine Finset.card_bij' (fun t _ => (t : ZMod q)) (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z),?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (Finset.mem_filter.mp hz).2
  · intro t ht
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  intro z _
  exact ZMod.natCast_zmod_val z

lemma roots_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    (Finset.univ.filter (fun x : ZMod q => x^3 = -a)).card =
    (Finset.univ.filter (fun x : ZMod q => x^3 = a)).card := by
  refine Finset.card_bij' (fun t _ => -t) (fun t _ => -t) ?_ ?_ ?_ ?_
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    simp [show (-x)^3 = -(x^3) by ring,h]
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    simp [show (-x)^3 = -(x^3) by ring,h]
  · exact fun x _ => neg_neg x
  exact fun x _ => neg_neg x

lemma count_avoiding {q : ℕ} [NeZero q] (R : Finset (ZMod q)) (h : 0 ∉ R) :
    (((Finset.univ.filter fun x : ZMod q => x ≠ 0 ∧ x ∉ R).card : ℝ)) =
      (q : ℝ) - 1 - R.card := by
  have eq : (Finset.univ.filter fun x : ZMod q => x ≠ 0 ∧ x ∉ R) =
      (insert 0 R)ᶜ := by
    ext x
    simp
  rw [eq]
  have e := Finset.card_compl_add_card (insert 0 R)
  rw [Finset.card_insert_of_notMem h, ZMod.card] at e
  have e' : ((insert 0 R)ᶜ.card : ℝ) + ((R.card : ℝ)+1) = q := by exact_mod_cast e
  linarith

lemma residue_counts {q c : ℕ} (pc : 0 < c) (big : 2*c < q) :
    let single := fun (q : ℕ) (a : ZMod q) =>
      (((Finset.range q).filter (fun i : ℕ => (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ a)).card : ℝ)
    let both := fun q : ℕ => (((Finset.range q).filter (fun i : ℕ =>
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card : ℝ)
    let ρ := (((Finset.range q).filter (fun i => i^3 % q = c % q)).card : ℝ)
    single q c = (q : ℝ)-1-ρ ∧ single q (-(c : ZMod q)) = (q : ℝ)-1-ρ ∧
    both q = (q : ℝ)-1-2*ρ := by
  intro single both ρ
  let _ : NeZero q := ⟨by omega⟩
  let a : ZMod q := c
  have ne : a ≠ 0 := fun h =>
    (show c < q by omega).not_ge (Nat.le_of_dvd pc ((ZMod.natCast_eq_zero_iff c q).mp h))
  have diff : a ≠ -a := by
    intro h
    have hz : ((2*c : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_mul,Nat.cast_ofNat,two_mul]
      exact (congrArg (· + a) h).trans (neg_add_cancel a)
    exact big.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  let R := Finset.univ.filter fun x : ZMod q => x^3 = a
  let U := Finset.univ.filter fun x : ZMod q => x^3 = -a
  have r0 : 0 ∉ R := by simp [R, Ne.symm ne]
  have u0 : 0 ∉ U := by simp [U,ne]
  have disj : Disjoint R U :=
    Finset.disjoint_left.mpr fun _ h k => diff
      ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp k).2)
  have rho : ρ = (R.card : ℝ) := by
    dsimp only [R,ρ]
    rw [← residue_filter]
    congr 2
    ext i
    have e := ZMod.natCast_eq_natCast_iff (i^3) c q
    rw [Nat.cast_pow] at e
    simp only [Finset.mem_filter,a,e,Nat.ModEq]
  have u : U.card = R.card := roots_neg a
  refine ⟨?_,?_,?_⟩
  · dsimp only [single]
    rw [residue_filter (fun x : ZMod q => x ≠ 0 ∧ x^3 ≠ a),rho]
    simpa only [R,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq] using count_avoiding R r0
  · dsimp only [single]
    rw [residue_filter (fun x : ZMod q => x ≠ 0 ∧ x^3 ≠ -a),rho,← u]
    simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq] using count_avoiding U u0
  have h := count_avoiding (R ∪ U) (by simp [r0,u0])
  rw [Finset.card_union_of_disjoint disj,u,Nat.cast_add,← two_mul] at h
  dsimp only [both]
  rw [residue_filter (fun x : ZMod q => x ≠ 0 ∧ x^3 ≠ a ∧ x^3 ≠ -a),rho]
  simpa only [R,U,Finset.mem_union,not_or,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq] using h

lemma residue_floor {c w : ℕ} (Y : ℕ) (pc : 0 < c) (hw : 576 ≤ w) (wc : 2*c ≤ w) :
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let single := fun (q : ℕ) (a : ZMod q) =>
      (((Finset.range q).filter (fun i : ℕ => (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ a)).card : ℝ)
    let both := fun q : ℕ => (((Finset.range q).filter (fun i : ℕ =>
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card : ℝ)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := ∏ q ∈ D, ((q : ℝ) * single q c / ((q : ℝ) - 1)^2)
    let U := ∏ q ∈ D, ((q : ℝ) * single q (-(c : ZMod q)) / ((q : ℝ) - 1)^2)
    let T := ∏ q ∈ D, ((q : ℝ)^2 * both q / ((q : ℝ) - 1)^3)
    (-2 : ℝ) * (36/(w : ℝ)) ≤ T - S - U - G + 2 := by
  intro D single both G S U T
  let ρ := fun q : ℕ => (((Finset.range q).filter (fun x => x^3 % q = c % q)).card : ℝ)
  let A := ∏ q ∈ D, ((q : ℝ) * ((q : ℝ) - 1 - ρ q) / ((q : ℝ) - 1)^2)
  let B := ∏ q ∈ D, ((q : ℝ)^2 * ((q : ℝ) - 1 - 2*ρ q) / ((q : ℝ) - 1)^3)
  have e (q) (hq : q ∈ D) :
      single q c = (q : ℝ)-1-ρ q ∧ single q (-(c : ZMod q)) = (q : ℝ)-1-ρ q ∧
      both q = (q : ℝ)-1-2*ρ q :=
    residue_counts pc (wc.trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
  have hs : S = A := Finset.prod_congr rfl fun q hq => by rw [(e q hq).1]
  have hu : U = A := Finset.prod_congr rfl fun q hq => by rw [(e q hq).2.1]
  have ht : T = B := Finset.prod_congr rfl fun q hq => by rw [(e q hq).2.2]
  rw [hs,hu,ht,sub_sub B A A,← two_mul]
  exact model_floor c w Y hw

-- The complete period model factors by the Chinese remainder theorem.
-- The bijection below works for any family of local residue conditions.
lemma combine_mod {a b : ℕ} (D : Finset ℕ) (hp : ∀ q ∈ D, Nat.Prime q)
    (cong : ∀ q ∈ D, a ≡ b [MOD q]) : a ≡ b [MOD ∏ q ∈ D, q] := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert q D h ih =>
    have hq := hp q (Finset.mem_insert_self _ _)
    have sub (p) (k : p ∈ D) := hp p (Finset.mem_insert_of_mem k)
    rw [Finset.prod_insert h]
    have cop : q.Coprime (∏ p ∈ D, p) :=
      Nat.Coprime.prod_right fun p k => (Nat.coprime_primes hq (sub p k)).mpr
        (fun e => h (e.symm ▸ k))
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨cong q (Finset.mem_insert_self _ _),ih sub fun p k => cong p (Finset.mem_insert_of_mem k)⟩

lemma sift_count (D : Finset ℕ) (hp : ∀ q ∈ D, Nat.Prime q)
    (P : (q : ℕ) → ZMod q → Prop) [∀ q, DecidablePred (P q)] :
    ((Finset.range (∏ q ∈ D, q)).filter fun x : ℕ => ∀ q ∈ D, P q x).card =
      ∏ q ∈ D, ((Finset.range q).filter (fun x : ℕ => P q x)).card := by
  classical
  let M := ∏ q ∈ D, q
  let V := fun q : ℕ => (Finset.range q).filter fun x : ℕ => P q x
  let S := (Finset.range M).filter fun x : ℕ => ∀ q ∈ D, P q x
  let residues := fun x : ℕ => fun q : ℕ => fun _ : q ∈ D => x % q
  have inj : Set.InjOn residues (S : Set ℕ) := by
    intro x hx y hy eq
    apply Nat.ModEq.eq_of_lt_of_lt (combine_mod D hp ?_)
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    exact fun q hq => congrFun (congrFun eq q) hq
  have sur : S.image residues = D.pi V := by
    ext f
    rw [Finset.mem_image,Finset.mem_pi]
    constructor
    · rintro ⟨x,hx,rfl⟩ q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (hp q hq).pos),?_⟩
      have e : (x%q : ℕ) ≡ x [MOD q] := Nat.mod_mod _ _
      dsimp only [residues]
      rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr e]
      exact (Finset.mem_filter.mp hx).2 q hq
    intro hf
    let g := fun q => if h : q ∈ D then f q h else 0
    have nz (q) (h : q ∈ D) : id q ≠ 0 := (hp q h).ne_zero
    have pp : (D : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p h q k ne => (Nat.coprime_primes (hp p h) (hp q k)).mpr ne
    let x := Nat.chineseRemainderOfFinset g id D nz pp
    have rem (q) (h : q ∈ D) : x.val ≡ f q h [MOD q] := by
      simpa only [id,g,dif_pos h] using x.property q h
    refine ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.chineseRemainderOfFinset_lt_prod g id nz pp),?_⟩,?_⟩
    · intro q hq
      rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr (rem q hq)]
      exact (Finset.mem_filter.mp (hf q hq)).2
    funext q h
    exact (show x.val % q = f q h % q from rem q h).trans
      (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (hf q h)).1))
  exact (Finset.card_image_of_injOn inj).symm.trans
    ((congrArg Finset.card sur).trans (Finset.card_pi D V))

lemma scaled_count (D : Finset ℕ) (hp : ∀ q ∈ D, Nat.Prime q)
    (P : (q : ℕ) → ZMod q → Prop) [∀ q, DecidablePred (P q)] (d : ℕ) :
    let M := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    (M : ℝ)^d * ((Finset.range M).filter (fun x : ℕ => ∀ q ∈ D, P q x)).card / V^(d+1) =
      ∏ q ∈ D, ((q : ℝ)^d * ((Finset.range q).filter (fun x : ℕ => P q x)).card /
        ((q : ℝ)-1)^(d+1)) := by
  dsimp only
  rw [sift_count D hp P, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]

lemma full_period_bound {c w : ℕ} (Y : ℕ) (pc : 0 < c) (hw : 576 ≤ w) (wc : 2*c ≤ w) :
    let D := (Finset.Ioc w Y).filter Nat.Prime
    let M := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let G := ∏ q ∈ D, (1 - (1 / ((q : ℝ) - 1))^2)
    let S := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q))).card / V^2
    let U := (M : ℝ) * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^2
    let T := (M : ℝ)^2 * ((Finset.range M).filter (fun i : ℕ => ∀ q ∈ D,
      (i : ZMod q) ≠ 0 ∧ (i : ZMod q)^3 ≠ (c : ZMod q) ∧
      (i : ZMod q)^3 ≠ -(c : ZMod q))).card / V^3
    (-2 : ℝ) * (36/(w : ℝ)) ≤ T - S - U - G + 2 := by
  intro D M V G S U T
  have hp (q : ℕ) (h : q ∈ D) := (Finset.mem_filter.mp h).2
  have a := scaled_count D hp (fun q x => x ≠ 0 ∧ x^3 ≠ (c : ZMod q)) 1
  have b := scaled_count D hp (fun q x => x ≠ 0 ∧ x^3 ≠ -(c : ZMod q)) 1
  have t := scaled_count D hp
    (fun q x => x ≠ 0 ∧ x^3 ≠ (c : ZMod q) ∧ x^3 ≠ -(c : ZMod q)) 2
  simp only [pow_one] at a b
  dsimp only [S,U,T,M,V]
  rw [a,b,t]
  exact residue_floor Y pc hw wc

-- If 2^j ≤ e/d and e^k ≤ d^(k+1), then 2^(jk) ≤ d. Hence at most
-- ℓ/k + 1 dyadic intervals are needed at binary logarithm ℓ.
lemma locate_strip {k d e L : ℕ} (hk : 0 < k) (hd : 2 ≤ d) (hde : d ≤ e)
    (he : e^k ≤ d^(k+1)) (bound : d ≤ L) :
    ∃ j ∈ Finset.range (Nat.log 2 L / k + 1), 2^j*d ≤ e ∧ e < 2^(j+1)*d := by
  let j := Nat.log 2 (e/d)
  have dp : 0 < d := by omega
  have pos := Nat.div_pos hde dp
  have lo : 2^j*d ≤ e := (Nat.le_div_iff_mul_le dp).mp (Nat.pow_log_le_self 2 pos.ne')
  have hi : e < 2^(j+1)*d := (Nat.div_lt_iff_lt_mul dp).mp
    (Nat.lt_pow_succ_log_self (by decide) (e/d))
  refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr ?_)),lo,hi⟩
  apply Nat.le_log_of_pow_le (by decide)
  apply le_trans _ bound
  have key := (Nat.pow_le_pow_left lo k).trans he
  rw [mul_pow,← pow_mul,pow_succ,mul_comm (d^k) d] at key
  exact Nat.le_of_mul_le_mul_right key (pow_pos dp k)

lemma strip_budget {w k K ℓ : ℕ} (cut : 2*w*K ≤ k) (lim : 2*w*K ≤ ℓ) :
    w*K*(ℓ/k+1) ≤ ℓ := by
  have b := (Nat.mul_le_mul_right (ℓ/k) cut).trans (Nat.mul_div_le ℓ k)
  nlinarith

lemma sum_strips {w k K ℓ N M : ℕ} (hk : 2 ≤ k) (cut : 2*w*K ≤ k)
    (lim : 2*w*K ≤ ℓ) (pos : 0 < ℓ)
    (E : Finset (ℕ × ℕ)) (D : ℕ → Finset (ℕ × ℕ))
    (cover : E ⊆ (Finset.range (ℓ/k+1)).biUnion D)
    (bound : ∀ j, 2*j ≤ ℓ → ℓ*N^2*(D j).card ≤ K*M) :
    w*N^2*E.card ≤ M := by
  let I := Finset.range (ℓ/k+1)
  have u (j : ℕ) (hj : j ∈ I) : 2*j ≤ ℓ := by
    have b := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [mul_comm]
    exact (Nat.mul_le_mul_left j hk).trans b
  have le : E.card ≤ ∑ j ∈ I, (D j).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have val : ℓ*N^2*E.card ≤ (ℓ/k+1)*(K*M) := by
    apply (Nat.mul_le_mul_left _ le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum fun j hj => bound j (u j hj)).trans
    simp [I]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = w*(ℓ*N^2*E.card) := by ring
    _ ≤ w*((ℓ/k+1)*(K*M)) := Nat.mul_le_mul_left _ val
    _ = w*K*(ℓ/k+1)*M := by ring
    _ ≤ ℓ*M := Nat.mul_le_mul_right _ (strip_budget cut lim)

-- Choose k ≥ 2wK after learning the sieve constant. Once X ≥ 2^k,
-- summing the strip bounds costs at most 1/w in the normalized count.
lemma balanced_bound {w c W r X K k N M : ℕ} (hw : 0 < W)
    (hk : 2 ≤ k) (cut : 2*w*K ≤ k) (hx : 2^k ≤ X)
    (strips :
      let ℓ := Nat.log 2 (r+W*X)
      ∀ j : ℕ, 2*j ≤ ℓ →
      let D := ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
        let d := z.1
        let e := z.2
        let n := d*e
        2^j*d ≤ e ∧ e < 2^(j+1)*d ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
        d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
      ℓ * N^2 * D.card ≤ K*M) :
    w * N^2 * (((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      d ≤ e ∧ e^k ≤ d^(k+1) ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)).card ≤ M := by
  let ℓ := Nat.log 2 (r+W*X)
  let D := fun j : ℕ => ((Finset.Icc 2 (r+W*X)) ×ˢ (Finset.Icc 2 (r+W*X))).filter (fun z =>
      let d := z.1
      let e := z.2
      let n := d*e
      2^j*d ≤ e ∧ e < 2^(j+1)*d ∧ r < n ∧ n ≤ r+W*X ∧ W ∣ n-r ∧
      d ≤ n.minFac ∧ n ≤ (n^3-c).minFac ∧ n ≤ (n^3+c).minFac)
  have le : k ≤ ℓ := Nat.le_log_of_pow_le (by decide)
    (hx.trans ((Nat.le_mul_of_pos_left X hw).trans (Nat.le_add_left _ r)))
  refine sum_strips (ℓ := ℓ) hk cut (cut.trans le) (by omega) _ D ?_ strips
  intro z hz
  obtain ⟨mem,ratio,small,rest⟩ := Finset.mem_filter.mp hz
  obtain ⟨hd,bd⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp mem).1
  obtain ⟨j,hj,low,high⟩ := locate_strip (by omega) hd ratio small bd
  exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨mem,low,high,rest⟩⟩

-- Choose the primorial above any proposed bound. At a common scale one
-- residue class exceeds the entire contribution allowed from composites.
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a047363_R2.H2 := by
  intro pairs singles mixed sieve c pos irr _ avoid
  have nc := no_cube irr
  apply Set.infinite_of_not_bddAbove
  rintro ⟨L,bound⟩
  obtain ⟨v,lv,vp⟩ := Nat.exists_infinite_primes L
  have good := (mixed c pos nc).and_eventually
    ((pairs c pos).and ((singles c pos nc).and
      ((sieve c pos nc).and (eventually_ge_atTop (max (max v 20736) (2*c))))))
  obtain ⟨w,hm,hg,hs,siev,hw⟩ := good.exists
  let W := primorial w
  let J := (Finset.Ioc c (c+W)).filter (fun r =>
      r.Coprime W ∧ (r^3-c).Coprime W ∧ (r^3+c).Coprime W)
  let Q := fun r i : ℕ => i * (3*r^2 + W*i*(3*r + W*i))
  let Y := Q (c+W)
  have wp : 0 < W := primorial_pos _
  obtain ⟨lw,wc⟩ := max_le_iff.mp hw
  have huge : 20736 ≤ w := le_trans (le_max_right _ _) lw
  have big : 576 ≤ w := by omega
  have vd : v ∣ W := by
    apply Nat.dvd_of_mem_primeFactors
    rw [primeFactors_primorial, Nat.mem_primesLE]
    exact ⟨le_trans (le_max_left _ _) lw,vp⟩
  have start : L ≤ W := lv.trans (Nat.le_of_dvd wp vd)
  have j : J.Nonempty := simultaneous_residue wp avoid
  have large := (code_facts (r := c+W) wp Y (fun _ => rfl)).2.1
  have tends : Tendsto Y atTop atTop := tendsto_atTop_mono large tendsto_id
  have lin := tends.eventually hg
  obtain ⟨K,sift⟩ := siev
  obtain ⟨k,rest,one,hk⟩ :=
    (hm.and_eventually (hs.and (eventually_ge_atTop (max 2 (2*w*K))))).exists
  obtain ⟨k2,cut⟩ := max_le_iff.mp hk
  have supp := all_nonempty (c := c) wp Q Y k large
  obtain ⟨X,res,single,gap,full,up,hx⟩ :=
    (rest.and_eventually (one.and (lin.and (supp.and (sift.and
      (eventually_ge_atTop (2^k))))))).exists
  let N := Y X + 1
  let A := fun r : ℕ => ((Finset.Ioc 0 X).filter (fun i => (r+W*i)^k ≤ (r+W*i).minFac^(2*k+1))).image
    (fun i => (Q r i : ZMod N))
  let B := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 - c + W*x.val))
  let C := fun r : ℕ => Finset.univ.filter (fun x : ZMod N => Nat.Prime (r^3 + c + W*x.val))
  have h := average_transfer (N := Y X + 1) J A B C w _ _ huge
    (gap_product big (Y X)).1 (full_period_bound X pos big wc) full gap single res
  obtain ⟨r,mem,hit⟩ := heavy_class J A B C j (show 0 < w by omega) full h
  obtain ⟨rc,top⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp mem).1
  obtain ⟨mon,_,cube⟩ := code_facts (r := r) wp (Q r) (fun _ => rfl)
  have cap : Q r X ≤ Y X := by
    dsimp only [Y,Q]
    gcongr
  have no (p : ℕ) (hp : W < p) (pri : p.Prime) (lt : c < p^3)
      (pm : (p^3-c).Prime) (pp : (p^3+c).Prime) : False :=
    (start.trans_lt hp).not_ge (bound (show p ∈ {p : ℕ | Nat.Prime p ∧ c < p^3 ∧
      Nat.Prime (p^3-c) ∧ Nat.Prime (p^3+c)} from ⟨pri,lt,pm,pp⟩))
  have incl := code_lower (k := k) wp (Q r) mon cap cube
  have cover := cover_composites (k := k) wp rc (Q r) mon cap cube no
  have b := balanced_bound (r := r) (c := c) (N := N)
    (M := ((Finset.Ioc 0 X).filter (fun i => Nat.Prime (r + W*i))).card *
      (B r).card * (C r).card) wp k2 cut hx (up r mem)
  apply hit.not_ge
  exact (Nat.mul_le_mul_left (w*N^2) cover).trans (b.trans
    (Nat.mul_le_mul_right (C r).card (Nat.mul_le_mul_right (B r).card incl)))

end OMA.R_oeis_a047363_R2_H2_R1
