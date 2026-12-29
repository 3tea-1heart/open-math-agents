import OMAStatements.S_heisenberg_odd_ring_first_excited_state

-- Reduction heisenberg-odd-ring-first-excited-state.R1 of First excited state of odd rings of half-integer spins
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_heisenberg_odd_ring_first_excited_state_R1

open OMA.S_heisenberg_odd_ring_first_excited_state Matrix

/- Schnack, arXiv:cond-mat/0006317, section II, equations (1)-(4).
Write q = 3 floor((N+1)/4). B counts individual states, not multiplets.

The first step concerns only the joint representation at arbitrary energy:
at fixed momentum, spin 3/2 occurs in quartets. -/
def H1 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let G := fun e : ℝ => Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)
  let J := Module.End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ)
  let B := fun e : ℝ => Module.finrank ℂ (↥((G e ⊓ J) ⊓ momentumSpace N d q))
  ∀ e ∈ levels N d, 4 ∣ B e

/- The second step is a trace formula with no assumption about the order
of the spin sectors. Shift by the ferromagnetic energy C. The Fourier
average in W selects momentum q. The weights r=1 and r=2 correspond to
magnetizations 3/2 and 5/2. Subtracting cancels every higher multiplet. -/
def H2 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let G := fun e : ℝ => Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)
  let J := Module.End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ)
  let B := fun e : ℝ => Module.finrank ℂ (↥((G e ⊓ J) ⊓ momentumSpace N d q))
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  ∃ S : Finset ℝ, (∀ e, e ∈ S ↔ e ∈ levels N d) ∧ (∀ e ∈ S, e ≤ C) ∧
    ∀ k : ℕ, Q k = ∑ e ∈ S, (B e : ℝ) * (C - e) ^ k ∧
      (A ^ k).trace.re = ∑ e ∈ S, (Module.finrank ℂ (G e) : ℝ) * (C - e) ^ k

/-- Only the ground degeneracy is needed here. No momentum or spin label. -/
def H3 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  ∃ g : ℝ, IsLeast (levels N d) g ∧
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (g : ℂ)) = 4

/- Finite matrix inequalities, with no unknown energy or eigenvector.
P removes the two selected momentum sectors of spin 3/2. The factor four
in the last test cancels the diagonal contribution of the ground space.
The power k may depend on both parameters. -/
def H4 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  let P := fun k : ℕ => (A ^ k).trace.re - 2 * Q k
  ∃ k : ℕ, 0 < Q k ∧ Q k ^ 2 < 8 * Q (2 * k) ∧
    Q k * (P k ^ 2 - 4 * P (2 * k)) < P k * Q (2 * k)


/- In a finite spectrum the ratio of a second moment to a first moment is
bounded by the largest value on the support, including with multiplicities. -/
lemma moment_cap (S : Finset ℝ) (a : ℝ → ℕ) (f : ℝ → ℝ) (b : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hc : ∀ x ∈ S, 0 < a x → f x ≤ b) :
    ∑ x ∈ S, (a x : ℝ) * f x ^ 2 ≤ (∑ x ∈ S, (a x : ℝ) * f x) * b := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases ha : a x = 0
  · simp [ha]
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc x hx (Nat.pos_of_ne_zero ha))
    (mul_nonneg (Nat.cast_nonneg _) (hf x hx))

lemma quartet_bound (Q Q2 b : ℝ) (hQ : 0 < Q) (h2 : Q2 ≤ Q * b)
    (h : Q ^ 2 < 8 * Q2) : Q < 8 * b := by
  apply lt_of_mul_lt_mul_left _ hQ.le
  linarith only [h, h2]

lemma separation_bound (P P2 Q Q2 a b : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hp : P2 ≤ P * a) (hq : Q2 ≤ Q * b)
    (h : Q * (P ^ 2 - 4 * P2) < P * Q2) : P < 4 * a + b := by
  by_contra! hbad
  have hlow := mul_le_mul_of_nonneg_left hbad hP
  have hdiff : P * b ≤ P ^ 2 - 4 * P2 := by linarith only [hp, hlow]
  have hleft := mul_le_mul_of_nonneg_left hdiff hQ.le
  have hright := mul_le_mul_of_nonneg_left hq hP
  linarith only [h, hleft, hright]

/-- A distinct residual level contributes at least one further state. -/
lemma pair_lower (S : Finset ℝ) (a : ℝ → ℕ) (f : ℝ → ℝ) (g x : ℝ)
    (hf : ∀ y ∈ S, 0 ≤ f y) (hg : g ∈ S) (hx : x ∈ S) (hne : g ≠ x)
    (ha : a g = 4) (hxpos : 0 < a x) :
    4 * f g + f x ≤ ∑ y ∈ S, (a y : ℝ) * f y := by
  have hsub : ({g, x} : Finset ℝ) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hg
    · exact hx
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun y => (a y : ℝ) * f y) hsub
    (fun y hy _ => mul_nonneg (Nat.cast_nonneg _) (hf y hy))
  rw [Finset.sum_pair hne, ha, Nat.cast_ofNat] at hsum
  apply le_trans _ hsum
  exact add_le_add le_rfl (le_mul_of_one_le_left (hf _ hx) (Nat.one_le_cast.mpr hxpos))

/-- The residual sector has four states at the bottom. The selected sector
comes in quartets and is absent there. Two strict inequalities in four
moments force its bottom to be exactly the next level, with one quartet
and no residual states there. The function f need only be antitone. -/
lemma select_level (S : Finset ℝ) (a b : ℝ → ℕ) (f : ℝ → ℝ) (g : ℝ)
    (hg : g ∈ S) (hmin : ∀ x ∈ S, g ≤ x) (hag : a g = 4) (hbg : b g = 0)
    (hsupp : ∀ x ∈ S, 0 < a x + b x) (hdiv : ∀ x ∈ S, 4 ∣ b x)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hanti : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f y ≤ f x)
    (P P2 Q Q2 : ℝ)
    (hp : P = ∑ x ∈ S, (a x : ℝ) * f x)
    (hp2 : P2 = ∑ x ∈ S, (a x : ℝ) * f x ^ 2)
    (hq : Q = ∑ x ∈ S, (b x : ℝ) * f x)
    (hq2 : Q2 = ∑ x ∈ S, (b x : ℝ) * f x ^ 2)
    (hQ : 0 < Q) (hmult : Q ^ 2 < 8 * Q2)
    (hgap : Q * (P ^ 2 - 4 * P2) < P * Q2) :
    ∃ t ∈ S, g < t ∧ (∀ x ∈ S, g < x → t ≤ x) ∧ a t = 0 ∧ b t = 4 := by
  have hex : (S.filter (fun x => 0 < b x)).Nonempty := by
    by_contra hn
    have hz : Q = 0 := by
      rw [hq]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hb : b x = 0 := Nat.eq_zero_of_not_pos fun h =>
        hn ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      simp [hb]
    exact hQ.ne' hz
  obtain ⟨t, htf, hleast⟩ := Finset.exists_min_image _ (fun x : ℝ => x) hex
  obtain ⟨ht, hbt⟩ := Finset.mem_filter.mp htf
  have htmin : ∀ x ∈ S, 0 < b x → t ≤ x :=
    fun x hx hb => hleast x (Finset.mem_filter.mpr ⟨hx, hb⟩)
  have hgt : g < t := lt_of_le_of_ne (hmin t ht) (by
    intro h
    rw [← h, hbg] at hbt
    exact lt_irrefl _ hbt)
  have hp0 : 0 ≤ P := by
    rw [hp]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (Nat.cast_nonneg _) (hf x hx)
  have hpcap : P2 ≤ P * f g := by
    rw [hp2, hp]
    exact moment_cap S a f (f g) hf (fun x hx _ => hanti g hg x hx (hmin x hx))
  have hqcap : Q2 ≤ Q * f t := by
    rw [hq2, hq]
    exact moment_cap S b f (f t) hf (fun x hx hb => hanti t ht x hx (htmin x hx hb))
  have hsmall : b t < 8 := by
    by_contra! hlarge
    have h8 : (8 : ℝ) ≤ b t := by exact_mod_cast hlarge
    have hsingle : (b t : ℝ) * f t ≤ Q := by
      rw [hq]
      exact Finset.single_le_sum (f := fun x => (b x : ℝ) * f x)
        (fun x hx => mul_nonneg (Nat.cast_nonneg _) (hf x hx)) ht
    exact (quartet_bound Q Q2 (f t) hQ hqcap hmult).not_ge
      ((mul_le_mul_of_nonneg_right h8 (hf t ht)).trans hsingle)
  have hone : b t = 4 := by
    have hd := hdiv t ht
    omega
  have hsep := separation_bound P P2 Q Q2 (f g) (f t) hp0 hQ hpcap hqcap hgap
  have hnone : ∀ x ∈ S, g < x → x ≤ t → a x = 0 := by
    intro x hx hgx hxt
    by_contra hax
    have hlow := pair_lower S a f g x hf hg hx hgx.ne hag (Nat.pos_of_ne_zero hax)
    rw [← hp] at hlow
    exact hsep.not_ge ((add_le_add le_rfl (hanti x hx t ht hxt)).trans hlow)
  refine ⟨t, ht, hgt, ?_, hnone t ht hgt le_rfl, hone⟩
  intro x hx hgx
  by_contra! hxt
  have hax := hnone x hx hgx hxt.le
  have hxpos := hsupp x hx
  exact hxt.not_ge (htmin x hx (by omega))

/-- Convert full and projected traces into the residual and selected
moments, including the natural-number subtraction of dimensions. -/
lemma trace_selection (L : Set ℝ) (C : ℝ) (F Q : ℕ → ℝ) (D B : ℝ → ℕ)
    (hr : ∀ e ∈ L, 0 < D e ∧ 4 ∣ B e ∧ 2 * B e ≤ D e)
    (hs : ∃ S : Finset ℝ, (∀ e, e ∈ S ↔ e ∈ L) ∧ (∀ e ∈ S, e ≤ C) ∧
      ∀ k : ℕ, Q k = ∑ e ∈ S, (B e : ℝ) * (C - e) ^ k ∧
        F k = ∑ e ∈ S, (D e : ℝ) * (C - e) ^ k)
    (hg : ∃ g : ℝ, IsLeast L g ∧ D g = 4)
    (hw : let P := fun k : ℕ => F k - 2 * Q k
          ∃ k : ℕ, 0 < Q k ∧ Q k ^ 2 < 8 * Q (2 * k) ∧
            Q k * (P k ^ 2 - 4 * P (2 * k)) < P k * Q (2 * k)) :
    ∃ g t : ℝ, IsLeast L g ∧ IsLeast {e ∈ L | g < e} t ∧ D t = 8 ∧ B t = 4 := by
  obtain ⟨S, hmem, hb, hm⟩ := hs
  obtain ⟨g, hleast, hdim⟩ := hg
  obtain ⟨k, hQ, hmult, hgap⟩ := hw
  let P := fun n : ℕ => F n - 2 * Q n
  let a := fun e : ℝ => D e - 2 * B e
  let f := fun e : ℝ => (C - e) ^ k
  have hpos : ∀ e ∈ S, 0 ≤ f e := fun e he => pow_nonneg (sub_nonneg.mpr (hb e he)) k
  have hanti : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f y ≤ f x := fun x _ y hy hxy =>
    pow_le_pow_left₀ (sub_nonneg.mpr (hb y hy)) (sub_le_sub_left hxy C) k
  have hres : ∀ n : ℕ, P n = ∑ e ∈ S, (a e : ℝ) * (C - e) ^ n := by
    intro n
    unfold P
    rw [(hm n).2, (hm n).1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hle := (hr e ((hmem e).mp he)).2.2
    unfold a
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hp2 : P (2 * k) = ∑ e ∈ S, (a e : ℝ) * f e ^ 2 := by
    rw [hres]
    exact Finset.sum_congr rfl fun e _ => congrArg ((a e : ℝ) * ·) (pow_mul' (C - e) 2 k)
  have hq2 : Q (2 * k) = ∑ e ∈ S, (B e : ℝ) * f e ^ 2 := by
    rw [(hm _).1]
    exact Finset.sum_congr rfl fun e _ => congrArg ((B e : ℝ) * ·) (pow_mul' (C - e) 2 k)
  have hbg : B g = 0 := by
    obtain ⟨_, hd, hle⟩ := hr g hleast.1
    omega
  have hag : a g = 4 := by simp [a, hdim, hbg]
  have hsupp : ∀ e ∈ S, 0 < a e + B e := by
    intro e he
    have hde := (hr e ((hmem e).mp he)).1
    unfold a
    omega
  obtain ⟨t, ht, hgt, hnext, hat, hbt⟩ :=
    select_level S a B f g ((hmem g).mpr hleast.1)
      (fun x hx => hleast.2 ((hmem x).mp hx)) hag hbg hsupp
      (fun x hx => (hr x ((hmem x).mp hx)).2.1) hpos hanti
      (P k) (P (2 * k)) (Q k) (Q (2 * k)) (hres k) hp2 (hm k).1 hq2 hQ hmult hgap
  have htL := (hmem t).mp ht
  have hle := (hr t htL).2.2
  unfold a at hat
  refine ⟨g, t, hleast, ⟨⟨htL, hgt⟩, ?_⟩, by omega, hbt⟩
  exact fun x hx => hnext x ((hmem x).mpr hx.1) hx.2

/-- Opposite phases can coincide only at a half turn or the identity. -/
lemma phase_ne (N : ℕ) (k : ℤ) (hN : 0 < N) (hk : ¬(N : ℤ) ∣ 2 * k) :
    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) ≠
    Complex.exp (-(2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / (N : ℂ))) := by
  intro h
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Int.cast_neg] at hj
  field_simp at hj
  apply hk
  refine ⟨-j, ?_⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -hj

lemma opposite_momenta (N d : ℕ) (hN : 7 ≤ N) (ho : Odd N) :
    Disjoint (momentumSpace N d (3 * ((N + 1) / 4 : ℕ)))
      (momentumSpace N d (-(3 * ((N + 1) / 4 : ℕ)))) := by
  apply (Module.End.eigenspaces_iSupIndep (Matrix.toLin' (shift N d))).pairwiseDisjoint
  apply phase_ne N _ (by omega)
  intro hd
  have hh : (N : ℤ) ∣ ((2 * (3 * ((N + 1) / 4))) : ℕ) := by
    push_cast
    exact hd
  have h := ho.coprime_two_right.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hh)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h

lemma paired_rank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X A B : Submodule ℂ V) (hd : Disjoint A B)
    (he : Module.finrank ℂ (↥(X ⊓ A)) = Module.finrank ℂ (↥(X ⊓ B))) :
    2 * Module.finrank ℂ (↥(X ⊓ A)) ≤ Module.finrank ℂ X := by
  have hi : Disjoint (X ⊓ A) (X ⊓ B) := hd.mono inf_le_right inf_le_right
  have h0 := Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hi)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ A) (X ⊓ B)
  have hle : (X ⊓ A) ⊔ (X ⊓ B) ≤ X := sup_le inf_le_left inf_le_left
  have hbound := Submodule.finrank_mono hle
  omega

/- In the product basis all the local matrices are real. This gives the
pairing at opposite momenta without assuming reflection multiplicities. -/
open ComplexConjugate

lemma conj_two : conj (2 : ℂ) = 2 := by
  rw [← one_add_one_eq_two, _root_.map_add, map_one]

lemma real_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ)
    (M : Matrix ι ι ℂ) (hc : conj c = c) (hm : (starRingEnd ℂ).mapMatrix M = M) :
    (starRingEnd ℂ).mapMatrix (c • M) = c • M := by
  ext i j
  have h : conj (M i j) = M i j := congrArg (fun A : Matrix ι ι ℂ => A i j) hm
  change conj (c * M i j) = c * M i j
  rw [_root_.map_mul, hc, h]

lemma real_exchange {N : ℕ} (d : ℕ) (i j : Fin N) :
    (starRingEnd ℂ).mapMatrix (exchange d i j) = exchange d i j := by
  have hz (a : Fin N) : (starRingEnd ℂ).mapMatrix (atSite a (sz d)) = atSite a (sz d) := by
    ext σ τ
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, atSite, sz, Matrix.of_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp [conj_two]
  have hp (a : Fin N) : (starRingEnd ℂ).mapMatrix (atSite a (sp d)) = atSite a (sp d) := by
    ext σ τ
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, atSite, sp, Matrix.of_apply]
    split_ifs <;> simp
  have hm (a : Fin N) : (starRingEnd ℂ).mapMatrix (atSite a (sm d)) = atSite a (sm d) := by
    ext σ τ
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, atSite, sm, sp, Matrix.of_apply,
      Matrix.conjTranspose_apply]
    split_ifs <;> simp
  unfold exchange
  rw [_root_.map_add, _root_.map_mul, hz, hz]
  congr 1
  exact real_smul _ _ (by simp [conj_two]) (by simp only [_root_.map_add, _root_.map_mul, hp, hm])

lemma real_hamiltonian (N d : ℕ) :
    (starRingEnd ℂ).mapMatrix (hamiltonian N d) = hamiltonian N d := by
  unfold hamiltonian
  exact real_smul _ _ (by simp [conj_two]) (by simp only [_root_.map_sum, real_exchange])

lemma real_spin (N d : ℕ) :
    (starRingEnd ℂ).mapMatrix (totalSpinSq N d) = totalSpinSq N d := by
  simp only [totalSpinSq, _root_.map_sum, real_exchange]

lemma real_shift (N d : ℕ) :
    (starRingEnd ℂ).mapMatrix (shift N d) = shift N d := by
  ext σ τ
  simp [RingHom.mapMatrix_apply, shift, apply_ite]

lemma conjugate_eigen {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hm : (starRingEnd ℂ).mapMatrix M = M) {v : ι → ℂ} {z : ℂ}
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' M) z) :
    star v ∈ Module.End.eigenspace (Matrix.toLin' M) (conj z) := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
  funext i
  have h := (starRingEnd ℂ).map_mulVec M v i
  rw [← RingHom.mapMatrix_apply, hm, hv, Pi.smul_apply, smul_eq_mul, _root_.map_mul] at h
  exact h.symm

lemma conjugate_rank {ι : Type} (U V : Submodule ℂ (ι → ℂ))
    (hu : ∀ v ∈ U, star v ∈ V) (hv : ∀ v ∈ V, star v ∈ U) :
    Module.finrank ℂ U = Module.finrank ℂ V := by
  let e : U ≃ₗ[ℝ] V :=
    { toFun := fun x => ⟨star x.val, hu _ x.property⟩
      invFun := fun x => ⟨star x.val, hv _ x.property⟩
      left_inv := by intro x; exact Subtype.ext (star_star x.val)
      right_inv := by intro x; exact Subtype.ext (star_star x.val)
      map_add' := by intro x y; exact Subtype.ext (star_add x.val y.val)
      map_smul' := by
        intro r x
        apply Subtype.ext
        change star (r • x.val) = r • star x.val
        rw [star_smul, star_trivial] }
  have h := e.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ U, ← Module.finrank_mul_finrank ℝ ℂ V,
    Complex.finrank_real_complex] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

lemma momentum_pair (N d : ℕ) (e : ℝ) (q : ℤ) :
    let G := Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)
    let J := Module.End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ)
    Module.finrank ℂ (↥((G ⊓ J) ⊓ momentumSpace N d q)) =
      Module.finrank ℂ (↥((G ⊓ J) ⊓ momentumSpace N d (-q))) := by
  intro G J
  have hrev (k : ℤ) (v : (Fin N → Fin d) → ℂ) (hv : v ∈ (G ⊓ J) ⊓ momentumSpace N d k) :
      star v ∈ (G ⊓ J) ⊓ momentumSpace N d (-k) := by
    have hE := conjugate_eigen _ (real_hamiltonian N d) hv.1.1
    have hJ := conjugate_eigen _ (real_spin N d) hv.1.2
    have hT := conjugate_eigen _ (real_shift N d) hv.2
    rw [Complex.conj_ofReal] at hE hJ
    refine ⟨⟨hE, hJ⟩, ?_⟩
    unfold momentumSpace
    rw [← Complex.exp_conj] at hT
    convert hT using 3
    simp [Complex.conj_I, conj_two]
  apply conjugate_rank _ _ (hrev q)
  simpa only [neg_neg] using hrev (-q)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_heisenberg_odd_ring_first_excited_state.main := by
  intro h1 h2 h3 h4 N d hN ho hd he
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let G := fun e : ℝ => Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)
  let J := Module.End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ)
  let B := fun e : ℝ => Module.finrank ℂ (↥((G e ⊓ J) ⊓ momentumSpace N d q))
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  let D := fun e : ℝ => Module.finrank ℂ (G e)
  have hdis : Disjoint (momentumSpace N d q) (momentumSpace N d (-q)) :=
    opposite_momenta N d hN ho
  have hpair : ∀ e ∈ levels N d, 2 * B e ≤ Module.finrank ℂ (↥(G e ⊓ J)) :=
    fun e _ => paired_rank (G e ⊓ J) _ _ hdis (momentum_pair N d e q)
  have hr : ∀ e ∈ levels N d, 0 < D e ∧ 4 ∣ B e ∧ 2 * B e ≤ D e := by
    intro e hel
    have hne : G e ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hel
    refine ⟨Nat.pos_of_ne_zero (fun hz => hne (Submodule.finrank_eq_zero.mp hz)),
      h1 N d hN ho hd he e hel, ?_⟩
    exact (hpair e hel).trans (Submodule.finrank_mono inf_le_left)
  obtain ⟨g, t, hg, ht, ht8, ht4⟩ := trace_selection (levels N d) C
    (fun k => (A ^ k).trace.re) Q D B hr
    (h2 N d hN ho hd he) (h3 N d hN ho hd he) (h4 N d hN ho hd he)
  have htl : t ∈ levels N d := ht.1.1
  have hwhole : G t ⊓ J = G t := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    have hbound := hpair t htl
    change D t ≤ _
    rw [ht8]
    rw [ht4] at hbound
    exact hbound
  have hplus : Module.finrank ℂ (↥(G t ⊓ momentumSpace N d q)) = 4 := by
    unfold B at ht4
    rw [hwhole] at ht4
    exact ht4
  have hminus : Module.finrank ℂ (↥(G t ⊓ momentumSpace N d (-q))) = 4 := by
    have hm : B t = Module.finrank ℂ (↥((G t ⊓ J) ⊓ momentumSpace N d (-q))) :=
      momentum_pair N d t q
    rw [ht4, hwhole] at hm
    exact hm.symm
  refine ⟨g, t, hg, ht, ht8, ?_, hplus, hminus⟩
  intro v hv
  have hj : v ∈ G t ⊓ J := hwhole.symm ▸ (show v ∈ G t from hv)
  exact Module.End.mem_eigenspace_iff.mp hj.2

end OMA.R_heisenberg_odd_ring_first_excited_state_R1
