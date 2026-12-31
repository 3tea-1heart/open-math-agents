import OMAStatements.S_mo_86224_c2

/-!
Negative answer to question (1) of MathOverflow #86224. The parity + error-bound argument follows
the answer on MathOverflow #86224: `pts n` is always odd by central symmetry `(x, y) ↦ (-x, -y)`,
while `|pts n - n^2| ≤ n / 2` for all sufficiently large `n` forces any eventually matching
polynomial `P` to have the form `X^2 + C c`, which takes consecutive values of opposite parity.
The bound `|pts n - n^2| ≤ n / 2` is proved by elementary octant/quadrant decomposition, the
trapezoid rule on `√(R^2 - x^2)`, and Dirichlet rational approximation of the slope on blocks.
-/

open OMA.S_mo_86224_c2
open Filter Finset MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_86224_c2

/-- Centered sawtooth function `fract t - 1/2`. -/
noncomputable def saw (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1 / 2 := by
  unfold saw
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  rw [abs_le]
  constructor <;> linarith

lemma abs_saw_sub_le (t e η : ℝ) (he : |e| ≤ η) :
    (η ≤ Int.fract t ∧ Int.fract t < 1 - η → |saw (t + e) - saw t| ≤ η) ∧
    |saw (t + e) - saw t| ≤ 1 := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hfl : ⌊t + e⌋ = ⌊t⌋ := by
      rw [Int.floor_eq_iff]
      have hf : t - ⌊t⌋ = Int.fract t := rfl
      have he' := abs_le.mp he
      constructor <;> linarith
    have : saw (t + e) - saw t = e := by
      unfold saw Int.fract
      rw [hfl]; ring
    rw [this]; exact he
  · have h1 := abs_saw_le (t + e)
    have h2 := abs_saw_le t
    calc |saw (t + e) - saw t| ≤ |saw (t + e)| + |saw t| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num

/-- `pts n` is always odd, because `(x, y) ↦ (-x, -y)` is an involution with unique fixed point
`(n, n)`. -/
lemma pts_odd (n : ℕ) : Odd (pts n) := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
      (fun p : ℕ × ℕ => Real.pi * (((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ) ≤ (n : ℝ) ^ 2)
  have hmem0 : (n, n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    push_cast; simp
  let T := S.erase (n, n)
  let inv : ℕ × ℕ → ℕ × ℕ := fun p => (2 * n - p.1, 2 * n - p.2)
  have hT_even : Even T.card := by
    have hinv_mem : ∀ p ∈ T, inv p ∈ T := by
      intro p hp
      simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, inv] at hp ⊢
      obtain ⟨hne, ⟨h1, h2⟩, hineq⟩ := hp
      refine ⟨?_, ⟨by omega, by omega⟩, ?_⟩
      · intro heq
        apply hne
        have := congrArg Prod.fst heq
        have := congrArg Prod.snd heq
        ext <;> dsimp <;> omega
      · have hx : (((2 * n - p.1 : ℕ) : ℤ) - n) = -((p.1 : ℤ) - n) := by omega
        have hy : (((2 * n - p.2 : ℕ) : ℤ) - n) = -((p.2 : ℤ) - n) := by omega
        have hsq : ((((2 * n - p.1 : ℕ) : ℤ) - n) ^ 2 + (((2 * n - p.2 : ℕ) : ℤ) - n) ^ 2 : ℤ) =
            (((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ) := by
          rw [hx, hy]; ring
        have hsqR : ((((2 * n - p.1 : ℕ) : ℝ) - (n : ℝ)) ^ 2 + (((2 * n - p.2 : ℕ) : ℝ) - (n : ℝ)) ^ 2) =
            (((p.1 : ℝ) - (n : ℝ)) ^ 2 + ((p.2 : ℝ) - (n : ℝ)) ^ 2) := by exact_mod_cast hsq
        have hi : Real.pi * (((p.1 : ℝ) - (n : ℝ)) ^ 2 + ((p.2 : ℝ) - (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hineq
        push_cast; rw [hsqR]; exact hi
    have hinv_inv : ∀ p ∈ T, inv (inv p) = p := by
      intro p hp
      simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp
      ext <;> dsimp [inv] <;> omega
    have hinv_ne : ∀ p ∈ T, inv p ≠ p := by
      intro p hp heq
      simp only [T, Finset.mem_erase] at hp
      apply hp.1
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [inv] at h1 h2
      ext <;> dsimp <;> omega
    suffices ∀ U : Finset (ℕ × ℕ), (∀ p ∈ U, inv p ∈ U) → (∀ p ∈ U, inv (inv p) = p) → (∀ p ∈ U, inv p ≠ p) → Even U.card from
      this T hinv_mem hinv_inv hinv_ne
    intro U
    induction hcardU : U.card using Nat.strong_induction_on generalizing U with
    | _ m ih =>
      intro hm hi hne
      by_cases hemp : U = ∅
      · rw [hemp] at hcardU; simp at hcardU; rw [← hcardU]; simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let U' := (U.erase x).erase (inv x)
        have hix : inv x ∈ U.erase x := Finset.mem_erase.mpr ⟨hne x hx, hm x hx⟩
        have hc' : U'.card + 2 = U.card := by
          have h1 : U'.card + 1 = (U.erase x).card := Finset.card_erase_add_one hix
          have h2 : (U.erase x).card + 1 = U.card := Finset.card_erase_add_one hx
          omega
        have hm' : ∀ p ∈ U', inv p ∈ U' := fun p hp => by
          simp only [U', Finset.mem_erase] at hp ⊢
          refine ⟨fun h => hp.2.1 (by have := congrArg inv h; rwa [hi p hp.2.2, hi x hx] at this),
                  fun h => hp.1 (by have := congrArg inv h; rwa [hi p hp.2.2] at this),
                  hm p hp.2.2⟩
        have hi' : ∀ p ∈ U', inv (inv p) = p := fun p hp =>
          hi p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have hne' : ∀ p ∈ U', inv p ≠ p := fun p hp =>
          hne p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        obtain ⟨r, hr⟩ := ih U'.card (by omega) U' rfl hm' hi' hne'
        exact ⟨r + 1, by omega⟩
  obtain ⟨k, hk⟩ := hT_even
  refine ⟨k, ?_⟩
  have hc : S.card = T.card + 1 := (Finset.card_erase_add_one hmem0).symm
  change S.card = 2 * k + 1
  omega

/-- Dirichlet's approximation theorem with coprime numerator and denominator. -/
lemma dirichlet_coprime (α : ℝ) (hαlo : -1 ≤ α) (hαhi : α ≤ 0) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ - (q : ℤ) ≤ p ∧ p ≤ 0 ∧
      Nat.Coprime p.natAbs q ∧ |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  let bucket : Fin (Q + 1) → Fin Q := fun i =>
    ⟨Nat.floor (Int.fract ((i.val : ℝ) * α) * Q), by
      exact (Nat.floor_lt (by positivity)).mpr (by
        have := Int.fract_lt_one ((i.val : ℝ) * α)
        nlinarith)⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hbij.symm (by omega)
  let q₀ : ℕ := j.val - i.val
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by omega
  let p₀ : ℤ := ⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋
  have hdiff : |(q₀ : ℝ) * α - (p₀ : ℝ)| < 1 / (Q : ℝ) := by
    have hfl : (bucket i).val = (bucket j).val := congrArg Fin.val hbij
    have h1 := Nat.floor_le (show 0 ≤ Int.fract ((i.val : ℝ) * α) * Q by positivity)
    have h2 := Nat.lt_floor_add_one (Int.fract ((i.val : ℝ) * α) * Q)
    have h3 := Nat.floor_le (show 0 ≤ Int.fract ((j.val : ℝ) * α) * Q by positivity)
    have h4 := Nat.lt_floor_add_one (Int.fract ((j.val : ℝ) * α) * Q)
    have heq : (q₀ : ℝ) * α - (p₀ : ℝ) =
        Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
      have hqj : (q₀ : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
        exact_mod_cast (Nat.cast_sub hlt.le : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ))
      unfold Int.fract; push_cast [p₀]; rw [hqj]; ring
    rw [heq, abs_lt]
    have hb : ((bucket i).val : ℝ) = ((bucket j).val : ℝ) := by exact_mod_cast hfl
    have hi1 : ((bucket i).val : ℝ) ≤ Int.fract ((i.val : ℝ) * α) * Q := h1
    have hi2 : Int.fract ((i.val : ℝ) * α) * Q < ((bucket i).val : ℝ) + 1 := h2
    have hj1 : ((bucket j).val : ℝ) ≤ Int.fract ((j.val : ℝ) * α) * Q := h3
    have hj2 : Int.fract ((j.val : ℝ) * α) * Q < ((bucket j).val : ℝ) + 1 := h4
    constructor
    · have h1' : -1 < (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) * Q := by linarith
      rw [neg_lt, lt_div_iff₀ hQpos]
      linarith
    · have : (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) * Q < 1 := by linarith
      exact (lt_div_iff₀ hQpos).mpr (by linarith)
  have happrox0 : |α - (p₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) * (Q : ℝ)) := by
    have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast hq₀_pos
    have : α - (p₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (p₀ : ℝ)) / (q₀ : ℝ) := by field_simp
    rw [this, abs_div, abs_of_pos hq₀R, div_le_div_iff₀ hq₀R (by positivity)]
    have h' := (lt_div_iff₀ hQpos).mp hdiff
    nlinarith
  have hp₀_range : -(q₀ : ℤ) ≤ p₀ ∧ p₀ ≤ 0 := by
    have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast hq₀_pos
    have he := abs_lt.mp hdiff
    have hQinv : (1 : ℝ) / Q ≤ 1 := by rw [div_le_one hQpos]; exact_mod_cast hQ
    have hlow : -(q₀ : ℝ) - 1 < (p₀ : ℝ) := by nlinarith
    have hhi : (p₀ : ℝ) < 1 := by nlinarith
    constructor
    · have : -(q₀ : ℤ) - 1 < p₀ := by exact_mod_cast hlow
      omega
    · have : p₀ < 1 := by exact_mod_cast hhi
      omega
  let g : ℕ := Nat.gcd p₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgp : (g : ℤ) ∣ p₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgq : g ∣ q₀ := Nat.gcd_dvd_right _ _
  let p : ℤ := p₀ / (g : ℤ)
  let q : ℕ := q₀ / g
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hgq) hg_pos
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hpeq : (g : ℤ) * p = p₀ := Int.mul_ediv_cancel' hgp
  have hqeq : g * q = q₀ := Nat.mul_div_cancel' hgq
  have hrat : (p : ℝ) / (q : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (p₀ : ℝ) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hpeq.symm
    have h2 : (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hqeq.symm
    rw [h1, h2]; field_simp
  refine ⟨p, q, hq_pos, hq_le, ?_, ?_, ?_, ?_⟩
  · have : (g : ℤ) * (-(q : ℤ)) ≤ (g : ℤ) * p := by
      have h1 : (g : ℤ) * (-(q : ℤ)) = -(q₀ : ℤ) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hqeq
        push_cast at this; linarith
      linarith
    exact le_of_mul_le_mul_left this (by exact_mod_cast hg_pos)
  · have : (g : ℤ) * p ≤ (g : ℤ) * 0 := by linarith
    exact le_of_mul_le_mul_left this (by exact_mod_cast hg_pos)
  · have hnat : p.natAbs = p₀.natAbs / g := by
      have h1 : g * p.natAbs = p₀.natAbs := by
        have := congrArg Int.natAbs hpeq
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
    rw [hnat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  · rw [hrat]
    refine happrox0.trans ?_
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have hqle : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Nat.div_le_self q₀ g)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Sum of `saw` over one complete residue period of a coprime fraction `p/q`. -/
lemma abs_sum_saw_period (β : ℝ) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (e : ℕ → ℝ) (η : ℝ) (hη : 0 ≤ η) (he : ∀ r < q, |e r| ≤ η) :
    |∑ r ∈ Finset.range q, saw (β + (p : ℝ) / (q : ℝ) * (r : ℝ) + e r)| ≤
      3 * (q : ℝ) * η + 5 / 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  -- Step 1: exact unperturbed sum lies in [-1/2, 1/2]
  let σfn : Fin q → Fin q := fun r => ⟨((p * (r.val : ℤ)) % (q : ℤ)).toNat, by
    have h1 : 0 ≤ (p * (r.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : (p * (r.val : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩
  have hperm : Function.Bijective σfn := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    -- Map via ZMod q
    let f : Fin q → ZMod q := fun r => (p : ZMod q) * (r.val : ZMod q)
    have hunit : IsUnit (p : ZMod q) := by
      have hcop' : IsCoprime p (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
      exact (ZMod.isUnit_iff_coprime p.natAbs q).mpr hcop |> fun _ => by
        obtain ⟨u, v, huv⟩ := hcop'
        refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod q), ?_⟩
        have := congrArg (fun x : ℤ => (x : ZMod q)) huv
        simpa [ZMod.natCast_self, mul_comm] using this
    intro a b hab
    have hmod_a : 0 ≤ (p * (a.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_b : 0 ≤ (p * (b.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have hmeq : (p * (a.val : ℤ)) % (q : ℤ) = (p * (b.val : ℤ)) % (q : ℤ) := by
      have := congrArg Fin.val hab; dsimp [σfn] at this; omega
    have hzeq : (p : ZMod q) * (a.val : ZMod q) = (p : ZMod q) * (b.val : ZMod q) := by
      have : ((p * (a.val : ℤ) : ℤ) : ZMod q) = ((p * (b.val : ℤ) : ℤ) : ZMod q) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        have : (p * (b.val : ℤ) - p * (a.val : ℤ)) % (q : ℤ) = 0 := by
          rw [Int.sub_emod, hmeq, sub_self, Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero this
      simpa using this
    have : (a.val : ZMod q) = (b.val : ZMod q) := hunit.mul_left_cancel hzeq
    have hdvd : (q : ℤ) ∣ (b.val : ℤ) - (a.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa using this
    have hlt1 : a.val < q := a.isLt
    have hlt2 : b.val < q := b.isLt
    have : (a.val : ℤ) = (b.val : ℤ) := by
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    exact Fin.ext (by omega)
  let σ : Fin q ≃ Fin q := Equiv.ofBijective σfn hperm
  -- Express fract(β + p*r/q) via fract(q*β)
  let m : ℤ := ⌊(q : ℝ) * β⌋
  let u : ℝ := Int.fract ((q : ℝ) * β)
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu1 : u < 1 := Int.fract_lt_one _
  let κ : Fin q → Fin q := fun k =>
    ⟨((m + (k.val : ℤ)) % (q : ℤ)).toNat, by
      have h1 : 0 ≤ (m + (k.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (m + (k.val : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hκ_bij : Function.Bijective κ := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b hab
    have h1 : 0 ≤ (m + (a.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ (m + (b.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have heq : (m + (a.val : ℤ)) % (q : ℤ) = (m + (b.val : ℤ)) % (q : ℤ) := by
      have := congrArg Fin.val hab; dsimp [κ] at this; omega
    have hdvd : (q : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) := by
      have : (m + (a.val : ℤ) - (m + (b.val : ℤ))) % (q : ℤ) = 0 := by
        rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
      convert Int.dvd_of_emod_eq_zero this using 1; ring
    have ha := a.isLt; have hb := b.isLt
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact Fin.ext (by omega)
  let τ : Fin q ≃ Fin q := (σ.trans (Equiv.ofBijective κ hκ_bij))
  have hfract_eq : ∀ r : Fin q,
      Int.fract (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)) = ((τ r).val + u) / (q : ℝ) := by
    intro r
    have hqZ : (q : ℤ) ≠ 0 := by omega
    have hmod1 : (σ r).val = ((p * (r.val : ℤ)) % (q : ℤ)).toNat := rfl
    have hmod2 : (τ r).val = ((m + ((σ r).val : ℤ)) % (q : ℤ)).toNat := rfl
    have hsum_mod : (m + p * (r.val : ℤ)) % (q : ℤ) = ((τ r).val : ℤ) := by
      have h1 : 0 ≤ (p * (r.val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ
      have h2 : ((σ r).val : ℤ) = (p * (r.val : ℤ)) % (q : ℤ) := by omega
      have h3 : 0 ≤ (m + ((σ r).val : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ
      have h4 : ((τ r).val : ℤ) = (m + ((σ r).val : ℤ)) % (q : ℤ) := by omega
      rw [h4, h2, Int.add_emod_emod]
    let d : ℤ := (m + p * (r.val : ℤ)) / (q : ℤ)
    have hdiv : (m + p * (r.val : ℤ)) = (q : ℤ) * d + ((τ r).val : ℤ) := by
      rw [← hsum_mod]; exact (Int.mul_ediv_add_emod _ _).symm
    have heq_t : β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) = (d : ℝ) + ((τ r).val + u) / (q : ℝ) := by
      have hm_u : (q : ℝ) * β = (m : ℝ) + u := by
        unfold u Int.fract; ring
      have hdR : (m : ℝ) + (p : ℝ) * (r.val : ℝ) = (q : ℝ) * (d : ℝ) + ((τ r).val : ℝ) := by
        exact_mod_cast hdiv
      field_simp
      linarith
    rw [heq_t, add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr]
    constructor
    · positivity
    · rw [div_lt_one hqpos]
      have : ((τ r).val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (τ r).isLt
      linarith
  have hsum_unp : |∑ r : Fin q, saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))| ≤ 1 / 2 := by
    have : ∑ r : Fin q, saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)) =
        ∑ r : Fin q, (((τ r).val + u) / (q : ℝ) - 1 / 2) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold saw; rw [hfract_eq]
    rw [this, Equiv.sum_comp τ (fun s : Fin q => ((s.val : ℝ) + u) / (q : ℝ) - 1 / 2)]
    have hfin : ∑ s : Fin q, (((s.val : ℝ) + u) / (q : ℝ) - 1 / 2) = u - 1 / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htri : ∑ s : Fin q, (s.val : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
        have := Finset.sum_range_id q
        have h1 : ∑ s : Fin q, (s.val : ℝ) = ∑ k ∈ Finset.range q, (k : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ))]
        rw [h1]
        have hid : ∑ k ∈ Finset.range q, k = q * (q - 1) / 2 := Finset.sum_range_id q
        have hmul : 2 * ∑ k ∈ Finset.range q, k = q * (q - 1) := by
          rw [hid, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
        have hmulR : 2 * ∑ k ∈ Finset.range q, (k : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
          have : ((2 * ∑ k ∈ Finset.range q, k : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
          rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hq] at this
          simpa using this
        linarith
      rw [htri]; field_simp; ring
    rw [hfin, abs_le]; constructor <;> linarith
  -- Step 2: perturbation bound
  have hpert : |∑ r : Fin q,
      (saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
       saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)))| ≤ 3 * (q : ℝ) * η + 2 := by
    let bad : Fin q → Prop := fun r =>
      ¬ (η ≤ Int.fract (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)) ∧
         Int.fract (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)) < 1 - η)
    classical
    calc |∑ r : Fin q,
            (saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
             saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)))|
        ≤ ∑ r : Fin q,
            |saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
             saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin q, (η + if bad r then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hb := abs_saw_sub_le (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)) (e r.val) η
              (he r.val r.isLt)
            by_cases hr : bad r
            · simp only [hr, if_true]; linarith [hb.2]
            · simp only [hr, if_false, add_zero]
              exact hb.1 (not_not.mp hr)
      _ = (q : ℝ) * η + ((Finset.univ.filter bad).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_boole]
      _ ≤ 3 * (q : ℝ) * η + 2 := by
            have hcard_bad : ((Finset.univ.filter bad).card : ℝ) ≤ 2 * (q : ℝ) * η + 2 := by
              let B : Finset (Fin q) := Finset.univ.filter (fun s : Fin q =>
                (s.val : ℝ) < (q : ℝ) * η ∨ (q : ℝ) * (1 - η) - 1 < (s.val : ℝ))
              have hsub : (Finset.univ.filter bad).card ≤ B.card := by
                refine Finset.card_le_card_of_injOn τ ?_ (fun _ _ _ _ h => τ.injective h)
                intro r hr
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, bad, hfract_eq] at hr
                simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                by_contra hno
                simp only [not_or, not_lt] at hno
                apply hr
                constructor
                · rw [le_div_iff₀ hqpos]; linarith [hno.1]
                · rw [div_lt_iff₀ hqpos]; linarith [hno.2]
              have hB1 : (Finset.univ.filter (fun s : Fin q => (s.val : ℝ) < (q : ℝ) * η)).card ≤
                  ⌊(q : ℝ) * η⌋₊ + 1 := by
                calc (Finset.univ.filter (fun s : Fin q => (s.val : ℝ) < (q : ℝ) * η)).card
                    ≤ (Finset.range (⌊(q : ℝ) * η⌋₊ + 1)).card := by
                        refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
                        intro s hs; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                        have : s.val ≤ ⌊(q : ℝ) * η⌋₊ := Nat.le_floor hs.le
                        simp only [Finset.mem_coe, Finset.mem_range]; omega
                  _ = ⌊(q : ℝ) * η⌋₊ + 1 := Finset.card_range _
              -- Better: map s -> q - 1 - s.val for upper tail
              have hB2 : (Finset.univ.filter (fun s : Fin q => (q : ℝ) * (1 - η) - 1 < (s.val : ℝ))).card ≤
                  ⌊(q : ℝ) * η⌋₊ + 1 := by
                calc (Finset.univ.filter (fun s : Fin q => (q : ℝ) * (1 - η) - 1 < (s.val : ℝ))).card
                    ≤ (Finset.range (⌊(q : ℝ) * η⌋₊ + 1)).card := by
                        refine Finset.card_le_card_of_injOn (fun s => q - 1 - s.val) ?_ ?_
                        · intro s hs
                          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                          have hlt : ((q - 1 - s.val : ℕ) : ℝ) < (q : ℝ) * η := by
                            have hcast : ((q - 1 - s.val : ℕ) : ℝ) = (q : ℝ) - 1 - (s.val : ℝ) := by
                              have h1 : s.val ≤ q - 1 := Nat.le_sub_one_of_lt s.isLt
                              rw [Nat.cast_sub h1, Nat.cast_sub hq]; push_cast; ring
                            linarith
                          have hfl : q - 1 - s.val ≤ ⌊(q : ℝ) * η⌋₊ := Nat.le_floor hlt.le
                          simp only [Finset.mem_coe, Finset.mem_range]; omega
                        · intro a _ b _ hab
                          have ha' := a.isLt; have hb' := b.isLt
                          dsimp at hab; exact Fin.ext (by omega)
                  _ = ⌊(q : ℝ) * η⌋₊ + 1 := Finset.card_range _
              have hBu : B.card ≤ (Finset.univ.filter (fun s : Fin q => (s.val : ℝ) < (q : ℝ) * η)).card +
                  (Finset.univ.filter (fun s : Fin q => (q : ℝ) * (1 - η) - 1 < (s.val : ℝ))).card := by
                have heq : B = (Finset.univ.filter (fun s : Fin q => (s.val : ℝ) < (q : ℝ) * η)) ∪
                    (Finset.univ.filter (fun s : Fin q => (q : ℝ) * (1 - η) - 1 < (s.val : ℝ))) := by
                  ext s; simp [B]
                rw [heq]; exact Finset.card_union_le _ _
              have htot : (Finset.univ.filter bad).card ≤ 2 * ⌊(q : ℝ) * η⌋₊ + 2 := by omega
              have hfl : (⌊(q : ℝ) * η⌋₊ : ℝ) ≤ (q : ℝ) * η := Nat.floor_le (by positivity)
              have htotR : ((Finset.univ.filter bad).card : ℝ) ≤ 2 * (⌊(q : ℝ) * η⌋₊ : ℝ) + 2 := by
                exact_mod_cast htot
              linarith
            linarith
  have hrew : ∑ r ∈ Finset.range q, saw (β + (p : ℝ) / (q : ℝ) * (r : ℝ) + e r) =
      (∑ r : Fin q, saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))) +
      (∑ r : Fin q, (saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
                     saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => saw (β + (p : ℝ) / (q : ℝ) * (r : ℝ) + e r)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrew]
  calc |(∑ r : Fin q, saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))) +
          (∑ r : Fin q, (saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
                         saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))))|
      ≤ |∑ r : Fin q, saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ))| +
        |∑ r : Fin q, (saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ) + e r.val) -
                       saw (β + (p : ℝ) / (q : ℝ) * (r.val : ℝ)))| := abs_add_le _ _
    _ ≤ 1 / 2 + (3 * (q : ℝ) * η + 2) := add_le_add hsum_unp hpert
    _ = 3 * (q : ℝ) * η + 5 / 2 := by ring

/-- Derivative of `x ↦ √(R^2 - x^2)` on `|x| < R`. -/
lemma hasDerivAt_circ (R x : ℝ) (h : x ^ 2 < R ^ 2) :
    HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 - t ^ 2))
      (-x / Real.sqrt (R ^ 2 - x ^ 2)) x := by
  have hpos : 0 < R ^ 2 - x ^ 2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2) (-(2 * x)) x := by
    refine ((hasDerivAt_const x (R ^ 2)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    ring
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  field_simp

/-- Derivative of `x ↦ -x / √(R^2 - x^2)` on `|x| < R`. -/
lemma hasDerivAt_circ_deriv (R x : ℝ) (h : x ^ 2 < R ^ 2) :
    HasDerivAt (fun t : ℝ => -t / Real.sqrt (R ^ 2 - t ^ 2))
      (-(R ^ 2) / (Real.sqrt (R ^ 2 - x ^ 2)) ^ 3) x := by
  have hpos : 0 < R ^ 2 - x ^ 2 := by linarith
  have hsq : Real.sqrt (R ^ 2 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have h2 := hasDerivAt_circ R x h
  refine (h1.div h2 hsq).congr_deriv ?_
  have hsq2 : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
  rw [div_eq_div_iff (pow_ne_zero 2 hsq) (pow_ne_zero 3 hsq)]
  calc (-1 * Real.sqrt (R ^ 2 - x ^ 2) - -x * (-x / Real.sqrt (R ^ 2 - x ^ 2))) * Real.sqrt (R ^ 2 - x ^ 2) ^ 3
      = (-(Real.sqrt (R ^ 2 - x ^ 2) ^ 2) - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) ^ 2 := by field_simp
    _ = -(R ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) ^ 2 := by rw [hsq2]; ring

/-- Lower and upper bounds on `-f''(t)` for `0 ≤ t ≤ 0.8 * R`. -/
lemma circ_deriv2_bounds (R t : ℝ) (hR : 0 < R) (ht0 : 0 ≤ t) (ht1 : t ≤ 4 / 5 * R) :
    t ^ 2 < R ^ 2 ∧
    1 / R ≤ R ^ 2 / (Real.sqrt (R ^ 2 - t ^ 2)) ^ 3 ∧
    R ^ 2 / (Real.sqrt (R ^ 2 - t ^ 2)) ^ 3 ≤ 5 / R := by
  have htsq : t ^ 2 ≤ (16 / 25) * R ^ 2 := by nlinarith
  have hpos : 0 < R ^ 2 - t ^ 2 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hle : Real.sqrt (R ^ 2 - t ^ 2) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨hR.le, by nlinarith⟩
    have hpow : (Real.sqrt (R ^ 2 - t ^ 2)) ^ 3 ≤ R ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith
  · have hge : (3 / 5) * R ≤ Real.sqrt (R ^ 2 - t ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hpow : (27 / 125) * R ^ 3 ≤ (Real.sqrt (R ^ 2 - t ^ 2)) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hge 3
      linarith
    rw [div_le_div_iff₀ (by positivity) hR]
    nlinarith

/-- Quadrature / trapezoid error for `f(t) = √(R^2 - t^2)` on `[0, M]` with `M ≤ 4/5 * R`. -/
lemma circ_trapezoid_bound (R : ℝ) (M : ℕ) (hR : 0 < R) (hM : (M : ℝ) ≤ 4 / 5 * R) :
    |((∑ x ∈ Finset.range M, Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)) +
      (R - Real.sqrt (R ^ 2 - (M : ℝ) ^ 2)) / 2) -
      ∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt (R ^ 2 - t ^ 2)| ≤ 1 := by
  let f : ℝ → ℝ := fun t => Real.sqrt (R ^ 2 - t ^ 2)
  let df : ℝ → ℝ := fun t => -t / Real.sqrt (R ^ 2 - t ^ 2)
  have hstep : ∀ k : ℕ, k < M →
      0 ≤ (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) - (f k + f (k + 1)) / 2 ∧
      (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) - (f k + f (k + 1)) / 2 ≤ (df k - df (k + 1)) / 2 := by
    intro k hk
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 4 / 5 * R :=
      (Nat.cast_le.mpr (by omega : k + 1 ≤ M)).trans hM
    have hdom : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), t ^ 2 < R ^ 2 := fun t ht => by
      have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
      have ht1 : t ≤ 4 / 5 * R := ht.2.trans hk1_le
      nlinarith
    have hdf_anti : AntitoneOn df (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t ht
        exact (hasDerivAt_circ_deriv R t (hdom t ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hasDerivAt_circ_deriv R t (hdom t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_circ_deriv R t (hdom t (interior_subset ht))).deriv]
        have hpos : 0 < Real.sqrt (R ^ 2 - t ^ 2) := Real.sqrt_pos.mpr (by linarith [hdom t (interior_subset ht)])
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    -- Lower bound: f(t) ≥ f(k) + (f(k+1) - f(k)) * (t - k) by concavity (antitone df)
    have hlow_pt : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        f k + (f (k + 1) - f k) * (t - k) ≤ f t := by
      intro t ht
      by_cases htk : t = k
      · simp [htk]
      by_cases htk1 : t = (k + 1 : ℕ)
      · simp [htk1]
      have h1 : (k : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm htk)
      have h2 : t < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htk1
      obtain ⟨c1, hc1, hmv1⟩ := exists_hasDerivAt_eq_slope f df h1
        (fun s hs => (hasDerivAt_circ R s (hdom s ⟨hs.1, hs.2.trans ht.2⟩)).continuousAt.continuousWithinAt)
        (fun s hs => hasDerivAt_circ R s (hdom s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
      obtain ⟨c2, hc2, hmv2⟩ := exists_hasDerivAt_eq_slope f df h2
        (fun s hs => (hasDerivAt_circ R s (hdom s ⟨ht.1.trans hs.1, hs.2⟩)).continuousAt.continuousWithinAt)
        (fun s hs => hasDerivAt_circ R s (hdom s ⟨ht.1.trans hs.1.le, hs.2.le⟩))
      have hslope : df c2 ≤ df c1 :=
        hdf_anti ⟨hc1.1.le, hc1.2.le.trans ht.2⟩ ⟨ht.1.trans hc2.1.le, hc2.2.le⟩ (by linarith [hc1.2, hc2.1])
      rw [hmv1, hmv2, div_le_div_iff₀ (by linarith) (by linarith)] at hslope
      have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      have hdiff : f t - (f k + (f (k + 1) - f k) * (t - k)) = (f t - f k) * (((k + 1 : ℕ) : ℝ) - t) - (f ((k + 1 : ℕ) : ℝ) - f t) * (t - k) := by push_cast; ring
      linarith
    -- Upper bound: f(t) ≤ f(k) + df(k) * (t - k) AND f(t) ≤ f(k+1) + df(k+1) * (t - (k+1))
    have hhi_pt : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        f t ≤ min (f k + df k * (t - k)) (f (k + 1) + df (k + 1) * (t - (k + 1))) := by
      intro t ht
      refine le_min ?_ ?_
      · by_cases htk : t = k
        · simp [htk]
        have h1 : (k : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm htk)
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f df h1
          (fun s hs => (hasDerivAt_circ R s (hdom s ⟨hs.1, hs.2.trans ht.2⟩)).continuousAt.continuousWithinAt)
          (fun s hs => hasDerivAt_circ R s (hdom s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
        have hle := hdf_anti ⟨le_rfl, by push_cast; linarith⟩ ⟨hc.1.le, hc.2.le.trans ht.2⟩ hc.1.le
        rw [hmv, div_le_iff₀ (by linarith)] at hle
        linarith
      · by_cases htk1 : t = (k + 1 : ℕ)
        · simp [htk1]
        have h2 : t < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htk1
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f df h2
          (fun s hs => (hasDerivAt_circ R s (hdom s ⟨ht.1.trans hs.1, hs.2⟩)).continuousAt.continuousWithinAt)
          (fun s hs => hasDerivAt_circ R s (hdom s ⟨ht.1.trans hs.1.le, hs.2.le⟩))
        have hle := hdf_anti ⟨ht.1.trans hc.1.le, hc.2.le⟩ ⟨by push_cast; linarith, le_rfl⟩ hc.2.le
        rw [hmv, le_div_iff₀ (by linarith)] at hle
        push_cast at hle; linarith
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      fun t ht => (hasDerivAt_circ R t (hdom t ht)).continuousAt.continuousWithinAt
    have hle_ab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    constructor
    · have hint_low : IntervalIntegrable (fun t => f k + (f (k + 1) - f k) * (t - k)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hint_f : IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        hcont.intervalIntegrable_of_Icc hle_ab
      have hle_int := intervalIntegral.integral_mono_on hle_ab hint_low hint_f hlow_pt
      have heval : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (f k + (f (k + 1) - f k) * (t - k)) =
          (f k + f (k + 1)) / 2 := by
        have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivAt (fun s : ℝ => f k * (s - k) + (f (k + 1) - f k) * (s - k) ^ 2 / 2)
              (f k + (f (k + 1) - f k) * (t - k)) t := fun t _ => by
          have hA : HasDerivAt (fun s : ℝ => f k * (s - k)) (f k) t := by
            simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (f k)
          have hB : HasDerivAt (fun s : ℝ => (f (k + 1) - f k) * (s - k) ^ 2 / 2)
              ((f (k + 1) - f k) * (t - k)) t := by
            have hp : HasDerivAt (fun s : ℝ => (s - (k : ℝ)) ^ 2) (2 * (t - (k : ℝ))) t := by
              refine ((hasDerivAt_pow 2 (t - (k : ℝ))).comp t ((hasDerivAt_id t).sub_const (k : ℝ))).congr_deriv ?_; norm_num
            exact ((hp.const_mul (f (k + 1) - f k)).div_const 2).congr_deriv (by ring)
          exact hA.add hB
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_low]
        push_cast; ring
      linarith
    · -- Integrate piecewise tangent: [k, k+1/2] uses df k, [k+1/2, k+1] uses df (k+1)
      let mid : ℝ := (k : ℝ) + 1 / 2
      have h1_le : (k : ℝ) ≤ mid := by dsimp only [mid]; linarith
      have h2_le : mid ≤ ((k + 1 : ℕ) : ℝ) := by dsimp only [mid]; push_cast; linarith
      have hint_f1 : IntervalIntegrable f volume (k : ℝ) mid :=
        (hcont.mono (Set.Icc_subset_Icc_right h2_le)).intervalIntegrable_of_Icc h1_le
      have hint_f2 : IntervalIntegrable f volume mid ((k + 1 : ℕ) : ℝ) :=
        (hcont.mono (Set.Icc_subset_Icc_left h1_le)).intervalIntegrable_of_Icc h2_le
      have hint_t1 : IntervalIntegrable (fun t => f k + df k * (t - k)) volume (k : ℝ) mid :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hint_t2 : IntervalIntegrable (fun t => f (k + 1) + df (k + 1) * (t - (k + 1))) volume mid ((k + 1 : ℕ) : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_f1 hint_f2).symm
      have hi1 := intervalIntegral.integral_mono_on h1_le hint_f1 hint_t1
        (fun t ht => (hhi_pt t ⟨ht.1, ht.2.trans h2_le⟩).trans (min_le_left _ _))
      have hi2 := intervalIntegral.integral_mono_on h2_le hint_f2 hint_t2
        (fun t ht => (hhi_pt t ⟨h1_le.trans ht.1, ht.2⟩).trans (min_le_right _ _))
      have he1 : ∫ t in (k : ℝ)..mid, (f k + df k * (t - k)) = f k / 2 + df k / 8 := by
        have hd : ∀ t ∈ Set.uIcc (k : ℝ) mid,
            HasDerivAt (fun s : ℝ => f k * (s - k) + df k * (s - k) ^ 2 / 2)
              (f k + df k * (t - k)) t := fun t _ => by
          have hA : HasDerivAt (fun s : ℝ => f k * (s - k)) (f k) t := by
            simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (f k)
          have hB : HasDerivAt (fun s : ℝ => df k * (s - k) ^ 2 / 2) (df k * (t - k)) t := by
            have hp : HasDerivAt (fun s : ℝ => (s - (k : ℝ)) ^ 2) (2 * (t - (k : ℝ))) t := by
              refine ((hasDerivAt_pow 2 (t - (k : ℝ))).comp t ((hasDerivAt_id t).sub_const (k : ℝ))).congr_deriv ?_; norm_num
            exact ((hp.const_mul (df k)).div_const 2).congr_deriv (by ring)
          exact hA.add hB
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t1]
        dsimp [mid]; ring
      have he2 : ∫ t in mid..((k + 1 : ℕ) : ℝ), (f (k + 1) + df (k + 1) * (t - (k + 1))) =
          f (k + 1) / 2 - df (k + 1) / 8 := by
        have hd : ∀ t ∈ Set.uIcc mid ((k + 1 : ℕ) : ℝ),
            HasDerivAt (fun s : ℝ => f (k + 1) * (s - (k + 1)) + df (k + 1) * (s - (k + 1)) ^ 2 / 2)
              (f (k + 1) + df (k + 1) * (t - (k + 1))) t := fun t _ => by
          have hA : HasDerivAt (fun s : ℝ => f (k + 1) * (s - (k + 1))) (f (k + 1)) t := by
            simpa using ((hasDerivAt_id t).sub_const ((k + 1 : ℕ) : ℝ)).const_mul (f (k + 1))
          have hB : HasDerivAt (fun s : ℝ => df (k + 1) * (s - (k + 1)) ^ 2 / 2)
              (df (k + 1) * (t - (k + 1))) t := by
            have hp : HasDerivAt (fun s : ℝ => (s - ((k : ℝ) + 1)) ^ 2) (2 * (t - ((k : ℝ) + 1))) t := by
              refine ((hasDerivAt_pow 2 (t - ((k : ℝ) + 1))).comp t ((hasDerivAt_id t).sub_const ((k : ℝ) + 1))).congr_deriv ?_; norm_num
            exact ((hp.const_mul (df (k + 1))).div_const 2).congr_deriv (by ring)
          exact hA.add hB
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t2]
        dsimp [mid]; push_cast; ring
      have hdiff_nn : 0 ≤ df k - df (k + 1) := by
        have hanti := hdf_anti ⟨le_rfl, hle_ab⟩ ⟨hle_ab, le_rfl⟩ hle_ab
        push_cast at hanti; linarith
      linarith
  have hsum_int : ∫ t in (0 : ℝ)..(M : ℝ), f t =
      ∑ k ∈ Finset.range M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
      (f := f) (μ := volume) (n := M) fun k hk => by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 4 / 5 * R :=
          (Nat.cast_le.mpr (by omega : k + 1 ≤ M)).trans hM
        refine ContinuousOn.intervalIntegrable_of_Icc (by push_cast; linarith) fun t ht => ?_
        have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
        have ht1 : t ≤ 4 / 5 * R := ht.2.trans hk1_le
        exact (hasDerivAt_circ R t (by nlinarith)).continuousAt.continuousWithinAt
    simpa using this.symm
  have htrap_sum_all : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f k + f (k + 1)) / 2 =
      (∑ x ∈ Finset.range m, f (x + 1 : ℕ)) + (f 0 - f m) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
  have htrap_sum := htrap_sum_all M
  have hdiff_lo : 0 ≤ (∫ t in (0 : ℝ)..(M : ℝ), f t) -
      ((∑ x ∈ Finset.range M, f (x + 1 : ℕ)) + (f 0 - f M) / 2) := by
    rw [hsum_int, ← htrap_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k hk => (hstep k (Finset.mem_range.mp hk)).1
  have hdiff_hi : (∫ t in (0 : ℝ)..(M : ℝ), f t) -
      ((∑ x ∈ Finset.range M, f (x + 1 : ℕ)) + (f 0 - f M) / 2) ≤ (df 0 - df M) / 2 := by
    rw [hsum_int, ← htrap_sum, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range M, ((∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) - (f k + f (k + 1)) / 2)
        ≤ ∑ k ∈ Finset.range M, (df k - df (k + 1)) / 2 :=
            Finset.sum_le_sum fun k hk => (hstep k (Finset.mem_range.mp hk)).2
      _ = (df 0 - df M) / 2 := by
            have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (df k - df (k + 1)) / 2 = (df 0 - df m) / 2 := by
              intro m; induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, ih]; push_cast; ring
            exact htel M
  have hf0 : f 0 = R := by simp [f, Real.sqrt_sq hR.le]
  have hdf0 : df 0 = 0 := by simp [df]
  have hdfM : -2 ≤ df M := by
    dsimp only [df]
    have hge : (3 / 5) * R ≤ Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) :=
      Real.le_sqrt_of_sq_le (by
        have hMsq : (M : ℝ) ^ 2 ≤ (4 / 5 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2
        linarith only [hMsq])
    have hpos : 0 < Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) := by linarith
    rw [le_div_iff₀ hpos]
    linarith
  rw [show f 0 = R from hf0] at hdiff_lo hdiff_hi
  rw [abs_le]
  constructor <;> linarith


/-- Exact area comparison: `|8 * ∫_0^M √(R^2 - t^2) dt - 4 * M^2 - n^2| ≤ 32`
for `R = n / √π`, `M = ⌊R / √2⌋₊`. -/
lemma circ_area_bound (n : ℕ) (hn : 1 ≤ n) :
    let R : ℝ := (n : ℝ) / Real.sqrt Real.pi
    let M : ℕ := ⌊R / Real.sqrt 2⌋₊
    |(8 * ∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt (R ^ 2 - t ^ 2)) - 4 * (M : ℝ) ^ 2 - (n : ℝ) ^ 2| ≤ 32 := by
  intro R M
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : 0 < R := by positivity
  have hRsq : R ^ 2 * Real.pi = (n : ℝ) ^ 2 := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hpi.le]; field_simp
  let s2 : ℝ := Real.sqrt 2
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let c : ℝ := R / s2
  have hc_pos : 0 < c := by positivity
  have hM_le : (M : ℝ) ≤ c := Nat.floor_le (by positivity)
  have hc_lt : c < (M : ℝ) + 1 := Nat.lt_floor_add_one c
  let G : ℝ → ℝ := fun t => (t * Real.sqrt (R ^ 2 - t ^ 2) + R ^ 2 * Real.arcsin (t / R)) / 2
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) c, HasDerivAt G (Real.sqrt (R ^ 2 - t ^ 2)) t := by
    intro t ht
    have htsq : t ^ 2 ≤ R ^ 2 / 2 := by
      have : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have hc2 : c ^ 2 = R ^ 2 / 2 := by dsimp [c]; rw [div_pow, hs2_sq]
      linarith
    have hpos : 0 < R ^ 2 - t ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (R ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun x : ℝ => x * Real.sqrt (R ^ 2 - x ^ 2))
        (1 * Real.sqrt (R ^ 2 - t ^ 2) + t * (-t / Real.sqrt (R ^ 2 - t ^ 2))) t :=
      (hasDerivAt_id t).mul (hasDerivAt_circ R t (by linarith))
    have hlt1 : t / R < 1 := by
      rw [div_lt_one hR]
      have : c < R := by
        dsimp [c]; rw [div_lt_iff₀ hs2]
        have : 1 < s2 := by dsimp [s2]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        nlinarith
      linarith [ht.2]
    have hgt1 : -1 < t / R := by
      have : 0 ≤ t / R := div_nonneg ht.1 hR.le
      linarith
    have h2 : HasDerivAt (fun x : ℝ => R ^ 2 * Real.arcsin (x / R))
        (R ^ 2 * ((Real.sqrt (1 - (t / R) ^ 2))⁻¹ * (1 / R))) t := by
      have ha : HasDerivAt (fun x : ℝ => x / R) (1 / R) t := (hasDerivAt_id t).div_const R
      have hb : HasDerivAt Real.arcsin (Real.sqrt (1 - (t / R) ^ 2))⁻¹ (t / R) :=
        (Real.hasDerivAt_arcsin hgt1.ne' hlt1.ne).congr_deriv (by rw [one_div])
      exact (hb.comp t ha).const_mul (R ^ 2)
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    have hsq_div : Real.sqrt (1 - (t / R) ^ 2) = Real.sqrt (R ^ 2 - t ^ 2) / R := by
      have heq : 1 - (t / R) ^ 2 = (R ^ 2 - t ^ 2) / R ^ 2 := by field_simp
      rw [heq, Real.sqrt_div hpos.le, Real.sqrt_sq hR.le]
    have hsq2 : Real.sqrt (R ^ 2 - t ^ 2) ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
    rw [hsq_div, inv_div]; field_simp; nlinarith
  have hint : ∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt (R ^ 2 - t ^ 2) = G M := by
    have hcont : ContinuousOn (fun t => Real.sqrt (R ^ 2 - t ^ 2)) (Set.Icc (0 : ℝ) (M : ℝ)) :=
      fun t ht => (hasDerivAt_circ R t (by
        have h1 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht.1 (ht.2.trans hM_le) 2
        have hc2 : c ^ 2 = R ^ 2 / 2 := by dsimp [c]; rw [div_pow, hs2_sq]
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        linarith only [h1, hc2, hR2])).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (M : ℝ), HasDerivAt G (Real.sqrt (R ^ 2 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le (Nat.cast_nonneg M)] at ht
      exact hG_deriv t ⟨ht.1, ht.2.trans hM_le⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc (Nat.cast_nonneg M))]
    simp [G]
  let H : ℝ → ℝ := fun t => 8 * G t - 4 * t ^ 2
  have hHc : H c = (n : ℝ) ^ 2 := by
    have hcsq : c ^ 2 = R ^ 2 / 2 := by dsimp [c]; rw [div_pow, hs2_sq]
    have hsub : R ^ 2 - c ^ 2 = c ^ 2 := by linarith
    have hsc : Real.sqrt (R ^ 2 - c ^ 2) = c := by rw [hsub, Real.sqrt_sq hc_pos.le]
    have hcR : c / R = Real.sqrt 2 / 2 := by
      dsimp [c, s2]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    have has : Real.arcsin (c / R) = Real.pi / 4 := by
      rw [hcR, ← Real.sin_pi_div_four, Real.arcsin_sin]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    dsimp [H, G]; rw [hsc, has]; nlinarith [hcsq, hRsq]
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) c, HasDerivAt H (8 * Real.sqrt (R ^ 2 - t ^ 2) - 8 * t) t := by
    intro t ht
    refine (((hG_deriv t ht).const_mul 8).sub ((hasDerivAt_pow 2 t).const_mul 4)).congr_deriv ?_
    ring
  have hH_diff_lo : 0 ≤ H c - H M := by
    by_cases heq : (M : ℝ) = c
    · simp [heq]
    have hlt : (M : ℝ) < c := lt_of_le_of_ne hM_le heq
    obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope H (fun x => 8 * Real.sqrt (R ^ 2 - x ^ 2) - 8 * x) hlt
      (fun x hx => (hH_deriv x ⟨(Nat.cast_nonneg M).trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hH_deriv x ⟨(Nat.cast_nonneg M).trans hx.1.le, hx.2.le⟩)
    have ht_le : t ≤ Real.sqrt (R ^ 2 - t ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ((Nat.cast_nonneg M).trans ht.1.le) ht.2.le 2
      have hc2 : c ^ 2 = R ^ 2 / 2 := by dsimp [c]; rw [div_pow, hs2_sq]
      linarith
    have hnn : 0 ≤ 8 * Real.sqrt (R ^ 2 - t ^ 2) - 8 * t := by linarith
    rw [hmv, le_div_iff₀ (by linarith)] at hnn
    linarith
  have hH_diff_hi : H c - H M ≤ 32 := by
    by_cases heq : (M : ℝ) = c
    · simp [heq]
    have hlt : (M : ℝ) < c := lt_of_le_of_ne hM_le heq
    obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope H (fun x => 8 * Real.sqrt (R ^ 2 - x ^ 2) - 8 * x) hlt
      (fun x hx => (hH_deriv x ⟨(Nat.cast_nonneg M).trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hH_deriv x ⟨(Nat.cast_nonneg M).trans hx.1.le, hx.2.le⟩)
    have ht_nn : 0 ≤ t := (Nat.cast_nonneg M).trans ht.1.le
    have hcsq : c ^ 2 = R ^ 2 / 2 := by dsimp [c]; rw [div_pow, hs2_sq]
    have hsq_ge : c ≤ Real.sqrt (R ^ 2 - t ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht_nn ht.2.le 2
      linarith
    have hdiff_le : Real.sqrt (R ^ 2 - t ^ 2) - t ≤ 4 := by
      have hpos_sum : 0 < Real.sqrt (R ^ 2 - t ^ 2) + t := by linarith
      have hprod : (Real.sqrt (R ^ 2 - t ^ 2) - t) * (Real.sqrt (R ^ 2 - t ^ 2) + t) =
          2 * (c - t) * (c + t) := by
        have hsq' : Real.sqrt (R ^ 2 - t ^ 2) ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt (by
          have h1 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht_nn ht.2.le 2
          have h2 : 0 ≤ c ^ 2 := sq_nonneg c
          linarith only [hcsq, h1, h2])
        nlinarith [hcsq, hsq']
      have hct : c - t ≤ 1 := by linarith [hc_lt, ht.1]
      have hsum_le : c + t ≤ 2 * (Real.sqrt (R ^ 2 - t ^ 2) + t) := by linarith
      nlinarith
    have hbd : 8 * Real.sqrt (R ^ 2 - t ^ 2) - 8 * t ≤ 32 := by linarith
    rw [hmv, div_le_iff₀ (by linarith)] at hbd
    have : c - (M : ℝ) ≤ 1 := by linarith [hc_lt]
    linarith
  rw [hint, ← hHc]
  change |H M - H c| ≤ 32
  rw [abs_le]; constructor <;> linarith

/-- Exact quadrant decomposition of `pts n`. -/
lemma pts_decomp (n : ℕ) :
    let R : ℝ := (n : ℝ) / Real.sqrt Real.pi
    let M : ℕ := ⌊R / Real.sqrt 2⌋₊
    pts n + 4 * M ^ 2 =
      1 + 4 * ⌊R⌋₊ + 8 * ∑ x ∈ Finset.range M, ⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ := by
  classical
  intro R M
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_nn : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (n : ℝ) ^ 2 / Real.pi := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hpi.le]
  have hR_le_n : R ≤ (n : ℝ) := by
    dsimp [R]; rw [div_le_iff₀ (Real.sqrt_pos.mpr hpi)]
    have : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    nlinarith
  have hiff_disk : ∀ (x y : ℤ),
      Real.pi * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 ↔ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ R ^ 2 := by
    intro x y; rw [hR_sq, le_div_iff₀ hpi, mul_comm]
  have hM_sq_le : (M : ℝ) ^ 2 ≤ R ^ 2 / 2 := by
    have h1 : (M : ℝ) ≤ R / Real.sqrt 2 := Nat.floor_le (by positivity)
    have h2 : (M : ℝ) ^ 2 ≤ (R / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) h1 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h2
    exact h2
  have hM_le_R : M ≤ ⌊R⌋₊ := by
    apply Nat.floor_mono
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    exact div_le_self hR_nn this
  have hflR_le_n : ⌊R⌋₊ ≤ n := Nat.floor_le_of_le hR_le_n
  -- Express pts n via signed lattice points
  let D : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)
  have hpts_eq_D : pts n = D.card := by
    refine Finset.card_bij (fun p _ => ((p.1 : ℤ) - n, (p.2 : ℤ) - n)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (hiff_disk _ _).mp (by push_cast at hp ⊢; exact hp.2)
    · intro a _ b _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      ext <;> dsimp at h1 h2 <;> omega
    · intro q hq
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      refine ⟨((q.1 + n).toNat, (q.2 + n).toNat), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hx : (((q.1 + n).toNat : ℕ) : ℤ) - n = q.1 := by omega
        have hy : (((q.2 + n).toNat : ℕ) : ℤ) - n = q.2 := by omega
        have h' := (hiff_disk q.1 q.2).mpr hq.2
        rw [hx, hy]; push_cast; exact h'
      · ext <;> dsimp <;> omega
  -- Count first quadrant Q1 = {x > 0, y > 0, x^2 + y^2 ≤ R^2}
  let Q1 : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)
  have hD_card : D.card = 1 + 4 * ⌊R⌋₊ + 4 * Q1.card := by
    let P0 : Finset (ℤ × ℤ) := {(0, 0)}
    let Ax : Finset (ℤ × ℤ) := (Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((k : ℤ), (0 : ℤ))) ∪
      (Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => (-(k : ℤ), (0 : ℤ))) ∪
      (Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((0 : ℤ), (k : ℤ))) ∪
      (Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((0 : ℤ), -(k : ℤ)))
    let Qu : Finset (ℤ × ℤ) :=
      Q1.image (fun p => ((p.1 : ℤ), (p.2 : ℤ))) ∪
      Q1.image (fun p => (-(p.1 : ℤ), (p.2 : ℤ))) ∪
      Q1.image (fun p => ((p.1 : ℤ), -(p.2 : ℤ))) ∪
      Q1.image (fun p => (-(p.1 : ℤ), -(p.2 : ℤ)))
    have hAx_card : Ax.card = 4 * ⌊R⌋₊ := by
      have hc1 : ((Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((k : ℤ), (0 : ℤ)))).card = ⌊R⌋₊ := by
        rw [Finset.card_image_of_injective _ (fun a b h => by have := congrArg Prod.fst h; omega)]; simp
      have hc2 : ((Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => (-(k : ℤ), (0 : ℤ)))).card = ⌊R⌋₊ := by
        rw [Finset.card_image_of_injective _ (fun a b h => by have := congrArg Prod.fst h; omega)]; simp
      have hc3 : ((Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((0 : ℤ), (k : ℤ)))).card = ⌊R⌋₊ := by
        rw [Finset.card_image_of_injective _ (fun a b h => by have := congrArg Prod.snd h; omega)]; simp
      have hc4 : ((Finset.Icc 1 ⌊R⌋₊).image (fun k : ℕ => ((0 : ℤ), -(k : ℤ)))).card = ⌊R⌋₊ := by
        rw [Finset.card_image_of_injective _ (fun a b h => by have := congrArg Prod.snd h; omega)]; simp
      dsimp only [Ax]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        hc1, hc2, hc3, hc4]
      · omega
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, h⟩ := h2
        have h1' := congrArg Prod.fst h; dsimp at h1'; omega
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
        obtain ⟨b, hb, rfl⟩ := h2
        rcases h1 with ⟨a,ha,h⟩|⟨a,ha,h⟩ <;> (have h1' := congrArg Prod.fst h; dsimp at h1'; omega)
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
        obtain ⟨b, hb, rfl⟩ := h2
        rcases h1 with (⟨a,ha,h⟩|⟨a,ha,h⟩)|⟨a,ha,h⟩ <;> (have h2' := congrArg Prod.snd h; dsimp at h2'; omega)
    have hQu_card : Qu.card = 4 * Q1.card := by
      have hc1 : (Q1.image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))).card = Q1.card :=
        Finset.card_image_of_injective _ (fun a b h => by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega)
      have hc2 : (Q1.image (fun p : ℕ × ℕ => (-(p.1 : ℤ), (p.2 : ℤ)))).card = Q1.card :=
        Finset.card_image_of_injective _ (fun a b h => by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega)
      have hc3 : (Q1.image (fun p : ℕ × ℕ => ((p.1 : ℤ), -(p.2 : ℤ)))).card = Q1.card :=
        Finset.card_image_of_injective _ (fun a b h => by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega)
      have hc4 : (Q1.image (fun p : ℕ × ℕ => (-(p.1 : ℤ), -(p.2 : ℤ)))).card = Q1.card :=
        Finset.card_image_of_injective _ (fun a b h => by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega)
      have hposQ : ∀ p ∈ Q1, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => by
        simp only [Q1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp; omega
      dsimp only [Qu]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        hc1, hc2, hc3, hc4]
      · omega
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, h⟩ := h2
        have := hposQ a ha; have := hposQ b hb; have h1' := congrArg Prod.fst h; dsimp at h1'; omega
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_union, Finset.mem_image] at h1 h2
        obtain ⟨b, hb, rfl⟩ := h2; have := hposQ b hb
        rcases h1 with ⟨a,ha,h⟩|⟨a,ha,h⟩ <;> (have := hposQ a ha; have h2' := congrArg Prod.snd h; dsimp at h2'; omega)
      · rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_union, Finset.mem_image] at h1 h2
        obtain ⟨b, hb, rfl⟩ := h2; have := hposQ b hb
        rcases h1 with (⟨a,ha,h⟩|⟨a,ha,h⟩)|⟨a,ha,h⟩ <;> (have := hposQ a ha; have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h; dsimp at h1' h2'; omega)
    have hDeq : D = P0 ∪ Ax ∪ Qu := by
      ext ⟨x, y⟩
      simp only [D, P0, Ax, Qu, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Q1]
      constructor
      · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hd⟩
        by_cases hx0 : x = 0
        · by_cases hy0 : y = 0
          · exact Or.inl (Or.inl (Prod.ext hx0 hy0))
          · by_cases hyp : 0 < y
            · refine Or.inl (Or.inr (Or.inl (Or.inr ⟨y.toNat, ⟨by omega, ?_⟩, by ext <;> dsimp <;> omega⟩)))
              exact Nat.le_floor (by
                have : (y : ℝ) ^ 2 ≤ R ^ 2 := by rw [hx0] at hd; push_cast at hd; linarith
                have : (y : ℝ) ≤ R := le_of_sq_le_sq (by linarith only [this]) hR_nn
                have hyc : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hyp.le)
                linarith)
            · refine Or.inl (Or.inr (Or.inr ⟨(-y).toNat, ⟨by omega, ?_⟩, by ext <;> dsimp <;> omega⟩))
              exact Nat.le_floor (by
                have : ((-y : ℤ) : ℝ) ^ 2 ≤ R ^ 2 := by rw [hx0] at hd; push_cast at hd ⊢; linarith
                have : ((-y : ℤ) : ℝ) ≤ R := le_of_sq_le_sq (by linarith only [this]) hR_nn
                have hyc : (((-y).toNat : ℕ) : ℝ) = ((-y : ℤ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -y))
                linarith)
        · by_cases hy0 : y = 0
          · by_cases hxp : 0 < x
            · refine Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨x.toNat, ⟨by omega, ?_⟩, by ext <;> dsimp <;> omega⟩))))
              exact Nat.le_floor (by
                have : (x : ℝ) ^ 2 ≤ R ^ 2 := by rw [hy0] at hd; push_cast at hd; linarith
                have : (x : ℝ) ≤ R := le_of_sq_le_sq (by linarith only [this]) hR_nn
                have hxc : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hxp.le)
                linarith)
            · refine Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨(-x).toNat, ⟨by omega, ?_⟩, by ext <;> dsimp <;> omega⟩))))
              exact Nat.le_floor (by
                have : ((-x : ℤ) : ℝ) ^ 2 ≤ R ^ 2 := by rw [hy0] at hd; push_cast at hd ⊢; linarith
                have : ((-x : ℤ) : ℝ) ≤ R := le_of_sq_le_sq (by linarith only [this]) hR_nn
                have hxc : (((-x).toNat : ℕ) : ℝ) = ((-x : ℤ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -x))
                linarith)
          · by_cases hxp : 0 < x <;> by_cases hyp : 0 < y
            · refine Or.inr (Or.inl (Or.inl (Or.inl ⟨(x.toNat, y.toNat), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by ext <;> dsimp <;> omega⟩)))
              have hx' : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hxp.le
              have hy' : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hyp.le
              simpa [hx', hy'] using hd
            · refine Or.inr (Or.inl (Or.inr ⟨(x.toNat, (-y).toNat), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by ext <;> dsimp <;> omega⟩))
              have hx' : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hxp.le
              have hy' : ((-y).toNat : ℝ) = -(y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -y)
              rw [hx', hy']; simpa [neg_sq] using hd
            · refine Or.inr (Or.inl (Or.inl (Or.inr ⟨((-x).toNat, y.toNat), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by ext <;> dsimp <;> omega⟩)))
              have hx' : ((-x).toNat : ℝ) = -(x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -x)
              have hy' : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hyp.le
              rw [hx', hy']; simpa [neg_sq] using hd
            · refine Or.inr (Or.inr ⟨((-x).toNat, (-y).toNat), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by ext <;> dsimp <;> omega⟩)
              have hx' : ((-x).toNat : ℝ) = -(x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -x)
              have hy' : ((-y).toNat : ℝ) = -(y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -y)
              rw [hx', hy']; simpa [neg_sq] using hd
      · intro h
        have hfl_le : ∀ k : ℕ, k ≤ ⌊R⌋₊ → (k : ℝ) ≤ R := fun k hk =>
          (Nat.cast_le.mpr hk).trans (Nat.floor_le hR_nn)
        rcases h with (h0 | hax) | hq
        · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp; positivity⟩
        · rcases hax with ((⟨k, hk, h⟩ | ⟨k, hk, h⟩) | ⟨k, hk, h⟩) | ⟨k, hk, h⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have hkR := hfl_le k hk.2
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by
              have hk2 : (k : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
              push_cast; simpa [neg_sq] using hk2⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have hkR := hfl_le k hk.2
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by
              have hk2 : (k : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
              push_cast; simpa [neg_sq] using hk2⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have hkR := hfl_le k hk.2
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by
              have hk2 : (k : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
              push_cast; simpa [neg_sq] using hk2⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            have hkR := hfl_le k hk.2
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by
              have hk2 : (k : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
              push_cast; simpa [neg_sq] using hk2⟩
        · rcases hq with ((⟨p, hp, h⟩ | ⟨p, hp, h⟩) | ⟨p, hp, h⟩) | ⟨p, hp, h⟩ <;>
          (rcases Prod.mk.inj h with ⟨rfl, rfl⟩;
           exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by push_cast; linarith [hp.2]⟩)
    rw [hDeq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hAx_card, hQu_card]
    · simp [P0]
    · rw [Finset.disjoint_left]; intro z h1 h2
      simp only [P0, Ax, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
      subst h1; rcases h2 with ((⟨k,hk,h⟩|⟨k,hk,h⟩)|⟨k,hk,h⟩)|⟨k,hk,h⟩ <;> (have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h; dsimp at h1' h2'; omega)
    · rw [Finset.disjoint_left]; intro z h1 h2
      simp only [P0, Ax, Qu, Q1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      have hz : z.1 = 0 ∨ z.2 = 0 := by
        rcases h1 with rfl | ((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩)|⟨k,_,rfl⟩ <;> simp
      rcases h2 with ((⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩ <;> simp at hz <;> omega
  -- Count Q1 via inclusion-exclusion on strips {x ≤ M} and {y ≤ M}
  let A : Finset (ℕ × ℕ) := Q1.filter (fun p => p.1 ≤ M)
  let B : Finset (ℕ × ℕ) := Q1.filter (fun p => p.2 ≤ M)
  have hQ1_eq : Q1 = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hxM : p.1 ≤ M
      · exact Or.inl ⟨hp, hxM⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra hyM
        push Not at hxM hyM
        have h1 : (M + 1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hxM
        have h2 : (M + 1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hyM
        have h3 : R / Real.sqrt 2 < (M + 1 : ℝ) := Nat.lt_floor_add_one _
        have h4 : R ^ 2 / 2 < (M + 1 : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ h3 (by positivity) (by norm_num : 2 ≠ 0)
          rwa [div_pow, Real.sq_sqrt (by norm_num)] at this
        have h5 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2 := (Finset.mem_filter.mp hp).2
        have h1s : (M + 1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h2s : (M + 1 : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        linarith only [h1s, h2s, h4, h5]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hAB : (A ∩ B).card = M ^ 2 := by
    have heq : A ∩ B = Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      ext ⟨x, y⟩
      simp only [A, B, Q1, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h; omega
      · intro h
        have hxR : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast h.1.2
        have hyR : (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast h.2.2
        have hxs : (x : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg x) hxR 2
        have hys : (y : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg y) hyR 2
        have hMs : (M : ℝ) ^ 2 ≤ (R / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le (by positivity)) 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at hMs
        have hsum : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ R ^ 2 := by linarith only [hxs, hys, hMs]
        exact ⟨⟨⟨⟨⟨h.1.1, by omega⟩, ⟨h.2.1, by omega⟩⟩, hsum⟩, h.1.2⟩,
               ⟨⟨⟨⟨h.1.1, by omega⟩, ⟨h.2.1, by omega⟩⟩, hsum⟩, h.2.2⟩⟩
    rw [heq, Finset.card_product]; simp [sq]
  have hAB_sym : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Q1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by linarith [hp.1.2]⟩, hp.2⟩
    · intro a _ b _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, B, Q1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by linarith [hq.1.2]⟩, hq.2⟩
  have hA_card : A.card = ∑ x ∈ Finset.range M, ⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ := by
    have hEq : A = (Finset.range M).biUnion (fun x =>
        (Finset.Icc 1 ⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊).image (fun y => (x + 1, y))) := by
      ext ⟨u, v⟩
      simp only [A, Q1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hsum⟩, huM⟩
        refine ⟨u - 1, by omega, v, ⟨hv1, ?_⟩, by ext <;> dsimp <;> omega⟩
        apply Nat.le_floor
        refine Real.le_sqrt_of_sq_le ?_
        have huc : ((u - 1 + 1 : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast (by omega : u - 1 + 1 = u)
        rw [huc]; linarith
      · rintro ⟨x, hx, y, ⟨hy1, hy2⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hdiff_nn : 0 ≤ R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2 := by
          have hxR : ((x + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ M)
          have h1s : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hxR 2
          have hMs : (M : ℝ) ^ 2 ≤ (R / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le (by positivity)) 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hMs
          linarith only [h1s, hMs, sq_nonneg R]
        have hy_le : (y : ℝ) ≤ Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2) :=
          (Nat.cast_le.mpr hy2).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have hy_sq : (y : ℝ) ^ 2 ≤ R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le 2
          rwa [Real.sq_sqrt hdiff_nn] at this
        have hy_le_n : y ≤ n := by
          have : (y : ℝ) ≤ (n : ℝ) := by
            have : (y : ℝ) ^ 2 ≤ R ^ 2 := by linarith [hy_sq, sq_nonneg ((x + 1 : ℕ) : ℝ)]
            have : (y : ℝ) ≤ R := by exact le_of_sq_le_sq (by linarith only [this]) hR_nn
            linarith
          exact_mod_cast this
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hy1, hy_le_n⟩⟩, by linarith⟩, by omega⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]; simp
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h⟩ := hp2
      have := congrArg Prod.fst h; omega
  have hQ1_ie : Q1.card + M ^ 2 = 2 * A.card := by
    have := Finset.card_union_add_card_inter A B
    rw [← hQ1_eq, hAB, hAB_sym] at this
    omega
  rw [hpts_eq_D, hD_card]
  omega

/-- Combined error bound: `|pts n - n^2| ≤ 8 * |∑_{x=1}^M saw(√(R^2 - x^2))| + 64`. -/
lemma pts_sub_sq_le_saw (n : ℕ) (hn : 1 ≤ n) :
    let R : ℝ := (n : ℝ) / Real.sqrt Real.pi
    let M : ℕ := ⌊R / Real.sqrt 2⌋₊
    |(pts n : ℝ) - (n : ℝ) ^ 2| ≤
      8 * |∑ x ∈ Finset.range M, saw (Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2))| + 64 := by
  intro R M
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : 0 < R := by positivity
  have hM_le_c : (M : ℝ) ≤ R / Real.sqrt 2 := Nat.floor_le (by positivity)
  have hc_lt : R / Real.sqrt 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_le_45 : (M : ℝ) ≤ 4 / 5 * R := by
    refine hM_le_c.trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (5 : ℝ) / 4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : (4 / 5 * R) * (5 / 4) ≤ (4 / 5 * R) * Real.sqrt 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2]
  have hdec : (pts n : ℝ) =
      1 + 4 * (⌊R⌋₊ : ℝ) - 4 * (M : ℝ) ^ 2 +
        8 * ∑ x ∈ Finset.range M, (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) := by
    have h := pts_decomp n
    have hR' : (pts n : ℝ) + 4 * (M : ℝ) ^ 2 =
        1 + 4 * (⌊R⌋₊ : ℝ) +
          8 * ∑ x ∈ Finset.range M, (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) := by
      exact_mod_cast h
    linarith
  have hsaw_sum :
      ∑ x ∈ Finset.range M, (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) =
        (∑ x ∈ Finset.range M, Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)) -
        (M : ℝ) / 2 -
        ∑ x ∈ Finset.range M, saw (Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)) := by
    have hfl : ∀ x ∈ Finset.range M,
        (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) =
          Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2) - 1 / 2 -
            saw (Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)) := by
      intro x _
      have hnn : 0 ≤ Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_nonneg _
      have hcast : (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋₊ : ℝ) =
          (⌊Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)⌋ : ℝ) := by
        exact_mod_cast Int.natCast_floor_eq_floor hnn
      rw [hcast]; unfold saw Int.fract; ring
    rw [Finset.sum_congr rfl hfl, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have htrap := circ_trapezoid_bound R M hR hM_le_45
  have harea := circ_area_bound n hn
  have hflR : |(⌊R⌋₊ : ℝ) - R| ≤ 1 := by
    have h1 := Nat.floor_le hR.le
    have h2 := Nat.lt_floor_add_one R
    rw [abs_le]; constructor <;> linarith
  have hfM_M : |Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) - (M : ℝ)| ≤ 4 := by
    have hcsq : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hMsq : (M : ℝ) ^ 2 ≤ R ^ 2 / 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_c 2
      linarith
    have hge : R / Real.sqrt 2 ≤ Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hnn : 0 ≤ Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) - (M : ℝ) := by linarith
    have hprod : (Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) - (M : ℝ)) *
        (Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) + (M : ℝ)) =
        2 * (R / Real.sqrt 2 - (M : ℝ)) * (R / Real.sqrt 2 + (M : ℝ)) := by
      have : Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) ^ 2 = R ^ 2 - (M : ℝ) ^ 2 :=
        Real.sq_sqrt (by nlinarith)
      nlinarith [hcsq]
    have hgap : R / Real.sqrt 2 - (M : ℝ) ≤ 1 := by linarith
    have hsum_le : R / Real.sqrt 2 + (M : ℝ) ≤ 2 * (Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) + (M : ℝ)) := by
      linarith
    have hpos : 0 < Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) + (M : ℝ) := by
      have : 0 < R / Real.sqrt 2 := by positivity
      linarith
    rw [abs_of_nonneg hnn]
    nlinarith
  have halg : (pts n : ℝ) - (n : ℝ) ^ 2 =
      -8 * (∑ x ∈ Finset.range M, saw (Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2))) +
      8 * (((∑ x ∈ Finset.range M, Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2)) +
            (R - Real.sqrt (R ^ 2 - (M : ℝ) ^ 2)) / 2) -
           ∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt (R ^ 2 - t ^ 2)) +
      ((8 * ∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt (R ^ 2 - t ^ 2)) - 4 * (M : ℝ) ^ 2 - (n : ℝ) ^ 2) +
      4 * ((⌊R⌋₊ : ℝ) - R) +
      4 * (Real.sqrt (R ^ 2 - (M : ℝ) ^ 2) - (M : ℝ)) + 1 := by
    rw [hdec, hsaw_sum]; ring
  rw [halg]
  have h1 := abs_le.mp htrap
  have h2 := abs_le.mp harea
  have h3 := abs_le.mp hflR
  have h4 := abs_le.mp hfM_M
  have h5 := abs_le.mp (le_refl |∑ x ∈ Finset.range M, saw (Real.sqrt (R ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2))|)
  rw [abs_le]; constructor <;> linarith

/-- Elementary Dirichlet block bound: `|(pts n : ℝ) - n^2| ≤ n / 2` for all sufficiently large `n`. -/
lemma eventually_pts_sub_sq_le : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    |(pts n : ℝ) - (n : ℝ) ^ 2| ≤ (n : ℝ) / 2 := by
  obtain ⟨Q0, hQ0⟩ : ∃ x : ℕ, x = 2000 := ⟨2000, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℕ, x = 1000000 := ⟨1000000, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℕ, x = 20 * Q := ⟨20 * Q, rfl⟩
  have hQ0_pos : 0 < Q0 := by omega
  have hQ_pos : 0 < Q := by omega
  have hL_pos : 0 < L := by omega
  let Cconst : ℝ := 8 * ((Q0 + 1 : ℝ) * (Q0 + 1 : ℝ) * (L : ℝ) + (L : ℝ)) + 64
  refine ⟨max 1 (max ⌈4 * Cconst⌉₊ (max ⌈2 * (Real.sqrt Real.pi) * (4000 * (L : ℝ) ^ 2)⌉₊
    ⌈20 * (Real.sqrt Real.pi) * (L : ℝ)⌉₊)), ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hC : 4 * Cconst ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hR_big : 4000 * (L : ℝ) ^ 2 ≤ (n : ℝ) / Real.sqrt Real.pi := by
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [le_div_iff₀ hsp]
    have h : 2 * Real.sqrt Real.pi * (4000 * (L : ℝ) ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    nlinarith
  have hR_lin : 20 * (L : ℝ) ≤ (n : ℝ) / Real.sqrt Real.pi := by
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [le_div_iff₀ hsp]
    have h : 20 * Real.sqrt Real.pi * (L : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    nlinarith
  let R : ℝ := (n : ℝ) / Real.sqrt Real.pi
  let M : ℕ := ⌊R / Real.sqrt 2⌋₊
  have hR_pos : 0 < R := div_pos (by exact_mod_cast hn1) (Real.sqrt_pos.mpr Real.pi_pos)
  have hM_le_c : (M : ℝ) ≤ R / Real.sqrt 2 := Nat.floor_le (by positivity)
  have hML_le_45 : (M : ℝ) + (L : ℝ) ≤ 4 / 5 * R := by
    have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h1 : R / Real.sqrt 2 ≤ (100 / 141 : ℝ) * R := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
    nlinarith
  let f : ℝ → ℝ := fun t => Real.sqrt (R ^ 2 - t ^ 2)
  let df : ℝ → ℝ := fun t => -t / Real.sqrt (R ^ 2 - t ^ 2)
  -- Partition range M into B = M / L full blocks of length L plus a tail < L
  let B : ℕ := M / L
  have hBL_le : B * L ≤ M := Nat.div_mul_le_self M L
  have htail_lt : M - B * L < L := by
    have h := Nat.mod_lt M (by positivity : 0 < L)
    have heq : B * L + M % L = M := by rw [mul_comm]; exact Nat.div_add_mod M L
    omega
  -- Define bad blocks: those with some 1 ≤ q ≤ Q0 and -q ≤ p ≤ 0 such that |df(a_k) - p/q| ≤ 1/(q*Q)
  let blkStart : ℕ → ℕ := fun k => 1 + k * L
  let isBad : ℕ → Prop := fun k =>
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ Q0 ∧ -(q : ℤ) ≤ p ∧ p ≤ 0 ∧
      |df (blkStart k : ℝ) - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ))
  -- Count bad blocks
  classical
  -- Per-block bound for good blocks
  have hgood_blk : ∀ k : ℕ, k < B → ¬ isBad k →
      |∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ))| ≤ (6 / 100 : ℝ) * (L : ℝ) := by
    intro k hk hnb
    let a : ℝ := (blkStart k : ℝ)
    have ha_nn : 0 ≤ a := Nat.cast_nonneg _
    have hblk_le_M : blkStart k ≤ M := by
      have h1 : (k + 1) * L ≤ B * L := Nat.mul_le_mul_right L hk
      have h2 : 1 ≤ L := by omega
      dsimp [blkStart]; linarith
    have haL_le : a + (L : ℝ) ≤ 4 / 5 * R := by
      have h1 : (blkStart k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hblk_le_M
      dsimp only [a]; linarith
    have hα_lo : -1 ≤ df a := by
      dsimp [df]
      have ha_le_M : a ≤ (M : ℝ) := by dsimp only [a]; exact_mod_cast hblk_le_M
      have hsq_ge : a ≤ Real.sqrt (R ^ 2 - a ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : a ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ ha_nn ha_le_M 2
        have h2 : (M : ℝ) ^ 2 ≤ (R / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_c 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at h2
        linarith
      have hpos : 0 < Real.sqrt (R ^ 2 - a ^ 2) := by
        have ha_pos : 0 < a := by dsimp only [a, blkStart]; exact_mod_cast (by omega : 0 < 1 + k * L)
        linarith
      rw [le_div_iff₀ hpos]; linarith
    have hα_hi : df a ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    obtain ⟨p, q, hq1, hqQ, hp1, hp2, hcop, happrox⟩ := dirichlet_coprime (df a) hα_lo hα_hi Q (by omega)
    have hq_gt : Q0 < q := by
      by_contra hle; push Not at hle
      exact hnb ⟨q, p, hq1, hle, hp1, hp2, happrox⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    -- Error bound on f(a + j) - (f(a) + (p/q) * j)
    let η : ℝ := 1125 / 100000
    have hη_nn : 0 ≤ η := by positivity
    let e : ℕ → ℝ := fun j => f (a + j) - (f a + (p : ℝ) / (q : ℝ) * (j : ℝ))
    have he_bd : ∀ j < L, |e j| ≤ η := by
      intro j hj
      have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj.le
      have h1 : |f (a + j) - (f a + df a * (j : ℝ))| ≤ 5 * (L : ℝ) ^ 2 / R := by
        by_cases hj0 : j = 0
        · simp [hj0]; positivity
        have hlt : a < a + (j : ℝ) := by
          have : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
          linarith
        have h_aj_le : a + (j : ℝ) ≤ 4 / 5 * R := (add_le_add le_rfl hjR).trans haL_le
        obtain ⟨c1, hc1, hmv1⟩ := exists_hasDerivAt_eq_slope f df hlt
          (fun x hx => (hasDerivAt_circ R x (circ_deriv2_bounds R x hR_pos (ha_nn.trans hx.1) (hx.2.trans h_aj_le)).1).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_circ R x (circ_deriv2_bounds R x hR_pos (ha_nn.trans hx.1.le) (hx.2.le.trans h_aj_le)).1)
        have hc1_le : c1 ≤ 4 / 5 * R := hc1.2.le.trans h_aj_le
        obtain ⟨c2, hc2, hmv2⟩ := exists_hasDerivAt_eq_slope df
          (fun x => -(R ^ 2) / (Real.sqrt (R ^ 2 - x ^ 2)) ^ 3) hc1.1
          (fun x hx => (hasDerivAt_circ_deriv R x (circ_deriv2_bounds R x hR_pos (ha_nn.trans hx.1) (hx.2.trans hc1_le)).1).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_circ_deriv R x (circ_deriv2_bounds R x hR_pos (ha_nn.trans hx.1.le) (hx.2.le.trans hc1_le)).1)
        have hd2 := (circ_deriv2_bounds R c2 hR_pos (ha_nn.trans hc2.1.le) (hc2.2.le.trans hc1_le)).2.2
        have hdf_abs : |df c1 - df a| ≤ 5 / R * (c1 - a) := by
          have hneg : df c1 - df a = (-(R ^ 2) / (Real.sqrt (R ^ 2 - c2 ^ 2)) ^ 3) * (c1 - a) := by
            have hne : c1 - a ≠ 0 := by linarith only [hc1.1]
            rw [hmv2]; field_simp [hne]
          rw [hneg, abs_mul, neg_div, abs_neg,
            abs_of_nonneg (by positivity), abs_of_pos (by linarith only [hc1.1])]
          exact mul_le_mul_of_nonneg_right hd2 (by linarith only [hc1.1])
        have hf_eq : f (a + j) - (f a + df a * (j : ℝ)) = (df c1 - df a) * (j : ℝ) := by
          have hsub : f (a + j) - f a = df c1 * (j : ℝ) := by
            have hne : (a + (j : ℝ)) - a ≠ 0 := by linarith only [hlt]
            have hmv1' : df c1 * (j : ℝ) = f (a + j) - f a := by
              rw [hmv1, show a + (j : ℝ) - a = (j : ℝ) by ring]
              field_simp [show (j : ℝ) ≠ 0 by linarith only [hlt]]
            exact hmv1'.symm
          linarith only [hsub]
        rw [hf_eq, abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
        have hca : c1 - a ≤ (j : ℝ) := by linarith [hc1.2]
        have : 5 / R * (c1 - a) * (j : ℝ) ≤ 5 * (L : ℝ) ^ 2 / R := by
          have hjsq : (j : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 2
          calc 5 / R * (c1 - a) * (j : ℝ) ≤ 5 / R * (j : ℝ) * (j : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca (by positivity)) (Nat.cast_nonneg j)
            _ = 5 * (j : ℝ) ^ 2 / R := by ring
            _ ≤ 5 * (L : ℝ) ^ 2 / R := by exact div_le_div_of_nonneg_right (by linarith) hR_pos.le
        exact (mul_le_mul_of_nonneg_right hdf_abs (Nat.cast_nonneg j)).trans this
      have h2 : |(df a - (p : ℝ) / (q : ℝ)) * (j : ℝ)| ≤ 10 / 1000 := by
        rw [abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
        have hL_eq : (L : ℝ) = 20 * (Q : ℝ) := by rw [hL]; push_cast; ring
        have hQ0_le : (Q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt.le
        calc |df a - (p : ℝ) / (q : ℝ)| * (j : ℝ)
            ≤ (1 / ((q : ℝ) * (Q : ℝ))) * (L : ℝ) := mul_le_mul happrox hjR (Nat.cast_nonneg j) (by positivity)
          _ = 20 / (q : ℝ) := by rw [hL_eq]; field_simp
          _ ≤ 20 / (Q0 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hQ0_le
          _ = 10 / 1000 := by rw [hQ0]; norm_num
      have h1_num : 5 * (L : ℝ) ^ 2 / R ≤ 5 / 4000 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num)]
        have hR_lb : 4000 * (L : ℝ) ^ 2 ≤ R := hR_big
        linarith only [hR_lb]
      have hsplit_e : e j = (f (a + j) - (f a + df a * (j : ℝ))) + (df a - (p : ℝ) / (q : ℝ)) * (j : ℝ) := by
        dsimp [e]; ring
      rw [hsplit_e]
      calc |(f (a + j) - (f a + df a * (j : ℝ))) + (df a - (p : ℝ) / (q : ℝ)) * (j : ℝ)|
          ≤ |f (a + j) - (f a + df a * (j : ℝ))| + |(df a - (p : ℝ) / (q : ℝ)) * (j : ℝ)| := abs_add_le _ _
        _ ≤ 5 / 4000 + 10 / 1000 := add_le_add (h1.trans h1_num) h2
        _ ≤ η := by dsimp [η]; norm_num
    -- Split range L into m = L / q periods of length q plus remainder < q
    let m : ℕ := L / q
    have hmq_eq : m * q + L % q = L := by rw [mul_comm]; exact Nat.div_add_mod L q
    have hrem_lt : L % q < q := Nat.mod_lt L (by omega)
    have hsum_split : ∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ)) =
        (∑ t ∈ Finset.range m, ∑ r ∈ Finset.range q, saw (f ((blkStart k + (t * q + r) : ℕ) : ℝ))) +
        (∑ r ∈ Finset.range (L % q), saw (f ((blkStart k + (m * q + r) : ℕ) : ℝ))) := by
      have hgrp : ∀ (g : ℕ → ℝ) (u : ℕ), ∑ j ∈ Finset.range (u * q), g j =
          ∑ t ∈ Finset.range u, ∑ r ∈ Finset.range q, g (t * q + r) := fun g u => by
        induction u with
        | zero => simp
        | succ s ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      calc ∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ))
          = ∑ j ∈ Finset.range (m * q + L % q), saw (f ((blkStart k + j : ℕ) : ℝ)) := by rw [hmq_eq]
        _ = (∑ j ∈ Finset.range (m * q), saw (f ((blkStart k + j : ℕ) : ℝ))) +
            (∑ r ∈ Finset.range (L % q), saw (f ((blkStart k + (m * q + r) : ℕ) : ℝ))) := Finset.sum_range_add _ _ _
        _ = _ := by rw [hgrp (fun j => saw (f ((blkStart k + j : ℕ) : ℝ))) m]
    rw [hsum_split]
    have hper_bd : ∀ t < m,
        |∑ r ∈ Finset.range q, saw (f ((blkStart k + (t * q + r) : ℕ) : ℝ))| ≤
          3 * (q : ℝ) * η + 5 / 2 := by
      intro t ht
      have hrew : ∀ r ∈ Finset.range q,
          f ((blkStart k + (t * q + r) : ℕ) : ℝ) =
            (f a + (p : ℝ) / (q : ℝ) * ((t * q : ℕ) : ℝ)) +
              (p : ℝ) / (q : ℝ) * (r : ℝ) + e (t * q + r) := by
        intro r _
        have hcast : ((blkStart k + (t * q + r) : ℕ) : ℝ) = a + ((t * q + r : ℕ) : ℝ) := by
          dsimp [a]; push_cast; ring
        rw [hcast]; dsimp [e]; push_cast; ring
      rw [Finset.sum_congr rfl (fun r hr => by rw [hrew r hr])]
      exact abs_sum_saw_period (f a + (p : ℝ) / (q : ℝ) * ((t * q : ℕ) : ℝ)) p q hq1 hcop
        (fun r => e (t * q + r)) η hη_nn (fun r hr => he_bd _ (by
          have htm : t * q + r < m * q := by
            calc t * q + r < t * q + q := Nat.add_lt_add_left hr _
              _ = (t + 1) * q := by ring
              _ ≤ m * q := Nat.mul_le_mul_right q ht
          omega))
    have h1_bd : |∑ t ∈ Finset.range m, ∑ r ∈ Finset.range q,
        saw (f ((blkStart k + (t * q + r) : ℕ) : ℝ))| ≤ (m : ℝ) * (3 * (q : ℝ) * η + 5 / 2) := by
      calc _ ≤ ∑ t ∈ Finset.range m, |∑ r ∈ Finset.range q, saw (f ((blkStart k + (t * q + r) : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range m, (3 * (q : ℝ) * η + 5 / 2) :=
              Finset.sum_le_sum fun t ht => hper_bd t (Finset.mem_range.mp ht)
        _ = (m : ℝ) * (3 * (q : ℝ) * η + 5 / 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2_bd : |∑ r ∈ Finset.range (L % q),
        saw (f ((blkStart k + (m * q + r) : ℕ) : ℝ))| ≤ ((L % q : ℕ) : ℝ) / 2 := by
      calc _ ≤ ∑ r ∈ Finset.range (L % q), |saw (f ((blkStart k + (m * q + r) : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (L % q), (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => abs_saw_le _
        _ = ((L % q : ℕ) : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hmq_le : (m : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : m * q ≤ L)
    have hrem_le : ((L % q : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans hrem_lt.le hqQ)
    have h52 : (m : ℝ) * (5 / 2) ≤ (m : ℝ) * (q : ℝ) * (5 / (2 * (Q0 : ℝ))) := by
      have hQ0_le : (Q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt.le
      have hq5 : (5 : ℝ) / 2 ≤ (q : ℝ) * (5 / (2 * (Q0 : ℝ))) := by
        have hQ0p : (0 : ℝ) < Q0 := by exact_mod_cast (by omega : 0 < Q0)
        rw [mul_div_assoc', le_div_iff₀ (by linarith only [hQ0p])]; linarith only [hQ0_le]
      have := mul_le_mul_of_nonneg_left hq5 (Nat.cast_nonneg m)
      linarith only [this]
    have hL_eq : (L : ℝ) = 20 * (Q : ℝ) := by rw [hL]; push_cast; ring
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (m : ℝ) * (3 * (q : ℝ) * η + 5 / 2) + ((L % q : ℕ) : ℝ) / 2 := add_le_add h1_bd h2_bd
      _ ≤ (m : ℝ) * (q : ℝ) * (3 * η + 5 / (2 * (Q0 : ℝ))) + (Q : ℝ) / 2 := by
            have ha1 : (m : ℝ) * (3 * (q : ℝ) * η + 5 / 2) = (m : ℝ) * (q : ℝ) * (3 * η) + (m : ℝ) * (5 / 2) := by ring
            have ha2 : (m : ℝ) * (q : ℝ) * (3 * η + 5 / (2 * (Q0 : ℝ))) = (m : ℝ) * (q : ℝ) * (3 * η) + (m : ℝ) * (q : ℝ) * (5 / (2 * (Q0 : ℝ))) := by ring
            linarith only [h52, hrem_le, ha1, ha2]
      _ ≤ (L : ℝ) * (3 * η + 5 / (2 * (Q0 : ℝ))) + (L : ℝ) / 40 := by
            have hnn : 0 ≤ 3 * η + 5 / (2 * (Q0 : ℝ)) := by positivity
            linarith only [mul_le_mul_of_nonneg_right hmq_le hnn, hL_eq]
      _ ≤ (6 / 100 : ℝ) * (L : ℝ) := by
            have hcoef : 3 * η + 5 / (2 * (Q0 : ℝ)) + 1 / 40 ≤ 6 / 100 := by dsimp [η]; rw [hQ0]; norm_num
            have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg L)
            linarith only [this]
  -- Sum over all B blocks + tail < L
  have hsum_all :
      |∑ x ∈ Finset.range M, saw (f ((x + 1 : ℕ) : ℝ))| ≤
        (4 / 1000 : ℝ) * R + (6 / 100 : ℝ) * (M : ℝ) + ((Q0 + 1 : ℝ) * (Q0 + 1 : ℝ) * (L : ℝ) + (L : ℝ)) := by
    have hsplitM : ∑ x ∈ Finset.range M, saw (f ((x + 1 : ℕ) : ℝ)) =
        (∑ k ∈ Finset.range B, ∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ))) +
        (∑ r ∈ Finset.range (M - B * L), saw (f ((B * L + r + 1 : ℕ) : ℝ))) := by
      have hgrp : ∀ (g : ℕ → ℝ) (u : ℕ), ∑ x ∈ Finset.range (u * L), g x =
          ∑ k ∈ Finset.range u, ∑ j ∈ Finset.range L, g (k * L + j) := fun g u => by
        induction u with
        | zero => simp
        | succ s ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      have hMeq : M = B * L + (M - B * L) := by omega
      calc ∑ x ∈ Finset.range M, saw (f ((x + 1 : ℕ) : ℝ))
          = ∑ x ∈ Finset.range (B * L + (M - B * L)), saw (f ((x + 1 : ℕ) : ℝ)) := by rw [← hMeq]
        _ = (∑ x ∈ Finset.range (B * L), saw (f ((x + 1 : ℕ) : ℝ))) +
            (∑ r ∈ Finset.range (M - B * L), saw (f ((B * L + r + 1 : ℕ) : ℝ))) := Finset.sum_range_add _ _ _
        _ = (∑ k ∈ Finset.range B, ∑ j ∈ Finset.range L, saw (f ((k * L + j + 1 : ℕ) : ℝ))) +
            (∑ r ∈ Finset.range (M - B * L), saw (f ((B * L + r + 1 : ℕ) : ℝ))) := by
              rw [hgrp (fun x => saw (f ((x + 1 : ℕ) : ℝ))) B]
        _ = _ := by
              refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_)
              dsimp [blkStart]; rw [show k * L + j + 1 = 1 + k * L + j by omega]
    have htail_bd : |∑ r ∈ Finset.range (M - B * L), saw (f ((B * L + r + 1 : ℕ) : ℝ))| ≤ (L : ℝ) := by
      calc _ ≤ ∑ r ∈ Finset.range (M - B * L), |saw (f ((B * L + r + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (M - B * L), (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => abs_saw_le _
        _ = ((M - B * L : ℕ) : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) := by
          have hmle : ((M - B * L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast htail_lt.le
          have hlnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          calc ((M - B * L : ℕ) : ℝ) / 2 ≤ (L : ℝ) / 2 := div_le_div_of_nonneg_right hmle (by norm_num)
            _ ≤ (L : ℝ) := by linarith only [hlnn]
    have hblks_bd : |∑ k ∈ Finset.range B, ∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ))| ≤
        ∑ k ∈ Finset.range B, ((6 / 100 : ℝ) * (L : ℝ) + if isBad k then (L : ℝ) / 2 else 0) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      by_cases hb : isBad k
      · simp only [hb, if_true]
        have htriv : |∑ j ∈ Finset.range L, saw (f ((blkStart k + j : ℕ) : ℝ))| ≤ (L : ℝ) / 2 := by
          calc _ ≤ ∑ j ∈ Finset.range L, |saw (f ((blkStart k + j : ℕ) : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range L, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => abs_saw_le _
            _ = (L : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        linarith [show (0 : ℝ) ≤ (6 / 100 : ℝ) * L by positivity]
      · simp only [hb, if_false, add_zero]
        exact hgood_blk k (Finset.mem_range.mp hk) hb
    have hbad_sum : ∑ k ∈ Finset.range B, (if isBad k then (L : ℝ) / 2 else 0) =
        (((Finset.range B).filter isBad).card : ℝ) * ((L : ℝ) / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsplitM]
    -- Inline clean hbad_card bound directly from pairs
    let pairs : Finset (ℕ × ℤ) :=
      (Finset.Icc 1 Q0).biUnion (fun q => (Finset.Icc (-(q : ℤ)) 0).image (fun p => (q, p)))
    let Sbad : ℕ × ℤ → Finset ℕ := fun qp =>
      (Finset.range B).filter (fun k =>
        |df (blkStart k : ℝ) - (qp.2 : ℝ) / (qp.1 : ℝ)| ≤ 1 / ((qp.1 : ℝ) * (Q : ℝ)))
    have hsub : (Finset.range B).filter isBad ⊆ pairs.biUnion Sbad := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, isBad] at hk
      obtain ⟨hkB, q, p, hq1, hq2, hp1, hp2, hap⟩ := hk
      exact Finset.mem_biUnion.mpr ⟨(q, p),
        Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq2⟩,
          Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp1, hp2⟩, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkB, hap⟩⟩
    have htotR : (((Finset.range B).filter isBad).card : ℝ) ≤
        4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) + ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) := by
      have h1 : (((Finset.range B).filter isBad).card : ℝ) ≤ ∑ qp ∈ pairs, ((Sbad qp).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      refine h1.trans ?_
      have h2 : ∑ qp ∈ pairs, ((Sbad qp).card : ℝ) =
          ∑ q ∈ Finset.Icc 1 Q0, ∑ p ∈ Finset.Icc (-(q : ℤ)) 0, ((Sbad (q, p)).card : ℝ) := by
        dsimp [pairs]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
        · intro q1 _ q2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          exact hne (congrArg Prod.fst h).symm
      rw [h2]
      calc ∑ q ∈ Finset.Icc 1 Q0, ∑ p ∈ Finset.Icc (-(q : ℤ)) 0, ((Sbad (q, p)).card : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 Q0, ∑ _p ∈ Finset.Icc (-(q : ℤ)) 0,
              (2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ)) + 1) := by
              refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p _ => ?_
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
              have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
              by_cases hne : (Sbad (q, p)).Nonempty
              · let kmin := (Sbad (q, p)).min' hne
                let kmax := (Sbad (q, p)).max' hne
                have hmin_mem := Finset.min'_mem (Sbad (q, p)) hne
                have hmax_mem := Finset.max'_mem (Sbad (q, p)) hne
                have hle_mm : kmin ≤ kmax := Finset.min'_le _ _ hmax_mem
                have hspan : ((kmax - kmin : ℕ) : ℝ) ≤ 2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ)) := by
                  by_cases heq : kmin = kmax
                  · simp [heq]; positivity
                  have hlt : (blkStart kmin : ℝ) < (blkStart kmax : ℝ) := by
                    dsimp [blkStart]; exact_mod_cast (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle_mm heq) (by positivity : 0 < L)) 1)
                  have hmax_ltB : kmax < B := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
                  have hdom_hi : (blkStart kmax : ℝ) ≤ 4 / 5 * R := by
                    have : blkStart kmax ≤ M := by
                      dsimp [blkStart]
                      have h1 : (kmax + 1) * L ≤ B * L := Nat.mul_le_mul_right L hmax_ltB
                      have h2 : kmax * L + L = (kmax + 1) * L := by ring
                      omega
                    have : (blkStart kmax : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
                    linarith
                  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope df
                    (fun x => -(R ^ 2) / (Real.sqrt (R ^ 2 - x ^ 2)) ^ 3) hlt
                    (fun x hx => (hasDerivAt_circ_deriv R x (circ_deriv2_bounds R x hR_pos
                      ((Nat.cast_nonneg _).trans hx.1) (hx.2.trans hdom_hi)).1).continuousAt.continuousWithinAt)
                    (fun x hx => hasDerivAt_circ_deriv R x (circ_deriv2_bounds R x hR_pos
                      ((Nat.cast_nonneg _).trans hx.1.le) (hx.2.le.trans hdom_hi)).1)
                  have hd2 := (circ_deriv2_bounds R c hR_pos ((Nat.cast_nonneg _).trans hc.1.le) (hc.2.le.trans hdom_hi)).2.1
                  have h1 := (Finset.mem_filter.mp hmin_mem).2
                  have h2 := (Finset.mem_filter.mp hmax_mem).2
                  have hdf_diff : df (blkStart kmin : ℝ) - df (blkStart kmax : ℝ) ≤ 2 / ((q : ℝ) * (Q : ℝ)) := by
                    have := abs_sub_le (df (blkStart kmin : ℝ)) ((p : ℝ) / (q : ℝ)) (df (blkStart kmax : ℝ))
                    rw [abs_sub_comm ((p : ℝ) / (q : ℝ))] at this
                    have hsub_le := (le_abs_self (df (blkStart kmin : ℝ) - df (blkStart kmax : ℝ))).trans this
                    have hadd_eq : (1 : ℝ) / ((q : ℝ) * (Q : ℝ)) + 1 / ((q : ℝ) * (Q : ℝ)) = 2 / ((q : ℝ) * (Q : ℝ)) := by ring
                    linarith only [hsub_le, h1, h2, hadd_eq]
                  have hstep_eq : (blkStart kmax : ℝ) - (blkStart kmin : ℝ) = ((kmax - kmin : ℕ) : ℝ) * (L : ℝ) := by
                    have hle' : blkStart kmin ≤ blkStart kmax := by
                      dsimp [blkStart]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L hle_mm) 1
                    have : blkStart kmax - blkStart kmin = (kmax - kmin) * L := by
                      dsimp [blkStart]; rw [Nat.sub_mul]; omega
                    rw [← Nat.cast_sub hle', this, Nat.cast_mul]
                  have hpos : 0 < (blkStart kmax : ℝ) - (blkStart kmin : ℝ) := by linarith
                  have hlb : 1 / R * ((blkStart kmax : ℝ) - (blkStart kmin : ℝ)) ≤
                      df (blkStart kmin : ℝ) - df (blkStart kmax : ℝ) := by
                    have : 1 / R ≤ -(df (blkStart kmax : ℝ) - df (blkStart kmin : ℝ)) /
                        ((blkStart kmax : ℝ) - (blkStart kmin : ℝ)) := by
                      rw [show -(df (blkStart kmax : ℝ) - df (blkStart kmin : ℝ)) / ((blkStart kmax : ℝ) - (blkStart kmin : ℝ)) = -((df (blkStart kmax : ℝ) - df (blkStart kmin : ℝ)) / ((blkStart kmax : ℝ) - (blkStart kmin : ℝ))) from neg_div _ _, ← hmv]
                      rw [neg_div, neg_neg]; exact hd2
                    rw [le_div_iff₀ hpos] at this; linarith
                  rw [hstep_eq] at hlb
                  have hLpos : (0 : ℝ) < L := by positivity
                  have hQpos : (0 : ℝ) < Q := by positivity
                  rw [le_div_iff₀ (by positivity)]
                  have hmul := mul_le_mul_of_nonneg_left (hlb.trans hdf_diff) hR_pos.le
                  field_simp at hmul ⊢
                  linarith only [hmul]
                have hsubI : Sbad (q, p) ⊆ Finset.Icc kmin kmax := fun k hk =>
                  Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
                have hcI : (Sbad (q, p)).card ≤ kmax - kmin + 1 :=
                  (Finset.card_le_card hsubI).trans (by simp [Nat.card_Icc]; omega)
                have hcR : ((Sbad (q, p)).card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcI
                linarith
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
        _ = ∑ q ∈ Finset.Icc 1 Q0, ((q : ℝ) + 1) * (2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ)) + 1) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]; congr 1
              have : (Finset.Icc (-(q : ℤ)) 0).card = q + 1 := by simp [Int.card_Icc]; omega
              exact_mod_cast this
        _ ≤ ∑ _q ∈ Finset.Icc 1 Q0, (4 * R / ((Q : ℝ) * (L : ℝ)) + ((Q0 : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
              have hq2 : q ≤ Q0 := (Finset.mem_Icc.mp hq).2
              have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
              have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
              have hq2R : (q : ℝ) ≤ Q0 := by exact_mod_cast hq2
              have hfrac : ((q : ℝ) + 1) * (2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ))) ≤
                  4 * R / ((Q : ℝ) * (L : ℝ)) := by
                have hpos : 0 ≤ 2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ)) := by positivity
                calc ((q : ℝ) + 1) * (2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ)))
                    ≤ (2 * (q : ℝ)) * (2 * R / ((q : ℝ) * (Q : ℝ) * (L : ℝ))) :=
                        mul_le_mul_of_nonneg_right (by linarith) hpos
                  _ = 4 * R / ((Q : ℝ) * (L : ℝ)) := by field_simp; ring
              rw [mul_add, mul_one]; linarith only [hfrac, hq2R]
        _ = (Q0 : ℝ) * (4 * R / ((Q : ℝ) * (L : ℝ)) + ((Q0 : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; simp
        _ ≤ 4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) + ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) := by
              have hdist : (Q0 : ℝ) * (4 * R / ((Q : ℝ) * (L : ℝ))) = 4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) := by ring
              have hq0le : (Q0 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
              have hmul : (Q0 : ℝ) * ((Q0 : ℝ) + 1) ≤ ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hq0le (by positivity)
              linarith only [hdist, hmul]
    have hBL_R : (B : ℝ) * (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hBL_le
    have hLpos : (0 : ℝ) < L := by positivity
    have hQpos : (0 : ℝ) < Q := by positivity
    have hbad_R : (((Finset.range B).filter isBad).card : ℝ) * ((L : ℝ) / 2) ≤
        (4 / 1000 : ℝ) * R + (Q0 + 1 : ℝ) * (Q0 + 1 : ℝ) * (L : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right htotR (show 0 ≤ (L : ℝ) / 2 by positivity)
      have h2 : 4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) * ((L : ℝ) / 2) = 2 * (Q0 : ℝ) * R / (Q : ℝ) := by
        field_simp; ring
      have h3 : 2 * (Q0 : ℝ) * R / (Q : ℝ) = (4 / 1000 : ℝ) * R := by rw [hQ0, hQ]; push_cast; ring
      have hdist : (4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) + ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1)) * ((L : ℝ) / 2) =
          4 * (Q0 : ℝ) * R / ((Q : ℝ) * (L : ℝ)) * ((L : ℝ) / 2) + ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) * ((L : ℝ) / 2) := by ring
      have hhalf : ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) * ((L : ℝ) / 2) ≤ ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left (show (L : ℝ) / 2 ≤ (L : ℝ) by linarith) (show 0 ≤ ((Q0 : ℝ) + 1) * ((Q0 : ℝ) + 1) by positivity)
        linarith only [this]
      linarith only [h1, h2, h3, hdist, hhalf]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hbad_sum] at hblks_bd
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ ((B : ℝ) * ((6 / 100 : ℝ) * (L : ℝ)) + (((Finset.range B).filter isBad).card : ℝ) * ((L : ℝ) / 2)) + (L : ℝ) :=
            add_le_add hblks_bd htail_bd
      _ ≤ (4 / 1000 : ℝ) * R + (6 / 100 : ℝ) * (M : ℝ) + ((Q0 + 1 : ℝ) * (Q0 + 1 : ℝ) * (L : ℝ) + (L : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hBL_R (show (0 : ℝ) ≤ 6 / 100 by norm_num)
            linarith only [h1, hbad_R]
  have hsaw := pts_sub_sq_le_saw n hn1
  have hR_ub : R ≤ (6 / 10 : ℝ) * (n : ℝ) := by
    dsimp [R]; rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    have h1 : (10 / 6 : ℝ) ≤ Real.sqrt Real.pi := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (6 / 10 : ℝ) * (n : ℝ) by positivity)
    linarith only [h2]
  have hM_ub : (M : ℝ) ≤ (41 / 100 : ℝ) * (n : ℝ) := by
    refine hM_le_c.trans ?_
    dsimp [R]
    rw [div_div, div_le_iff₀ (by positivity)]
    have hsq : (100 / 41 : ℝ) ≤ Real.sqrt Real.pi * Real.sqrt 2 := by
      rw [← Real.sqrt_mul Real.pi_pos.le]
      exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have h2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (41 / 100 : ℝ) * (n : ℝ) by positivity)
    linarith only [h2]
  linarith [hsum_all, hsaw, hC]

end OMA.P_mo_86224_c2

open OMA.P_mo_86224_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_86224_c2.main := by
  rintro ⟨P, N, hP⟩
  obtain ⟨N0, hN0⟩ := eventually_pts_sub_sq_le
  let M : ℕ := max N N0
  let Q : Polynomial ℝ := P - Polynomial.X ^ 2
  have hQ_bd : ∀ n : ℕ, M ≤ n → |Q.eval (n : ℝ)| ≤ (n : ℝ) / 2 := by
    intro n hn
    have h1 := hP n (le_trans (le_max_left _ _) hn)
    have h2 := hN0 n (le_trans (le_max_right _ _) hn)
    have hev : Q.eval (n : ℝ) = (pts n : ℝ) - (n : ℝ) ^ 2 := by
      simp [Q, h1]
    rw [hev]; exact h2
  have hdeg : Q.natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    set d := Q.natDegree
    have hd2 : 2 ≤ d := hgt
    have hlc : Q.leadingCoeff ≠ 0 := by
      intro h0
      have := Polynomial.leadingCoeff_eq_zero.mp h0
      simp [d, this] at hd2
    have htend : Tendsto (fun n : ℕ => |Q.eval (n : ℝ)| / (n : ℝ) ^ d) atTop (nhds |Q.leadingCoeff|) := by
      have hpoly : Tendsto (fun x : ℝ => Q.eval x / x ^ d) atTop (nhds Q.leadingCoeff) := by
        have hsum : ∀ x : ℝ, x ≠ 0 →
            Q.eval x / x ^ d = ∑ i ∈ Finset.range (d + 1), Q.coeff i * x ^ i / x ^ d := by
          intro x _
          rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
        have hterm : ∀ i ∈ Finset.range (d + 1),
            Tendsto (fun x : ℝ => Q.coeff i * x ^ i / x ^ d) atTop
              (nhds (if i = d then Q.coeff d else 0)) := by
          intro i hi
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hEq : i = d
          · subst hEq
            simp only [if_true]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            field_simp
          · simp only [hEq, if_false]
            have hlt : i < d := lt_of_le_of_ne hid hEq
            have h0 : Tendsto (fun x : ℝ => Q.coeff i * (x ^ (d - i))⁻¹) atTop (nhds (Q.coeff i * 0)) :=
              tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega)))
            rw [mul_zero] at h0
            refine h0.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hxne : x ≠ 0 := hx.ne'
            have hpow : x ^ d = x ^ i * x ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
            rw [hpow]; field_simp
        have hs := tendsto_finsetSum (Finset.range (d + 1)) hterm
        simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right, zero_lt_one,
          if_true] at hs
        have hlc_eq : Q.coeff d = Q.leadingCoeff := rfl
        rw [hlc_eq] at hs
        exact hs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (hsum x hx.ne').symm)
      have hcomp := (hpoly.comp tendsto_natCast_atTop_atTop).abs
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [Function.comp, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) ^ d by positivity)]
    have hzero : Tendsto (fun n : ℕ => |Q.eval (n : ℝ)| / (n : ℝ) ^ d) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa only [Function.comp_apply, mul_zero] using this.const_mul (1 / 2 : ℝ))
      filter_upwards [eventually_ge_atTop (max M 1)] with n hn
      have hnM : M ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |Q.eval (n : ℝ)| / (n : ℝ) ^ d
          ≤ ((n : ℝ) / 2) / (n : ℝ) ^ d := div_le_div_of_nonneg_right (hQ_bd n hnM) (by positivity)
        _ ≤ ((n : ℝ) / 2) / (n : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact pow_le_pow_right₀ hn1 hd2
        _ = (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by field_simp
    have := tendsto_nhds_unique htend hzero
    exact hlc (abs_eq_zero.mp this)
  let b : ℝ := Q.coeff 1
  let c : ℝ := Q.coeff 0
  have hQ_eq : ∀ x : ℝ, Q.eval x = b * x + c := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, b, c]; ring
  have hb_bd : |b| ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ => |Q.eval (n : ℝ)| / (n : ℝ)) atTop (nhds |b|) := by
      have h1 : Tendsto (fun n : ℕ => b + c * (n : ℝ)⁻¹) atTop (nhds (b + c * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, add_zero] at h1
      refine h1.abs.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [hQ_eq, show b + c * (n : ℝ)⁻¹ = (b * (n : ℝ) + c) / (n : ℝ) by field_simp, abs_div, abs_of_pos hnp]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right _ _) hn
    rw [div_le_iff₀ hnp]; linarith [hQ_bd n hnM]
  have hb_int : b = ((pts (M + 1) : ℤ) - (pts M : ℤ) - (2 * M + 1) : ℤ) := by
    have h1 := hP M (le_trans (le_max_left _ _) le_rfl)
    have h2 := hP (M + 1) (by omega)
    have hq1 : Q.eval (M : ℝ) = (pts M : ℝ) - (M : ℝ) ^ 2 := by simp [Q, h1]
    have hq2 : Q.eval ((M + 1 : ℕ) : ℝ) = (pts (M + 1) : ℝ) - ((M + 1 : ℕ) : ℝ) ^ 2 := by simp [Q, h2]
    rw [hQ_eq] at hq1 hq2
    push_cast at hq2 ⊢; linarith
  have hb_zero : b = 0 := by
    set bz : ℤ := (pts (M + 1) : ℤ) - (pts M : ℤ) - (2 * M + 1)
    have habs : |(bz : ℝ)| ≤ 1 / 2 := by rw [← hb_int]; exact hb_bd
    have hbz : bz = 0 := by
      have h1 : (bz : ℝ) ≤ 1 / 2 := (abs_le.mp habs).2
      have h2 : -(1 / 2 : ℝ) ≤ (bz : ℝ) := (abs_le.mp habs).1
      have : bz < 1 := by exact_mod_cast (show (bz : ℝ) < 1 by linarith)
      have : -1 < bz := by exact_mod_cast (show (-1 : ℝ) < bz by linarith)
      omega
    rw [hb_int]; exact_mod_cast hbz
  have hdiff_odd : (pts (M + 1) : ℤ) - (pts M : ℤ) = 2 * (M : ℤ) + 1 := by
    have h0 : ((pts (M + 1) : ℤ) - (pts M : ℤ) - (2 * M + 1) : ℝ) = 0 := by
      rw [← hb_zero, hb_int]; push_cast; ring
    have : ((pts (M + 1) : ℤ) - (pts M : ℤ) - (2 * M + 1) : ℤ) = 0 := by exact_mod_cast h0
    omega
  obtain ⟨k1, hk1⟩ := pts_odd M
  obtain ⟨k2, hk2⟩ := pts_odd (M + 1)
  omega
