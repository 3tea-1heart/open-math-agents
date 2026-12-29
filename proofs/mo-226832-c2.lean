import OMAStatements.S_mo_226832_c2
import Mathlib

open CategoryTheory

namespace OMA.P_mo_226832_c2

theorem choose_parity (m j : ℕ) :
    (2 * m + 1).choose (2 * j) ≡ (2 * m + 1).choose (2 * j + 1) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m + 1) (k := 2 * j) (p := 2)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m + 1) (k := 2 * j + 1)
    (p := 2)
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have e3 : (2 * j) % 2 = 0 := by omega
  have e4 : (2 * j) / 2 = j := by omega
  have e5 : (2 * j + 1) % 2 = 1 := by omega
  have e6 : (2 * j + 1) / 2 = j := by omega
  rw [e1, e2, e3, e4] at h1
  rw [e1, e2, e5, e6] at h2
  exact h1.trans (by simpa using h2.symm)

theorem smul_congr {G : Type*} [AddCommGroup G] (x : G) (hx : 2 • x = 0) {s t : ℕ}
    (h : s ≡ t [MOD 2]) : s • x = t • x := by
  have key : ∀ s : ℕ, s • x = (s % 2) • x := by
    intro s
    conv_lhs => rw [← Nat.mod_add_div s 2]
    rw [add_smul, mul_comm, mul_smul, hx, smul_zero, add_zero]
  rw [key s, key t, h]

section
variable {C : Type*} [Category C] [Preadditive C] (Z F : ℕ → C)
  (rho : ∀ n, Z n ⟶ F n) (beta : ∀ i j, F i ⟶ Z j)
  (Sq : ∀ _ m n : ℕ, F m ⟶ F n)
  (rb : ∀ n, rho n ≫ beta n (n + 1) = 0)
  (tb : ∀ n, 2 • beta n (n + 1) = 0)
  (tF : ∀ n, 2 • 𝟙 (F n) = 0)
  (zero : ∀ n, Sq 0 n n = 𝟙 _)
  (one : ∀ n, Sq 1 n (n + 1) = beta n (n + 1) ≫ rho (n + 1))
  (adem : ∀ a b n : ℕ, 0 < a → a < 2 * b →
    Sq b n (n + b) ≫ Sq a (n + b) (n + b + a) =
      ∑ c ∈ Finset.range (a / 2 + 1), (b - c - 1).choose (a - 2 * c) •
        (Sq c n (n + c) ≫ Sq (a + b - c) (n + c) (n + b + a)))

include tF zero one adem in
theorem sq_odd (k n : ℕ) : Sq (2 * k + 1) n (n + (2 * k + 1)) =
    Sq (2 * k) n (n + 2 * k) ≫ beta (n + 2 * k) (n + 2 * k + 1) ≫ rho (n + 2 * k + 1) := by
  rcases k with _ | k
  · have h := one n
    have h0 := zero n
    change Sq 1 n (n + 1) = Sq 0 n n ≫ beta n (n + 1) ≫ rho (n + 1)
    rw [h, h0, Category.id_comp]
  · have h := adem 1 (2 * (k + 1)) n one_pos (by omega)
    rw [one] at h
    rw [h]
    have h0 : Sq 0 n (n + 0) = 𝟙 _ := zero n
    simp only [Nat.reduceDiv, zero_add, Finset.sum_range_one, h0]
    have e : 1 + 2 * (k + 1) - 0 = 2 * (k + 1) + 1 := by omega
    rw [e]
    change _ = _ • (𝟙 (F n) ≫ Sq (2 * (k + 1) + 1) n (n + (2 * (k + 1) + 1)))
    rw [Category.id_comp]
    have h2 : 2 • Sq (2 * (k + 1) + 1) n (n + (2 * (k + 1) + 1)) = 0 := by
      rw [← Category.id_comp (Sq _ _ _), ← Preadditive.nsmul_comp, tF, Limits.zero_comp]
    rw [smul_congr _ h2 (t := 1), one_smul]
    have e2 : 2 * (k + 1) - 0 - 1 = 2 * k + 1 := by omega
    rw [e2]
    simp [Nat.ModEq]

include rb tF zero one adem in
theorem sq_odd_beta (e i j : ℕ) (he : Odd e) (hj : j = i + e) :
    Sq e i j ≫ beta j (j + 1) = 0 := by
  obtain ⟨k, rfl⟩ := he
  subst hj
  rw [sq_odd Z F rho beta Sq tF zero one adem k i]
  have := rb (i + 2 * k + 1)
  change (_ ≫ _ ≫ _) ≫ beta (i + 2 * k + 1) (i + 2 * k + 1 + 1) = 0
  rw [Category.assoc, Category.assoc, this, Limits.comp_zero, Limits.comp_zero]

include rb tb tF zero one adem in
theorem abstract_main (a b n : ℕ) (ha : Odd a) (hb : Odd b) (hab : a < 2 * b) :
    (rho n ≫ Sq (b - 1) n (n + b - 1) ≫ beta (n + b - 1) (n + b)) ≫
      (rho (n + b) ≫ Sq (a - 1) (n + b) (n + b + a - 1) ≫ beta (n + b + a - 1) (n + b + a)) =
    ∑ c ∈ (Finset.range (a / 2 + 1)).filter Odd, (b - c - 1).choose (a - 2 * c) •
      ((rho n ≫ Sq (c - 1) n (n + c - 1) ≫ beta (n + c - 1) (n + c)) ≫
        (rho (n + c) ≫ Sq (a + b - c - 1) (n + c) (n + b + a - 1) ≫
          beta (n + b + a - 1) (n + b + a))) := by
  obtain ⟨p, rfl⟩ := ha
  have hb' := hb
  obtain ⟨q, rfl⟩ := hb
  have L : (rho n ≫ Sq (2 * q) n (n + 2 * q) ≫ beta (n + 2 * q) (n + 2 * q + 1)) ≫
      (rho (n + 2 * q + 1) ≫ Sq (2 * p) (n + 2 * q + 1) (n + (2 * q + 1) + 2 * p) ≫
        beta (n + (2 * q + 1) + 2 * p) (n + (2 * q + 1) + 2 * p + 1)) =
      rho n ≫ (Sq (2 * q + 1) n (n + (2 * q + 1)) ≫
        Sq (2 * p) (n + (2 * q + 1)) (n + (2 * q + 1) + 2 * p)) ≫
        beta (n + (2 * q + 1) + 2 * p) (n + (2 * q + 1) + 2 * p + 1) := by
    rw [sq_odd Z F rho beta Sq tF zero one adem q n]
    simp only [Category.assoc]
    rfl
  refine Eq.trans L ?_
  clear L
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h0 : Sq (2 * 0) (n + (2 * q + 1)) (n + (2 * q + 1) + 2 * 0) = 𝟙 _ := zero _
    have h1 := sq_odd_beta Z F rho beta Sq rb tF zero one adem (2 * q + 1) n _ hb' rfl
    rw [h0, Category.comp_id]
    refine Eq.trans (congrArg (fun t => rho n ≫ t) h1) ?_
    rw [Limits.comp_zero]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨h, r, hr⟩ := hc
    omega
  · rw [adem (2 * p) (2 * q + 1) n (by omega) (by omega)]
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_filter]
    have e : 2 * p / 2 + 1 = (2 * p + 1) / 2 + 1 := by omega
    rw [e]
    apply Finset.sum_congr rfl
    intro c hc
    have hc' : c ≤ p := by
      have := Finset.mem_range.1 hc
      omega
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.assoc]
    split_ifs with ho
    · obtain ⟨r, rfl⟩ := ho
      have e1 : 2 * p + 1 + (2 * q + 1) - (2 * r + 1) - 1 = 2 * p + (2 * q + 1) - (2 * r + 1) := by
        omega
      rw [e1]
      have key : rho n ≫ Sq (2 * r + 1) n (n + (2 * r + 1)) ≫
          Sq (2 * p + (2 * q + 1) - (2 * r + 1)) (n + (2 * r + 1)) (n + (2 * q + 1) + 2 * p) ≫
          beta (n + (2 * q + 1) + 2 * p) (n + (2 * q + 1) + 2 * p + 1) =
          (rho n ≫ Sq (2 * r) n (n + 2 * r) ≫ beta (n + 2 * r) (n + 2 * r + 1)) ≫
          (rho (n + 2 * r + 1) ≫
          Sq (2 * p + (2 * q + 1) - (2 * r + 1)) (n + 2 * r + 1) (n + (2 * q + 1) + 2 * p) ≫
          beta (n + (2 * q + 1) + 2 * p) (n + (2 * q + 1) + 2 * p + 1)) := by
        rw [sq_odd Z F rho beta Sq tF zero one adem r n]
        simp only [Category.assoc]
        rfl
      rw [key]
      refine smul_congr _ ?_ ?_
      · rw [← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, tb]
        simp
      · have e2 : 2 * q + 1 - (2 * r + 1) - 1 = 2 * (q - r - 1) + 1 := by omega
        have e3 : 2 * p - 2 * (2 * r + 1) = 2 * (p - (2 * r + 1)) := by omega
        have e4 : 2 * p + 1 - 2 * (2 * r + 1) = 2 * (p - (2 * r + 1)) + 1 := by omega
        rw [e2, e3, e4]
        exact choose_parity _ _
    · have he : Odd (2 * p + (2 * q + 1) - c) := by
        obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.1 ho
        exact ⟨p + q - r, by omega⟩
      have h1 := sq_odd_beta Z F rho beta Sq rb tF zero one adem _ (n + c)
        (n + (2 * q + 1) + 2 * p) he (by omega)
      rw [h1]
      simp
end

open OMA.S_mo_226832_c2

theorem cochainsMap_two (X : TopCat.{0}) : cochainsMap X two = 2 • 𝟙 (cochains X S_mo_226832_c2.Z) := by
  ext n g
  funext x
  change 2 * (g x : ℤ) = 2 • (g x : ℤ)
  exact (nsmul_eq_mul 2 (g x : ℤ)).symm

theorem two_F2 (X : TopCat.{0}) : 2 • 𝟙 (cochains X F2) = 0 := by
  ext n g
  funext x
  change 2 • (g x : ZMod 2) = 0
  exact (two_nsmul (g x : ZMod 2)).trans (CharTwo.add_self_eq_zero (R := ZMod 2) (g x))

theorem two_H (X : TopCat.{0}) (n : ℕ) : 2 • 𝟙 (H X F2 n) = 0 := by
  have h := congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) n).map
    (two_F2 X)
  rw [Functor.map_nsmul, Functor.map_zero, CategoryTheory.Functor.map_id] at h
  exact h

theorem beta_eq (X : TopCat.{0}) (n : ℕ) : ∃ hS : (coefficientSequence X).ShortExact,
    beta X n (n + 1) = hS.δ n (n + 1) (by simp) :=
  ⟨_, dif_pos rfl⟩

theorem rho_beta (X : TopCat.{0}) (n : ℕ) : rho X n ≫ beta X n (n + 1) = 0 := by
  obtain ⟨hS, h⟩ := beta_eq X n
  rw [h]
  exact hS.comp_δ n (n + 1) (by simp)

theorem two_beta (X : TopCat.{0}) (n : ℕ) : 2 • beta X n (n + 1) = 0 := by
  have h : beta X n (n + 1) ≫ HomologicalComplex.homologyMap (cochainsMap X two) (n + 1) = 0 := by
    obtain ⟨hS, h⟩ := beta_eq X n
    rw [h]
    exact hS.δ_comp n (n + 1) (by simp)
  have h2 : HomologicalComplex.homologyMap (cochainsMap X two) (n + 1) =
      2 • 𝟙 (H X S_mo_226832_c2.Z (n + 1)) := by
    rw [cochainsMap_two]
    have h := (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ)
      (n + 1)).map_nsmul (f := 𝟙 (cochains X S_mo_226832_c2.Z)) (n := 2)
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  rw [h2, Preadditive.comp_nsmul, Category.comp_id] at h
  exact h

end OMA.P_mo_226832_c2

theorem OMA.solution : type_of% @OMA.S_mo_226832_c2.main := by
  intro X Sq hSq a b n ha hb hab
  exact OMA.P_mo_226832_c2.abstract_main (fun n => OMA.S_mo_226832_c2.H X OMA.S_mo_226832_c2.Z n)
    (fun n => OMA.S_mo_226832_c2.H X OMA.S_mo_226832_c2.F2 n)
    (OMA.S_mo_226832_c2.rho X) (OMA.S_mo_226832_c2.beta X) Sq
    (OMA.P_mo_226832_c2.rho_beta X) (OMA.P_mo_226832_c2.two_beta X) (OMA.P_mo_226832_c2.two_H X)
    hSq.zero hSq.one hSq.adem a b n ha hb hab
