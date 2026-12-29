import OMAStatements.S_efx_pareto_optimal_allocation_three_types_of_goods

/-!
Three types of goods via bounded integer comparisons.

Let d = number of goods minus number of agents. In the surplus case,
EFX forces every agent to get something. Starting at a nonempty
allocation, any Pareto improvement also has all bundles nonempty,
so a bundle has size at most B = d+1. This applies to every competitor
in the PO check, even if the competitor fails EFX.

H1 preserves the entire weak order, including ties. One can impose
unit gaps for strict comparisons and zero gaps for ties, go to a
vertex of this feasible system, and clear the determinant. Each
two-coordinate projection of a comparison row lies in the hexagon
|a|, |b|, |a+b| ≤ B. Its two-row minors have magnitude at most B²,
giving 3B² per integer weight by Cramer's rule.

H2 covers the nonsurplus case by injecting goods into agents and
maximizing welfare among weak improvements of this allocation.
H3 has only finite choices for fixed supplies and number of agents.
All its utility comparisons are in the natural numbers.
-/

namespace OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1

open Finset OMA.S_efx_pareto_optimal_allocation_three_types_of_goods

private theorem posRow {n : ℕ} (v : Fin n → Fin 3 → ℝ) (hv : ∀ i c, 0 < v i c)
    (i : Fin n) (p : Fin 3 → ℕ) :
    0 < bundleValue v i p ↔ 1 ≤ ∑ c, p c := by
  constructor
  · intro h
    by_contra! h'
    have hz (c) : p c = 0 := by
      have := single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ c)
      omega
    simp [bundleValue,hz] at h
  · intro h
    have hex : ∃ c, 0 < p c := by
      by_contra! he
      simp [fun c => Nat.eq_zero_of_le_zero (he c)] at h
    obtain ⟨c,hc⟩ := hex
    exact sum_pos' (fun r _ => mul_nonneg (hv i r).le (Nat.cast_nonneg _))
      ⟨c,mem_univ _,mul_pos (hv i _) (by exact_mod_cast hc)⟩

private theorem total {n : ℕ} {m : Fin 3 → ℕ} {x : Fin n → Fin 3 → ℕ}
    (h : IsCompleteAllocation m x) : (∑ i, ∑ c, x i c) = ∑ c, m c := by
  rw [sum_comm]
  exact sum_congr rfl fun c _ => h c

private theorem rowBound {n : ℕ} {m : Fin 3 → ℕ} {x : Fin n → Fin 3 → ℕ}
    (h : IsCompleteAllocation m x) (hpos : ∀ i, 1 ≤ ∑ c, x i c) (i : Fin n) :
    (∑ c, x i c) ≤ (∑ c, m c) - n + 1 := by
  have he := sum_erase_add univ (fun j => ∑ c, x j c) (mem_univ i)
  have hc := sum_le_sum (s := univ.erase i) (fun j _ => hpos j)
  simp only [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    smul_eq_mul, mul_one] at hc
  rw [total h] at he
  omega

private theorem removeValue {n : ℕ} (v : Fin n → Fin 3 → ℝ)
    (i : Fin n) (p : Fin 3 → ℕ) (c : Fin 3) (hc : 1 ≤ p c) :
    bundleValue v i (p - Pi.single c 1) = bundleValue v i p - v i c := by
  have hl (r) : (Pi.single c 1 : Fin 3 → ℕ) r ≤ p r := by
    by_cases h : r = c
    · simpa [h] using hc
    · simp [h]
  simp only [bundleValue, Pi.sub_apply,Nat.cast_sub (hl _),mul_sub,sum_sub_distrib]
  simp [Pi.single_apply]


def H1 : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∀ v : Fin 3 → ℝ, (∀ c, 0 < v c) →
    ∃ w : Fin 3 → ℕ, (∀ c, 0 < w c ∧ w c ≤ 3 * B^2) ∧
      ∀ p q : Fin 3 → ℕ, (∑ c, p c) ≤ B → (∑ c, q c) ≤ B →
        (((∑ c, v c * (p c : ℝ)) ≤ ∑ c, v c * (q c : ℝ)) ↔
          (∑ c, w c * p c) ≤ ∑ c, w c * q c)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : Fin 3 → ℕ, (∀ c, 1 ≤ m c) → (∑ c, m c) ≤ n →
    ∀ v : Fin n → Fin 3 → ℝ, (∀ i c, 0 < v i c) →
      ∃ x, IsCompleteAllocation m x ∧ IsEFX v x ∧ IsParetoOptimal m v x

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : Fin 3 → ℕ, (∀ c, 1 ≤ m c) → n < ∑ c, m c →
    let B := (∑ c, m c) - n + 1
    let small := fun x : Fin n → Fin 3 → ℕ =>
      IsCompleteAllocation m x ∧ ∀ i, 1 ≤ (∑ c, x i c) ∧ (∑ c, x i c) ≤ B
    ∀ w : Fin n → Fin 3 → ℕ, (∀ i c, 0 < w i c ∧ w i c ≤ 3 * B^2) →
      let score := fun i (z : Fin 3 → ℕ) => ∑ c, w i c * z c
      ∃ x, small x ∧
        (∀ i j c, 1 ≤ x j c → score i (x j) ≤ score i (x i) + w i c) ∧
        ∀ y, small y → (∀ i, score i (x i) ≤ score i (y i)) →
          ∀ j, score j (y j) ≤ score j (x j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_efx_pareto_optimal_allocation_three_types_of_goods.main := by
  intro compress light finiteCase n hn m hm v hv
  rcases le_or_gt (∑ c, m c) n with h|h
  · exact light n hn m hm h v hv
  let B := (∑ c, m c) - n + 1
  choose w hw ord using fun i => compress B (Nat.succ_pos _) (v i) (hv i)
  obtain ⟨x,⟨complete,size⟩,efx,po⟩ := finiteCase n hn m hm h w hw
  refine ⟨x, complete, ?_, ?_⟩
  · intro i j c hc
    let r := x j - Pi.single c 1
    have hr : (∑ a, r a) ≤ B :=
      (sum_le_sum (fun a _ => Nat.sub_le (x j a) _)).trans (size j).2
    rw [← removeValue v i (x j) c hc]
    apply (ord i r (x i) hr (size i).2).mpr
    have hl (a) : (Pi.single c 1 : Fin 3 → ℕ) a ≤ x j a := by
      by_cases he : a = c
      · simpa [he] using hc
      · simp [he]
    have idn : (∑ a, w i a * r a) + w i c = ∑ a, w i a * x j a := by
      calc
        _ = (∑ a, w i a * r a) + ∑ a, w i a * (Pi.single c 1 : Fin 3 → ℕ) a := by
          simp [Pi.single_apply]
        _ = _ := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun a _ => by rw [← mul_add]; simp [r,Nat.sub_add_cancel (hl a)]
    exact Nat.le_of_add_le_add_right (idn.trans_le (efx i j c hc))
  · rintro ⟨y,hy,weak,j,strict⟩
    have pos (i) : 1 ≤ ∑ c, y i c :=
      (posRow v hv i _).mp (((posRow v hv i _).mpr (size i).1).trans_le (weak i))
    have cap (i) := rowBound hy pos i
    have back := po y ⟨hy,fun i => ⟨pos i,cap i⟩⟩
      (fun i => (ord i _ _ (size i).2 (cap i)).mp (weak i)) j
    exact strict.not_ge ((ord j _ _ (cap j) (size j).2).mpr back)

end OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1
