import OMAStatements.S_arxiv_1907_06163_c2

open OMA.S_arxiv_1907_06163_c2 MvPolynomial

namespace OMA.P_arxiv_1907_06163_c2

noncomputable abbrev E (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a,b,c]

noncomputable def A : Fin 6 → Fin 3 →₀ ℕ :=
  ![E 1 0 0, E 0 4 0, E 0 3 1, E 0 2 2, E 0 1 3, E 0 0 4]

def C : Fin 6 → ℤ := ![1, 1, -8, 21, -22, 8]

noncomputable def P : MvPolynomial (Fin 3) ℤ :=
  ∑ i : Fin 6, monomial (A i) (C i)

lemma ainj : Function.Injective A := by
  intro i j h
  have h0 := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h
  have h1 := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [A] at h0 <;> norm_num [A] at h1)

lemma coeffA (i : Fin 6) : P.coeff (A i) = C i := by
  classical
  simp [P, coeff_sum, ainj.eq_iff]

lemma mem_support (a : Fin 3 →₀ ℕ) : a ∈ P.support ↔ ∃ i, A i = a := by
  classical
  rw [mem_support_iff]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    exact h (by simp [P, coeff_sum, hn])
  · rintro ⟨i, rfl⟩
    rw [coeffA]
    fin_cases i <;> norm_num [C]

lemma peval (x : Fin 3 → ℤ) :
    eval x P = x 0 + (x 1 - x 2)^2 * (x 1 - 2*x 2) * (x 1 - 4*x 2) := by
  simp [P, map_sum, eval_monomial, Finsupp.prod_fintype, Fin.sum_univ_succ,
    Fin.prod_univ_three, A, C] <;> ring

noncomputable def J (i : Fin 2) : Finset (Fin 3 →₀ ℕ) := by
  classical
  exact ![Finset.univ.image (fun k : Fin 5 => A k.succ), {A 0}] i

def T (u v : ℕ) : Fin 3 → ℕ := ![u,v,v]
def M (u v : ℕ) : Fin 2 → ℕ := ![4*v,u]

lemma vec_two (a b c : ℕ) : (![a,b,c] : Fin 3 → ℕ) 2 = c := rfl

lemma weights (u v : ℕ) (i : Fin 6) :
    weight (T u v) (A i) = if i = 0 then u else 4*v := by
  fin_cases i <;> norm_num [weight, T, A, Fin.sum_univ_three, vec_two] <;> omega

lemma levels (u v : ℕ) (h : u ≠ 4*v) : IsLevelPartition P (T u v) J (M u v) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨A (0 : Fin 5).succ, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    · exact ⟨A 0, by simp [J]⟩
  · intro i a
    constructor
    · intro ha
      fin_cases i
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨(mem_support _).2 ⟨_, rfl⟩, by simp [weights, M]⟩
      · have ea : a = A 0 := by simpa [J] using ha
        subst a
        exact ⟨(mem_support _).2 ⟨_, rfl⟩, by simp [weights, M]⟩
    · rintro ⟨hs, hw⟩
      obtain ⟨k, rfl⟩ := (mem_support _).1 hs
      fin_cases i <;> fin_cases k <;> simp_all [weights, J, M, Finset.mem_image, ainj.eq_iff] <;>
        first | exact h.symm ‹4 * v = u› | exact ⟨_, rfl⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := (mem_support _).1 ha
    refine Fin.cases ?_ (fun j => ?_) k
    · exact ⟨1, by simp [J]⟩
    · exact ⟨0, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

lemma sum_zero {R : Type} [CommRing R] (q : ℕ) : radoSum P J 0 (fun _ => 0) q (1 : R) = 0 := by
  classical
  have hf : Finset.univ.filter (fun i : Fin 2 => i ≤ 0) = {0} := by
    ext i
    simp
  rw [radoSum, hf]
  simp only [Finset.sum_singleton, pow_zero, one_mul, one_pow, mul_one]
  change (∑ a ∈ Finset.univ.image (fun k : Fin 5 => A k.succ), ((P.coeff a : ℤ) : R)) = 0
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ (ainj h))]
  simp [coeffA, Fin.sum_univ_succ, C] <;> ring

lemma fiber {r : ℕ} (color : ℕ → Fin r) :
    ∃ a : ℕ, 0 < a ∧ ∀ K : ℕ, ∃ b : ℕ, K < b ∧ color b = color a := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  have hi : (color ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  obtain ⟨a, ha, hpa⟩ := hi.exists_gt 0
  change color a = c at ha
  exact ⟨a, hpa, fun K => by
    obtain ⟨b, hb, hkb⟩ := hi.exists_gt K
    change color b = c at hb
    exact ⟨b, hkb, hb.trans ha.symm⟩⟩

lemma pos_color {r : ℕ} (color : ℕ → Fin r) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hc : color u = color v) :
    (∀ i, 0 < T u v i) ∧ (∀ i j, color (T u v i) = color (T u v j)) := by
  constructor
  · intro i
    fin_cases i <;> simp [T, hu, hv]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [T, hc]

lemma upper : IsUpperRadoFunctional P J 0 (fun _ => 0) := by
  intro r color N
  obtain ⟨a, ha, hb⟩ := fiber color
  apply Set.Infinite.of_image (fun t : Fin 3 → ℕ => t 1)
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨b, hb, hc⟩ := hb (K + a + N)
  refine ⟨b, ⟨T a b, ?_, rfl⟩, by omega⟩
  obtain ⟨hp, hcol⟩ := pos_color color ha (by omega) hc.symm
  refine ⟨hp, hcol, M a b, ?_, levels _ _ (by omega), ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M] <;> omega
  · intro i hi
    have : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst i
    simp
  · intro i hi
    fin_cases i <;> simp_all [M] <;> omega

lemma lower : IsLowerRadoFunctional P J 0 (fun _ => 0) := by
  intro r color N
  obtain ⟨a, ha, hb⟩ := fiber color
  apply Set.Infinite.of_image (fun t : Fin 3 → ℕ => t 0)
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨b, hb, hc⟩ := hb (K + 4*a + N)
  refine ⟨b, ⟨T b a, ?_, rfl⟩, by omega⟩
  obtain ⟨hp, hcol⟩ := pos_color color (by omega) ha hc
  refine ⟨hp, hcol, M b a, ?_, levels _ _ (by omega), ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M] <;> omega
  · intro i hi
    have : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst i
    simp
  · intro i hi
    fin_cases i <;> simp_all [M] <;> omega

def color3 (x : ℕ) : Fin 3 := ⟨Nat.log 2 x % 3, Nat.mod_lt _ (by decide)⟩

lemma excluded {y z : ℕ} (hz : 0 < z) (hlo : 2*z < y) (hhi : y < 4*z)
    (hc : color3 y = color3 z) : False := by
  have h1 := Nat.pow_log_le_self 2 (by omega : z ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
  have hy : y ≠ 0 := by omega
  have h3 : Nat.log 2 z + 1 ≤ Nat.log 2 y := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy).2
    rw [pow_succ]
    omega
  have h4 : Nat.log 2 y < Nat.log 2 z + 3 := by
    apply Nat.log_lt_of_lt_pow hy
    rw [show Nat.log 2 z + 3 = (Nat.log 2 z).succ + 2 by omega, pow_add]
    norm_num
    omega
  have he := congrArg Fin.val hc
  change Nat.log 2 y % 3 = Nat.log 2 z % 3 at he
  omega

lemma not_regular : ¬ PartitionRegular P := by
  intro h
  have hs := h 3 color3
  obtain ⟨x, hp, hc, he⟩ := hs.nonempty
  rw [peval] at he
  have hpos : (0 : ℤ) < x 0 := by exact_mod_cast hp 0
  have hneg : ((x 1 : ℤ) - 2*(x 2 : ℤ)) * ((x 1 : ℤ) - 4*(x 2 : ℤ)) < 0 := by
    by_contra hn
    have hnon := mul_nonneg (sq_nonneg ((x 1 : ℤ) - (x 2 : ℤ))) (le_of_not_gt hn)
    rw [← mul_assoc] at hnon
    linarith
  rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact excluded (hp 2) (by exact_mod_cast (show (2 : ℤ)*x 2 < x 1 by linarith))
      (by exact_mod_cast (show (x 1 : ℤ) < 4*x 2 by linarith)) (hc 1 2)
  · have hz : (0 : ℤ) ≤ x 2 := Int.natCast_nonneg _
    linarith

lemma infinitely_many :
    {x : Fin 3 → ℕ | (∀ i, 0 < x i) ∧ eval (fun i => (x i : ℤ)) P = 0}.Infinite := by
  apply Set.Infinite.of_image (fun x : Fin 3 → ℕ => x 2)
  apply Set.infinite_of_forall_exists_gt
  intro K
  let k := K+1
  refine ⟨k, ⟨![4*k^4,3*k,k], ?_, rfl⟩, by omega⟩
  have hk : 0 < k := by omega
  constructor
  · intro i
    fin_cases i <;> simp [hk, pow_pos]
  · rw [peval]
    simp <;> push_cast <;> ring

end OMA.P_arxiv_1907_06163_c2

open OMA.P_arxiv_1907_06163_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_06163_c2.main) := by
  intro h
  apply not_regular
  apply (h 3 P 1 (by decide) (fun w => by simp [peval]) infinitely_many).2
  exact ⟨fun q hq => ⟨1, J, 0, _, upper, 1, le_rfl, by exact_mod_cast (show 1 ≤ q by omega),
      sum_zero q⟩,
    fun p _ => ⟨1, J, 0, _, lower, 1, isUnit_one, sum_zero p⟩⟩
