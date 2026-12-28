import OMAReductions.R_mo_60011_R2_H2_R1

/-!
Proof of mo-60011.R2.H2.R1.H1.
In an abelian group, every word of length at most n over S union S^-1 is determined
by the multiplicities of elements of T = S union S^-1, each in {0, ..., n}, so the
word ball has cardinality at most (n + 1) ^ T.card. This polynomial upper bound
contradicts exponential growth c ^ n <= |ball S n| for c > 1.
-/

open OMA.S_mo_60011 Filter

open Classical in
theorem OMA.solution : OMA.R_mo_60011_R2_H2_R1.H1 := by
  intro G _ hcomm _ hexp _
  exfalso
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  rcases hexp with ⟨S, _, c, hc1, hball⟩
  let T : Finset G := S ∪ S.image (·⁻¹)
  have hprod_list : ∀ l : List G, (∀ x ∈ l, x ∈ T) →
      l.prod = ∏ t : T, (t : G) ^ (l.count (t : G)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons a l ih =>
      intro hl
      have ha : a ∈ T := hl a (List.mem_cons_self ..)
      have hl' : ∀ x ∈ l, x ∈ T := fun x hx => hl x (List.mem_cons_of_mem a hx)
      rw [List.prod_cons, ih hl']
      have hcnt : ∀ t : T, (a :: l).count (t : G) =
          l.count (t : G) + (if (t : G) = a then 1 else 0) := by
        intro t
        rw [List.count_cons]
        by_cases hta : (t : G) = a
        · simp [hta]
        · have hne : (a == (t : G)) = false := beq_false_of_ne (Ne.symm hta)
          simp [hta, hne]
      have hrhs : (∏ t : T, (t : G) ^ ((a :: l).count (t : G))) =
          (∏ t : T, (t : G) ^ (l.count (t : G))) *
          (∏ t : T, if (t : G) = a then (t : G) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [hcnt t, pow_add]
        split_ifs <;> simp
      have hone : (∏ t : T, if (t : G) = a then (t : G) else 1) = a := by
        have hsub : ∀ t : T, (if (t : G) = a then (t : G) else 1) =
            if t = ⟨a, ha⟩ then a else 1 := by
          intro t
          by_cases ht : t = ⟨a, ha⟩
          · subst ht; simp
          · have hne : (t : G) ≠ a := fun h => ht (Subtype.ext h)
            simp [ht, hne]
        simp_rw [hsub]
        simp
      rw [hrhs, hone, mul_comm]
  have hcard_le : ∀ n : ℕ, (ball (S : Set G) n).ncard ≤ (n + 1) ^ T.card := by
    intro n
    let box : Finset (T → ℕ) := Fintype.piFinset fun _ => Finset.range (n + 1)
    let img : Finset G := box.image fun e => ∏ t : T, (t : G) ^ (e t)
    have hsub : ball (S : Set G) n ⊆ (img : Set G) := by
      rintro g ⟨l, hlen, hlS, rfl⟩
      have hlT : ∀ x ∈ l, x ∈ T := by
        intro x hx
        rcases hlS x hx with hxs | hxinv
        · exact Finset.mem_union_left _ hxs
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨x⁻¹, hxinv, inv_inv x⟩
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨fun t => l.count (t : G), ?_, (hprod_list l hlT).symm⟩
      rw [Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_range]
      have hc : l.count (t : G) ≤ l.length := List.count_le_length
      omega
    calc (ball (S : Set G) n).ncard
        ≤ (img : Set G).ncard := Set.ncard_le_ncard hsub img.finite_toSet
      _ = img.card := Set.ncard_coe_finset img
      _ ≤ box.card := Finset.card_image_le
      _ = (n + 1) ^ T.card := by
          simp [box, Fintype.card_piFinset]
  have hbound : ∀ n : ℕ, c ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ T.card := by
    intro n
    have h1 := hball n
    have h2 : ((ball (S : Set G) n).ncard : ℝ) ≤ (((n + 1) ^ T.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le n
    rw [Nat.cast_pow] at h2
    exact le_trans h1 h2
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ T.card / c ^ m) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt T.card hc1
  have hpos : (0 : ℝ) < 1 / c := by positivity
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ T.card / c ^ m < 1 / c :=
    htend.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hlt := hN (N + 1) (by omega)
  have hle := hbound N
  have hcpos : (0 : ℝ) < c ^ (N + 1) := by positivity
  have hmul : ((N + 1 : ℕ) : ℝ) ^ T.card < c ^ N := by
    have h1 := (div_lt_iff₀ hcpos).mp hlt
    have h2 : (1 / c) * c ^ (N + 1) = c ^ N := by
      rw [pow_succ, one_div, inv_mul_eq_iff_eq_mul₀ (by linarith : c ≠ 0)]
      ring
    linarith
  linarith
