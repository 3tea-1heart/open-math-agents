import OMAStatements.S_mo_423686

open Polynomial OMA.S_mo_423686

namespace OMA.S_mo_423686

/-- 由总 Chern 类恢复第三个 Newton 幂和。 -/
private noncomputable def third (P : ℤ[X]) : ℤ :=
  P.coeff 1 ^ 3 - 3 * P.coeff 1 * P.coeff 2 + 3 * P.coeff 3

private def cubeSum (D : List ℕ) : ℕ := (D.map (· ^ 3)).sum

private lemma stepCoeff (P : ℤ[X]) (d n : ℕ) :
    (P * (1 + C (d : ℤ) * X)).coeff (n + 1) =
      P.coeff (n + 1) + P.coeff n * d := by
  rw [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C]

/-- 乘入每一个法线丛因子时，第一和第三幂和分别增加 d 和 d³。 -/
private lemma moments (P : ℤ[X]) (hP : P.coeff 0 = 1) (D : List ℕ) :
    (P * normalChern D).coeff 1 = P.coeff 1 + D.sum ∧
    third (P * normalChern D) = third P + cubeSum D := by
  induction D generalizing P with
  | nil => simp [normalChern, cubeSum]
  | cons d D ih =>
    have h0 : (P * (1 + C (d : ℤ) * X)).coeff 0 = 1 := by
      rw [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_zero, add_zero, hP]
    have hc : normalChern (d :: D) = (1 + C (d : ℤ) * X) * normalChern D := by
      simp only [normalChern, List.map_cons, List.prod_cons]
    rw [hc, ← mul_assoc]
    obtain ⟨e₁, e₃⟩ := ih _ h0
    rw [e₁, e₃]
    unfold third
    rw [stepCoeff P d 0, stepCoeff P d 1, stepCoeff P d 2, hP]
    simp only [cubeSum, List.sum_cons, List.map_cons, Nat.cast_add, Nat.cast_pow]
    constructor <;> ring

private lemma ambient (n : ℕ) :
    ((1 + X : ℤ[X]) ^ n).coeff 1 = n ∧ third ((1 + X : ℤ[X]) ^ n) = n := by
  simpa [normalChern, cubeSum, List.map_replicate, List.prod_replicate, List.sum_replicate,
    third, coeff_one] using moments 1 (by simp) (List.replicate n 1)

/-- 从模 X⁴ 的伴随公式推出次数和及 Euler 特征数所满足的两个等式。 -/
private lemma numerical {D : List ℕ} {a b : ℕ} (h : CIHodge D a b) :
    D.sum = D.length + 4 ∧
    6 * ((b : ℤ) - a) = ((cubeSum D : ℤ) - D.sum) * D.prod := by
  obtain ⟨_, _, u, v, hadj, he⟩ := h
  let T : ℤ[X] := 1 + C u * X ^ 2 + C v * X ^ 3
  have h0 : T.coeff 0 = 1 := by simp [T]
  have h1 : T.coeff 1 = 0 := by simp [T, coeff_one]
  have h3 : third T = 3 * v := by
    unfold third
    rw [h1]
    simp [T, coeff_one]
  have eq (k : ℕ) (hk : k < 4) :
      ((1 + X) ^ (D.length + 4) : ℤ[X]).coeff k = (T * normalChern D).coeff k := by
    have e := X_pow_dvd_iff.mp hadj k hk
    rwa [coeff_sub, sub_eq_zero] at e
  obtain ⟨f, g⟩ := moments T h0 D
  obtain ⟨r, s⟩ := ambient (D.length + 4)
  rw [eq 1 (by decide), f, h1] at r
  have e3 : third ((1 + X : ℤ[X]) ^ (D.length + 4)) = third (T * normalChern D) := by
    unfold third
    rw [eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)]
  rw [e3, g, h3] at s
  have hc : -(3 * v) = (cubeSum D : ℤ) - D.sum := by omega
  refine ⟨by omega, ?_⟩
  calc
    6 * ((b : ℤ) - a) = -(3 * v) * D.prod := by linear_combination 3 * he
    _ = _ := by rw [hc]

private lemma removeLinear (D : List ℕ) :
    let E := D.filter (· != 1)
    E.sum + D.length = D.sum + E.length ∧ E.prod = D.prod ∧
    cubeSum E + D.sum = cubeSum D + E.sum := by
  dsimp only [cubeSum]
  induction D with
  | nil => simp
  | cons d D ih =>
    obtain ⟨hs, hp, hc⟩ := ih
    by_cases hd : d = 1
    · subst d
      simp [hp]
      omega
    · simp [hd, hp]
      omega

private lemma degreeLists (D : List ℕ) (h : ∀ d ∈ D, 2 ≤ d) (hs : D.sum = D.length + 4) :
    D = [5] ∨ D = [2, 4] ∨ D = [4, 2] ∨ D = [3, 3] ∨
    D = [2, 2, 3] ∨ D = [2, 3, 2] ∨ D = [3, 2, 2] ∨ D = [2, 2, 2, 2] := by
  have lower : ∀ L : List ℕ, (∀ d ∈ L, 2 ≤ d) → 2 * L.length ≤ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forall_mem_cons, List.length_cons, List.sum_cons]
      rintro ⟨hx, hxs⟩
      have := ih hxs
      omega
  have hl : D.length ≤ 4 := by
    have := lower D h
    omega
  rcases D with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨t, ts⟩⟩⟩⟩⟩
  all_goals simp at h hs hl ⊢ <;> omega

private lemma classify (D : List ℕ) (a b : ℕ) (h : CIHodge D a b) :
    (a + b = 66 ↔ D.filter (· != 1) = [2, 2, 2, 2]) ∧
    (a + b = 66 ∨ a + b = 74 ∨ a + b = 90 ∨ a + b = 102) := by
  obtain ⟨hs, he⟩ := numerical h
  have ha := h.2.1
  let E := D.filter (· != 1)
  have hE : ∀ d ∈ E, 2 ≤ d := by
    intro d hd
    obtain ⟨hdD, hn⟩ := List.mem_filter.mp hd
    have := h.1 d hdD
    simp at hn
    omega
  obtain ⟨hl, hp, hc⟩ := removeLinear D
  change E.sum + D.length = D.sum + E.length at hl
  change cubeSum E + D.sum = cubeSum D + E.sum at hc
  have hsum : E.sum = E.length + 4 := by omega
  have hnum : 6 * ((b : ℤ) - a) = ((cubeSum E : ℤ) - E.sum) * E.prod := by
    have hd : (cubeSum E : ℤ) - E.sum =
        (cubeSum D : ℤ) - D.sum := by omega
    rw [he, hd, show E.prod = D.prod from hp]
  change (a + b = 66 ↔ E = [2, 2, 2, 2]) ∧ _
  rcases degreeLists E hE hsum with e | e | e | e | e | e | e | e
  all_goals rw [e] at hnum ⊢
  all_goals norm_num [cubeSum] at hnum ⊢ <;> omega

private lemma quadrics : CIHodge [2, 2, 2, 2] 1 65 := by
  refine ⟨by simp, rfl, 4, -8, ?_, by norm_num⟩
  refine ⟨22 + 120 * X + 220 * X ^ 2 + 136 * X ^ 3 + X ^ 4, ?_⟩
  norm_num [normalChern]
  ring

end OMA.S_mo_423686

theorem OMA.solution : type_of% @OMA.S_mo_423686.main := by
  refine ⟨⟨⟨[2, 2, 2, 2], 1, 65, quadrics, rfl⟩, ?_⟩, classify⟩
  rintro s ⟨D, a, b, h, rfl⟩
  have := (classify D a b h).2
  omega
