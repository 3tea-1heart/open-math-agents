import OMAReductions.R_mo_347464_R1_H2_R1_H2_R1

-- Credit: @vavo
-- Adapted from @longvvy (#378784), proofs/mo-347464.R1.H2.R1.H1.lean

/-!
Sort each side and put the smaller minimum first, giving pairs (p,s) and (q,r).
For p < q write P = p² - 1, and likewise Q, R, S. With m = PQ and n = Q - P,
the equation implies mR = S(m - nR) with nR < m. Thus Q < 2P and r² ≤ m / n + 1.
We check the possible even p,q,r directly. Only when m - nR divides mR do
we need to test whether the resulting S + 1 is a square.
-/

namespace SmallEven

private def den (a : ℕ) : ℕ := a * a - 1

private def allBelow (n : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => test k && prev) n

private def exclude (m n R : ℕ) : Bool :=
  let t := Nat.sub m (Nat.mul n R)
  let u := Nat.mul m R
  !(Nat.beq (Nat.mod u t) 0 && (let x := u / t + 1; Nat.beq (Nat.sqrt x ^ 2) x))

-- The indices i, j, j + k are half of p, q, r. The case k = 0 includes q = r.
private def row (i : ℕ) : Bool :=
  let P := den (2 * i)
  allBelow (424 - i) fun h =>
    let j := i + 1 + h
    let Q := den (2 * j)
    let m := P * Q
    let n := Q - P
    Nat.ble (2 * P) Q ||
      allBelow (Nat.sqrt (m / n + 1) / 2 + 1 - j) fun k =>
        exclude m n (den (2 * (j + k)))

private def block (lo len : ℕ) : Bool :=
  allBelow len fun k => row (lo + k)

private theorem allBelow_spec {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allBelow n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem block_spec {lo len i : ℕ} (h : block lo len = true)
    (hlo : lo ≤ i) (hhi : i < lo + len) : row i = true := by
  have hu := allBelow_spec h (show i - lo < len by omega)
  simpa only [Nat.add_sub_of_le hlo] using hu

private theorem no_square {m n R s : ℕ} (hs : 14 ≤ s)
    (ht : n * R < m) (he : m * R = den s * (m - n * R))
    (hx : exclude m n R = true) : False := by
  have ht' := Nat.sub_pos_of_lt ht
  have hs' : den s + 1 = s * s := Nat.sub_add_cancel (by nlinarith)
  change (!(Nat.beq ((m * R) % (m - n * R)) 0 &&
    Nat.beq (Nat.sqrt (m * R / (m - n * R) + 1) ^ 2)
      (m * R / (m - n * R) + 1))) = true at hx
  rw [he, Nat.mul_mod_left, Nat.mul_div_cancel _ ht', hs', Nat.sqrt_eq, pow_two,
    Nat.beq_refl, Nat.beq_refl] at hx
  contradiction

private theorem row_spec {i j k : ℕ} (hi : row i = true) (hij : i < j) (hj : j ≤ 424)
    (hjk : j ≤ k)
    (hq : den (2*j) < 2 * den (2*i))
    (hn : den (2*i) < den (2*j))
    (hr : (den (2*j) - den (2*i)) * den (2*k) < den (2*i) * den (2*j)) :
    exclude (den (2*i) * den (2*j)) (den (2*j) - den (2*i)) (den (2*k)) = true := by
  have h := allBelow_spec hi (show j - (i + 1) < 424 - i by omega)
  dsimp only at h
  rw [Nat.add_sub_of_le hij, Bool.or_eq_true, Nat.ble_eq] at h
  replace h := h.resolve_left hq.not_ge
  have hdiv := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    ((Nat.mul_comm ..).le.trans hr.le)
  have hroot := Nat.le_sqrt.mpr (show 2*k * (2*k) ≤
      den (2*i) * den (2*j) / (den (2*j) - den (2*i)) + 1 from
    le_trans (b := den (2*k) + 1) (by unfold den; omega) (Nat.add_le_add_right hdiv 1))
  have hx := allBelow_spec h (i := k - j) (by omega)
  simpa only [Nat.add_sub_of_le hjk] using hx

-- A balanced case split keeps at most seven interval bounds in scope.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 64000000 in
private theorem checked {i : ℕ} (hlo : 7 ≤ i) (hhi : i ≤ 300) : row i = true := by
  by_cases h228 : i < 228
  · by_cases h180 : i < 180
    · by_cases h142 : i < 142
      · by_cases h109 : i < 109
        · by_cases h87 : i < 87
          · by_cases h70 : i < 70
            · exact block_spec (lo := 7) (len := 63) (by decide +kernel) (by omega) (by omega)
            exact block_spec (lo := 70) (len := 17) (by decide +kernel) (by omega) (by omega)
          by_cases h99 : i < 99
          · exact block_spec (lo := 87) (len := 12) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 99) (len := 10) (by decide +kernel) (by omega) (by omega)
        by_cases h124 : i < 124
        · by_cases h117 : i < 117
          · exact block_spec (lo := 109) (len := 8) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 117) (len := 7) (by decide +kernel) (by omega) (by omega)
        by_cases h131 : i < 131
        · exact block_spec (lo := 124) (len := 7) (by decide +kernel) (by omega) (by omega)
        by_cases h137 : i < 137
        · exact block_spec (lo := 131) (len := 6) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 137) (len := 5) (by decide +kernel) (by omega) (by omega)
      by_cases h161 : i < 161
      · by_cases h152 : i < 152
        · by_cases h147 : i < 147
          · exact block_spec (lo := 142) (len := 5) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 147) (len := 5) (by decide +kernel) (by omega) (by omega)
        by_cases h157 : i < 157
        · exact block_spec (lo := 152) (len := 5) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 157) (len := 4) (by decide +kernel) (by omega) (by omega)
      by_cases h169 : i < 169
      · by_cases h165 : i < 165
        · exact block_spec (lo := 161) (len := 4) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 165) (len := 4) (by decide +kernel) (by omega) (by omega)
      by_cases h173 : i < 173
      · exact block_spec (lo := 169) (len := 4) (by decide +kernel) (by omega) (by omega)
      by_cases h177 : i < 177
      · exact block_spec (lo := 173) (len := 4) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 177) (len := 3) (by decide +kernel) (by omega) (by omega)
    by_cases h207 : i < 207
    · by_cases h192 : i < 192
      · by_cases h186 : i < 186
        · by_cases h183 : i < 183
          · exact block_spec (lo := 180) (len := 3) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 183) (len := 3) (by decide +kernel) (by omega) (by omega)
        by_cases h189 : i < 189
        · exact block_spec (lo := 186) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 189) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h198 : i < 198
      · by_cases h195 : i < 195
        · exact block_spec (lo := 192) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 195) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h201 : i < 201
      · exact block_spec (lo := 198) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h204 : i < 204
      · exact block_spec (lo := 201) (len := 3) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 204) (len := 3) (by decide +kernel) (by omega) (by omega)
    by_cases h218 : i < 218
    · by_cases h213 : i < 213
      · by_cases h210 : i < 210
        · exact block_spec (lo := 207) (len := 3) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 210) (len := 3) (by decide +kernel) (by omega) (by omega)
      by_cases h216 : i < 216
      · exact block_spec (lo := 213) (len := 3) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 216) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h222 : i < 222
    · by_cases h220 : i < 220
      · exact block_spec (lo := 218) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 220) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h224 : i < 224
    · exact block_spec (lo := 222) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h226 : i < 226
    · exact block_spec (lo := 224) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 226) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h264 : i < 264
  · by_cases h246 : i < 246
    · by_cases h236 : i < 236
      · by_cases h232 : i < 232
        · by_cases h230 : i < 230
          · exact block_spec (lo := 228) (len := 2) (by decide +kernel) (by omega) (by omega)
          exact block_spec (lo := 230) (len := 2) (by decide +kernel) (by omega) (by omega)
        by_cases h234 : i < 234
        · exact block_spec (lo := 232) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 234) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h240 : i < 240
      · by_cases h238 : i < 238
        · exact block_spec (lo := 236) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 238) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h242 : i < 242
      · exact block_spec (lo := 240) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h244 : i < 244
      · exact block_spec (lo := 242) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 244) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h254 : i < 254
    · by_cases h250 : i < 250
      · by_cases h248 : i < 248
        · exact block_spec (lo := 246) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 248) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h252 : i < 252
      · exact block_spec (lo := 250) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 252) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h258 : i < 258
    · by_cases h256 : i < 256
      · exact block_spec (lo := 254) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 256) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h260 : i < 260
    · exact block_spec (lo := 258) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h262 : i < 262
    · exact block_spec (lo := 260) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 262) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h282 : i < 282
  · by_cases h272 : i < 272
    · by_cases h268 : i < 268
      · by_cases h266 : i < 266
        · exact block_spec (lo := 264) (len := 2) (by decide +kernel) (by omega) (by omega)
        exact block_spec (lo := 266) (len := 2) (by decide +kernel) (by omega) (by omega)
      by_cases h270 : i < 270
      · exact block_spec (lo := 268) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 270) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h276 : i < 276
    · by_cases h274 : i < 274
      · exact block_spec (lo := 272) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 274) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h278 : i < 278
    · exact block_spec (lo := 276) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h280 : i < 280
    · exact block_spec (lo := 278) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 280) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h292 : i < 292
  · by_cases h286 : i < 286
    · by_cases h284 : i < 284
      · exact block_spec (lo := 282) (len := 2) (by decide +kernel) (by omega) (by omega)
      exact block_spec (lo := 284) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h288 : i < 288
    · exact block_spec (lo := 286) (len := 2) (by decide +kernel) (by omega) (by omega)
    by_cases h290 : i < 290
    · exact block_spec (lo := 288) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 290) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h296 : i < 296
  · by_cases h294 : i < 294
    · exact block_spec (lo := 292) (len := 2) (by decide +kernel) (by omega) (by omega)
    exact block_spec (lo := 294) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h298 : i < 298
  · exact block_spec (lo := 296) (len := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h300 : i < 300
  · exact block_spec (lo := 298) (len := 2) (by decide +kernel) (by omega) (by omega)
  exact block_spec (lo := 300) (len := 1) (by decide +kernel) (by omega) (by omega)

private def balance (p s q r : ℕ) : Prop :=
  (den p + den s) * den q * den r = (den q + den r) * den p * den s

private theorem den_pos {a : ℕ} (ha : 14 ≤ a) : 0 < den a :=
  Nat.sub_pos_of_lt (by nlinarith)

private theorem den_mono {a b : ℕ} (h : a ≤ b) : den a ≤ den b :=
  Nat.sub_le_sub_right (Nat.mul_self_le_mul_self h) 1

-- Move the two terms containing S to the same side, without signed subtraction.
private theorem split_eq {P Q R S : ℕ} (hle : P ≤ Q)
    (h : (P + S) * Q * R = (Q + R) * P * S) :
    P * Q * R + S * ((Q - P) * R) = S * (P * Q) := by
  apply Nat.add_right_cancel (m := S * (P * R))
  calc
    _ = P * Q * R + S * (((Q - P) + P) * R) := by ring
    _ = (P + S) * Q * R := by rw [Nat.sub_add_cancel hle]; ring
    _ = (Q + R) * P * S := h
    _ = _ := by ring

private theorem ordered {p s q r : ℕ}
    (hp : 14 ≤ p) (hs : 14 ≤ s) (hle : p ≤ q) (hqr : q ≤ r) (hmax : p ≤ 600)
    (ep : Even p) (eq : Even q) (er : Even r) (h : balance p s q r) :
    p = q ∧ s = r := by
  have hP := den_pos hp
  have hQ := den_pos (hp.trans hle)
  have hR := den_pos ((hp.trans hle).trans hqr)
  have he := split_eq (den_mono hle) (S := den s) (R := den r) h
  rcases hle.eq_or_lt with heq | hpq
  · subst q
    rw [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_comm (den s)] at he
    have hr := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP hP) he
    have hS := den_pos hs
    refine ⟨rfl, Nat.mul_self_inj.mp ?_⟩
    unfold den at hr hS hR
    omega
  have hPQ : den p < den q := by
    have hlt := Nat.mul_self_lt_mul_self hpq
    unfold den at hP ⊢
    omega
  have ht : (den q - den p) * den r < den p * den q := by
    by_contra! hle'
    have := Nat.mul_le_mul_left (den s) hle'
    have := Nat.mul_pos (Nat.mul_pos hP hQ) hR
    omega
  have hcert : den p * den q * den r =
      den s * (den p * den q - (den q - den p) * den r) := by
    rw [Nat.mul_sub, ← he, Nat.add_sub_cancel]
  have h2 : den q < 2 * den p := by
    by_contra! hlarge
    exact ht.not_ge (Nat.mul_le_mul (by omega) (den_mono hqr))
  have hbound : q ≤ 848 := by
    by_contra! hg
    have hu := den_mono hmax
    have hl := den_mono (show 849 ≤ q by omega)
    norm_num [den] at hu hl h2
    omega
  obtain ⟨i, rfl⟩ := even_iff_two_dvd.mp ep
  obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp eq
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp er
  exact (no_square hs ht hcert (row_spec (i := i) (j := j) (k := k)
    (checked (by omega) (by omega)) (by omega) (by omega) (by omega) h2 hPQ ht)).elim

private theorem sort_balance (a b c d : ℕ) :
    balance (min a b) (max a b) (min c d) (max c d) ↔ balance a b c d := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp [balance, hab, hcd, add_comm, mul_assoc, mul_comm, mul_left_comm]

private theorem sort_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (min a b) ∧ Even (max a b) := by
  rcases le_total a b with hab | hab <;> simp [hab, ha, hb]

private theorem sum_den {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    a ^ 2 + b ^ 2 - 2 = den a + den b := by
  have ha' := den_pos ha
  have hb' := den_pos hb
  unfold den at *
  rw [pow_two, pow_two]
  omega

end SmallEven

open SmallEven in
theorem OMA.solution : OMA.R_mo_347464_R1_H2_R1_H2_R1.H1 := by
  intro a b c d _ hmax ha hb hc hd ea eb ec ed h
  rw [sum_den ha hb, sum_den hc hd] at h
  simp only [pow_two] at h
  have hsort := (sort_balance a b c d).mpr h
  obtain ⟨e₁, e₂⟩ := sort_even ea eb
  obtain ⟨e₃, e₄⟩ := sort_even ec ed
  have hab := (min_le_left a b).trans (le_max_left a b)
  have hcd := (min_le_left c d).trans (le_max_left c d)
  have hu := (min_le_left a b).trans hmax
  have same : min a b = min c d ∧ max a b = max c d := by
    rcases le_total (min a b) (min c d) with hle | hle
    · exact ordered (le_min ha hb) (ha.trans (le_max_left ..)) hle hcd hu e₁ e₃ e₄ hsort
    · obtain ⟨h₁, h₂⟩ := ordered (le_min hc hd) (hc.trans (le_max_left c d))
        hle hab (hle.trans hu) e₃ e₁ e₂ (Eq.symm hsort)
      exact ⟨h₁.symm, h₂.symm⟩
  clear * - same
  omega
