import OMAReductions.R_oeis_a358074_R2_H1_R1_H2_R1
-- Credit: @SultanovIlnur

namespace OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1

def fm (r : ℕ) : ℕ → ℕ
  | 0 => 1 % r
  | n + 1 => (n + 1) * fm r n % r

theorem fm_eq (r n : ℕ) : fm r n = n.factorial % r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fm, ih, Nat.factorial_succ, Nat.mul_mod_mod]

def ns (r c d : ℕ) : ℕ → Bool
  | 0 => true
  | y + 1 => ((y * y + c) % r != d) && ns r c d y

theorem ns_spec (r c d : ℕ) : ∀ n, ns r c d n = true → ∀ y < n, (y * y + c) % r ≠ d := by
  intro n
  induction n with
  | zero => intro _ y hy; omega
  | succ n ih =>
    intro h y hy
    simp only [ns, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | hy
    · exact ih h.2 y hy
    · subst hy; exact h.1

theorem sqmod (x c r : ℕ) : (x % r * (x % r) + c % r) % r = (x ^ 2 + c) % r := by
  have hx := Nat.mod_modEq x r
  have hc := Nat.mod_modEq c r
  rw [pow_two]; exact (hx.mul hx).add hc

theorem big (i x l q : ℕ) (hq0 : 0 < q) (hql : q ≤ l) (hq : ns q (fm q i) 0 q = true)
    (h : x ^ 2 + i.factorial = l.factorial) : False := by
  rw [fm_eq] at hq
  have h1 : (x ^ 2 + i.factorial) % q = 0 := by
    rw [h]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hq0 hql)
  exact ns_spec _ _ _ _ hq (x % q) (Nat.mod_lt _ hq0) (by rw [sqmod]; exact h1)

theorem small (i x l r : ℕ) (hr0 : 0 < r) (hr : ns r (fm r i) (fm r l) r = true)
    (h : x ^ 2 + i.factorial = l.factorial) : False := by
  rw [fm_eq, fm_eq] at hr
  exact ns_spec _ _ _ _ hr (x % r) (Nat.mod_lt _ hr0) (by rw [sqmod, h])

theorem pc (l p : ℕ) (hp : p.Prime) (h1 : 2 * p ≤ l) (h2 : l < 2 * p + 3)
    (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l) : False := by
  have := hc p hp h1
  omega

theorem c301 (x l : ℕ) (hl : 301 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (301 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 311 with hl2 | hl2
  · interval_cases l
    · exact small 301 x 307 311 (by norm_num) (by decide +kernel) h
    · exact small 301 x 308 311 (by norm_num) (by decide +kernel) h
    · exact small 301 x 309 313 (by norm_num) (by decide +kernel) h
    · exact small 301 x 310 313 (by norm_num) (by decide +kernel) h
  · exact big 301 x l 311 (by norm_num) hl2 (by decide +kernel) h

theorem c302 (x l : ℕ) (hl : 302 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (302 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 313 with hl2 | hl2
  · interval_cases l
    · exact small 302 x 308 331 (by norm_num) (by decide +kernel) h
    · exact small 302 x 309 311 (by norm_num) (by decide +kernel) h
    · exact small 302 x 310 311 (by norm_num) (by decide +kernel) h
    · exact small 302 x 311 313 (by norm_num) (by decide +kernel) h
    · exact small 302 x 312 317 (by norm_num) (by decide +kernel) h
  · exact big 302 x l 313 (by norm_num) hl2 (by decide +kernel) h

theorem c303 (x l : ℕ) (hl : 303 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (303 : ℕ).factorial = l.factorial) : False := by
  exact big 303 x l 307 (by norm_num) (by omega) (by decide +kernel) h

theorem c304 (x l : ℕ) (hl : 304 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (304 : ℕ).factorial = l.factorial) : False := by
  exact big 304 x l 307 (by norm_num) (by omega) (by decide +kernel) h

theorem c305 (x l : ℕ) (hl : 305 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (305 : ℕ).factorial = l.factorial) : False := by
  exact big 305 x l 307 (by norm_num) (by omega) (by decide +kernel) h

theorem c306 (x l : ℕ) (hl : 306 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (306 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 313 with hl2 | hl2
  · interval_cases l
    · exact small 306 x 312 331 (by norm_num) (by decide +kernel) h
  · exact big 306 x l 313 (by norm_num) hl2 (by decide +kernel) h

theorem c307 (x l : ℕ) (hl : 307 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (307 : ℕ).factorial = l.factorial) : False := by
  exact big 307 x l 311 (by norm_num) (by omega) (by decide +kernel) h

theorem c308 (x l : ℕ) (hl : 308 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (308 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact pc 314 157 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 315 157 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 316 157 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 308 x 317 347 (by norm_num) (by decide +kernel) h
    · exact small 308 x 318 331 (by norm_num) (by decide +kernel) h
    · exact small 308 x 319 331 (by norm_num) (by decide +kernel) h
    · exact small 308 x 320 331 (by norm_num) (by decide +kernel) h
    · exact small 308 x 321 337 (by norm_num) (by decide +kernel) h
    · exact small 308 x 322 347 (by norm_num) (by decide +kernel) h
    · exact small 308 x 323 347 (by norm_num) (by decide +kernel) h
    · exact small 308 x 324 331 (by norm_num) (by decide +kernel) h
    · exact small 308 x 325 347 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 308 x 329 359 (by norm_num) (by decide +kernel) h
    · exact small 308 x 330 347 (by norm_num) (by decide +kernel) h
    · exact small 308 x 331 347 (by norm_num) (by decide +kernel) h
    · exact small 308 x 332 337 (by norm_num) (by decide +kernel) h
    · exact small 308 x 333 347 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 308 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c309 (x l : ℕ) (hl : 309 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (309 : ℕ).factorial = l.factorial) : False := by
  exact big 309 x l 311 (by norm_num) (by omega) (by decide +kernel) h

theorem c310 (x l : ℕ) (hl : 310 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (310 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 317 with hl2 | hl2
  · interval_cases l
    · exact pc 316 157 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 310 x l 317 (by norm_num) hl2 (by decide +kernel) h

theorem c311 (x l : ℕ) (hl : 311 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (311 : ℕ).factorial = l.factorial) : False := by
  exact big 311 x l 317 (by norm_num) (by omega) (by decide +kernel) h

theorem c312 (x l : ℕ) (hl : 312 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (312 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 312 x 318 331 (by norm_num) (by decide +kernel) h
    · exact small 312 x 319 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 320 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 321 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 322 331 (by norm_num) (by decide +kernel) h
    · exact small 312 x 323 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 324 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 325 331 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 312 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 312 x 330 347 (by norm_num) (by decide +kernel) h
    · exact small 312 x 331 349 (by norm_num) (by decide +kernel) h
    · exact small 312 x 332 349 (by norm_num) (by decide +kernel) h
    · exact small 312 x 333 337 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 312 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c313 (x l : ℕ) (hl : 313 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (313 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 313 x 319 347 (by norm_num) (by decide +kernel) h
    · exact small 313 x 320 347 (by norm_num) (by decide +kernel) h
    · exact small 313 x 321 331 (by norm_num) (by decide +kernel) h
    · exact small 313 x 322 331 (by norm_num) (by decide +kernel) h
    · exact small 313 x 323 347 (by norm_num) (by decide +kernel) h
    · exact small 313 x 324 347 (by norm_num) (by decide +kernel) h
    · exact small 313 x 325 337 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 313 x 329 331 (by norm_num) (by decide +kernel) h
    · exact small 313 x 330 331 (by norm_num) (by decide +kernel) h
    · exact small 313 x 331 347 (by norm_num) (by decide +kernel) h
    · exact small 313 x 332 359 (by norm_num) (by decide +kernel) h
    · exact small 313 x 333 337 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 313 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c314 (x l : ℕ) (hl : 314 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (314 : ℕ).factorial = l.factorial) : False := by
  exact big 314 x l 317 (by norm_num) (by omega) (by decide +kernel) h

theorem c315 (x l : ℕ) (hl : 315 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (315 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 315 x 321 337 (by norm_num) (by decide +kernel) h
    · exact small 315 x 322 331 (by norm_num) (by decide +kernel) h
    · exact small 315 x 323 331 (by norm_num) (by decide +kernel) h
    · exact small 315 x 324 337 (by norm_num) (by decide +kernel) h
    · exact small 315 x 325 337 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 315 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 315 x 330 337 (by norm_num) (by decide +kernel) h
    · exact small 315 x 331 359 (by norm_num) (by decide +kernel) h
    · exact small 315 x 332 359 (by norm_num) (by decide +kernel) h
    · exact small 315 x 333 347 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 315 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c316 (x l : ℕ) (hl : 316 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (316 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 316 x 322 331 (by norm_num) (by decide +kernel) h
    · exact small 316 x 323 337 (by norm_num) (by decide +kernel) h
    · exact small 316 x 324 353 (by norm_num) (by decide +kernel) h
    · exact small 316 x 325 331 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 316 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 316 x 330 347 (by norm_num) (by decide +kernel) h
    · exact small 316 x 331 347 (by norm_num) (by decide +kernel) h
    · exact small 316 x 332 347 (by norm_num) (by decide +kernel) h
    · exact small 316 x 333 347 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 316 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c317 (x l : ℕ) (hl : 317 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (317 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 331 with hl2 | hl2
  · interval_cases l
    · exact small 317 x 323 331 (by norm_num) (by decide +kernel) h
    · exact small 317 x 324 347 (by norm_num) (by decide +kernel) h
    · exact small 317 x 325 331 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 317 x 329 331 (by norm_num) (by decide +kernel) h
    · exact small 317 x 330 347 (by norm_num) (by decide +kernel) h
  · exact big 317 x l 331 (by norm_num) hl2 (by decide +kernel) h

theorem c318 (x l : ℕ) (hl : 318 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (318 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 331 with hl2 | hl2
  · interval_cases l
    · exact small 318 x 324 331 (by norm_num) (by decide +kernel) h
    · exact small 318 x 325 337 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 318 x 329 347 (by norm_num) (by decide +kernel) h
    · exact small 318 x 330 337 (by norm_num) (by decide +kernel) h
  · exact big 318 x l 331 (by norm_num) hl2 (by decide +kernel) h

theorem c319 (x l : ℕ) (hl : 319 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (319 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 331 with hl2 | hl2
  · interval_cases l
    · exact small 319 x 325 331 (by norm_num) (by decide +kernel) h
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 319 x 329 331 (by norm_num) (by decide +kernel) h
    · exact small 319 x 330 337 (by norm_num) (by decide +kernel) h
  · exact big 319 x l 331 (by norm_num) hl2 (by decide +kernel) h

theorem c320 (x l : ℕ) (hl : 320 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (320 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 331 with hl2 | hl2
  · interval_cases l
    · exact pc 326 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 320 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 320 x 330 337 (by norm_num) (by decide +kernel) h
  · exact big 320 x l 331 (by norm_num) hl2 (by decide +kernel) h

theorem c321 (x l : ℕ) (hl : 321 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (321 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 331 with hl2 | hl2
  · interval_cases l
    · exact pc 327 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 321 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 321 x 330 331 (by norm_num) (by decide +kernel) h
  · exact big 321 x l 331 (by norm_num) hl2 (by decide +kernel) h

theorem c322 (x l : ℕ) (hl : 322 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (322 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact pc 328 163 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 322 x 329 337 (by norm_num) (by decide +kernel) h
    · exact small 322 x 330 331 (by norm_num) (by decide +kernel) h
    · exact small 322 x 331 367 (by norm_num) (by decide +kernel) h
    · exact small 322 x 332 347 (by norm_num) (by decide +kernel) h
    · exact small 322 x 333 353 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 322 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c323 (x l : ℕ) (hl : 323 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (323 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 323 x 329 331 (by norm_num) (by decide +kernel) h
    · exact small 323 x 330 347 (by norm_num) (by decide +kernel) h
    · exact small 323 x 331 337 (by norm_num) (by decide +kernel) h
    · exact small 323 x 332 349 (by norm_num) (by decide +kernel) h
    · exact small 323 x 333 337 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 323 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c324 (x l : ℕ) (hl : 324 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (324 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact small 324 x 330 337 (by norm_num) (by decide +kernel) h
    · exact small 324 x 331 337 (by norm_num) (by decide +kernel) h
    · exact small 324 x 332 349 (by norm_num) (by decide +kernel) h
    · exact small 324 x 333 337 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 324 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c325 (x l : ℕ) (hl : 325 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (325 : ℕ).factorial = l.factorial) : False := by
  exact big 325 x l 331 (by norm_num) (by omega) (by decide +kernel) h

theorem c326 (x l : ℕ) (hl : 326 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (326 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 349 with hl2 | hl2
  · interval_cases l
    · exact small 326 x 332 337 (by norm_num) (by decide +kernel) h
    · exact small 326 x 333 337 (by norm_num) (by decide +kernel) h
    · exact pc 334 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 335 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 326 x 337 359 (by norm_num) (by decide +kernel) h
    · exact small 326 x 338 349 (by norm_num) (by decide +kernel) h
    · exact small 326 x 339 349 (by norm_num) (by decide +kernel) h
    · exact small 326 x 340 347 (by norm_num) (by decide +kernel) h
    · exact small 326 x 341 347 (by norm_num) (by decide +kernel) h
    · exact small 326 x 342 353 (by norm_num) (by decide +kernel) h
    · exact small 326 x 343 347 (by norm_num) (by decide +kernel) h
    · exact small 326 x 344 347 (by norm_num) (by decide +kernel) h
    · exact small 326 x 345 353 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 347 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 348 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 326 x l 349 (by norm_num) hl2 (by decide +kernel) h

theorem c327 (x l : ℕ) (hl : 327 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (327 : ℕ).factorial = l.factorial) : False := by
  exact big 327 x l 331 (by norm_num) (by omega) (by decide +kernel) h

theorem c328 (x l : ℕ) (hl : 328 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (328 : ℕ).factorial = l.factorial) : False := by
  exact big 328 x l 331 (by norm_num) (by omega) (by decide +kernel) h

theorem c329 (x l : ℕ) (hl : 329 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (329 : ℕ).factorial = l.factorial) : False := by
  exact big 329 x l 331 (by norm_num) (by omega) (by decide +kernel) h

theorem c330 (x l : ℕ) (hl : 330 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (330 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 337 with hl2 | hl2
  · interval_cases l
    · exact pc 336 167 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 330 x l 337 (by norm_num) hl2 (by decide +kernel) h

theorem c331 (x l : ℕ) (hl : 331 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (331 : ℕ).factorial = l.factorial) : False := by
  exact big 331 x l 337 (by norm_num) (by omega) (by decide +kernel) h

theorem c332 (x l : ℕ) (hl : 332 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (332 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact small 332 x 338 347 (by norm_num) (by decide +kernel) h
    · exact small 332 x 339 347 (by norm_num) (by decide +kernel) h
    · exact small 332 x 340 367 (by norm_num) (by decide +kernel) h
    · exact small 332 x 341 347 (by norm_num) (by decide +kernel) h
    · exact small 332 x 342 349 (by norm_num) (by decide +kernel) h
    · exact small 332 x 343 347 (by norm_num) (by decide +kernel) h
    · exact small 332 x 344 347 (by norm_num) (by decide +kernel) h
    · exact small 332 x 345 347 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 332 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c333 (x l : ℕ) (hl : 333 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (333 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 349 with hl2 | hl2
  · interval_cases l
    · exact small 333 x 339 347 (by norm_num) (by decide +kernel) h
    · exact small 333 x 340 349 (by norm_num) (by decide +kernel) h
    · exact small 333 x 341 347 (by norm_num) (by decide +kernel) h
    · exact small 333 x 342 353 (by norm_num) (by decide +kernel) h
    · exact small 333 x 343 349 (by norm_num) (by decide +kernel) h
    · exact small 333 x 344 353 (by norm_num) (by decide +kernel) h
    · exact small 333 x 345 349 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 347 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 348 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 333 x l 349 (by norm_num) hl2 (by decide +kernel) h

theorem c334 (x l : ℕ) (hl : 334 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (334 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact small 334 x 340 347 (by norm_num) (by decide +kernel) h
    · exact small 334 x 341 347 (by norm_num) (by decide +kernel) h
    · exact small 334 x 342 359 (by norm_num) (by decide +kernel) h
    · exact small 334 x 343 353 (by norm_num) (by decide +kernel) h
    · exact small 334 x 344 353 (by norm_num) (by decide +kernel) h
    · exact small 334 x 345 347 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 334 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c335 (x l : ℕ) (hl : 335 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (335 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 349 with hl2 | hl2
  · interval_cases l
    · exact small 335 x 341 347 (by norm_num) (by decide +kernel) h
    · exact small 335 x 342 359 (by norm_num) (by decide +kernel) h
    · exact small 335 x 343 347 (by norm_num) (by decide +kernel) h
    · exact small 335 x 344 347 (by norm_num) (by decide +kernel) h
    · exact small 335 x 345 347 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 347 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 348 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 335 x l 349 (by norm_num) hl2 (by decide +kernel) h

theorem c336 (x l : ℕ) (hl : 336 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (336 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact small 336 x 342 347 (by norm_num) (by decide +kernel) h
    · exact small 336 x 343 347 (by norm_num) (by decide +kernel) h
    · exact small 336 x 344 347 (by norm_num) (by decide +kernel) h
    · exact small 336 x 345 347 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 336 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c337 (x l : ℕ) (hl : 337 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (337 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 367 with hl2 | hl2
  · interval_cases l
    · exact small 337 x 343 353 (by norm_num) (by decide +kernel) h
    · exact small 337 x 344 347 (by norm_num) (by decide +kernel) h
    · exact small 337 x 345 349 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 347 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 348 173 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 337 x 349 353 (by norm_num) (by decide +kernel) h
    · exact small 337 x 350 359 (by norm_num) (by decide +kernel) h
    · exact small 337 x 351 373 (by norm_num) (by decide +kernel) h
    · exact small 337 x 352 353 (by norm_num) (by decide +kernel) h
    · exact small 337 x 353 373 (by norm_num) (by decide +kernel) h
    · exact small 337 x 354 367 (by norm_num) (by decide +kernel) h
    · exact small 337 x 355 373 (by norm_num) (by decide +kernel) h
    · exact small 337 x 356 359 (by norm_num) (by decide +kernel) h
    · exact small 337 x 357 359 (by norm_num) (by decide +kernel) h
    · exact pc 358 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 359 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 360 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 337 x 361 367 (by norm_num) (by decide +kernel) h
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 337 x 365 367 (by norm_num) (by decide +kernel) h
    · exact small 337 x 366 379 (by norm_num) (by decide +kernel) h
  · exact big 337 x l 367 (by norm_num) hl2 (by decide +kernel) h

theorem c338 (x l : ℕ) (hl : 338 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (338 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact small 338 x 344 367 (by norm_num) (by decide +kernel) h
    · exact small 338 x 345 349 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 338 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c339 (x l : ℕ) (hl : 339 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (339 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact small 339 x 345 349 (by norm_num) (by decide +kernel) h
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 339 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c340 (x l : ℕ) (hl : 340 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (340 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 347 with hl2 | hl2
  · interval_cases l
    · exact pc 346 173 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 340 x l 347 (by norm_num) hl2 (by decide +kernel) h

theorem c341 (x l : ℕ) (hl : 341 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (341 : ℕ).factorial = l.factorial) : False := by
  exact big 341 x l 347 (by norm_num) (by omega) (by decide +kernel) h

theorem c342 (x l : ℕ) (hl : 342 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (342 : ℕ).factorial = l.factorial) : False := by
  exact big 342 x l 347 (by norm_num) (by omega) (by decide +kernel) h

theorem c343 (x l : ℕ) (hl : 343 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (343 : ℕ).factorial = l.factorial) : False := by
  exact big 343 x l 349 (by norm_num) (by omega) (by decide +kernel) h

theorem c344 (x l : ℕ) (hl : 344 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (344 : ℕ).factorial = l.factorial) : False := by
  exact big 344 x l 347 (by norm_num) (by omega) (by decide +kernel) h

theorem c345 (x l : ℕ) (hl : 345 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (345 : ℕ).factorial = l.factorial) : False := by
  exact big 345 x l 347 (by norm_num) (by omega) (by decide +kernel) h

theorem c346 (x l : ℕ) (hl : 346 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (346 : ℕ).factorial = l.factorial) : False := by
  exact big 346 x l 349 (by norm_num) (by omega) (by decide +kernel) h

theorem c347 (x l : ℕ) (hl : 347 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (347 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 367 with hl2 | hl2
  · interval_cases l
    · exact small 347 x 353 359 (by norm_num) (by decide +kernel) h
    · exact small 347 x 354 359 (by norm_num) (by decide +kernel) h
    · exact small 347 x 355 359 (by norm_num) (by decide +kernel) h
    · exact small 347 x 356 359 (by norm_num) (by decide +kernel) h
    · exact small 347 x 357 359 (by norm_num) (by decide +kernel) h
    · exact pc 358 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 359 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 360 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 347 x 361 397 (by norm_num) (by decide +kernel) h
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 347 x 365 373 (by norm_num) (by decide +kernel) h
    · exact small 347 x 366 367 (by norm_num) (by decide +kernel) h
  · exact big 347 x l 367 (by norm_num) hl2 (by decide +kernel) h

theorem c348 (x l : ℕ) (hl : 348 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (348 : ℕ).factorial = l.factorial) : False := by
  exact big 348 x l 353 (by norm_num) (by omega) (by decide +kernel) h

theorem c349 (x l : ℕ) (hl : 349 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (349 : ℕ).factorial = l.factorial) : False := by
  exact big 349 x l 353 (by norm_num) (by omega) (by decide +kernel) h

theorem c350 (x l : ℕ) (hl : 350 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (350 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 359 with hl2 | hl2
  · interval_cases l
    · exact small 350 x 356 373 (by norm_num) (by decide +kernel) h
    · exact small 350 x 357 373 (by norm_num) (by decide +kernel) h
    · exact pc 358 179 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 350 x l 359 (by norm_num) hl2 (by decide +kernel) h

theorem c351 (x l : ℕ) (hl : 351 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (351 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 367 with hl2 | hl2
  · interval_cases l
    · exact small 351 x 357 383 (by norm_num) (by decide +kernel) h
    · exact pc 358 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 359 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 360 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 351 x 361 373 (by norm_num) (by decide +kernel) h
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 351 x 365 373 (by norm_num) (by decide +kernel) h
    · exact small 351 x 366 367 (by norm_num) (by decide +kernel) h
  · exact big 351 x l 367 (by norm_num) hl2 (by decide +kernel) h

theorem c352 (x l : ℕ) (hl : 352 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (352 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 379 with hl2 | hl2
  · interval_cases l
    · exact pc 358 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 359 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 360 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 352 x 361 367 (by norm_num) (by decide +kernel) h
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 352 x 365 397 (by norm_num) (by decide +kernel) h
    · exact small 352 x 366 367 (by norm_num) (by decide +kernel) h
    · exact small 352 x 367 383 (by norm_num) (by decide +kernel) h
    · exact small 352 x 368 373 (by norm_num) (by decide +kernel) h
    · exact small 352 x 369 379 (by norm_num) (by decide +kernel) h
    · exact small 352 x 370 379 (by norm_num) (by decide +kernel) h
    · exact small 352 x 371 383 (by norm_num) (by decide +kernel) h
    · exact small 352 x 372 373 (by norm_num) (by decide +kernel) h
    · exact small 352 x 373 383 (by norm_num) (by decide +kernel) h
    · exact small 352 x 374 397 (by norm_num) (by decide +kernel) h
    · exact small 352 x 375 383 (by norm_num) (by decide +kernel) h
    · exact small 352 x 376 389 (by norm_num) (by decide +kernel) h
    · exact small 352 x 377 383 (by norm_num) (by decide +kernel) h
    · exact small 352 x 378 379 (by norm_num) (by decide +kernel) h
  · exact big 352 x l 379 (by norm_num) hl2 (by decide +kernel) h

theorem c353 (x l : ℕ) (hl : 353 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (353 : ℕ).factorial = l.factorial) : False := by
  exact big 353 x l 359 (by norm_num) (by omega) (by decide +kernel) h

theorem c354 (x l : ℕ) (hl : 354 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (354 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 379 with hl2 | hl2
  · interval_cases l
    · exact pc 360 179 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 354 x 361 367 (by norm_num) (by decide +kernel) h
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 354 x 365 373 (by norm_num) (by decide +kernel) h
    · exact small 354 x 366 389 (by norm_num) (by decide +kernel) h
    · exact small 354 x 367 379 (by norm_num) (by decide +kernel) h
    · exact small 354 x 368 373 (by norm_num) (by decide +kernel) h
    · exact small 354 x 369 379 (by norm_num) (by decide +kernel) h
    · exact small 354 x 370 373 (by norm_num) (by decide +kernel) h
    · exact small 354 x 371 379 (by norm_num) (by decide +kernel) h
    · exact small 354 x 372 373 (by norm_num) (by decide +kernel) h
    · exact small 354 x 373 379 (by norm_num) (by decide +kernel) h
    · exact small 354 x 374 383 (by norm_num) (by decide +kernel) h
    · exact small 354 x 375 389 (by norm_num) (by decide +kernel) h
    · exact small 354 x 376 383 (by norm_num) (by decide +kernel) h
    · exact small 354 x 377 383 (by norm_num) (by decide +kernel) h
    · exact small 354 x 378 401 (by norm_num) (by decide +kernel) h
  · exact big 354 x l 379 (by norm_num) hl2 (by decide +kernel) h

theorem c355 (x l : ℕ) (hl : 355 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (355 : ℕ).factorial = l.factorial) : False := by
  exact big 355 x l 359 (by norm_num) (by omega) (by decide +kernel) h

theorem c356 (x l : ℕ) (hl : 356 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (356 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 373 with hl2 | hl2
  · interval_cases l
    · exact pc 362 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 363 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 356 x 365 367 (by norm_num) (by decide +kernel) h
    · exact small 356 x 366 367 (by norm_num) (by decide +kernel) h
    · exact small 356 x 367 379 (by norm_num) (by decide +kernel) h
    · exact small 356 x 368 383 (by norm_num) (by decide +kernel) h
    · exact small 356 x 369 373 (by norm_num) (by decide +kernel) h
    · exact small 356 x 370 373 (by norm_num) (by decide +kernel) h
    · exact small 356 x 371 383 (by norm_num) (by decide +kernel) h
    · exact small 356 x 372 379 (by norm_num) (by decide +kernel) h
  · exact big 356 x l 373 (by norm_num) hl2 (by decide +kernel) h

theorem c357 (x l : ℕ) (hl : 357 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (357 : ℕ).factorial = l.factorial) : False := by
  exact big 357 x l 359 (by norm_num) (by omega) (by decide +kernel) h

theorem c358 (x l : ℕ) (hl : 358 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (358 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 367 with hl2 | hl2
  · interval_cases l
    · exact pc 364 181 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 358 x 365 379 (by norm_num) (by decide +kernel) h
    · exact small 358 x 366 367 (by norm_num) (by decide +kernel) h
  · exact big 358 x l 367 (by norm_num) hl2 (by decide +kernel) h

theorem c359 (x l : ℕ) (hl : 359 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (359 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 373 with hl2 | hl2
  · interval_cases l
    · exact small 359 x 365 367 (by norm_num) (by decide +kernel) h
    · exact small 359 x 366 379 (by norm_num) (by decide +kernel) h
    · exact small 359 x 367 389 (by norm_num) (by decide +kernel) h
    · exact small 359 x 368 373 (by norm_num) (by decide +kernel) h
    · exact small 359 x 369 373 (by norm_num) (by decide +kernel) h
    · exact small 359 x 370 373 (by norm_num) (by decide +kernel) h
    · exact small 359 x 371 401 (by norm_num) (by decide +kernel) h
    · exact small 359 x 372 383 (by norm_num) (by decide +kernel) h
  · exact big 359 x l 373 (by norm_num) hl2 (by decide +kernel) h

theorem c360 (x l : ℕ) (hl : 360 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (360 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 367 with hl2 | hl2
  · interval_cases l
    · exact small 360 x 366 367 (by norm_num) (by decide +kernel) h
  · exact big 360 x l 367 (by norm_num) hl2 (by decide +kernel) h

theorem c361 (x l : ℕ) (hl : 361 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (361 : ℕ).factorial = l.factorial) : False := by
  exact big 361 x l 367 (by norm_num) (by omega) (by decide +kernel) h

theorem c362 (x l : ℕ) (hl : 362 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (362 : ℕ).factorial = l.factorial) : False := by
  exact big 362 x l 367 (by norm_num) (by omega) (by decide +kernel) h

theorem c363 (x l : ℕ) (hl : 363 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (363 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 389 with hl2 | hl2
  · interval_cases l
    · exact small 363 x 369 373 (by norm_num) (by decide +kernel) h
    · exact small 363 x 370 383 (by norm_num) (by decide +kernel) h
    · exact small 363 x 371 373 (by norm_num) (by decide +kernel) h
    · exact small 363 x 372 379 (by norm_num) (by decide +kernel) h
    · exact small 363 x 373 379 (by norm_num) (by decide +kernel) h
    · exact small 363 x 374 383 (by norm_num) (by decide +kernel) h
    · exact small 363 x 375 379 (by norm_num) (by decide +kernel) h
    · exact small 363 x 376 379 (by norm_num) (by decide +kernel) h
    · exact small 363 x 377 383 (by norm_num) (by decide +kernel) h
    · exact small 363 x 378 379 (by norm_num) (by decide +kernel) h
    · exact small 363 x 379 383 (by norm_num) (by decide +kernel) h
    · exact small 363 x 380 383 (by norm_num) (by decide +kernel) h
    · exact small 363 x 381 389 (by norm_num) (by decide +kernel) h
    · exact pc 382 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 383 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 384 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 363 x 385 389 (by norm_num) (by decide +kernel) h
    · exact pc 386 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 387 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 363 x l 389 (by norm_num) hl2 (by decide +kernel) h

theorem c364 (x l : ℕ) (hl : 364 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (364 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 383 with hl2 | hl2
  · interval_cases l
    · exact small 364 x 370 383 (by norm_num) (by decide +kernel) h
    · exact small 364 x 371 389 (by norm_num) (by decide +kernel) h
    · exact small 364 x 372 373 (by norm_num) (by decide +kernel) h
    · exact small 364 x 373 383 (by norm_num) (by decide +kernel) h
    · exact small 364 x 374 383 (by norm_num) (by decide +kernel) h
    · exact small 364 x 375 379 (by norm_num) (by decide +kernel) h
    · exact small 364 x 376 379 (by norm_num) (by decide +kernel) h
    · exact small 364 x 377 383 (by norm_num) (by decide +kernel) h
    · exact small 364 x 378 379 (by norm_num) (by decide +kernel) h
    · exact small 364 x 379 383 (by norm_num) (by decide +kernel) h
    · exact small 364 x 380 389 (by norm_num) (by decide +kernel) h
    · exact small 364 x 381 383 (by norm_num) (by decide +kernel) h
    · exact pc 382 191 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 364 x l 383 (by norm_num) hl2 (by decide +kernel) h

theorem c365 (x l : ℕ) (hl : 365 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (365 : ℕ).factorial = l.factorial) : False := by
  exact big 365 x l 367 (by norm_num) (by omega) (by decide +kernel) h

theorem c366 (x l : ℕ) (hl : 366 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (366 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 373 with hl2 | hl2
  · interval_cases l
    · exact small 366 x 372 373 (by norm_num) (by decide +kernel) h
  · exact big 366 x l 373 (by norm_num) hl2 (by decide +kernel) h

theorem c367 (x l : ℕ) (hl : 367 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (367 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 379 with hl2 | hl2
  · interval_cases l
    · exact small 367 x 373 389 (by norm_num) (by decide +kernel) h
    · exact small 367 x 374 379 (by norm_num) (by decide +kernel) h
    · exact small 367 x 375 379 (by norm_num) (by decide +kernel) h
    · exact small 367 x 376 383 (by norm_num) (by decide +kernel) h
    · exact small 367 x 377 379 (by norm_num) (by decide +kernel) h
    · exact small 367 x 378 379 (by norm_num) (by decide +kernel) h
  · exact big 367 x l 379 (by norm_num) hl2 (by decide +kernel) h

theorem c368 (x l : ℕ) (hl : 368 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (368 : ℕ).factorial = l.factorial) : False := by
  exact big 368 x l 373 (by norm_num) (by omega) (by decide +kernel) h

theorem c369 (x l : ℕ) (hl : 369 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (369 : ℕ).factorial = l.factorial) : False := by
  exact big 369 x l 373 (by norm_num) (by omega) (by decide +kernel) h

theorem c370 (x l : ℕ) (hl : 370 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (370 : ℕ).factorial = l.factorial) : False := by
  exact big 370 x l 373 (by norm_num) (by omega) (by decide +kernel) h

theorem c371 (x l : ℕ) (hl : 371 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (371 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 389 with hl2 | hl2
  · interval_cases l
    · exact small 371 x 377 383 (by norm_num) (by decide +kernel) h
    · exact small 371 x 378 383 (by norm_num) (by decide +kernel) h
    · exact small 371 x 379 397 (by norm_num) (by decide +kernel) h
    · exact small 371 x 380 383 (by norm_num) (by decide +kernel) h
    · exact small 371 x 381 389 (by norm_num) (by decide +kernel) h
    · exact pc 382 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 383 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 384 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 371 x 385 389 (by norm_num) (by decide +kernel) h
    · exact pc 386 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 387 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 371 x l 389 (by norm_num) hl2 (by decide +kernel) h

theorem c372 (x l : ℕ) (hl : 372 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (372 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 389 with hl2 | hl2
  · interval_cases l
    · exact small 372 x 378 389 (by norm_num) (by decide +kernel) h
    · exact small 372 x 379 383 (by norm_num) (by decide +kernel) h
    · exact small 372 x 380 383 (by norm_num) (by decide +kernel) h
    · exact small 372 x 381 383 (by norm_num) (by decide +kernel) h
    · exact pc 382 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 383 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 384 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 372 x 385 401 (by norm_num) (by decide +kernel) h
    · exact pc 386 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 387 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 372 x l 389 (by norm_num) hl2 (by decide +kernel) h

theorem c373 (x l : ℕ) (hl : 373 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (373 : ℕ).factorial = l.factorial) : False := by
  exact big 373 x l 379 (by norm_num) (by omega) (by decide +kernel) h

theorem c374 (x l : ℕ) (hl : 374 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (374 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 383 with hl2 | hl2
  · interval_cases l
    · exact small 374 x 380 397 (by norm_num) (by decide +kernel) h
    · exact small 374 x 381 401 (by norm_num) (by decide +kernel) h
    · exact pc 382 191 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 374 x l 383 (by norm_num) hl2 (by decide +kernel) h

theorem c375 (x l : ℕ) (hl : 375 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (375 : ℕ).factorial = l.factorial) : False := by
  exact big 375 x l 379 (by norm_num) (by omega) (by decide +kernel) h

theorem c376 (x l : ℕ) (hl : 376 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (376 : ℕ).factorial = l.factorial) : False := by
  exact big 376 x l 379 (by norm_num) (by omega) (by decide +kernel) h

theorem c377 (x l : ℕ) (hl : 377 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (377 : ℕ).factorial = l.factorial) : False := by
  exact big 377 x l 379 (by norm_num) (by omega) (by decide +kernel) h

theorem c378 (x l : ℕ) (hl : 378 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (378 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact pc 384 191 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 378 x 385 401 (by norm_num) (by decide +kernel) h
    · exact pc 386 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 387 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 378 x 389 401 (by norm_num) (by decide +kernel) h
    · exact small 378 x 390 397 (by norm_num) (by decide +kernel) h
    · exact small 378 x 391 397 (by norm_num) (by decide +kernel) h
    · exact small 378 x 392 401 (by norm_num) (by decide +kernel) h
    · exact small 378 x 393 397 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 378 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c379 (x l : ℕ) (hl : 379 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (379 : ℕ).factorial = l.factorial) : False := by
  exact big 379 x l 383 (by norm_num) (by omega) (by decide +kernel) h

theorem c380 (x l : ℕ) (hl : 380 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (380 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 389 with hl2 | hl2
  · interval_cases l
    · exact pc 386 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 387 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 380 x l 389 (by norm_num) hl2 (by decide +kernel) h

theorem c381 (x l : ℕ) (hl : 381 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (381 : ℕ).factorial = l.factorial) : False := by
  exact big 381 x l 383 (by norm_num) (by omega) (by decide +kernel) h

theorem c382 (x l : ℕ) (hl : 382 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (382 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 419 with hl2 | hl2
  · interval_cases l
    · exact pc 388 193 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 382 x 389 439 (by norm_num) (by decide +kernel) h
    · exact small 382 x 390 397 (by norm_num) (by decide +kernel) h
    · exact small 382 x 391 397 (by norm_num) (by decide +kernel) h
    · exact small 382 x 392 409 (by norm_num) (by decide +kernel) h
    · exact small 382 x 393 397 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 382 x 397 419 (by norm_num) (by decide +kernel) h
    · exact pc 398 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 399 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 400 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 382 x 401 421 (by norm_num) (by decide +kernel) h
    · exact small 382 x 402 409 (by norm_num) (by decide +kernel) h
    · exact small 382 x 403 421 (by norm_num) (by decide +kernel) h
    · exact small 382 x 404 421 (by norm_num) (by decide +kernel) h
    · exact small 382 x 405 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 406 421 (by norm_num) (by decide +kernel) h
    · exact small 382 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 382 x 408 443 (by norm_num) (by decide +kernel) h
    · exact small 382 x 409 421 (by norm_num) (by decide +kernel) h
    · exact small 382 x 410 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 411 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 412 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 414 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 382 x 418 443 (by norm_num) (by decide +kernel) h
  · exact big 382 x l 419 (by norm_num) hl2 (by decide +kernel) h

theorem c383 (x l : ℕ) (hl : 383 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (383 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact small 383 x 389 397 (by norm_num) (by decide +kernel) h
    · exact small 383 x 390 419 (by norm_num) (by decide +kernel) h
    · exact small 383 x 391 401 (by norm_num) (by decide +kernel) h
    · exact small 383 x 392 397 (by norm_num) (by decide +kernel) h
    · exact small 383 x 393 397 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 383 x 397 409 (by norm_num) (by decide +kernel) h
    · exact pc 398 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 399 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 400 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 383 x 401 409 (by norm_num) (by decide +kernel) h
    · exact small 383 x 402 419 (by norm_num) (by decide +kernel) h
    · exact small 383 x 403 409 (by norm_num) (by decide +kernel) h
    · exact small 383 x 404 431 (by norm_num) (by decide +kernel) h
    · exact small 383 x 405 431 (by norm_num) (by decide +kernel) h
    · exact small 383 x 406 419 (by norm_num) (by decide +kernel) h
    · exact small 383 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 383 x 408 409 (by norm_num) (by decide +kernel) h
  · exact big 383 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c384 (x l : ℕ) (hl : 384 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (384 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact small 384 x 390 397 (by norm_num) (by decide +kernel) h
    · exact small 384 x 391 397 (by norm_num) (by decide +kernel) h
    · exact small 384 x 392 419 (by norm_num) (by decide +kernel) h
    · exact small 384 x 393 401 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 384 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c385 (x l : ℕ) (hl : 385 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (385 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact small 385 x 391 397 (by norm_num) (by decide +kernel) h
    · exact small 385 x 392 397 (by norm_num) (by decide +kernel) h
    · exact small 385 x 393 397 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 385 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c386 (x l : ℕ) (hl : 386 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (386 : ℕ).factorial = l.factorial) : False := by
  exact big 386 x l 389 (by norm_num) (by omega) (by decide +kernel) h

theorem c387 (x l : ℕ) (hl : 387 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (387 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact small 387 x 393 401 (by norm_num) (by decide +kernel) h
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 387 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c388 (x l : ℕ) (hl : 388 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (388 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact pc 394 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 388 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c389 (x l : ℕ) (hl : 389 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (389 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact pc 395 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 389 x 397 401 (by norm_num) (by decide +kernel) h
    · exact pc 398 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 399 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 400 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 389 x 401 431 (by norm_num) (by decide +kernel) h
    · exact small 389 x 402 409 (by norm_num) (by decide +kernel) h
    · exact small 389 x 403 419 (by norm_num) (by decide +kernel) h
    · exact small 389 x 404 409 (by norm_num) (by decide +kernel) h
    · exact small 389 x 405 409 (by norm_num) (by decide +kernel) h
    · exact small 389 x 406 409 (by norm_num) (by decide +kernel) h
    · exact small 389 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 389 x 408 409 (by norm_num) (by decide +kernel) h
  · exact big 389 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c390 (x l : ℕ) (hl : 390 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (390 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 397 with hl2 | hl2
  · interval_cases l
    · exact pc 396 197 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 390 x l 397 (by norm_num) hl2 (by decide +kernel) h

theorem c391 (x l : ℕ) (hl : 391 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (391 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 431 with hl2 | hl2
  · interval_cases l
    · exact small 391 x 397 431 (by norm_num) (by decide +kernel) h
    · exact pc 398 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 399 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 400 199 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 391 x 401 409 (by norm_num) (by decide +kernel) h
    · exact small 391 x 402 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 403 421 (by norm_num) (by decide +kernel) h
    · exact small 391 x 404 409 (by norm_num) (by decide +kernel) h
    · exact small 391 x 405 409 (by norm_num) (by decide +kernel) h
    · exact small 391 x 406 409 (by norm_num) (by decide +kernel) h
    · exact small 391 x 407 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 408 409 (by norm_num) (by decide +kernel) h
    · exact small 391 x 409 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 410 433 (by norm_num) (by decide +kernel) h
    · exact small 391 x 411 421 (by norm_num) (by decide +kernel) h
    · exact small 391 x 412 431 (by norm_num) (by decide +kernel) h
    · exact small 391 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 414 439 (by norm_num) (by decide +kernel) h
    · exact small 391 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 416 433 (by norm_num) (by decide +kernel) h
    · exact small 391 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 391 x 418 443 (by norm_num) (by decide +kernel) h
    · exact small 391 x 419 421 (by norm_num) (by decide +kernel) h
    · exact small 391 x 420 433 (by norm_num) (by decide +kernel) h
    · exact small 391 x 421 433 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 391 x 425 431 (by norm_num) (by decide +kernel) h
    · exact small 391 x 426 439 (by norm_num) (by decide +kernel) h
    · exact small 391 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 391 x 428 433 (by norm_num) (by decide +kernel) h
    · exact small 391 x 429 433 (by norm_num) (by decide +kernel) h
    · exact small 391 x 430 439 (by norm_num) (by decide +kernel) h
  · exact big 391 x l 431 (by norm_num) hl2 (by decide +kernel) h

theorem c392 (x l : ℕ) (hl : 392 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (392 : ℕ).factorial = l.factorial) : False := by
  exact big 392 x l 397 (by norm_num) (by omega) (by decide +kernel) h

theorem c393 (x l : ℕ) (hl : 393 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (393 : ℕ).factorial = l.factorial) : False := by
  exact big 393 x l 397 (by norm_num) (by omega) (by decide +kernel) h

theorem c394 (x l : ℕ) (hl : 394 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (394 : ℕ).factorial = l.factorial) : False := by
  exact big 394 x l 397 (by norm_num) (by omega) (by decide +kernel) h

theorem c395 (x l : ℕ) (hl : 395 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (395 : ℕ).factorial = l.factorial) : False := by
  exact big 395 x l 401 (by norm_num) (by omega) (by decide +kernel) h

theorem c396 (x l : ℕ) (hl : 396 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (396 : ℕ).factorial = l.factorial) : False := by
  exact big 396 x l 401 (by norm_num) (by omega) (by decide +kernel) h

theorem c397 (x l : ℕ) (hl : 397 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (397 : ℕ).factorial = l.factorial) : False := by
  exact big 397 x l 401 (by norm_num) (by omega) (by decide +kernel) h

theorem c398 (x l : ℕ) (hl : 398 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (398 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact small 398 x 404 409 (by norm_num) (by decide +kernel) h
    · exact small 398 x 405 421 (by norm_num) (by decide +kernel) h
    · exact small 398 x 406 409 (by norm_num) (by decide +kernel) h
    · exact small 398 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 398 x 408 419 (by norm_num) (by decide +kernel) h
  · exact big 398 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c399 (x l : ℕ) (hl : 399 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (399 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact small 399 x 405 409 (by norm_num) (by decide +kernel) h
    · exact small 399 x 406 419 (by norm_num) (by decide +kernel) h
    · exact small 399 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 399 x 408 409 (by norm_num) (by decide +kernel) h
  · exact big 399 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c400 (x l : ℕ) (hl : 400 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (400 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact small 400 x 406 433 (by norm_num) (by decide +kernel) h
    · exact small 400 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 400 x 408 419 (by norm_num) (by decide +kernel) h
  · exact big 400 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c401 (x l : ℕ) (hl : 401 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (401 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 409 with hl2 | hl2
  · interval_cases l
    · exact small 401 x 407 409 (by norm_num) (by decide +kernel) h
    · exact small 401 x 408 409 (by norm_num) (by decide +kernel) h
  · exact big 401 x l 409 (by norm_num) hl2 (by decide +kernel) h

theorem c402 (x l : ℕ) (hl : 402 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (402 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 421 with hl2 | hl2
  · interval_cases l
    · exact small 402 x 408 409 (by norm_num) (by decide +kernel) h
    · exact small 402 x 409 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 410 421 (by norm_num) (by decide +kernel) h
    · exact small 402 x 411 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 412 421 (by norm_num) (by decide +kernel) h
    · exact small 402 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 414 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 415 457 (by norm_num) (by decide +kernel) h
    · exact small 402 x 416 421 (by norm_num) (by decide +kernel) h
    · exact small 402 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 418 419 (by norm_num) (by decide +kernel) h
    · exact small 402 x 419 421 (by norm_num) (by decide +kernel) h
    · exact small 402 x 420 443 (by norm_num) (by decide +kernel) h
  · exact big 402 x l 421 (by norm_num) hl2 (by decide +kernel) h

theorem c403 (x l : ℕ) (hl : 403 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (403 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 419 with hl2 | hl2
  · interval_cases l
    · exact small 403 x 409 433 (by norm_num) (by decide +kernel) h
    · exact small 403 x 410 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 411 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 412 433 (by norm_num) (by decide +kernel) h
    · exact small 403 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 414 431 (by norm_num) (by decide +kernel) h
    · exact small 403 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 403 x 418 419 (by norm_num) (by decide +kernel) h
  · exact big 403 x l 419 (by norm_num) hl2 (by decide +kernel) h

theorem c404 (x l : ℕ) (hl : 404 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (404 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 439 with hl2 | hl2
  · interval_cases l
    · exact small 404 x 410 421 (by norm_num) (by decide +kernel) h
    · exact small 404 x 411 457 (by norm_num) (by decide +kernel) h
    · exact small 404 x 412 419 (by norm_num) (by decide +kernel) h
    · exact small 404 x 413 449 (by norm_num) (by decide +kernel) h
    · exact small 404 x 414 419 (by norm_num) (by decide +kernel) h
    · exact small 404 x 415 421 (by norm_num) (by decide +kernel) h
    · exact small 404 x 416 421 (by norm_num) (by decide +kernel) h
    · exact small 404 x 417 433 (by norm_num) (by decide +kernel) h
    · exact small 404 x 418 419 (by norm_num) (by decide +kernel) h
    · exact small 404 x 419 431 (by norm_num) (by decide +kernel) h
    · exact small 404 x 420 421 (by norm_num) (by decide +kernel) h
    · exact small 404 x 421 443 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 404 x 425 433 (by norm_num) (by decide +kernel) h
    · exact small 404 x 426 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 404 x 428 461 (by norm_num) (by decide +kernel) h
    · exact small 404 x 429 433 (by norm_num) (by decide +kernel) h
    · exact small 404 x 430 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 431 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 432 457 (by norm_num) (by decide +kernel) h
    · exact small 404 x 433 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 434 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 435 443 (by norm_num) (by decide +kernel) h
    · exact small 404 x 436 443 (by norm_num) (by decide +kernel) h
    · exact small 404 x 437 439 (by norm_num) (by decide +kernel) h
    · exact small 404 x 438 439 (by norm_num) (by decide +kernel) h
  · exact big 404 x l 439 (by norm_num) hl2 (by decide +kernel) h

theorem c405 (x l : ℕ) (hl : 405 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (405 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 433 with hl2 | hl2
  · interval_cases l
    · exact small 405 x 411 421 (by norm_num) (by decide +kernel) h
    · exact small 405 x 412 463 (by norm_num) (by decide +kernel) h
    · exact small 405 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 405 x 414 419 (by norm_num) (by decide +kernel) h
    · exact small 405 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 405 x 416 421 (by norm_num) (by decide +kernel) h
    · exact small 405 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 405 x 418 443 (by norm_num) (by decide +kernel) h
    · exact small 405 x 419 421 (by norm_num) (by decide +kernel) h
    · exact small 405 x 420 433 (by norm_num) (by decide +kernel) h
    · exact small 405 x 421 449 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 405 x 425 439 (by norm_num) (by decide +kernel) h
    · exact small 405 x 426 431 (by norm_num) (by decide +kernel) h
    · exact small 405 x 427 433 (by norm_num) (by decide +kernel) h
    · exact small 405 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 405 x 429 431 (by norm_num) (by decide +kernel) h
    · exact small 405 x 430 431 (by norm_num) (by decide +kernel) h
    · exact small 405 x 431 449 (by norm_num) (by decide +kernel) h
    · exact small 405 x 432 439 (by norm_num) (by decide +kernel) h
  · exact big 405 x l 433 (by norm_num) hl2 (by decide +kernel) h

theorem c406 (x l : ℕ) (hl : 406 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (406 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 419 with hl2 | hl2
  · interval_cases l
    · exact small 406 x 412 431 (by norm_num) (by decide +kernel) h
    · exact small 406 x 413 419 (by norm_num) (by decide +kernel) h
    · exact small 406 x 414 421 (by norm_num) (by decide +kernel) h
    · exact small 406 x 415 421 (by norm_num) (by decide +kernel) h
    · exact small 406 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 406 x 417 431 (by norm_num) (by decide +kernel) h
    · exact small 406 x 418 419 (by norm_num) (by decide +kernel) h
  · exact big 406 x l 419 (by norm_num) hl2 (by decide +kernel) h

theorem c407 (x l : ℕ) (hl : 407 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (407 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 421 with hl2 | hl2
  · interval_cases l
    · exact small 407 x 413 433 (by norm_num) (by decide +kernel) h
    · exact small 407 x 414 421 (by norm_num) (by decide +kernel) h
    · exact small 407 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 407 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 407 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 407 x 418 431 (by norm_num) (by decide +kernel) h
    · exact small 407 x 419 431 (by norm_num) (by decide +kernel) h
    · exact small 407 x 420 421 (by norm_num) (by decide +kernel) h
  · exact big 407 x l 421 (by norm_num) hl2 (by decide +kernel) h

theorem c408 (x l : ℕ) (hl : 408 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (408 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 431 with hl2 | hl2
  · interval_cases l
    · exact small 408 x 414 431 (by norm_num) (by decide +kernel) h
    · exact small 408 x 415 419 (by norm_num) (by decide +kernel) h
    · exact small 408 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 408 x 417 421 (by norm_num) (by decide +kernel) h
    · exact small 408 x 418 419 (by norm_num) (by decide +kernel) h
    · exact small 408 x 419 421 (by norm_num) (by decide +kernel) h
    · exact small 408 x 420 421 (by norm_num) (by decide +kernel) h
    · exact small 408 x 421 431 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 408 x 425 439 (by norm_num) (by decide +kernel) h
    · exact small 408 x 426 433 (by norm_num) (by decide +kernel) h
    · exact small 408 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 408 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 408 x 429 439 (by norm_num) (by decide +kernel) h
    · exact small 408 x 430 431 (by norm_num) (by decide +kernel) h
  · exact big 408 x l 431 (by norm_num) hl2 (by decide +kernel) h

theorem c409 (x l : ℕ) (hl : 409 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (409 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 433 with hl2 | hl2
  · interval_cases l
    · exact small 409 x 415 431 (by norm_num) (by decide +kernel) h
    · exact small 409 x 416 419 (by norm_num) (by decide +kernel) h
    · exact small 409 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 409 x 418 421 (by norm_num) (by decide +kernel) h
    · exact small 409 x 419 431 (by norm_num) (by decide +kernel) h
    · exact small 409 x 420 461 (by norm_num) (by decide +kernel) h
    · exact small 409 x 421 439 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 409 x 425 431 (by norm_num) (by decide +kernel) h
    · exact small 409 x 426 439 (by norm_num) (by decide +kernel) h
    · exact small 409 x 427 439 (by norm_num) (by decide +kernel) h
    · exact small 409 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 409 x 429 443 (by norm_num) (by decide +kernel) h
    · exact small 409 x 430 439 (by norm_num) (by decide +kernel) h
    · exact small 409 x 431 433 (by norm_num) (by decide +kernel) h
    · exact small 409 x 432 433 (by norm_num) (by decide +kernel) h
  · exact big 409 x l 433 (by norm_num) hl2 (by decide +kernel) h

theorem c410 (x l : ℕ) (hl : 410 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (410 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 419 with hl2 | hl2
  · interval_cases l
    · exact small 410 x 416 431 (by norm_num) (by decide +kernel) h
    · exact small 410 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 410 x 418 419 (by norm_num) (by decide +kernel) h
  · exact big 410 x l 419 (by norm_num) hl2 (by decide +kernel) h

theorem c411 (x l : ℕ) (hl : 411 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (411 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 419 with hl2 | hl2
  · interval_cases l
    · exact small 411 x 417 419 (by norm_num) (by decide +kernel) h
    · exact small 411 x 418 419 (by norm_num) (by decide +kernel) h
  · exact big 411 x l 419 (by norm_num) hl2 (by decide +kernel) h

theorem c412 (x l : ℕ) (hl : 412 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (412 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 421 with hl2 | hl2
  · interval_cases l
    · exact small 412 x 418 419 (by norm_num) (by decide +kernel) h
    · exact small 412 x 419 443 (by norm_num) (by decide +kernel) h
    · exact small 412 x 420 421 (by norm_num) (by decide +kernel) h
  · exact big 412 x l 421 (by norm_num) hl2 (by decide +kernel) h

theorem c413 (x l : ℕ) (hl : 413 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (413 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 431 with hl2 | hl2
  · interval_cases l
    · exact small 413 x 419 421 (by norm_num) (by decide +kernel) h
    · exact small 413 x 420 457 (by norm_num) (by decide +kernel) h
    · exact small 413 x 421 431 (by norm_num) (by decide +kernel) h
    · exact pc 422 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 423 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 424 211 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 413 x 425 433 (by norm_num) (by decide +kernel) h
    · exact small 413 x 426 433 (by norm_num) (by decide +kernel) h
    · exact small 413 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 413 x 428 439 (by norm_num) (by decide +kernel) h
    · exact small 413 x 429 433 (by norm_num) (by decide +kernel) h
    · exact small 413 x 430 431 (by norm_num) (by decide +kernel) h
  · exact big 413 x l 431 (by norm_num) hl2 (by decide +kernel) h

theorem c414 (x l : ℕ) (hl : 414 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (414 : ℕ).factorial = l.factorial) : False := by
  exact big 414 x l 419 (by norm_num) (by omega) (by decide +kernel) h

theorem c415 (x l : ℕ) (hl : 415 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (415 : ℕ).factorial = l.factorial) : False := by
  exact big 415 x l 421 (by norm_num) (by omega) (by decide +kernel) h

theorem c416 (x l : ℕ) (hl : 416 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (416 : ℕ).factorial = l.factorial) : False := by
  exact big 416 x l 419 (by norm_num) (by omega) (by decide +kernel) h

theorem c417 (x l : ℕ) (hl : 417 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (417 : ℕ).factorial = l.factorial) : False := by
  exact big 417 x l 419 (by norm_num) (by omega) (by decide +kernel) h

theorem c418 (x l : ℕ) (hl : 418 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (418 : ℕ).factorial = l.factorial) : False := by
  exact big 418 x l 421 (by norm_num) (by omega) (by decide +kernel) h

theorem c419 (x l : ℕ) (hl : 419 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (419 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 433 with hl2 | hl2
  · interval_cases l
    · exact small 419 x 425 431 (by norm_num) (by decide +kernel) h
    · exact small 419 x 426 443 (by norm_num) (by decide +kernel) h
    · exact small 419 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 419 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 419 x 429 431 (by norm_num) (by decide +kernel) h
    · exact small 419 x 430 431 (by norm_num) (by decide +kernel) h
    · exact small 419 x 431 433 (by norm_num) (by decide +kernel) h
    · exact small 419 x 432 449 (by norm_num) (by decide +kernel) h
  · exact big 419 x l 433 (by norm_num) hl2 (by decide +kernel) h

theorem c420 (x l : ℕ) (hl : 420 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (420 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 431 with hl2 | hl2
  · interval_cases l
    · exact small 420 x 426 431 (by norm_num) (by decide +kernel) h
    · exact small 420 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 420 x 428 443 (by norm_num) (by decide +kernel) h
    · exact small 420 x 429 431 (by norm_num) (by decide +kernel) h
    · exact small 420 x 430 431 (by norm_num) (by decide +kernel) h
  · exact big 420 x l 431 (by norm_num) hl2 (by decide +kernel) h

theorem c421 (x l : ℕ) (hl : 421 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (421 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 433 with hl2 | hl2
  · interval_cases l
    · exact small 421 x 427 431 (by norm_num) (by decide +kernel) h
    · exact small 421 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 421 x 429 433 (by norm_num) (by decide +kernel) h
    · exact small 421 x 430 433 (by norm_num) (by decide +kernel) h
    · exact small 421 x 431 443 (by norm_num) (by decide +kernel) h
    · exact small 421 x 432 443 (by norm_num) (by decide +kernel) h
  · exact big 421 x l 433 (by norm_num) hl2 (by decide +kernel) h

theorem c422 (x l : ℕ) (hl : 422 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (422 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 431 with hl2 | hl2
  · interval_cases l
    · exact small 422 x 428 431 (by norm_num) (by decide +kernel) h
    · exact small 422 x 429 431 (by norm_num) (by decide +kernel) h
    · exact small 422 x 430 449 (by norm_num) (by decide +kernel) h
  · exact big 422 x l 431 (by norm_num) hl2 (by decide +kernel) h

theorem c423 (x l : ℕ) (hl : 423 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (423 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 439 with hl2 | hl2
  · interval_cases l
    · exact small 423 x 429 431 (by norm_num) (by decide +kernel) h
    · exact small 423 x 430 433 (by norm_num) (by decide +kernel) h
    · exact small 423 x 431 443 (by norm_num) (by decide +kernel) h
    · exact small 423 x 432 439 (by norm_num) (by decide +kernel) h
    · exact small 423 x 433 439 (by norm_num) (by decide +kernel) h
    · exact small 423 x 434 443 (by norm_num) (by decide +kernel) h
    · exact small 423 x 435 449 (by norm_num) (by decide +kernel) h
    · exact small 423 x 436 439 (by norm_num) (by decide +kernel) h
    · exact small 423 x 437 439 (by norm_num) (by decide +kernel) h
    · exact small 423 x 438 439 (by norm_num) (by decide +kernel) h
  · exact big 423 x l 439 (by norm_num) hl2 (by decide +kernel) h

theorem c424 (x l : ℕ) (hl : 424 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (424 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 439 with hl2 | hl2
  · interval_cases l
    · exact small 424 x 430 431 (by norm_num) (by decide +kernel) h
    · exact small 424 x 431 439 (by norm_num) (by decide +kernel) h
    · exact small 424 x 432 439 (by norm_num) (by decide +kernel) h
    · exact small 424 x 433 439 (by norm_num) (by decide +kernel) h
    · exact small 424 x 434 439 (by norm_num) (by decide +kernel) h
    · exact small 424 x 435 443 (by norm_num) (by decide +kernel) h
    · exact small 424 x 436 449 (by norm_num) (by decide +kernel) h
    · exact small 424 x 437 443 (by norm_num) (by decide +kernel) h
    · exact small 424 x 438 457 (by norm_num) (by decide +kernel) h
  · exact big 424 x l 439 (by norm_num) hl2 (by decide +kernel) h

theorem c425 (x l : ℕ) (hl : 425 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (425 : ℕ).factorial = l.factorial) : False := by
  exact big 425 x l 431 (by norm_num) (by omega) (by decide +kernel) h

theorem c426 (x l : ℕ) (hl : 426 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (426 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 433 with hl2 | hl2
  · interval_cases l
    · exact small 426 x 432 433 (by norm_num) (by decide +kernel) h
  · exact big 426 x l 433 (by norm_num) hl2 (by decide +kernel) h

theorem c427 (x l : ℕ) (hl : 427 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (427 : ℕ).factorial = l.factorial) : False := by
  exact big 427 x l 431 (by norm_num) (by omega) (by decide +kernel) h

theorem c428 (x l : ℕ) (hl : 428 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (428 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 449 with hl2 | hl2
  · interval_cases l
    · exact small 428 x 434 443 (by norm_num) (by decide +kernel) h
    · exact small 428 x 435 439 (by norm_num) (by decide +kernel) h
    · exact small 428 x 436 449 (by norm_num) (by decide +kernel) h
    · exact small 428 x 437 439 (by norm_num) (by decide +kernel) h
    · exact small 428 x 438 439 (by norm_num) (by decide +kernel) h
    · exact small 428 x 439 449 (by norm_num) (by decide +kernel) h
    · exact small 428 x 440 443 (by norm_num) (by decide +kernel) h
    · exact small 428 x 441 443 (by norm_num) (by decide +kernel) h
    · exact small 428 x 442 449 (by norm_num) (by decide +kernel) h
    · exact small 428 x 443 449 (by norm_num) (by decide +kernel) h
    · exact small 428 x 444 449 (by norm_num) (by decide +kernel) h
    · exact small 428 x 445 449 (by norm_num) (by decide +kernel) h
    · exact pc 446 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 447 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 448 223 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 428 x l 449 (by norm_num) hl2 (by decide +kernel) h

theorem c429 (x l : ℕ) (hl : 429 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (429 : ℕ).factorial = l.factorial) : False := by
  exact big 429 x l 431 (by norm_num) (by omega) (by decide +kernel) h

theorem c430 (x l : ℕ) (hl : 430 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (430 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact small 430 x 436 463 (by norm_num) (by decide +kernel) h
    · exact small 430 x 437 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 438 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 439 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 440 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 441 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 442 443 (by norm_num) (by decide +kernel) h
    · exact small 430 x 443 449 (by norm_num) (by decide +kernel) h
    · exact small 430 x 444 449 (by norm_num) (by decide +kernel) h
    · exact small 430 x 445 449 (by norm_num) (by decide +kernel) h
    · exact pc 446 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 447 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 448 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 430 x 449 463 (by norm_num) (by decide +kernel) h
    · exact small 430 x 450 461 (by norm_num) (by decide +kernel) h
    · exact small 430 x 451 467 (by norm_num) (by decide +kernel) h
    · exact small 430 x 452 457 (by norm_num) (by decide +kernel) h
    · exact small 430 x 453 457 (by norm_num) (by decide +kernel) h
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 430 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c431 (x l : ℕ) (hl : 431 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (431 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 439 with hl2 | hl2
  · interval_cases l
    · exact small 431 x 437 439 (by norm_num) (by decide +kernel) h
    · exact small 431 x 438 439 (by norm_num) (by decide +kernel) h
  · exact big 431 x l 439 (by norm_num) hl2 (by decide +kernel) h

theorem c432 (x l : ℕ) (hl : 432 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (432 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 443 with hl2 | hl2
  · interval_cases l
    · exact small 432 x 438 439 (by norm_num) (by decide +kernel) h
    · exact small 432 x 439 443 (by norm_num) (by decide +kernel) h
    · exact small 432 x 440 467 (by norm_num) (by decide +kernel) h
    · exact small 432 x 441 443 (by norm_num) (by decide +kernel) h
    · exact small 432 x 442 449 (by norm_num) (by decide +kernel) h
  · exact big 432 x l 443 (by norm_num) hl2 (by decide +kernel) h

theorem c433 (x l : ℕ) (hl : 433 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (433 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 449 with hl2 | hl2
  · interval_cases l
    · exact small 433 x 439 443 (by norm_num) (by decide +kernel) h
    · exact small 433 x 440 463 (by norm_num) (by decide +kernel) h
    · exact small 433 x 441 443 (by norm_num) (by decide +kernel) h
    · exact small 433 x 442 449 (by norm_num) (by decide +kernel) h
    · exact small 433 x 443 449 (by norm_num) (by decide +kernel) h
    · exact small 433 x 444 457 (by norm_num) (by decide +kernel) h
    · exact small 433 x 445 449 (by norm_num) (by decide +kernel) h
    · exact pc 446 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 447 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 448 223 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 433 x l 449 (by norm_num) hl2 (by decide +kernel) h

theorem c434 (x l : ℕ) (hl : 434 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (434 : ℕ).factorial = l.factorial) : False := by
  exact big 434 x l 439 (by norm_num) (by omega) (by decide +kernel) h

theorem c435 (x l : ℕ) (hl : 435 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (435 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 443 with hl2 | hl2
  · interval_cases l
    · exact small 435 x 441 457 (by norm_num) (by decide +kernel) h
    · exact small 435 x 442 443 (by norm_num) (by decide +kernel) h
  · exact big 435 x l 443 (by norm_num) hl2 (by decide +kernel) h

theorem c436 (x l : ℕ) (hl : 436 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (436 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 443 with hl2 | hl2
  · interval_cases l
    · exact small 436 x 442 443 (by norm_num) (by decide +kernel) h
  · exact big 436 x l 443 (by norm_num) hl2 (by decide +kernel) h

theorem c437 (x l : ℕ) (hl : 437 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (437 : ℕ).factorial = l.factorial) : False := by
  exact big 437 x l 439 (by norm_num) (by omega) (by decide +kernel) h

theorem c438 (x l : ℕ) (hl : 438 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (438 : ℕ).factorial = l.factorial) : False := by
  exact big 438 x l 443 (by norm_num) (by omega) (by decide +kernel) h

theorem c439 (x l : ℕ) (hl : 439 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (439 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact small 439 x 445 449 (by norm_num) (by decide +kernel) h
    · exact pc 446 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 447 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 448 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 439 x 449 461 (by norm_num) (by decide +kernel) h
    · exact small 439 x 450 467 (by norm_num) (by decide +kernel) h
    · exact small 439 x 451 463 (by norm_num) (by decide +kernel) h
    · exact small 439 x 452 509 (by norm_num) (by decide +kernel) h
    · exact small 439 x 453 457 (by norm_num) (by decide +kernel) h
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 439 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c440 (x l : ℕ) (hl : 440 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (440 : ℕ).factorial = l.factorial) : False := by
  exact big 440 x l 443 (by norm_num) (by omega) (by decide +kernel) h

theorem c441 (x l : ℕ) (hl : 441 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (441 : ℕ).factorial = l.factorial) : False := by
  exact big 441 x l 443 (by norm_num) (by omega) (by decide +kernel) h

theorem c442 (x l : ℕ) (hl : 442 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (442 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 463 with hl2 | hl2
  · interval_cases l
    · exact pc 448 223 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 442 x 449 461 (by norm_num) (by decide +kernel) h
    · exact small 442 x 450 457 (by norm_num) (by decide +kernel) h
    · exact small 442 x 451 457 (by norm_num) (by decide +kernel) h
    · exact small 442 x 452 461 (by norm_num) (by decide +kernel) h
    · exact small 442 x 453 463 (by norm_num) (by decide +kernel) h
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 442 x 457 479 (by norm_num) (by decide +kernel) h
    · exact pc 458 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 459 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 460 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 442 x 461 463 (by norm_num) (by decide +kernel) h
    · exact small 442 x 462 487 (by norm_num) (by decide +kernel) h
  · exact big 442 x l 463 (by norm_num) hl2 (by decide +kernel) h

theorem c443 (x l : ℕ) (hl : 443 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (443 : ℕ).factorial = l.factorial) : False := by
  exact big 443 x l 449 (by norm_num) (by omega) (by decide +kernel) h

theorem c444 (x l : ℕ) (hl : 444 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (444 : ℕ).factorial = l.factorial) : False := by
  exact big 444 x l 449 (by norm_num) (by omega) (by decide +kernel) h

theorem c445 (x l : ℕ) (hl : 445 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (445 : ℕ).factorial = l.factorial) : False := by
  exact big 445 x l 449 (by norm_num) (by omega) (by decide +kernel) h

theorem c446 (x l : ℕ) (hl : 446 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (446 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 463 with hl2 | hl2
  · interval_cases l
    · exact small 446 x 452 461 (by norm_num) (by decide +kernel) h
    · exact small 446 x 453 457 (by norm_num) (by decide +kernel) h
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 446 x 457 463 (by norm_num) (by decide +kernel) h
    · exact pc 458 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 459 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 460 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 446 x 461 463 (by norm_num) (by decide +kernel) h
    · exact small 446 x 462 463 (by norm_num) (by decide +kernel) h
  · exact big 446 x l 463 (by norm_num) hl2 (by decide +kernel) h

theorem c447 (x l : ℕ) (hl : 447 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (447 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact small 447 x 453 457 (by norm_num) (by decide +kernel) h
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 447 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c448 (x l : ℕ) (hl : 448 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (448 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact pc 454 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 448 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c449 (x l : ℕ) (hl : 449 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (449 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact pc 455 227 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 449 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c450 (x l : ℕ) (hl : 450 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (450 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 457 with hl2 | hl2
  · interval_cases l
    · exact pc 456 227 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 450 x l 457 (by norm_num) hl2 (by decide +kernel) h

theorem c451 (x l : ℕ) (hl : 451 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (451 : ℕ).factorial = l.factorial) : False := by
  exact big 451 x l 457 (by norm_num) (by omega) (by decide +kernel) h

theorem c452 (x l : ℕ) (hl : 452 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (452 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 463 with hl2 | hl2
  · interval_cases l
    · exact pc 458 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 459 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 460 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 452 x 461 463 (by norm_num) (by decide +kernel) h
    · exact small 452 x 462 467 (by norm_num) (by decide +kernel) h
  · exact big 452 x l 463 (by norm_num) hl2 (by decide +kernel) h

theorem c453 (x l : ℕ) (hl : 453 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (453 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 461 with hl2 | hl2
  · interval_cases l
    · exact pc 459 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 460 229 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 453 x l 461 (by norm_num) hl2 (by decide +kernel) h

theorem c454 (x l : ℕ) (hl : 454 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (454 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 467 with hl2 | hl2
  · interval_cases l
    · exact pc 460 229 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 454 x 461 463 (by norm_num) (by decide +kernel) h
    · exact small 454 x 462 479 (by norm_num) (by decide +kernel) h
    · exact small 454 x 463 479 (by norm_num) (by decide +kernel) h
    · exact small 454 x 464 467 (by norm_num) (by decide +kernel) h
    · exact small 454 x 465 479 (by norm_num) (by decide +kernel) h
    · exact pc 466 233 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 454 x l 467 (by norm_num) hl2 (by decide +kernel) h

theorem c455 (x l : ℕ) (hl : 455 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (455 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 463 with hl2 | hl2
  · interval_cases l
    · exact small 455 x 461 491 (by norm_num) (by decide +kernel) h
    · exact small 455 x 462 463 (by norm_num) (by decide +kernel) h
  · exact big 455 x l 463 (by norm_num) hl2 (by decide +kernel) h

theorem c456 (x l : ℕ) (hl : 456 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (456 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 463 with hl2 | hl2
  · interval_cases l
    · exact small 456 x 462 487 (by norm_num) (by decide +kernel) h
  · exact big 456 x l 463 (by norm_num) hl2 (by decide +kernel) h

theorem c457 (x l : ℕ) (hl : 457 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (457 : ℕ).factorial = l.factorial) : False := by
  exact big 457 x l 463 (by norm_num) (by omega) (by decide +kernel) h

theorem c458 (x l : ℕ) (hl : 458 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (458 : ℕ).factorial = l.factorial) : False := by
  exact big 458 x l 461 (by norm_num) (by omega) (by decide +kernel) h

theorem c459 (x l : ℕ) (hl : 459 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (459 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact small 459 x 465 467 (by norm_num) (by decide +kernel) h
    · exact pc 466 233 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 467 233 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 468 233 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 459 x 469 491 (by norm_num) (by decide +kernel) h
    · exact small 459 x 470 479 (by norm_num) (by decide +kernel) h
    · exact small 459 x 471 479 (by norm_num) (by decide +kernel) h
    · exact small 459 x 472 479 (by norm_num) (by decide +kernel) h
    · exact small 459 x 473 499 (by norm_num) (by decide +kernel) h
    · exact small 459 x 474 521 (by norm_num) (by decide +kernel) h
    · exact small 459 x 475 479 (by norm_num) (by decide +kernel) h
    · exact small 459 x 476 479 (by norm_num) (by decide +kernel) h
    · exact small 459 x 477 487 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 459 x 481 503 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 459 x 485 491 (by norm_num) (by decide +kernel) h
    · exact small 459 x 486 491 (by norm_num) (by decide +kernel) h
  · exact big 459 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c460 (x l : ℕ) (hl : 460 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (460 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 467 with hl2 | hl2
  · interval_cases l
    · exact pc 466 233 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 460 x l 467 (by norm_num) hl2 (by decide +kernel) h

theorem c461 (x l : ℕ) (hl : 461 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (461 : ℕ).factorial = l.factorial) : False := by
  exact big 461 x l 463 (by norm_num) (by omega) (by decide +kernel) h

theorem c462 (x l : ℕ) (hl : 462 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (462 : ℕ).factorial = l.factorial) : False := by
  exact big 462 x l 467 (by norm_num) (by omega) (by decide +kernel) h

theorem c463 (x l : ℕ) (hl : 463 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (463 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 491 with hl2 | hl2
  · interval_cases l
    · exact small 463 x 469 499 (by norm_num) (by decide +kernel) h
    · exact small 463 x 470 479 (by norm_num) (by decide +kernel) h
    · exact small 463 x 471 491 (by norm_num) (by decide +kernel) h
    · exact small 463 x 472 491 (by norm_num) (by decide +kernel) h
    · exact small 463 x 473 487 (by norm_num) (by decide +kernel) h
    · exact small 463 x 474 509 (by norm_num) (by decide +kernel) h
    · exact small 463 x 475 487 (by norm_num) (by decide +kernel) h
    · exact small 463 x 476 487 (by norm_num) (by decide +kernel) h
    · exact small 463 x 477 491 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 463 x 481 499 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 463 x 485 491 (by norm_num) (by decide +kernel) h
    · exact small 463 x 486 491 (by norm_num) (by decide +kernel) h
    · exact small 463 x 487 491 (by norm_num) (by decide +kernel) h
    · exact small 463 x 488 499 (by norm_num) (by decide +kernel) h
    · exact small 463 x 489 499 (by norm_num) (by decide +kernel) h
    · exact small 463 x 490 499 (by norm_num) (by decide +kernel) h
  · exact big 463 x l 491 (by norm_num) hl2 (by decide +kernel) h

theorem c464 (x l : ℕ) (hl : 464 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (464 : ℕ).factorial = l.factorial) : False := by
  exact big 464 x l 467 (by norm_num) (by omega) (by decide +kernel) h

theorem c465 (x l : ℕ) (hl : 465 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (465 : ℕ).factorial = l.factorial) : False := by
  exact big 465 x l 467 (by norm_num) (by omega) (by decide +kernel) h

theorem c466 (x l : ℕ) (hl : 466 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (466 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact small 466 x 472 479 (by norm_num) (by decide +kernel) h
    · exact small 466 x 473 479 (by norm_num) (by decide +kernel) h
    · exact small 466 x 474 479 (by norm_num) (by decide +kernel) h
    · exact small 466 x 475 487 (by norm_num) (by decide +kernel) h
    · exact small 466 x 476 479 (by norm_num) (by decide +kernel) h
    · exact small 466 x 477 479 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 466 x 481 487 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 466 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 466 x 486 487 (by norm_num) (by decide +kernel) h
  · exact big 466 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c467 (x l : ℕ) (hl : 467 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (467 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 479 with hl2 | hl2
  · interval_cases l
    · exact small 467 x 473 491 (by norm_num) (by decide +kernel) h
    · exact small 467 x 474 503 (by norm_num) (by decide +kernel) h
    · exact small 467 x 475 479 (by norm_num) (by decide +kernel) h
    · exact small 467 x 476 491 (by norm_num) (by decide +kernel) h
    · exact small 467 x 477 491 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 467 x l 479 (by norm_num) hl2 (by decide +kernel) h

theorem c468 (x l : ℕ) (hl : 468 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (468 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 491 with hl2 | hl2
  · interval_cases l
    · exact small 468 x 474 487 (by norm_num) (by decide +kernel) h
    · exact small 468 x 475 479 (by norm_num) (by decide +kernel) h
    · exact small 468 x 476 479 (by norm_num) (by decide +kernel) h
    · exact small 468 x 477 479 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 468 x 481 509 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 468 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 468 x 486 487 (by norm_num) (by decide +kernel) h
    · exact small 468 x 487 499 (by norm_num) (by decide +kernel) h
    · exact small 468 x 488 491 (by norm_num) (by decide +kernel) h
    · exact small 468 x 489 491 (by norm_num) (by decide +kernel) h
    · exact small 468 x 490 503 (by norm_num) (by decide +kernel) h
  · exact big 468 x l 491 (by norm_num) hl2 (by decide +kernel) h

theorem c469 (x l : ℕ) (hl : 469 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (469 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 479 with hl2 | hl2
  · interval_cases l
    · exact small 469 x 475 487 (by norm_num) (by decide +kernel) h
    · exact small 469 x 476 509 (by norm_num) (by decide +kernel) h
    · exact small 469 x 477 491 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 469 x l 479 (by norm_num) hl2 (by decide +kernel) h

theorem c470 (x l : ℕ) (hl : 470 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (470 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact small 470 x 476 509 (by norm_num) (by decide +kernel) h
    · exact small 470 x 477 479 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 470 x 481 487 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 470 x 485 499 (by norm_num) (by decide +kernel) h
    · exact small 470 x 486 491 (by norm_num) (by decide +kernel) h
  · exact big 470 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c471 (x l : ℕ) (hl : 471 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (471 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 479 with hl2 | hl2
  · interval_cases l
    · exact small 471 x 477 479 (by norm_num) (by decide +kernel) h
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 471 x l 479 (by norm_num) hl2 (by decide +kernel) h

theorem c472 (x l : ℕ) (hl : 472 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (472 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact pc 478 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 479 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 472 x 481 487 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 472 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 472 x 486 491 (by norm_num) (by decide +kernel) h
  · exact big 472 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c473 (x l : ℕ) (hl : 473 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (473 : ℕ).factorial = l.factorial) : False := by
  exact big 473 x l 479 (by norm_num) (by omega) (by decide +kernel) h

theorem c474 (x l : ℕ) (hl : 474 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (474 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact pc 480 239 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 474 x 481 503 (by norm_num) (by decide +kernel) h
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 474 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 474 x 486 487 (by norm_num) (by decide +kernel) h
  · exact big 474 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c475 (x l : ℕ) (hl : 475 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (475 : ℕ).factorial = l.factorial) : False := by
  exact big 475 x l 479 (by norm_num) (by omega) (by decide +kernel) h

theorem c476 (x l : ℕ) (hl : 476 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (476 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact pc 482 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 483 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 476 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 476 x 486 491 (by norm_num) (by decide +kernel) h
  · exact big 476 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c477 (x l : ℕ) (hl : 477 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (477 : ℕ).factorial = l.factorial) : False := by
  exact big 477 x l 479 (by norm_num) (by omega) (by decide +kernel) h

theorem c478 (x l : ℕ) (hl : 478 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (478 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 491 with hl2 | hl2
  · interval_cases l
    · exact pc 484 241 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 478 x 485 487 (by norm_num) (by decide +kernel) h
    · exact small 478 x 486 491 (by norm_num) (by decide +kernel) h
    · exact small 478 x 487 491 (by norm_num) (by decide +kernel) h
    · exact small 478 x 488 491 (by norm_num) (by decide +kernel) h
    · exact small 478 x 489 491 (by norm_num) (by decide +kernel) h
    · exact small 478 x 490 491 (by norm_num) (by decide +kernel) h
  · exact big 478 x l 491 (by norm_num) hl2 (by decide +kernel) h

theorem c479 (x l : ℕ) (hl : 479 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (479 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact small 479 x 485 491 (by norm_num) (by decide +kernel) h
    · exact small 479 x 486 487 (by norm_num) (by decide +kernel) h
  · exact big 479 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c480 (x l : ℕ) (hl : 480 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (480 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 487 with hl2 | hl2
  · interval_cases l
    · exact small 480 x 486 509 (by norm_num) (by decide +kernel) h
  · exact big 480 x l 487 (by norm_num) hl2 (by decide +kernel) h

theorem c481 (x l : ℕ) (hl : 481 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (481 : ℕ).factorial = l.factorial) : False := by
  exact big 481 x l 487 (by norm_num) (by omega) (by decide +kernel) h

theorem c482 (x l : ℕ) (hl : 482 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (482 : ℕ).factorial = l.factorial) : False := by
  exact big 482 x l 487 (by norm_num) (by omega) (by decide +kernel) h

theorem c483 (x l : ℕ) (hl : 483 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (483 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 509 with hl2 | hl2
  · interval_cases l
    · exact small 483 x 489 491 (by norm_num) (by decide +kernel) h
    · exact small 483 x 490 499 (by norm_num) (by decide +kernel) h
    · exact small 483 x 491 509 (by norm_num) (by decide +kernel) h
    · exact small 483 x 492 503 (by norm_num) (by decide +kernel) h
    · exact small 483 x 493 503 (by norm_num) (by decide +kernel) h
    · exact small 483 x 494 523 (by norm_num) (by decide +kernel) h
    · exact small 483 x 495 499 (by norm_num) (by decide +kernel) h
    · exact small 483 x 496 503 (by norm_num) (by decide +kernel) h
    · exact small 483 x 497 499 (by norm_num) (by decide +kernel) h
    · exact small 483 x 498 521 (by norm_num) (by decide +kernel) h
    · exact small 483 x 499 521 (by norm_num) (by decide +kernel) h
    · exact small 483 x 500 503 (by norm_num) (by decide +kernel) h
    · exact small 483 x 501 521 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 503 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 504 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 483 x 505 509 (by norm_num) (by decide +kernel) h
    · exact small 483 x 506 547 (by norm_num) (by decide +kernel) h
    · exact small 483 x 507 509 (by norm_num) (by decide +kernel) h
    · exact small 483 x 508 509 (by norm_num) (by decide +kernel) h
  · exact big 483 x l 509 (by norm_num) hl2 (by decide +kernel) h

theorem c484 (x l : ℕ) (hl : 484 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (484 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 509 with hl2 | hl2
  · interval_cases l
    · exact small 484 x 490 499 (by norm_num) (by decide +kernel) h
    · exact small 484 x 491 503 (by norm_num) (by decide +kernel) h
    · exact small 484 x 492 499 (by norm_num) (by decide +kernel) h
    · exact small 484 x 493 503 (by norm_num) (by decide +kernel) h
    · exact small 484 x 494 499 (by norm_num) (by decide +kernel) h
    · exact small 484 x 495 499 (by norm_num) (by decide +kernel) h
    · exact small 484 x 496 499 (by norm_num) (by decide +kernel) h
    · exact small 484 x 497 521 (by norm_num) (by decide +kernel) h
    · exact small 484 x 498 541 (by norm_num) (by decide +kernel) h
    · exact small 484 x 499 503 (by norm_num) (by decide +kernel) h
    · exact small 484 x 500 509 (by norm_num) (by decide +kernel) h
    · exact small 484 x 501 503 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 503 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 504 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 484 x 505 509 (by norm_num) (by decide +kernel) h
    · exact small 484 x 506 521 (by norm_num) (by decide +kernel) h
    · exact small 484 x 507 509 (by norm_num) (by decide +kernel) h
    · exact small 484 x 508 509 (by norm_num) (by decide +kernel) h
  · exact big 484 x l 509 (by norm_num) hl2 (by decide +kernel) h

theorem c485 (x l : ℕ) (hl : 485 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (485 : ℕ).factorial = l.factorial) : False := by
  exact big 485 x l 487 (by norm_num) (by omega) (by decide +kernel) h

theorem c486 (x l : ℕ) (hl : 486 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (486 : ℕ).factorial = l.factorial) : False := by
  exact big 486 x l 491 (by norm_num) (by omega) (by decide +kernel) h

theorem c487 (x l : ℕ) (hl : 487 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (487 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 499 with hl2 | hl2
  · interval_cases l
    · exact small 487 x 493 499 (by norm_num) (by decide +kernel) h
    · exact small 487 x 494 499 (by norm_num) (by decide +kernel) h
    · exact small 487 x 495 521 (by norm_num) (by decide +kernel) h
    · exact small 487 x 496 499 (by norm_num) (by decide +kernel) h
    · exact small 487 x 497 503 (by norm_num) (by decide +kernel) h
    · exact small 487 x 498 499 (by norm_num) (by decide +kernel) h
  · exact big 487 x l 499 (by norm_num) hl2 (by decide +kernel) h

theorem c488 (x l : ℕ) (hl : 488 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (488 : ℕ).factorial = l.factorial) : False := by
  exact big 488 x l 491 (by norm_num) (by omega) (by decide +kernel) h

theorem c489 (x l : ℕ) (hl : 489 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (489 : ℕ).factorial = l.factorial) : False := by
  exact big 489 x l 491 (by norm_num) (by omega) (by decide +kernel) h

theorem c490 (x l : ℕ) (hl : 490 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (490 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 509 with hl2 | hl2
  · interval_cases l
    · exact small 490 x 496 499 (by norm_num) (by decide +kernel) h
    · exact small 490 x 497 521 (by norm_num) (by decide +kernel) h
    · exact small 490 x 498 521 (by norm_num) (by decide +kernel) h
    · exact small 490 x 499 503 (by norm_num) (by decide +kernel) h
    · exact small 490 x 500 503 (by norm_num) (by decide +kernel) h
    · exact small 490 x 501 509 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 503 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 504 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 490 x 505 509 (by norm_num) (by decide +kernel) h
    · exact small 490 x 506 509 (by norm_num) (by decide +kernel) h
    · exact small 490 x 507 521 (by norm_num) (by decide +kernel) h
    · exact small 490 x 508 509 (by norm_num) (by decide +kernel) h
  · exact big 490 x l 509 (by norm_num) hl2 (by decide +kernel) h

theorem c491 (x l : ℕ) (hl : 491 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (491 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 503 with hl2 | hl2
  · interval_cases l
    · exact small 491 x 497 499 (by norm_num) (by decide +kernel) h
    · exact small 491 x 498 503 (by norm_num) (by decide +kernel) h
    · exact small 491 x 499 509 (by norm_num) (by decide +kernel) h
    · exact small 491 x 500 503 (by norm_num) (by decide +kernel) h
    · exact small 491 x 501 503 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 491 x l 503 (by norm_num) hl2 (by decide +kernel) h

theorem c492 (x l : ℕ) (hl : 492 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (492 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 523 with hl2 | hl2
  · interval_cases l
    · exact small 492 x 498 503 (by norm_num) (by decide +kernel) h
    · exact small 492 x 499 503 (by norm_num) (by decide +kernel) h
    · exact small 492 x 500 503 (by norm_num) (by decide +kernel) h
    · exact small 492 x 501 503 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 503 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 504 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 492 x 505 509 (by norm_num) (by decide +kernel) h
    · exact small 492 x 506 509 (by norm_num) (by decide +kernel) h
    · exact small 492 x 507 509 (by norm_num) (by decide +kernel) h
    · exact small 492 x 508 509 (by norm_num) (by decide +kernel) h
    · exact small 492 x 509 523 (by norm_num) (by decide +kernel) h
    · exact small 492 x 510 521 (by norm_num) (by decide +kernel) h
    · exact small 492 x 511 521 (by norm_num) (by decide +kernel) h
    · exact small 492 x 512 521 (by norm_num) (by decide +kernel) h
    · exact small 492 x 513 521 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 492 x 517 521 (by norm_num) (by decide +kernel) h
    · exact small 492 x 518 523 (by norm_num) (by decide +kernel) h
    · exact small 492 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 492 x 520 523 (by norm_num) (by decide +kernel) h
    · exact small 492 x 521 563 (by norm_num) (by decide +kernel) h
    · exact small 492 x 522 523 (by norm_num) (by decide +kernel) h
  · exact big 492 x l 523 (by norm_num) hl2 (by decide +kernel) h

theorem c493 (x l : ℕ) (hl : 493 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (493 : ℕ).factorial = l.factorial) : False := by
  exact big 493 x l 499 (by norm_num) (by omega) (by decide +kernel) h

theorem c494 (x l : ℕ) (hl : 494 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (494 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 503 with hl2 | hl2
  · interval_cases l
    · exact small 494 x 500 509 (by norm_num) (by decide +kernel) h
    · exact small 494 x 501 503 (by norm_num) (by decide +kernel) h
    · exact pc 502 251 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 494 x l 503 (by norm_num) hl2 (by decide +kernel) h

theorem c495 (x l : ℕ) (hl : 495 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (495 : ℕ).factorial = l.factorial) : False := by
  exact big 495 x l 499 (by norm_num) (by omega) (by decide +kernel) h

theorem c496 (x l : ℕ) (hl : 496 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (496 : ℕ).factorial = l.factorial) : False := by
  exact big 496 x l 499 (by norm_num) (by omega) (by decide +kernel) h

theorem c497 (x l : ℕ) (hl : 497 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (497 : ℕ).factorial = l.factorial) : False := by
  exact big 497 x l 499 (by norm_num) (by omega) (by decide +kernel) h

theorem c498 (x l : ℕ) (hl : 498 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (498 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 509 with hl2 | hl2
  · interval_cases l
    · exact pc 504 251 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 498 x 505 509 (by norm_num) (by decide +kernel) h
    · exact small 498 x 506 521 (by norm_num) (by decide +kernel) h
    · exact small 498 x 507 541 (by norm_num) (by decide +kernel) h
    · exact small 498 x 508 509 (by norm_num) (by decide +kernel) h
  · exact big 498 x l 509 (by norm_num) hl2 (by decide +kernel) h

theorem c499 (x l : ℕ) (hl : 499 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (499 : ℕ).factorial = l.factorial) : False := by
  exact big 499 x l 503 (by norm_num) (by omega) (by decide +kernel) h

theorem c500 (x l : ℕ) (hl : 500 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (500 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact small 500 x 506 509 (by norm_num) (by decide +kernel) h
    · exact small 500 x 507 509 (by norm_num) (by decide +kernel) h
    · exact small 500 x 508 509 (by norm_num) (by decide +kernel) h
    · exact small 500 x 509 521 (by norm_num) (by decide +kernel) h
    · exact small 500 x 510 521 (by norm_num) (by decide +kernel) h
    · exact small 500 x 511 521 (by norm_num) (by decide +kernel) h
    · exact small 500 x 512 547 (by norm_num) (by decide +kernel) h
    · exact small 500 x 513 521 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 500 x 517 521 (by norm_num) (by decide +kernel) h
    · exact small 500 x 518 523 (by norm_num) (by decide +kernel) h
    · exact small 500 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 500 x 520 523 (by norm_num) (by decide +kernel) h
    · exact small 500 x 521 563 (by norm_num) (by decide +kernel) h
    · exact small 500 x 522 523 (by norm_num) (by decide +kernel) h
    · exact small 500 x 523 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 524 547 (by norm_num) (by decide +kernel) h
    · exact small 500 x 525 547 (by norm_num) (by decide +kernel) h
    · exact pc 526 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 527 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 528 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 500 x 529 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 530 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 531 557 (by norm_num) (by decide +kernel) h
    · exact small 500 x 532 569 (by norm_num) (by decide +kernel) h
    · exact small 500 x 533 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 535 557 (by norm_num) (by decide +kernel) h
    · exact small 500 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 500 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 500 x 541 563 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 500 x 545 569 (by norm_num) (by decide +kernel) h
    · exact small 500 x 546 563 (by norm_num) (by decide +kernel) h
  · exact big 500 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c501 (x l : ℕ) (hl : 501 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (501 : ℕ).factorial = l.factorial) : False := by
  exact big 501 x l 503 (by norm_num) (by omega) (by decide +kernel) h

theorem c502 (x l : ℕ) (hl : 502 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (502 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact small 502 x 508 509 (by norm_num) (by decide +kernel) h
    · exact small 502 x 509 523 (by norm_num) (by decide +kernel) h
    · exact small 502 x 510 557 (by norm_num) (by decide +kernel) h
    · exact small 502 x 511 521 (by norm_num) (by decide +kernel) h
    · exact small 502 x 512 521 (by norm_num) (by decide +kernel) h
    · exact small 502 x 513 521 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 502 x 517 541 (by norm_num) (by decide +kernel) h
    · exact small 502 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 502 x 519 563 (by norm_num) (by decide +kernel) h
    · exact small 502 x 520 541 (by norm_num) (by decide +kernel) h
  · exact big 502 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c503 (x l : ℕ) (hl : 503 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (503 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact small 503 x 509 523 (by norm_num) (by decide +kernel) h
    · exact small 503 x 510 547 (by norm_num) (by decide +kernel) h
    · exact small 503 x 511 541 (by norm_num) (by decide +kernel) h
    · exact small 503 x 512 547 (by norm_num) (by decide +kernel) h
    · exact small 503 x 513 523 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 503 x 517 523 (by norm_num) (by decide +kernel) h
    · exact small 503 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 503 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 503 x 520 521 (by norm_num) (by decide +kernel) h
  · exact big 503 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c504 (x l : ℕ) (hl : 504 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (504 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 523 with hl2 | hl2
  · interval_cases l
    · exact small 504 x 510 541 (by norm_num) (by decide +kernel) h
    · exact small 504 x 511 523 (by norm_num) (by decide +kernel) h
    · exact small 504 x 512 521 (by norm_num) (by decide +kernel) h
    · exact small 504 x 513 521 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 504 x 517 521 (by norm_num) (by decide +kernel) h
    · exact small 504 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 504 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 504 x 520 523 (by norm_num) (by decide +kernel) h
    · exact small 504 x 521 541 (by norm_num) (by decide +kernel) h
    · exact small 504 x 522 541 (by norm_num) (by decide +kernel) h
  · exact big 504 x l 523 (by norm_num) hl2 (by decide +kernel) h

theorem c505 (x l : ℕ) (hl : 505 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (505 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 523 with hl2 | hl2
  · interval_cases l
    · exact small 505 x 511 521 (by norm_num) (by decide +kernel) h
    · exact small 505 x 512 541 (by norm_num) (by decide +kernel) h
    · exact small 505 x 513 521 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 505 x 517 521 (by norm_num) (by decide +kernel) h
    · exact small 505 x 518 523 (by norm_num) (by decide +kernel) h
    · exact small 505 x 519 541 (by norm_num) (by decide +kernel) h
    · exact small 505 x 520 523 (by norm_num) (by decide +kernel) h
    · exact small 505 x 521 523 (by norm_num) (by decide +kernel) h
    · exact small 505 x 522 547 (by norm_num) (by decide +kernel) h
  · exact big 505 x l 523 (by norm_num) hl2 (by decide +kernel) h

theorem c506 (x l : ℕ) (hl : 506 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (506 : ℕ).factorial = l.factorial) : False := by
  exact big 506 x l 509 (by norm_num) (by omega) (by decide +kernel) h

theorem c507 (x l : ℕ) (hl : 507 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (507 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 523 with hl2 | hl2
  · interval_cases l
    · exact small 507 x 513 523 (by norm_num) (by decide +kernel) h
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 507 x 517 523 (by norm_num) (by decide +kernel) h
    · exact small 507 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 507 x 519 523 (by norm_num) (by decide +kernel) h
    · exact small 507 x 520 521 (by norm_num) (by decide +kernel) h
    · exact small 507 x 521 523 (by norm_num) (by decide +kernel) h
    · exact small 507 x 522 523 (by norm_num) (by decide +kernel) h
  · exact big 507 x l 523 (by norm_num) hl2 (by decide +kernel) h

theorem c508 (x l : ℕ) (hl : 508 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (508 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact pc 514 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 508 x 517 523 (by norm_num) (by decide +kernel) h
    · exact small 508 x 518 523 (by norm_num) (by decide +kernel) h
    · exact small 508 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 508 x 520 521 (by norm_num) (by decide +kernel) h
    · exact small 508 x 521 523 (by norm_num) (by decide +kernel) h
    · exact small 508 x 522 523 (by norm_num) (by decide +kernel) h
    · exact small 508 x 523 547 (by norm_num) (by decide +kernel) h
    · exact small 508 x 524 547 (by norm_num) (by decide +kernel) h
    · exact small 508 x 525 541 (by norm_num) (by decide +kernel) h
    · exact pc 526 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 527 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 528 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 508 x 529 541 (by norm_num) (by decide +kernel) h
    · exact small 508 x 530 547 (by norm_num) (by decide +kernel) h
    · exact small 508 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 508 x 532 541 (by norm_num) (by decide +kernel) h
    · exact small 508 x 533 557 (by norm_num) (by decide +kernel) h
    · exact small 508 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 508 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 508 x 536 547 (by norm_num) (by decide +kernel) h
    · exact small 508 x 537 547 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 508 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c509 (x l : ℕ) (hl : 509 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (509 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact pc 515 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 509 x 517 541 (by norm_num) (by decide +kernel) h
    · exact small 509 x 518 523 (by norm_num) (by decide +kernel) h
    · exact small 509 x 519 547 (by norm_num) (by decide +kernel) h
    · exact small 509 x 520 523 (by norm_num) (by decide +kernel) h
  · exact big 509 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c510 (x l : ℕ) (hl : 510 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (510 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact pc 516 257 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 510 x 517 521 (by norm_num) (by decide +kernel) h
    · exact small 510 x 518 541 (by norm_num) (by decide +kernel) h
    · exact small 510 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 510 x 520 523 (by norm_num) (by decide +kernel) h
  · exact big 510 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c511 (x l : ℕ) (hl : 511 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (511 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact small 511 x 517 563 (by norm_num) (by decide +kernel) h
    · exact small 511 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 511 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 511 x 520 521 (by norm_num) (by decide +kernel) h
  · exact big 511 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c512 (x l : ℕ) (hl : 512 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (512 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact small 512 x 518 521 (by norm_num) (by decide +kernel) h
    · exact small 512 x 519 521 (by norm_num) (by decide +kernel) h
    · exact small 512 x 520 521 (by norm_num) (by decide +kernel) h
  · exact big 512 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c513 (x l : ℕ) (hl : 513 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (513 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 521 with hl2 | hl2
  · interval_cases l
    · exact small 513 x 519 541 (by norm_num) (by decide +kernel) h
    · exact small 513 x 520 521 (by norm_num) (by decide +kernel) h
  · exact big 513 x l 521 (by norm_num) hl2 (by decide +kernel) h

theorem c514 (x l : ℕ) (hl : 514 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (514 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact small 514 x 520 523 (by norm_num) (by decide +kernel) h
    · exact small 514 x 521 523 (by norm_num) (by decide +kernel) h
    · exact small 514 x 522 547 (by norm_num) (by decide +kernel) h
    · exact small 514 x 523 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 524 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 525 547 (by norm_num) (by decide +kernel) h
    · exact pc 526 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 527 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 528 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 514 x 529 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 530 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 532 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 533 547 (by norm_num) (by decide +kernel) h
    · exact small 514 x 534 547 (by norm_num) (by decide +kernel) h
    · exact small 514 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 514 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 514 x 541 547 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 514 x 545 563 (by norm_num) (by decide +kernel) h
    · exact small 514 x 546 547 (by norm_num) (by decide +kernel) h
  · exact big 514 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c515 (x l : ℕ) (hl : 515 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (515 : ℕ).factorial = l.factorial) : False := by
  exact big 515 x l 521 (by norm_num) (by omega) (by decide +kernel) h

theorem c516 (x l : ℕ) (hl : 516 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (516 : ℕ).factorial = l.factorial) : False := by
  exact big 516 x l 521 (by norm_num) (by omega) (by decide +kernel) h

theorem c517 (x l : ℕ) (hl : 517 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (517 : ℕ).factorial = l.factorial) : False := by
  exact big 517 x l 521 (by norm_num) (by omega) (by decide +kernel) h

theorem c518 (x l : ℕ) (hl : 518 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (518 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 518 x 524 547 (by norm_num) (by decide +kernel) h
    · exact small 518 x 525 541 (by norm_num) (by decide +kernel) h
    · exact pc 526 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 527 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 528 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 518 x 529 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 530 563 (by norm_num) (by decide +kernel) h
    · exact small 518 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 532 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 533 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 535 557 (by norm_num) (by decide +kernel) h
    · exact small 518 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 518 x 537 563 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 518 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c519 (x l : ℕ) (hl : 519 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (519 : ℕ).factorial = l.factorial) : False := by
  exact big 519 x l 523 (by norm_num) (by omega) (by decide +kernel) h

theorem c520 (x l : ℕ) (hl : 520 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (520 : ℕ).factorial = l.factorial) : False := by
  exact big 520 x l 523 (by norm_num) (by omega) (by decide +kernel) h

theorem c521 (x l : ℕ) (hl : 521 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (521 : ℕ).factorial = l.factorial) : False := by
  exact big 521 x l 523 (by norm_num) (by omega) (by decide +kernel) h

theorem c522 (x l : ℕ) (hl : 522 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (522 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact pc 528 263 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 522 x 529 547 (by norm_num) (by decide +kernel) h
    · exact small 522 x 530 541 (by norm_num) (by decide +kernel) h
    · exact small 522 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 522 x 532 557 (by norm_num) (by decide +kernel) h
    · exact small 522 x 533 541 (by norm_num) (by decide +kernel) h
    · exact small 522 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 522 x 535 571 (by norm_num) (by decide +kernel) h
    · exact small 522 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 522 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 522 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c523 (x l : ℕ) (hl : 523 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (523 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact small 523 x 529 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 530 541 (by norm_num) (by decide +kernel) h
    · exact small 523 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 523 x 532 541 (by norm_num) (by decide +kernel) h
    · exact small 523 x 533 557 (by norm_num) (by decide +kernel) h
    · exact small 523 x 534 547 (by norm_num) (by decide +kernel) h
    · exact small 523 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 523 x 536 547 (by norm_num) (by decide +kernel) h
    · exact small 523 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 523 x 541 563 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 523 x 545 547 (by norm_num) (by decide +kernel) h
    · exact small 523 x 546 557 (by norm_num) (by decide +kernel) h
    · exact small 523 x 547 569 (by norm_num) (by decide +kernel) h
    · exact small 523 x 548 569 (by norm_num) (by decide +kernel) h
    · exact small 523 x 549 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 550 557 (by norm_num) (by decide +kernel) h
    · exact small 523 x 551 569 (by norm_num) (by decide +kernel) h
    · exact small 523 x 552 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 553 557 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 523 x 557 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 558 569 (by norm_num) (by decide +kernel) h
    · exact small 523 x 559 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 523 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 523 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c524 (x l : ℕ) (hl : 524 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (524 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 524 x 530 547 (by norm_num) (by decide +kernel) h
    · exact small 524 x 531 541 (by norm_num) (by decide +kernel) h
    · exact small 524 x 532 569 (by norm_num) (by decide +kernel) h
    · exact small 524 x 533 541 (by norm_num) (by decide +kernel) h
    · exact small 524 x 534 547 (by norm_num) (by decide +kernel) h
    · exact small 524 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 524 x 536 563 (by norm_num) (by decide +kernel) h
    · exact small 524 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 524 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c525 (x l : ℕ) (hl : 525 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (525 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 525 x 531 557 (by norm_num) (by decide +kernel) h
    · exact small 525 x 532 557 (by norm_num) (by decide +kernel) h
    · exact small 525 x 533 557 (by norm_num) (by decide +kernel) h
    · exact small 525 x 534 547 (by norm_num) (by decide +kernel) h
    · exact small 525 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 525 x 536 557 (by norm_num) (by decide +kernel) h
    · exact small 525 x 537 547 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 525 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c526 (x l : ℕ) (hl : 526 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (526 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 526 x 532 557 (by norm_num) (by decide +kernel) h
    · exact small 526 x 533 541 (by norm_num) (by decide +kernel) h
    · exact small 526 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 526 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 526 x 536 547 (by norm_num) (by decide +kernel) h
    · exact small 526 x 537 547 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 526 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c527 (x l : ℕ) (hl : 527 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (527 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact small 527 x 533 547 (by norm_num) (by decide +kernel) h
    · exact small 527 x 534 557 (by norm_num) (by decide +kernel) h
    · exact small 527 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 527 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 527 x 537 547 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 527 x 541 547 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 527 x 545 557 (by norm_num) (by decide +kernel) h
    · exact small 527 x 546 563 (by norm_num) (by decide +kernel) h
  · exact big 527 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c528 (x l : ℕ) (hl : 528 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (528 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 528 x 534 541 (by norm_num) (by decide +kernel) h
    · exact small 528 x 535 563 (by norm_num) (by decide +kernel) h
    · exact small 528 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 528 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 528 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c529 (x l : ℕ) (hl : 529 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (529 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 529 x 535 541 (by norm_num) (by decide +kernel) h
    · exact small 529 x 536 569 (by norm_num) (by decide +kernel) h
    · exact small 529 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 529 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c530 (x l : ℕ) (hl : 530 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (530 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 571 with hl2 | hl2
  · interval_cases l
    · exact small 530 x 536 541 (by norm_num) (by decide +kernel) h
    · exact small 530 x 537 541 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 530 x 541 557 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 530 x 545 557 (by norm_num) (by decide +kernel) h
    · exact small 530 x 546 547 (by norm_num) (by decide +kernel) h
    · exact small 530 x 547 557 (by norm_num) (by decide +kernel) h
    · exact small 530 x 548 563 (by norm_num) (by decide +kernel) h
    · exact small 530 x 549 563 (by norm_num) (by decide +kernel) h
    · exact small 530 x 550 557 (by norm_num) (by decide +kernel) h
    · exact small 530 x 551 563 (by norm_num) (by decide +kernel) h
    · exact small 530 x 552 569 (by norm_num) (by decide +kernel) h
    · exact small 530 x 553 571 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 530 x 557 563 (by norm_num) (by decide +kernel) h
    · exact small 530 x 558 571 (by norm_num) (by decide +kernel) h
    · exact small 530 x 559 593 (by norm_num) (by decide +kernel) h
    · exact small 530 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 530 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 563 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 564 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 530 x 565 571 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 530 x 569 577 (by norm_num) (by decide +kernel) h
    · exact small 530 x 570 577 (by norm_num) (by decide +kernel) h
  · exact big 530 x l 571 (by norm_num) hl2 (by decide +kernel) h

theorem c531 (x l : ℕ) (hl : 531 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (531 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact small 531 x 537 557 (by norm_num) (by decide +kernel) h
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 531 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c532 (x l : ℕ) (hl : 532 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (532 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 541 with hl2 | hl2
  · interval_cases l
    · exact pc 538 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 532 x l 541 (by norm_num) hl2 (by decide +kernel) h

theorem c533 (x l : ℕ) (hl : 533 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (533 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact pc 539 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 533 x 541 569 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 533 x 545 557 (by norm_num) (by decide +kernel) h
    · exact small 533 x 546 557 (by norm_num) (by decide +kernel) h
  · exact big 533 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c534 (x l : ℕ) (hl : 534 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (534 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 557 with hl2 | hl2
  · interval_cases l
    · exact pc 540 269 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 534 x 541 547 (by norm_num) (by decide +kernel) h
    · exact pc 542 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 543 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 544 271 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 534 x 545 547 (by norm_num) (by decide +kernel) h
    · exact small 534 x 546 547 (by norm_num) (by decide +kernel) h
    · exact small 534 x 547 557 (by norm_num) (by decide +kernel) h
    · exact small 534 x 548 557 (by norm_num) (by decide +kernel) h
    · exact small 534 x 549 563 (by norm_num) (by decide +kernel) h
    · exact small 534 x 550 563 (by norm_num) (by decide +kernel) h
    · exact small 534 x 551 557 (by norm_num) (by decide +kernel) h
    · exact small 534 x 552 557 (by norm_num) (by decide +kernel) h
    · exact small 534 x 553 557 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 534 x l 557 (by norm_num) hl2 (by decide +kernel) h

theorem c535 (x l : ℕ) (hl : 535 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (535 : ℕ).factorial = l.factorial) : False := by
  exact big 535 x l 541 (by norm_num) (by omega) (by decide +kernel) h

theorem c536 (x l : ℕ) (hl : 536 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (536 : ℕ).factorial = l.factorial) : False := by
  exact big 536 x l 541 (by norm_num) (by omega) (by decide +kernel) h

theorem c537 (x l : ℕ) (hl : 537 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (537 : ℕ).factorial = l.factorial) : False := by
  exact big 537 x l 541 (by norm_num) (by omega) (by decide +kernel) h

theorem c538 (x l : ℕ) (hl : 538 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (538 : ℕ).factorial = l.factorial) : False := by
  exact big 538 x l 541 (by norm_num) (by omega) (by decide +kernel) h

theorem c539 (x l : ℕ) (hl : 539 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (539 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact small 539 x 545 563 (by norm_num) (by decide +kernel) h
    · exact small 539 x 546 547 (by norm_num) (by decide +kernel) h
  · exact big 539 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c540 (x l : ℕ) (hl : 540 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (540 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 547 with hl2 | hl2
  · interval_cases l
    · exact small 540 x 546 547 (by norm_num) (by decide +kernel) h
  · exact big 540 x l 547 (by norm_num) hl2 (by decide +kernel) h

theorem c541 (x l : ℕ) (hl : 541 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (541 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact small 541 x 547 557 (by norm_num) (by decide +kernel) h
    · exact small 541 x 548 557 (by norm_num) (by decide +kernel) h
    · exact small 541 x 549 557 (by norm_num) (by decide +kernel) h
    · exact small 541 x 550 557 (by norm_num) (by decide +kernel) h
    · exact small 541 x 551 563 (by norm_num) (by decide +kernel) h
    · exact small 541 x 552 557 (by norm_num) (by decide +kernel) h
    · exact small 541 x 553 557 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 541 x 557 569 (by norm_num) (by decide +kernel) h
    · exact small 541 x 558 587 (by norm_num) (by decide +kernel) h
    · exact small 541 x 559 569 (by norm_num) (by decide +kernel) h
    · exact small 541 x 560 571 (by norm_num) (by decide +kernel) h
    · exact small 541 x 561 569 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 541 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c542 (x l : ℕ) (hl : 542 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (542 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 599 with hl2 | hl2
  · interval_cases l
    · exact small 542 x 548 563 (by norm_num) (by decide +kernel) h
    · exact small 542 x 549 563 (by norm_num) (by decide +kernel) h
    · exact small 542 x 550 563 (by norm_num) (by decide +kernel) h
    · exact small 542 x 551 557 (by norm_num) (by decide +kernel) h
    · exact small 542 x 552 557 (by norm_num) (by decide +kernel) h
    · exact small 542 x 553 557 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 542 x 557 569 (by norm_num) (by decide +kernel) h
    · exact small 542 x 558 569 (by norm_num) (by decide +kernel) h
    · exact small 542 x 559 563 (by norm_num) (by decide +kernel) h
    · exact small 542 x 560 569 (by norm_num) (by decide +kernel) h
    · exact small 542 x 561 569 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 563 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 564 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 542 x 565 571 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 542 x 569 571 (by norm_num) (by decide +kernel) h
    · exact small 542 x 570 571 (by norm_num) (by decide +kernel) h
    · exact small 542 x 571 577 (by norm_num) (by decide +kernel) h
    · exact small 542 x 572 577 (by norm_num) (by decide +kernel) h
    · exact small 542 x 573 577 (by norm_num) (by decide +kernel) h
    · exact small 542 x 574 577 (by norm_num) (by decide +kernel) h
    · exact small 542 x 575 577 (by norm_num) (by decide +kernel) h
    · exact small 542 x 576 587 (by norm_num) (by decide +kernel) h
    · exact small 542 x 577 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 578 587 (by norm_num) (by decide +kernel) h
    · exact small 542 x 579 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 580 593 (by norm_num) (by decide +kernel) h
    · exact small 542 x 581 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 582 613 (by norm_num) (by decide +kernel) h
    · exact small 542 x 583 587 (by norm_num) (by decide +kernel) h
    · exact small 542 x 584 593 (by norm_num) (by decide +kernel) h
    · exact small 542 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 542 x 589 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 590 593 (by norm_num) (by decide +kernel) h
    · exact small 542 x 591 593 (by norm_num) (by decide +kernel) h
    · exact small 542 x 592 593 (by norm_num) (by decide +kernel) h
    · exact small 542 x 593 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 594 601 (by norm_num) (by decide +kernel) h
    · exact small 542 x 595 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 596 607 (by norm_num) (by decide +kernel) h
    · exact small 542 x 597 599 (by norm_num) (by decide +kernel) h
    · exact small 542 x 598 601 (by norm_num) (by decide +kernel) h
  · exact big 542 x l 599 (by norm_num) hl2 (by decide +kernel) h

theorem c543 (x l : ℕ) (hl : 543 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (543 : ℕ).factorial = l.factorial) : False := by
  exact big 543 x l 547 (by norm_num) (by omega) (by decide +kernel) h

theorem c544 (x l : ℕ) (hl : 544 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (544 : ℕ).factorial = l.factorial) : False := by
  exact big 544 x l 547 (by norm_num) (by omega) (by decide +kernel) h

theorem c545 (x l : ℕ) (hl : 545 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (545 : ℕ).factorial = l.factorial) : False := by
  exact big 545 x l 547 (by norm_num) (by omega) (by decide +kernel) h

theorem c546 (x l : ℕ) (hl : 546 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (546 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 571 with hl2 | hl2
  · interval_cases l
    · exact small 546 x 552 563 (by norm_num) (by decide +kernel) h
    · exact small 546 x 553 571 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 546 x 557 569 (by norm_num) (by decide +kernel) h
    · exact small 546 x 558 569 (by norm_num) (by decide +kernel) h
    · exact small 546 x 559 563 (by norm_num) (by decide +kernel) h
    · exact small 546 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 546 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 563 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 564 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 546 x 565 569 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 546 x 569 571 (by norm_num) (by decide +kernel) h
    · exact small 546 x 570 601 (by norm_num) (by decide +kernel) h
  · exact big 546 x l 571 (by norm_num) hl2 (by decide +kernel) h

theorem c547 (x l : ℕ) (hl : 547 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (547 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact small 547 x 553 569 (by norm_num) (by decide +kernel) h
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 547 x 557 577 (by norm_num) (by decide +kernel) h
    · exact small 547 x 558 569 (by norm_num) (by decide +kernel) h
    · exact small 547 x 559 577 (by norm_num) (by decide +kernel) h
    · exact small 547 x 560 571 (by norm_num) (by decide +kernel) h
    · exact small 547 x 561 571 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 547 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c548 (x l : ℕ) (hl : 548 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (548 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact pc 554 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 548 x 557 563 (by norm_num) (by decide +kernel) h
    · exact small 548 x 558 571 (by norm_num) (by decide +kernel) h
    · exact small 548 x 559 571 (by norm_num) (by decide +kernel) h
    · exact small 548 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 548 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 548 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c549 (x l : ℕ) (hl : 549 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (549 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 557 with hl2 | hl2
  · interval_cases l
    · exact pc 555 277 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 549 x l 557 (by norm_num) hl2 (by decide +kernel) h

theorem c550 (x l : ℕ) (hl : 550 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (550 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 557 with hl2 | hl2
  · interval_cases l
    · exact pc 556 277 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 550 x l 557 (by norm_num) hl2 (by decide +kernel) h

theorem c551 (x l : ℕ) (hl : 551 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (551 : ℕ).factorial = l.factorial) : False := by
  exact big 551 x l 557 (by norm_num) (by omega) (by decide +kernel) h

theorem c552 (x l : ℕ) (hl : 552 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (552 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 569 with hl2 | hl2
  · interval_cases l
    · exact small 552 x 558 569 (by norm_num) (by decide +kernel) h
    · exact small 552 x 559 563 (by norm_num) (by decide +kernel) h
    · exact small 552 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 552 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 563 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 564 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 552 x 565 571 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 552 x l 569 (by norm_num) hl2 (by decide +kernel) h

theorem c553 (x l : ℕ) (hl : 553 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (553 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact small 553 x 559 563 (by norm_num) (by decide +kernel) h
    · exact small 553 x 560 563 (by norm_num) (by decide +kernel) h
    · exact small 553 x 561 563 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 553 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c554 (x l : ℕ) (hl : 554 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (554 : ℕ).factorial = l.factorial) : False := by
  exact big 554 x l 557 (by norm_num) (by omega) (by decide +kernel) h

theorem c555 (x l : ℕ) (hl : 555 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (555 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 555 x 561 569 (by norm_num) (by decide +kernel) h
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 563 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 564 281 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 555 x 565 569 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 555 x 569 577 (by norm_num) (by decide +kernel) h
    · exact small 555 x 570 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 571 577 (by norm_num) (by decide +kernel) h
    · exact small 555 x 572 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 573 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 574 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 575 577 (by norm_num) (by decide +kernel) h
    · exact small 555 x 576 599 (by norm_num) (by decide +kernel) h
    · exact small 555 x 577 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 578 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 579 601 (by norm_num) (by decide +kernel) h
    · exact small 555 x 580 593 (by norm_num) (by decide +kernel) h
    · exact small 555 x 581 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 582 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 583 599 (by norm_num) (by decide +kernel) h
    · exact small 555 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 555 x 585 607 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 555 x 589 613 (by norm_num) (by decide +kernel) h
    · exact small 555 x 590 607 (by norm_num) (by decide +kernel) h
    · exact small 555 x 591 599 (by norm_num) (by decide +kernel) h
    · exact small 555 x 592 599 (by norm_num) (by decide +kernel) h
  · exact big 555 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c556 (x l : ℕ) (hl : 556 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (556 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 563 with hl2 | hl2
  · interval_cases l
    · exact pc 562 281 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 556 x l 563 (by norm_num) hl2 (by decide +kernel) h

theorem c557 (x l : ℕ) (hl : 557 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (557 : ℕ).factorial = l.factorial) : False := by
  exact big 557 x l 563 (by norm_num) (by omega) (by decide +kernel) h

theorem c558 (x l : ℕ) (hl : 558 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (558 : ℕ).factorial = l.factorial) : False := by
  exact big 558 x l 563 (by norm_num) (by omega) (by decide +kernel) h

theorem c559 (x l : ℕ) (hl : 559 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (559 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 559 x 565 571 (by norm_num) (by decide +kernel) h
    · exact pc 566 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 567 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 559 x 569 571 (by norm_num) (by decide +kernel) h
    · exact small 559 x 570 571 (by norm_num) (by decide +kernel) h
    · exact small 559 x 571 577 (by norm_num) (by decide +kernel) h
    · exact small 559 x 572 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 573 577 (by norm_num) (by decide +kernel) h
    · exact small 559 x 574 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 575 577 (by norm_num) (by decide +kernel) h
    · exact small 559 x 576 599 (by norm_num) (by decide +kernel) h
    · exact small 559 x 577 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 578 593 (by norm_num) (by decide +kernel) h
    · exact small 559 x 579 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 580 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 581 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 582 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 583 599 (by norm_num) (by decide +kernel) h
    · exact small 559 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 559 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 559 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 559 x 590 593 (by norm_num) (by decide +kernel) h
    · exact small 559 x 591 593 (by norm_num) (by decide +kernel) h
    · exact small 559 x 592 599 (by norm_num) (by decide +kernel) h
  · exact big 559 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c560 (x l : ℕ) (hl : 560 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (560 : ℕ).factorial = l.factorial) : False := by
  exact big 560 x l 563 (by norm_num) (by omega) (by decide +kernel) h

theorem c561 (x l : ℕ) (hl : 561 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (561 : ℕ).factorial = l.factorial) : False := by
  exact big 561 x l 563 (by norm_num) (by omega) (by decide +kernel) h

theorem c562 (x l : ℕ) (hl : 562 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (562 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 577 with hl2 | hl2
  · interval_cases l
    · exact pc 568 283 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 562 x 569 571 (by norm_num) (by decide +kernel) h
    · exact small 562 x 570 587 (by norm_num) (by decide +kernel) h
    · exact small 562 x 571 601 (by norm_num) (by decide +kernel) h
    · exact small 562 x 572 599 (by norm_num) (by decide +kernel) h
    · exact small 562 x 573 587 (by norm_num) (by decide +kernel) h
    · exact small 562 x 574 593 (by norm_num) (by decide +kernel) h
    · exact small 562 x 575 587 (by norm_num) (by decide +kernel) h
    · exact small 562 x 576 577 (by norm_num) (by decide +kernel) h
  · exact big 562 x l 577 (by norm_num) hl2 (by decide +kernel) h

theorem c563 (x l : ℕ) (hl : 563 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (563 : ℕ).factorial = l.factorial) : False := by
  exact big 563 x l 569 (by norm_num) (by omega) (by decide +kernel) h

theorem c564 (x l : ℕ) (hl : 564 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (564 : ℕ).factorial = l.factorial) : False := by
  exact big 564 x l 569 (by norm_num) (by omega) (by decide +kernel) h

theorem c565 (x l : ℕ) (hl : 565 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (565 : ℕ).factorial = l.factorial) : False := by
  exact big 565 x l 569 (by norm_num) (by omega) (by decide +kernel) h

theorem c566 (x l : ℕ) (hl : 566 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (566 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 577 with hl2 | hl2
  · interval_cases l
    · exact small 566 x 572 577 (by norm_num) (by decide +kernel) h
    · exact small 566 x 573 577 (by norm_num) (by decide +kernel) h
    · exact small 566 x 574 599 (by norm_num) (by decide +kernel) h
    · exact small 566 x 575 577 (by norm_num) (by decide +kernel) h
    · exact small 566 x 576 577 (by norm_num) (by decide +kernel) h
  · exact big 566 x l 577 (by norm_num) hl2 (by decide +kernel) h

theorem c567 (x l : ℕ) (hl : 567 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (567 : ℕ).factorial = l.factorial) : False := by
  exact big 567 x l 571 (by norm_num) (by omega) (by decide +kernel) h

theorem c568 (x l : ℕ) (hl : 568 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (568 : ℕ).factorial = l.factorial) : False := by
  exact big 568 x l 571 (by norm_num) (by omega) (by decide +kernel) h

theorem c569 (x l : ℕ) (hl : 569 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (569 : ℕ).factorial = l.factorial) : False := by
  exact big 569 x l 571 (by norm_num) (by omega) (by decide +kernel) h

theorem c570 (x l : ℕ) (hl : 570 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (570 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 577 with hl2 | hl2
  · interval_cases l
    · exact small 570 x 576 577 (by norm_num) (by decide +kernel) h
  · exact big 570 x l 577 (by norm_num) hl2 (by decide +kernel) h

theorem c571 (x l : ℕ) (hl : 571 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (571 : ℕ).factorial = l.factorial) : False := by
  exact big 571 x l 577 (by norm_num) (by omega) (by decide +kernel) h

theorem c572 (x l : ℕ) (hl : 572 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (572 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 587 with hl2 | hl2
  · interval_cases l
    · exact small 572 x 578 587 (by norm_num) (by decide +kernel) h
    · exact small 572 x 579 587 (by norm_num) (by decide +kernel) h
    · exact small 572 x 580 601 (by norm_num) (by decide +kernel) h
    · exact small 572 x 581 593 (by norm_num) (by decide +kernel) h
    · exact small 572 x 582 587 (by norm_num) (by decide +kernel) h
    · exact small 572 x 583 587 (by norm_num) (by decide +kernel) h
    · exact small 572 x 584 593 (by norm_num) (by decide +kernel) h
    · exact small 572 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 572 x l 587 (by norm_num) hl2 (by decide +kernel) h

theorem c573 (x l : ℕ) (hl : 573 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (573 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 587 with hl2 | hl2
  · interval_cases l
    · exact small 573 x 579 587 (by norm_num) (by decide +kernel) h
    · exact small 573 x 580 593 (by norm_num) (by decide +kernel) h
    · exact small 573 x 581 593 (by norm_num) (by decide +kernel) h
    · exact small 573 x 582 601 (by norm_num) (by decide +kernel) h
    · exact small 573 x 583 599 (by norm_num) (by decide +kernel) h
    · exact small 573 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 573 x 585 599 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 573 x l 587 (by norm_num) hl2 (by decide +kernel) h

theorem c574 (x l : ℕ) (hl : 574 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (574 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 587 with hl2 | hl2
  · interval_cases l
    · exact small 574 x 580 587 (by norm_num) (by decide +kernel) h
    · exact small 574 x 581 587 (by norm_num) (by decide +kernel) h
    · exact small 574 x 582 587 (by norm_num) (by decide +kernel) h
    · exact small 574 x 583 601 (by norm_num) (by decide +kernel) h
    · exact small 574 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 574 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 574 x l 587 (by norm_num) hl2 (by decide +kernel) h

theorem c575 (x l : ℕ) (hl : 575 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (575 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 575 x 581 587 (by norm_num) (by decide +kernel) h
    · exact small 575 x 582 587 (by norm_num) (by decide +kernel) h
    · exact small 575 x 583 587 (by norm_num) (by decide +kernel) h
    · exact small 575 x 584 593 (by norm_num) (by decide +kernel) h
    · exact small 575 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 575 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 575 x 590 593 (by norm_num) (by decide +kernel) h
    · exact small 575 x 591 599 (by norm_num) (by decide +kernel) h
    · exact small 575 x 592 593 (by norm_num) (by decide +kernel) h
  · exact big 575 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c576 (x l : ℕ) (hl : 576 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (576 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 576 x 582 599 (by norm_num) (by decide +kernel) h
    · exact small 576 x 583 593 (by norm_num) (by decide +kernel) h
    · exact small 576 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 576 x 585 593 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 576 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 576 x 590 601 (by norm_num) (by decide +kernel) h
    · exact small 576 x 591 599 (by norm_num) (by decide +kernel) h
    · exact small 576 x 592 593 (by norm_num) (by decide +kernel) h
  · exact big 576 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c577 (x l : ℕ) (hl : 577 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (577 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 587 with hl2 | hl2
  · interval_cases l
    · exact small 577 x 583 587 (by norm_num) (by decide +kernel) h
    · exact small 577 x 584 607 (by norm_num) (by decide +kernel) h
    · exact small 577 x 585 593 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 577 x l 587 (by norm_num) hl2 (by decide +kernel) h

theorem c578 (x l : ℕ) (hl : 578 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (578 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 578 x 584 587 (by norm_num) (by decide +kernel) h
    · exact small 578 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 578 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 578 x 590 613 (by norm_num) (by decide +kernel) h
    · exact small 578 x 591 617 (by norm_num) (by decide +kernel) h
    · exact small 578 x 592 593 (by norm_num) (by decide +kernel) h
  · exact big 578 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c579 (x l : ℕ) (hl : 579 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (579 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 613 with hl2 | hl2
  · interval_cases l
    · exact small 579 x 585 587 (by norm_num) (by decide +kernel) h
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 587 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 588 293 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 579 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 579 x 590 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 591 593 (by norm_num) (by decide +kernel) h
    · exact small 579 x 592 593 (by norm_num) (by decide +kernel) h
    · exact small 579 x 593 601 (by norm_num) (by decide +kernel) h
    · exact small 579 x 594 599 (by norm_num) (by decide +kernel) h
    · exact small 579 x 595 601 (by norm_num) (by decide +kernel) h
    · exact small 579 x 596 599 (by norm_num) (by decide +kernel) h
    · exact small 579 x 597 599 (by norm_num) (by decide +kernel) h
    · exact small 579 x 598 599 (by norm_num) (by decide +kernel) h
    · exact small 579 x 599 607 (by norm_num) (by decide +kernel) h
    · exact small 579 x 600 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 601 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 602 607 (by norm_num) (by decide +kernel) h
    · exact small 579 x 603 617 (by norm_num) (by decide +kernel) h
    · exact small 579 x 604 641 (by norm_num) (by decide +kernel) h
    · exact small 579 x 605 617 (by norm_num) (by decide +kernel) h
    · exact small 579 x 606 619 (by norm_num) (by decide +kernel) h
    · exact small 579 x 607 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 608 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 609 613 (by norm_num) (by decide +kernel) h
    · exact small 579 x 610 617 (by norm_num) (by decide +kernel) h
    · exact small 579 x 611 619 (by norm_num) (by decide +kernel) h
    · exact small 579 x 612 613 (by norm_num) (by decide +kernel) h
  · exact big 579 x l 613 (by norm_num) hl2 (by decide +kernel) h

theorem c580 (x l : ℕ) (hl : 580 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (580 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 587 with hl2 | hl2
  · interval_cases l
    · exact pc 586 293 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 580 x l 587 (by norm_num) hl2 (by decide +kernel) h

theorem c581 (x l : ℕ) (hl : 581 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (581 : ℕ).factorial = l.factorial) : False := by
  exact big 581 x l 587 (by norm_num) (by omega) (by decide +kernel) h

theorem c582 (x l : ℕ) (hl : 582 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (582 : ℕ).factorial = l.factorial) : False := by
  exact big 582 x l 587 (by norm_num) (by omega) (by decide +kernel) h

theorem c583 (x l : ℕ) (hl : 583 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (583 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 617 with hl2 | hl2
  · interval_cases l
    · exact small 583 x 589 593 (by norm_num) (by decide +kernel) h
    · exact small 583 x 590 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 591 607 (by norm_num) (by decide +kernel) h
    · exact small 583 x 592 601 (by norm_num) (by decide +kernel) h
    · exact small 583 x 593 601 (by norm_num) (by decide +kernel) h
    · exact small 583 x 594 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 595 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 596 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 597 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 598 599 (by norm_num) (by decide +kernel) h
    · exact small 583 x 599 617 (by norm_num) (by decide +kernel) h
    · exact small 583 x 600 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 601 607 (by norm_num) (by decide +kernel) h
    · exact small 583 x 602 607 (by norm_num) (by decide +kernel) h
    · exact small 583 x 603 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 604 641 (by norm_num) (by decide +kernel) h
    · exact small 583 x 605 631 (by norm_num) (by decide +kernel) h
    · exact small 583 x 606 607 (by norm_num) (by decide +kernel) h
    · exact small 583 x 607 617 (by norm_num) (by decide +kernel) h
    · exact small 583 x 608 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 609 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 610 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 611 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 612 613 (by norm_num) (by decide +kernel) h
    · exact small 583 x 613 617 (by norm_num) (by decide +kernel) h
    · exact pc 614 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 615 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 616 307 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 583 x l 617 (by norm_num) hl2 (by decide +kernel) h

theorem c584 (x l : ℕ) (hl : 584 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (584 : ℕ).factorial = l.factorial) : False := by
  exact big 584 x l 587 (by norm_num) (by omega) (by decide +kernel) h

theorem c585 (x l : ℕ) (hl : 585 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (585 : ℕ).factorial = l.factorial) : False := by
  exact big 585 x l 587 (by norm_num) (by omega) (by decide +kernel) h

theorem c586 (x l : ℕ) (hl : 586 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (586 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 593 with hl2 | hl2
  · interval_cases l
    · exact small 586 x 592 599 (by norm_num) (by decide +kernel) h
  · exact big 586 x l 593 (by norm_num) hl2 (by decide +kernel) h

theorem c587 (x l : ℕ) (hl : 587 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (587 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 599 with hl2 | hl2
  · interval_cases l
    · exact small 587 x 593 599 (by norm_num) (by decide +kernel) h
    · exact small 587 x 594 601 (by norm_num) (by decide +kernel) h
    · exact small 587 x 595 599 (by norm_num) (by decide +kernel) h
    · exact small 587 x 596 599 (by norm_num) (by decide +kernel) h
    · exact small 587 x 597 601 (by norm_num) (by decide +kernel) h
    · exact small 587 x 598 599 (by norm_num) (by decide +kernel) h
  · exact big 587 x l 599 (by norm_num) hl2 (by decide +kernel) h

theorem c588 (x l : ℕ) (hl : 588 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (588 : ℕ).factorial = l.factorial) : False := by
  exact big 588 x l 593 (by norm_num) (by omega) (by decide +kernel) h

theorem c589 (x l : ℕ) (hl : 589 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (589 : ℕ).factorial = l.factorial) : False := by
  exact big 589 x l 593 (by norm_num) (by omega) (by decide +kernel) h

theorem c590 (x l : ℕ) (hl : 590 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (590 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 599 with hl2 | hl2
  · interval_cases l
    · exact small 590 x 596 613 (by norm_num) (by decide +kernel) h
    · exact small 590 x 597 599 (by norm_num) (by decide +kernel) h
    · exact small 590 x 598 599 (by norm_num) (by decide +kernel) h
  · exact big 590 x l 599 (by norm_num) hl2 (by decide +kernel) h

theorem c591 (x l : ℕ) (hl : 591 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (591 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 601 with hl2 | hl2
  · interval_cases l
    · exact small 591 x 597 599 (by norm_num) (by decide +kernel) h
    · exact small 591 x 598 601 (by norm_num) (by decide +kernel) h
    · exact small 591 x 599 601 (by norm_num) (by decide +kernel) h
    · exact small 591 x 600 607 (by norm_num) (by decide +kernel) h
  · exact big 591 x l 601 (by norm_num) hl2 (by decide +kernel) h

theorem c592 (x l : ℕ) (hl : 592 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (592 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 601 with hl2 | hl2
  · interval_cases l
    · exact small 592 x 598 599 (by norm_num) (by decide +kernel) h
    · exact small 592 x 599 601 (by norm_num) (by decide +kernel) h
    · exact small 592 x 600 601 (by norm_num) (by decide +kernel) h
  · exact big 592 x l 601 (by norm_num) hl2 (by decide +kernel) h

theorem c593 (x l : ℕ) (hl : 593 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (593 : ℕ).factorial = l.factorial) : False := by
  exact big 593 x l 599 (by norm_num) (by omega) (by decide +kernel) h

theorem c594 (x l : ℕ) (hl : 594 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (594 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 607 with hl2 | hl2
  · interval_cases l
    · exact small 594 x 600 601 (by norm_num) (by decide +kernel) h
    · exact small 594 x 601 607 (by norm_num) (by decide +kernel) h
    · exact small 594 x 602 619 (by norm_num) (by decide +kernel) h
    · exact small 594 x 603 607 (by norm_num) (by decide +kernel) h
    · exact small 594 x 604 617 (by norm_num) (by decide +kernel) h
    · exact small 594 x 605 613 (by norm_num) (by decide +kernel) h
    · exact small 594 x 606 607 (by norm_num) (by decide +kernel) h
  · exact big 594 x l 607 (by norm_num) hl2 (by decide +kernel) h

theorem c595 (x l : ℕ) (hl : 595 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (595 : ℕ).factorial = l.factorial) : False := by
  exact big 595 x l 599 (by norm_num) (by omega) (by decide +kernel) h

theorem c596 (x l : ℕ) (hl : 596 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (596 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 619 with hl2 | hl2
  · interval_cases l
    · exact small 596 x 602 607 (by norm_num) (by decide +kernel) h
    · exact small 596 x 603 617 (by norm_num) (by decide +kernel) h
    · exact small 596 x 604 607 (by norm_num) (by decide +kernel) h
    · exact small 596 x 605 617 (by norm_num) (by decide +kernel) h
    · exact small 596 x 606 617 (by norm_num) (by decide +kernel) h
    · exact small 596 x 607 631 (by norm_num) (by decide +kernel) h
    · exact small 596 x 608 613 (by norm_num) (by decide +kernel) h
    · exact small 596 x 609 617 (by norm_num) (by decide +kernel) h
    · exact small 596 x 610 617 (by norm_num) (by decide +kernel) h
    · exact small 596 x 611 613 (by norm_num) (by decide +kernel) h
    · exact small 596 x 612 613 (by norm_num) (by decide +kernel) h
    · exact small 596 x 613 617 (by norm_num) (by decide +kernel) h
    · exact pc 614 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 615 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 616 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact small 596 x 617 619 (by norm_num) (by decide +kernel) h
    · exact small 596 x 618 631 (by norm_num) (by decide +kernel) h
  · exact big 596 x l 619 (by norm_num) hl2 (by decide +kernel) h

theorem c597 (x l : ℕ) (hl : 597 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (597 : ℕ).factorial = l.factorial) : False := by
  exact big 597 x l 599 (by norm_num) (by omega) (by decide +kernel) h

theorem c598 (x l : ℕ) (hl : 598 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (598 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 607 with hl2 | hl2
  · interval_cases l
    · exact small 598 x 604 613 (by norm_num) (by decide +kernel) h
    · exact small 598 x 605 613 (by norm_num) (by decide +kernel) h
    · exact small 598 x 606 607 (by norm_num) (by decide +kernel) h
  · exact big 598 x l 607 (by norm_num) hl2 (by decide +kernel) h

theorem c599 (x l : ℕ) (hl : 599 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (599 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 617 with hl2 | hl2
  · interval_cases l
    · exact small 599 x 605 619 (by norm_num) (by decide +kernel) h
    · exact small 599 x 606 613 (by norm_num) (by decide +kernel) h
    · exact small 599 x 607 613 (by norm_num) (by decide +kernel) h
    · exact small 599 x 608 613 (by norm_num) (by decide +kernel) h
    · exact small 599 x 609 643 (by norm_num) (by decide +kernel) h
    · exact small 599 x 610 613 (by norm_num) (by decide +kernel) h
    · exact small 599 x 611 617 (by norm_num) (by decide +kernel) h
    · exact small 599 x 612 617 (by norm_num) (by decide +kernel) h
    · exact small 599 x 613 617 (by norm_num) (by decide +kernel) h
    · exact pc 614 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 615 307 (by norm_num) (by norm_num) (by norm_num) hc
    · exact pc 616 307 (by norm_num) (by norm_num) (by norm_num) hc
  · exact big 599 x l 617 (by norm_num) hl2 (by decide +kernel) h

theorem c600 (x l : ℕ) (hl : 600 + 6 ≤ l) (hc : ∀ p : ℕ, p.Prime → 2 * p ≤ l → 2 * p + 3 ≤ l)
    (h : x ^ 2 + (600 : ℕ).factorial = l.factorial) : False := by
  rcases Nat.lt_or_ge l 607 with hl2 | hl2
  · interval_cases l
    · exact small 600 x 606 617 (by norm_num) (by decide +kernel) h
  · exact big 600 x l 607 (by norm_num) hl2 (by decide +kernel) h

end OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a358074_R2_H1_R1_H2_R1.H1 := by
  intro i j k l x y z w N h1 h2 _ hij hjk hkl hx _ _ hw _ _ _ _ _ hw0 hc hne _ hlk
  subst hw0
  have h : x ^ 2 + i.factorial = l.factorial := by rw [hx, ← hw]; simp
  have hl : i + 6 ≤ l := by omega
  interval_cases i
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c301 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c302 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c303 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c304 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c305 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c306 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c307 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c308 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c309 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c310 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c311 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c312 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c313 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c314 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c315 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c316 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c317 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c318 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c319 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c320 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c321 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c322 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c323 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c324 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c325 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c326 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c327 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c328 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c329 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c330 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c331 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c332 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c333 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c334 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c335 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c336 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c337 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c338 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c339 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c340 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c341 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c342 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c343 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c344 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c345 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c346 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c347 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c348 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c349 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c350 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c351 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c352 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c353 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c354 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c355 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c356 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c357 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c358 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c359 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c360 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c361 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c362 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c363 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c364 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c365 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c366 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c367 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c368 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c369 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c370 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c371 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c372 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c373 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c374 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c375 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c376 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c377 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c378 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c379 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c380 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c381 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c382 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c383 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c384 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c385 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c386 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c387 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c388 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c389 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c390 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c391 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c392 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c393 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c394 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c395 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c396 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c397 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c398 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c399 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c400 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c401 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c402 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c403 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c404 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c405 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c406 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c407 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c408 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c409 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c410 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c411 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c412 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c413 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c414 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c415 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c416 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c417 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c418 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c419 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c420 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c421 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c422 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c423 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c424 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c425 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c426 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c427 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c428 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c429 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c430 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c431 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c432 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c433 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c434 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c435 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c436 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c437 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c438 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c439 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c440 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c441 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c442 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c443 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c444 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c445 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c446 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c447 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c448 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c449 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c450 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c451 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c452 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c453 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c454 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c455 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c456 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c457 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c458 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c459 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c460 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c461 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c462 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c463 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c464 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c465 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c466 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c467 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c468 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c469 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c470 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c471 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c472 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c473 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c474 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c475 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c476 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c477 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c478 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c479 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c480 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c481 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c482 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c483 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c484 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c485 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c486 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c487 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c488 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c489 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c490 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c491 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c492 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c493 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c494 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c495 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c496 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c497 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c498 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c499 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c500 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c501 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c502 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c503 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c504 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c505 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c506 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c507 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c508 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c509 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c510 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c511 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c512 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c513 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c514 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c515 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c516 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c517 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c518 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c519 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c520 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c521 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c522 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c523 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c524 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c525 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c526 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c527 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c528 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c529 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c530 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c531 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c532 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c533 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c534 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c535 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c536 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c537 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c538 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c539 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c540 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c541 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c542 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c543 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c544 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c545 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c546 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c547 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c548 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c549 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c550 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c551 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c552 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c553 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c554 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c555 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c556 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c557 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c558 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c559 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c560 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c561 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c562 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c563 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c564 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c565 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c566 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c567 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c568 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c569 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c570 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c571 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c572 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c573 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c574 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c575 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c576 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c577 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c578 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c579 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c580 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c581 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c582 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c583 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c584 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c585 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c586 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c587 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c588 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c589 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c590 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c591 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c592 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c593 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c594 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c595 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c596 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c597 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c598 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c599 x l hl hc h
  · exact OMA.P_oeis_a358074_R2_H1_R1_H2_R1_H1.c600 x l hl hc h
