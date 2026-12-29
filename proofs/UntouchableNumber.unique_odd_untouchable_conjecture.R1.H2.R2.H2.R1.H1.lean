import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1

-- Step UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H2.R1
-- Credit: @bobcy2015
-- H1 := ∀ m : ℕ, 129 ≤ m → m ≤ 429 → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →     ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q


set_option maxRecDepth 4000 in
private theorem prime_3 : Nat.Prime 3 := by decide
set_option maxRecDepth 4000 in
private theorem prime_5 : Nat.Prime 5 := by decide
set_option maxRecDepth 4000 in
private theorem prime_7 : Nat.Prime 7 := by decide
set_option maxRecDepth 4000 in
private theorem prime_11 : Nat.Prime 11 := by decide
set_option maxRecDepth 4000 in
private theorem prime_13 : Nat.Prime 13 := by decide
set_option maxRecDepth 4000 in
private theorem prime_17 : Nat.Prime 17 := by decide
set_option maxRecDepth 4000 in
private theorem prime_19 : Nat.Prime 19 := by decide
set_option maxRecDepth 4000 in
private theorem prime_29 : Nat.Prime 29 := by decide
set_option maxRecDepth 4000 in
private theorem prime_127 : Nat.Prime 127 := by decide
set_option maxRecDepth 4000 in
private theorem prime_131 : Nat.Prime 131 := by decide
set_option maxRecDepth 4000 in
private theorem prime_139 : Nat.Prime 139 := by decide
set_option maxRecDepth 4000 in
private theorem prime_151 : Nat.Prime 151 := by decide
set_option maxRecDepth 4000 in
private theorem prime_157 : Nat.Prime 157 := by decide
set_option maxRecDepth 4000 in
private theorem prime_163 : Nat.Prime 163 := by decide
set_option maxRecDepth 4000 in
private theorem prime_167 : Nat.Prime 167 := by decide
set_option maxRecDepth 4000 in
private theorem prime_173 : Nat.Prime 173 := by decide
set_option maxRecDepth 4000 in
private theorem prime_179 : Nat.Prime 179 := by decide
set_option maxRecDepth 4000 in
private theorem prime_181 : Nat.Prime 181 := by decide
set_option maxRecDepth 4000 in
private theorem prime_191 : Nat.Prime 191 := by decide
set_option maxRecDepth 4000 in
private theorem prime_193 : Nat.Prime 193 := by decide
set_option maxRecDepth 4000 in
private theorem prime_199 : Nat.Prime 199 := by decide
set_option maxRecDepth 4000 in
private theorem prime_211 : Nat.Prime 211 := by decide
set_option maxRecDepth 4000 in
private theorem prime_223 : Nat.Prime 223 := by decide
set_option maxRecDepth 4000 in
private theorem prime_227 : Nat.Prime 227 := by decide
set_option maxRecDepth 4000 in
private theorem prime_229 : Nat.Prime 229 := by decide
set_option maxRecDepth 4000 in
private theorem prime_233 : Nat.Prime 233 := by decide
set_option maxRecDepth 4000 in
private theorem prime_239 : Nat.Prime 239 := by decide
set_option maxRecDepth 4000 in
private theorem prime_241 : Nat.Prime 241 := by decide
set_option maxRecDepth 4000 in
private theorem prime_251 : Nat.Prime 251 := by decide
set_option maxRecDepth 4000 in
private theorem prime_257 : Nat.Prime 257 := by decide
set_option maxRecDepth 4000 in
private theorem prime_263 : Nat.Prime 263 := by decide
set_option maxRecDepth 4000 in
private theorem prime_271 : Nat.Prime 271 := by decide
set_option maxRecDepth 4000 in
private theorem prime_277 : Nat.Prime 277 := by decide
set_option maxRecDepth 4000 in
private theorem prime_283 : Nat.Prime 283 := by decide
set_option maxRecDepth 4000 in
private theorem prime_293 : Nat.Prime 293 := by decide
set_option maxRecDepth 4000 in
private theorem prime_307 : Nat.Prime 307 := by decide
set_option maxRecDepth 4000 in
private theorem prime_311 : Nat.Prime 311 := by decide
set_option maxRecDepth 4000 in
private theorem prime_313 : Nat.Prime 313 := by decide
set_option maxRecDepth 4000 in
private theorem prime_317 : Nat.Prime 317 := by decide
set_option maxRecDepth 4000 in
private theorem prime_331 : Nat.Prime 331 := by decide
set_option maxRecDepth 4000 in
private theorem prime_337 : Nat.Prime 337 := by decide
set_option maxRecDepth 4000 in
private theorem prime_347 : Nat.Prime 347 := by decide
set_option maxRecDepth 4000 in
private theorem prime_349 : Nat.Prime 349 := by decide
set_option maxRecDepth 4000 in
private theorem prime_353 : Nat.Prime 353 := by decide
set_option maxRecDepth 4000 in
private theorem prime_359 : Nat.Prime 359 := by decide
set_option maxRecDepth 4000 in
private theorem prime_367 : Nat.Prime 367 := by decide
set_option maxRecDepth 4000 in
private theorem prime_373 : Nat.Prime 373 := by decide
set_option maxRecDepth 4000 in
private theorem prime_379 : Nat.Prime 379 := by decide
set_option maxRecDepth 4000 in
private theorem prime_383 : Nat.Prime 383 := by decide
set_option maxRecDepth 4000 in
private theorem prime_389 : Nat.Prime 389 := by decide
set_option maxRecDepth 4000 in
private theorem prime_397 : Nat.Prime 397 := by decide
set_option maxRecDepth 4000 in
private theorem prime_401 : Nat.Prime 401 := by decide
set_option maxRecDepth 4000 in
private theorem prime_409 : Nat.Prime 409 := by decide
set_option maxRecDepth 4000 in
private theorem prime_419 : Nat.Prime 419 := by decide
set_option maxRecDepth 4000 in
private theorem prime_421 : Nat.Prime 421 := by decide

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1.H1
  intro m _ _ hmod _
  interval_cases m <;> norm_num at hmod
  · exact ⟨3, 127, prime_3, prime_127, by decide, by decide⟩
  · exact ⟨3, 131, prime_3, prime_131, by decide, by decide⟩
  · exact ⟨7, 131, prime_7, prime_131, by decide, by decide⟩
  · exact ⟨3, 139, prime_3, prime_139, by decide, by decide⟩
  · exact ⟨7, 139, prime_7, prime_139, by decide, by decide⟩
  · exact ⟨11, 139, prime_11, prime_139, by decide, by decide⟩
  · exact ⟨3, 151, prime_3, prime_151, by decide, by decide⟩
  · exact ⟨7, 151, prime_7, prime_151, by decide, by decide⟩
  · exact ⟨5, 157, prime_5, prime_157, by decide, by decide⟩
  · exact ⟨3, 163, prime_3, prime_163, by decide, by decide⟩
  · exact ⟨3, 167, prime_3, prime_167, by decide, by decide⟩
  · exact ⟨7, 167, prime_7, prime_167, by decide, by decide⟩
  · exact ⟨5, 173, prime_5, prime_173, by decide, by decide⟩
  · exact ⟨3, 179, prime_3, prime_179, by decide, by decide⟩
  · exact ⟨5, 181, prime_5, prime_181, by decide, by decide⟩
  · exact ⟨11, 179, prime_11, prime_179, by decide, by decide⟩
  · exact ⟨3, 191, prime_3, prime_191, by decide, by decide⟩
  · exact ⟨5, 193, prime_5, prime_193, by decide, by decide⟩
  · exact ⟨3, 199, prime_3, prime_199, by decide, by decide⟩
  · exact ⟨7, 199, prime_7, prime_199, by decide, by decide⟩
  · exact ⟨11, 199, prime_11, prime_199, by decide, by decide⟩
  · exact ⟨3, 211, prime_3, prime_211, by decide, by decide⟩
  · exact ⟨7, 211, prime_7, prime_211, by decide, by decide⟩
  · exact ⟨11, 211, prime_11, prime_211, by decide, by decide⟩
  · exact ⟨3, 223, prime_3, prime_223, by decide, by decide⟩
  · exact ⟨3, 227, prime_3, prime_227, by decide, by decide⟩
  · exact ⟨5, 229, prime_5, prime_229, by decide, by decide⟩
  · exact ⟨5, 233, prime_5, prime_233, by decide, by decide⟩
  · exact ⟨3, 239, prime_3, prime_239, by decide, by decide⟩
  · exact ⟨5, 241, prime_5, prime_241, by decide, by decide⟩
  · exact ⟨11, 239, prime_11, prime_239, by decide, by decide⟩
  · exact ⟨3, 251, prime_3, prime_251, by decide, by decide⟩
  · exact ⟨7, 251, prime_7, prime_251, by decide, by decide⟩
  · exact ⟨5, 257, prime_5, prime_257, by decide, by decide⟩
  · exact ⟨3, 263, prime_3, prime_263, by decide, by decide⟩
  · exact ⟨7, 263, prime_7, prime_263, by decide, by decide⟩
  · exact ⟨3, 271, prime_3, prime_271, by decide, by decide⟩
  · exact ⟨7, 271, prime_7, prime_271, by decide, by decide⟩
  · exact ⟨5, 277, prime_5, prime_277, by decide, by decide⟩
  · exact ⟨3, 283, prime_3, prime_283, by decide, by decide⟩
  · exact ⟨7, 283, prime_7, prime_283, by decide, by decide⟩
  · exact ⟨11, 283, prime_11, prime_283, by decide, by decide⟩
  · exact ⟨5, 293, prime_5, prime_293, by decide, by decide⟩
  · exact ⟨19, 283, prime_19, prime_283, by decide, by decide⟩
  · exact ⟨13, 293, prime_13, prime_293, by decide, by decide⟩
  · exact ⟨3, 307, prime_3, prime_307, by decide, by decide⟩
  · exact ⟨3, 311, prime_3, prime_311, by decide, by decide⟩
  · exact ⟨5, 313, prime_5, prime_313, by decide, by decide⟩
  · exact ⟨5, 317, prime_5, prime_317, by decide, by decide⟩
  · exact ⟨13, 313, prime_13, prime_313, by decide, by decide⟩
  · exact ⟨13, 317, prime_13, prime_317, by decide, by decide⟩
  · exact ⟨3, 331, prime_3, prime_331, by decide, by decide⟩
  · exact ⟨7, 331, prime_7, prime_331, by decide, by decide⟩
  · exact ⟨5, 337, prime_5, prime_337, by decide, by decide⟩
  · exact ⟨29, 317, prime_29, prime_317, by decide, by decide⟩
  · exact ⟨3, 347, prime_3, prime_347, by decide, by decide⟩
  · exact ⟨5, 349, prime_5, prime_349, by decide, by decide⟩
  · exact ⟨5, 353, prime_5, prime_353, by decide, by decide⟩
  · exact ⟨3, 359, prime_3, prime_359, by decide, by decide⟩
  · exact ⟨7, 359, prime_7, prime_359, by decide, by decide⟩
  · exact ⟨3, 367, prime_3, prime_367, by decide, by decide⟩
  · exact ⟨7, 367, prime_7, prime_367, by decide, by decide⟩
  · exact ⟨5, 373, prime_5, prime_373, by decide, by decide⟩
  · exact ⟨3, 379, prime_3, prime_379, by decide, by decide⟩
  · exact ⟨3, 383, prime_3, prime_383, by decide, by decide⟩
  · exact ⟨7, 383, prime_7, prime_383, by decide, by decide⟩
  · exact ⟨5, 389, prime_5, prime_389, by decide, by decide⟩
  · exact ⟨19, 379, prime_19, prime_379, by decide, by decide⟩
  · exact ⟨5, 397, prime_5, prime_397, by decide, by decide⟩
  · exact ⟨5, 401, prime_5, prime_401, by decide, by decide⟩
  · exact ⟨13, 397, prime_13, prime_397, by decide, by decide⟩
  · exact ⟨5, 409, prime_5, prime_409, by decide, by decide⟩
  · exact ⟨17, 401, prime_17, prime_401, by decide, by decide⟩
  · exact ⟨3, 419, prime_3, prime_419, by decide, by decide⟩
  · exact ⟨5, 421, prime_5, prime_421, by decide, by decide⟩
