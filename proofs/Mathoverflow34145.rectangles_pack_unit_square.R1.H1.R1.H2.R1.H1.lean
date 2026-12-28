import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1

-- Step Mathoverflow34145.rectangles_pack_unit_square.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Mathoverflow34145.rectangles_pack_unit_square.R1.H1.R1.H2.R1
-- Credit: @benfavre
-- Explicit Paulhus guillotine packing on grid 1/10000 for rectangles 1/(n+1) x 1/(n+2), 1 <= n <= 364.

private def wd (n : ℕ) : ℕ := (10000 + n) / (n + 1)

private def ht (n : ℕ) : ℕ := (10000 + n + 1) / (n + 2)

private lemma wd_mul_ge (n : ℕ) : 10000 ≤ wd n * (n + 1) := by
  unfold wd
  have h1 := Nat.div_add_mod' (10000 + n) (n + 1)
  have h2 := Nat.mod_lt (10000 + n) (by omega : 0 < n + 1)
  omega

private lemma ht_mul_ge (n : ℕ) : 10000 ≤ ht n * (n + 2) := by
  unfold ht
  have h1 := Nat.div_add_mod' (10000 + n + 1) (n + 2)
  have h2 := Nat.mod_lt (10000 + n + 1) (by omega : 0 < n + 2)
  omega

private lemma real_x_step {a b n : ℕ} (h : a + wd n ≤ b) :
    (a : ℝ) / 10000 + 1 / (n + 1 : ℝ) ≤ (b : ℝ) / 10000 := by
  have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (10000 : ℝ) := by norm_num
  have hw : 1 / (n + 1 : ℝ) ≤ (wd n : ℝ) / 10000 := by
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : (10000 : ℝ) ≤ ((wd n * (n + 1) : ℕ) : ℝ) := by exact_mod_cast wd_mul_ge n
    push_cast at hnat
    linarith
  have hab : (a : ℝ) + (wd n : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith

private lemma real_y_step {a b n : ℕ} (h : a + ht n ≤ b) :
    (a : ℝ) / 10000 + 1 / (n + 2 : ℝ) ≤ (b : ℝ) / 10000 := by
  have hpos1 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (10000 : ℝ) := by norm_num
  have hh : 1 / (n + 2 : ℝ) ≤ (ht n : ℝ) / 10000 := by
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : (10000 : ℝ) ≤ ((ht n * (n + 2) : ℕ) : ℝ) := by exact_mod_cast ht_mul_ge n
    push_cast at hnat
    linarith
  have hab : (a : ℝ) + (ht n : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  linarith

private inductive PackTree where
  | E : PackTree
  | H : ℕ → PackTree → PackTree → PackTree
  | V : ℕ → PackTree → PackTree → PackTree

open PackTree in
private def valid (x0 x1 y0 y1 : ℕ) : PackTree → Bool
  | E => true
  | H n r t =>
    decide (x0 + wd n ≤ x1 ∧ y0 + ht n ≤ y1) &&
      valid (x0 + wd n) x1 y0 (y0 + ht n) r &&
      valid x0 x1 (y0 + ht n) y1 t
  | V n t r =>
    decide (x0 + wd n ≤ x1 ∧ y0 + ht n ≤ y1) &&
      valid x0 (x0 + wd n) (y0 + ht n) y1 t &&
      valid (x0 + wd n) x1 y0 y1 r

open PackTree in
private def find (k x0 y0 : ℕ) : PackTree → Option (ℕ × ℕ)
  | E => none
  | H n r t =>
    if k = n then some (x0, y0)
    else (find k (x0 + wd n) y0 r).or (find k x0 (y0 + ht n) t)
  | V n t r =>
    if k = n then some (x0, y0)
    else (find k x0 (y0 + ht n) t).or (find k (x0 + wd n) y0 r)

open PackTree in
private def keyMask : PackTree → ℕ
  | E => 0
  | H n r t => (1 <<< n) ||| keyMask r ||| keyMask t
  | V n t r => (1 <<< n) ||| keyMask t ||| keyMask r

private lemma opt_or_eq_some {α : Type} {a b : Option α} {v : α}
    (h : a.or b = some v) : a = some v ∨ b = some v := by
  cases a with
  | none => exact Or.inr h
  | some u => exact Or.inl h

private lemma opt_or_isSome {α : Type} {a b : Option α}
    (h : a.isSome = true ∨ b.isSome = true) : (a.or b).isSome = true := by
  cases a with
  | none =>
    cases h with
    | inl h1 => cases h1
    | inr h2 => exact h2
  | some u => rfl

private lemma find_isSome_of_testBit (t : PackTree) (k x0 y0 : ℕ)
    (h : (keyMask t).testBit k = true) : (find k x0 y0 t).isSome = true := by
  induction t generalizing x0 y0 with
  | E =>
    simp [keyMask] at h
  | H n r tp ihr iht =>
    simp only [keyMask, Nat.testBit_or, Bool.or_eq_true] at h
    unfold find
    by_cases hkn : k = n
    · simp [hkn]
    · simp only [hkn, ↓reduceIte]
      rcases h with (h1 | h2) | h3
      · rw [Nat.testBit_shiftLeft] at h1
        have : k = n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hsub : k - n = 0 := by
            have hlt : k - n < 1 := by
              by_contra hge
              have hpos : 1 ≤ k - n := by omega
              have hbit : (1 : ℕ).testBit (k - n) = false := by
                have hgt : 1 < 2 ^ (k - n) := by
                  have : 2 ^ 1 ≤ 2 ^ (k - n) := Nat.pow_le_pow_right (by omega) hpos
                  omega
                exact Nat.testBit_lt_two_pow hgt
              rw [hbit] at h1
              exact Bool.false_ne_true h1.2
            omega
          omega
        exact absurd this hkn
      · exact opt_or_isSome (Or.inl (ihr _ _ h2))
      · exact opt_or_isSome (Or.inr (iht _ _ h3))
  | V n tp r iht ihr =>
    simp only [keyMask, Nat.testBit_or, Bool.or_eq_true] at h
    unfold find
    by_cases hkn : k = n
    · simp [hkn]
    · simp only [hkn, ↓reduceIte]
      rcases h with (h1 | h2) | h3
      · rw [Nat.testBit_shiftLeft] at h1
        have : k = n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hsub : k - n = 0 := by
            have hlt : k - n < 1 := by
              by_contra hge
              have hpos : 1 ≤ k - n := by omega
              have hbit : (1 : ℕ).testBit (k - n) = false := by
                have hgt : 1 < 2 ^ (k - n) := by
                  have : 2 ^ 1 ≤ 2 ^ (k - n) := Nat.pow_le_pow_right (by omega) hpos
                  omega
                exact Nat.testBit_lt_two_pow hgt
              rw [hbit] at h1
              exact Bool.false_ne_true h1.2
            omega
          omega
        exact absurd this hkn
      · exact opt_or_isSome (Or.inl (iht _ _ h2))
      · exact opt_or_isSome (Or.inr (ihr _ _ h3))

private lemma find_bounds (t : PackTree) (x0 x1 y0 y1 k px py : ℕ)
    (hv : valid x0 x1 y0 y1 t = true)
    (hf : find k x0 y0 t = some (px, py)) :
    x0 ≤ px ∧ px + wd k ≤ x1 ∧ y0 ≤ py ∧ py + ht k ≤ y1 := by
  induction t generalizing x0 x1 y0 y1 with
  | E =>
    simp [find] at hf
  | H n r tp ihr iht =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hx, hy⟩, hvr⟩, hvt⟩
    unfold find at hf
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, rfl⟩
      omega
    · simp only [hkn, ↓reduceIte] at hf
      rcases opt_or_eq_some hf with hfr | hft
      · have hb := ihr _ _ _ _ hvr hfr
        omega
      · have hb := iht _ _ _ _ hvt hft
        omega
  | V n tp r iht ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hx, hy⟩, hvt⟩, hvr⟩
    unfold find at hf
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, rfl⟩
      omega
    · simp only [hkn, ↓reduceIte] at hf
      rcases opt_or_eq_some hf with hft | hfr
      · have hb := iht _ _ _ _ hvt hft
        omega
      · have hb := ihr _ _ _ _ hvr hfr
        omega

private lemma find_disjoint (t : PackTree) (x0 x1 y0 y1 m n mx my nx ny : ℕ)
    (hv : valid x0 x1 y0 y1 t = true)
    (hm : find m x0 y0 t = some (mx, my))
    (hn : find n x0 y0 t = some (nx, ny))
    (hne : m ≠ n) :
    mx + wd m ≤ nx ∨ nx + wd n ≤ mx ∨ my + ht m ≤ ny ∨ ny + ht n ≤ my := by
  induction t generalizing x0 x1 y0 y1 with
  | E =>
    simp [find] at hm
  | H r rt tp ihr iht =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hx, hy⟩, hvr⟩, hvt⟩
    unfold find at hm hn
    by_cases hmr : m = r
    · subst hmr
      have hnr : n ≠ m := Ne.symm hne
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp only [hnr, ↓reduceIte] at hn
      rcases opt_or_eq_some hn with hnr1 | hnt1
      · have hb := find_bounds rt _ _ _ _ _ _ _ hvr hnr1
        omega
      · have hb := find_bounds tp _ _ _ _ _ _ _ hvt hnt1
        omega
    · by_cases hnr : n = r
      · subst hnr
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨rfl, rfl⟩
        simp only [hmr, ↓reduceIte] at hm
        rcases opt_or_eq_some hm with hmr1 | hmt1
        · have hb := find_bounds rt _ _ _ _ _ _ _ hvr hmr1
          omega
        · have hb := find_bounds tp _ _ _ _ _ _ _ hvt hmt1
          omega
      · simp only [hmr, hnr, ↓reduceIte] at hm hn
        rcases opt_or_eq_some hm with hmr1 | hmt1 <;> rcases opt_or_eq_some hn with hnr1 | hnt1
        · exact ihr _ _ _ _ hvr hmr1 hnr1
        · have hb1 := find_bounds rt _ _ _ _ _ _ _ hvr hmr1
          have hb2 := find_bounds tp _ _ _ _ _ _ _ hvt hnt1
          omega
        · have hb1 := find_bounds tp _ _ _ _ _ _ _ hvt hmt1
          have hb2 := find_bounds rt _ _ _ _ _ _ _ hvr hnr1
          omega
        · exact iht _ _ _ _ hvt hmt1 hnt1
  | V r tp rt iht ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hx, hy⟩, hvt⟩, hvr⟩
    unfold find at hm hn
    by_cases hmr : m = r
    · subst hmr
      have hnr : n ≠ m := Ne.symm hne
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp only [hnr, ↓reduceIte] at hn
      rcases opt_or_eq_some hn with hnt1 | hnr1
      · have hb := find_bounds tp _ _ _ _ _ _ _ hvt hnt1
        omega
      · have hb := find_bounds rt _ _ _ _ _ _ _ hvr hnr1
        omega
    · by_cases hnr : n = r
      · subst hnr
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨rfl, rfl⟩
        simp only [hmr, ↓reduceIte] at hm
        rcases opt_or_eq_some hm with hmt1 | hmr1
        · have hb := find_bounds tp _ _ _ _ _ _ _ hvt hmt1
          omega
        · have hb := find_bounds rt _ _ _ _ _ _ _ hvr hmr1
          omega
      · simp only [hmr, hnr, ↓reduceIte] at hm hn
        rcases opt_or_eq_some hm with hmt1 | hmr1 <;> rcases opt_or_eq_some hn with hnt1 | hnr1
        · exact iht _ _ _ _ hvt hmt1 hnt1
        · have hb1 := find_bounds tp _ _ _ _ _ _ _ hvt hmt1
          have hb2 := find_bounds rt _ _ _ _ _ _ _ hvr hnr1
          omega
        · have hb1 := find_bounds rt _ _ _ _ _ _ _ hvr hmr1
          have hb2 := find_bounds tp _ _ _ _ _ _ _ hvt hnt1
          omega
        · exact ihr _ _ _ _ hvr hmr1 hnr1

open PackTree in
private def myTree : PackTree :=
  (V 1 (V 5 (V 41 E (V 56 (V 157 E (V 188 E (H 189 E E))) (V 57 (V 148 E (V 149 E (H 263 E (V
  343 E E)))) (V 58 (V 141 E (V 142 E (H 347 E (H 348 E E)))) (V 63 (V 119 E (H 136 E E)) (V 65
  (V 113 E (H 156 E E)) (V 66 (V 111 E (H 166 E (V 345 E (V 346 E E)))) (V 67 (V 107 E (H 181 E
  (V 269 E E))) (V 68 (V 105 E (H 199 E (V 228 E E))) (H 69 E (V 103 E (H 167 E (V 276 E
  E))))))))))))) (V 8 (V 14 (V 242 E (V 247 E (V 260 E (V 261 E (V 264 E (V 265 E (V 266 E (V
  267 E (V 268 E (V 275 E (V 277 E (V 278 E (V 279 E (V 280 E (V 281 E (V 282 E (V 283 E
  E))))))))))))))))) (H 22 E (V 81 (H 82 E E) (V 83 (H 84 E E) (H 86 (H 114 E E) (V 87 E (H 112
  E (V 212 E (H 238 E E))))))))) (V 9 (V 12 (V 286 E (V 287 E (V 288 E (V 289 E (V 290 E (V 291
  E (V 292 E (V 293 E (V 294 E (V 295 E (V 296 E (V 297 E (V 298 E (V 299 E (V 300 E (V 301 E
  (V 302 E (V 303 E (V 304 E (V 305 E (V 306 E (V 307 E E)))))))))))))))))))))) (H 43 E (H 44 E
  (H 45 E (V 97 E (V 102 E (H 351 E (H 352 E (H 353 E E))))))))) (H 10 (H 33 E (H 34 E (V 36 E
  (H 254 E (H 255 E (H 256 E (H 257 E (H 258 E (H 259 E (V 284 E E)))))))))) (V 11 (V 160 E (V
  161 E (V 162 E (V 163 E (V 164 E (V 165 E (V 168 E (V 169 E (V 170 E (V 171 E (V 184 E (V 185
  E (V 186 E (V 187 E E)))))))))))))) (H 25 E (H 26 E (V 96 E (V 104 E (V 106 E (H 108 E
  E))))))))))) (H 2 (H 6 (H 42 E (H 46 E (H 47 (H 357 E (H 358 E (H 359 E (H 360 E (H 361 E (H
  362 E (H 363 E E))))))) (H 48 (H 312 E (H 313 E (H 314 E (H 315 E (H 316 E (H 317 E E))))))
  (H 49 (H 270 E (H 271 E (H 272 E (H 273 E (H 274 E E))))) (V 50 E (H 249 E (H 250 E (H 251 E
  (H 252 E (H 253 E E))))))))))) (V 7 (V 71 E (V 72 E (V 73 E (V 74 E (V 75 E (V 77 E (V 78 E
  (V 79 E (V 80 E (H 150 E (H 151 E E))))))))))) (H 24 E (H 27 (H 172 E (H 173 E (H 174 E (H
  175 E (H 176 E (H 183 E E)))))) (H 28 (H 140 E (H 143 E (H 144 E (H 145 E (V 177 E E))))) (V
  52 E (V 53 E (H 243 E (H 244 E (H 245 E (H 246 E E))))))))))) (V 3 (V 18 E (V 23 (V 98 E (V
  99 E (V 100 E (V 101 E E)))) (V 29 (V 55 E (H 64 E E)) (V 30 (V 54 E (H 70 E (V 207 E (V 209
  E (H 227 E E))))) (V 88 (H 90 E (H 91 E (H 92 E (V 155 E (H 208 E E))))) (V 93 (H 94 E (H 95
  E (H 109 E (V 110 E E)))) (V 115 (H 116 E (H 117 E (H 118 E (H 121 E (V 127 E E))))) (V 122
  (H 123 E (H 124 E (H 125 E (H 126 E (H 128 E E))))) (V 129 (H 130 E (H 131 E (H 132 E (H 133
  E (H 134 E (V 211 E (H 344 E E))))))) (H 135 (V 137 E (V 138 E (V 139 E (V 146 E (H 147 E
  E))))) (H 152 (V 153 E (V 154 E (V 190 E (V 191 E (V 192 E (V 193 E E)))))) (V 194 (H 195 E
  (H 196 E (H 197 E (H 198 E (H 200 E (H 201 E E)))))) (V 202 (H 203 E (H 204 E (H 205 E (H 206
  E (H 210 E (H 218 E E)))))) (H 219 (V 220 E (V 221 E (V 234 E (V 235 E (V 236 E (V 237 E
  E)))))) (V 239 (H 240 E (H 241 E (H 308 E (H 309 E (H 310 E (H 311 E (H 318 E E))))))) (H 319
  (V 320 E (V 321 E (V 322 E (V 323 E (V 324 E (V 325 E (V 326 E (V 327 E E)))))))) (V 328 (H
  329 E (H 330 E (H 331 E (H 332 E (H 333 E (H 334 E (H 335 E (H 336 E E)))))))) (H 337 (V 338
  E (V 339 E (V 340 E (V 341 E (V 342 E (V 354 E (V 355 E E))))))) (H 356 (V 364 E E)
  E))))))))))))))))))) (H 4 (H 19 E (H 20 E (H 21 (H 222 E (H 223 E (H 224 E (H 225 E (H 229 E
  (H 230 E (H 231 E (H 232 E (H 233 E (V 262 E E)))))))))) (V 32 E (H 51 E (V 89 E (H 120 E (V
  349 E (V 350 E E))))))))) (V 13 (V 59 E (V 60 E (V 61 E (V 62 E (H 158 E (H 159 E (V 248 E
  E))))))) (V 15 (V 39 E (V 40 E (H 76 E (V 85 E E)))) (V 16 (V 35 E (V 37 E (H 213 E (H 214 E
  (H 215 E (H 216 E (H 217 E (V 226 E E)))))))) (H 17 E (V 31 E (H 38 E (V 178 E (V 179 E (V
  180 E (V 182 E (H 285 E E)))))))))))))))

private lemma myTree_valid : valid 0 10000 5000 10000 myTree = true := by
  decide

private lemma myTree_mask : keyMask myTree = 2 ^ 365 - 2 := by
  decide

private lemma testBit_range {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 365) :
    (2 ^ 365 - 2 : ℕ).testBit k = true := by
  have heq : 2 ^ 365 - 2 = (2 ^ 364 - 1) <<< 1 := by decide
  rw [heq, Nat.testBit_shiftLeft]
  have hlt : k - 1 < 364 := by omega
  simp [hk1, Nat.testBit_two_pow_sub_one, hlt]

private lemma myTree_find_isSome {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 365) :
    (find k 0 5000 myTree).isSome = true := by
  apply find_isSome_of_testBit
  rw [myTree_mask]
  exact testBit_range hk1 hk2

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1.H1 := by
  intro N _ hN
  refine ⟨fun n => ((find n 0 5000 myTree).getD (0, 0)).1 / (10000 : ℝ),
          fun n => ((find n 0 5000 myTree).getD (0, 0)).2 / (10000 : ℝ), ?_, ?_⟩
  · intro n hn1 hn2
    have his := myTree_find_isSome hn1 (by omega)
    rcases Option.isSome_iff_exists.mp his with ⟨⟨px, py⟩, hfp⟩
    have hb := find_bounds myTree 0 10000 5000 10000 n px py myTree_valid hfp
    simp only [hfp, Option.getD_some]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have h1 := real_x_step hb.2.1
      linarith
    · have hy : (5000 : ℝ) ≤ (py : ℝ) := by exact_mod_cast hb.2.2.1
      linarith
    · have h2 := real_y_step hb.2.2.2
      linarith
  · intro m n hm1 hm2 hn1 hn2 hne
    have hism := myTree_find_isSome hm1 (by omega)
    have hisn := myTree_find_isSome hn1 (by omega)
    rcases Option.isSome_iff_exists.mp hism with ⟨⟨mx, my⟩, hfm⟩
    rcases Option.isSome_iff_exists.mp hisn with ⟨⟨nx, ny⟩, hfn⟩
    have hdisj := find_disjoint myTree 0 10000 5000 10000 m n mx my nx ny myTree_valid hfm hfn hne
    simp only [hfm, hfn, Option.getD_some]
    rcases hdisj with h1 | h2 | h3 | h4
    · exact Or.inl (real_x_step h1)
    · exact Or.inr (Or.inl (real_x_step h2))
    · exact Or.inr (Or.inr (Or.inl (real_y_step h3)))
    · exact Or.inr (Or.inr (Or.inr (real_y_step h4)))
