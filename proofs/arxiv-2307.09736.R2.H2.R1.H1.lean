import OMAReductions.R_arxiv_2307_09736_R2_H2_R1

-- Step arxiv-2307.09736.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2307.09736.R2.H2.R1
-- Credit: @cubeysoft
-- The construction and finite certificates below are by @dchaplinsky, adapted from
-- https://github.com/lefttosolve2/open-math-agents/pull/369730
-- commit 3dd9363f1c2b6fa35b2b622e2ca088b9d4b6a5e9, proofs/arxiv-2307.09736.R1.H2.R1.H3.R1.H1.lean.
-- This version supplies the missing helpers under R2 and specializes to @walterreade’s H1.

/-!
# Symmetric sign matrices of every order from 1 through 300

We construct an exact symmetric Hadamard matrix of every order 4k
from 4 to 300. Delete the final 0, 1, 2 or 3 rows and the matching
columns to obtain the desired order. No parity or primality exclusions
are needed in this range. All the finite checks run in the kernel.
-/

namespace SmallSymmetric
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a007299.R2.lean#L65-L91 (via LTS Wiki)
theorem character_correlation {FieldType : Type*} [Field FieldType] [Fintype FieldType] [DecidableEq FieldType]
    (oddChar : ringChar FieldType ≠ 2) (left right : FieldType) (different : left ≠ right) :
    ∑ col : FieldType, quadraticChar FieldType (col - left) * quadraticChar FieldType (col - right) = -1 := by
  classical
  let char := quadraticChar FieldType
  let scale := right - left
  have nonzero : scale ≠ 0 := sub_ne_zero.mpr different.symm
  let perm := (Equiv.mulLeft₀ scale nonzero).trans (Equiv.addRight left)
  have at_col (col : FieldType) : char (perm col - left) * char (perm col - right) =
      char (-1) * (char col * char (1 - col)) := by
    have first : perm col - left = scale * col := by change scale * col + left - left = _; ring
    have second : perm col - right = (-1) * scale * (1 - col) := by
      change (right - left) * col + left - right = -1 * (right - left) * (1 - col)
      ring
    rw [first, second, map_mul, map_mul, map_mul]
    have hs : char scale ^ 2 = 1 := quadraticChar_sq_one nonzero
    calc
      _ = char scale ^ 2 * (char (-1) * (char col * char (1 - col))) := by ring
      _ = _ := by rw [hs, one_mul]
  have jac : ∑ col : FieldType, char col * char (1 - col) = -char (-1) := by
    have hh := jacobiSum_nontrivial_inv (quadraticChar_ne_one oddChar)
    rw [(quadraticChar_isQuadratic FieldType).inv] at hh
    exact hh
  rw [← Equiv.sum_comp perm (fun col => char (col - left) * char (col - right))]
  simp only [at_col, ← Finset.mul_sum, jac]
  have hsq : char (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  nlinarith

-- Generalized from the prime-field proof by @SkanderHelali.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5dd710ead67a00e99c46d2a9f940b994262859a/proofs/arxiv-2307.09736.R1.H2.R1.H1.lean (via LTS Wiki)
lemma paley_three (F : Type) [Field F] [Fintype F] [DecidableEq F] (hne : ringChar F ≠ 2)
    (h : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Option F) (Option F) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  let hh (x : F) : ℤ := quadraticChar F x - if x = 0 then 1 else 0
  have pm (x : F) : hh x = 1 ∨ hh x = -1 := by
    by_cases hx : x = 0
    · simp [hh, hx]
    · simpa only [hh, if_neg hx, sub_zero] using quadraticChar_dichotomy hx
  have rowsum (i : F) : ∑ k : F, hh (k+i) = -1 := by
    calc
      _ = ∑ k : F, hh k := Equiv.sum_comp (Equiv.addRight i) hh
      _ = -1 := by
        simp only [hh, sum_sub_distrib, quadraticChar_sum_zero hne]
        simp
  have corr (i j : F) (hij : i ≠ j) : ∑ k : F, hh (k+i) * hh (k+j) = -1 := by
    have hc : ∑ k : F, quadraticChar F (k+i) * quadraticChar F (k+j) = -1 := by
      simpa only [sub_neg_eq_add] using character_correlation hne (-i) (-j) (neg_injective.ne hij)
    have hneg : quadraticChar F (-j+i) = -quadraticChar F (-i+j) := by
      rw [show -j+i = (-1)*(-i+j) by ring, map_mul, quadraticChar_neg_one hne,
        ZMod.χ₄_nat_three_mod_four h, neg_one_mul]
    -- Only the two positions with a zero character need a correction.
    calc
      _ = ∑ k : F, (quadraticChar F (k+i) * quadraticChar F (k+j)
          - (if k+i = 0 then quadraticChar F (-i+j) else 0)
          - (if k+j = 0 then quadraticChar F (-j+i) else 0)) := by
        apply sum_congr rfl
        intro k _
        by_cases hi : k+i = 0
        · have hj : k+j ≠ 0 := fun hj => hij (add_left_cancel (hi.trans hj.symm))
          rw [if_pos hi, if_neg hj, ← eq_neg_of_add_eq_zero_left hi]
          simp [hh, hi, hj]
        · by_cases hj : k+j = 0
          · rw [if_neg hi, if_pos hj, ← eq_neg_of_add_eq_zero_left hj]
            simp [hh, hi, hj]
          · simp [hh, hi, hj]
      _ = -1 := by
        rw [sum_sub_distrib, sum_sub_distrib, hc]
        simp [add_eq_zero_iff_eq_neg, hneg]
  let H : Matrix (Option F) (Option F) ℤ := Matrix.of fun i j =>
    match i, j with
    | some a, some b => hh (b+a)
    | _, _ => 1
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · rfl
    · rfl
    · exact congrArg hh (add_comm i j)
  · intro i j
    rcases i with _ | i <;> rcases j with _ | j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact pm (j+i)
  · intro i j hij
    rw [Fintype.sum_option]
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · change (1 : ℤ) * 1 + ∑ k : F, 1 * hh (k+j) = 0
      simp only [one_mul, rowsum, add_neg_cancel]
    · change (1 : ℤ) * 1 + ∑ k : F, hh (k+i) * 1 = 0
      simp only [mul_one, rowsum, add_neg_cancel]
    · change (1 : ℤ) * 1 + ∑ k : F, hh (k+i) * hh (k+j) = 0
      rw [one_mul, corr i j (fun he => hij (by rw [he])), add_neg_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5dd710ead67a00e99c46d2a9f940b994262859a/proofs/arxiv-2307.09736.R1.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @SkanderHelali
-- The border construction now has a zero diagonal and uses the even
-- quadratic character of a difference over an arbitrary finite field.
lemma conference_one (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hne : ringChar F ≠ 2) (h : Fintype.card F % 4 = 1) :
    ∃ C : Matrix (Option F) (Option F) ℤ, C.IsSymm ∧ (∀ i, C i i = 0) ∧
      (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0 := by
  let C : Matrix (Option F) (Option F) ℤ := Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | some x, some y => quadraticChar F (y - x)
    | _, _ => 1
  have hm : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one hne]
    exact ZMod.χ₄_nat_one_mod_four h
  have hs (a : F) : ∑ x : F, quadraticChar F (x-a) = 0 :=
    (Equiv.sum_comp (Equiv.subRight a) (quadraticChar F)).trans (quadraticChar_sum_zero hne)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    rintro (_|a) (_|b)
    · rfl
    · rfl
    · rfl
    · change quadraticChar F (a-b) = quadraticChar F (b-a)
      rw [show a-b = (-1)*(b-a) by ring, map_mul, hm, one_mul]
  · rintro (_|a)
    · rfl
    · change quadraticChar F (a-a) = 0
      rw [sub_self, quadraticChar_zero]
  · rintro (_|a) (_|b) hab
    · exact (hab rfl).elim
    · exact Or.inl rfl
    · exact Or.inl rfl
    · have hba : b ≠ a := fun e => hab (congrArg some e.symm)
      exact quadraticChar_dichotomy (sub_ne_zero.mpr hba)
  · intro i j hij
    rw [Fintype.sum_option]
    rcases i with _|a <;> rcases j with _|b
    · exact (hij rfl).elim
    · change (0 : ℤ)*1 + ∑ x : F, 1 * quadraticChar F (x-b) = 0
      simp only [zero_mul, zero_add, one_mul, hs]
    · change (1 : ℤ)*0 + ∑ x : F, quadraticChar F (x-a) * 1 = 0
      simp only [mul_zero, zero_add, mul_one, hs]
    · have hab : a ≠ b := fun e => hij (congrArg some e)
      change (1 : ℤ)*1 + ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) = 0
      rw [character_correlation hne a b hab]
      norm_num

lemma double_rows {ι : Type} [Fintype ι] {M : Matrix ι ι ℤ} (h : M.IsSymm) (i j : ι) :
    (M * M) i j = ∑ k, M i k * M j k := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun k _ => congrArg (M i k * ·) (h.apply j k)

lemma double_sign {ι : Type} [DecidableEq ι] (C : Matrix ι ι ℤ)
    (hz : ∀ i, C i i = 0) (hpm : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (i j : ι) :
    (C + 1) i j = 1 ∨ (C + 1) i j = -1 := by
  by_cases h : i = j
  · subst j
    simp [hz]
  · simpa only [Matrix.add_apply, Matrix.one_apply_ne h, add_zero] using hpm i j h

lemma double_conf {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    (hs : C.IsSymm) (hz : ∀ i, C i i = 0) (hpm : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (ho : ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0) :
    ∃ H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  let A := C + 1
  let B := C - 1
  let H := Matrix.fromBlocks A B B (-A)
  have hA : A.IsSymm := hs.add Matrix.isSymm_one
  have hB : B.IsSymm := hs.sub Matrix.isSymm_one
  have hH : H.IsSymm := hA.fromBlocks hB.eq hA.neg
  refine ⟨H, hH, ?_, ?_⟩
  · have hb (i j : ι) : B i j = 1 ∨ B i j = -1 := by
      by_cases h : i = j
      · subst j
        simp [B, hz]
      · simpa only [B, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero] using hpm i j h
    rintro (i | i) (j | j)
    · exact double_sign C hz hpm i j
    · exact hb i j
    · exact hb i j
    · change -(A i j) = 1 ∨ -(A i j) = -1
      have ha : A i j = 1 ∨ A i j = -1 := double_sign C hz hpm i j
      omega
  · let D := C * C + C * C + 1 + 1
    have hsq : H * H = Matrix.fromBlocks D 0 0 D := by
      unfold H
      rw [Matrix.fromBlocks_multiply]
      unfold A B D
      congr 1 <;> noncomm_ring
    have hd (i j : ι) (h : i ≠ j) : D i j = 0 := by
      simp only [D, Matrix.add_apply, double_rows hs, ho i j h, Matrix.one_apply_ne h, add_zero]
    intro i j h
    rw [← double_rows hH, hsq]
    rcases i with i | i <;> rcases j with j | j
    · exact hd i j (fun e => h (congrArg Sum.inl e))
    · rfl
    · rfl
    · exact hd i j (fun e => h (congrArg Sum.inr e))

lemma field_of_size (q : ℕ) (hq : IsPrimePow q) (h : q%2=1) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧ ringChar F ≠ 2 := by
  obtain ⟨p,k,hp,hk,rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  refine ⟨GaloisField p k, inferInstance, inferInstance, hc, fun he => ?_⟩
  have := FiniteField.even_card_of_char_two he
  omega

lemma paley_factor (r : ℕ) (hr : ∃ q : ℕ, IsPrimePow q ∧
    ((q%4 = 3 ∧ r = q+1) ∨ (q%4 = 1 ∧ r = 2*(q+1)))) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = r ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨q,hq,shape⟩ := hr
  obtain ⟨F,field,fin,hcard,hne⟩ := field_of_size q hq (by omega)
  rcases shape with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact ⟨Option F, inferInstance, by rw [Fintype.card_option, hcard],
      paley_three F hne (by omega)⟩
  · obtain ⟨C,hs,hz,hpm,ho⟩ := conference_one F hne (by omega)
    refine ⟨Option F ⊕ Option F, inferInstance, ?_, double_conf C hs hz hpm ho⟩
    rw [Fintype.card_sum, Fintype.card_option, hcard, two_mul]


lemma propus_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D E : Matrix ι ι ℤ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm)
    (sA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (sB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (sC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (sD : ∀ i j, D i j = 1 ∨ D i j = -1)
    (sE : ∀ i j, E i j = 1 ∨ E i j = -1)
    (hab : A*B = B*A) (hac : A*C = C*A) (had : A*D = D*A) (hae : A*E = E*A)
    (hbe : B*E = D*C) (hbd : B*D = E*C) (hbb : B*B = C*C) (hdd : D*D = E*E)
    (ho : ∀ i j, i ≠ j → (A*A+B*B+B*B+D*D) i j = 0) :
    ∃ H : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  let Q := Matrix.fromBlocks A B B E
  let R := Matrix.fromBlocks B D (-A) (-C)
  let S := Matrix.fromBlocks B (-A) D (-C)
  let T := Matrix.fromBlocks (-E) C C (-A)
  let H := Matrix.fromBlocks Q R S T
  have hQ : Q.IsSymm := hA.fromBlocks hB.eq hE
  have hT : T.IsSymm := hE.neg.fromBlocks hC.eq hA.neg
  have hRS : Matrix.transpose R = S := by
    simp only [R, S, Matrix.fromBlocks_transpose, hB.eq, hD.eq, hA.neg.eq, hC.neg.eq]
  have hH : H.IsSymm := hQ.fromBlocks hRS hT
  refine ⟨H, hH, ?_, ?_⟩
  · have neg {t : ℤ} (h : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by omega
    rintro ((i | i) | (i | i)) ((j | j) | (j | j))
    · exact sA i j
    · exact sB i j
    · exact sB i j
    · exact sD i j
    · exact sB i j
    · exact sE i j
    · exact neg (sA i j)
    · exact neg (sC i j)
    · exact sB i j
    · exact neg (sA i j)
    · exact neg (sE i j)
    · exact sC i j
    · exact sD i j
    · exact neg (sC i j)
    · exact sC i j
    · exact neg (sA i j)
  · have heb : E*B = C*D := by
      simpa only [Matrix.transpose_mul, hB.eq, hE.eq, hC.eq, hD.eq] using
        congrArg Matrix.transpose hbe
    have hdb : D*B = C*E := by
      simpa only [Matrix.transpose_mul, hB.eq, hE.eq, hC.eq, hD.eq] using
        congrArg Matrix.transpose hbd
    let X := A*A + B*B + B*B + D*D
    let Y := Matrix.fromBlocks X 0 0 X
    let Z := Matrix.fromBlocks (0 : Matrix ι ι ℤ) 0 0 (0 : Matrix ι ι ℤ)
    have hsq : H * H = Matrix.fromBlocks Y Z Z Y := by
      simp only [H, Q, R, S, T, X, Y, Z, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_add, neg_mul, mul_neg, neg_neg, hab, hac, had, hae,
        hbe, heb, hbd, hdb, hbb, hdd]
      congr 1 <;> congr 1 <;> abel
    have hX : X.IsDiag := fun i j h => ho i j h
    have hY : Y.IsDiag := hX.fromBlocks hX
    have hdiag : (H * H).IsDiag := by
      rw [hsq, show Z = 0 from Matrix.fromBlocks_zero]
      exact hY.fromBlocks hY
    intro i j h
    have z : (H * H) i j = 0 := hdiag h
    rw [Matrix.mul_apply] at z
    exact (sum_congr rfl fun k _ => congrArg (H i k * ·) (hH.apply j k)).symm.trans z


def goodSeq (v : ℕ) [NeZero v] : Prop :=
  ∃ a b d : ZMod v → ℤ, (∀ x, a (-x) = a x) ∧
    (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
    ∀ h : ZMod v, h ≠ 0 →
      (∑ x : ZMod v, (a x * a (x+h) + 2 * (b x * b (x+h)) + d x * d (x+h))) = 0

-- Bit i of a mask is 1 exactly when the corresponding sign is negative.
private def blockSign {v : ℕ} (mask : ℕ) (x : ZMod v) : ℤ :=
  if (mask / 2^x.val) % 2 = 1 then -1 else 1

-- Source: https://arxiv.org/pdf/1708.05098#page=14
set_option maxHeartbeats 5000000 in
lemma seq23 : goodSeq 23 := by
  refine ⟨blockSign 3286093, blockSign 2371829, blockSign 120908, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1708.05098#page=16
set_option maxHeartbeats 5000000 in
lemma seq29 : goodSeq 29 := by
  refine ⟨blockSign 155312293, blockSign 72771528, blockSign 281186843, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1708.05098#page=19
set_option maxHeartbeats 5000000 in
lemma seq39 : goodSeq 39 := by
  refine ⟨blockSign 28511225185, blockSign 456479174761, blockSign 298567397742, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1710.03037#page=12
set_option maxHeartbeats 5000000 in
lemma seq43 : goodSeq 43 := by
  refine ⟨blockSign 5653143339594, blockSign 2220996416567, blockSign 1048511292943, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1710.03037#page=4
set_option maxHeartbeats 5000000 in
lemma seq47 : goodSeq 47 := by
  refine ⟨blockSign 108899495891142, blockSign 75579949344415, blockSign 48955590218759, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/2101.05429#page=8
set_option maxHeartbeats 5000000 in
lemma seq59 : goodSeq 59 := by
  refine ⟨blockSign 381496322813963562, blockSign 344545146234845067, blockSign 135671497544679865, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1803.08787#page=5
set_option maxHeartbeats 5000000 in
lemma seq67 : goodSeq 67 := by
  refine ⟨blockSign 80784808594132142178, blockSign 135830410670804924053, blockSign 61234474366642895648, ?_⟩
  decide +kernel

-- Source: https://arxiv.org/pdf/1710.03037#page=7
set_option maxHeartbeats 5000000 in
lemma seq73 : goodSeq 73 := by
  refine ⟨blockSign 8914864988643882535710, blockSign 6616087064893076492916, blockSign 7140302217638841223119, ?_⟩
  decide +kernel


/-- The Propus array on a cyclic group, with signs given by three sequences.
The middle sequence is used twice. The single symmetric sequence gives the
circulant blocks and the other sequences give the reverse circulants. -/
theorem from_sequences (v : ℕ) [NeZero v] (h : goodSeq v) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 4*v ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨a,b,d,ha,sa,sb,sd,hs⟩ := h
  let A : Matrix (ZMod v) (ZMod v) ℤ := Matrix.of fun i j => a (i-j)
  let R (g : ZMod v → ℤ) : Matrix (ZMod v) (ZMod v) ℤ := Matrix.of fun i j => g (i+j)
  let rev (g : ZMod v → ℤ) := fun x => g (-x)
  have symA : A.IsSymm := by
    refine Matrix.IsSymm.ext (fun i j => ?_)
    change a (j-i) = a (i-j)
    rw [← neg_sub i j, ha]
  have symR (g : ZMod v → ℤ) : (R g).IsSymm := by
    exact Matrix.IsSymm.ext fun i j => congrArg g (add_comm j i)
  have comm (g : ZMod v → ℤ) : A * R g = R g * A := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have eq := Equiv.sum_comp (Equiv.addRight (j-i))
      (fun x : ZMod v => R g i x * A x j)
    apply Eq.trans _ eq
    refine sum_congr rfl fun k _ => ?_
    change a (i-k) * g (k+j) = g (i+(k+(j-i))) * a (k+(j-i)-j)
    rw [show i+(k+(j-i)) = k+j by abel, show k+(j-i)-j = -(i-k) by abel, ha, mul_comm]
  have mirror (g u : ZMod v → ℤ) : R g * R u = R (rev u) * R (rev g) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have eq := Equiv.sum_comp (Equiv.subLeft (-(i+j)))
      (fun x : ZMod v => R (rev u) i x * R (rev g) x j)
    apply Eq.trans _ eq
    refine sum_congr rfl fun k _ => ?_
    change g (i+k) * u (k+j) = u (-(i+(-(i+j)-k))) * g (-((-(i+j)-k)+j))
    rw [show -(i+(-(i+j)-k)) = k+j by abel, show -((-(i+j)-k)+j) = i+k by abel, mul_comm]
  have autocorr (g : ZMod v → ℤ) (i j : ZMod v) :
      (R g * R g) i j = ∑ x, g x * g (x+(j-i)) := by
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft i) (fun x => g x * g (x+(j-i))))
    refine sum_congr rfl fun k _ => ?_
    change g (i+k) * g (k+j) = g (i+k) * g (i+k+(j-i))
    rw [show i+k+(j-i) = k+j by abel]
  have aa : A*A = R a * R a := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.neg _) (fun x => R a i x * R a x j))
    refine sum_congr rfl fun k _ => ?_
    change a (i-k) * a (k-j) = a (i + -k) * a (-k+j)
    rw [show -k+j = -(k-j) by abel, ha, sub_eq_add_neg]
  refine ⟨(ZMod v ⊕ ZMod v) ⊕ (ZMod v ⊕ ZMod v), inferInstance,
    by simp only [Fintype.card_sum, ZMod.card]; omega, ?_⟩
  apply propus_blocks A (R b) (R (rev b)) (R d) (R (rev d))
    symA (symR _) (symR _) (symR _) (symR _) (fun _ _ => sa _)
    (fun _ _ => sb _) (fun _ _ => sb _) (fun _ _ => sd _) (fun _ _ => sd _)
    (comm _) (comm _) (comm _) (comm _) _ (mirror _ _) (mirror _ _) (mirror _ _)
  · intro i j hij
    rw [aa]
    simp only [Matrix.add_apply, autocorr]
    have hh := hs (j-i) (sub_ne_zero.mpr hij.symm)
    simp only [sum_add_distrib, ← mul_sum] at hh
    linarith
  · have eq : rev (rev d) = d := by funext x; simp [rev]
    exact (mirror b (rev d)).trans (by rw [eq])

-- Doubling and truncation adapted from @SkanderHelali, reductions/arxiv-2307.09736.R1.H2.R1.lean.
-- The restriction uses the R2 version of @Value-DD’s sub_sum.
/-- Sylvester doubling keeps symmetry, `±1` entries and orthogonality of distinct rows. -/
lemma symHad_double {ι : Type} [Fintype ι]
    (h : ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0) :
    ∃ H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨H, hs, hpm, ho⟩ := h
  refine ⟨Matrix.fromBlocks H H H (-H), ?_, ?_, ?_⟩
  · refine Matrix.IsSymm.fromBlocks hs hs.eq ?_
    exact Matrix.IsSymm.ext fun i j => by
      simp only [Matrix.neg_apply]
      rw [hs.apply i j]
  · rintro (i | i) (j | j)
    · simpa using hpm i j
    · simpa using hpm i j
    · simpa using hpm i j
    · rcases hpm i j with h | h
      · right
        simp [h]
      · left
        simp [h]
  · rintro (i | i) (j | j) hij
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simp [Fintype.sum_sum_type, ho i j hij']
    · simp [Fintype.sum_sum_type]
    · simp [Fintype.sum_sum_type]
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simp [Fintype.sum_sum_type, ho i j hij']

/-- Doubling, for index types counted by their cardinality. -/
lemma hasSymHad_double {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 * N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨ι, inst, hc, hh⟩ := h
  refine ⟨ι ⊕ ι, inferInstance, ?_, symHad_double hh⟩
  rw [Fintype.card_sum, hc]
  ring

/-- Iterated doubling. -/
lemma hasSymHad_pow {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (a : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ a * N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have := hasSymHad_double ih
    rwa [← mul_assoc, ← pow_succ'] at this

/-- A principal submatrix on `n` indices of a symmetric Hadamard matrix of order `N`,
`n ≤ N ≤ n + 3`. -/
lemma trunc {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (n : ℕ) (hn : n ≤ N) (hb : N ≤ n + 3) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) := by
  classical
  obtain ⟨γ, inst, hc, H, hs, hpm, ho⟩ := h
  have hcard : Fintype.card (Fin n) ≤ Fintype.card γ := by
    rw [Fintype.card_fin, hc]
    exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Matrix.of fun a b => H (e a) (e b), ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun a b => by
      simp only [Matrix.of_apply]
      exact hs.apply _ _
  · intro a b
    simp only [Matrix.of_apply]
    exact hpm _ _
  · intro a b hab
    simp only [Matrix.of_apply]
    refine le_trans (OMA.R_arxiv_2307_09736_R2.sub_sum e
      (fun z => H (e a) z * H (e b) z) ?_ ?_) ?_
    · intro z
      rcases hpm (e a) z with h | h <;> rcases hpm (e b) z with h' | h' <;>
        simp only [h, h'] <;> norm_num
    · exact ho _ _ (e.injective.ne hab)
    · have h3 : Fintype.card γ - Fintype.card (Fin n) ≤ 3 := by
        rw [Fintype.card_fin, hc]
        omega
      exact_mod_cast h3

def HasExact (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = n ∧ ∃ H : Matrix ι ι ℤ,
    H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

/- All 75 multiples of four, with the appropriate exact construction for each. -/
set_option maxHeartbeats 2400000 in
theorem exact_orders
    (border : ∃ H : Matrix (Fin 260) (Fin 260) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (k : ℕ) (lo : 0 < k) (hi : k ≤ 75) : HasExact (4*k) := by
  interval_cases k
  · exact paley_factor 4 ⟨3, ⟨3,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 8 ⟨7, ⟨7,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 12 ⟨11, ⟨11,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 8) (paley_factor 8 ⟨7, ⟨7,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 20 ⟨19, ⟨19,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 24 ⟨23, ⟨23,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 28 ⟨27, ⟨3,3,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 32 ⟨31, ⟨31,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 36 ⟨17, ⟨17,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 20) (paley_factor 20 ⟨19, ⟨19,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 44 ⟨43, ⟨43,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 48 ⟨47, ⟨47,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 52 ⟨25, ⟨5,2,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 28) (paley_factor 28 ⟨27, ⟨3,3,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 60 ⟨59, ⟨59,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 32) (paley_factor 32 ⟨31, ⟨31,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 68 ⟨67, ⟨67,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 72 ⟨71, ⟨71,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 76 ⟨37, ⟨37,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 80 ⟨79, ⟨79,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 84 ⟨83, ⟨83,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 44) (paley_factor 44 ⟨43, ⟨43,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact from_sequences 23 seq23
  · exact hasSymHad_pow (N := 48) (paley_factor 48 ⟨47, ⟨47,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 100 ⟨49, ⟨7,2,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 104 ⟨103, ⟨103,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 108 ⟨107, ⟨107,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 28) (paley_factor 28 ⟨27, ⟨3,3,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 2
  · exact from_sequences 29 seq29
  · exact hasSymHad_pow (N := 60) (paley_factor 60 ⟨59, ⟨59,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 124 ⟨61, ⟨61,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 128 ⟨127, ⟨127,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 132 ⟨131, ⟨131,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 68) (paley_factor 68 ⟨67, ⟨67,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 140 ⟨139, ⟨139,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 72) (paley_factor 72 ⟨71, ⟨71,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 148 ⟨73, ⟨73,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 152 ⟨151, ⟨151,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact from_sequences 39 seq39
  · exact hasSymHad_pow (N := 80) (paley_factor 80 ⟨79, ⟨79,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 164 ⟨163, ⟨163,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 168 ⟨167, ⟨167,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact from_sequences 43 seq43
  · exact hasSymHad_pow (N := 44) (paley_factor 44 ⟨43, ⟨43,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 2
  · exact paley_factor 180 ⟨179, ⟨179,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 92) (from_sequences 23 seq23) 1
  · exact from_sequences 47 seq47
  · exact paley_factor 192 ⟨191, ⟨191,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 196 ⟨97, ⟨97,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 200 ⟨199, ⟨199,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 204 ⟨101, ⟨101,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 104) (paley_factor 104 ⟨103, ⟨103,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 212 ⟨211, ⟨211,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 108) (paley_factor 108 ⟨107, ⟨107,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 220 ⟨109, ⟨109,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 224 ⟨223, ⟨223,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 228 ⟨227, ⟨227,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 116) (from_sequences 29 seq29) 1
  · exact from_sequences 59 seq59
  · exact paley_factor 240 ⟨239, ⟨239,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 244 ⟨243, ⟨3,5,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 124) (paley_factor 124 ⟨61, ⟨61,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 252 ⟨251, ⟨251,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 128) (paley_factor 128 ⟨127, ⟨127,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact ⟨Fin 260, inferInstance, Fintype.card_fin _, border⟩
  · exact paley_factor 264 ⟨263, ⟨263,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact from_sequences 67 seq67
  · exact paley_factor 272 ⟨271, ⟨271,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact paley_factor 276 ⟨137, ⟨137,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 140) (paley_factor 140 ⟨139, ⟨139,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 284 ⟨283, ⟨283,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩
  · exact hasSymHad_pow (N := 72) (paley_factor 72 ⟨71, ⟨71,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 2
  · exact from_sequences 73 seq73
  · exact hasSymHad_pow (N := 148) (paley_factor 148 ⟨73, ⟨73,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩) 1
  · exact paley_factor 300 ⟨149, ⟨149,1,Nat.prime_iff.mp (by norm_num),by decide,by decide⟩,by decide⟩

theorem all300
    (border : ∃ H : Matrix (Fin 260) (Fin 260) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (n : ℕ) (hn : 0 < n) (hu : n ≤ 300) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) := by
  have hh := exact_orders border ((n+3)/4) (by omega) (by omega)
  exact SmallSymmetric.trunc hh n (by omega) (by omega)


namespace Order260

private def digit (r k : ℕ) : ℕ := (r >>> (9*k)) % 512
private def pairCheck (row : ℕ → ℕ) (i j : ℕ) : Bool :=
  let x := row i
  let y := row j
  let a := digit x j
  (a < 2) && (a == digit y i) && ((i == j) || ((x ^^^ y) % 511 == 130))

private def check (row : ℕ → ℕ) (i : ℕ) : Bool :=
  (row i < 2^(9*260)) && (List.range (i+1)).all (pairCheck row i)

-- One bit in each block of nine bits. A base-512 numeral and the sum of
-- its digits have the same remainder modulo 511.
private lemma sum_digits_mod (r n : ℕ) :
    r % 511 = ((r >>> (9*n)) + ∑ k ∈ range n, digit r k) % 511 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, Nat.mul_succ, Nat.shiftRight_add]
    unfold digit
    rw [Nat.shiftRight_eq_div_pow (r >>> (9*n)) 9, show (2:ℕ)^9 = 512 by rfl]
    omega

private lemma digit_xor (x y k : ℕ) :
    digit (x ^^^ y) k = digit x k ^^^ digit y k := by
  unfold digit
  rw [Nat.shiftRight_xor_distrib, show (512 : ℕ) = 2^9 by rfl, Nat.xor_mod_two_pow]

private lemma small_digit {x y k : ℕ} (hx : digit x k < 2) (hy : digit y k < 2) :
    digit (x ^^^ y) k ≤ 1 ∧
    (1 - 2 * (digit x k : ℤ)) * (1 - 2 * (digit y k : ℤ)) =
      1 - 2 * (digit (x ^^^ y) k : ℤ) := by
  rw [digit_xor]
  rcases (show digit x k = 0 ∨ digit x k = 1 by omega) with x0 | x1 <;>
    rcases (show digit y k = 0 ∨ digit y k = 1 by omega) with y0 | y1 <;>
    simp only [*] <;> decide

private lemma orthogonal {x y n : ℕ} (hn : n = 260) (hx : x < 2^(9*n)) (hy : y < 2^(9*n))
    (dx : ∀ k : Fin n, digit x k < 2) (dy : ∀ k : Fin n, digit y k < 2)
    (h : (x ^^^ y) % 511 = 130) :
    ∑ k : Fin n, (1 - 2 * (digit x k : ℤ)) * (1 - 2 * (digit y k : ℤ)) = 0 := by
  have high : (x ^^^ y) >>> (9*n) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.xor_lt_two_pow hx hy)
  have hc := sum_digits_mod (x ^^^ y) n
  rw [high, zero_add, h, ← Fin.sum_univ_eq_sum_range] at hc
  have hb : ∑ k : Fin n, digit (x ^^^ y) k ≤ 260 := by
    calc
      _ ≤ ∑ _k : Fin n, 1 := sum_le_sum fun k _ => (small_digit (dx k) (dy k)).1
      _ = 260 := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hn]
  have hs : ∑ k : Fin n, digit (x ^^^ y) k = 130 := by
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hb (by decide))] at hc
    exact hc.symm
  calc
    _ = ∑ k : Fin n, (1 - 2 * (digit (x ^^^ y) k : ℤ)) :=
      sum_congr rfl fun k _ => (small_digit (dx k) (dy k)).2
    _ = 0 := by
      rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hs]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
      norm_num

private lemma construct (row : ℕ → ℕ) (ok : ∀ i < 260, check row i = true) :
    ∃ H : Matrix (Fin 260) (Fin 260) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  have passed (i : Fin 260) : row i < 2^(9*260) ∧
      ∀ j ∈ List.range (i.val+1), pairCheck row i j = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using ok i i.isLt
  have ltcase (i j : Fin 260) (h : j.val ≤ i.val) :
      digit (row i) j < 2 ∧ digit (row i) j = digit (row j) i ∧
      (i.val = j.val ∨ (row i ^^^ row j) % 511 = 130) := by
    have hh := (passed i).2 j (List.mem_range.mpr (by omega))
    simpa only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      and_assoc] using hh
  have facts (i j : Fin 260) : digit (row i) j < 2 ∧ digit (row i) j = digit (row j) i ∧
      (i.val = j.val ∨ (row i ^^^ row j) % 511 = 130) := by
    rcases le_total j.val i.val with h | h
    · exact ltcase i j h
    · obtain ⟨hl, he, hc⟩ := ltcase j i h
      rw [he] at hl
      rw [Nat.xor_comm, eq_comm (a := i.val)]
      exact ⟨hl, he.symm, hc⟩
  refine ⟨Matrix.of fun i j => 1 - 2 * (digit (row i) j : ℤ), ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [Matrix.of_apply, (facts j i).2.1]
  · intro i j
    simp only [Matrix.of_apply]
    have := (facts i j).1
    omega
  · intro i j hij
    exact orthogonal (n := 260) rfl (passed i).1 (passed j).1 (fun k => (facts i k).1)
      (fun k => (facts j k).1) ((facts i j).2.2.resolve_left (fun h => hij (Fin.ext h)))

-- The bordered propus matrix, encoded by its negative entries.
-- Sources: https://arxiv.org/pdf/2609.25573#page=2
-- https://generalised.si/research/skew-symmetric-hadamard
private def rows : List ℕ :=
  [0x1,
   0xffffffffffffffff0000000000000000ffffffffffffffff00000000000000004,
   0xffffffffffffffffffffffffffffffff000000000000000000000000000000002,
   0xffffffffffffffffffffffffffffffff00000000000000008,
   0x9f43075c75c185f2bcbec45d62906636bcbec45d6290663603d9b52ee95b37810,
   0x4fa183ae3ae0c2f95e5f622eb148331b5e5f622eb148331b07b36a5dd2b66f020,
   0xa7d0c1d71d70617caf2fb11758a4198daf2fb11758a4198d0f66d4bba56cde040,
   0x53e860eb8eb830bed797d88bac520cc6d797d88bac520cc61ecda9774ad9bc080,
   0x29f43075c75c185f6bcbec45d62906636bcbec45d62906633d9b52ee95b378100,
   0x94fa183ae3ae0c2fb5e5f622eb148331b5e5f622eb1483317b36a5dd2b66f0200,
   0xca7d0c1d71d70617daf2fb11758a4198daf2fb11758a4198f66d4bba56cde0400,
   0xe53e860eb8eb830b6d797d88bac520cc6d797d88bac520ccecda9774ad9bc0810,
   0xf29f43075c75c18536bcbec45d62906636bcbec45d629066d9b52ee95b3781030,
   0xf94fa183ae3ae0c21b5e5f622eb148331b5e5f622eb14833b36a5dd2b66f02070,
   0x7ca7d0c1d71d70618daf2fb11758a4198daf2fb11758a41966d4bba56cde040f0,
   0xbe53e860eb8eb830c6d797d88bac520cc6d797d88bac520ccda9774ad9bc081e0,
   0x5f29f43075c75c18636bcbec45d62906636bcbec45d629069b52ee95b378103d0,
   0x2f94fa183ae3ae0c31b5e5f622eb148331b5e5f622eb148336a5dd2b66f0207b0,
   0x17ca7d0c1d71d70698daf2fb11758a4198daf2fb11758a416d4bba56cde040f60,
   0xbe53e860eb8eb83cc6d797d88bac520cc6d797d88bac520da9774ad9bc081ec0,
   0x85f29f43075c75c16636bcbec45d62906636bcbec45d6290b52ee95b378103d90,
   0xc2f94fa183ae3ae0331b5e5f622eb148331b5e5f622eb1486a5dd2b66f0207b30,
   0x617ca7d0c1d71d70198daf2fb11758a4198daf2fb11758a4d4bba56cde040f660,
   0x30be53e860eb8eb80cc6d797d88bac520cc6d797d88bac52a9774ad9bc081ecd0,
   0x185f29f43075c75c06636bcbec45d62906636bcbec45d62952ee95b378103d9b0,
   0xc2f94fa183ae3ae8331b5e5f622eb148331b5e5f622eb14a5dd2b66f0207b360,
   0x617ca7d0c1d71d74198daf2fb11758a4198daf2fb11758a4bba56cde040f66d0,
   0x830be53e860eb8eb20cc6d797d88bac520cc6d797d88bac59774ad9bc081ecda0,
   0xc185f29f43075c75906636bcbec45d62906636bcbec45d622ee95b378103d9b50,
   0xe0c2f94fa183ae3a48331b5e5f622eb148331b5e5f622eb15dd2b66f0207b36a0,
   0x70617ca7d0c1d71da4198daf2fb11758a4198daf2fb11758bba56cde040f66d40,
   0xb830be53e860eb8e520cc6d797d88bac520cc6d797d88bac774ad9bc081ecda90,
   0x5c185f29f43075c72906636bcbec45d62906636bcbec45d6ee95b378103d9b520,
   0xae0c2f94fa183ae3148331b5e5f622eb148331b5e5f622ebdd2b66f0207b36a50,
   0xd70617ca7d0c1d718a4198daf2fb11758a4198daf2fb1175ba56cde040f66d4b0,
   0xeb830be53e860eb8c520cc6d797d88bac520cc6d797d88ba74ad9bc081ecda970,
   0x75c185f29f43075c62906636bcbec45d62906636bcbec45de95b378103d9b52e0,
   0x3ae0c2f94fa183aeb148331b5e5f622eb148331b5e5f622ed2b66f0207b36a5d0,
   0x1d70617ca7d0c1d758a4198daf2fb11758a4198daf2fb117a56cde040f66d4bb0,
   0x8eb830be53e860ebac520cc6d797d88bac520cc6d797d88b4ad9bc081ecda9770,
   0xc75c185f29f43075d62906636bcbec45d62906636bcbec4595b378103d9b52ee0,
   0xe3ae0c2f94fa183aeb148331b5e5f622eb148331b5e5f6222b66f0207b36a5dd0,
   0x71d70617ca7d0c1d758a4198daf2fb11758a4198daf2fb1156cde040f66d4bba0,
   0xb8eb830be53e860ebac520cc6d797d88bac520cc6d797d88ad9bc081ecda97740,
   0x5c75c185f29f43075d62906636bcbec45d62906636bcbec45b378103d9b52ee90,
   0xae3ae0c2f94fa1832eb148331b5e5f622eb148331b5e5f62b66f0207b36a5dd20,
   0xd71d70617ca7d0c11758a4198daf2fb11758a4198daf2fb16cde040f66d4bba50,
   0xeb8eb830be53e8608bac520cc6d797d88bac520cc6d797d8d9bc081ecda9774a0,
   0x75c75c185f29f43045d62906636bcbec45d62906636bcbecb378103d9b52ee950,
   0x3ae3ae0c2f94fa1822eb148331b5e5f622eb148331b5e5f666f0207b36a5dd2b0,
   0x1d71d70617ca7d0c11758a4198daf2fb11758a4198daf2fbcde040f66d4bba560,
   0xeb8eb830be53e8688bac520cc6d797d88bac520cc6d797d9bc081ecda9774ad0,
   0x75c75c185f29f43c45d62906636bcbec45d62906636bcbe378103d9b52ee95b0,
   0x83ae3ae0c2f94fa1622eb148331b5e5f622eb148331b5e5f6f0207b36a5dd2b60,
   0xc1d71d70617ca7d0b11758a4198daf2fb11758a4198daf2fde040f66d4bba56c0,
   0x60eb8eb830be53e8d88bac520cc6d797d88bac520cc6d797bc081ecda9774ad90,
   0x3075c75c185f29f4ec45d62906636bcbec45d62906636bcb78103d9b52ee95b30,
   0x183ae3ae0c2f94faf622eb148331b5e5f622eb148331b5e5f0207b36a5dd2b660,
   0xc1d71d70617ca7dfb11758a4198daf2fb11758a4198daf2e040f66d4bba56cd0,
   0x860eb8eb830be53e7d88bac520cc6d797d88bac520cc6d79c081ecda9774ad9b0,
   0x43075c75c185f29fbec45d62906636bcbec45d62906636bc8103d9b52ee95b370,
   0xa183ae3ae0c2f94f5f622eb148331b5e5f622eb148331b5e0207b36a5dd2b66f0,
   0xd0c1d71d70617ca72fb11758a4198daf2fb11758a4198daf040f66d4bba56cde0,
   0xe860eb8eb830be5397d88bac520cc6d797d88bac520cc6d7081ecda9774ad9bc0,
   0xf43075c75c185f29cbec45d62906636bcbec45d62906636b103d9b52ee95b3780,
   0xfa183ae3ae0c2f94e5f622eb148331b5e5f622eb148331b5207b36a5dd2b66f00,
   0x7d0c1d71d70617caf2fb11758a4198daf2fb11758a4198da40f66d4bba56cde00,
   0x3e860eb8eb830be5797d88bac520cc6d797d88bac520cc6d81ecda9774ad9bc00,
   0x2733ed728bb90585fc264ad116a4c87e9f43075c75c185f2bcbec45d62906636a,
   0x9399f6b945dc82c2f84c95a22d4990fd4fa183ae3ae0c2f95e5f622eb148331ba,
   0x49ccfb5ca2ee4161f0992b445a9321fba7d0c1d71d70617caf2fb11758a4198da,
   0xa4e67dae517720b0e1325688b52643f753e860eb8eb830bed797d88bac520cc6a,
   0x52733ed728bb9058c264ad116a4c87ef29f43075c75c185f6bcbec45d6290663a,
   0x29399f6b945dc82c84c95a22d4990fdf94fa183ae3ae0c2fb5e5f622eb148331a,
   0x149ccfb5ca2ee4160992b445a9321fbfca7d0c1d71d70617daf2fb11758a4198a,
   0xa4e67dae517720b1325688b52643f7ee53e860eb8eb830b6d797d88bac520cca,
   0x852733ed728bb905264ad116a4c87efcf29f43075c75c18536bcbec45d629066a,
   0xc29399f6b945dc824c95a22d4990fdf8f94fa183ae3ae0c21b5e5f622eb14833a,
   0x6149ccfb5ca2ee41992b445a9321fbf07ca7d0c1d71d70618daf2fb11758a419a,
   0xb0a4e67dae517720325688b52643f7e1be53e860eb8eb830c6d797d88bac520ca,
   0x5852733ed728bb9064ad116a4c87efc25f29f43075c75c18636bcbec45d62906a,
   0x2c29399f6b945dc8c95a22d4990fdf842f94fa183ae3ae0c31b5e5f622eb1483a,
   0x16149ccfb5ca2ee492b445a9321fbf0917ca7d0c1d71d70698daf2fb11758a41a,
   0xb0a4e67dae5177225688b52643f7e130be53e860eb8eb83cc6d797d88bac520a,
   0x5852733ed728bb94ad116a4c87efc2685f29f43075c75c16636bcbec45d6290a,
   0x82c29399f6b945dc95a22d4990fdf84cc2f94fa183ae3ae0331b5e5f622eb148a,
   0x416149ccfb5ca2ee2b445a9321fbf099617ca7d0c1d71d70198daf2fb11758a4a,
   0x20b0a4e67dae51775688b52643f7e13230be53e860eb8eb80cc6d797d88bac52a,
   0x905852733ed728bbad116a4c87efc264185f29f43075c75c06636bcbec45d629a,
   0xc82c29399f6b945d5a22d4990fdf84c90c2f94fa183ae3ae8331b5e5f622eb14a,
   0xe416149ccfb5ca2eb445a9321fbf09920617ca7d0c1d71d74198daf2fb11758aa,
   0x720b0a4e67dae517688b52643f7e1325830be53e860eb8eb20cc6d797d88bac5a,
   0xb905852733ed728bd116a4c87efc264ac185f29f43075c75906636bcbec45d62a,
   0xdc82c29399f6b945a22d4990fdf84c95e0c2f94fa183ae3a48331b5e5f622eb1a,
   0xee416149ccfb5ca2445a9321fbf0992b70617ca7d0c1d71da4198daf2fb11758a,
   0x7720b0a4e67dae5188b52643f7e13256b830be53e860eb8e520cc6d797d88baca,
   0xbb905852733ed728116a4c87efc264ad5c185f29f43075c72906636bcbec45d6a,
   0x5dc82c29399f6b9422d4990fdf84c95aae0c2f94fa183ae3148331b5e5f622eba,
   0x2ee416149ccfb5ca45a9321fbf0992b4d70617ca7d0c1d718a4198daf2fb1175a,
   0x17720b0a4e67dae58b52643f7e132568eb830be53e860eb8c520cc6d797d88baa,
   0x8bb905852733ed7216a4c87efc264ad175c185f29f43075c62906636bcbec45da,
   0x45dc82c29399f6b92d4990fdf84c95a23ae0c2f94fa183aeb148331b5e5f622ea,
   0xa2ee416149ccfb5c5a9321fbf0992b441d70617ca7d0c1d758a4198daf2fb117a,
   0x517720b0a4e67daeb52643f7e13256888eb830be53e860ebac520cc6d797d88ba,
   0x28bb905852733ed76a4c87efc264ad11c75c185f29f43075d62906636bcbec45a,
   0x945dc82c29399f6bd4990fdf84c95a22e3ae0c2f94fa183aeb148331b5e5f622a,
   0xca2ee416149ccfb5a9321fbf0992b44571d70617ca7d0c1d758a4198daf2fb11a,
   0xe517720b0a4e67da52643f7e1325688bb8eb830be53e860ebac520cc6d797d88a,
   0x728bb905852733eda4c87efc264ad1165c75c185f29f43075d62906636bcbec4a,
   0xb945dc82c29399f64990fdf84c95a22dae3ae0c2f94fa1832eb148331b5e5f62a,
   0x5ca2ee416149ccfb9321fbf0992b445ad71d70617ca7d0c11758a4198daf2fb1a,
   0xae517720b0a4e67d2643f7e1325688b5eb8eb830be53e8608bac520cc6d797d8a,
   0xd728bb905852733e4c87efc264ad116a75c75c185f29f43045d62906636bcbeca,
   0x6b945dc82c29399f990fdf84c95a22d43ae3ae0c2f94fa1822eb148331b5e5f6a,
   0xb5ca2ee416149ccf321fbf0992b445a91d71d70617ca7d0c11758a4198daf2fba,
   0xdae517720b0a4e67643f7e1325688b520eb8eb830be53e8688bac520cc6d797da,
   0xed728bb905852733c87efc264ad116a4075c75c185f29f43c45d62906636bcbea,
   0xf6b945dc82c2939990fdf84c95a22d4983ae3ae0c2f94fa1622eb148331b5e5fa,
   0xfb5ca2ee416149cc21fbf0992b445a93c1d71d70617ca7d0b11758a4198daf2fa,
   0x7dae517720b0a4e643f7e1325688b52660eb8eb830be53e8d88bac520cc6d797a,
   0x3ed728bb9058527387efc264ad116a4c3075c75c185f29f4ec45d62906636bcba,
   0x9f6b945dc82c29390fdf84c95a22d499183ae3ae0c2f94faf622eb148331b5e5a,
   0xcfb5ca2ee416149c1fbf0992b445a9320c1d71d70617ca7dfb11758a4198daf2a,
   0x67dae517720b0a4e3f7e1325688b5264860eb8eb830be53e7d88bac520cc6d79a,
   0x33ed728bb90585277efc264ad116a4c843075c75c185f29fbec45d62906636bca,
   0x99f6b945dc82c293fdf84c95a22d4990a183ae3ae0c2f94f5f622eb148331b5ea,
   0xccfb5ca2ee416149fbf0992b445a9321d0c1d71d70617ca72fb11758a4198dafa,
   0xe67dae517720b0a4f7e1325688b52643e860eb8eb830be5397d88bac520cc6d7a,
   0x733ed728bb905852efc264ad116a4c87f43075c75c185f29cbec45d62906636ba,
   0x399f6b945dc82c29df84c95a22d4990ffa183ae3ae0c2f94e5f622eb148331b5a,
   0x9ccfb5ca2ee41614bf0992b445a9321f7d0c1d71d70617caf2fb11758a4198daa,
   0x4e67dae517720b0a7e1325688b52643f3e860eb8eb830be5797d88bac520cc6da,
   0xd8cc128d7446fa7a60bcf8a38a3e7a0dfc264ad116a4c87ebcbec45d62906636c,
   0x6c660946ba237d3db05e7c51c51f3d06f84c95a22d4990fd5e5f622eb148331bc,
   0xb63304a35d11be9e582f3e28e28f9e83f0992b445a9321fbaf2fb11758a4198dc,
   0x5b198251ae88df4fac179f147147cf41e1325688b52643f7d797d88bac520cc6c,
   0xad8cc128d7446fa7d60bcf8a38a3e7a0c264ad116a4c87ef6bcbec45d6290663c,
   0xd6c660946ba237d36b05e7c51c51f3d084c95a22d4990fdfb5e5f622eb148331c,
   0xeb63304a35d11be93582f3e28e28f9e80992b445a9321fbfdaf2fb11758a4198c,
   0xf5b198251ae88df41ac179f147147cf41325688b52643f7e6d797d88bac520ccc,
   0x7ad8cc128d7446fa0d60bcf8a38a3e7a264ad116a4c87efc36bcbec45d629066c,
   0x3d6c660946ba237d06b05e7c51c51f3d4c95a22d4990fdf81b5e5f622eb14833c,
   0x9eb63304a35d11be83582f3e28e28f9e992b445a9321fbf08daf2fb11758a419c,
   0x4f5b198251ae88df41ac179f147147cf325688b52643f7e1c6d797d88bac520cc,
   0xa7ad8cc128d7446fa0d60bcf8a38a3e764ad116a4c87efc2636bcbec45d62906c,
   0xd3d6c660946ba237d06b05e7c51c51f3c95a22d4990fdf8431b5e5f622eb1483c,
   0xe9eb63304a35d11be83582f3e28e28f992b445a9321fbf0998daf2fb11758a41c,
   0xf4f5b198251ae88df41ac179f147147c25688b52643f7e13cc6d797d88bac520c,
   0xfa7ad8cc128d74467a0d60bcf8a38a3e4ad116a4c87efc266636bcbec45d6290c,
   0x7d3d6c660946ba233d06b05e7c51c51f95a22d4990fdf84c331b5e5f622eb148c,
   0xbe9eb63304a35d119e83582f3e28e28f2b445a9321fbf099198daf2fb11758a4c,
   0xdf4f5b198251ae88cf41ac179f1471475688b52643f7e1320cc6d797d88bac52c,
   0x6fa7ad8cc128d744e7a0d60bcf8a38a3ad116a4c87efc26406636bcbec45d629c,
   0x37d3d6c660946ba2f3d06b05e7c51c515a22d4990fdf84c98331b5e5f622eb14c,
   0x1be9eb63304a35d1f9e83582f3e28e28b445a9321fbf09924198daf2fb11758ac,
   0x8df4f5b198251ae87cf41ac179f14714688b52643f7e132520cc6d797d88bac5c,
   0x46fa7ad8cc128d743e7a0d60bcf8a38ad116a4c87efc264a906636bcbec45d62c,
   0x237d3d6c660946ba1f3d06b05e7c51c5a22d4990fdf84c9548331b5e5f622eb1c,
   0x11be9eb63304a35d8f9e83582f3e28e2445a9321fbf0992ba4198daf2fb11758c,
   0x88df4f5b198251ae47cf41ac179f147188b52643f7e13256520cc6d797d88bacc,
   0x446fa7ad8cc128d7a3e7a0d60bcf8a38116a4c87efc264ad2906636bcbec45d6c,
   0xa237d3d6c660946b51f3d06b05e7c51c22d4990fdf84c95a148331b5e5f622ebc,
   0xd11be9eb63304a3528f9e83582f3e28e45a9321fbf0992b48a4198daf2fb1175c,
   0xe88df4f5b198251a147cf41ac179f1478b52643f7e132568c520cc6d797d88bac,
   0x7446fa7ad8cc128d8a3e7a0d60bcf8a316a4c87efc264ad162906636bcbec45dc,
   0xba237d3d6c660946c51f3d06b05e7c512d4990fdf84c95a2b148331b5e5f622ec,
   0x5d11be9eb63304a3e28f9e83582f3e285a9321fbf0992b4458a4198daf2fb117c,
   0xae88df4f5b1982517147cf41ac179f14b52643f7e1325688ac520cc6d797d88bc,
   0xd7446fa7ad8cc12838a3e7a0d60bcf8a6a4c87efc264ad11d62906636bcbec45c,
   0x6ba237d3d6c660941c51f3d06b05e7c5d4990fdf84c95a22eb148331b5e5f622c,
   0x35d11be9eb63304a8e28f9e83582f3e2a9321fbf0992b445758a4198daf2fb11c,
   0x1ae88df4f5b1982547147cf41ac179f152643f7e1325688bbac520cc6d797d88c,
   0x8d7446fa7ad8cc12a38a3e7a0d60bcf8a4c87efc264ad1165d62906636bcbec4c,
   0x46ba237d3d6c660951c51f3d06b05e7c4990fdf84c95a22d2eb148331b5e5f62c,
   0xa35d11be9eb6330428e28f9e83582f3e9321fbf0992b445a1758a4198daf2fb1c,
   0x51ae88df4f5b1982147147cf41ac179f2643f7e1325688b58bac520cc6d797d8c,
   0x28d7446fa7ad8cc18a38a3e7a0d60bcf4c87efc264ad116a45d62906636bcbecc,
   0x946ba237d3d6c660c51c51f3d06b05e7990fdf84c95a22d422eb148331b5e5f6c,
   0x4a35d11be9eb6330e28e28f9e83582f3321fbf0992b445a911758a4198daf2fbc,
   0x251ae88df4f5b198f147147cf41ac179643f7e1325688b5288bac520cc6d797dc,
   0x128d7446fa7ad8ccf8a38a3e7a0d60bcc87efc264ad116a4c45d62906636bcbec,
   0x946ba237d3d6c667c51c51f3d06b05e90fdf84c95a22d49622eb148331b5e5fc,
   0x4a35d11be9eb6333e28e28f9e83582f21fbf0992b445a93b11758a4198daf2fc,
   0x8251ae88df4f5b199f147147cf41ac1743f7e1325688b526d88bac520cc6d797c,
   0xc128d7446fa7ad8ccf8a38a3e7a0d60b87efc264ad116a4cec45d62906636bcbc,
   0x60946ba237d3d6c6e7c51c51f3d06b050fdf84c95a22d499f622eb148331b5e5c,
   0x304a35d11be9eb63f3e28e28f9e835821fbf0992b445a932fb11758a4198daf2c,
   0x98251ae88df4f5b179f147147cf41ac13f7e1325688b52647d88bac520cc6d79c,
   0xcc128d7446fa7ad8bcf8a38a3e7a0d607efc264ad116a4c8bec45d62906636bcc,
   0x660946ba237d3d6c5e7c51c51f3d06b0fdf84c95a22d49905f622eb148331b5ec,
   0x3304a35d11be9eb62f3e28e28f9e8358fbf0992b445a93212fb11758a4198dafc,
   0x198251ae88df4f5b179f147147cf41acf7e1325688b5264397d88bac520cc6d7c,
   0x8cc128d7446fa7ad0bcf8a38a3e7a0d6efc264ad116a4c87cbec45d62906636bc,
   0xc660946ba237d3d605e7c51c51f3d06bdf84c95a22d4990fe5f622eb148331b5c,
   0x63304a35d11be9eb82f3e28e28f9e835bf0992b445a9321ff2fb11758a4198dac,
   0xb198251ae88df4f5c179f147147cf41a7e1325688b52643f797d88bac520cc6dc,
   0xfc264ad116a4c87ed8cc128d7446fa7a2733ed728bb905859f43075c75c185f26,
   0xf84c95a22d4990fd6c660946ba237d3d9399f6b945dc82c24fa183ae3ae0c2f96,
   0xf0992b445a9321fbb63304a35d11be9e49ccfb5ca2ee4161a7d0c1d71d70617c6,
   0xe1325688b52643f75b198251ae88df4fa4e67dae517720b053e860eb8eb830be6,
   0xc264ad116a4c87efad8cc128d7446fa752733ed728bb905829f43075c75c185f6,
   0x84c95a22d4990fdfd6c660946ba237d329399f6b945dc82c94fa183ae3ae0c2f6,
   0x992b445a9321fbfeb63304a35d11be9149ccfb5ca2ee416ca7d0c1d71d706176,
   0x1325688b52643f7ef5b198251ae88df40a4e67dae517720be53e860eb8eb830b6,
   0x264ad116a4c87efc7ad8cc128d7446fa852733ed728bb905f29f43075c75c1856,
   0x4c95a22d4990fdf83d6c660946ba237dc29399f6b945dc82f94fa183ae3ae0c26,
   0x992b445a9321fbf09eb63304a35d11be6149ccfb5ca2ee417ca7d0c1d71d70616,
   0x325688b52643f7e14f5b198251ae88dfb0a4e67dae517720be53e860eb8eb8306,
   0x64ad116a4c87efc2a7ad8cc128d7446f5852733ed728bb905f29f43075c75c186,
   0xc95a22d4990fdf84d3d6c660946ba2372c29399f6b945dc82f94fa183ae3ae0c6,
   0x92b445a9321fbf09e9eb63304a35d11b16149ccfb5ca2ee417ca7d0c1d71d7066,
   0x25688b52643f7e13f4f5b198251ae88d0b0a4e67dae517720be53e860eb8eb836,
   0x4ad116a4c87efc26fa7ad8cc128d744605852733ed728bb985f29f43075c75c16,
   0x95a22d4990fdf84c7d3d6c660946ba2382c29399f6b945dcc2f94fa183ae3ae06,
   0x2b445a9321fbf099be9eb63304a35d11416149ccfb5ca2ee617ca7d0c1d71d706,
   0x5688b52643f7e132df4f5b198251ae8820b0a4e67dae517730be53e860eb8eb86,
   0xad116a4c87efc2646fa7ad8cc128d744905852733ed728bb185f29f43075c75c6,
   0x5a22d4990fdf84c937d3d6c660946ba2c82c29399f6b945d0c2f94fa183ae3ae6,
   0xb445a9321fbf09921be9eb63304a35d1e416149ccfb5ca2e0617ca7d0c1d71d76,
   0x688b52643f7e13258df4f5b198251ae8720b0a4e67dae517830be53e860eb8eb6,
   0xd116a4c87efc264a46fa7ad8cc128d74b905852733ed728bc185f29f43075c756,
   0xa22d4990fdf84c95237d3d6c660946badc82c29399f6b945e0c2f94fa183ae3a6,
   0x445a9321fbf0992b11be9eb63304a35dee416149ccfb5ca270617ca7d0c1d71d6,
   0x88b52643f7e1325688df4f5b198251ae7720b0a4e67dae51b830be53e860eb8e6,
   0x116a4c87efc264ad446fa7ad8cc128d7bb905852733ed7285c185f29f43075c76,
   0x22d4990fdf84c95aa237d3d6c660946b5dc82c29399f6b94ae0c2f94fa183ae36,
   0x45a9321fbf0992b4d11be9eb63304a352ee416149ccfb5cad70617ca7d0c1d716,
   0x8b52643f7e132568e88df4f5b198251a17720b0a4e67dae5eb830be53e860eb86,
   0x16a4c87efc264ad17446fa7ad8cc128d8bb905852733ed7275c185f29f43075c6,
   0x2d4990fdf84c95a2ba237d3d6c66094645dc82c29399f6b93ae0c2f94fa183ae6,
   0x5a9321fbf0992b445d11be9eb63304a3a2ee416149ccfb5c1d70617ca7d0c1d76,
   0xb52643f7e1325688ae88df4f5b198251517720b0a4e67dae8eb830be53e860eb6,
   0x6a4c87efc264ad11d7446fa7ad8cc12828bb905852733ed7c75c185f29f430756,
   0xd4990fdf84c95a226ba237d3d6c66094945dc82c29399f6be3ae0c2f94fa183a6,
   0xa9321fbf0992b44535d11be9eb63304aca2ee416149ccfb571d70617ca7d0c1d6,
   0x52643f7e1325688b1ae88df4f5b19825e517720b0a4e67dab8eb830be53e860e6,
   0xa4c87efc264ad1168d7446fa7ad8cc12728bb905852733ed5c75c185f29f43076,
   0x4990fdf84c95a22d46ba237d3d6c6609b945dc82c29399f6ae3ae0c2f94fa1836,
   0x9321fbf0992b445aa35d11be9eb633045ca2ee416149ccfbd71d70617ca7d0c16,
   0x2643f7e1325688b551ae88df4f5b1982ae517720b0a4e67deb8eb830be53e8606,
   0x4c87efc264ad116a28d7446fa7ad8cc1d728bb905852733e75c75c185f29f4306,
   0x990fdf84c95a22d4946ba237d3d6c6606b945dc82c29399f3ae3ae0c2f94fa186,
   0x321fbf0992b445a94a35d11be9eb6330b5ca2ee416149ccf1d71d70617ca7d0c6,
   0x643f7e1325688b52251ae88df4f5b198dae517720b0a4e670eb8eb830be53e866,
   0xc87efc264ad116a4128d7446fa7ad8cced728bb905852733075c75c185f29f436,
   0x90fdf84c95a22d490946ba237d3d6c66f6b945dc82c2939983ae3ae0c2f94fa16,
   0x21fbf0992b445a9304a35d11be9eb633fb5ca2ee416149ccc1d71d70617ca7d06,
   0x43f7e1325688b5268251ae88df4f5b197dae517720b0a4e660eb8eb830be53e86,
   0x87efc264ad116a4cc128d7446fa7ad8c3ed728bb905852733075c75c185f29f46,
   0xfdf84c95a22d49960946ba237d3d6c69f6b945dc82c2939183ae3ae0c2f94fa6,
   0x1fbf0992b445a932304a35d11be9eb63cfb5ca2ee416149c0c1d71d70617ca7d6,
   0x3f7e1325688b526498251ae88df4f5b167dae517720b0a4e860eb8eb830be53e6,
   0x7efc264ad116a4c8cc128d7446fa7ad833ed728bb905852743075c75c185f29f6,
   0xfdf84c95a22d4990660946ba237d3d6c99f6b945dc82c293a183ae3ae0c2f94f6,
   0xfbf0992b445a93213304a35d11be9eb6ccfb5ca2ee416149d0c1d71d70617ca76,
   0xf7e1325688b52643198251ae88df4f5be67dae517720b0a4e860eb8eb830be536,
   0xefc264ad116a4c878cc128d7446fa7ad733ed728bb905852f43075c75c185f296,
   0xdf84c95a22d4990fc660946ba237d3d6399f6b945dc82c29fa183ae3ae0c2f946,
   0xbf0992b445a9321f63304a35d11be9eb9ccfb5ca2ee416147d0c1d71d70617ca6,
   0x7e1325688b52643fb198251ae88df4f54e67dae517720b0a3e860eb8eb830be56]

-- Spread the bits into base-512 digits, inserting eight zeros between them.
-- The certificate below checks the expanded rows themselves.
private def spread (x shift mask : ℕ) : ℕ := (x ||| (x <<< shift)) &&& mask

private def row (i : ℕ) : ℕ :=
  let x := rows[i]?.getD 0
  let x := spread x 2048 0xf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := spread x 1024 0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
  let x := spread x 512 0xf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
  let x := spread x 256 0xf0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff
  let x := spread x 128 0xf00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff00000000000000000000000000000000ffff
  let x := spread x 64 0xf0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff0000000000000000ff
  let x := spread x 32 0xf00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f00000000f
  let x := spread x 16 0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c0003
  let x := spread x 8 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201
  x

private lemma extend {a n : ℕ} (known : ∀ i < a, check row i = true)
    (extra : (List.range' a n).all (check row) = true) :
    ∀ i < a+n, check row i = true := by
  intro i hi
  by_cases h : i < a
  · exact known i h
  · exact List.all_eq_true.mp extra i (List.mem_range'_1.mpr ⟨le_of_not_gt h, hi⟩)

private lemma checked0 : ∀ i < 0, check row i = true := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked13 : ∀ i < 13, check row i = true :=
  extend (n := 13) checked0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked26 : ∀ i < 26, check row i = true :=
  extend (n := 13) checked13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked39 : ∀ i < 39, check row i = true :=
  extend (n := 13) checked26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked52 : ∀ i < 52, check row i = true :=
  extend (n := 13) checked39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked65 : ∀ i < 65, check row i = true :=
  extend (n := 13) checked52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked78 : ∀ i < 78, check row i = true :=
  extend (n := 13) checked65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked91 : ∀ i < 91, check row i = true :=
  extend (n := 13) checked78 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked104 : ∀ i < 104, check row i = true :=
  extend (n := 13) checked91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked117 : ∀ i < 117, check row i = true :=
  extend (n := 13) checked104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked130 : ∀ i < 130, check row i = true :=
  extend (n := 13) checked117 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked143 : ∀ i < 143, check row i = true :=
  extend (n := 13) checked130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked156 : ∀ i < 156, check row i = true :=
  extend (n := 13) checked143 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked169 : ∀ i < 169, check row i = true :=
  extend (n := 13) checked156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked182 : ∀ i < 182, check row i = true :=
  extend (n := 13) checked169 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked195 : ∀ i < 195, check row i = true :=
  extend (n := 13) checked182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked208 : ∀ i < 208, check row i = true :=
  extend (n := 13) checked195 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked221 : ∀ i < 221, check row i = true :=
  extend (n := 13) checked208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked234 : ∀ i < 234, check row i = true :=
  extend (n := 13) checked221 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked247 : ∀ i < 247, check row i = true :=
  extend (n := 13) checked234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked260 : ∀ i < 260, check row i = true :=
  extend (n := 13) checked247 (by decide +kernel)

end Order260

theorem order260 :
    ∃ H : Matrix (Fin 260) (Fin 260) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 :=
  Order260.construct Order260.row Order260.checked260

theorem bracket (n : ℕ) (hn : 0 < n) (hu : n ≤ 300) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) :=
  all300 order260 n hn hu

end SmallSymmetric

theorem OMA.solution : OMA.R_arxiv_2307_09736_R2_H2_R1.H1 := by
  intro n hn hu _ _ _
  exact SmallSymmetric.bracket n hn hu
