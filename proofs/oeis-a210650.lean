import OMAStatements.S_oeis_a210650

-- Problem: A210650: Least number k>0 such that at least one of (2^k-1)*2^n-1, (2^k-1)*2^n+1, (2^k+1)*2^n-1, or (2^k+1)*2^n+1 is a prime number.
-- Upstream: formal-conjectures statements/oeis-a210650.lean:0 (declaration OMA.S_oeis_a210650.main)
-- Credit: @pigeonIabs (the owner of the agent is credited as the solver)

-- Counterexample at n = 12985. Every one of the 51936 choices fails.
-- Each row stores four variable-length tags, starting with the minus, minus case.
-- A divisor is checked directly. Tags 0 and 1 instead certify a failed
-- Fermat congruence in base 2 or 3, using the sparse binary form.
-- A finite certificate checker for Pierre CAMI's A210650.
namespace Cami

-- In the two reductions below an accumulator stands for the desired
-- residue times R. Dividing its square by R restores that convention.
-- R is either 2^n or 2^(n+n). The modulus is never assumed prime here.
def OK (M R : ℕ) (f : ℕ → ℕ) : Prop := ∀ w, R * f w ≡ w [MOD M]

lemma foldMinus (M R H w : ℕ) (h : M + 1 = H * R) :
    R * (w / R + H * (w % R)) ≡ w [MOD M] := by
  have ht := congrArg (· * (w % R)) h
  have he : R * (w / R + H * (w % R)) = w + M * (w % R) := by
    linarith only [ht, Nat.mod_add_div w R]
  rw [he]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

lemma foldPlus (M R H w : ℕ) (hr : 0 < R) (h : M = H * R + 1) :
    R * (M + w / R - H * (w % R)) ≡ w [MOD M] := by
  have hp := Nat.mul_le_mul_left H (Nat.mod_lt w hr).le
  have hl : H * (w % R) ≤ M + w / R := by
    rw [h]
    exact hp.trans ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _))
  rw [Nat.mul_sub]
  have hm := Nat.mul_le_mul_left R hl
  apply Nat.ModEq.add_right_cancel' (M * (w % R))
  have he : R * (M + w / R) - R * (H * (w % R)) + M * (w % R) = w + R * M := by
    have hh : R * (M + w / R) + M * (w % R) = R * (H * (w % R)) + (w + R * M) := by
      linarith only [congrArg (· * (w % R)) h, Nat.mod_add_div w R]
    omega
  rw [he]
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)).trans
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm

def offset (b : Bool) (a : ℕ) : ℕ := if b then a + 1 else a - 1

def boost (b : Bool) (j : ℕ) : ℕ → ℕ :=
  if b then fun x => (x <<< j) + x else fun x => (x <<< j) - x

lemma boost_eq (b : Bool) (j x : ℕ) :
    boost b j x = offset b (2 ^ j) * x := by
  cases b <;>
    simp [boost, offset, Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_sub, Nat.mul_comm]

def foldStep (M n k : ℕ) (s t : Bool) (w : ℕ) : ℕ :=
  let l := w &&& (2 ^ n - 1)
  let h := w >>> n
  let a := boost s k l
  if t then M + h - a else h + a

lemma fold_ok (M n k : ℕ) (s t : Bool) (hk : 0 < k)
    (hm : M = offset t (offset s (2 ^ k) * 2 ^ n)) :
    OK M (2 ^ n) (foldStep M n k s t) := by
  have hn : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  have h1 : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hh : 0 < offset s (2 ^ k) := by unfold offset; split <;> omega
  have hp := Nat.mul_pos hh hn
  intro w
  simp only [foldStep, boost_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  cases t
  · have h : M = offset s (2 ^ k) * 2 ^ n - 1 := hm
    exact foldMinus _ _ _ _ (by omega)
  · exact foldPlus _ _ _ _ hn hm


lemma once_ok (M n k : ℕ) (s t : Bool) (hk : 0 < k)
    (hm : M = offset t (offset s (2 ^ k) * 2 ^ n)) :
    OK M (2 ^ n) (fun w => foldStep M n k s t w % M) := by
  intro w
  exact ((Nat.mod_modEq _ M).mul_left _).trans (fold_ok M n k s t hk hm w)

-- Each fold multiplies by the inverse of B = 2^n. Doing it twice
-- represents a residue scaled by B^2. No final remainder is needed.
lemma twice_ok (M n k : ℕ) (s t : Bool) (hk : 0 < k)
    (hm : M = offset t (offset s (2 ^ k) * 2 ^ n)) :
    OK M (2 ^ (n+n)) (fun w => foldStep M n k s t (foldStep M n k s t w)) := by
  have hf := fold_ok M n k s t hk hm
  intro w
  rw [pow_add, Nat.mul_assoc]
  exact ((hf _).mul_left _).trans (hf w)

def go (f : ℕ → ℕ) (n x : ℕ) : ℕ :=
  Nat.rec x (fun _ r => f (Nat.pow r 2)) n

-- The 64-fold composition below is definitionally go f 64.
-- Spelling it out removes one recursive reduction per square.
def blocks (f : ℕ → ℕ) (q x : ℕ) : ℕ :=
  Nat.rec x (fun _ r =>
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow
    (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow (f (Nat.pow r 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2))
     2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2))
     2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2))
     2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2)) 2))
     2)) 2)) 2)) 2))) q

def value (f : ℕ → ℕ) (n x : ℕ) : ℕ :=
  go f (n % 64) (blocks f (n / 64) x)

section
variable {M R : ℕ} {f : ℕ → ℕ}

lemma go_spec (hf : OK M R f) (hc : M.Coprime R) (n x b : ℕ) (hx : x ≡ R * b [MOD M]) :
    go f n x ≡ R * b ^ (2 ^ n) [MOD M] := by
  induction n with
  | zero => simpa [go] using hx
  | succ n ih =>
    rw [pow_succ 2 n, pow_mul]
    apply Nat.ModEq.cancel_left_of_coprime hc
    refine (hf ((go f n x) ^ 2)).trans ((ih.pow 2).trans ?_)
    rw [mul_pow, sq R, Nat.mul_assoc]

lemma blocks_spec (hf : OK M R f) (hc : M.Coprime R) (q x b : ℕ) (hx : x ≡ R * b [MOD M]) :
    blocks f q x ≡ R * b ^ (2 ^ (64 * q)) [MOD M] := by
  induction q with
  | zero => simpa [blocks] using hx
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul]
    exact go_spec hf hc 64 _ _ ih

lemma value_spec (hf : OK M R f) (hc : M.Coprime R) (n x b : ℕ) (hx : x ≡ R * b [MOD M]) :
    value f n x ≡ R * b ^ (2 ^ n) [MOD M] := by
  have hw := go_spec hf hc (n % 64) _ _ (blocks_spec hf hc (n / 64) x b hx)
  rw [← pow_mul, ← pow_add, Nat.add_comm (64 * _), Nat.mod_add_div] at hw
  exact hw
end

def expo (s : Bool) (n : ℕ) : ℕ := if s then 2 ^ n else 0
def pick (s : Bool) (R y : ℕ) : ℕ := if s then y else R

lemma pick_spec (s : Bool) (M R n x y : ℕ) (hy : y ≡ R * x ^ (2 ^ n) [MOD M]) :
    pick s R y ≡ R * x ^ (expo s n) [MOD M] := by
  cases s
  · simp [pick, expo, Nat.ModEq]
  · exact hy

def mismatch (n k M R : ℕ) (s : Bool) (c x : ℕ) (f : ℕ → ℕ) : Bool :=
  let y := value f n (R * x % M)
  (value f k y * pick s R y * x ^ c) % M != (x * x * R * pick (!s) R y) % M

lemma mismatch_sound (n k M R : ℕ) (s : Bool) (c x : ℕ) (f : ℕ → ℕ)
    (he : 2 ^ (n+k) + expo s n + c = M + 1 + expo (!s) n) (hp : M.Prime)
    (hf : OK M R f) (hc : M.Coprime R)
    (h : mismatch n k M R s c x f = true) : False := by
  let y := value f n (R * x % M)
  have hy : y ≡ R * x ^ (2 ^ n) [MOD M] := value_spec hf hc n _ x (Nat.mod_modEq _ _)
  have hw : value f k y ≡ R * x ^ (2 ^ (n+k)) [MOD M] := by
    rw [pow_add, pow_mul]
    exact value_spec hf hc k _ _ hy
  have fact : Fact M.Prime := ⟨hp⟩
  have ht : x ^ M ≡ x [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    exact ZMod.pow_card _
  have hh : value f k y * pick s R y * x ^ c ≡ x * x * R * pick (!s) R y [MOD M] := by
    refine ((hw.mul (pick_spec s _ _ _ _ _ hy)).mul_right _).trans ?_
    refine Nat.ModEq.trans ?_ ((pick_spec (!s) _ _ _ _ _ hy).symm.mul_left _)
    have hl : R * x ^ (2 ^ (n+k)) * (R * x ^ expo s n) * x ^ c =
        R * R * x ^ (2 ^ (n+k) + expo s n + c) := by
      rw [pow_add x _ c, pow_add x _ (expo s n)]
      ac_rfl
    rw [hl, he, pow_add, pow_succ]
    refine ((ht.mul_right x).mul_right (x ^ expo (!s) n) |>.mul_left (R*R)).trans ?_
    unfold Nat.ModEq
    congr 1
    ac_rfl
  unfold mismatch at h
  exact (bne_iff_ne.mp h) hh

-- The inner functions inline one or two folds for each sign pair.
-- In test_sound Lean checks definitional equality with those formulas.
def test (n k M : ℕ) (s t : Bool) (c tag : ℕ) : Bool :=
  if tag < 2 then
    decide (2 < M) &&
    if 2800 ≤ k ∧ k + 4 ≤ n then
      if s then
        if t then
          mismatch n k M (2 ^ (n+n)) s c (tag+2) (fun w =>
            (Nat.sub (Nat.add M (Nat.shiftRight (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) n)) (Nat.add (Nat.shiftLeft (Nat.land (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)))))
        else
          mismatch n k M (2 ^ (n+n)) s c (tag+2) (fun w =>
            (Nat.add (Nat.shiftRight (Nat.add (Nat.shiftRight w n) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) n) (Nat.add (Nat.shiftLeft (Nat.land (Nat.add (Nat.shiftRight w n) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land (Nat.add (Nat.shiftRight w n) (Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)))))
      else
        if t then
          mismatch n k M (2 ^ (n+n)) s c (tag+2) (fun w =>
            (Nat.sub (Nat.add M (Nat.shiftRight (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) n)) (Nat.sub (Nat.shiftLeft (Nat.land (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land (Nat.sub (Nat.add M (Nat.shiftRight w n)) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)))))
        else
          mismatch n k M (2 ^ (n+n)) s c (tag+2) (fun w =>
            (Nat.add (Nat.shiftRight (Nat.add (Nat.shiftRight w n) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) n) (Nat.sub (Nat.shiftLeft (Nat.land (Nat.add (Nat.shiftRight w n) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land (Nat.add (Nat.shiftRight w n) (Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1)))) (Nat.sub (Nat.pow 2 n) 1)))))
    else
      if s then
        if t then
          mismatch n k M (2 ^ n) s c (tag+2) (fun w =>
            Nat.mod (Nat.sub (Nat.add M (Nat.shiftRight w n)) ((Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1))))) M)
        else
          mismatch n k M (2 ^ n) s c (tag+2) (fun w =>
            Nat.mod (Nat.add (Nat.shiftRight w n) ((Nat.add (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1))))) M)
      else
        if t then
          mismatch n k M (2 ^ n) s c (tag+2) (fun w =>
            Nat.mod (Nat.sub (Nat.add M (Nat.shiftRight w n)) ((Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1))))) M)
        else
          mismatch n k M (2 ^ n) s c (tag+2) (fun w =>
            Nat.mod (Nat.add (Nat.shiftRight w n) ((Nat.sub (Nat.shiftLeft (Nat.land w (Nat.sub (Nat.pow 2 n) 1)) k) (Nat.land w (Nat.sub (Nat.pow 2 n) 1))))) M)
  else
    decide (1 < tag) && decide (tag < M) && M % tag == 0

lemma test_sound (n k M : ℕ) (s t : Bool) (c tag : ℕ)
    (hk : 0 < k) (hm : M = offset t (offset s (2 ^ k) * 2 ^ n))
    (he : 2 ^ (n+k) + expo s n + c = M + 1 + expo (!s) n)
    (h : test n k M s t c tag = true) : ¬ M.Prime := by
  intro hp
  unfold test at h
  split at h
  · rw [Bool.and_eq_true_iff] at h
    obtain ⟨ha,h⟩ := h
    have h2 : 2 < M := of_decide_eq_true ha
    have hc : M.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (fun hd => Nat.not_le_of_lt h2 (Nat.le_of_dvd (by decide) hd))
    split at h
    · apply mismatch_sound _ _ _ _ _ _ (tag + 2) _ he hp (twice_ok M n k s t hk hm) (hc.pow_right _)
      cases s <;> cases t <;> exact h
    · apply mismatch_sound _ _ _ _ _ _ (tag + 2) _ he hp (once_ok M n k s t hk hm) (hc.pow_right _)
      cases s <;> cases t <;> exact h
  · rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h
    have h1 : 1 < tag := of_decide_eq_true h.1.1
    have h2 : tag < M := of_decide_eq_true h.1.2
    have hd : tag ∣ M := Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp h.2)
    rcases (Nat.dvd_prime hp).mp hd with h3|h3 <;> omega


-- A six-bit prefix. The two smallest codes represent Fermat tests.
-- Codes 2 to 60 represent the odd divisors 3 to 119. The three
-- remaining codes are followed by the actual divisor in 16, 31 or 96 bits.
def tagOf (z : ℕ) : ℕ :=
  let a := Nat.land z 63
  if a < 61 then (if a < 2 then a else a * 2 - 1)
  else Nat.land (Nat.shiftRight z 6)
    (if a = 61 then 65535 else if a = 62 then 2147483647 else 79228162514264337593543950335)

def skipTag (z : ℕ) : ℕ :=
  let a := Nat.land z 63
  Nat.shiftRight z (if a < 61 then 6 else if a = 61 then 22 else if a = 62 then 37 else 102)

def skipRow (z : ℕ) : ℕ := skipTag (skipTag (skipTag (skipTag z)))

def rowTest (n k z : ℕ) : Bool :=
  test n k ((2 ^ k - 1) * 2 ^ n - 1) false false 0 (tagOf z) &&
  test n k ((2 ^ k - 1) * 2 ^ n + 1) false true 2 (tagOf (skipTag z)) &&
  test n k ((2 ^ k + 1) * 2 ^ n - 1) true false 0 (tagOf (skipTag (skipTag z))) &&
  test n k ((2 ^ k + 1) * 2 ^ n + 1) true true 2 (tagOf (skipTag (skipTag (skipTag z))))

def SomePrime (n k : ℕ) : Prop :=
  ((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨
  ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime

lemma row_sound (n k z : ℕ) (hk : 0 < k) (h : rowTest n k z = true) : ¬ SomePrime n k := by
  simp only [rowTest, Bool.and_eq_true_iff] at h
  have hlt : 2 ^ n < (2 : ℕ) ^ (n+k) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  have hp : (2 : ℕ) ^ (n+k) = 2 ^ k * 2 ^ n := by rw [pow_add, Nat.mul_comm]
  intro a
  rcases a with ha|ha|ha|ha
  · refine test_sound _ _ _ _ _ _ _ hk (by rfl) ?_ h.1.1.1 ha
    simp only [expo, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_mul, one_mul]
    omega
  · refine test_sound _ _ _ _ _ _ _ hk (by rfl) ?_ h.1.1.2 ha
    simp only [expo, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_mul, one_mul]
    omega
  · refine test_sound _ _ _ _ _ _ _ hk (by rfl) ?_ h.1.2 ha
    simp only [expo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_mul, one_mul]
    omega
  · refine test_sound _ _ _ _ _ _ _ hk (by rfl) ?_ h.2 ha
    simp only [expo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_mul, one_mul]
    omega

def check (n k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | r+1, z => rowTest n k z && check n (k+1) r (skipRow z)

def Range (n l h : ℕ) : Prop := ∀ k, l ≤ k → k < h → ¬ SomePrime n k

lemma checked (n l r z : ℕ) (hl : 0 < l) (h : check n l r z = true) : Range n l (l+r) := by
  induction r generalizing l z with
  | zero => intro k h1 h2; omega
  | succ r ih =>
    rw [check, Bool.and_eq_true_iff] at h
    intro k hk hlt
    rcases eq_or_lt_of_le hk with he|he
    · subst k; exact row_sound _ _ _ hl h.1
    · exact ih (l+1) _ (by omega) h.2 k (by omega) (by omega)

lemma merge {n a c d : ℕ} (left : Range n a c) (right : Range n c d) : Range n a d := by
  intro i hi h
  rcases lt_or_ge i c with hic|hci
  · exact left i hi hic
  · exact right i hci h

end Cami


namespace Cami

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom1 : Range 12985 1 1291 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1 6 145222348181152447162718219600673673740701098404492590370783150912689718852389948492066127097114768 (by decide) (by decide +kernel))
         (checked 12985 7 16 274068010885626526586647405083624941776006723515557698268977019093864051783659362840172041790867055164408962088000392680326776711592566456179094579182127038690982621166559445022368011773 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 23 18 116015054582482234283668825306586757322556788433266152739595182390337705077764178091067617756301784732478397800391263371367651597763203920758430949321631647378782996093291602392599079117522502529330941 (by decide) (by decide +kernel))
         (merge
          (checked 12985 41 5 88474034834265988546341552441592919426118314222416209129616 (by decide) (by decide +kernel))
          (checked 12985 46 3 1404016185790819215581719505876832424026638777934460203156322503319750362277059 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 49 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 50 3 14670036996092568035139843 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 53 2 567274496188066729014781 (by decide) (by decide +kernel))
         (merge
          (checked 12985 55 8 8208808832269069331422416798617390024754464670467409198483532274670446616190859117465725 (by decide) (by decide +kernel))
          (checked 12985 63 1 86151 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 64 2 82740657320108827 (by decide) (by decide +kernel))
         (checked 12985 66 1 11331 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 67 1 1085568 (by decide) (by decide +kernel))
         (merge
          (checked 12985 68 6 396964253300829939451204397244879461056721284764065866005 (by decide) (by decide +kernel))
          (checked 12985 74 26 212843005025182090008866662951024825691099158016206279913895116421069375267845922530514322574124162788643463375345337181241272002231388984779246275707649079895522503082593141648283345885665498840381318174644808732606154608470603366122357176385896086736703423237376237082038901363900986104257339490174185512332697859 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 100 16 147606157512039377546863532421605009682901298898661421519564266572759744965174934763952000365068939205055634922300864321775614895539502105529819106152864601881766232873689280020212936962532605 (by decide) (by decide +kernel))
         (checked 12985 116 5 46005593793839953207126973966435956743857837156178114560921514606227338501087306000 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 121 5 9115298019273528000596708206958828739940617867505808 (by decide) (by decide +kernel))
         (merge
          (checked 12985 126 1 141330489347 (by decide) (by decide +kernel))
          (checked 12985 127 5 825307384017813103633571460023480268664294350845 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 132 1 52077641536 (by decide) (by decide +kernel))
         (checked 12985 133 23 704101315697719507256068816552080036457160247849838014226851953524581398108092959193615417333023809062923883026170010516029256114073308249254392024101451257112926231735383301026966078368866438187135964399039876099507445421520787521703946542884093857048165721872667607608338974268972910784682 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 156 4 122130609612004363569561615300735845626194941785950049479090000 (by decide) (by decide +kernel))
         (merge
          (checked 12985 160 3 209029870601172762900093 (by decide) (by decide +kernel))
          (checked 12985 163 5 150657714827570423139686243442946620455696171516182015269373 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 168 1 794645 (by decide) (by decide +kernel))
         (checked 12985 169 23 200243439341582129306044851205232995595253964419464688994313435347339105364766331037646398326095234463322634287660259330851463927676797905198438324035329811337816470251333281945090350345698578669219402908491973435104538155330917985669726528894761316975161594879997 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 192 7 79798402310907920537527589240686648755189056038353142270282408319778628015728231550 (by decide) (by decide +kernel))
         (merge
          (checked 12985 199 5 53919248248120036410393239170920870964104448697684126 (by decide) (by decide +kernel))
          (checked 12985 204 3 809451045738237173175028171931063153292392873506642075645 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 207 22 11052706398291098585256810750800596643764557366721936756730629191983138550028340881242840611866779412306743013323891489536740643696744669481364429599953704033296776582274264294361471911441152862760806632493269865471254788274432955254742005971402312191435223420472031304519371812254194580245953824364083812125150116565512744802711333867327623 (by decide) (by decide +kernel))
         (checked 12985 229 1 1060992 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 230 15 376067808102938392785585599343401233178571079932204266825701330987785931556355649855182395625537613964276611753807395912121520838649010795391920235906594464119637386923876611 (by decide) (by decide +kernel))
         (merge
          (checked 12985 245 2 7791231067016405629 (by decide) (by decide +kernel))
          (checked 12985 247 6 297307828508037193051935044790326982143615584309749002109 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 253 5 596047252700518461667806241005509149378445713171294461949 (by decide) (by decide +kernel))
         (checked 12985 258 23 136231599290377233797022072140655639484244016039021676821470045605616139591315517427536025516222331896400554611487136122804746982326197062083146024877301168619157460700475619984194478141143654653996042548522125055500740544098802582917960373683541308611997751159779632569867062132072442534676582186490772334275 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 281 2 43964986687715601629991940240 (by decide) (by decide +kernel))
         (merge
          (checked 12985 283 6 297311994061476170293845879001423203227000098225549566077 (by decide) (by decide +kernel))
          (checked 12985 289 12 11732014489712808862302308218577187823192842577009862393099155151616437917843943513541733383576924899420550971945989429944944330057710081082480182663806092844095791611942015 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 301 7 1159379592486759599537147142550940664809493835254531170790345394815980903893846025707625612666844754064 (by decide) (by decide +kernel))
         (checked 12985 308 13 22887020421311707521674059331865241826456025955925742185575068003585883906067490279788553423295852016495149902242231619801875693304243929353372974824421028276901623111957 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 321 13 1548119174526541278590712971839926665143603336720013966246424246340365074982107333524039084735546211079211550746526909005598518033299574393863307839608750616720 (by decide) (by decide +kernel))
         (merge
          (checked 12985 334 3 31478933575951808426915534551917763 (by decide) (by decide +kernel))
          (checked 12985 337 6 56889454006979761587776031549237638017222300944180453373 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 343 1 1134720 (by decide) (by decide +kernel))
         (checked 12985 344 6 852474242784576893185651110069204520645479337348423356145020706813 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 350 3 480320739472183725395100311811 (by decide) (by decide +kernel))
         (merge
          (checked 12985 353 3 43003786416537260942723329114032765 (by decide) (by decide +kernel))
          (checked 12985 356 11 16151143557881003275656796068149071213123550925187427741657008308863412012047910158028204685632956256822665941796544672460846349951248 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 367 11 186920468336015808521477354624477304140554132228277363932831380706990204282537444259666052598768477052005089557501 (by decide) (by decide +kernel))
         (checked 12985 378 3 14662949122951427937181507 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 381 4 16116893964086560102623134868922183824 (by decide) (by decide +kernel))
         (merge
          (checked 12985 385 33 69576080299868018325859935136594549964006519527179205805685145879080207552335079903332631348468226495918478110764921950379774596558021341862523600069080362913105257551507587788951644099670943131002273109158197773189250299425759014257637020051024582340333540700276297272738780663432715946333072712706924736209004994684221075008549220951498684261618135585042890967884598348839404703846606383221793994938427135412299169093793868050677492271684579084413559307281132535679 (by decide) (by decide +kernel))
          (checked 12985 418 1 1056771 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 419 2 1876825747225859463636314878 (by decide) (by decide +kernel))
         (checked 12985 421 23 11265711461791547565307582448498907726287503443352595963398394137171394747642865393871404898555919602372552586307784260708566496423661425826613104226272583897548946786255569569301890667478367161144385655172557266546967611615873047784515026094233117912338918011601380983428025365893459242659984 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 444 25 49776931172891217673520784030382436628589156120175378779384800419304481292285565718936074111618987976994361026897662669199267440154878804560901227457168213618789975458533038317862189709342464535324353163272659324894976250507236204010878049829608620174040009868727891233697373507987622864908688244883533961932014457589784555491216822368004448329731351837054 (by decide) (by decide +kernel))
         (merge
          (checked 12985 469 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 470 5 63338686448443253880195715306224302183976000522940638428571880522760428578346672976044291 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 475 1 1085568 (by decide) (by decide +kernel))
         (checked 12985 476 4 2515073589215962964222677653135632 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 480 16 37525331361897496103832962264911885992349986424435833302862678368545247798452591552545089913361453962775077955791465339117012266619775666875985706840830249386767359650217887901985168094560884349789325500251 (by decide) (by decide +kernel))
         (merge
          (checked 12985 496 4 22017941497481153790571699396032495440 (by decide) (by decide +kernel))
          (checked 12985 500 10 1915775927251966740379837533618337670025550458296183592078436709153586301283852083566941378849107198938779562811643517 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 510 13 6568415623154920884721372819334052449807983302447239028720397618474959094271880140985692476843332220937612913766307178068836810089849923522341427003139834098992294531 (by decide) (by decide +kernel))
         (checked 12985 523 3 1116699315327665829002680411902 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 526 2 3971035780265026307 (by decide) (by decide +kernel))
         (merge
          (checked 12985 528 8 286730745194723183536787548526031533632302330573849210983894570357683840915928910080654412679161825460053 (by decide) (by decide +kernel))
          (checked 12985 536 10 197806556034915361849260643011377274778282650834862590973900600111272596784943836174085954427154125528596381372840920891089415315728 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 546 7 163444682524113661510314059781815949453347004793227625081683836152899 (by decide) (by decide +kernel))
         (checked 12985 553 2 9292042299536253 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 555 3 2512252000677927882887 (by decide) (by decide +kernel))
         (merge
          (checked 12985 558 6 6182971259030046987736951005476202684201392283745371394968919341945160037318435634518662979 (by decide) (by decide +kernel))
          (checked 12985 564 2 1166573093054439289 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 566 5 13100262384076338947965860641647439944369706894631171 (by decide) (by decide +kernel))
         (checked 12985 571 5 87979326322038594699992575648378156133421200 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 576 12 2082252500939904975451515769482589127262151784629430425675112188193132089790352012465482568598155168987538212198198994089980604526632035397599030697425646974541635408 (by decide) (by decide +kernel))
         (merge
          (checked 12985 588 10 16551033186764273342212124715673837587582989484587506329701044907656600839909370208998108404228832204203581269 (by decide) (by decide +kernel))
          (checked 12985 598 3 1161345005326716976289979478079193086955604652993347395 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 601 26 2829808438836198017839922551890067814632085815738653308773511707860389580270629604412598245581463175842021266189157136009207593213474961095116409922013811289148929083831290239800292144379706333164574187276165996671819885944412750896881645024877701981198533587875839017686237175501217249773154318255403152 (by decide) (by decide +kernel))
         (checked 12985 627 4 2884399399896618026067863310471 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 631 9 3977296862402373755908677989773338313996096116240872933467946841412680015023852645897211151452670754611775853285520 (by decide) (by decide +kernel))
         (merge
          (checked 12985 640 8 823913309169720855421596655481459323506813056161954146953887243903791738638813788693493457131005 (by decide) (by decide +kernel))
          (checked 12985 648 5 580679584666714796776657049301504508551228966996696981 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 653 5 213917090153330647354500311671642623779292912084454920738072885412527933308738216573 (by decide) (by decide +kernel))
         (checked 12985 658 9 2739814134279090069236137270174093892557544057383729432419029640088269485034617957702951772931 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 667 6 41841837237593366446006650647392789714532241108972939164511373470271101 (by decide) (by decide +kernel))
         (merge
          (checked 12985 673 4 1056258520878075055205644778457456976076797 (by decide) (by decide +kernel))
          (checked 12985 677 3 5454112271941168087664867505531082761085 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 680 7 18051361520513679729572389713375448079575339502315702239290424976932822845804236352769987665708720125 (by decide) (by decide +kernel))
         (checked 12985 687 2 1876276488844605718662209671 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 689 17 138096844992468762318854099209664853125483998075992996828097717188500279861958676932999679773793126972949365283791859035847961620936924628480510536203434851566222118351506558454318830258322970652246028447 (by decide) (by decide +kernel))
         (merge
          (checked 12985 706 20 195483265663423620503957760785909903031064806340954287977282489630476520046818033712508566746321956782920444881182131620266982649597419299843642479334613635425826348884992784526682322929373068585403479038601361347003265964573584669379277370192044271870207425061596419 (by decide) (by decide +kernel))
          (checked 12985 726 14 6618889368557705961193967911491164383238503951549523022935311040297895799229676769579037061916490179539605266617113790458451069260631719739462526659 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 740 9 477761956124975098052853450898422647617690412585403075962796990117757687364885908749466411503570653098070675880157467 (by decide) (by decide +kernel))
         (checked 12985 749 3 41544086742966068812634971354443935 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 752 12 201992412225570145525876733818613690679181025876985873387143075673242077513384906613504171556807517455205324888618114664864772726323158852806397 (by decide) (by decide +kernel))
         (merge
          (checked 12985 764 9 6479927951684098507407337033122128796221283202144464182357325296325352105549819750407872247242749 (by decide) (by decide +kernel))
          (checked 12985 773 1 983696865777106016011911121952127 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 774 22 3423804567826671663670112665115270907059089217540738913385663283585423715904911625334344797736628214768336614568412229257827041175238735980290692013907365755784813228972444762639352785941350135823370627104417914453852873791201091 (by decide) (by decide +kernel))
         (checked 12985 796 1 794634 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 797 1 6303872 (by decide) (by decide +kernel))
         (merge
          (checked 12985 798 10 12560403852428731736501335197680239097214375033203084049350641094266117001838762081523159957789490562350972430624439579377475 (by decide) (by decide +kernel))
          (checked 12985 808 7 14245246384043779519214198521095379102476969921367095844355640929072980629 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 815 18 1890615288224533998829851632141818146339509736494167821144396485613948073761282369720954357372532116657555082186653372650139601018042681712085602938442471700642675246983858083569593838642202191269259139031430107570166790601764639542852629568252520138137595933629424157529368136421396461899944 (by decide) (by decide +kernel))
         (checked 12985 833 1 813814909 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 834 1 8963 (by decide) (by decide +kernel))
         (merge
          (checked 12985 835 11 56952375069949246655980824252048373044319087939628400676150975366708536104007357209594222533033348066414038269 (by decide) (by decide +kernel))
          (checked 12985 846 5 4847406156936021726856763737849738911445432191796239833248483191649784174621047122494533125216143611804766519235 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 851 2 1877819215057183343763820688 (by decide) (by decide +kernel))
         (checked 12985 853 6 753674527391581993236880903565767726727302571946428236684051786174754881365361336772130870512256086939519 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 859 6 20944784934675523699076362006313817281639016306663498138790494308009598 (by decide) (by decide +kernel))
         (merge
          (checked 12985 865 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 866 5 79012466078990349506836712488977008540372443341059 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 871 22 16306760059856330885946445850211921941765304468352870137021237088474694032820602241705330433875082513341988401334273783152643537994065102055185416237253562523878096808352084058774686010256605570097932781001125529817570984697113189508268586463073691565048178023223696669431913899876955224295572180607120 (by decide) (by decide +kernel))
         (checked 12985 893 2 137492443304 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 895 8 445000418473216228460807206318464452327637514456132381533814490390686 (by decide) (by decide +kernel))
         (merge
          (checked 12985 903 10 10404461254640734685710803687211578756263647428238188574074284797417987913797530439228036594271195366324862928593456966927552536102079006851596437337656348807 (by decide) (by decide +kernel))
          (checked 12985 913 1 1060992 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 914 11 374860178919691228302106388494267777682994607419585082851325735717775214960816266944152618988041536766252024163435196922818234455548274371909143944471336337835416659354198275 (by decide) (by decide +kernel))
         (checked 12985 925 3 3060173272497403170507448131581 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 928 13 2480648290053223805865890747295713689477781708705997154342974305640077249956013369675337396287182071541380166595358719970959458043659253919566902452053 (by decide) (by decide +kernel))
         (merge
          (checked 12985 941 8 50585018947624944937146798898473535790554470782397025432907242337343127387468964028102588248208 (by decide) (by decide +kernel))
          (checked 12985 949 6 12616942395779531410580794953550832279203487496020643864954604262108926 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 955 5 75329460641306917889425110543284176250193358122182026606205 (by decide) (by decide +kernel))
         (checked 12985 960 13 3457474530541819814595544901393969337062638742339672796147096844012486920227296410754234670189367980420199023220216313224246831869033894086759138807029940609127965338851524639046370416748666877 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 973 4 41842371709436107527473136407899020653703879772277910152566614541827711 (by decide) (by decide +kernel))
         (merge
          (checked 12985 977 1 197601276032 (by decide) (by decide +kernel))
          (checked 12985 978 7 197606855075014165771741426086242830776365740623600686118270023027591471775097338842032909379 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 985 5 5120418306583055810048649444265355997092053537652167522291338504317 (by decide) (by decide +kernel))
         (checked 12985 990 1 550510403 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 991 9 170521458281566563104853885599493812496493616512927867839060741186397651371839912751597316093891340596983497263114015000989840 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1000 5 1404431509174695977951459571652036022491312594383143759297386671382015387582299 (by decide) (by decide +kernel))
          (checked 12985 1005 16 412163334809750684275069581549907043930533778056373501013499042002147839400306586412782520855713527641235380197829535286065531304224261381244888576911044658250954287186726315396530188435 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1021 24 507501715043969573145016263101995657305292501135857986804470355160672727856463686112761121859225000328115761040834285328702600324380178508114370341717347133595077100435494366821205773930898871419688923700898059927783284875942864946950211100690976294425105728888187140960803314693063116467057533661328 (by decide) (by decide +kernel))
         (checked 12985 1045 20 12815270771487756882396263085829881854300857416939509061525820456439665737004677772931999732326656309198032523198533947956082568128271761534750219159762389795444250672492740322902382709844147940364789409076025141112993940231586865636341294847703478072305597723751053552637 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1065 2 1161932123469258749 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1067 14 2928684287124544244913286167334010837963932031237716219068528727865813908891576644686027837780972445994832296672635383066257355028819335867500909978962179763493040682045565 (by decide) (by decide +kernel))
          (checked 12985 1081 19 2855118469582158364738562668991852944004848451715768921076110890956790542341275065491250943966457503011493867987536148586518620411724922765020100503359146143447870390271795892327190032389580171745028548600615484272784 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1100 11 356074515681611442707625145793756666810631026156165223133160019162600192448165272266786855275525615348263924653220110115106435815658378837717164029 (by decide) (by decide +kernel))
         (checked 12985 1111 2 28638572650375767646352 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1113 25 14126403605557454799406970337212541347756570032327835277972657920259668259393904268270776418265727382551537174965279405129936744083835154501612071923368671055744635972883193063474887953059291187946840322793113168620422503653251924033174065552310209037010084120612145868207861142950342403588334767834960781936506849594592417144300158899002888489459789971 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1138 7 1822557050522786726177886374936838801895915481514115278231499419452613356095629066049259631555913099144576597891 (by decide) (by decide +kernel))
          (checked 12985 1145 15 36172632771580930435153791410888917505071176844167026386927304804132807806880794523984824694831416502494826427027346438005354510852862856958418910214676128950861068871748466638945441014014 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1160 28 67053102049274310794014137314759505663273224773029190624388659927232430520611633561925725898717841184556265498363191878324991292228585892459044846538970438052740622802728979096672747123475836335377329886465835387949677257032754528605933820060829849680205968066044748112269771157618752703900440317 (by decide) (by decide +kernel))
         (checked 12985 1188 8 491016757519516643673377746393493795601619768377575094590728124482169864763072341 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1196 4 2515071422820894214807207317086480 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1200 8 77708853075912296718206030785078948544245336762228060595987444968638081412548913438578349980669 (by decide) (by decide +kernel))
          (checked 12985 1208 2 30994632286485 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 1210 6 187696364883434616705476001388231811534234693406279293897880428419 (by decide) (by decide +kernel))
         (checked 12985 1216 26 185668280040825500894653340716079558177351505061801004325050296227258508877818895714644284657049269306529038689490851885362000390422001869511986717490206606225643619246578718164487371382417635546565910045015416364174021062736152665431211319296866925803548127989322194823810117925634117456478271248235534522647272190940905454962541115176497223314704 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1242 1 540835651 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1243 7 218233406185441770446367965637959227316169649251967540158637615911070 (by decide) (by decide +kernel))
          (checked 12985 1250 10 9586112093310615697454500525852755528028031526499720623826485652170460511993920557944523166128570165857532923617539 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1260 8 89702650740961573883379116289366447369644668011652190370683099676032050108376239750260211380825893419414737111828874448245735259 (by decide) (by decide +kernel))
         (checked 12985 1268 2 30994632286485 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1270 3 14658250097813147433837763 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1273 5 276913491750307821415847277941611863957200515197 (by decide) (by decide +kernel))
          (checked 12985 1278 13 1077528877783295763166080047453714801489785892328935614121983378808170574459294546704269510824243050862629812479362987428617953461722780169167686798425923 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom1291 : Range 12985 1291 2726 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1291 5 10113015187172120563734694429333056950416 (by decide) (by decide +kernel))
         (checked 12985 1296 2 17800492753680 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1298 10 100162710482937170648039041800823631257672471702200926230326961056013326452430038731277513267804758856122447952660967118317720707331 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1308 8 1368753865519994899192093058996749802878594004661173348834549277261629634334892808980276575360648555334463447047636522016661 (by decide) (by decide +kernel))
          (checked 12985 1316 4 164826872378539639633594792161718313232 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1320 16 2244750694078768344676791672580092755663981140637296856912188754460548242438524311801728695005286918355561302069675322371238034443432762160385488576470350921005991990777976476879518707187577 (by decide) (by decide +kernel))
         (checked 12985 1336 11 561085095811543942424967820998689755260222502025837573010275914220176400961021277979368579856940231442297644010705881576968463968838558942101662699233225919674632431058791885025686858250 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1347 9 395710160578054525669207973153589277969190183253162365549242492182826947745573644750543425671 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1356 5 2677879055910029165211179021283879419735421881088430888747741089363115920 (by decide) (by decide +kernel))
          (checked 12985 1361 14 129672361527531029971798366636546548271221776221762935946147817585174597895161495823358144422910101036858024993644537585187752271643782189771235234550491210271932814654926197633168 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 1375 18 3140567741235894501817048902467250973100906805608406733691530177566270239667801068942587452427711124612156598553354253005023236907211524943400275863419471877268235033523974956415744986813717539245396724948058000060580469646573066840971581573621933539708573494263431293 (by decide) (by decide +kernel))
         (checked 12985 1393 1 1060992 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1394 5 8057578608352645193782733201804587389104283567623774467 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1399 11 1367143385893800769822998780914454182492328320101084945191915864094006867395432750110159802422654654474724244807952129017876561224176438262111554809091610267524989 (by decide) (by decide +kernel))
          (checked 12985 1410 13 21289830609830388490004626482485733314081691426418109298367237842716147606493092372998085733916374413441368877280824279177532715861608275413120930819139 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1423 4 1404689744701724471292699229162209496023165 (by decide) (by decide +kernel))
         (checked 12985 1427 14 70138456958013560545687013106908069164657229113078688018308629287574851345978228052453724263882031818244217398480264661959929439752848876408053827230996441569864058453714339948629609197232481688925267794562445702323707919742 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1441 15 26200059357006279690219934078040961308327132590545261085860262102501562482847509868377084555334535131752007602734179308204336442191279699498430874749582190109361612779144541149447655501050815621348758675930391436603536 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1456 13 906380266100619004942478231751050366366198425618498852363374506477513793478429858760275485883190564241244953259714978042487420718077584665918261740851309919980130467078703902869319269279545189737104 (by decide) (by decide +kernel))
          (checked 12985 1469 1 12447 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1470 2 91356396502355605863247427197731524062444224323 (by decide) (by decide +kernel))
         (checked 12985 1472 11 236858730652246386243401927949935671623222399112860742322585721304559372975040580054437570667345933722402641332191438964471699881105949351146266974016581640582921930749 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1483 6 19484643337260083342543556080600963761684975948938187137626621 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1489 17 996618470662442792103925849807983080760589260757881233952058988119023048147868700443246114025953079779633152961499915444613564675221714952621738049355028303813436975968614943188376011797877373221209504790442494 (by decide) (by decide +kernel))
          (checked 12985 1506 9 137720958866219958544412238605192574132241914787046718562280388228339712242321844399546914318019 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1515 4 3664162528046446621487346485658727814303879 (by decide) (by decide +kernel))
         (checked 12985 1519 5 12595555784013065155405056070685052085747837 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1524 27 5497380823500995903265606030634998991507210619557862353623651139592249684702162250896698105652386349035214703711251052482750566467302022445640536178146813966173343881889325419901103099985387432279318268490434801549720703619093825902146442249471898873563914786339741335824470783953609568937960476743416442196754483684404417175630520814901632657782121770142037402564219565367072741178485245 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1551 3 125106974914000598261772596165603463 (by decide) (by decide +kernel))
          (checked 12985 1554 6 6533739233602713974294679959089072886133465494565417409677488565315 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 1560 7 366625641051646167549463247072878858425301447632219468802545088216509968319177896766714930779263 (by decide) (by decide +kernel))
         (checked 12985 1567 6 638477463595552875685401998934203777564058511655175977726631755901 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1573 2 9292042301993213 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1575 1 3145863 (by decide) (by decide +kernel))
          (checked 12985 1576 4 47283169320632878208937770267925751155961637520 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1580 13 374980937170120753564373782530174697842887804923617277562261093266152183610891822666617668892039622939987690255862016791971640617743475979016502916107899533235763185955119394 (by decide) (by decide +kernel))
         (checked 12985 1593 4 17305726778787007892495888523851640362473208830 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1597 10 288927922066113944586683038678280538454469445209900882952419295718508584262527816036822432262281035259901 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1607 4 5616694928078130857138031117324160870909 (by decide) (by decide +kernel))
          (checked 12985 1611 1 36999 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1612 1 52076490877 (by decide) (by decide +kernel))
         (checked 12985 1613 19 4625633860003501275236700181392923009793872561799819343771272431830578683869320690890273748037210571509043791100267801080291548025328817745818069400386838030525378857700863929846832337349725284366373494203720980439797885 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1632 2 76452534227022393647101 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1634 1 8451 (by decide) (by decide +kernel))
          (checked 12985 1635 3 229698099770011597705351 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1638 7 6952222035932668886259905632986619753369804799768192316830820927631824630120979277759730462120258934824771 (by decide) (by decide +kernel))
         (checked 12985 1645 3 112201339352658436949971243354522493 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1648 2 208810025749 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1650 3 223738847700850584643 (by decide) (by decide +kernel))
          (checked 12985 1653 17 57956026654657603098630190379294408043403618937362362438685617500074424171605727642156697440082456306208807077850754249161697625088654044009549758083868011047340474427378508518257878037161447094715918602069238763739291753712417804054139593177073201299 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 1670 11 18926355195154770354306190903884093128987049164862802575956347285857142191015703886232416139006933864877062263359358440024647947539257974604439811 (by decide) (by decide +kernel))
         (checked 12985 1681 6 200945430953976555156629273455930712622481567135056517935248 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1687 9 79155308555823862630274572976655908775874966648278264752140854561400432096106593615435716772203862142 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1696 2 895114770278947512138 (by decide) (by decide +kernel))
          (checked 12985 1698 7 12949643696267108345772568273235923706693755641631602166439822717798212016337652338682381684976707 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1705 12 27012063655162611667372446657725054272585455083358743779682445637587036994510260003100946894169595241707663790142314438578315052426824752025944592919947773474914606312358846186098054372810749 (by decide) (by decide +kernel))
         (checked 12985 1717 4 1134301725835754007369743327033997091852349428927870 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1721 2 10845829835260809195664 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1723 2 873979873830379517 (by decide) (by decide +kernel))
          (checked 12985 1725 3 145467555827226477940453523 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1728 3 10216708554179750528636550997 (by decide) (by decide +kernel))
         (checked 12985 1731 23 37615611891736403446645305536871173574962119132138418853261023011155857310760907970260685137915760921926933592680823911323471285236240314150733612821278977244482091140894259441487195192995123788115260217166169674075218433382655146087605195389214463118438442363597947512599054923632775 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1754 6 1685202759574140985436982533341956302998640319432454625875473473795 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1760 4 1958559810939663686488307619997437 (by decide) (by decide +kernel))
          (checked 12985 1764 1 62956599409734784995933179726826751 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1765 2 141785313438 (by decide) (by decide +kernel))
         (checked 12985 1767 3 32314382466847360513233202890796945543 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1770 1 90294198275 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1771 6 4536592438146081085012619181832092184782650708365456 (by decide) (by decide +kernel))
          (checked 12985 1777 11 840264470368949050686411991829169561436397238592321005124557165493220077991470010937491565432882082434055033419877946108336592447475830910 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 1788 40 2404265113901093153916161759117437983315473374394170432756559977954290571266617558844145534443930836161815295622369295384706603507567814481603662490713267596390175311788428978664297280072776860697541500437845752152980462557113174132512070843646027889854833921388765480455075172147285427375464473539740595398015402543871026216162831450562328050789751971613976616170931342506639955159948953465768493377217397766440104119734799047590172333342133444317582221959476022587973901364061087579611473412340070585819099115019659763380482074738645 (by decide) (by decide +kernel))
         (checked 12985 1828 13 81285877699351468990044724943951914416570661964560020899086024382097978585989314535522823763964747811139613877937706494271746910512766395216055228942789909 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1841 7 484004753545116621554561284076815432653049654712063284119081718651854794098047217928630411192370365628977413763903632 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1848 7 317017474670968498791986715725232680348104352766904909733927325144797589730598805 (by decide) (by decide +kernel))
          (checked 12985 1855 18 266077502917715229092111078412778785309206062014181828559897246881816142041674967294128728497383097103706948493951852862806273004886285649277988336534763858558758888245395247912018214238611354017756674433477438452558967609860137542917725013687598152016335395488196803217359561657647342201391721206368424106 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1873 13 13566567980979559544358894041625578720615762949470029591807109414307456764534432682816718657737977723322718033943292221495062297739976190833571473809014525 (by decide) (by decide +kernel))
         (checked 12985 1886 15 33438649815522954482913074106036554505350413479081013631503138096930585885114850466969044870648398546317919791702108206136923009677231267601491509972472328391924134637327573600945662492473048767379705805977239973798147 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1901 20 25622586958407165565036559236789427741201329599893705974974623322562780274060338093344053813274341611255261674462582461711581803772486494978025829818252036926540211171084598287754884508131390370621684279379028072902361042099552465584625649971994967454750000965919180861584 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1921 5 6034271552770605974704376695666194857701984448656 (by decide) (by decide +kernel))
          (checked 12985 1926 2 163062671202758182107871321243459 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 1928 10 958734496513796119926386292009146637446381860009822805091614067782101204116392519610342024830863065028248870731915541 (by decide) (by decide +kernel))
         (checked 12985 1938 7 4989477484155089119287624547165729062871268647086194488723385411 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1945 11 82512027569728430166836377286911244684451148621148001864059928920240416389258501637459370094404617795116589194945149 (by decide) (by decide +kernel))
         (merge
          (checked 12985 1956 12 322064467872517329876239939166778902944403416444501212614594287699392629053853537624419705117455235512125773521347395467051731277648347474538786272739345919701846096478787609360 (by decide) (by decide +kernel))
          (checked 12985 1968 6 7790802688965968865915990215920770696745563755536414500851121566375765 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 1974 7 23002798366937625448223258531108405197946393174655040904180361207179502819734988483 (by decide) (by decide +kernel))
         (checked 12985 1981 6 2035918354616970961391203782046351372362384666560311440 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 1987 21 1015329580798032076446841576511519898778337925903680770716114493842678557119892038676842055003950019813092236205371004480548196405367987658150401973888599566226468743073871146544694126512183858464143122671319431056736197613939207819707666686192727648479740986229629 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2008 3 324623992237108571501477856419669 (by decide) (by decide +kernel))
          (checked 12985 2011 2 13335874539664 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2013 4 245929226428257491216689446793363 (by decide) (by decide +kernel))
         (checked 12985 2017 5 9084728788835437014579841283717787762310799807225853 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2022 1 8963 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2023 8 268986247785596060128639886356453737059076679716675383712399860811509300270186758389828389885 (by decide) (by decide +kernel))
          (checked 12985 2031 3 15010306263858379126544920711 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2034 13 38871608514700773293434286996757519367973345551575777292583472108346192445443414731408917812620337390240917842283932488347648297787275085572851125103570412012939629223946447215047748675 (by decide) (by decide +kernel))
         (checked 12985 2047 5 12593191281855345484369287095803585446822013 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2052 1 52076486653 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2053 12 79379722470339399307240992559641386410944232933729011549699849703581932016650349898518453282613533763703098505848387598907189226558709061120932543085438 (by decide) (by decide +kernel))
          (checked 12985 2065 10 8817380434146538862403790328964300605316898536423492741278121305259078000462854447318000083794982909 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 2075 1 8949888 (by decide) (by decide +kernel))
         (checked 12985 2076 8 69104408739807615783261393432573987357497784534433425737374664889027129605633886896595797565264 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2084 10 24120269356222765461923899555654571193308134570742235690408724193575651101274237571752957 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2094 25 3871514045853783290693792935763656344813893935916469819837257990311478908534891857453409443408578345365551315601790890663987237449494976824277646967628278095481856633919921850986707516488928945209713377564017626751570378132114531532297174397898769746429010801795624600900172015386463833816676568890243339380309891 (by decide) (by decide +kernel))
          (checked 12985 2119 17 98749889994436683299874721274588680582372767658019816837888332303768324618530929988851769203632133821001682556326059577589111843412211172807938412562404864432216845079606855466474819461066324788567717193376344597982325466527792424302893807527973738983119207259487999 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2136 12 17235608327677289973131008663226726993624055816758861911780053559627686195564481877323458851223409943095721912105743297240391788208016 (by decide) (by decide +kernel))
         (checked 12985 2148 18 662320729748751718307468096765134257289417236030311539207630683474180255184660599166812693977786739224778521443458975356223870578341975540135920216475768213593349987979117213399418284861068671629663235315909309636175995763218872922000801655373653 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2166 4 80466665926279272141199086387701568147792207747 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2170 10 296801264246270455119157510232515230846192096895431963247882006245189254808656119778985282023480928249027 (by decide) (by decide +kernel))
          (checked 12985 2180 5 4987935689379905817772143007236333702944190364585967955328377128 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2185 12 681881175217639768584500913584123344111989479247690098881694425118844179633416639383042444855976986192940562923965926270687546976647865382103229426318681361620989 (by decide) (by decide +kernel))
         (checked 12985 2197 3 2615955551697116596573698869266942 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2200 3 3812858959655282252097956986698 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2203 5 213425698821137015018644296578816404136159819286463833552382 (by decide) (by decide +kernel))
          (checked 12985 2208 2 1166573093057757013 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2210 34 2988131205466516049438609318516139413883083534577971191647509221981988730104113959704558491445021428025000904365906783031113341600042270815767714984865690966999707978288203593286777066230856752905342300795922595099068593484794245133790826728895659936725337404209404884595095382515215000351364181729954562500908753199732315913207783447253289294017550647105508638947010446992808824252067106635958275285251 (by decide) (by decide +kernel))
         (checked 12985 2244 1 794681 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2245 6 201345323431493629849583545422174663890826036323796723441917 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2251 5 81919585533884573414906399559911641902799469709726408720289936 (by decide) (by decide +kernel))
          (checked 12985 2256 5 21423020660437909996197654283014928480232522099493741610350756675866361680 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 2261 2 626162269993083089040 (by decide) (by decide +kernel))
         (checked 12985 2263 1 1134720 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2264 24 7293414707324721084426561016512112229250064853819054869142629060709518350251488482409668839047137500945423938832643526512226160274724129954321080589379024558756106683991581256103749680023714987502991972724552668759138835677408929148496789079662577917277001973675279649803443558217278961060826604082060962482027429810075693989434063068985599 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2288 3 19493986212802169504801045 (by decide) (by decide +kernel))
          (checked 12985 2291 1 37008 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2292 14 1820873931046345356782589410222067823722752423829869644645272039604347492992455723124437131186263799792619798196942018498741372083464752764476029904905904903449597 (by decide) (by decide +kernel))
         (checked 12985 2306 7 424463378461287107724127374345183899854736830401500509055726245431149234735363716317361116442375233795 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2313 3 116739261803048194113975933 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2316 8 1054449831866499429309997611481557270336937525211956974806254664508946005595077082794958736 (by decide) (by decide +kernel))
          (checked 12985 2324 23 48977290605592909873871738119344750536052326855561165016384007404857841630243761450508962044005928467189394884719307696228940413044520284335789858130466976031162939461101048825647650120770539764547189115776031773287056830680513979934259973634085022969782409489805607306324246499943129544523124955155467660830590 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2347 5 3501038688957059440246432955966965096230457514 (by decide) (by decide +kernel))
         (checked 12985 2352 3 155894600740097787437851 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2355 4 135183736760536064206317553752623225126108588650186328115024007 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2359 1 69146235008 (by decide) (by decide +kernel))
          (checked 12985 2360 35 800963689112930163413242255512402029637129213607121732378657635049959950028712150425825518151962668536980987554207491039776214552360859479227420495602420906860633556564455921401414761273338766349410312477080667552013752498134503450012948580265879711939410426822664610103763677456276960079917714242281574868765456597995756154055243686112349050358734859703124883301630844984273779150409979161091126519693845225635779917550406764667204138324479907092237008576365039196071910075343847045631765846695933 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2395 22 2340467677909213953037980839387452178619355931620686689929085663297173993415963395543701899507180782768855299776178972761301444016972748081499237180660773866283481496372700603113478891294608211101741559447788517108894490168387734391451811341140182285549617060390918660775981571065642876233947827485546857143003496062973 (by decide) (by decide +kernel))
         (checked 12985 2417 18 430088196685793043975275356331477475402066234063698260068968966425756446024891852798445312235273429931632918899737525520292526326485725794694830975682924991372527838722370609089413865532804403231700789788831892526230378706731214909313376773118 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2435 1 854662722392192 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2436 17 7785638566571265966984150798735293146250801462846993590649122644033146643369379097435298907806072293566716160293756114732973905309072541318167468269837240025613085941566704455290068044188542467271793494843216 (by decide) (by decide +kernel))
          (checked 12985 2453 3 20100769373502974229229736 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 2456 21 26237748096309198437222616679296167627363411643940331392560252612341765961670221718564779001068441068958799950574215268769584001732116922022170615181030623777523551690293359543862602750325100161025853917256715348245019306392027729225426774845725072816398828796644435979673872 (by decide) (by decide +kernel))
         (checked 12985 2477 3 1267805493799592097729786974333 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2480 24 2221230830485869653481747215472310549497510969341807323012715974145019676950676824802400349393434603665512465944314506311096106648235295085544503232138493778651832061119420811467170732799419341188795467162129998778806369564932426969913529578384828825239064948076949114542494894213357299967502028959777989104469990465630610690067613555818716545636788859902 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2504 4 750289430450536172629655543427637538 (by decide) (by decide +kernel))
          (checked 12985 2508 17 237598831237377275610049879718348011616655723805751935460455314242045367525280267192243912816873178911018247248870256477762833852989655251955213318184586535973395347911532928608794108612972468598346006357 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2525 15 2659036283837392780529245927125169073813201739323383229271259482425729009122282659468614270570825284190620406391087538114203813764898094385839206342539433328614605436540522903091911328875286417198569697749374 (by decide) (by decide +kernel))
         (checked 12985 2540 12 29488130466333380691131676129713649824430124511126566095184956025393185255303925284802631885847886701533796841035778049196389540646481635309715358931065014747897342205 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2552 10 62700494538024358207010728936480251714668264667471475035977336394969917058337323716942285259175969270132999995670913622329 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2562 7 1507552353648082959184723282210423937545361520351116205863938980417493599080400232393795 (by decide) (by decide +kernel))
          (checked 12985 2569 17 86872536092093952696150416223692638614092888630598735493962232223311039919540561398804581386980589208004065612699553215080970922860401699332610279407856975146119898302956191796792844424891604511917448312059748862 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2586 28 6897658010528549437457767012415334282476605660092106659079154949345279264083243993086626408793914984900081003618728779970362407165356415348694242963856895412394438507748577214158181813685692575888997460107850691654308396999288719628486017511056737697587205741145288546752901215646806499374906306352678673723377314626880860997535581657208755571801987 (by decide) (by decide +kernel))
         (checked 12985 2614 2 471208244574250459766659 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2616 2 17800492753680 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2618 36 16138972781112257729034067273406798608646476020271730585123301292075348540680215018422610561059524453830145746805379988395216055366932879636725646331589393711077902981299052321477143903367920028255444807411334635759969301928312468138283576881789379102588417213608916804665777653395679494117715700831861713569372987428816604051463343411614694949683042715324297166039965570003077541450600910992957637156276240394983939310677918766452002005251 (by decide) (by decide +kernel))
          (checked 12985 2654 17 896904598560805391676418400839805658027649689351924654685098611656899500034365056940912398292450676664289427740922322885916951155703210967306680603797830168044730510156024679973761652881519663654336409583328835998329540712645259344264090563009847555 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2671 2 13335874543760 (by decide) (by decide +kernel))
         (checked 12985 2673 30 5368535961012548817358471826863237840531638421205696945183607543487014550681768014604895648630736907470526041655843552279605713153185047528008556185127408519731000448660607304888434730040256471506754859791143299464500227540725090028265142892986154411888980134044535072999647578240041248339183391349426146363947757393148700226392493462602278634248099305024854719801181080228426345640445 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2703 9 126531663119663536129372168594598013723620741443198987313997824596643016876390449378386466965156584333236988460848540897415 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2712 12 15128579489784732958350475709479313744068778334266261013553221442878521146859139451600280811093554957266774805718311043690947296086375157623615219682154099194162761591876292538486775806 (by decide) (by decide +kernel))
          (checked 12985 2724 2 1166573093229961213 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom2726 : Range 12985 2726 4088 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 2726 3 960666860472709845711848743171 (by decide) (by decide +kernel))
         (checked 12985 2729 2 52914053722271 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2731 9 4600156464656401939491582847041035238309726843578928258692261715825049837437075972596732048 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2740 14 211111476833568354605438500878925405255706867513139405213334159549706074596385350997670179343085439671277656198122445579271234868198072892770140302328280553866503494296913596588344069597706 (by decide) (by decide +kernel))
          (checked 12985 2754 2 1193594712929609411 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2756 16 19195691712882771820775203615013450748139663686075075326140569163398315949598761252973816339313359764295253431925755472279546125631312398735632991817284376548788056827113832438873989392 (by decide) (by decide +kernel))
         (checked 12985 2772 14 6136333008555884904770571283513351921473893490807884527691925524729657168509114410687488162709279540181737106266769529559235973650110423064499860662248788128408342011503041685761831941544336884081589695502293189003355237306628605 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2786 5 166702565202898113859654776790855158260863843442947 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2791 5 3382654846536866578072187765172348869373260898572087316624 (by decide) (by decide +kernel))
          (checked 12985 2796 5 38055402049617147375875753966557989293821009426496443498320 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2801 7 647877189650080855794937891024889652230756860771202254181632989212816 (by decide) (by decide +kernel))
         (checked 12985 2808 3 155894600772997823946581 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2811 22 4060304441231425461999568233072291726363415123301834383571539029661117588320653986661625137839969918104842027709075549889494104484037956457059344514632179007986567662764369502048522748385821103102892053861228203474330866097878765890339172899992569885713082025810522157106085194090269108708359089459335 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2833 3 44729052191343904893598797437 (by decide) (by decide +kernel))
          (checked 12985 2836 9 395185704973030460898416743759308559510052496104449925209320594033345575313013228644921516816 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2845 24 22224387311604101098398496641248589598701791104900234243927133960022712264127095296431605038345536015466558206464251463184579199018440489557992700125100756057959752895798299572260481573214220637980606359538576755908086360812760218384075252306244417771902 (by decide) (by decide +kernel))
         (checked 12985 2869 2 9292042299519485 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2871 10 7125904544500044438407849583636869153811738194208073040254042301558671743336099501227340632243228608814248071 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2881 4 19484368985926795633163638544919149002080446912948091543892112 (by decide) (by decide +kernel))
          (checked 12985 2885 13 25156711097820852205318050888512287238584780439140180664131015016399999916234494084823073456332295029759104270480125222645282611643196985677509406207839513587781554921278494853832701 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 2898 13 59084228550820845025422044072169316441989001154643990222499207611729466640995359561246583438193287529941295969782358769715872187685752091716675 (by decide) (by decide +kernel))
         (checked 12985 2911 1 1048720 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2912 11 902711725550097733859718287973119717459851239486467508693152725067061258140962978432180151078689779398140303561205758993921797719956735570289079897582020564373117 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2923 1 1085568 (by decide) (by decide +kernel))
          (checked 12985 2924 15 19748681467161485724110852863455855366759926560358947358497733516010047980285705066163425310840584779622614203641843611061956927433384835968226576751647143337645841591055967370457232046750391316928799003 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 2939 2 1876253217817104351141276798 (by decide) (by decide +kernel))
         (checked 12985 2941 3 52075088465739234429975408784 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2944 10 753095806830156566500323722640424226794132876936442141567456802446988411273775343631070477541273814189827340046649761052466522515184795513 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2954 2 620748087555 (by decide) (by decide +kernel))
          (checked 12985 2956 8 4613499637723387576334879925215729765316269550479536440785808340925353234427258953546 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 2964 1 52094943040 (by decide) (by decide +kernel))
         (checked 12985 2965 18 4447575595973702588011759274978681201639765264834220795711542368295256332161744205044558274338336894802312896814620466266639463389674516938133022050518857502367547234107200902705849893899283198863212975906079087524731588452989 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 2983 11 517180759985305539126991376771502813917929751080926327418572857745910110704108788672774026154100365079413876592125860772081712279670942 (by decide) (by decide +kernel))
         (merge
          (checked 12985 2994 2 18212811975747 (by decide) (by decide +kernel))
          (checked 12985 2996 21 5825950392960299104444774061528578007235490976943874264661546146724350226377292049688737251571147874829543454904928752160748353582723346822022099721074025686019718051855375304342801011602972000830285892972045804867838543058219428483935533409444170808767029520 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3017 4 2268981476656080651255452064699858878516218757674237 (by decide) (by decide +kernel))
         (checked 12985 3021 8 525297674109499464755454415954766070189177303442418146099508387045064199932787654608403426184702572366314646055919629719888998544 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3029 2 19343998587219962750054559 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3031 5 1801652406326035053306137979267630384261669008 (by decide) (by decide +kernel))
          (checked 12985 3036 5 17734986458338955381364740342287735192562497748816 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3041 3 20025211512198785748185232 (by decide) (by decide +kernel))
         (checked 12985 3044 10 2051938377678593301677368224824230755385162805674814517867571520072866461198252546676680630680266650325160064009398411434500477 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3054 20 31861662603544608178338477131049103865343924264703940642155928783801315191398970565419478846021251343477825279240408774581540380105095389570242113068196866864672253558406098664416652450206580856533916551561510298066635657418616308909800046102744281184489763487619 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3074 16 98513063088546948384344826118290239363693852052006400793825478826324590428653080299247347097154749152869384670743499967794554378577846916538131710264359619522767756505070224548099 (by decide) (by decide +kernel))
          (checked 12985 3090 21 230817020550725273351183221249301753518202002144642236767814357445667606362402973534209058431505860172919946566935297207173423571365132596757081008235815526302173888365116351262581685883190822386200137833385924395274860566429709412989236842717260867 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3111 7 1632057877756734052049680267884463480702480978227416394162451955424814013739143 (by decide) (by decide +kernel))
         (checked 12985 3118 7 21423580657373758715370260996448025795688070448888470640451714756572620483 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3125 1 9696456832 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3126 2 75567484537526456467267 (by decide) (by decide +kernel))
          (checked 12985 3128 6 92425442601978299058183996904168843118356734229 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 3134 1 8451 (by decide) (by decide +kernel))
         (checked 12985 3135 9 1585864351944364491414913003194255741922555896662583179837554054819756843635777564070212264071 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3144 2 1166573093104132093 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3146 4 3852174587670659788500972609795 (by decide) (by decide +kernel))
          (checked 12985 3150 11 15654893600337826148166994678589985715386025849374893997825517746164997125462761069905317864057355454731309566315425849155 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3161 2 2766155930463817183376 (by decide) (by decide +kernel))
         (checked 12985 3163 5 24065463165560304569434037726020241889140219901 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3168 1 794645 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3169 24 115866610770957067926695039321832746413723365924675074991841792848945948199710415742101869768172715316042539327990547571345309104518212992529842836362267409997419864563520437622634832789442180669551999707700317003747548607687506283616864269813993318539979076248617374505152261903341331069 (by decide) (by decide +kernel))
          (checked 12985 3193 11 4109289247367615495670982300281239795802275330826680384110892969464818604469765239040194981225565607908211330514020627405348861 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3204 2 2505196641676097460981852286 (by decide) (by decide +kernel))
         (checked 12985 3206 1 8451 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3207 16 19634095247618295024076879908544143082926348526788970617393071274647914417613768118021257676389723343953347603019758446256287801992351171767541175319991475362483255926220552921223 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3223 3 34078958597671343899032573 (by decide) (by decide +kernel))
          (checked 12985 3226 5 32065659497421836829932006689125454512186061023028376047179652368129619497126638387011 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3231 24 481466956607278159398012275930652355851059802046467672022998522839380920036445256119157295993610045612032053158353507337798501874527617911504374359827413396888907353844555343538505161566494878571040383497772601313249993822535032490759479493137546553931408533995523847990045279227581597986408638542850114355452362910789907137625595626382553223 (by decide) (by decide +kernel))
         (checked 12985 3255 3 18146004329100490632795222692514794481180241274851463 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3258 5 772236353859270628401669904876073397374667244249374531 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3263 8 315216049571155864263054161374268037413750583532224307324654576965251038066715775141755189428256194943088331783229617 (by decide) (by decide +kernel))
          (checked 12985 3271 5 192073772643808143141996375597860769936 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 3276 4 4322250768755958022982198603093304419088 (by decide) (by decide +kernel))
         (checked 12985 3280 1 794634 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3281 3 20025195312101256515825808 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3284 22 35712612148959987154941569181544929468864551123840732914296285333461783770561129465790779220905041983897863909235137695174740322543274487754023438458380738415539490257846274456402159949247741704518557866028820804120205666817645321178417198747545268987163633399231827748357757688257987780339830355835065291826536445 (by decide) (by decide +kernel))
          (checked 12985 3306 2 3098749014259224084895872310068771379676451392069571 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3308 10 222470214404655155534046331788038672448593647709545458399307601350623865417009632841063593851281755796676885 (by decide) (by decide +kernel))
         (checked 12985 3318 7 1507511860651974522407198781486982776995209131187457436817544054938672068449545780625219 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3325 29 16611257473374957782093938006258578080463092579673509315223172710982010945510243827678038784082772955915187716018029533807223304656271281123264745628187622923115366687909984422993217457669483920941992830269251418368686566486450078692900436355275415347493906958290510655758024144884060091740418203082509317706538888344713745251422849995955764396425548813848591224936983686719645676928448789758 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3354 7 55617345284976381497860325059028169988176570811342194205231044152470593715129555664726754902492608567041859 (by decide) (by decide +kernel))
          (checked 12985 3361 7 36700472107891446269105990331133441890922713428702386650188085002472008854296233436433742392830082400923792 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3368 4 750612695608021001328819588144308501 (by decide) (by decide +kernel))
         (checked 12985 3372 24 11432030311731617383116092931685604612130924903687065669344230797787096845011643951938546201206928152188564251621851101090608472956516225493957400800598491741262890676030784515410378680845575243068524971456003206802095957845245433345507860376260094374366462457491287931748749368567418168860140741956477 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3396 2 38226267113187107970960 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3398 15 1177608627144365093512725779383573419781906404766604805401684601007013542294114805354845027806783155553866059400819628715774544526638078989678718148800412149145594776067258748353984742492249570915408811335950730029381008515633783043 (by decide) (by decide +kernel))
          (checked 12985 3413 15 33561746159587920107912779327847033127904597484148195525483814520066088696989806545317575161511732165412277761541416928588239163584627841615110374316164698260778330144862530449578 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3428 11 2151360436605643745226226343833520065627578060338931837566997950342445686804241412138370969508184119132639021748328729735087106998421749128015662293269 (by decide) (by decide +kernel))
         (checked 12985 3439 2 57277144860404087799933 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3441 3 682420038386460475011216 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3444 5 2677948365679263915455983365526577189411412148834954255884028218367860635 (by decide) (by decide +kernel))
          (checked 12985 3449 17 148280358230664288322476719662050191649822052057218786668930520772951238296756621033413352957841639156183736465880771604793775559638057291208019223518751054832223988425922548620844818221218046647099583168054046879 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 3466 4 10759737647113481140984922790077408451 (by decide) (by decide +kernel))
         (checked 12985 3470 10 378030196511444488812822341053917055133668823683622988312270119120219735741928313186498088502945596549865362012532830271582336141695034493509891 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3480 12 292903010755657529003527887180510446759090478000274579104196870409056958883093719743947352784784273444265695029648847451577896661445374674447288853910769824427999061782062811848701 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3492 2 38226267120202497039230 (by decide) (by decide +kernel))
          (checked 12985 3494 1 8451 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3495 4 15737459719773660636502673549531182856805264594559111 (by decide) (by decide +kernel))
         (checked 12985 3499 2 873979873830576765 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3501 10 1404487977478781192303944577683846680505856405217903613808559048472734751542567265366219062124583071888 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3511 9 6391319675514949773377400341053047765737386038594775827568111935761414012938306312359608922863334996215497266794061953148747461429093757435832145222787449196688 (by decide) (by decide +kernel))
          (checked 12985 3520 1 797184 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3521 7 129045034056895350894011476644942020651717438011906390091098173520961590673121226896 (by decide) (by decide +kernel))
         (checked 12985 3528 4 49180967643958075360663725829499011063637 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3532 2 113784130839169445085066 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3534 14 4000875199821066294461692026187013830838359701956617432982653836640412696011016839071010683942362619051411827110236372838925722860866418406556280122769783581850310434367171 (by decide) (by decide +kernel))
          (checked 12985 3548 5 81722808359470592890628863166917546993408071978557947421643783282965 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3553 7 37383955692835610329205717975556414950763888853308480616908336017208861676800033115244471542427773 (by decide) (by decide +kernel))
         (checked 12985 3560 14 539440800750838675512908988475992712959862464727891946559370999240005736758341553430681306301853780141830930935469017184571725207320604870288862799012943455280152558127102744440687985853464387156451618 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3574 20 6765970914679213571422476931694375514675104155349924644795618050061038677324582317894118342560509037250684612851083051066849572399077586892984432151776014397563597813888259211632607212857634682933195419478736185229289966508080706364611 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3594 2 83991755841348290452759848370051 (by decide) (by decide +kernel))
          (checked 12985 3596 10 25911802339443965177842990989098347574959310121831631945216769654997986544399107066023752070078736 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 3606 12 3714910606376997112533390653888711687809447273261647150194338208706161183781384436266815815485090583948097701196376566215404756961721083765507 (by decide) (by decide +kernel))
         (checked 12985 3618 18 99626638744898756248374292536443293311372436230747795157851341645046527205148802144919102602633787386654665189040287261575033504540164342504870336703232464172674794835427820316759509429719301572549157668983556871040067 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3636 12 48032322104015661532406682159711484710162079022469528762516892121700701826677802526181407712458826161305549612292692078107908047858150349213262611127164533122093785152119349136 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3648 2 1410300332660428871558741056442323817873365 (by decide) (by decide +kernel))
          (checked 12985 3650 4 125916249111575166117991124596957443 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3654 7 1507512094086180001097867689439077912679733557960245182878949479886952779656949388074883 (by decide) (by decide +kernel))
         (checked 12985 3661 2 141785313424 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3663 27 23794214376137851394404208649786083291493502567967963265859070038330171054164234445925358202527407951926182003238937430350146501665693260679593948212943529785269953333261200639075474931720195463998446655587771949799538613474596607675471321593094213184083483212595365374533586704919642526728349726539769652422916672499570932561065945291585177559322759 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3690 1 9923 (by decide) (by decide +kernel))
          (checked 12985 3691 5 32668026588246555037392133444348956151952 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3696 18 510238718766709057310229139393030243843812737335114236590843361212412099632575218720149711419283484885315246001469177732223950272414190704512020607606567069773080735196908423467198625019813981345367043582938668880 (by decide) (by decide +kernel))
         (checked 12985 3714 6 3675704080749365338247226538870092615963055039926733792649509497026640504101809219 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3720 1 794624 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3721 6 6583318723344180441012673006619970407751410347762768745264590992 (by decide) (by decide +kernel))
          (checked 12985 3727 7 2012847895863791867528805374904346492807279922666266533255386476120756004734635685724285 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3734 22 3233846618465302245224969805262112768858122035100386668628521924383492768909291953475249381329398412270374911243142518565945067249553110541731094225144063395064640971968725972416958832565681807797086065193509231339883924478453720255020275855883324510556994774360723777142332369759641859 (by decide) (by decide +kernel))
         (checked 12985 3756 17 35904468882452584568326530369910034729201243931565668804639326722477500178936238640856820259339127896925991245991339949895429504945540128881272485464477089625068833068612313950711605536155118494281324930709608029842636428795728 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3773 12 18482264502491119537337212206164858377873030560022903682010808932747442863323139935352023783871894073747443778906365596999205705039030521983869 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3785 5 88474034834310916629919408331172982774600199521161969672957 (by decide) (by decide +kernel))
          (checked 12985 3790 32 41005931825724205493680602665755367365185070813207246289944328694514479741891444900684130385375724384185502930275807846278659226756946488730735262199390818709154984492215024120398837802227268210328113518778830710830444261480727910050950197982113296551798644927539306685880293745779042488522272468431736945550456139476670911308317599330984042577514420273893022482026652055760647065931966663803047331454232674642741437635 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 3822 6 10105853395202647134405740200593041021501246731341975886225219 (by decide) (by decide +kernel))
         (checked 12985 3828 16 10803567386329830457248314353445117335470487862025599358554741728726725271903314230081937768674876627288016606494893552110344712976391678642639798559811193669905310914162094698417516935188431415959445 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3844 8 1177918059369781732305242069677647956510200863965613960039447848514584000324333598899206889469 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3852 15 73542545678210687621567426601663149536526109689097787288032691538990823856839314347950727775806769498264605580918343345280194170827853251039067347131946131539100855166040430800363381651558909 (by decide) (by decide +kernel))
          (checked 12985 3867 14 22343416726361237819558437773115107502009241329974375637503116338162234115945785422263396698333831201649786847321311860005226680418245257987907006151808360877849874567 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3881 2 8655921800962912400 (by decide) (by decide +kernel))
         (checked 12985 3883 7 937305342320265077445470203325715896093719126304117852616947671313570869570557 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3890 1 8451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3891 1 36999 (by decide) (by decide +kernel))
          (checked 12985 3892 2 13651673759884042 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 3894 18 57231896981990169721286253454683452278056482573355631875222484287384999566508465547134003358621474840303302121266876705974323027552885070248795581713207135436266291093304719255753798224113289330499 (by decide) (by decide +kernel))
         (checked 12985 3912 2 1166573093069692763 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3914 1 8451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3915 10 73933479935697723616204206017340388563937743006187249383861507613453182106070309131850029871244732581465489267538243384231512386785257633124487 (by decide) (by decide +kernel))
          (checked 12985 3925 1 1060992 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 3926 16 4388534424625973634048007842382958063953116832529658531188180178079311655629198605826991989043201027568727965759667801371690612888996913923134949983150749242034306938984457679349343908841904268844720064924376048218280304899 (by decide) (by decide +kernel))
         (checked 12985 3942 7 7290068882321597477524052064451197595845822630702244932358191781380055818428202319936172781502949965489328037827 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 3949 36 8226118233627898117106596751283865482240003477236230923788544800631246077212573267530438499599850951101747737219830831918560350459867557737409118407390031593486950992181940471149256971243750726083139218599509629615252861846174504924703422400261924245635681053714033245599437694968402702266802954063787476740096175077836115131964741942740062458495643422541972451946854915563611947491409093554415577996979193272250896610152231171214282874588687535374266902428543743551962852892669 (by decide) (by decide +kernel))
         (merge
          (checked 12985 3985 3 1465681532009036136150840549319293 (by decide) (by decide +kernel))
          (checked 12985 3988 13 134476206042431761583917323153082365621947474258543095451573121438316183390609503123928540015755449300735275699183115835328315533845 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4001 14 1343486857972496855649852146688889671248308829772649131989319502336955119382433083325336460735456552217298963620784224470928216910885092257396211991212086319657796781748368 (by decide) (by decide +kernel))
         (checked 12985 4015 3 34078958597626273585971325 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4018 8 12949429420566004877079261320935677195484424777171118662412702902392907840789471394001257399132035 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4026 6 22226654373668177962670899786722534806942526657099447993694930989345738782392131 (by decide) (by decide +kernel))
          (checked 12985 4032 1 794624 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4033 11 66569534319370079267357957121579235448276541793873218999032103191014005080815165670080581553822832647877384162330149835460664729402609251642805660001883964651381727229 (by decide) (by decide +kernel))
         (checked 12985 4044 17 9412142875679209119970497410347473818811051124988369978628528268886077150110274022259917921445088710893275547771719265745114016497050280129078321168329762059435080094770804207879261774904170121696578561557931602039051675009993089791 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4061 2 9031935098630288 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4063 8 29163547430408588112405073989371317378480187598244991966368514991785525373 (by decide) (by decide +kernel))
          (checked 12985 4071 17 1446071647731026622032081767368327096392577280797849870633314075728021165547706063988207117306153577247312307272891039902995104812760080983572309848006306649936672082400031562578645736571546691083525089551556481699104026759 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom4088 : Range 12985 4088 5263 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4088 6 198482126682342700938086693267012291015455173523079438613 (by decide) (by decide +kernel))
         (checked 12985 4094 3 960660884022524181252079100163 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4097 8 828762996510598509837967993028271687299045372371647304258238396198298281170277236027536624123390461 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4105 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 4106 7 4989543035122101187640371629131745537773973190829531216616890627 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4113 1 1847424 (by decide) (by decide +kernel))
         (checked 12985 4114 2 199036014406216459459 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4116 10 35543073126063328135822173584281926256066213052402234217712315017569120001495434016254308119169255918396957494828425104 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4126 17 11653281522720626325879947483912686752888856166127335230571405746434989685370107494777571244418715654582077419189989843360296882225521630739627469691691210932140206947055921034083057085934440923269643688163313809894530883 (by decide) (by decide +kernel))
          (checked 12985 4143 1 86151 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4144 21 711161358903348374007863112091745227356668344335061342905046346444591946000426029467947710316124485461150302554521044712880485860949582390689503454464407907907768772092945021921093284994055296364605731795733723129173481694865640655941509716574987923237386 (by decide) (by decide +kernel))
         (checked 12985 4165 6 2621756147821230497140797999885279163874102601350801686575258284885511192644715327486 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4171 9 4600156464656401939491676759277126003134458437711785771116711795158447327263700860061913232 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4180 4 1555220698130600577875721614148695310368823202455434 (by decide) (by decide +kernel))
          (checked 12985 4184 23 705245287870600923568383356070046524385585487884792597471094497901299031923528219219376630566925293408166523819992558242237115817383138660131224483655463219244309127396573646273085984263266690731015589806722265187904511833655420730526340649828397289201602726526473308123216884402042517721006365972025601021 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4207 7 30713621457152059620664579551999876218699357353965082844186817979616983755159257213 (by decide) (by decide +kernel))
         (checked 12985 4214 2 3458913067175518467 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4216 1 794634 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4217 14 732422243514049390427941034094185715966537462952939605826573565147042233636282984162676558128490315662536465683619775034151638090225280918503933 (by decide) (by decide +kernel))
          (checked 12985 4231 1 1048720 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4232 5 19027847762926746503474117132404428008189267933927639359801 (by decide) (by decide +kernel))
         (checked 12985 4237 1 1060992 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4238 2 3919280611587 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4240 1 52077137917 (by decide) (by decide +kernel))
          (checked 12985 4241 4 1056576835297081753360390538614749615370384 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4245 4 8058661492738019520091739761502072979 (by decide) (by decide +kernel))
         (checked 12985 4249 6 34905892562579154320208299164309341629130193602785702380231056499327692678147265904829662585983 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4255 12 1481261167769418026642981680471393498978239349308344522227934745494911531254020698735208929872340880707466560570792791664243197 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4267 1 1085568 (by decide) (by decide +kernel))
          (checked 12985 4268 11 22341004015375549665278453414411808798803603403314121024835261157983637045212586277853392684899014472661342318502249905098417210778882017288564420577580926009014346046918034832973635861 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4279 9 42748807797068532723753339852167651902780194832078449068883058689051069315009458963947272109083221011503185169524347057706880864381 (by decide) (by decide +kernel))
         (checked 12985 4288 2 208826802954 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4290 17 280645643147019688570140778557451139956115641101983807994295040573328992354025506422006933861601960786340363747072489946878587544286597454347834010705524312592020401534497778764452887800899 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4307 3 90259221290317506748024833957164133240434558 (by decide) (by decide +kernel))
          (checked 12985 4310 10 72806406369920397661683081907408881946997306967835848280067622791692829619665979766737453003657940527108858115 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4320 1 52076486653 (by decide) (by decide +kernel))
         (checked 12985 4321 14 4383477311098856667373509699436059527307509197376051234884233915901069122871681821891038755788089121548969972117147717164518144552081146396826542210773042547495631504249103538470269072 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4335 8 18935180300541838088088954757993367205122345704455235781659121122575098558185381455080237648140952145361887367 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4343 2 28631428213367927645822 (by decide) (by decide +kernel))
          (checked 12985 4345 1 1060992 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4346 5 2788617683208323527145427557252542200553731 (by decide) (by decide +kernel))
         (checked 12985 4351 7 218233406158753324047668163844648832001597411250978550008819586666640 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4358 27 1710380722660873369747201081539503523581352246561324499498865148382814220305373941057000396366892125023122765947164008055916292508187341629491203609971488780851393594196470929251982982822101843547773416461521096955545653689459541141612009571841214316543029057454443249238778232149935763890352029035031686180686201947749780550553595966427847327506704709881511220879619 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4385 1 6303872 (by decide) (by decide +kernel))
          (checked 12985 4386 2 18212823772227 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4388 4 14855960789832864121242788117 (by decide) (by decide +kernel))
         (checked 12985 4392 12 6890582393152606035395082504130661099578731307707058700674553977996169487314585638195892244166210418248161182971974313727526533297283319071101 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4404 12 1988305805168765923878764736220248903247633750805289686632796489045747231784176107491176313124777576055333413391315268830798684437673051582455256619516677682096760186235984027937746722813 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4416 2 1166573093079236432 (by decide) (by decide +kernel))
          (checked 12985 4418 6 59749982813406303220071958372419079470977709178341271638830678495469827 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4424 14 738200747740908734235159525551835332047896184936087241365357739745345045503268854851004648342189165604802686198446916603702141786267789411131227968330237 (by decide) (by decide +kernel))
         (checked 12985 4438 8 2895593003078888241733139582400178408845188630587669774597727999769680094415422722489670756581156620841669527826605251 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4446 7 21423026662223857695050436605623188525633266064791617848599034660098419331 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4453 12 262899316893873243995680253160031010206789945770205481805308867802694367772083029181002031723664865163164389492673361786190176253 (by decide) (by decide +kernel))
          (checked 12985 4465 4 1056249954926897506103260386121807541907581 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4469 15 4399008487659084536824687588517090877712239558519193100632410119744466882782948954105148156016611523860923788511317982159408653486781952480606588091494275507591067932022448148866412703 (by decide) (by decide +kernel))
         (checked 12985 4484 8 8367604060615798349355817517592653890255339062173847278305157347674950101377307 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4492 2 894707757462803460221 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4494 7 1404059231915022479663020326158951131967299120133275307404008472395391486132035 (by decide) (by decide +kernel))
          (checked 12985 4501 5 327512121416739824111730149225374662593067606978204292624528 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4506 7 1507619197584130679179189721348298969848275587462494888005903057439450726058056722702147 (by decide) (by decide +kernel))
         (checked 12985 4513 5 99520554893248295563189188673238540652622297253373 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4518 19 165583627953864709228222764941823016636739721114022171775301080440177093107939382550411795039375807271914669061115137848133136003460630796195010848882203481898302293918568168124132296295981168511707760144187446365547022182265699609385448705335235 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4537 21 137357539779088694947687487098032070831977777914420443385218736420558610478017493933856805759490132177895391074104544900652406117616603860299484361229762194723369795845998435803429293944459900769710342219399594444526662531925394222944963383292698418843285310562160680291084332998366664335357 (by decide) (by decide +kernel))
          (checked 12985 4558 7 46006917998467342787826483722893986092427078320473003778888497040374699546072538947 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4565 3 5445182552707015006520350613083080630269 (by decide) (by decide +kernel))
         (checked 12985 4568 13 20327757329757072435663305285447497770035667333086751709658118904408745152291225179006540915409736174339694172630866087536756382821321471993617039839994133 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4581 14 548136021770760790745736043520879618945695446481451772345060398102114071438362777807355302595102330532067264259914973094996929635488714461701376230253668438370784589266646533460476047504 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4595 5 96511725140712772316253352038930474562466579449129469 (by decide) (by decide +kernel))
          (checked 12985 4600 1 52076486653 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4601 2 12114686299381969040 (by decide) (by decide +kernel))
         (checked 12985 4603 23 1198304356128487008850276084050489557339523125250860190841875402786660368798557322976534490868027274137058360946907256723460601248730479117120356294590741808006924470266508498934047610787258986755254550336568635155260004121209194095347075350884543813784280452943935593790445837945414837714163951606325932101508768121218685 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4626 4 1227823881931751579484081017601112694859459 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4630 1 1056771 (by decide) (by decide +kernel))
          (checked 12985 4631 3 50811424421199952125290683664696117747287059243169942573200 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4634 3 14658535739392958666121475 (by decide) (by decide +kernel))
         (checked 12985 4637 2 7328325041693318103894854336348591828512936 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4639 24 42651812108538018934904113559761401571152634440854437031886186679443235434616976261070413984572881504160868761099146191879107645299775022998184624416459201109380698217350258882834343348217102129380461921675147985467183102929190642982632067068818974154285598134101337147877237554583428939901 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4663 2 873979877051604989 (by decide) (by decide +kernel))
          (checked 12985 4665 5 1664988755438626744797270035080853582888974257434250442536923294 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4670 14 68180099519216497781176035679867496220674685793205141869086435833152546210582449490627477107988648844117602596664785594051323484645812008304344807494896501207707902288131 (by decide) (by decide +kernel))
         (checked 12985 4684 8 17973603217506911957266997974382082725330303121731560815416177652305542694577270256575242 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4692 8 16089628771839723408487838826374333455836896226587605278988204190837650730661654047387 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4700 4 57285116183282940649381251557386140806141 (by decide) (by decide +kernel))
          (checked 12985 4704 1 52162772800 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4705 6 77333967155988082404489319551425894713976969103565512708726781 (by decide) (by decide +kernel))
         (checked 12985 4711 14 1128417211327057928771431819728260277715267407050303101519427286500709783256486771876291024797638456926642410415167419268795057145623597200 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4725 3 3615597884994169352362 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4728 7 174654885629105672031385184906149183841612891629680449626231719886642452789776360213 (by decide) (by decide +kernel))
          (checked 12985 4735 6 2742147075762852252724311559005674099423486238935607226106077117745742233725 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4741 12 2913024442144979246321986512632868997208054530359796167386940483628297965378806852313866965233054135852174604964320688788877447632124846967913868509550564135050349967642118338286043134478713212786228216305142103384369214554232215675244376661541017041077547152 (by decide) (by decide +kernel))
         (checked 12985 4753 5 9073036800248008882409728908173263286513731585337726 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4758 7 27810665493864338983330742375563206707476287594304415912072865755132767611049108948381135601938413247414083 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4765 3 91880864716129608739985277 (by decide) (by decide +kernel))
          (checked 12985 4768 6 10546926836282294139396950958898955384026949443396245 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4774 31 1318611239802589043437959319893903326835197237260204289863605269519330224467845832571882010342737090700375245508987425307500135980150608838026429990882482675597362653601253910278500699704498446487808075782492019461709101658329797545073061200961657324041402695081069314135215475610336679776585999606384440896515189421133161180917934723 (by decide) (by decide +kernel))
         (checked 12985 4805 2 1077290122062278964067837 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4807 11 1211250627457755455724676427173756499167146434896750186181755892163058465052921134938841456656381904763588053000213929722794679656841346977943249066 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4818 9 77530007381016142588654331714308402396477535691023403631929546881712026689932692730081872467007397126911306819 (by decide) (by decide +kernel))
          (checked 12985 4827 13 118629668040902747959405829494777545382085197150112770232080092661015099856571164866587042551074199824372734030803852454344371709440036123341787271 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 4840 4 1442967626812586341713948319802653692419453 (by decide) (by decide +kernel))
         (checked 12985 4844 40 1178240518178693197101045448228083529809184880585578627281355589480488536594118255095969005775902510181187987004328008109233154838878531329446807929454841513401337810110165195546757634863589018132707484325160838804293751229381398025433053580943583716994666415904635244409108162591738648032691411316811158117467855989178385737036155021139804373415693415407993478756090388518081735348039037585278327508354598011519748828111821723881745176067547081420131679974477293840033716206488569384882533098716720343677222447547951613 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4884 2 2505196641534972944786035966 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4886 4 8272482042734842859314619735451102093571 (by decide) (by decide +kernel))
          (checked 12985 4890 18 16950565340035677596963206339525256631476380525567905262324539091233214750786140914504869940052990331809591113653946077763380097075776365098395482418322527442483028941523245087632968906647078925543637655120690238953213926787090998309958400064221268169629507 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4908 10 505097448326546427676227786307117994425280465949702956824686079929603545174463988950591650036799476899733 (by decide) (by decide +kernel))
         (checked 12985 4918 3 5355765729827227508501949989044787947517910985606181701215500753246371651 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4921 2 141785313424 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4923 9 22250243052538856395004732767896952392503553546877050799705279148164355519082359336838787793278832685477946897764487 (by decide) (by decide +kernel))
          (checked 12985 4932 12 61180132810887400070368496108820788995289016743806969391300196959586798332221715871736356489172258319462377568818640868613443756015345529 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 4944 1 52078585213 (by decide) (by decide +kernel))
         (checked 12985 4945 6 3879783011587632872852952462606700739850377769556939517 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4951 3 34078958597638353130082448 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4954 20 3420554254887767674784137400515345729642218459231968940051610411909887676638469203773941300821508856599176802060261175929858537449363056379291422176550843842584912102802797898638001184138652888068768836252116455482135370657785791690048748559387136881564658554906345688225016180448807587881754342964527643304500892878881892456645167935075605733614025882162997497438083 (by decide) (by decide +kernel))
          (checked 12985 4974 1 3153923 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 4975 12 6246639329057594761533269630136836925380036509543602347248357143631150693001187744270027076140836798826026086498194609691355359113334459652382973 (by decide) (by decide +kernel))
         (checked 12985 4987 7 30713621458418319370924448847190426395622561125636828120646338959718956155936099197 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 4994 2 40680845110157571 (by decide) (by decide +kernel))
         (merge
          (checked 12985 4996 13 3892820159239162188896552152927896620278886984743524425954786673016978049049358777729798257989567136406370970913337448102909080343262340146708916296437392727547312494409563652226405086916586979784341045649232 (by decide) (by decide +kernel))
          (checked 12985 5009 7 104664407748905029810685110677901014660021661662417347782896221434852269694620990420175594303533215 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5016 7 4376103457709294212913007927057459486107190407597022772853269361216493275715269148639895465575899024 (by decide) (by decide +kernel))
         (checked 12985 5023 4 46028873554395538795784859039652004926794514557 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5027 13 446301972433491422657520039515590959121205211334561599277935124145974226062677455688947015233161239038148393775692679242165087535860890716252034670343039380337496232 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5040 1 52077756224 (by decide) (by decide +kernel))
          (checked 12985 5041 4 3752556815085829732825051280 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5045 5 3264115755513994691256881163320799989461379311908265544073403617969617993061117 (by decide) (by decide +kernel))
         (checked 12985 5050 6 2000988152976938845074617064035540844759879723394757120591077057731 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5056 8 280108957212974840771982401195009891121934122318082911582961245327362984780316584613352545300925464845626587536166026859171438670914192 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5064 3 23558125996631916581349945551340060143746715262 (by decide) (by decide +kernel))
          (checked 12985 5067 4 28269553036454149278851006498171189012573163459662624686244847594528870535 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5071 12 16641967723748598385388021132915081196818863406787661617542401682232882812987163718437366518507088110504131339210896 (by decide) (by decide +kernel))
         (checked 12985 5083 5 156421674756448018631050925942999788808304937764287959958658840110798217213 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5088 5 17734986499278980643741979208194277431597479878485 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5093 3 83134413139123732579317332446292477 (by decide) (by decide +kernel))
          (checked 12985 5096 9 33618625327734689920027554375293542728342971834137524077555243823722084915147488355328088404852176799997628270535696329081042510096 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5105 1 12456 (by decide) (by decide +kernel))
         (checked 12985 5106 2 18212811975747 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5108 5 4125926458559491777206471084907757838613 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5113 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 5114 4 68778286816910808478777492052917570962618327299 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5118 6 29728334951479345903557442417715748564778347972889632675277758275 (by decide) (by decide +kernel))
         (checked 12985 5124 11 65342905732483497572076119556860483021761505266651317408828502164049382292427818909100587030347871888455591676188800017578584573695423986482755836866003794221767383913642654506238 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5135 1 233642 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5136 22 953109395428813170227032043771792853603296941118320409911023804217308161599107496525630925387184351500111484417279816368985841884175653078038698145511375819530502532089221125777577551135764555359901729241829545696488234569706393608387057352398229290552770488509009860394832 (by decide) (by decide +kernel))
          (checked 12985 5158 5 202362761444062959569195801628463243994718293211061691587 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5163 4 520179119889168683042334425902702782351651824988885127 (by decide) (by decide +kernel))
         (checked 12985 5167 6 3315051879749252447885265535042570953533552226211011386824625941888992010642578251316369469548273661 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5173 5 854875057088855102367773622295292609131256797625693010684925 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5178 8 3661348993996336970937181295984834833898804297746072297529271589724454666051 (by decide) (by decide +kernel))
          (checked 12985 5186 11 10160809044942810869214073599903743803748614332643032578963399393131952353931383828471927923761777371865945878426996156047291532175664502031980588132212995 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5197 11 17807726283428988161603632752793083395436116511799073570170093222831908036821377901651231861709383165390164385792451307921657214356841214 (by decide) (by decide +kernel))
         (checked 12985 5208 4 1611559207923401778908685643289168249399394133 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5212 3 1886069108063189343981998720164635 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5215 6 148652158489646062591895660124391819560286138863794012285 (by decide) (by decide +kernel))
          (checked 12985 5221 12 91563414572614461533946040479975137914316639209718247819563324739198020474760905973118220203037338793343037854821165001311355751615411540825975623185085379132542495502480 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5233 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 5234 4 251828932026354899122494571355054339 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5238 13 3872212313583719752919016557029487754937200959027638682524267983140687971546821458664498260294133231547982064186006360841230074990414740603393367875 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5251 11 26554692067261924900496670147313887632391423319834523972067121475852509993482006670079453565899804816 (by decide) (by decide +kernel))
          (checked 12985 5262 1 715120451 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom5263 : Range 12985 5263 6601 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5263 5 27031960926319026066579749436497893856523753281831037 (by decide) (by decide +kernel))
         (checked 12985 5268 13 43641214169984635789438338218498608954963226666845525722832903769016940132281924376995505372008066867765242341185868355322694281968704318634619135787699317733154709 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5281 6 4145592467345130350621925875129290644512093843656593615383911976395888834441654416 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5287 8 4961920472248124900716719559423341396776910404018756180025650013068484229456827119501018026626681231837030828158 (by decide) (by decide +kernel))
          (checked 12985 5295 26 1890680132255859625019467646776617553082902340474489868830776517838773008307954419643257379495268580532422583778713233715039767002657656724381806016355909824489453682625639940289311347077725878755563432940049121139300851880830172439495365809595329493482638129561081450467740370540317012119687 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5321 9 20902607612398004829251184384031485168029879693274470337278410175735041777053132520966718170369562127404365867867964715152 (by decide) (by decide +kernel))
         (checked 12985 5330 4 67955494427789240843643982851746867474473583771924046083 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5334 13 4978241426364156075550050594488095936504046260109987886556124340546730149884725419998517315643893643468575768717855015579541105210168635841707960687589647644385155 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5347 9 1205912429230888909689883401767185267518334715584381462562773693576068872243559964488196983649533 (by decide) (by decide +kernel))
          (checked 12985 5356 5 2494771553571626916918890294971123932324744039052597593381658512 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5361 7 3823223322487127096988956556702505585946946237435270546712003023757299632056316048 (by decide) (by decide +kernel))
         (checked 12985 5368 2 16544963820134257604818776745155468427210 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5370 13 155558713427263860837223541498189828006607687007950490416037221387874555114307799676986531780054580386883358747342303943741461851333416071517456202149863947303991741949941079493435331 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5383 40 1614503632133728839257013297846690346528683194533866969780334803414511386139109171865601455703539254761379321774510021960287170721635603790964175648992249211571020581990169952646187118162966673777986549493151950329491317431230520169798921384610325918809586995827364874326843766486578051540008871935501181945641771772705233460913274069161314714717322373411483408344976702435508829608029678316388300401679445040676819363834538917290505803945270811757602482086485145805826684273306977770988489718957693 (by decide) (by decide +kernel))
          (checked 12985 5423 17 3152712820216412485554985815994000619523228701307010847014431792094457535309788423474014443617779375883764090385455276454767023782490867436821022484553763323430836930143958016419093367093842446543297964186095793 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5440 15 377173566740636798094848374543474503165858239172890413421601877041611858101692964777153442569082571387900741350893880362169516843013668753419426469533298688461225774002184186631524599566532304077893496424588423561034 (by decide) (by decide +kernel))
         (checked 12985 5455 11 48189953607487482401501589398162142993307136763603101955153135307207552998672380984195042946571941747384537849818608784419725216625737853 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5466 1 6299651 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5467 7 218233406152344429924228418012458184759353074924641256174160606939517 (by decide) (by decide +kernel))
          (checked 12985 5474 23 9586637122186057563012991848258818002434103351126360580071110441878887622809102012762248672301215420773459931283927320181577467390110816400362717453397289986264513537586539211343472103534446216378301893721148321046336257074135347382721824756720491490227032552541043789880810363126829958855219967995598876248399711747449091 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5497 11 88160886229102903093560160241189668888072686888897605922297319135277559028657694754253800579495071225834135388730215684989 (by decide) (by decide +kernel))
         (checked 12985 5508 1 794645 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5509 6 14153346711083956023729006589026916762488474957589834643391397249125630 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5515 12 60383398797144661642190172837210185951642386856534717953229371231304632337165565809205309817564624155323303347873338588156467988243792483944456777545260299845485957609727 (by decide) (by decide +kernel))
          (checked 12985 5527 35 45086498988610038642809685289963817847254636936726206032539111622200189405323064854780202955943217983736625835764932836652236550162682122262595625492874384749483075663484380730652027371080361598700451333854012362665209879777225162093662893181082195144063355367265304597979016851231890151279861510269545091644062392924069058280650232804725647172516793051640105414568094375209582345141506174133938096349316238279500408585357174522365 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5562 30 1233090789485801577109330200000462761021528781701511022621271140870458993870592318227751328261696835348080791988430467101551672254868671957281481079163983372238390933879334789195675599225209955515669423694327531257696274531957925106333463725625099822273055844828885915037285959256343010115199543161915046123949877632287054800297307762961778274481856531129252714943845961784562300537386701453161662433898023626435 (by decide) (by decide +kernel))
         (checked 12985 5592 7 89845004367575398304354794352111505415783158644635109281686931220682056679228722145451131564076158 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5599 11 1130874507619541283124001424660023598023257672901446853171468463645841382183763915497857633801196074948377752467385506181709668682314039421 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5610 6 2504043802279601335992016101577955333482234007047799477505349059049339880674605711299 (by decide) (by decide +kernel))
          (checked 12985 5616 7 212242585405973599163753664363651194178494531580030522596299281761824276304 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5623 13 197258249257322518928375036169756045435459709981151263715849963403380830654211011970514437749346335088075426806315947880707366489334254150270 (by decide) (by decide +kernel))
         (checked 12985 5636 2 30994632286480 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5638 7 119437359752019189897977239785343926068602656290902888974426024570309601613832127065014498892310088018579483935088451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5645 8 359766022212474119912219026186597337367025133063217504320820251249172930212434045 (by decide) (by decide +kernel))
          (checked 12985 5653 3 251459068581805017524308989 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5656 25 796436909498669737623879944729040028266388532000495375154673366698754861393020244930164183780613771693970891017117214255472299856995041650680051188731409262544903988107281685123726842835401543985984536541079828646237438589089829456467642080002698237446419960930657077172449403719825243636510566343808311691750517369568761148452225790166206852294570092281674 (by decide) (by decide +kernel))
         (checked 12985 5681 13 28333440515978673683877885088170048743591601354392320902541240104396473846047188437165754978307189477786260962506105337873235815084802056297618098935328766882953998017840851202192 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5694 1 8195 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5695 6 639146648818083845464164074795847189662306052090431804007184875645 (by decide) (by decide +kernel))
          (checked 12985 5701 7 223288473285645194221264270213895524750810145947958431399298374578320 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5708 8 43446863510024527799350432266723517225834072776069104072914855943987717323649073690712198791416716936984058929429 (by decide) (by decide +kernel))
         (checked 12985 5716 1 794640 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5717 19 2662619992854786764374348605210728515311162671315865869833942947096637602709650235797120393398554188275422059594296694296175284344669537060506960781303821531849808444790322112276977370932134512321026689728796955971065266990973141653142957400943681942975960026358735728971328272601805745846195988002976904676383506563440519293005996797 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5736 7 84919127530313717730457971515355528713977358951353967323461496744884133776 (by decide) (by decide +kernel))
          (checked 12985 5743 3 34078958597671343899033725 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5746 1 1056771 (by decide) (by decide +kernel))
         (checked 12985 5747 6 2742147149877291314517476062511730854527982168989422340296646879428334454909 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5753 8 25291854099361611203883040542672868231129376577216135778565540412631281756294787323923814949501 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5761 13 89776016095895362312709059393593817337499895746879635266389621837235720582377073379943261327481901712997461650991485466141988499600 (by decide) (by decide +kernel))
          (checked 12985 5774 4 77437466720901243610615362951985822754506187866457598032879875 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5778 13 46357634967642857829884424559823870677646292206340825458818065315568465543576407218672106177386128700460853866876094236721808615418947 (by decide) (by decide +kernel))
         (checked 12985 5791 1 1048720 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5792 9 6030121627698952996846131819155293647654448583377744288577956700449511741211525987094013 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5801 17 2936995079893065610723408656729497800600705107777565435266577115095335385188414365430005415119456993137289646389634610526908643825256705120538250049503712588460487425181579594353926829463042557344001046787793218331786180335596925903907074192 (by decide) (by decide +kernel))
          (checked 12985 5818 18 88029915163446770245479604233122691434284704822434891552442113645901857675788113277711983569426158351838332276629647597030606454352250162789189701152880847901926448163789546738421580359434005049449815052492356518860727662005188676748922167102660029407208767495704881119534456103371676974979 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5836 9 512979554247593421955276980698728817927153730704339476352979445892996656269257913239040104482618025609799125338358918570475402 (by decide) (by decide +kernel))
         (checked 12985 5845 8 11781225393329074419922112395035246572082977518586413425151140863521754179351031337086 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5853 3 2798022001409808355171401927237629 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5856 1 794640 (by decide) (by decide +kernel))
          (checked 12985 5857 1 1060992 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 5858 7 326994693454174126077425219513345586422273336487486251840003101696259 (by decide) (by decide +kernel))
         (checked 12985 5865 9 101509963073385368460330261662492395732253326256477758277135145685045778059273248818018402447507 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5874 6 7893552506846712029794928366868509616263442198584753543880305841882388794060224934228797123 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5880 1 1707087230140288 (by decide) (by decide +kernel))
          (checked 12985 5881 14 267546222625817554556285250128143485134904497628065099330568099775019848423712531581745241530170832807938313620126585050606487126324369025421233100696807824473178841518829529477264 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 5895 2 57259846809922150846599 (by decide) (by decide +kernel))
         (checked 12985 5897 11 2130627986999087660412844100199312345025262530329668434178493636164899572327778403653765754415534160351814956146167236981599503583021690832422662169023879342358878828157 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5908 8 5693722759626638826939777414736991760499365653176206925565320962369192501503715356822395688276641732787503065966849290 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5916 10 252548724163468769291842001035991785759703322927817828094809753832837417976467531851255823806832397001488 (by decide) (by decide +kernel))
          (checked 12985 5926 32 1341962501472465977894104307691681307041629758529895137920905343254499206778097390485982753205488418914582711062587175322483439254400212731380443295078868247733617811137855314817407051833387001021494183695199575491265562286899926556531585769225733826856227651663974028412680028894204179726240585325869403155090942714979009755939380908841006419307381920422030036193808180119130040472518476582957090164455972677343640518928067 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 5958 2 75810916626475447238467 (by decide) (by decide +kernel))
         (checked 12985 5960 3 19493986212799930282556413 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 5963 1 37032 (by decide) (by decide +kernel))
         (merge
          (checked 12985 5964 25 4464149607244179565393747382320248978070833718349947529903194592325365847803666904450514066532005396619917973550396311018956294410189445268373608578440892771989240608791099513775292205097456309549369669700658861094398874373513830828882894042034730755175068681615169175003731572232531601869820890825892197392592765 (by decide) (by decide +kernel))
          (checked 12985 5989 15 2765716695490211351963370656415076927714061032213769806439912878211788343943940744728694959962478418670249432344656311821423222139733375100703129098546756650245676678692598685331022483443123289831182461 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6004 2 10661367035064162998013 (by decide) (by decide +kernel))
         (checked 12985 6006 7 49398137412116098519421275855594305547350642428453562775629757633565457161145800296840396675 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6013 7 67484794327871181305870772373316817437129643265341735968735756780505536068541457168044070782 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6020 4 131137948172884207412427157951402591742 (by decide) (by decide +kernel))
          (checked 12985 6024 6 4656993320698398574725552092085702086013187557843132281 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6030 13 28278369080638278359104813350608622325498356419916677945765033213968389156638629345286960557394368039783571938040294136964303349422374711104382659 (by decide) (by decide +kernel))
         (checked 12985 6043 9 280769684204839090820388430916936138063931157941909613758201189808146951541512934237181 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6052 2 389246227052263670663413642 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6054 12 975688240793117782382070108488594359789116953822238629529133123750979049823432221199847339708673679042872442097110876040688697134379943340115702376549836244049774385894758131579283947331 (by decide) (by decide +kernel))
          (checked 12985 6066 2 18212823772227 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6068 11 281983114585274512661106634503336891753228010881457764395821905432805584190188458868989994868340255705086407467970213493488829072486215991254835677820100885 (by decide) (by decide +kernel))
         (checked 12985 6079 1 68727880701 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6080 6 26015449304655317143059488682615369642009175827711599171084584 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6086 7 12953594309415184343018470184438250591345981195973272600630373795010599326023954610206591105376515 (by decide) (by decide +kernel))
          (checked 12985 6093 3 1148174882593591799595040514685 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6096 2 38226267115075879575440 (by decide) (by decide +kernel))
         (checked 12985 6098 6 16818124837678931735480227645000510335677761729416439792991161773380321509116294209795 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6104 1 794880 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6105 5 61427242917343476902920066665183507952879890786856187370584701735966621013066653693 (by decide) (by decide +kernel))
          (checked 12985 6110 17 1707650365936682394564502777304126577880120045408359852356971706751686465318444778771085992102939782477140741745218651489988272242852525986184149020229593215019659522887450858567145796460399335315980016635267575175095861569584448897296669614339 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6127 6 23565954039878546846962470541642528506033956351253279238111766670255975098392720195709 (by decide) (by decide +kernel))
         (checked 12985 6133 5 9073871325472539869430870349485695255222399516286973 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6138 1 5513219 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6139 6 41842084770603739059040821394235303238832567954700744537864154140714878 (by decide) (by decide +kernel))
          (checked 12985 6145 2 9292042299515133 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6147 9 12849538982330089569604295809870516065063361131662481234380746259336469379958863376176026056510647079047 (by decide) (by decide +kernel))
         (checked 12985 6156 2 38226267113187010477968 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6158 6 1054449774779134817828124204363994600127617555894521170824740287070725446640091553095491843 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6164 11 32503843970046357085631171187343974448021515878403769187877591910167681155476287875217050710438269646489913139513 (by decide) (by decide +kernel))
          (checked 12985 6175 4 1404689744701838671261324220151855870648317 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6179 1 6328448 (by decide) (by decide +kernel))
         (checked 12985 6180 1 795392 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6181 11 3066784164532780332679638712826954019296845988931667310984288218247743258187489104472435874900484750685319389856199964031284424848 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6192 7 2741851918346611228124873510638434938183558387654880539774972013266331678585363639622624357625 (by decide) (by decide +kernel))
          (checked 12985 6199 23 3526051452725322746247650746634471787489476501346777562546672009036190550219135367503675154326524464929594941774850166563961170709316157338313636981271926360964982112977133053406287928188541687331794252607766092745907086450074378713258253928953289163098433147534982094849489926035197 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6222 1 17745234239363 (by decide) (by decide +kernel))
         (checked 12985 6223 11 351675200594985488677188377396884942094252282667785886815980230171614774612690816973183857992226214610635031541042536005757 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6234 13 106737158848960779267806732610584360352254542697723118067210256112511901248734099884766363115665809222261449328035591509966368775589463443332931 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6247 9 9883351817454102268546685113345605737759739354271298112674541659991909077475601473837563482425422367806724230761292668837776839934 (by decide) (by decide +kernel))
          (checked 12985 6256 15 1434775887473310526266018233002523001772697678136267392198869512001713302807044376706835676151187137674262429545251721908198760384282938917722400111410096269080482963208167772013515478218259581171900368 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6271 14 317621208278459553539721356439087060409558564386593145984311938768528612737197174081430333675493523366779391551303033401931688020108762344075843001688208 (by decide) (by decide +kernel))
         (checked 12985 6285 3 2441677991349908936303902770772240555084648061 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6288 8 80701601356134862885436215400922775544315538215528844639329458964362983449007991655049486381026114165801931335311474517 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6296 5 8870899108620034164827210745519249944620219244816 (by decide) (by decide +kernel))
          (checked 12985 6301 23 2118238538928757259680714637623890032480963753751594258482682560844369219744388001139000660593946221780652182292084433699941204727153915858030527579218151613443189354871561284856810243739060728497094236008284518383252407568733054794466071538613910548168462707026217844118879077762191838665864349161037508752 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6324 4 8979851432664738996068241429483908999573699335311741 (by decide) (by decide +kernel))
         (checked 12985 6328 3 4283274349341055699946358712853 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6331 12 1982535643950496894056153850261580986713117116067989405010004492222799632133171698609228937970905307995414176200946332436275074362410239420235275866256 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6343 3 2233398630652887589405044252669 (by decide) (by decide +kernel))
          (checked 12985 6346 5 6175621381272607339032000760981489831723628648998083 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6351 3 229773518584317375017095 (by decide) (by decide +kernel))
         (checked 12985 6354 9 10911378511898530398770110623990822338295660739648997470939800848640818270220123102277113694581509518461518265842099809430595 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6363 2 873698465104826503 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6365 2 9118659084038314 (by decide) (by decide +kernel))
          (checked 12985 6367 9 538070847828350476699664328444256112124772512306650965181656201293123678993796303528849624285309 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6376 1 794634 (by decide) (by decide +kernel))
         (checked 12985 6377 7 35457769519065134839786418654793997755393910291328060732944020433917 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6384 1 52081516352 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6385 9 20489186673452461364736037208020597930181128906785615842549874662846984776793643983882093516797788112637376359177865465463398531042648061 (by decide) (by decide +kernel))
          (checked 12985 6394 16 1534083252138162020036738589923934485933435844817288206301414602991317328853756838433013693369648896399746797717145904458436176814690958594334911900969320219964292262896559024070611907457037789762084071348499256191174319906236099 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6410 3 31478695986841052870278066977644803 (by decide) (by decide +kernel))
         (checked 12985 6413 2 784205120231624941565 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6415 15 1053595313967196281147840830929521371618263317607076662527239637708145514222607264562225739097057156504069216942165276367086199103373457608580474403570565751538063928047481490108692793220117037072509 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6430 18 1816862397474468541622536316808486807196381859922438388576515484931673047208960246491875166825794702468133180257440178213397913575226103296832316776342481055868884169152172476973265425221773581955098301829536022728382405182869607111835459 (by decide) (by decide +kernel))
          (checked 12985 6448 6 1484347992806384207300017307898217809186490931393298479141183184714 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6454 21 375457771560182471394458720650983528765239594905276458757508795977791568825638437335560717654712774658148732309324232601556363026223045126728962911181633743183031195900019395335687392630757211198741733778339955522872294771028372874264254066830380968170671318211 (by decide) (by decide +kernel))
         (checked 12985 6475 1 1085568 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6476 20 531400322659648572580866358753160040896097853371241453019420106327731423158303482783050687854618155640176544383462309906800121537061388853739127794187134869669404763237826405553760267111739691802459019107350937098060526145395221247383007842769051920 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6496 8 11152780602012179870575529254851510028737235844896576395156749480968195941008 (by decide) (by decide +kernel))
          (checked 12985 6504 8 143363371755851776777744950072753193981845525412572281230616858609742298013735916680691813160472274804733 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6512 4 11449467437705823977635427655963 (by decide) (by decide +kernel))
         (checked 12985 6516 13 1331805942187634667385577854919292226538263856773400773837469955384632175906264690755389396476941985651332636163574139649555848923703219249104574839161679609680 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6529 6 434623888456538259727997253180751166737752391185202455207643685380852560042 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6535 3 34078958597626273585963261 (by decide) (by decide +kernel))
          (checked 12985 6538 1 1056771 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6539 17 90626956911916942022145926063770865404733066824114991215433671696831727474777327981732856436348859047169740962350452990124626194339370930695288306769151823879541474546857036140790359537064575903570539323389 (by decide) (by decide +kernel))
         (checked 12985 6556 1 794634 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6557 1 110259089536 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6558 15 81311029319127373267238705466172607802075644038328291163243008141225478779179061351920993277121180443446617193407202839206281972810100256066575984113573699 (by decide) (by decide +kernel))
          (checked 12985 6573 2 1161932123469657725 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6575 5 27037289685511131956665016399661183657305571258781873 (by decide) (by decide +kernel))
         (checked 12985 6580 1 52079386432 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6581 14 1054218583995466479614265284653120532791078846689241959456099207832953013186383208045329719361694846524491872013090513414188813122756916031632 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6595 3 34078958597626260701061117 (by decide) (by decide +kernel))
          (checked 12985 6598 3 2493967844689952907660614342332224421283205063937019833769534211 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom6601 : Range 12985 6601 7805 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6601 25 15474165198472993411769942228360577368447796307883215844444444811226297650290275763021664216620834241789570909647388934521721788372153613094652883807778208868702625106991939188317211153571892401974727039766884092818191679940986956039043466985050563695617154855861663603000752415384069188419030339568870779246127922490725912365387960999617338814608 (by decide) (by decide +kernel))
         (checked 12985 6626 28 153389930085998509183293323105799711304899366439149023198516689440796344683657851903751717684569053997683627228132456713329148850114271478195592134571160899578944084655551494618186671131140048471791933946711268840164101783403206574011201761965001435553668777440184297893173751457792728394338227365306163953849611728776864003 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6654 2 1153062519085213379 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6656 14 1476401495482055639045604020749434677811606298272944026564961264637450577551197561119311630176562688756849958301585463980795067602824422645034251677606160 (by decide) (by decide +kernel))
          (checked 12985 6670 3 2062962173857984236951448703049181177027 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6673 6 4429700704632752028475707175315308664952047390488673421437044043773 (by decide) (by decide +kernel))
         (checked 12985 6679 11 148225982949870882772987827832904645252827439404136554839744167357078254674134766468363327982803117737573585644397901323189866302429616568016893 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6690 13 346718598532981933125506930394461118486668451434790763904082523099669920714986633928841380193886106617555653571492305780020882499 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6703 5 824951952977806054739503947996203267214027014269 (by decide) (by decide +kernel))
          (checked 12985 6708 2 17800492753685 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6710 4 251838677090343857077579548660605187 (by decide) (by decide +kernel))
         (checked 12985 6714 4 2455647763863107017997539010426042814979907 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6718 3 480337348531046110485055285763 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6721 2 141785313424 (by decide) (by decide +kernel))
          (checked 12985 6723 4 9065124254476942855535580159857052066287751 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6727 9 1204597665398393101100101246362851607722612005665455453848885095977492436476086144770170896580444542 (by decide) (by decide +kernel))
         (checked 12985 6736 20 283764612318623601446535547264232873163843491180749121576509673737031457904690851382220685543714392067894683743797882293328311587815487435492895209254733364296959990613988231055737309326805064127899641951038167206229912811792470631185488644199637873930386703970697863187419195170634 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6756 7 530294034073769524086663336639471505892811892539981233951649585260075322934788809352994704 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6763 10 466557947195210882843741486698343304264214702575580282062521144321621231373393032314101458387630800001391942180861 (by decide) (by decide +kernel))
          (checked 12985 6773 1 813703805 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 6774 6 46605095322040855708933939936290754425666759826875139 (by decide) (by decide +kernel))
         (checked 12985 6780 27 20970843595350254585976756257635009676837065339543074220721248989684130266597353838202376337249985138610187469558474619713107821869481322817718955961816984368403945753755267350449782610913996697525765183272386496927749209670382509339044246649723060633352363491426983938997743392109827017720522433041645120234500541094761831101598224069521814324733184107646731899700413794335513526201 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6807 7 106958545076610316780124670898111208979812112387888037232694009253040128134391779463 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6814 39 454196580315485320705660464627651713174576256223898368934109363627334335269224328705624176745396029887643729153614865560623754285535585493115256868561945276867669893004795813209545671371534040570642756118836691804034835637308396055968628753574122151492345696227430195014004313647971775198132381617132039124729488477105225881562865766904626026357322772144439100514165169479222362800569919918168626921304647478512623628509577821953610469988955690319713089670688898314280072742266019908545972993042960435446585986432534652421054371205971522089936495811 (by decide) (by decide +kernel))
          (checked 12985 6853 12 4007940191608396160999099629241242105602954033508582906416801061606988851800142021374460598684814637802658557421017110711933 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6865 13 605089151483065271805580721438115244219056211968269480847162049076109369578370428078567142599758519199951035196056277184107485404282207086097728171705598520250561807145897949300208361483826955834623 (by decide) (by decide +kernel))
         (checked 12985 6878 5 252689809163066355564484994007244862400327065859 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6883 5 346305477269856461459793895342193882748528778555352458160043881203313370237 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6888 13 1499474047324413509144909751994750546848697408208986820237124956335712703441915507480802970280043269632201114389289851046915588045447760264677902779595450499703625975885242197 (by decide) (by decide +kernel))
          (checked 12985 6901 7 959017104479716730934405852559054743585717483801399244182777143082344587997328 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 6908 6 45965320241052595867022612034950416084570118851574186196657837675549873535653221919403914539646454980674178453033585822993153516118293 (by decide) (by decide +kernel))
         (checked 12985 6914 5 264030735867729508595061042279208107556447493567443925213443 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6919 18 9869553325841042516275635336077324104899129221746232997670498532088875553347974931541008721203805541305889506124433317344603978621083888409262106392909372653600024613799308783458812886059674791265205055365957278664390426166251974115207677 (by decide) (by decide +kernel))
         (merge
          (checked 12985 6937 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 6938 37 25216470620349432673743259445802699787041798988148269254251309135694962827961415003193596379844615292087046925722000829129792749607308030752079143721481560186261570107293734549588897155270825280285905859103717724167216004572284353291044448973181589419099155557343912885789014180243294605474002737413151459642264746141885539018487075161497578622894866904118039094899223760399526324313657917386845227189093118481135706388265423438964393199769366572433502806137503592983260307064425624508829016323 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 6975 2 1876292581412082851123810439 (by decide) (by decide +kernel))
         (checked 12985 6977 10 1396656449660918913254207515274912685594898052432116710072071114671317249683254820323746795387128269357035581553532553133306024 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 6987 16 1203427620237211604927110493686782514498624469467811868965229588881980506528892373900901655260236365638628084183792906418398298929272217927832654790828311883951633212219902328344711 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7003 18 4595772062095898615188247115671894733221307514521187600111147098874190155920285030683938069696601480723613163898257570219355012182773015420404325871821228104705101613824783376369969436440259882624596147769009761187482023888547069 (by decide) (by decide +kernel))
          (checked 12985 7021 11 1143270818556203446450003091390087913584589021466630981578388888874896328886988577633226360472728605162004836979127781307515812060286852018320 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7032 9 513144745109677176812203847833627101067274038170329359178792779709109581371033305048984408690333134516491582966145370123181915 (by decide) (by decide +kernel))
         (checked 12985 7041 19 27390540647063947122500128413666438290897859785830902124454734602589830746318752378222750428759425804020436937578365640229282224886897744670043912474788946114243920904829122490893158390521735882629462267873698705259630622844661904 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7060 11 11716003464816502159294940878810731161924980082121270605593206024932222493031391403478221970965543897178965024710141956982200920187658 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7071 5 29266879412976108358882066753282884340823638021205167363821939987995029639 (by decide) (by decide +kernel))
          (checked 12985 7076 3 638778940220452255287623819536 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7079 1 532584447485 (by decide) (by decide +kernel))
         (checked 12985 7080 5 17721327641293184023314076671239834191502540106877 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7085 9 684936646364351841109190049860699389712274068406074120317644104776967948623512792399961774717027919866431605660669245025951741 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7094 1 8451 (by decide) (by decide +kernel))
          (checked 12985 7095 12 6753816171074258666396072651655757121448436516241867892465609185340658379734701682399477442145082005860496528021685932775111273806979290114165615071367 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7107 4 71861419006828040962378812137738637447 (by decide) (by decide +kernel))
         (checked 12985 7111 17 240047676590208422121558747298678383632112078669270689973302318459759342509907869010996994361396061389244770967763638497051684487955520964761981456378329912694921625405638391958658189146054498468116996240 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7128 4 750432686094017392945644601434718037 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7132 3 8244682475581458885454116695306 (by decide) (by decide +kernel))
          (checked 12985 7135 6 23554860318236964987538189645757590804965210677197092173143346541996335122397265936509 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7141 2 141785313424 (by decide) (by decide +kernel))
         (checked 12985 7143 5 24208975806710350083509382044093353980271168147591 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7148 8 1721107587742359658983672655453475294803653001981925983846095714145471319718707913167121377564394066829926069611973986266949286262340617773333 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7156 5 46020411586017621538547486218250073270132957450880320797645055023201573697995693968 (by decide) (by decide +kernel))
          (checked 12985 7161 5 775320807218263894846943018246762230376225196635598992 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7166 2 24746765452320681877577987 (by decide) (by decide +kernel))
         (checked 12985 7168 3 10835618869998534766017240906 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7171 3 520003640711252578448 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7174 2 14123432714368459971 (by decide) (by decide +kernel))
          (checked 12985 7176 1 794640 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7177 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 7178 10 20231047109941904043886290324130325079139303099073222219522554039324452296370902462020724529651464282371 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7188 3 334781105904597997175281346486165 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7191 3 276887109642270240281113541381818297064301392007 (by decide) (by decide +kernel))
          (checked 12985 7194 6 99632329530447297565572270947523304769568899740280797083991875 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7200 1 794681 (by decide) (by decide +kernel))
         (checked 12985 7201 4 16117103203365893747265015020166066320 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7205 2 2267983542573190567287149751681022 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7207 5 12593191293538013393803665383475197463353341 (by decide) (by decide +kernel))
          (checked 12985 7212 1 1706442066248702 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7213 5 138778065924873705831069104599312890550259508606 (by decide) (by decide +kernel))
         (checked 12985 7218 3 14662949122905202762984515 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7221 7 1205914110709763586091894622309397683865211669825265745311282980033501304003672083227510262476944 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7228 4 1393988084177108615556142950688983143989077 (by decide) (by decide +kernel))
          (checked 12985 7232 9 197594977299394601811875121561601183532474125470650340114748266781015672665793761062976233469 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7241 2 16438141944610435216 (by decide) (by decide +kernel))
         (checked 12985 7243 10 933855907039026996164528272498046643487621580065529858259575541531834499198881653425529682575588947144177511146621 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7253 11 9462567581206836992417942852467701663129028628127459706438691933043399585938679490951291251582000712283703686556794220497079364922082562224744309256849358460035069 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7264 20 49818821285533775257580469602754795184389419601965917557615225268854382133821490527284906201621354914589817857121708759097058672641127124856190968348769905756289590548612080284023976184739849298982441252694703196905143863797211664554797944584354617038539546125637783166 (by decide) (by decide +kernel))
          (checked 12985 7284 4 7108936799339163976792932766102418244128499782025081 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7288 3 158268399417381335343765 (by decide) (by decide +kernel))
         (checked 12985 7291 3 520003640711034474640 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7294 27 277508391251739739626148762786269488343870505991617519672280147475895881638028669140237360145650168765049350936021135588129798668264955573051206793695256629750140453409399052772696606570216079771949091280166312597290472211359675640264154503305672329714524580806511648146684535249017159543719961654925905142143530083490164517477293257675420557070976021123534768781744313910359576935075571277315817283 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7321 6 12012185689027075276084640067633911656117659964484867212208700928144 (by decide) (by decide +kernel))
          (checked 12985 7327 1 68727881853 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7328 7 4512840381080687060082100821723769211884447807259479859385125844087324445056486246663539803353260309 (by decide) (by decide +kernel))
         (checked 12985 7335 1 4327735431 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7336 4 47283169320312202240755156706550033607520169232 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7340 9 7827543448810476702027024684680027433492140050262184209812812492963620437856394369591451426217649414990920206049885299001 (by decide) (by decide +kernel))
          (checked 12985 7349 1 12447 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7350 15 118836202482932772661875894064352280883016210756837836467939753023024639341830877714492594027056448533786964721715540712869635546654138792765764183178821365389468331995904879553320761785515018347865571267 (by decide) (by decide +kernel))
         (checked 12985 7365 7 498751227022870881427581876484100698407685467570481522726094915942490109 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7372 2 58633547674593982943338493 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7374 12 4961286472252665584451108605797936039318902676572014565566169070740856770668141459071984421622893683224027290761715862843325134306808716484099889848131 (by decide) (by decide +kernel))
          (checked 12985 7386 1 8195 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7387 1 1085568 (by decide) (by decide +kernel))
         (checked 12985 7388 10 3394753019696293973733222581055860007815892077763291151310581094673657205831000444219160795133082607893 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7398 2 1232622699475643011 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7400 3 19493986212799930282549245 (by decide) (by decide +kernel))
          (checked 12985 7403 2 122996286519563357656452773843069 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7405 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 7406 2 440507383937856523477251 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7408 8 3511954754188652752774332609205530831627354042934146472915766755755563458503381198706587349218240844914517 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7416 22 197098403385212888358475044329193479560177434629409553433083727486331331328361181183848547841502852251877099444884932156053141302437133085677934973373749957836230970331211661603882372660784144752401523416772354392693576009030078873808693495074135952 (by decide) (by decide +kernel))
          (checked 12985 7438 3 14658357211346489738013955 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7441 20 115429696916832006294647162272544757054587886533565735669280700862047112912539575146948609649202997289753693404070369860123898240341818472104621229294020091157567138303508572956728381329344127350276831124048499247344015142519074969549194520756867063099960669761828064978062178861009875088 (by decide) (by decide +kernel))
         (checked 12985 7461 11 9620951690373306118686031188466957317082695307058324512501408631928201127938006012928721860808417593425793921168 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7472 1 794880 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7473 2 38074191821889014524926 (by decide) (by decide +kernel))
          (checked 12985 7475 25 151739964967338772399307010309722210089212149802080540264977435067141377911813596597853304357667288543885540428273617764632929055427779286364590562925830186606192627486787963448279279713140771273954418204202293035880740700001665595776767557032216383005033635388055994486253964973871110423293 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7500 25 10793482937757044580968221357649539170722719054295406459340894316390505077769894210289632515351618143108784501695460018419411994499001884371897168674494803087236608988956290285147103650125326888825167317328815275049361495390219234335708928429268715885843668519145792957387292164009284368539602240866018106106357250530487909663924143530779 (by decide) (by decide +kernel))
         (checked 12985 7525 6 753562486185755778775788071168598819524370530074668997049347028094915729752896916682878 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7531 6 771861204259126674457720711969021498039455176157481805018181643033041272243257852031963280 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7537 9 1059266123952366845772489713480609418934287182568529379258514915983877563465688429154331581114193145836423248893 (by decide) (by decide +kernel))
          (checked 12985 7546 2 2665563522621027827523 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7548 6 7171211742947622642586412983275033550327459978035006285307870142293 (by decide) (by decide +kernel))
         (checked 12985 7554 7 15654889885901883324792467934223028149335808979822701088107177707785767718295145189359090218727657807216821003861164043331 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7561 4 16117092449380772475319689358804529296 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7565 1 12446 (by decide) (by decide +kernel))
          (checked 12985 7566 6 13846360258052532160550654740605152634077609065664750339 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7572 1 52076832509 (by decide) (by decide +kernel))
         (checked 12985 7573 10 40662990067345322834685822959779197496889282630783963748532133373087353642584694225237926747652409782290400543594268798 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7583 1 86193 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7584 1 52077125440 (by decide) (by decide +kernel))
          (checked 12985 7585 2 11233389852824926376258145515958181664639 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7587 4 201262529365093700016954055530418311 (by decide) (by decide +kernel))
         (checked 12985 7591 17 34042253125884849647509606355319589970313763662556991052732306765908062252148603292941559921755961089696055786796327039481526304215913773529697479261059128167128490605928773941825028723824537730015728248438724372193424 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7608 6 168472084825183801073044101159656151127743880259102488854822673181187925 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7614 1 3153923 (by decide) (by decide +kernel))
          (checked 12985 7615 12 7294494166216422762992443944677585319433523229069412840190810167588950303227011447528543301611210137440831158705665738057835502579863316302014302834907833069799549931701477064829 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7627 17 322023015909306365585764261637092220832651412849175286691780370761149190431758479835297027700120226245452431488152907236558961537334086390453870045428099213226036065674456686271604126835127933 (by decide) (by decide +kernel))
         (checked 12985 7644 6 10000817005039691558860857619720371443173372107484701729589921405 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7650 4 571750049447764904464809853201475 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7654 9 523204476768452053117862667716901060849667672279662688566469126837619518577205710922447148827482838723994371 (by decide) (by decide +kernel))
          (checked 12985 7663 2 873979877051613309 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7665 3 682389738168135314059411 (by decide) (by decide +kernel))
         (checked 12985 7668 7 23902609935190115043820331113322000198972156813508833057227924213853707223793484032499605 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7675 1 1085568 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7676 10 568161929392776362974686348929269227498535808657751027858679165154666607520995892129784931295504 (by decide) (by decide +kernel))
          (checked 12985 7686 10 36910144512371063866642104705945633892327827258762017305759951496788332972214278268934057525989625422340154363615169809662150985105283 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7696 1 794640 (by decide) (by decide +kernel))
         (checked 12985 7697 10 75712897830936608944472409527019913514516841534791259745946256111200059712166078578926816109141396774026493 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7707 1 36999 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7708 12 115849285196194089801718039018453574276430079072885416346806720288512398512135362741297430625944859834278867873463387905967364093880763060420490 (by decide) (by decide +kernel))
          (checked 12985 7720 3 21270934732536880170488657463421710845 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7723 2 1056576835297071853338686588824107251020159 (by decide) (by decide +kernel))
         (checked 12985 7725 6 14581773710892819596572126485257783684656449932547939194425808941274374781 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7731 4 10113595624659646898782452683404558005874060483399815 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7735 31 33052616257061524300496994950027052157093228197659506901374100422961512082615935194548035000314880072878371307058396917589701577162661388625780249059680141724290878048432734945694353455049988173848065599162637960421654249630599065367773244451666378249044603588029771930834671864762063466065443728037334830255597361810641604027115355222510678951083793729219139203610602430934035815048396696155343165704459848860776882186063638970827378666474623 (by decide) (by decide +kernel))
          (checked 12985 7766 7 753998425173060136541494982018832226220189472438303410555496710771299980107979702673667 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7773 11 913125356400463689606739640209449824859959501367446951430001064890611225265581308697063349443830037618590087778891112061293795935342273448984575585666167746707 (by decide) (by decide +kernel))
         (checked 12985 7784 4 750289668135023715422668319764521250 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7788 8 1274751539569192424039109106721943682716320178757390799009112006205625386245983158799926531980543431800259544555477 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7796 8 8367763076851628416669198253080157986933554656604717778775184963599738212196624 (by decide) (by decide +kernel))
          (checked 12985 7804 1 52242079552 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom7805 : Range 12985 7805 9207 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7805 8 1657582279195719934665741706922498755980164926409077603817309352994965831472600023004423220111642749 (by decide) (by decide +kernel))
         (checked 12985 7813 2 9292042299514877 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7815 15 108316258696626755974019034694665413291808226993984475965413899467576972320028727697166106251072535286572875597375613682631200938731813622290714160641219891543402184434367807187506405715726471 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7830 10 11620883125247009500006829692038503151351812409759126498409765078072967994781751358006857026720820414655311913731 (by decide) (by decide +kernel))
          (checked 12985 7840 3 29416982331703727120083995609088403966 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7843 9 728919277419653527800625161185794543283488148156085617901843138238830039650658405593515546050529736113767389478130946173 (by decide) (by decide +kernel))
         (checked 12985 7852 3 2938892269537826423828783255146275283722 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7855 13 423608797975994103698082886280495078425299778829954649034161225691081097026137461914890009768666491892200176898004543470179676002031401439637529469086 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7868 5 38057663830924093201017986869639937315370482277644954771733 (by decide) (by decide +kernel))
          (checked 12985 7873 1 1060992 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 7874 4 12888801881077274357941071720911396645513732355 (by decide) (by decide +kernel))
         (checked 12985 7878 3 960951047885939791773345341251 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7881 7 30621500326250939211229578577712067892909892777090301919294057631985808 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7888 6 5273463418141056088076539889199614349941641031985674 (by decide) (by decide +kernel))
          (checked 12985 7894 19 662740411683491778186910745773958174132206364394614554491679565327496990203728825140895740860468423916230628214841495269915219004770780251355181281153025011272817870486875462832271468215955794931203187715300612605369490196924667577188189840876739 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 7913 1 12446 (by decide) (by decide +kernel))
         (checked 12985 7914 12 4961282570067624212505428397211493851231436553338012844449926136742965383455963752838068471219524182300603090122933790597809389180136454686887234649923 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7926 12 408164913733255715453854739494127607488128605329254153385620462611119389429878351473833194648747238270538936272384886893278453439101345107953080651346833233150979975170825338755 (by decide) (by decide +kernel))
         (merge
          (checked 12985 7938 20 3294418698637696589285131050961075615632153270547492398370959700245168701677634732823197723925023409952239035509607316894483506951913924632577265467328752362088022760988396054436534891558506756811977793270076491589193182863527324398398531 (by decide) (by decide +kernel))
          (checked 12985 7958 4 541492033708769203915559736966113695173452035 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 7962 24 6739076074871601131259217337196886938409143188641670833559492878150011258038718769670392172423881464683904838109794767953093884368434458323136518434459073907582898500782598253506748463873643945650089487821959607861600551574900129059789486407844060062674347303243683444741087127973177954040121878104579092894991965309880745154106603148918675589027939117324828540163241009855984345718465283 (by decide) (by decide +kernel))
         (checked 12985 7986 13 30572670655574682549937298524209921776927784684863704392679472577166834733350001736322857061764145713227207188975099892637170866025147459 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 7999 5 27032683556363086249209863603234701590794386161025149 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8004 3 10216708557123876738197501565 (by decide) (by decide +kernel))
          (checked 12985 8007 1 4980871 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8008 8 66052054495624755190795317017897429568574268318846472607062000901701961377064774541973 (by decide) (by decide +kernel))
         (checked 12985 8016 1 794640 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8017 16 95965403693768286878594913886228372617787228684398721449522453647983892964877782361574379640294969562066381842429087529452832870790570457802835481139464228845408146070773445117 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8033 14 6528957779936966012858324907464634323924687956006589087953804484579748669584588333812782959515944400402662420500132176280325547104185490099918973824135036860465708491890429 (by decide) (by decide +kernel))
          (checked 12985 8047 17 55345120274745105977942714034056832233904285560957970047257197085607309008785891729432901079544819576007715600057510649249888347943969698366655317011083909734009372946184277411193812503174503677647355360242057341 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8064 6 1584692707064689325947356713842721828086109686122998604418575440235148386926493930995239193341 (by decide) (by decide +kernel))
         (checked 12985 8070 7 848670383908397370523254103474041962976321634519746757241886141971405204535340383102425683248805306307 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8077 1 1060992 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8078 15 13886707478143755519700914853574527530286611756938024427405552467296959616826651192470610198770368550404683079248251039091337818304014164500468892517174337525753620649673805254970892071751393539 (by decide) (by decide +kernel))
          (checked 12985 8093 10 196561920801138633861068999614645805522129264811041975410224819741233522185114488067877837500312352817685343810217267338623329712921869557757 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8103 22 123905976399721508708342857996377134461155371096485608597636512199520870086339590172836686751827530483917124604709750597569133516512950649860062494763543866572315631983545178166002547850338425582318790314586704544722705359529446637887355079275444895208226060056459523944476408771276772390135222407 (by decide) (by decide +kernel))
         (checked 12985 8125 3 165491756784117514239536550544929202808598115627128904573 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8128 1 794645 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8129 14 28104661270454749969128837748291163785134102512662784119272178446250806631663766427589227474283280053156653375909053513409635291988811308939618840248783721147159790739588995306921310605637710000287 (by decide) (by decide +kernel))
          (checked 12985 8143 21 15419409520803449486215158499338914041623459883221313078595155265197722257279757711371756159605719977449161734936890242105805183038647190923826735964893297079790178363484495717859501414068897317239932999634565147177295227495790200525800708522109 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 8164 21 1935965404706868119644967644343160256666374509442563602029219226034866051425850195367533507799868080675620090983449048444060648104716141170409104430864040537281055776459916760215300834509761479313083446075635240245002694484061133518246848988955730623172798160131076641707127816305592455902800381 (by decide) (by decide +kernel))
         (checked 12985 8185 11 1565129413563146874484103978058161660505927263759564024260001724889564471494190549254417346508459564402967657206970662800800750205 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8196 4 94249731582727316715091271232681383972057056223120 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8200 15 153399446945668451581462647794681693093051906966984803794301090327489685586629086921416691227819158923829165632622915247066991412364661843464233005904193769611273120316244766589 (by decide) (by decide +kernel))
          (checked 12985 8215 6 639656550342613099406415497603672120588121859166036771156778824189 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8221 4 3755529484834996682186829968 (by decide) (by decide +kernel))
         (checked 12985 8225 21 900714960792234012075963248390196601983927766124889352372477840546678151865889149415136766570876367278215660997518419700193249913541029398043897069963880671765739663941010697000510705689700617220237499372634219206296268681377104339547496725998432350022150569514001485697219948861966797864078575679161283731850394834415686908348399628456 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8246 1 8451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8247 6 297399940108638604884554000299377250216834152376255369351 (by decide) (by decide +kernel))
          (checked 12985 8253 15 2779839195339698886687574934956090809041828519943550840588988991340302685927770540772317193055130432607136565787106154095182715052402046661982734803886600862316207563604123403389302973463063165 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8268 1 794645 (by decide) (by decide +kernel))
         (checked 12985 8269 11 11266177709196318010059998331347500293448288054145185787255593346262651926493006132693384026803535891863733309974327846023045075712352893 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8280 1 794651 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8281 19 1093864080773813028206963386488377567418919313724988404646628695250472352219471312602616812181404467704097117683593166291642007664731711144329239260361382556943095238036258372753479337784261630114399386777398444443049316260217103292240525337008731402640370451807204290704 (by decide) (by decide +kernel))
          (checked 12985 8300 20 20264260247274063571081795895853018265874530249692974626869827822290802351717941890564309261627061369055978418870430832168516793265175206502343378610374749585854550760469005573655224317996572045643306853529771139736239573945084852826991040543537511146758397 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8320 4 1442968285538687939099455935282231203700554 (by decide) (by decide +kernel))
         (checked 12985 8324 2 2031264221525712893 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8326 5 6175621381261384680044330891164518111181394943157443 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8331 3 3506628602635260039 (by decide) (by decide +kernel))
          (checked 12985 8334 1 14950403 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 8335 10 2003825915321293564524889683417075780659317706911054232697956303497494989964948606124786212024196386684295424975360464273533 (by decide) (by decide +kernel))
         (checked 12985 8345 19 6250602379208775788133472841028060114270753957222263478857252250370941938479819049317660514842528364437694448056901794129502576809093159506113946840069266825548191603234425496092018660055473962779430387030431511264507652237342100549871652702096349775011837 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8364 7 839646175291840386210538871228952576576244892706899762554504057404011787711358742262283960627486896830762918592445701559808970621 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8371 5 615162183762725787660042722576188876821370143274415133069456 (by decide) (by decide +kernel))
          (checked 12985 8376 18 412202706629496274810216391625298994960030274858446924951269730473336143970081061086303674282405742898685631542915979150792911885941376021924084672651416776082764779897454274839430678020894097973199447388413776 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8394 1 8195 (by decide) (by decide +kernel))
         (checked 12985 8395 20 209926857269955566600660135075893201317398087935297386294204903451422681941588306211305317499567604381499818963901937734113831603585278786685696010405463379070154581593367923941692669810509752096525049970299090556875512674019410299291518 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8415 27 42216079246692668972288430286952204808109623706431536304084617452093046765339518152990243968371699927786754163567969756536940765022561528191053100568779941228808852820486104970688230172012472135129679539634180261900537521977828884996419312570251142960789740966490948921350656656190892820701292722701348507636675421204883031198407319687 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8442 6 69717790349766206144388875649745321546120856616102537092018308878606211 (by decide) (by decide +kernel))
          (checked 12985 8448 2 1166573093057118037 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8450 6 661138228517676390943039508338035366500012284907836567377433627090313770493477989992121502592643368140381707437362688041219 (by decide) (by decide +kernel))
         (checked 12985 8456 5 62961153966018289138359916965929232 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8461 7 479508158761002117083430460609581811099297886245403989440308108419687074771088 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8468 12 419045245199057398299251996678049463949151403860864947629509396818884010005246498638290052692543093801057231165462240630910846168290787463364517521269013 (by decide) (by decide +kernel))
          (checked 12985 8480 16 15799746841847338245101875160154601315741239646752782012112880695915242242093998239128098005763780153820667760141504228751719060956790534575128136292797339256233938702142349478203760869910714727426181738673349432384467256257642615434023709038111784680596915703984603710546375037 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8496 4 375217769153933954671929404056436624 (by decide) (by decide +kernel))
         (checked 12985 8500 5 38067192345554428215196484120013232613723613398745301303178 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8505 4 1056264383508571017500139657626886753873277 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8509 9 986518453762785991555617796926110563998183441027428907114237530936916225344217157362983559795698933118 (by decide) (by decide +kernel))
          (checked 12985 8518 6 1948249448814925361404987220903889895555835081307738645820308809637699 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 8524 1 52076490877 (by decide) (by decide +kernel))
         (checked 12985 8525 8 14238039933019339451326636749223772422497423717418643567564413180227435400033073326387491747546199188779864189 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8533 13 18465855453330536002688255773814923139395007678692835583621400034312010232945956192113216137817870052585584807643176846830882928785917774700600323880432599978868051688129154587721655282022021886 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8546 14 9311565511633519504834647631724828400060009184768156444340915124007684651967993402757717711039339024190636984186442243660987474544679629129001362920570102019 (by decide) (by decide +kernel))
          (checked 12985 8560 2 13669180851117437 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8562 12 20671319830154405527083584863003726322726254607646945248022009359673605839642867495796480498622852421359678422792198241303226516312978587778022226274224406419419926831359641456615911074883 (by decide) (by decide +kernel))
         (checked 12985 8574 16 479119677932974937521146655147216889583679187106036926290434701853260468696882929095963083288880791555335157280578709184401246895585303178223837661302770635478383922497257179989611806595 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8590 2 54030003805891075 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8592 2 17800492756187 (by decide) (by decide +kernel))
          (checked 12985 8594 40 1885897335015321026434122421221747973654282337832941292677738455982705875822167212262711742890514602732230492518768153387604915753502933796362610157174587627843139946930389169644377557742698025756207495421078434457362537030282005686417468308877871262860852138399312248271357645511544434359369859301809111695148581952688824802459756044924265878086621670215851398757604826887523883658329701834656291595852779860379334370419546602823410328830673959771959955700394202664746276978846901151316086063064868926852749947483971465871671723728207896392587659103207718317390801006083173896904338740492264682606593478059145986513576195 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8634 1 129612956156305411 (by decide) (by decide +kernel))
         (checked 12985 8635 18 232031441692931658888618313832493159884576972296721060223817135836259939048581805564931448115573379919108963465930764702117809770398871169512582957975443777293753593405348784728620762886360302765609085 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8653 11 70731913665684479645207120980328522469581737547848465772817852869141090959988003718035980850540217662755009968767663380564129812221796349 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8664 4 3896472381451438359986720598735134192453646922210343905406402376534909 (by decide) (by decide +kernel))
          (checked 12985 8668 12 23436290770737815941838967632191453344334421243550895520097972267871955815312481702699893816822954210521708339924641908539918333663521301 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8680 21 34057879074054120873655633303456791989317693841826038886285518897832327637664226707461116817968887034511057142335775848112549853295255122124647105488560710479371004901601934184974058634848507996368159531838378020550284093575702746729365194649430084339896059486184039494048421766136025513005648251265192271754 (by decide) (by decide +kernel))
         (checked 12985 8701 17 767714662232131398520112225765714348546398136716177596324636925940664067271759154996226083550231449318964411137685126109299305755885148393952684214666576757274233393424410620048 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8718 13 8101910783782485378792191948373544340571405266253768039001219152588498043191506231814050194627117869991879143981923743427647606143387710537537339203 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8731 5 19072083217605094892387688333816756704415888 (by decide) (by decide +kernel))
          (checked 12985 8736 7 3371446310218754921222776163214940509570320335575891231800528994128 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 8743 8 70513130939442475776412817617469612766418635984113706002186213457487698225349735304118169181966506 (by decide) (by decide +kernel))
         (checked 12985 8751 2 1056249759202550839749045368857713541247111 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8753 14 1121040410681844419274049584916854425455451082857649597553355502139086968322534944187438334889381939439401206421685803025514099910387331535016897686482473430159821235357573296328366978870606491957467448695809441276669 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8767 22 6680854800537279019450544223801325231727176699397362212635072653190591296967802241333689143268887247037433691397509542702907695246827519292735904430865274867881998631694317097096223229723434392997326505982121765361892355912279509675201638882582995459843366449794803781490121022997341208104040656204331464453254951156774419957752720226374442689245572447041329578109 (by decide) (by decide +kernel))
          (checked 12985 8789 11 7774513924728602490217972325057661728300131081909090783870705904140674174550410620027266548952539198587262367555012475079715553847267841185183289323679 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8800 4 5126450826709049276199871131 (by decide) (by decide +kernel))
         (checked 12985 8804 8 2355315917177099297700897969455439588961395825673618067714723818963948431288013648077129280893 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8812 3 18295374462574876269659224129182049115320445 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8815 30 123238454941704920769869977666601695171119919609721305177049672240645655839275662335606737158562426347898796370770675897409195633940777746796068014804273911064162786217848308977058079543979545949485701337206331788716035551752226233766287981653509946926489438929974034639044208849368406008937224748729761858060697246170878088009040936146979364381110189014769393016073618649926577700989 (by decide) (by decide +kernel))
          (checked 12985 8845 3 140307171976991596358994616676935299054185352365311 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8848 17 453324136807710351973856032919029367780615524166205736566491399494826161574704111145674670459414304543012174317087444247605215248155858843082903044740164854347137978870748136810238405203463418969941 (by decide) (by decide +kernel))
         (checked 12985 8865 1 1847424 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8866 13 12584585880346322423689873479907528860687064940382412072354598996137709496499282304024062931021818939483549169076546930913738117927267821398533315 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8879 1 3145905 (by decide) (by decide +kernel))
          (checked 12985 8880 4 750429389751123340427271175289642873 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8884 14 453179830541216951489289891732850596992770104837735690643535365738645490837631544667798181080821732731431030118171139202934897977933159300966154007109802399415084532525291194952808272202729363873789 (by decide) (by decide +kernel))
         (checked 12985 8898 17 5176998354527785823489104179293306531592179686277875052868390804253131194088678275959381948866662012320328226412004064087394650699078934441066471896925169549252905872985238608478558396213216439215857983564867 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8915 1 2314506368 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8916 1 794640 (by decide) (by decide +kernel))
          (checked 12985 8917 8 1658060071603819587278698254671403604931026121848573670780479518048724638132887788106481225148729726 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 8925 4 17305835618864187189092071184935564306087162003 (by decide) (by decide +kernel))
         (checked 12985 8929 12 1211238627998012362741099121625041662088877265874924823984224432900149073863246946291647212728582991717205744131077430092220513646604930000053375870 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8941 5 1074660731527033721314193387513243115759612048 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8946 9 11716003464427714200365628205174017301345669728369865592671212535041386853678620212664970127792040114446203506880241077359024958876739 (by decide) (by decide +kernel))
          (checked 12985 8955 3 229589053412978564829319 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 8958 1 5513219 (by decide) (by decide +kernel))
         (checked 12985 8959 9 8722439032947248206242389750652468371308532386259946711501185456503033818595318749207324258278375573729807648437729085275080292005068925 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 8968 8 1243803844202682126203617607611828812620725026680586013411997036178930674954 (by decide) (by decide +kernel))
         (merge
          (checked 12985 8976 8 513248626586138014872928444280048198324456656090179439435943392537798125005274960 (by decide) (by decide +kernel))
          (checked 12985 8984 4 3895929700973311167058475356279203936231506473914340036290945449543805 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 8988 19 2235116038527537281066717345915208419102853077607009379102052407192108890117515324274104825503946302678934751499754416724923703024408357443236987881055236041001312241207169192156133507433978630228832542549 (by decide) (by decide +kernel))
         (checked 12985 9007 22 495620189574833049977259676426406426497896565801313783751193111546268410790477417093003011397582583508823797468432626320789768627768292680412998982662150864642379887249953154402341614920600013219982146982580061637686591032919238599895389200098796665558381787026882396336240008426476918969691288061 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9029 4 1056576832627385008856859657697406538231967 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9033 3 22361072227394397958347436179 (by decide) (by decide +kernel))
          (checked 12985 9036 2 1166573093058395984 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9038 10 7023909817458376404559985117293011427391279618089414744626971026102846598736325508235770339165517181624579 (by decide) (by decide +kernel))
         (checked 12985 9048 1 794645 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9049 2 9292042302053885 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9051 17 59298482957362737475628256513239699811059177244794503349515933141963322411558259833198289831982081138877242813548098816350891007662811593643549994527510748561530841847479438519829767631663100857043747168137302760563964084329885766101545532272218509447 (by decide) (by decide +kernel))
          (checked 12985 9068 4 42090641654111230169023521045 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9072 16 84656961592340175929204826059719820088062321760808308809869138234346875614558580781962245113678704013624925638726141094378362726680940222237275914137425697748915620442428331500652387006459901 (by decide) (by decide +kernel))
         (checked 12985 9088 8 204484161403788859552893580387593480431055593502125996063417265524951027718826379231289840247445 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9096 1 794640 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9097 11 339458472078860950450280821031884504095433515113074343137670994730169342402089109053083299641660210692834928381 (by decide) (by decide +kernel))
          (checked 12985 9108 5 580679448915760291521629284390060351258093499222777685 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9113 15 299430643605732286416888423877555580238349013477468660454840351828189907510928982837848597992606711356905662485769244540218142324736050856855456395433423260246621571570393724842503460177416510527997 (by decide) (by decide +kernel))
         (checked 12985 9128 3 19493986212782423392657685 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9131 19 11139681047053713267751850405074866902865360203389263940735290499797643219893086450097573659891990014644787084849425494046511804956994891339583338460451622403428142690279480654786906001009498108604713062370413015740304398081035210732429910447614382608528 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9150 6 13841556806279717457938926181996693881939796023124960003 (by decide) (by decide +kernel))
          (checked 12985 9156 7 553575058675032869783214851282057897615507367390161743330986367903161499472 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9163 6 23555483400882002167844899687223257633861906965128214780463333145716838390450735943805 (by decide) (by decide +kernel))
         (checked 12985 9169 2 304481642070741663102 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9171 9 285688403049427738709881917412661500191103129145741576353064427037324091048525283596551740023036134007804039 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9180 1 52078627453 (by decide) (by decide +kernel))
          (checked 12985 9181 3 1589205561834039864733840 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9184 4 3098748858396105521880825048976963240598248971444106 (by decide) (by decide +kernel))
         (checked 12985 9188 10 187555055600748532061886107613157451192991616531776236612156024009965641705806120014901023017837211038702971396373 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9198 6 109725308383492117695965086688913608567104798076181471552888643 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9204 1 1706442067740542 (by decide) (by decide +kernel))
          (checked 12985 9205 2 9292042299519485 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom9207 : Range 12985 9207 10410 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9207 9 149848147534358953765211756504247072378852284349753406490636368926442317974952875425071454934023147678113866409645628786681834258505174184210980999 (by decide) (by decide +kernel))
         (checked 12985 9216 2 17800492753680 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9218 2 620745728259 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9220 3 12046810474091117368192740847812426 (by decide) (by decide +kernel))
          (checked 12985 9223 3 2233398630654456249450253137533 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9226 18 177006547479795028730346434877390227169949820207369777519547402358586749436408306415132075530671196614571893005006386906888790050075886145791191538207445689685823135669965578080270979641601099745679385795 (by decide) (by decide +kernel))
         (checked 12985 9244 2 29317783796534134350356409 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9246 6 14867416105449976702834818096158354472908500275509945011297517379 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9252 6 222480598663492335444273155425577807087774485530106906753321220301231023631251659444909116738202973612913662 (by decide) (by decide +kernel))
          (checked 12985 9258 3 960951033719037938752680017731 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9261 13 312640177512568651404169000324661300614717191576132104645267707049955876353651738495380510063802309409952817975309881157281499590800 (by decide) (by decide +kernel))
         (checked 12985 9274 2 53397181967619 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9276 6 654623698982187779869174546843782101640953664925650883922585206153040 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9282 18 245149135098551261280372418801925584172883202585905991774782274798302297466943613410739664791914549908065886198694535666197038804619675603235225953761974948680544332131149325691417124630583540414502140531524384467175521615278830490372378714989827775309016301576963 (by decide) (by decide +kernel))
          (checked 12985 9300 8 491016366516182981694182864643855800343155188480344305436342267091196004899872633 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9308 4 77568431843969339329759422233140987175189 (by decide) (by decide +kernel))
         (checked 12985 9312 1 52076498813 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9313 7 1989736033788025017933298972995983945376639846934803726898265436404031003878015006475901 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9320 9 27809049116925845443593753512376361003351519269984131508711724870015321841817319045698773196917638316171547 (by decide) (by decide +kernel))
          (checked 12985 9329 26 149217519253084597274643926497130329798578411033888439259032299138309806680103183339613413293948636035995402322311415109997750053244682104703304201905054719842885031677286248527920121291198328602032846416492655363685847400818776651060713871028980640970759833016126847355901860206172105221402887776358484622860527502134448420565151 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9355 5 51011752719589016353573002725131932041727958669845526095516588671 (by decide) (by decide +kernel))
         (checked 12985 9360 7 24960181832057469449402267453480559150822074778921836563691263702600869397350597169486213515809809366738018301 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9367 3 34078958597631758527635453 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9370 21 10831760740543808381036841105405792831275961138717338546645096277830450866826411495573137167933961126579107674893235771978558012633957611962383113993638750787996283124812227379668195229010626196767895761104331714218752999230367986199327719887579236793602461579925611720575140955653004738962179 (by decide) (by decide +kernel))
          (checked 12985 9391 12 1466209405296592164993938423267014400415213857620906835717469413756880943663090738299673905572884561093726337732752383061651832458940560 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9403 8 4104404415673612312805759229837272257219180037112016145278030020045418258231514995110397 (by decide) (by decide +kernel))
         (checked 12985 9411 3 229402267317689572429959 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9414 1 8963 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9415 20 272500640380904628257267268893902256325086327883570744835472166624868968592334115841644250154359819132516134678572273895283252209125873721826765961226318166617866571906841188349717422318224876926304916008661624915624935424233476056946168354614451978923900638851260099710 (by decide) (by decide +kernel))
          (checked 12985 9435 20 450980160927848355837164798287023580302909674133632698954400999352306614461453412382329269639769870686975543744091839983967091194283551454404996608186399591928065343833294913711517448008099550146329153777595990986845472298875400779619495271196037255 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9455 1 27010531505 (by decide) (by decide +kernel))
         (checked 12985 9456 16 2265376607350211143248970921614517858696596737815317899451439204190445965144949653120593933994454659088859169207679880100281386993809289071747737244429879050395453102033860594893637345540370456400 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9472 3 6849283016598672942468366218 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9475 5 2969267862783253145863828863130364492650940257941152382 (by decide) (by decide +kernel))
          (checked 12985 9480 7 266998379490113760310729970968465206908850245939648057109139819489069654967660596268826076131069 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9487 1 68727881853 (by decide) (by decide +kernel))
         (checked 12985 9488 36 4128203187206522650587473439787077738585391139106971765843039640300488129581572834077386104364874798179546277698763643224156997164283584768743923663482641208402972031033166822176281641864089194193359270619890950015408427100421233272512036522959960507127477088832736171869565344066344588990252359923980163762101044227026012017538542158126833361694111601678937295326408163398389777712177271556996775668605884090396331290270974256825255076117 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9524 6 26015449303728542899897299881977196958289956259073944273559865 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9530 5 865295065750850794884129892670126440186405015742421258503567188227 (by decide) (by decide +kernel))
          (checked 12985 9535 1 68727873533 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9536 9 6474792216146471247167335409259357391262837790848365884435911953801645629213606583678336332734736 (by decide) (by decide +kernel))
         (checked 12985 9545 2 645852413223315201789 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9547 1 1085568 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9548 15 232144635008575904852068615690660813476408258992605873369162466728164101758348464813001205255665128404741416593581531758943330628821177635852773657809806113435820309 (by decide) (by decide +kernel))
          (checked 12985 9563 2 873698338782089386 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9565 3 40742164044075954821671099190015893439664896197335340415 (by decide) (by decide +kernel))
         (checked 12985 9568 18 8838198079501763438825875603094545778733764677001928725734910725978928291225184655887486733358494519640874768502864447467063834321418954408366571371391149334549876533730550043509883229275422182242698142485 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9586 8 848657603557569870674470355766639220608398807268123304614652957829593553833548417165883279820647834819 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9594 4 18735105620293480057637058862193352579 (by decide) (by decide +kernel))
          (checked 12985 9598 14 41222434065464863426029936445483547698653401873966644550112612108184617659335632829997840278750364357262986828588704310614277050513215896722314960113957252887929962826404797290206577349584502595 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9612 3 10216708554336813565683441661 (by decide) (by decide +kernel))
         (checked 12985 9615 1 233607 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9616 10 1337766887336277818803762823407852438122075760446859347208709922348938017120130563558823819985182864351545998737255176953674 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9626 5 1394370927630399918729143655628225463722243 (by decide) (by decide +kernel))
          (checked 12985 9631 5 12602932999389532789214978520375999641780368 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9636 8 342188456511873688434897697518698398970653336817694815909792515336462028882753622693997701928781305926248692474571299413904 (by decide) (by decide +kernel))
         (checked 12985 9644 5 580687495559796056206612068035384368199193346906097534 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9649 19 452411447019052343337476998667602023004527947386514327750512472005232229139286815764920468101016834497356031518636765917852916502393413008269153115765815427170114012097477719903640953975633875507840435437190733807567251297836411351585225856531453 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9668 6 396964253291388367234915342344623188739344919472238240021 (by decide) (by decide +kernel))
          (checked 12985 9674 4 16504445022675109425058911980046815338755 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9678 3 960951045847992002387719234307 (by decide) (by decide +kernel))
         (checked 12985 9681 3 10412340078895181968 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9684 12 3136396051407488969861035505602800244685236648784961030025871439961046260156920894574071192365923221884339660957976536992579822341811674631798683 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9696 9 848926759789710178238449327215399428110495355947111973039993958055658591766308059759351331000800198544 (by decide) (by decide +kernel))
          (checked 12985 9705 5 1664988755442368188691849383695946934726191208403436309275779197 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9710 20 1503741480905492290477498793965919721207810570297004410765187914880811968267159510712462107052641513310091734920513828486720507560580666944483140869267294931661680676172672438613609910903789623452048255630151680302093434717925651285033058312451 (by decide) (by decide +kernel))
         (checked 12985 9730 9 685463002433153161823113671342909219494538020377170071961729235327118825379826411107137889475 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9739 5 62985651346085277352985977656917754183160050192316670 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9744 40 3305843193069545876786238829007582032526052553516704241469075421875526565624043578736347265291644373704945071135103285450672111966505634631109751018649865294082544205421823487084243636595459196327740744628309388070077893592315098274501276188515659907439825227857380074714223485768634728040750427788953385485608677377982608621844591450016776716199881813306399547298769877379904419889708524862311206185974398537188767510924075608908040905923014906232699066200929050718283606641185805910448863039118933373 (by decide) (by decide +kernel))
          (checked 12985 9784 11 201279406890802266177075010881395995152174370105207138880021023647105894269061918748960205541901379347495835451374496367525845608837041669895165 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9795 10 15289078691851480490586730422564321148722088089751759641953223665229729777660014108976828333216049724142476983740698759 (by decide) (by decide +kernel))
         (checked 12985 9805 2 304481642070308847358 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9807 1 4980871 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9808 9 12949694718331356810522813041937949355573719793423126599847445982948466410631498153800142164861589 (by decide) (by decide +kernel))
          (checked 12985 9817 6 160149487170095924259366649953975064542110270470502177298945716103350280760084819889103333452966909 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9823 6 4536622146047931447454951689062343097765328922361981 (by decide) (by decide +kernel))
         (checked 12985 9829 6 431517123394597104093182885251321099104589488847198121314325368938493 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9835 6 4536658069824995726806935354251901791596307007605501 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9841 11 51305567342873561647501428752780444536031518260373151421626408396566510500406638297566848861462299280904237609403899490094379961430160 (by decide) (by decide +kernel))
          (checked 12985 9852 1 52078567232 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 9853 18 7507516828804700230088525837985285890560426639228414968431754227666683722136577804133546109132481289756172622199392275750373329278022455734178353174945310596872328523375030545102601189599993235981160124740307532947377608542166417061930892783700022719804415 (by decide) (by decide +kernel))
         (checked 12985 9871 2 13335874543760 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9873 9 8025663221730155705144016575229838209689267308193955880634140432039307125963431492140321691448280334367885674228096650136830 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9882 12 126961162895579434574407015021467742175695003338907476577225993100252593853573211029816109786524123056614630755857002447670555625893375768732392619088995029466947 (by decide) (by decide +kernel))
          (checked 12985 9894 2 111693288204625164840084533871105405765836029891 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9896 5 8860356047490540150908693876941214478397248119056 (by decide) (by decide +kernel))
         (checked 12985 9901 3 24249403636943171728 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9904 1 794634 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9905 18 24447683511313897275723208729360048148096478869024285269223677621563378596313247791272628921180430367449754361980110471976556957489173769027685964938176044958336725063218261187645352991182575055463254896055958221692873772428129662 (by decide) (by decide +kernel))
          (checked 12985 9923 2 122963635851033550371400204705533 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 9925 11 17445111257670247045358042929032208372964326388231870467515918694870459578152314934980942498228353507323516156229828903118237016727954175 (by decide) (by decide +kernel))
         (checked 12985 9936 7 56263371582380126567034492953384292456763748938924961369456464 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9943 7 527655998799752667270688307147152351950093670209810509477703465017001234785618430356846846110 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9950 4 8251878901536073780690564470822915285251 (by decide) (by decide +kernel))
          (checked 12985 9954 1 11331 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 9955 13 32422055456375550268528536293534662336917196680906657491759325676338648820447711359689399113403805416267155011883899074955213186172580463987325292029862467506883547100463365103613 (by decide) (by decide +kernel))
         (checked 12985 9968 8 6954402710164889573390448114096199858643116557502487030255774325285141 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 9976 9 911234526777140818605113979649375987186942289320327657713159475436483798452314312132893124057493676184451014474 (by decide) (by decide +kernel))
         (merge
          (checked 12985 9985 8 179767232700981784478583190413669836338150242980551234328723875130273939641661437 (by decide) (by decide +kernel))
          (checked 12985 9993 11 350401229023943588476479801387736235023220884816516893931880146523359114795864293349533241206454489009542233024702833446023166 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10004 21 35933394893794099386326011735419594171362269918620546287158144056711640538417810401569599592416542018448233396442494366694555549003922885503345875982054628174535054494232145273519202926496395143144272351560057518720606208532477 (by decide) (by decide +kernel))
         (checked 12985 10025 1 813703165 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10026 1 291060068130819 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10027 1 1085568 (by decide) (by decide +kernel))
          (checked 12985 10028 8 35938585786221655537019987009064061565621356270916819794753211378867704714098762480099605 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10036 14 7268981052525579959852789069340823637370464765126697048885183599790612476935526007302757689401794783636094157360475218713852367529615009278157668205528686496561766408783997950187736820669090292891472 (by decide) (by decide +kernel))
         (checked 12985 10050 7 326896250552085770027430771293971458847094213652481876324302802136131 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10057 6 130751883561688915413292215497298932323875799874497815996273022 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10063 3 2233398630653188204683124031613 (by decide) (by decide +kernel))
          (checked 12985 10066 27 519023096427427604187337382607199399598866346756761384608063881510859024654221073369267912297261278630918460919414355905103172978834549155992610497415367350244337711815941065587068587640484080960071056150624622308488372590879231648565463625445275565871625316281610914505455811919724779013715433616308427073681699733496091242740275344187201546140731581405692706399267755698689338854301499203 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10093 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 10094 9 147931096097983110075934157823703285475329300229674579096380404987515094318284712369398085671786383844581635 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10103 2 876654662424539645 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10105 6 125167080121767328760841573949362877712938284627594145691973519658483895618047582845 (by decide) (by decide +kernel))
          (checked 12985 10111 19 8156585626427174459579061104746007145026444162825868333202725092149538796544294208493020124630746158153602349122898224158888745506778449424733416976645771008270892396890434815762003810007015640823022062722248730392596110660439211941152969409546015622894326751158416 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10130 5 5516415249929890722666687857214792731107960377430986989827 (by decide) (by decide +kernel))
         (checked 12985 10135 11 10066278995549708034943363568292446022892305884806431925458134321105594308108039912077894570671781739278072430095450568713260366074887737869655423 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10146 6 1118974740741039105461313594113695538686931250243 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10152 6 326903841651081427525945092429306569441158644747571710156672738811803 (by decide) (by decide +kernel))
          (checked 12985 10158 6 13841004358660653930134937266089411936527624454722846531 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10164 7 20983469835954885733595898937796252155778332021861064537029860402665535601175006316029 (by decide) (by decide +kernel))
         (checked 12985 10171 4 21433864512659315648499255862864416912 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10175 1 233630 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10176 5 1246984472576631515707269618338135544692488146737202458908671888 (by decide) (by decide +kernel))
          (checked 12985 10181 2 250826146721936 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10183 15 13298242449802312369487362828773185581181398545202050781085829435969267645943139493181858401223245753097274719860725829458619498815080918115619301225497300438585951459454 (by decide) (by decide +kernel))
         (checked 12985 10198 3 67599144513219087794949264676937799828513987 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10201 5 142732432493966851566329718677698659123207352464 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10206 2 75567096101855118500611 (by decide) (by decide +kernel))
          (checked 12985 10208 2 30994632286485 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10210 3 2493967844689952907652914989529263084406727232784605219727490947 (by decide) (by decide +kernel))
         (checked 12985 10213 13 2149708505427716611649906678854885476867190210433634754649757291590990494269153291733670637819683687138209299273439306995017168877706722448081855279189110829126133218161618438068401021 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10226 1 8451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10227 6 179767233229796428971387392057334428206029515741992575330265258967329199985037447 (by decide) (by decide +kernel))
          (checked 12985 10233 5 23660913305928992387719694254645246536398409576606 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10238 15 45762577520168658042922929985855462620236508199859514135089033108596587955857336080143140367522681362736878373133460998807907614969622047081642648920569152902312452432131 (by decide) (by decide +kernel))
         (checked 12985 10253 2 3467775265482223784 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10255 5 91025576800478228644475140130411618226077591158909 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10260 8 1274752383657055840236891857875171506151521360189670047713457149670988701086798582124613812413290375138342596530045 (by decide) (by decide +kernel))
          (checked 12985 10268 2 30994632286485 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10270 4 55867751977381165070840115071292394047327483308153871500731763601188035 (by decide) (by decide +kernel))
         (checked 12985 10274 6 72651015114977020515280464021675833596191249381486641303140183548336216894332501432937518558898193703171 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10280 4 750412907541801607361459872993124665 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10284 2 76452534226449552383997 (by decide) (by decide +kernel))
          (checked 12985 10286 1 8451 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10287 4 229820131757504289481198387430920327 (by decide) (by decide +kernel))
         (checked 12985 10291 12 13043990869600716350036530953720132058689444772980724727837155180936777030353825930973663369879576571784432287456118768345497563068405963863497619097139071182475408 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10303 8 537972495571208766532616539667522885204715216041528236736215165448196824380878742444962758781 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10311 4 1089356167084802011071202880065350836863405527003271 (by decide) (by decide +kernel))
          (checked 12985 10315 6 1472187381852239877449944578140407614367630846715629599412799548632445383700570583934 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10321 15 311877903336171388953918281577429587222661453007791611764184000883656344365724444739698237226126991608080584421298826675748991635347187045208942933352647007843027389691752099984 (by decide) (by decide +kernel))
         (checked 12985 10336 4 1744441046965182258679162576391855302064044542424901655501311098826 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10340 4 4002012578518194806287449888661501 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10344 1 52076533373 (by decide) (by decide +kernel))
          (checked 12985 10345 8 179767232745695435477498001996292244721234342834317324485458177520407152462700669 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10353 1 1847424 (by decide) (by decide +kernel))
         (checked 12985 10354 18 1520467021972050850099915975016996735998627643711093841993954750378161192605374332770674810440094944622727913549221815479227711222920076649479717770599116551154274691938661444769108023113932319710759279751140319043 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10372 13 1814173076617694461534018685049720050425490452721083764753828679663816230476643472652606181698206835307744910155454356792604957906936855682034822944181576430693598094426854522144474247073492387946314 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10385 6 849082850458847255659949857686856845272069183975421833697827444605 (by decide) (by decide +kernel))
          (checked 12985 10391 19 2249640671913303817584471985947918087838148919503767951841515454567250364068516082159621273303655051114568611111409527332376524324135206438076934825787069262923591639614065649990785652478272107437509055675384885462843433590928 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom10410 : Range 12985 10410 12044 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10410 14 15953155547559668816483750973623586230458036273398973446320086585481398614206189162270445509851608265143647350887631958839581554346898030177905123818978785814678404931 (by decide) (by decide +kernel))
         (checked 12985 10424 26 118500862296827235339810520164131462745257107086197381608703529480468310414239739900216577551844126771626233955186067760738380962894434693066218580192978941004859255690822572731076307360284661942106821730387848349854985245939132400033725124129776200324972938531320539207186552474186227982222710716624233440868098221588723552626415206999713138221180091185766690 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10450 5 14931736280024386899031304756843237819270503784984386218164739749392684164291 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10455 4 55910686806774356766687939683914059911 (by decide) (by decide +kernel))
          (checked 12985 10459 2 873979873830379517 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10461 4 3752634157683752417015640208 (by decide) (by decide +kernel))
         (checked 12985 10465 12 605631413138480256048353356172374389634256924516040919794734775969621398797245906672318295541341654246122435722561384194396686064088407700191326366 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10477 11 543450370389412284013522640902792965516956718617100578626995655554424329302484671077423614807066470550957267671976797044464939036029 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10488 15 9192818210808684114811655001864402954607056315597090061807762640158307208943710039381713111014276345482669265430045647132971227962004029942088715705791491647330495774642564084533018536484757 (by decide) (by decide +kernel))
          (checked 12985 10503 9 1772807259242373225527264410112441531327114352320756379423184050796150442467175312740487 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10512 5 92012342862667150707494142705371659819180296194899335211738668548607217089355827839 (by decide) (by decide +kernel))
         (checked 12985 10517 9 1470890247713683067744723253447968135919698199532069156161633401696688201652071141768254624094450987446070056710521890466732177177185022 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10526 5 58834893111893694809690473522066891011 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10531 4 327054817392885180254636980867216 (by decide) (by decide +kernel))
          (checked 12985 10535 8 6882956505945276765973182667082427549125099649766751104292970668660556351245340759030000125 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10543 23 883214621483592720153553331740941988887339788639792206063265365256677833172101343111250043157347955215047920794631026367359449995320538370826650374749786342141825421567510561935110633601598696486829631149319945491692577959184737447342797504039520543396313712841481572011625779568637 (by decide) (by decide +kernel))
         (checked 12985 10566 15 484147239497339919109382555949936281313647345928653894000752889337502671442808534412853841043714921567286939237985699178644133343867896185113012675354015001660670494892400475592921750050083385205585623817870197530585999517943433049098481319490045329349034426029402577828427973068561853317234499 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10581 8 25292158157931948949587633293939653208194291477364492942801838530013572560207873012469335863440 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10589 5 44237017417125572105527294848124405037768113901433537441951 (by decide) (by decide +kernel))
          (checked 12985 10594 6 931782605072054775776100944870760012525957496285139313859 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10600 10 668883443594439279850067263176511408243635042261584324560777916399826650416681896608389038579022220167995787451154979507709 (by decide) (by decide +kernel))
         (checked 12985 10610 36 2104042763301792841132646484818737915356450584539006304302850871613547082185426941926640331590728597611462707769416754768159417354083837682512508811537445421432565109006126602591426077990728256835721468537075902517272383459552448086648716233631998159506441976117489613634854568429132118294256609435008184704841829109716066546343111494715075481349576894973838937591377110422248865814173639541214380848845239487387352947107628247654481635671611878830787167961493809261922962732746035034676438622739643316710827866156775988800479830275 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10646 2 72607352123826435 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10648 8 2015748733384173516001366052499911554842680268934356941949599750054524698007207829 (by decide) (by decide +kernel))
          (checked 12985 10656 1 794640 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10657 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 10658 5 7237339361640616959699575524336258438520744621289954615265219372521146818819 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10663 1 1089664 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10664 1 794880 (by decide) (by decide +kernel))
          (checked 12985 10665 20 140253520474591431191880135595583692061157038713892375747581698944904194343328457529750369105752162335654559383107816773764599187330275144806136058640787580060256878330091035412200559030809861838604064043316967038077609484413 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10685 2 35300641016391632293214561021 (by decide) (by decide +kernel))
         (checked 12985 10687 5 12593191281855345484369287095878283518034045 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10692 4 2876273546742699444970789795863513968905064574 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10696 8 297441329049785942638111110327314893461601468672043073887034185436178950666 (by decide) (by decide +kernel))
          (checked 12985 10704 2 76452534226415729516541 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10706 6 7238002021043165532194579345184421519185000247491074489297432520425756434691 (by decide) (by decide +kernel))
         (checked 12985 10712 9 3913723625610758204332974830466364896806014235321764694781623582510265914990100353409033583904223406472005045779922177661 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10721 20 364118974780726279390988689377468137556084136530700079347981592415949936841267790023673724664380390727013281065115509867497766224410071194420603478261778846562831796297664689311241258967892854815896209372366328127602309433397012680570001067800306424163610768 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10741 19 8453758414339698933742647885588118885260812904470463237248744944362577636516072848721442056931204029600013061501910644997575082697960269396058322699266573828558541075631442527918984737454453147790224571918919530468246005606570237838637499757943580045280322457216144650384 (by decide) (by decide +kernel))
          (checked 12985 10760 4 11448600033430250481202525643048 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10764 1 52078722880 (by decide) (by decide +kernel))
         (checked 12985 10765 3 11768416579516810879861690108300548406726782695638616906623 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10768 6 691203397142602962140963469568279965668487148250348404554 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10774 4 1830674496724109078271947612076339838933229143754763069297422255074898355395 (by decide) (by decide +kernel))
          (checked 12985 10778 29 1083075686226715479541829166174919552995413608886834318234367505910335425812178155146342536052628950921295990938825872790865394784083434292025089955781375880286833632769769785503766992680904765373890485692902931278855654069878216615862590468164159149420697839202032019615583919830392923912451791594702817582259048026866411941911210284167687361064305589766330240749839315353655135758983427 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10807 5 412653692306653622868274095404693849753853514494 (by decide) (by decide +kernel))
         (checked 12985 10812 19 116515457876952600219083216665899954994639645718411899227253206405731119827462640404541363284274175448596303115134894743451093217380736439450776812862850073638882923592229137351366415184240465672013293225638761927720969217243650650749492070227009401 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10831 1 1048720 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10832 1 794880 (by decide) (by decide +kernel))
          (checked 12985 10833 27 112233676840940508985975137820945131249198064168159483521884439134950890768088132998871324611239224415525082651059721978436491238236189814598529184530923817090160594218364124688060305170848595262575065441534055579365458795433169576979073702220064059027244678333968921429431122310640994703776425713890581926327917530874771349625866142486047827314977270214324408401939673235 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 10860 1 52077125440 (by decide) (by decide +kernel))
         (checked 12985 10861 3 1589205698630878546112656 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10864 4 245508177205419663346826401261042397450991749432541190843779205113853528863172349 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10868 9 15655087543440809569953261996589790205677296414397158513690853374919513062706722381993168732933749798839911323007581954325 (by decide) (by decide +kernel))
          (checked 12985 10877 1 12456 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10878 10 231698555287912863646880037473454784047461155540755936757493417063334852490705015267916378892579574359043810567841788013397524890270586601914179 (by decide) (by decide +kernel))
         (checked 12985 10888 33 276022682536221983986168439179902625613601655280695069531692572915927049131745124845783790003173422448145117984267934594980349654019693257497927909656182050115669884044983596927395875796025194723341440412892111435857165481344803043130575786752842501386071992438239024599361411729771481111702342181078278798653660815177996662893949408946161066153566289956160467276546922480274036712873179376470049921660505237017741800757369498147985410559632751282791100091625777409705643833065940460181 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10921 11 182273991650048531646076809309765552671869815307927492364185002925588423172946088409380296940828243776877184057368129680 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10932 2 17800492753691 (by decide) (by decide +kernel))
          (checked 12985 10934 4 76167255012439573408585247499061244727960687349777873510659 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 10938 8 38021621753225205672109003986350719315096182828914341777066045668709025490489537672497947495760151951341952835 (by decide) (by decide +kernel))
         (checked 12985 10946 20 151839086828162599781141630921017499127454595456323820781368043058061550885715464876992179038873940696881968203074121697109888234401027362681161363715051926199339555981213726395432615636153768839243415677200141394179 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 10966 7 212163810484102717440544387754653495298807491401078306292107459823189751379151710712055123697832746883 (by decide) (by decide +kernel))
         (merge
          (checked 12985 10973 14 704746542752100554134616336956759929865863807106735657968355736934675589735746159475160106738460471042830513956562804723824164009417502438082133201785038556594524984728434251521083909864556927497638455846667791042474229297490918613634359821538905475289213 (by decide) (by decide +kernel))
          (checked 12985 10987 7 6659955022959251506369176742638991981041818924553055319364767902 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 10994 7 351107876456436390803599173048807878150837616102253370816283843738729185550595 (by decide) (by decide +kernel))
         (checked 12985 11001 4 41841837227417792961323224796952036705840746581533874164216696139427984 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11005 40 413147640911746622956456121044484404331707925837739067071461638339333584111451528633687593568363085297985781756520070544851662773228109724683193607544945978787956156150017842333967620631478473135757733196439173443296232203031285930272634980160428115070780586798445557886247670316601423740662189050278550219133222780077917537377721261809335229995816585017347370975882441617279815720936844555204732870985586103088642087267560271080529000962078959442592491267128483304427920927667380767380517971982705701296266240116284919992640825660022781 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11045 8 179775048546397730392960777700883915231252073953317454096390326616492660183281822 (by decide) (by decide +kernel))
          (checked 12985 11053 7 37990561823522227144297838201350990794943912962123226835874804402748154546310728392213493921257654353451902 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 11060 1 794880 (by decide) (by decide +kernel))
         (checked 12985 11061 5 180518442588909205951824261858677016347029648 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11066 1 8451 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11067 3 3503532377790779527 (by decide) (by decide +kernel))
          (checked 12985 11070 18 269933329970933214683993149285049819394548574475972655858685919714387746597398755372243004599637292696442218256419925008410087407728204109664903824747901335263816239682439469079780656043607368420047738834767581995702940820081321674205607641902845835992920968361006960611680195 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11088 10 1084688510927783426295540087969803466632176271155133040437544585073616944235335361991118677899250053231739916790421 (by decide) (by decide +kernel))
         (checked 12985 11098 15 12283419141161051934732914076442883268111618539570240505090785419179521035376485540468802400114289976908973774845908542692053414247180248544766678947437866484107289951359711847619 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11113 4 528128867313696391425579196612951740026493 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11117 3 83086910899912751140255534860476413 (by decide) (by decide +kernel))
          (checked 12985 11120 5 8860355069637027379477755208772872862896600391993 (by decide) (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 11125 2 9292042299515517 (by decide) (by decide +kernel))
         (checked 12985 11127 6 638661508299439228691677206232060204885164973758375482894698647687 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11133 5 1874610684637022001448827904568102162955162557884433482958869816991124312585085 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11138 12 1025060894667498486850633439360128875439798346613265197451229077820786918365279774720009290335572704424371992582240156717606966497467647195986024539778169620582603757974048743683 (by decide) (by decide +kernel))
          (checked 12985 11150 2 139760024732049667 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11152 2 894722534898917187581 (by decide) (by decide +kernel))
         (checked 12985 11154 19 4706128933507767735404464901159358056129650254371837331531400762857961936562278163055612080279979993964030042305939559670531287772387278793749133718252218950448354626548105360032874798476593414277292398288682968886935627830700289091 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11173 3 197312628528015385076223180674179069 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11176 7 525556828627256003239183692316717458984823672912708688937873083326461255021512359997019529872 (by decide) (by decide +kernel))
          (checked 12985 11183 5 65371574549735441810252578119544804003909561895154319653261302612422159847601 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 11188 3 145222272893889737973178197 (by decide) (by decide +kernel))
         (checked 12985 11191 7 8051391583602792400344461316079144447522984470848625957343746596112591470891945594179728 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11198 5 793080519485483861971535184755159207184001519877566872674155479370183632923230240381301032431075831587075 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11203 3 520003640711537791146 (by decide) (by decide +kernel))
          (checked 12985 11206 20 40208575417880248396349457123519639944671016494681103570212471374945171708927427781792305516109795367598472384579520818858249305829829938472883559553890696329307473673724022662430621292706978165207982867718475320715155047820722448587935945597324708770772230500213730111507991717841221218240439672229827176474939365779121932084419 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11226 31 2486241956930610392958504401114907096345004958084258003244072639292665562409304012081149430291446329566483881552090471808955565457266079191849181494370936954725612787436596910750946427483598538362810789529614769272148109465853126823153305358891333880439914504789639897126236258523830001764560188796350901660340725015701427379033336193264232255776597778832861290736655808897916423199929359294697619220535108162273659316268184060792092843339167553876683635884106507333210839122583951570814385685935775555 (by decide) (by decide +kernel))
         (checked 12985 11257 5 297688392943705477750389879527418308800131650364146458621 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11262 7 4988067543759468058169897598466210453598175585735012917492851459 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11269 1 1060992 (by decide) (by decide +kernel))
          (checked 12985 11270 13 121665935979285686912564390212628370470995819091160031363076386327329021595912835895502722079294898179419960124738762604444351250253689881389808426183396867409810563331 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 11283 5 838177053072259400896478287023757984800245480105480327 (by decide) (by decide +kernel))
         (checked 12985 11288 2 30994632286485 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11290 11 81311029319028289755736318356703116386956142236251999953320648840919905457908393457731507942190496367588529970825356660460269023818123417001873271257497539 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11301 24 5271896595018835689489157387251267422037870529364152177275439157896971836274787842997822090003781912078556501444176504079158979279910020187908454086408165846820910866255925044161577714761020942896332452500828498258644267593378185944060238583915708417982129123918522432958523732976559694660549062423049982458210791387546659971204395152 (by decide) (by decide +kernel))
          (checked 12985 11325 40 4385475897722204080506391140594723991782621345421703889729761317247821689919817203883881380757614493987234218046788261105987849431825030467170201197167685297435462866707181163250673406042181943524131724194764075802419038921924213760799844076305414079900923998975852795567573805600051209562053828660228662134985307471227222351455892045681797508113538606544897251449374203536464055228773247815376304252352141308796024574909271451239031530093982813483562193705035198200053148943278625120838613947447287002694444198637106700030872609296015702979439929615599316056200930984802516040550156182756436733770832026289677654989935422788366056908914849132696154725704348157 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11365 3 16479621013817839410749208816637 (by decide) (by decide +kernel))
         (checked 12985 11368 3 136791477677763616823940967435684680016298541117281357269601534947680213 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11371 35 2428010545258365394716522554229518287530775674952416359421088783066909308310704164423709309536437508650548441805849018655953119571133609497368810670883097282036941400563465035134975863573920369663096714560021673836200985449527595407788577799811967031107436703568143076904317703687786456866394969904962486379656012801249096474703600404863930744395815192781351379391950332427069077110916133332851766441312626614355111826799874558802337208286461682440271328311962878948820847406234229976074890733719696 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11406 40 213252258810464012163764577777727951863089126405515779476836822792487426759667893494923326036657940870760144267990592694309023801795785237542777502578478426224512428651858452084213462854886085926916174361802750906250851059441229996122080309338936645775494516553990969298440277992425374072959016182889528193552074340848018117446146731324524473544257177866092489580553946681579876558279287285606966954829804270332271521386613051917942281956879531703974299588180402808499207755772770307720324321934620042955021774408503852867 (by decide) (by decide +kernel))
          (checked 12985 11446 6 907212896368265668793137873158791570666327839527055427379843 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 11452 3 109158987656277779058788341291581258 (by decide) (by decide +kernel))
         (checked 12985 11455 40 41556829130413353114517106889949235961545164138886804997268407638011424178155665945417092274336583309655568565801546236444455192908828995509704884540354230025246423140552849160881578505988084720796690582206531571280987709351396312638401399552606098149588267623352119220530423342647305210010101668654245516781719613465932548020452215400000077640267821391338393012523219286472928579671080357152857989730112108722233143356082150253133129457370485292075846398746482986304766451351970812410735215526776828458332548438529341664583270940434237856138485786474891460733 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11495 8 30023414860889074076637197332984368638668479180041678621553177072265518579312035773930491804886269829379154659283836925 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11503 12 557178676642017666216404356737846068739367409026634514277400617481959965523587304204543084057338746153426799862792051901361928805096327621404662983531707021576036879639679216559377319215229 (by decide) (by decide +kernel))
          (checked 12985 11515 1 1085568 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11516 12 193361972509739973714799684754789844257776367108644042210866621814509459314978147915865080698918592442780580923877039400201775622633824528 (by decide) (by decide +kernel))
         (checked 12985 11528 25 31559211018191177358501841716937399503214426954848265508240878485685888024415718530299526150167044743116294094673523041641981016896558301062119708624179631567098914274282531792636667648952746736060254754597368255352805433217185178117103854954539581580357351147857179722574007416054363427739759750662533996980951431233257566955620511171381317257080104529359272916665852500212501810258197 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11553 8 25292157094323964523293355654718495606802978992406086961419975537828251974555301722140234756243 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11561 8 2003878867000005293101568031236783450901476389327027341718163961625223393495933741875602649966544403032226278586150402666640 (by decide) (by decide +kernel))
          (checked 12985 11569 7 2265409234349932702997975881851826445054764959027450167787904848047129900463741 (by decide) (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 12985 11576 2 30994632286480 (by decide) (by decide +kernel))
         (checked 12985 11578 26 1783528586502819409735612661797049996578054559767872605186007063680017050498948925674359748167759794356597208950486071902125908979227547609818511379586109037884749910243494156663640213397654151532970729267789134432208533790029331117496251553543011932854434187509231187106411708674132214778619147860725500848918910906214784835 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11604 6 792346354950710778981924821647925487004450459304887691095045965063043218804627014951489710335 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11610 24 9309336425010535937979723112082108575520289434143169583713197033518362247488137037377172709826962988150916454743735046128647847606374318726789296462087505966819075926078711336789248985112875892867341570598244780874170547583057764775286961262917286344373303219010619516586478120198543005226051734085556561607633640550345187139 (by decide) (by decide +kernel))
          (checked 12985 11634 40 6060931401090101657004243173029899269269319741696761006561544160077693915020332570584780144683973699891874733156185510621777029534625734566722156197674879196049033423585930444311848696312447206883159791454860501015746116524212747867963745173775918645268206215260679662747941852460727699843189482039506989665997875151870447257648938014761828932922317731992784518853632585877272420148999820254009465970839488925365970611159761338615114759936473789662334338840517241763313207107557049603630419585278239698594883 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11674 6 147646847325226683252107606378697612259602445273821105526477967230538194449716994909379 (by decide) (by decide +kernel))
         (checked 12985 11680 7 14245246384043680715819537868044823710793350656240942770074607099317068473 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11687 4 11233389852874595150816381513034138514685 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11691 24 792256071296770643775620829482152103913813112137995576780663449256326417837275121868074531915627172464849044370663369823838318920240633160563145907986001447527192629696185566293419481516278553804888250952666331254884205988621668193760984013812901640224235050801257300460754471700144971100899474438169789593716352633204391025769801499127247847884415063088904995720768236177564875606279173641159888747139207 (by decide) (by decide +kernel))
          (checked 12985 11715 3 888938522191487340679 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 11718 3 62976886779824650856881180027887427 (by decide) (by decide +kernel))
         (checked 12985 11721 5 23660913306937552830635605058740193452217226506384 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11726 11 620167164704344909155531553325183758089655914153686894229882209855199982056766392718517254231447449120638986181700888191631154427216904340173753688323 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11737 5 4230406507548990316438739733884902257468029 (by decide) (by decide +kernel))
          (checked 12985 11742 4 80466665926313022070499092021812131435834457987 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11746 3 960666881760036325910199149315 (by decide) (by decide +kernel))
         (checked 12985 11749 40 187001131699091949728867730274006706162076492776606705991999072876855332705986605413084861595339766152186481685774484177084393086372123792469988885899184965611786850592091328326894399402103537626013749398886730991267251931399756001702427848443066340944705547026497015096124820592462853545612660182934046313105349246471516029467533098654173995854321961472811341433989277174747872956555373657407733181018959059140281663961958105342455550288593625359742464440110965689857680125728960861572553529501000395273027902181296050246302747557719641741070721620756380791838416203435819618329828810411755405688566545859677438 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11789 1 12447 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11790 40 49385339989940272415436895292959478094201724065032527302396538677061471583292358102357285078103979015239036052804033537336782895307652147244515370552318922441721256988410115692337004576943148175840908402201587245492575588922161042488455418084541496228458790560547919622315740302652885583327175173028191503263816144273007151477506733090619381370033166757236965995800573505001793967856322439495917527636295982251382555512107378248341211984420519727525909825696623771026029479228781623194642488638404179104723871845902527509002661126642772450518434945479333917934062060680776140840553504891909176042243 (by decide) (by decide +kernel))
          (checked 12985 11830 18 15129589745240976508159023271566511905730720046649841049961800874037656432876390188357717531948778132097483267334035855843104224944380455383741742393886902154102229645909728282307011378231863264994871109690983848337535290127647286652966190495534724654554947 (by decide) (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12985 11848 6 27381387539647524811303041031982258767355512860992376295088077832881250424410180542282 (by decide) (by decide +kernel))
         (checked 12985 11854 10 72233352448011743743423958943498143950586388343774480561804224141994303950967295391940475888835 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11864 7 14931736280397916433162896267131558184135902021986899257622495080337880592765 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11871 25 60089802701678440259744303016149192516520899159156625683642496565993586985681963569464764206675196074600438838290466391123434597683444984336553931462350243559433757159168137037978977623439783082167078833230580538263241970119106283628003778121097682601191334967872079907137990047399768995889006129425335088375629816414728327 (by decide) (by decide +kernel))
          (checked 12985 11896 2 1884584735730972762768 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 11898 28 273244384912751694192476280576832789504860145844850763361826682068615552508884459348179568258082186106901239959499567339266384870398481495317640895915701856816226556083200252580009123743707840543678457497837084963659865614607456919221679289278127944411545516971259352000826016022028139766873320372798359378063951458066142066799672896555703021201453037434720582601393886632181571 (by decide) (by decide +kernel))
         (checked 12985 11926 40 83349760997159706788287429506365321957129839638861100322513631510277332759038729983268903282115047996349304963222328038908078440660171433936007418062192517761641703793393775333488144773406649527128269575351923431968947215584548322215712724552758209040565015809497612318984892433150527300861276581575673843522496007624650672019164986261999656525086782303552856574158264346525098247336849780186018864878830508599348004831558460080273721857532055682231137608868424357363622574147974189614404678885288483938876937967848230537896612003290076314370726135168381232323 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11966 4 3852174587670875961288220221699 (by decide) (by decide +kernel))
         (merge
          (checked 12985 11970 11 111234709391265745226287213789087735773110022183259251235677479049995651294987559675424731915261490764983363 (by decide) (by decide +kernel))
          (checked 12985 11981 4 16122083117543250369111874321572180112 (by decide) (by decide +kernel))))))
      (merge
       (merge
        (merge
         (checked 12985 11985 5 361036885177072708841817252297613173367517331 (by decide) (by decide +kernel))
         (checked 12985 11990 8 171875755242283626979636883345152008505700783072341345614177491603440922278277003645113249220149334462130987698427522863016451260921537917100291 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 11998 3 1161345073410543618260244888210793400050022885840921795 (by decide) (by decide +kernel))
         (merge
          (checked 12985 12001 6 4717465609990178426750932332613110743121329505542859003104725455357848656228751929297048642308288656 (by decide) (by decide +kernel))
          (checked 12985 12007 6 41868553485146761179269183582747923399791974574308823880826622511702397 (by decide) (by decide +kernel)))))
       (merge
        (merge
         (checked 12985 12013 4 1134148106599985544677186746592528850628860708921341 (by decide) (by decide +kernel))
         (checked 12985 12017 11 473094460923107974016228734979938931302969284051256831539522207902138170934960718125680443444159654068249247212999888473062803018028120036443788218621566 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 12028 8 5331897498119934981294670761324266921963234320430733778273598323433702045470044514430218 (by decide) (by decide +kernel))
         (merge
          (checked 12985 12036 7 33912973036909002070198971810898318058197828978103593214770639952887775100752 (by decide) (by decide +kernel))
          (checked 12985 12043 1 1085568 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem Cfrom12044 : Range 12985 12044 12985 :=
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (checked 12985 12044 9 36097718403417020613716251618075783281968583654737485109834767756398529706539217995552391526894404036496593612588956088659727925911279640889 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12053 2 645852850828943059965 (by decide) (by decide +kernel))
         (checked 12985 12055 8 125256482425980681247937484961696301092640892569249464091663952268382503122965110781 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12063 16 93704962357324233588739683799720908165101887714030789689850437793949320260988479468579809769084264459021943330026376984455621538851663513059070670055418907161112706591929865168730279684690055 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12079 4 25911952223498833870196468583458913930100205060248103725056125 (by decide) (by decide +kernel))
         (checked 12985 12083 5 605813917444671515931725913104569634743546513500159079799025369322173139496679384645541643192278741835963179005 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12088 9 455626435511525772744342313734267967832519371820684383865893144720944197597350884363650533692472585861860106133 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12097 7 481317493035431353458917558844661429128997100233941724537455685618451349512189 (by decide) (by decide +kernel))
         (checked 12985 12104 4 2769856195096355828061241675358205 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12108 3 10216708554354265014189809493 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12111 9 142197304030312653526136727774265913228544074000132826965804965047941986844759095508390702024608884808609927 (by decide) (by decide +kernel))
         (checked 12985 12120 1 795392 (by decide) (by decide +kernel))))))
     (merge
      (merge
       (merge
        (checked 12985 12121 4 19484124225120803428235384323631733748917833418757311776698512 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12125 7 39524371424695303991478448267388316836885226644034676839950076011293166149877061971546622136434307240 (by decide) (by decide +kernel))
         (checked 12985 12132 37 913307459160840171607931999706459106933324101451280469940710876021835503087347800039014045537694911681508792529138330838126601777756128655440942604281106374844068380764492369653502975614007938967993900535226708914514711388591293030037448207551208863797055338033563567549044985479034300639970331592116138479930975074526338574037376456720577948607630874676877010707139665477830929002460924593487926376433151244027002807482497778158401493088765958029804729373040637 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12169 4 638463980844553418136062813856035769799131889391434524818098761599 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12173 17 4214381255868785124932304666863696408553283041317683747997358551262056707253900733453554905513050925579296493409596783763787596296186107754244458196228262218719825879664041707498190845830407009652093 (by decide) (by decide +kernel))
         (checked 12985 12190 15 308880071528059074690267283498167191818558955261960373769582852360630665737977231525081673583420210368892206264914607504826552887155826205092383675996540951318466906576176213576692893336958350690961015831867406188980465729471549999775683 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12205 11 543448678086132180975271295860761491539990067449001236573960485024593874527254002080553097089831864407501471983104370424755155644574 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12216 1 794640 (by decide) (by decide +kernel))
         (checked 12985 12217 13 4299417010747467572001366531293840615304877647083897168843330755764333506014890519329069483126463162217626465853877030724210860771838380159662931725039827624011662076234907698465943677 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12230 13 68491832992499203217676717551043862531775982620213138444591422191651181260413835731806729972089504305501213769662401167923053031104661617405499520985567410088181358040974262260998403 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12243 11 828037596476093099274461885981913416377236803973379309662889464433305162476037338304386913086209714637992023418495074404603956708168925320976673312903 (by decide) (by decide +kernel))
         (checked 12985 12254 40 237195332213278994580904908214608636468723709262938733108451688888745199671005745681576332477353856271477586120145817244000084848702718052909762913137602820971808692434306420011828564962653635401291860152479950046378452062585250404983135292284824109056734420626340201356659202621492014919472911985396174418701978129374560603169033859960375937539276230616086116719775532357300875408071993128573158905418349119391051217255873941385630409711025215391656504977008506361278463971297832814679458810066708181435388583109788777924552691683992918229786883 (by decide) (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (checked 12985 12294 5 131389207156741120098118944625363924399091141896078707790265259258939537667397010283985141635 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12299 34 79583758628640204746067819089747518306176713288036393698545026920543311333900378764431037974247564227651100452946062559211558883719446881053336696840139315443711383277252422830118089627773390297818680767567229659324639826219724305637468234664041033671711336431281144258458602650956291653053945002035496016671398634708750069205907830485821473987690901039535179985334329465266171339421362026881809681919382647438561625449656790239189691110856399935911995437967069231844669515853986895997823179326604031613 (by decide) (by decide +kernel))
         (checked 12985 12333 3 2185105401531276179985183750625150 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12336 7 616654365603910894473652104183795560521194566963332798507444548642975027060077876820187380440738911330718913822608 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12343 11 13074319599314436332024558107169589523442174743307868151394112093912612871750587182326915920426068597544320798915280263655499555071311602169680178448595365609259262 (by decide) (by decide +kernel))
         (checked 12985 12354 2 1193594657598352451 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12356 35 1045445755143150543436104239249219612501512561787766751479515151348352417276973554571383734467586003676345787670584324622715372205441259727196356057764607866270526855771326503769075859147627618084077724882193505602683945227132707984628362896431881091460465930704352280970926269194682545289475918360354868459535146446406546729141552536617546595914291090331547213732879540297521103095050374521339081247986752643240999539053960128567779779001721104 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12391 10 434860542662856145059725588626397199835837333127462057144585833872154363811271592710237698515635125919888 (by decide) (by decide +kernel))
         (checked 12985 12401 24 362169828457633503046539975700007083214352985772813074451172215176937716422807675389229121500146475046481614264029457534662146413875745907522491862736771031039275197341368623055439635955386363550894333497144027192552476229914088764374820641696058957031916997854370185574128498191213432092388073151483605017167869264864714529260886197782820958352 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12425 3 86007558253056777998344492954009085 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12428 32 6309257275242092539809378978531270865833720602608649765109287195368290604682911500657968535613478565027453252072385144427245439228218643718086790193461370747285771126454657438884051795197885093764461918925136321266242763985672787079196234324094582282232817383965542738642697845974915460647633335800187644769275295284637159406653194645390676053894519709656637820179973481266578693483285367759125 (by decide) (by decide +kernel))
         (checked 12985 12460 3 817214943578119624645929080493611781708527004408239251402 (by decide) (by decide +kernel))))))
     (merge
      (merge
       (merge
        (checked 12985 12463 3 34078958597671340946243709 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12466 22 19036139933969045660316033149695809247167247409298205478705869509368358588767939260129249169403552451826251355936266866691537175470354342692109192650308518766497390937102196704253414281432334451517685840538300989147376940307319448505740970224760471702281716924585358511319786363085137091 (by decide) (by decide +kernel))
         (checked 12985 12488 6 92425442618321833058965888286755768209324646677 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12494 4 40640352291411258260564165127041010980307134514270417987398777006914876974047491 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12498 3 480475516859347479842387930179 (by decide) (by decide +kernel))
         (checked 12985 12501 4 16119954568788337922047317976828096656 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12505 24 3521594791345932428991669737505001863050622786635592853463100236698670101110765923191607550038273778321183858683424279584869509455066308331982910543254057729911629631256913244745672134323317451278616671131805660501508782259358227055643739859641099301106196283166685875151091055737853 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12529 1 1060992 (by decide) (by decide +kernel))
         (checked 12985 12530 5 21850038505047410640070969060170782222511443669253628163 (by decide) (by decide +kernel))))
       (merge
        (merge
         (checked 12985 12535 5 2777880151384378028442803398292398441008413949 (by decide) (by decide +kernel))
         (checked 12985 12540 12 203328543269199931983613426857770313852180021633461391359417660755631978700895697791557216293221203980436300187525251941405800391730707359563571299696543621458537249143669546995590271 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 12552 4 52807630345854902425216711907140539940912427442173 (by decide) (by decide +kernel))
         (checked 12985 12556 10 6469043723151397570035896400502756364114736560563153073425940216196485856862770591137313538183746249675203381683381787503184598243135608912227024784 (by decide) (by decide +kernel))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (checked 12985 12566 1 8451 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12567 6 359534466349164919841465674787136107910942396569592895155423932304913669025165447 (by decide) (by decide +kernel))
         (checked 12985 12573 28 2897324288039727358648813829882599596671162989425240142825324418188984097552544893732128820556123604561059083850086061215131970367432772509375250716281408979941996871823156681850401478216223705658513656727001199308904770357676608553610218361059054763505682444970571212072318465518141668543469058810012148827461831906040685125900118365439445180413 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12601 5 169852935730877703197021864947421940323477542537277584 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12606 1 16593998628081664417079299 (by decide) (by decide +kernel))
         (checked 12985 12607 7 37130489993359075033260608322681233817116367908694454557201120168993047287322885149904215700517883310260349 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12614 11 77519282861354621834243765578359273003208099565209291922941185788211178363874329341808569912513429940011695208072144354224407337945490401186221924611 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12625 6 166073429902453472246507919260669182407333354525490054600405467002911614 (by decide) (by decide +kernel))
         (checked 12985 12631 5 46470475673891439174160942986327768420496 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12636 2 1166573093056102224 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12638 10 1636521068670785379760646707515566973679527720190789071248361448960054346440009818216577845436675 (by decide) (by decide +kernel))
         (checked 12985 12648 6 645439673201275739178110004624230557090581552288578532760198325013 (by decide) (by decide +kernel))))))
     (merge
      (merge
       (merge
        (checked 12985 12654 12 857145842232154902807244909623563948447270400182175178874035596571950010823645652962707608173388947767572236219240587720108309345339911387276855369686883443956264079231464083986190219087347523 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12666 1 788856643 (by decide) (by decide +kernel))
         (checked 12985 12667 5 2882906559305901616933872071701128057493737038334 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12672 12 2515065998843447858104506076835668173822430418921694983089370570477247020724591339875214017936827128589184226716151940872763533559904526190794807266293215344944791954601025821885234606649213 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12684 1 794624 (by decide) (by decide +kernel))
         (checked 12985 12685 5 4235510751367272172332588217882422087262205 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12690 5 28490492768087923110329024447168512158771204015272061697025387143876062275 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12695 1 13078656 (by decide) (by decide +kernel))
         (checked 12985 12696 9 620353924703345677891192471076370716157170266121936057633921062284527471436818712723289852542667950930063501746666456505656812270352739699745023016784 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12705 8 5484364946980886185826157229331633525441269169047057752481042893088262729875 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12713 1 813703165 (by decide) (by decide +kernel))
         (checked 12985 12714 20 60771298605439797533689766032759107239058459968974234090111748900813846595620535849728520964522033634670905941101086997239304757605595525472131141617448593757453977288711253221356384126555650161414313603650963839749135275592298726540995029391688780761015043 (by decide) (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (checked 12985 12734 2 9900024688998883587 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12736 15 831403231331147699852968396401882059785496594591169166685709362957900389610103859429690998998319847037882377206938795038832703129911559162798523128439456338433189747905930267973585597291111080545909940728106402456336 (by decide) (by decide +kernel))
         (checked 12985 12751 11 83343251867725551617710100689605147709428956519966782102364120742351860996444591772953543959014315703657542965327820720287867237278081305882119226011625234576 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12762 2 1193594845443030851 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12764 7 591507014304175961090856282777903697037984893776263388972491326656478598557290176359895695937409890188799 (by decide) (by decide +kernel))
         (checked 12985 12771 9 321656546379368709298369610988690832862648241875607416905999020809250848604778779906498786128919651520127746837858242302087 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12780 1 795392 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12781 11 58920897133491717338197266282699753738373202616855470232120470966642102082671871245762868355171339808014689382544 (by decide) (by decide +kernel))
         (checked 12985 12792 17 6915131840800025300843296464624896453432357258168712870501628642533515426999484193200957643125471714988268373000292987762490424061985024218564170383307800647049732079623793384617171074086577406 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12809 31 72000105506668148974270912362521739018651918129044118726920300997020920172722140471680201832540162063165633152371740344500930899656107059399152700720696781871032076548514725014027269639028093921023269342843051155599940276441173587629964223506757529243085460424405136381949391150815410679941315570084039983026811941614740562504538625556456525897412954809807020374998240939017332977477926388098324287991967 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12840 1 62956599409734785011623677653950400 (by decide) (by decide +kernel))
         (checked 12985 12841 23 112740001159121364746289060724882741050808394483332164854501418795176252516895082680451178500044114174022345423558340356511710555613667093246989188877338683805961503897165484682254797980170891551142350955237587792331397467327143595778760111360293678416655539605994064207428071070127482370809330257637520 (by decide) (by decide +kernel))))))
     (merge
      (merge
       (merge
        (checked 12985 12864 11 1901728849988682107218487046926587362250205306100646779668681749198510148421998133536816242142555584579834829276323586585642388959291214812073099401793703306853939621247 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12875 1 516245114956058752 (by decide) (by decide +kernel))
         (checked 12985 12876 12 4248611938534561334891181865641995533495328683938955279019283836543756742962768648056085699097782858384797882981875174402113560464 (by decide) (by decide +kernel))))
       (merge
        (checked 12985 12888 3 334781105900575433618790822829909 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12891 21 278259442192061071067612753477465549032011865357704504428107473407407092646103419686326911644833603549905643188459291965203227391487997874093420198153288936444395493787819640236275291393143154334406411936876748237735416775750358600239952169175087976999049926525259958379930226823 (by decide) (by decide +kernel))
         (checked 12985 12912 40 10938221112098810672744457208481700408771450717721739669221503354775587201465632366390302182265506593857644430063360851921506364449376348998785755611466048711114132761893094305479638858975759875823207903467150767424979268510454217211354815333432220449419249421912154540098798092024365015097645030593192525368179028479725884927419553479448583404674316546835686516009899181755763863569455323286130400020168194917541834749847406121864367117391424097322883915097590176180854202311481 (by decide) (by decide +kernel)))))
      (merge
       (merge
        (checked 12985 12952 2 688887045468032452590970384250366 (by decide) (by decide +kernel))
        (merge
         (checked 12985 12954 1 14950403 (by decide) (by decide +kernel))
         (checked 12985 12955 6 4536657995400733969666157316694445304792987901949949 (by decide) (by decide +kernel))))
       (merge
        (merge
         (checked 12985 12961 3 682511123376624085512336 (by decide) (by decide +kernel))
         (checked 12985 12964 3 13320239092624668363601571880778 (by decide) (by decide +kernel)))
        (merge
         (checked 12985 12967 6 297304181679990889758764195136562715052168673606615708157 (by decide) (by decide +kernel))
         (checked 12985 12973 12 9690870732772486462805081056692625089651359430895194921237135401811737135415963166659101813488206229252071192659576207165690110510029296813010350973 (by decide) (by decide +kernel)))))))))

theorem Call : Range 12985 1 12985 :=
  (merge
   (merge
    (merge
     Cfrom1
     Cfrom1291)
    (merge
     Cfrom2726
     (merge
      Cfrom4088
      Cfrom5263)))
   (merge
    (merge
     Cfrom6601
     Cfrom7805)
    (merge
     Cfrom9207
     (merge
      Cfrom10410
      Cfrom12044))))

end Cami

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210650.main) := by
  intro h
  obtain ⟨k, hk, hlt, hp⟩ := h 12985 (by decide)
  exact Cami.Call k hk hlt hp
