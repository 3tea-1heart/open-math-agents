import OMAReductions.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a039824.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a039824.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →     (P n).coeff k = (P n).coeff (k+1) →     ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

/-!
# No adjacent ties for 301 ≤ n ≤ 600

For Stephan's conjecture in OEIS A039824, prove that all neighboring
coefficients up to degree n²−5 are different. The exact integer values
are unnecessary. We compute residues modulo 2^30 in 40-bit fields. At
most 601 summands contribute to a field, which prevents carries.

The xor of a row and the same row displaced by one field compares all
neighbors simultaneously. After adding 2^30−1 in each tested field,
bit 30 marks a nonzero difference. The last five degrees are omitted.
The finite computation is reduced in the Lean kernel.

Statement by @Dugongue. Reductions by @frido22, @HBreitkreutz, @csjune,
and @walterreade. The definitions through encode and the lane lemmas
through encode_eq adapt the positional recurrence by @mjkang-estrella
with a different field width, residue modulus and range (Apache 2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/99e1bb223a7989f78acbed73bbdb5514c59885d3/proofs/oeis-a039824.R1.H2.R1.H1.R1.H1.lean

The same comparison proves the sibling with lower bound (n²+35)/4
(https://lefttosolve.com/r/170034). Here the lower bound is (n²+n+9)/3.
-/

namespace Adjacent39824Third
open Finset Polynomial

def B : ℕ := 1099511627776
def M : ℕ := 1073741824

def span (m : ℕ) := 1 <<< (40*m)
def ones (m : ℕ) := (span m - 1) / (B - 1)
def trunc (x m : ℕ) := x &&& (ones m * (M - 1))
def step (n x : ℕ) :=
  trunc (x + ((((x <<< (80*n)) - x) / (B*B-1)) <<< 40)) (n*n+1)
def encode : ℕ → ℕ
  | 0 => 1
  | n+1 => step (n+1) (encode n)

/-- Each field of the xor is nonzero precisely when the adjacent residues differ.
Adding M-1 then sets bit 30 in that field. -/
def distinct (x n : ℕ) : Bool :=
  let u := ones (n*n-5)
  let bit := u * M
  decide ((((x ^^^ (x >>> 40)) + u * (M-1)) &&& bit) = bit)

def verify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, x => distinct x n && verify k (n+1) (step (n+1) x)

def lane (x i : ℕ) := x / B^i % B
lemma bb : B = 2^40 := by decide
lemma mm : M = 2^30 := by decide
lemma b1 : 1 < B := by decide
lemma bp : 0 < B := by decide
lemma mp : 0 < M := by decide
lemma span_eq (i : ℕ) : span i = B^i := by
  rw [span,Nat.shiftLeft_eq,one_mul,bb,pow_mul]

lemma lane_z (x : ℕ) : lane x 0 = x%B := by simp [lane]
lemma lane_s (x i : ℕ) : lane x (i+1) = lane (x/B) i := by
  rw [lane,lane,pow_succ',Nat.div_div_eq_div_mul]

lemma lane_lt (x i : ℕ) : lane x i < B := Nat.mod_lt _ bp
lemma zero_lane (i : ℕ) : lane 0 i = 0 := by simp [lane]
lemma lane_up (x d i : ℕ) :
    lane (x <<< (40*d)) i = if d ≤ i then lane x (i-d) else 0 := by
  rw [Nat.shiftLeft_eq,pow_mul,← bb]
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,lane,lane,pow_add,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (pow_pos bp _)]
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ d by omega)
    rw [lane,pow_add,pow_succ',show x * (B * B ^ i * B ^ j) = B ^ i * (x * B ^ j * B) by ring,
      Nat.mul_div_cancel_left _ (pow_pos bp _),Nat.mul_mod_left]
lemma lane_down (x d i : ℕ) :
    lane (x >>> (40*d)) i = lane x (i+d) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,← bb,lane,Nat.div_div_eq_div_mul,lane,
    add_comm i d,pow_add]

lemma lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  simp only [lane,bb,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
lemma lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  simp only [lane,bb,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

lemma lane_plus {x y : ℕ} (h : ∀ j, lane x j + lane y j < B) (i : ℕ) :
    lane (x+y) i = lane x i + lane y i := by
  induction i generalizing x y with
  | zero =>
    simp only [lane_z]
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by simpa [lane_z] using h 0 : x%B + y%B < B)]
  | succ i ih =>
    rw [lane_s,lane_s,lane_s]
    have e : (x+y)/B = x/B + y/B := by
      have t := h 0
      rw [lane_z,lane_z] at t
      have eq : x+y = (x%B+y%B)+B*(x/B+y/B) := by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [eq,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt t,zero_add]
    rw [e,ih (fun j => by simpa only [lane_s] using h (j+1))]

lemma lane_scale {x a : ℕ} (h : ∀ j, lane x j * a < B) (i : ℕ) :
    lane (x*a) i = lane x i * a := by
  induction i generalizing x with
  | zero =>
    have t := h 0
    rw [lane_z] at t
    rw [lane_z,lane_z,← Nat.mod_eq_of_lt t, Nat.mod_mul_mod]
  | succ i ih =>
    have t := h 0
    rw [lane_z] at t
    have e : x*a = x%B*a+B*(x/B*a) := by
      rw [← mul_assoc,← add_mul,Nat.mod_add_div]
    rw [e,lane_s,lane_s,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt t,zero_add]
    exact ih (fun j => by simpa only [lane_s] using h (j+1))

lemma lane_sum {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ j, (∑ a ∈ s, lane (f a) j) < B) (i : ℕ) :
    lane (∑ a ∈ s, f a) i = ∑ a ∈ s, lane (f a) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [zero_lane]
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have z := ih (fun j => by have := h j; omega)
    rw [lane_plus (fun j => by rw [z]; exact h j),z]

lemma rep (n : ℕ) : ones n * (B-1) + 1 = B^n := by
  have g : (∑ i ∈ range n, B^i)*(B-1) + 1 = B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub (B^n),mul_one,pow_succ]
      have := Nat.le_mul_of_pos_right (B^n) bp
      omega
  unfold ones
  rw [span_eq,← g,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by have := b1; omega : 0 < B-1)]

lemma ones_s (n : ℕ) : ones (n+1) = 1+B*ones n := by
  apply Nat.eq_of_mul_eq_mul_right (by have := b1; omega : 0 < B-1)
  have a := rep (n+1)
  rw [pow_succ',← rep n,mul_add,mul_one] at a
  rw [add_mul,one_mul,mul_assoc]
  have := b1
  omega

lemma lane_ones (m i : ℕ) : lane (ones m) i = if i < m then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [ones,span,zero_lane]
  | succ m ih =>
    rw [ones_s]
    cases i with
    | zero => simp [lane_z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b1]
    | succ i =>
      rw [lane_s,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt b1,zero_add,ih]
      simp

lemma lane_rep {a : ℕ} (ha : a < B) (m i : ℕ) :
    lane (ones m * a) i = if i < m then a else 0 := by
  rw [lane_scale (fun j => by rw [lane_ones]; split <;> simp [ha,bp]),lane_ones]
  split <;> simp

lemma lane_trunc (x m i : ℕ) :
    lane (trunc x m) i = if i < m then lane x i % M else 0 := by
  rw [trunc,lane_and,lane_rep (by decide : M-1 < B)]
  split
  · rw [mm,Nat.and_two_pow_sub_one_eq_mod]
  · rw [Nat.and_zero]
open OMA.S_oeis_a039824

lemma stair (x n : ℕ) :
    ((((x <<< (80*n)) - x) / (B*B-1)) <<< 40) =
      ∑ j ∈ range n, x <<< (40*(2*j+1)) := by
  have a : (∑ j ∈ range n, x * (B*B)^j)*(B*B-1) + x = x*(B*B)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub (x*(B*B)^n),mul_one,pow_succ,← mul_assoc x ((B*B)^n) (B*B)]
      have := Nat.le_mul_of_pos_right (x*(B*B)^n) (Nat.mul_pos bp bp)
      omega
  have v : 2^80 = B * B := by decide
  rw [Nat.shiftLeft_eq x,pow_mul,v,← a,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by decide : 0 < B*B-1),Nat.shiftLeft_eq,← bb,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.shiftLeft_eq,pow_mul,← bb,pow_succ,pow_mul,sq,mul_assoc]

lemma prod_coeff (n i : ℕ) :
    (P (n+1)).coeff i = (P n).coeff i +
      ∑ j ∈ range (n+1), if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0 := by
  rw [P,prod_Icc_succ_top (by omega : 1 ≤ n+1),mul_add,mul_one,Finset.mul_sum,
    coeff_add,finsetSum_coeff]
  simp only [coeff_mul_X_pow',P]

lemma outside (n i : ℕ) (h : n*n < i) : (P n).coeff i = 0 := by
  induction n generalizing i with
  | zero =>
    simp [P,coeff_one,show i ≠ 0 by omega]
  | succ n ih =>
    rw [prod_coeff,ih i (by nlinarith),zero_add]
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    split
    · exact ih _ (by rw [show (n+1)*(n+1) = n*n+2*n+1 by ring] at h; omega)
    · rfl

lemma encode_eq {n : ℕ} (hn : n ≤ 600) (i : ℕ) :
    lane (encode n) i = (P n).coeff i % M := by
  induction n generalizing i with
  | zero =>
    rw [encode]
    by_cases e : i = 0
    · subst i; simp [lane_z,P,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt (show 1 < M by decide)]
    · have t := Nat.pow_lt_pow_right b1 (show 0 < i by omega)
      rw [pow_zero] at t
      simp [lane,Nat.div_eq_of_lt t,outside 0 i (by omega)]
  | succ n ih =>
    have a := ih (by omega : n ≤ 600)
    let f : ℕ → ℕ := fun j => encode n <<< (40*(2*j+1))
    have b (i : ℕ) : (∑ j ∈ range (n+1), lane (f j) i) ≤ (n+1)*M := by
      rw [← Nat.nsmul_eq_mul, ← card_range (n+1),← sum_const,card_range]
      apply sum_le_sum
      intro j _
      unfold f
      rw [lane_up,a]
      split
      · exact (Nat.mod_lt _ mp).le
      · omega
    have t : M + (n+1)*M < B := by unfold B M; omega
    have c := lane_sum (range (n+1)) f (fun i => by have := b i; omega)
    have h (i : ℕ) : lane (encode n) i + lane (∑ j ∈ range (n+1), f j) i < B := by
      rw [a,c]
      have := b i
      have := Nat.mod_lt ((P n).coeff i) mp
      omega
    rw [encode,step,lane_trunc]
    split
    · rw [stair,lane_plus h,c,a,prod_coeff,Nat.mod_add_mod]
      have z := Finset.sum_nat_mod (range (n+1)) M
        (fun j => if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0)
      rw [← Nat.add_mod_mod, ← Nat.add_mod_mod ((P n).coeff i)
        (∑ j ∈ range (n+1), if 2*j+1 ≤ i then (P n).coeff (i-(2*j+1)) else 0) M,z]
      congr 3
      apply sum_congr rfl
      intro j _
      unfold f
      rw [lane_up,a]
      split <;> simp
    · rw [outside _ _ (by omega),Nat.zero_mod]

theorem distinct_sound {n k : ℕ} (hn : n ≤ 600) (hk : k < n*n-5)
    (ok : distinct (encode n) n = true) :
    (P n).coeff k ≠ (P n).coeff (k+1) := by
  let x := encode n
  let z := x ^^^ (x >>> (40*1))
  let l := n*n-5
  have test : ((z + ones l * (M-1)) &&& (ones l * M)) = ones l * M :=
    of_decide_eq_true ok
  have val (i : ℕ) : lane z i =
      ((P n).coeff i % M) ^^^ ((P n).coeff (i+1) % M) := by
    unfold z x
    rw [lane_xor, lane_down, encode_eq hn, encode_eq hn]
  have add (i : ℕ) : lane z i + lane (ones l * (M-1)) i < B := by
    have bound : lane z i < M := by
      rw [val, mm]
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [lane_rep (by decide : M-1 < B)]
    split <;> unfold M B at * <;> omega
  intro eq
  have zero : lane z k = 0 := by rw [val, eq, Nat.xor_self]
  have chk : lane ((z + ones l * (M-1)) &&& (ones l * M)) k = lane (ones l * M) k :=
    congrArg (fun t => lane t k) test
  have lt : k < l := hk
  rw [lane_and, lane_plus add, zero, zero_add, lane_rep (by decide : M-1 < B),
    lane_rep (by decide : M < B), if_pos lt, if_pos lt] at chk
  exact (by decide : (M-1) &&& M ≠ M) chk

theorem verify_sound {n len : ℕ} (ok : verify len n (encode n) = true) :
    ∀ i, n ≤ i → i < n+len → distinct (encode i) i = true := by
  induction len generalizing n with
  | zero => intro i lo hi; omega
  | succ len ih =>
    rw [verify, Bool.and_eq_true] at ok
    intro i lo hi
    rcases lo.eq_or_lt with e | lt
    · exact e ▸ ok.1
    · exact ih (n := n+1) ok.2 i (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : verify 300 301 (encode 301) = true := by decide +kernel

theorem no_tie {n k : ℕ} (lo : 300 < n) (hi : n ≤ 600) (hk : k < n^2-5) :
    (P n).coeff k ≠ (P n).coeff (k+1) := by
  apply distinct_sound hi (by rwa [← sq])
  exact verify_sound checked n lo (by omega)

end Adjacent39824Third

theorem OMA.solution : OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k lo hi _ _ upper eq
  have h : n+6 ≤ n^2 := by nlinarith
  exact (Adjacent39824Third.no_tie lo hi (by omega) eq).elim
