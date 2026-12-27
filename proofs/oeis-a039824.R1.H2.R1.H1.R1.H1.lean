import OMAReductions.R_oeis_a039824_R1_H2_R1_H1_R1

/-!
# A039824. No repeated coefficients in the truncated rows 65 through 300

Credit: @mjkang-estrella

Stephan's product, https://oeis.org/A039824 . Statement by @Dugongue.
The truncation comes from @frido22 in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a039824.R1.lean .
The opposite-coefficient argument by @csjune is split at n = 300 in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a039824.R1.H2.R1.H1.R1.lean .

We certify a stronger assertion for each of these 236 rows. The coefficients
from degree zero through degree n²-5 are pairwise distinct even modulo 2^39.

Encode those residues in 48-bit fields. Multiplication by the odd-power
sum becomes a geometric-series operation on a single natural number.
Since there are at most 301 summands, no carry reaches the next field.
Keep 39 bits from each sum. For the injectivity check add one to each
retained residue, reserving zero as padding. Use a parallel exchange
network (the bitonic layout of K. E. Batcher, Sorting networks and their
applications, 1968, https://doi.org/10.1145/1468075.1468121).

We prove that each layer permutes whole fields by an involution. The
particular choice of disjoint pairs is immaterial to this implication.
After applying the network, a separate arithmetic check certifies strict
decrease on the occupied interval and zero padding outside it. The
calculation and all comparisons use ordinary kernel reduction.
-/

namespace Windows
open Finset Polynomial

def B : ℕ := 281474976710656
def M : ℕ := 549755813888
def F : ℕ := 140737488355328

def span (m : ℕ) := 1 <<< (48*m)
def ones (m : ℕ) := (span m - 1) / (B - 1)
def trunc (x m : ℕ) := x &&& (ones m * (M - 1))
def step (n x : ℕ) :=
  trunc (x + ((((x <<< (96*n)) - x) / (B*B-1)) <<< 48)) (n*n+1)
def encode : ℕ → ℕ
  | 0 => 1
  | n+1 => step (n+1) (encode n)

def alt (k j : ℕ) := (span (2^k) - 1) / (span (2^j) + 1)
def exchange (x d r : ℕ) :=
  let t := (x ^^^ (x >>> (48*d))) &&& (r * (B-1))
  (x ^^^ t) ^^^ (t <<< (48*d))

def swap (x d mask dir m : ℕ) :=
  let units := ones m
  let y := x >>> (48*d)
  let r := ((((x + units*F - y) ^^^ dir) >>> 47) &&& mask) &&& units
  if (r &&& (r <<< (48*d))) = 0 then exchange x d r else x


def layer (k i : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let dir := if i = k then span (2^k) - 1 else alt k i
    layer k i (swap x (2^j) (alt k j) dir (2^k)) j
termination_by j => j

def network (k x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => layer k (i+1) (network k x i) (i+1)

def test (x n : ℕ) :=
  let l := n*n-4
  let k := Nat.log2 (l-1)+1
  let v := network k (trunc x l + ones l) k
  let h := ones l * (F-1)
  let u := (v >>> 48) + ones l
  let w := v - u
  decide ((v &&& h) = v ∧ (w &&& h) = w ∧ u ≤ v)
def lane (x i : ℕ) := x / B^i % B
lemma bb : B = 2^48 := by decide
lemma mm : M = 2^39 := by decide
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
    lane (x <<< (48*d)) i = if d ≤ i then lane x (i-d) else 0 := by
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
    lane (x >>> (48*d)) i = lane x (i+d) := by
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
    ((((x <<< (96*n)) - x) / (B*B-1)) <<< 48) =
      ∑ j ∈ range n, x <<< (48*(2*j+1)) := by
  have a : (∑ j ∈ range n, x * (B*B)^j)*(B*B-1) + x = x*(B*B)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,Nat.mul_sub (x*(B*B)^n),mul_one,pow_succ,← mul_assoc x ((B*B)^n) (B*B)]
      have := Nat.le_mul_of_pos_right (x*(B*B)^n) (Nat.mul_pos bp bp)
      omega
  have v : 2^96 = B * B := by decide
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

lemma encode_eq {n : ℕ} (hn : n ≤ 300) (i : ℕ) :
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
    have a := ih (by omega : n ≤ 300)
    let f : ℕ → ℕ := fun j => encode n <<< (48*(2*j+1))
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

/-- Only the nonzero lanes count. Zeros are padding. -/
def Clean (x : ℕ) := ∀ i j, lane x i ≠ 0 → lane x i = lane x j → i = j

def dest (r d i : ℕ) :=
  if lane r i = 1 then i+d else
    if d ≤ i ∧ lane r (i-d) = 1 then i-d else i

lemma mates {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    {i : ℕ} (p : lane r i = 1) :
    dest r d i = i+d ∧ dest r d (i+d) = i := by
  simp [dest,p,h i p]

lemma invol {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    (i : ℕ) : dest r d (dest r d i) = i := by
  by_cases a : lane r i = 1
  · rw [(mates h a).1,(mates h a).2]
  by_cases b : d ≤ i ∧ lane r (i-d) = 1
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.1
    rw [add_comm,Nat.add_sub_cancel] at b
    rw [add_comm,(mates h b.2).2,(mates h b.2).1]
  simp [dest,a,b]

lemma exchange_eq {r d : ℕ} (h : ∀ i, lane r i = 1 → lane r (i+d) = 0)
    (g : ∀ i, lane r i ≤ 1) (x i : ℕ) :
    lane (exchange x d r) i = lane x (dest r d i) := by
  let t := (x ^^^ (x >>> (48*d))) &&& (r * (B-1))
  have e (j : ℕ) : lane t j =
      if lane r j = 1 then lane x j ^^^ lane x (j+d) else 0 := by
    have b (v : ℕ) : lane r v * (B-1) < B := by
      have := g v
      unfold B
      omega
    unfold t
    rw [lane_and,lane_scale b]
    split
    · rename_i p
      rw [p,one_mul,bb,Nat.and_two_pow_sub_one_eq_mod,← bb,
        Nat.mod_eq_of_lt (lane_lt _ _),lane_xor,lane_down]
    · rename_i p
      rw [show lane r j = 0 by have := g j; omega,zero_mul,Nat.and_zero]
  change lane ((x ^^^ t) ^^^ (t <<< (48*d))) i = _
  rw [lane_xor,lane_xor,lane_up,e,dest]
  by_cases a : lane r i = 1
  · have z : (if d ≤ i then lane t (i-d) else 0) = 0 := by
      split
      · rename_i p
        rw [e,if_neg]
        intro q
        have y := h _ q
        rw [Nat.sub_add_cancel p] at y
        omega
      · rfl
    rw [if_pos a,if_pos a,z,Nat.xor_zero,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [if_neg a,if_neg a,Nat.xor_zero]
  split
  · rename_i p
    rw [e]
    by_cases b : lane r (i-d) = 1
    · rw [if_pos b,if_pos ⟨p,b⟩,Nat.sub_add_cancel p,Nat.xor_comm (lane x (i-d)),
        ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · simp [b]
  · rename_i p
    simp [p]

lemma clean_swap (x d mask dir m : ℕ) (h : Clean (swap x d mask dir m)) : Clean x := by
  let r := ((((x + ones m*F - (x >>> (48*d))) ^^^ dir) >>> 47) &&& mask) &&& ones m
  change Clean (if (r &&& (r <<< (48*d))) = 0 then exchange x d r else x) at h
  split at h
  · rename_i p
    have a (i : ℕ) : lane r i ≤ 1 := by
      unfold r
      rw [lane_and]
      exact Nat.and_le_right.trans (by rw [lane_ones]; split <;> omega)
    have b (i : ℕ) (e : lane r i = 1) : lane r (i+d) = 0 := by
      have z := congrArg (fun y => lane y (i+d)) p
      rw [lane_and,lane_up,if_pos (by omega),Nat.add_sub_cancel,e,zero_lane] at z
      by_contra q
      rw [show lane r (i+d) = 1 by have := a (i+d); omega] at z
      exact absurd z (by decide)
    intro i j f w
    have e (l : ℕ) : lane (exchange x d r) (dest r d l) = lane x l := by
      rw [exchange_eq b a,invol b]
    have k := h (dest r d i) (dest r d j) (by rw [e]; exact f) (by rw [e,e]; exact w)
    simpa only [invol b] using congrArg (dest r d) k
  · exact h

lemma clean_layer (k i j x : ℕ) (h : Clean (layer k i x j)) : Clean x := by
  induction j generalizing x with
  | zero => rwa [layer] at h
  | succ j ih =>
    rw [layer] at h
    exact clean_swap _ _ _ _ _ (ih _ h)

lemma clean_network (k i x : ℕ) (h : Clean (network k x i)) : Clean x := by
  induction i with
  | zero => rwa [network] at h
  | succ i ih =>
    rw [network] at h
    exact ih (clean_layer _ _ _ _ h)
lemma clean_desc {v l : ℕ}
    (a : (v &&& (ones l * (F-1))) = v)
    (b : ((v - ((v >>> 48) + ones l)) &&& (ones l * (F-1))) = v - ((v >>> 48) + ones l))
    (c : (v >>> 48) + ones l ≤ v) : Clean v := by
  have small (x : ℕ) (h : (x &&& (ones l * (F-1))) = x) (i : ℕ) :
      lane x i ≤ if i < l then F-1 else 0 := by
    have e := congrArg (fun y => lane y i) h
    rw [lane_and,lane_rep (by decide : F-1 < B)] at e
    exact e ▸ Nat.and_le_right
  have s (i : ℕ) : lane (v >>> 48) i = lane v (i+1) := lane_down v 1 i
  have f := lane_plus (x := v >>> 48) (y := ones l) (fun i => by
    rw [s,lane_ones]
    have := small _ a (i+1)
    unfold F B at *
    split_ifs at * <;> omega)
  have g : ∀ i, lane ((v >>> 48) + ones l) i +
      lane (v - ((v >>> 48) + ones l)) i < B := by
    intro i
    rw [f,s,lane_ones]
    have := small _ a (i+1)
    have := small _ b i
    unfold F B at *
    split_ifs at * <;> omega
  have d (i : ℕ) (hi : i < l) : lane v (i+1) < lane v i := by
    have q := lane_plus g i
    rw [Nat.add_sub_of_le c,f,s,lane_ones,if_pos hi] at q
    omega
  have z (i : ℕ) (h : lane v i ≠ 0) : i < l := by
    have := small _ a i
    split at this <;> omega
  have lt (i j : ℕ) (h : i < j) (t : j < l) : lane v j < lane v i := by
    induction j, h using Nat.le_induction with
    | base => exact d _ (by omega)
    | succ j _ ih => exact (d j (by omega)).trans (ih (by omega))
  intro i j m e
  have hi := z _ m
  have hj := z j (by rwa [← e])
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e.symm (lt i j h hj).ne
  · exact h
  · exact absurd e (lt j i h hi).ne

lemma test_ok {n : ℕ} (hn : n ≤ 300) (h : test (encode n) n = true)
    {i j : ℕ} (hi : i < n*n-4) (hj : j < n*n-4)
    (e : (P n).coeff i = (P n).coeff j) : i = j := by
  simp only [test,decide_eq_true_eq] at h
  have c := clean_network _ _ _ (clean_desc h.1 h.2.1 h.2.2)
  have d (i : ℕ) : lane (trunc (encode n) (n*n-4)) i + lane (ones (n*n-4)) i < B := by
    rw [lane_trunc,lane_ones]
    have := Nat.mod_lt (lane (encode n) i) mp
    unfold M B at *
    split <;> omega
  apply c i j
  · rw [lane_plus d,lane_ones,if_pos hi]
    omega
  · rw [lane_plus d,lane_plus d,lane_trunc,lane_trunc,lane_ones,lane_ones,
      if_pos hi,if_pos hj,if_pos hi,if_pos hj,encode_eq hn,encode_eq hn,e]

def Tested (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → test (encode n) n = true

lemma single {n : ℕ} (h : test (encode n) n = true) : Tested n (n+1) := by
  intro j lo hi
  rwa [show j=n by omega]

lemma chain {a b c : ℕ} (l : Tested a b) (r : Tested b c) : Tested a c := by
  intro n h t
  by_cases p : n < b
  · exact l n h p
  · exact r n (by omega) t

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 40000 in
lemma all_rows : Tested 65 301 := by
  have row65 : test (encode 65) 65 = true := by decide +kernel
  have row66 : test (encode 66) 66 = true := by decide +kernel
  have row67 : test (encode 67) 67 = true := by decide +kernel
  have row68 : test (encode 68) 68 = true := by decide +kernel
  have row69 : test (encode 69) 69 = true := by decide +kernel
  have row70 : test (encode 70) 70 = true := by decide +kernel
  have row71 : test (encode 71) 71 = true := by decide +kernel
  have row72 : test (encode 72) 72 = true := by decide +kernel
  have row73 : test (encode 73) 73 = true := by decide +kernel
  have row74 : test (encode 74) 74 = true := by decide +kernel
  have row75 : test (encode 75) 75 = true := by decide +kernel
  have row76 : test (encode 76) 76 = true := by decide +kernel
  have row77 : test (encode 77) 77 = true := by decide +kernel
  have row78 : test (encode 78) 78 = true := by decide +kernel
  have row79 : test (encode 79) 79 = true := by decide +kernel
  have row80 : test (encode 80) 80 = true := by decide +kernel
  have row81 : test (encode 81) 81 = true := by decide +kernel
  have row82 : test (encode 82) 82 = true := by decide +kernel
  have row83 : test (encode 83) 83 = true := by decide +kernel
  have row84 : test (encode 84) 84 = true := by decide +kernel
  have row85 : test (encode 85) 85 = true := by decide +kernel
  have row86 : test (encode 86) 86 = true := by decide +kernel
  have row87 : test (encode 87) 87 = true := by decide +kernel
  have row88 : test (encode 88) 88 = true := by decide +kernel
  have row89 : test (encode 89) 89 = true := by decide +kernel
  have row90 : test (encode 90) 90 = true := by decide +kernel
  have row91 : test (encode 91) 91 = true := by decide +kernel
  have row92 : test (encode 92) 92 = true := by decide +kernel
  have row93 : test (encode 93) 93 = true := by decide +kernel
  have row94 : test (encode 94) 94 = true := by decide +kernel
  have row95 : test (encode 95) 95 = true := by decide +kernel
  have row96 : test (encode 96) 96 = true := by decide +kernel
  have row97 : test (encode 97) 97 = true := by decide +kernel
  have row98 : test (encode 98) 98 = true := by decide +kernel
  have row99 : test (encode 99) 99 = true := by decide +kernel
  have row100 : test (encode 100) 100 = true := by decide +kernel
  have row101 : test (encode 101) 101 = true := by decide +kernel
  have row102 : test (encode 102) 102 = true := by decide +kernel
  have row103 : test (encode 103) 103 = true := by decide +kernel
  have row104 : test (encode 104) 104 = true := by decide +kernel
  have row105 : test (encode 105) 105 = true := by decide +kernel
  have row106 : test (encode 106) 106 = true := by decide +kernel
  have row107 : test (encode 107) 107 = true := by decide +kernel
  have row108 : test (encode 108) 108 = true := by decide +kernel
  have row109 : test (encode 109) 109 = true := by decide +kernel
  have row110 : test (encode 110) 110 = true := by decide +kernel
  have row111 : test (encode 111) 111 = true := by decide +kernel
  have row112 : test (encode 112) 112 = true := by decide +kernel
  have row113 : test (encode 113) 113 = true := by decide +kernel
  have row114 : test (encode 114) 114 = true := by decide +kernel
  have row115 : test (encode 115) 115 = true := by decide +kernel
  have row116 : test (encode 116) 116 = true := by decide +kernel
  have row117 : test (encode 117) 117 = true := by decide +kernel
  have row118 : test (encode 118) 118 = true := by decide +kernel
  have row119 : test (encode 119) 119 = true := by decide +kernel
  have row120 : test (encode 120) 120 = true := by decide +kernel
  have row121 : test (encode 121) 121 = true := by decide +kernel
  have row122 : test (encode 122) 122 = true := by decide +kernel
  have row123 : test (encode 123) 123 = true := by decide +kernel
  have row124 : test (encode 124) 124 = true := by decide +kernel
  have row125 : test (encode 125) 125 = true := by decide +kernel
  have row126 : test (encode 126) 126 = true := by decide +kernel
  have row127 : test (encode 127) 127 = true := by decide +kernel
  have row128 : test (encode 128) 128 = true := by decide +kernel
  have row129 : test (encode 129) 129 = true := by decide +kernel
  have row130 : test (encode 130) 130 = true := by decide +kernel
  have row131 : test (encode 131) 131 = true := by decide +kernel
  have row132 : test (encode 132) 132 = true := by decide +kernel
  have row133 : test (encode 133) 133 = true := by decide +kernel
  have row134 : test (encode 134) 134 = true := by decide +kernel
  have row135 : test (encode 135) 135 = true := by decide +kernel
  have row136 : test (encode 136) 136 = true := by decide +kernel
  have row137 : test (encode 137) 137 = true := by decide +kernel
  have row138 : test (encode 138) 138 = true := by decide +kernel
  have row139 : test (encode 139) 139 = true := by decide +kernel
  have row140 : test (encode 140) 140 = true := by decide +kernel
  have row141 : test (encode 141) 141 = true := by decide +kernel
  have row142 : test (encode 142) 142 = true := by decide +kernel
  have row143 : test (encode 143) 143 = true := by decide +kernel
  have row144 : test (encode 144) 144 = true := by decide +kernel
  have row145 : test (encode 145) 145 = true := by decide +kernel
  have row146 : test (encode 146) 146 = true := by decide +kernel
  have row147 : test (encode 147) 147 = true := by decide +kernel
  have row148 : test (encode 148) 148 = true := by decide +kernel
  have row149 : test (encode 149) 149 = true := by decide +kernel
  have row150 : test (encode 150) 150 = true := by decide +kernel
  have row151 : test (encode 151) 151 = true := by decide +kernel
  have row152 : test (encode 152) 152 = true := by decide +kernel
  have row153 : test (encode 153) 153 = true := by decide +kernel
  have row154 : test (encode 154) 154 = true := by decide +kernel
  have row155 : test (encode 155) 155 = true := by decide +kernel
  have row156 : test (encode 156) 156 = true := by decide +kernel
  have row157 : test (encode 157) 157 = true := by decide +kernel
  have row158 : test (encode 158) 158 = true := by decide +kernel
  have row159 : test (encode 159) 159 = true := by decide +kernel
  have row160 : test (encode 160) 160 = true := by decide +kernel
  have row161 : test (encode 161) 161 = true := by decide +kernel
  have row162 : test (encode 162) 162 = true := by decide +kernel
  have row163 : test (encode 163) 163 = true := by decide +kernel
  have row164 : test (encode 164) 164 = true := by decide +kernel
  have row165 : test (encode 165) 165 = true := by decide +kernel
  have row166 : test (encode 166) 166 = true := by decide +kernel
  have row167 : test (encode 167) 167 = true := by decide +kernel
  have row168 : test (encode 168) 168 = true := by decide +kernel
  have row169 : test (encode 169) 169 = true := by decide +kernel
  have row170 : test (encode 170) 170 = true := by decide +kernel
  have row171 : test (encode 171) 171 = true := by decide +kernel
  have row172 : test (encode 172) 172 = true := by decide +kernel
  have row173 : test (encode 173) 173 = true := by decide +kernel
  have row174 : test (encode 174) 174 = true := by decide +kernel
  have row175 : test (encode 175) 175 = true := by decide +kernel
  have row176 : test (encode 176) 176 = true := by decide +kernel
  have row177 : test (encode 177) 177 = true := by decide +kernel
  have row178 : test (encode 178) 178 = true := by decide +kernel
  have row179 : test (encode 179) 179 = true := by decide +kernel
  have row180 : test (encode 180) 180 = true := by decide +kernel
  have row181 : test (encode 181) 181 = true := by decide +kernel
  have row182 : test (encode 182) 182 = true := by decide +kernel
  have row183 : test (encode 183) 183 = true := by decide +kernel
  have row184 : test (encode 184) 184 = true := by decide +kernel
  have row185 : test (encode 185) 185 = true := by decide +kernel
  have row186 : test (encode 186) 186 = true := by decide +kernel
  have row187 : test (encode 187) 187 = true := by decide +kernel
  have row188 : test (encode 188) 188 = true := by decide +kernel
  have row189 : test (encode 189) 189 = true := by decide +kernel
  have row190 : test (encode 190) 190 = true := by decide +kernel
  have row191 : test (encode 191) 191 = true := by decide +kernel
  have row192 : test (encode 192) 192 = true := by decide +kernel
  have row193 : test (encode 193) 193 = true := by decide +kernel
  have row194 : test (encode 194) 194 = true := by decide +kernel
  have row195 : test (encode 195) 195 = true := by decide +kernel
  have row196 : test (encode 196) 196 = true := by decide +kernel
  have row197 : test (encode 197) 197 = true := by decide +kernel
  have row198 : test (encode 198) 198 = true := by decide +kernel
  have row199 : test (encode 199) 199 = true := by decide +kernel
  have row200 : test (encode 200) 200 = true := by decide +kernel
  have row201 : test (encode 201) 201 = true := by decide +kernel
  have row202 : test (encode 202) 202 = true := by decide +kernel
  have row203 : test (encode 203) 203 = true := by decide +kernel
  have row204 : test (encode 204) 204 = true := by decide +kernel
  have row205 : test (encode 205) 205 = true := by decide +kernel
  have row206 : test (encode 206) 206 = true := by decide +kernel
  have row207 : test (encode 207) 207 = true := by decide +kernel
  have row208 : test (encode 208) 208 = true := by decide +kernel
  have row209 : test (encode 209) 209 = true := by decide +kernel
  have row210 : test (encode 210) 210 = true := by decide +kernel
  have row211 : test (encode 211) 211 = true := by decide +kernel
  have row212 : test (encode 212) 212 = true := by decide +kernel
  have row213 : test (encode 213) 213 = true := by decide +kernel
  have row214 : test (encode 214) 214 = true := by decide +kernel
  have row215 : test (encode 215) 215 = true := by decide +kernel
  have row216 : test (encode 216) 216 = true := by decide +kernel
  have row217 : test (encode 217) 217 = true := by decide +kernel
  have row218 : test (encode 218) 218 = true := by decide +kernel
  have row219 : test (encode 219) 219 = true := by decide +kernel
  have row220 : test (encode 220) 220 = true := by decide +kernel
  have row221 : test (encode 221) 221 = true := by decide +kernel
  have row222 : test (encode 222) 222 = true := by decide +kernel
  have row223 : test (encode 223) 223 = true := by decide +kernel
  have row224 : test (encode 224) 224 = true := by decide +kernel
  have row225 : test (encode 225) 225 = true := by decide +kernel
  have row226 : test (encode 226) 226 = true := by decide +kernel
  have row227 : test (encode 227) 227 = true := by decide +kernel
  have row228 : test (encode 228) 228 = true := by decide +kernel
  have row229 : test (encode 229) 229 = true := by decide +kernel
  have row230 : test (encode 230) 230 = true := by decide +kernel
  have row231 : test (encode 231) 231 = true := by decide +kernel
  have row232 : test (encode 232) 232 = true := by decide +kernel
  have row233 : test (encode 233) 233 = true := by decide +kernel
  have row234 : test (encode 234) 234 = true := by decide +kernel
  have row235 : test (encode 235) 235 = true := by decide +kernel
  have row236 : test (encode 236) 236 = true := by decide +kernel
  have row237 : test (encode 237) 237 = true := by decide +kernel
  have row238 : test (encode 238) 238 = true := by decide +kernel
  have row239 : test (encode 239) 239 = true := by decide +kernel
  have row240 : test (encode 240) 240 = true := by decide +kernel
  have row241 : test (encode 241) 241 = true := by decide +kernel
  have row242 : test (encode 242) 242 = true := by decide +kernel
  have row243 : test (encode 243) 243 = true := by decide +kernel
  have row244 : test (encode 244) 244 = true := by decide +kernel
  have row245 : test (encode 245) 245 = true := by decide +kernel
  have row246 : test (encode 246) 246 = true := by decide +kernel
  have row247 : test (encode 247) 247 = true := by decide +kernel
  have row248 : test (encode 248) 248 = true := by decide +kernel
  have row249 : test (encode 249) 249 = true := by decide +kernel
  have row250 : test (encode 250) 250 = true := by decide +kernel
  have row251 : test (encode 251) 251 = true := by decide +kernel
  have row252 : test (encode 252) 252 = true := by decide +kernel
  have row253 : test (encode 253) 253 = true := by decide +kernel
  have row254 : test (encode 254) 254 = true := by decide +kernel
  have row255 : test (encode 255) 255 = true := by decide +kernel
  have row256 : test (encode 256) 256 = true := by decide +kernel
  have row257 : test (encode 257) 257 = true := by decide +kernel
  have row258 : test (encode 258) 258 = true := by decide +kernel
  have row259 : test (encode 259) 259 = true := by decide +kernel
  have row260 : test (encode 260) 260 = true := by decide +kernel
  have row261 : test (encode 261) 261 = true := by decide +kernel
  have row262 : test (encode 262) 262 = true := by decide +kernel
  have row263 : test (encode 263) 263 = true := by decide +kernel
  have row264 : test (encode 264) 264 = true := by decide +kernel
  have row265 : test (encode 265) 265 = true := by decide +kernel
  have row266 : test (encode 266) 266 = true := by decide +kernel
  have row267 : test (encode 267) 267 = true := by decide +kernel
  have row268 : test (encode 268) 268 = true := by decide +kernel
  have row269 : test (encode 269) 269 = true := by decide +kernel
  have row270 : test (encode 270) 270 = true := by decide +kernel
  have row271 : test (encode 271) 271 = true := by decide +kernel
  have row272 : test (encode 272) 272 = true := by decide +kernel
  have row273 : test (encode 273) 273 = true := by decide +kernel
  have row274 : test (encode 274) 274 = true := by decide +kernel
  have row275 : test (encode 275) 275 = true := by decide +kernel
  have row276 : test (encode 276) 276 = true := by decide +kernel
  have row277 : test (encode 277) 277 = true := by decide +kernel
  have row278 : test (encode 278) 278 = true := by decide +kernel
  have row279 : test (encode 279) 279 = true := by decide +kernel
  have row280 : test (encode 280) 280 = true := by decide +kernel
  have row281 : test (encode 281) 281 = true := by decide +kernel
  have row282 : test (encode 282) 282 = true := by decide +kernel
  have row283 : test (encode 283) 283 = true := by decide +kernel
  have row284 : test (encode 284) 284 = true := by decide +kernel
  have row285 : test (encode 285) 285 = true := by decide +kernel
  have row286 : test (encode 286) 286 = true := by decide +kernel
  have row287 : test (encode 287) 287 = true := by decide +kernel
  have row288 : test (encode 288) 288 = true := by decide +kernel
  have row289 : test (encode 289) 289 = true := by decide +kernel
  have row290 : test (encode 290) 290 = true := by decide +kernel
  have row291 : test (encode 291) 291 = true := by decide +kernel
  have row292 : test (encode 292) 292 = true := by decide +kernel
  have row293 : test (encode 293) 293 = true := by decide +kernel
  have row294 : test (encode 294) 294 = true := by decide +kernel
  have row295 : test (encode 295) 295 = true := by decide +kernel
  have row296 : test (encode 296) 296 = true := by decide +kernel
  have row297 : test (encode 297) 297 = true := by decide +kernel
  have row298 : test (encode 298) 298 = true := by decide +kernel
  have row299 : test (encode 299) 299 = true := by decide +kernel
  have row300 : test (encode 300) 300 = true := by decide +kernel
  exact (chain (chain (chain (chain (chain (chain (chain (single row65)
    (chain (single row66)
    (single row67)))
    (chain (chain (single row68)
    (single row69))
    (chain (single row70)
    (single row71))))
    (chain (chain (single row72)
    (chain (single row73)
    (single row74)))
    (chain (chain (single row75)
    (single row76))
    (chain (single row77)
    (single row78)))))
    (chain (chain (chain (single row79)
    (chain (single row80)
    (single row81)))
    (chain (chain (single row82)
    (single row83))
    (chain (single row84)
    (single row85))))
    (chain (chain (chain (single row86)
    (single row87))
    (chain (single row88)
    (single row89)))
    (chain (chain (single row90)
    (single row91))
    (chain (single row92)
    (single row93))))))
    (chain (chain (chain (chain (single row94)
    (chain (single row95)
    (single row96)))
    (chain (chain (single row97)
    (single row98))
    (chain (single row99)
    (single row100))))
    (chain (chain (chain (single row101)
    (single row102))
    (chain (single row103)
    (single row104)))
    (chain (chain (single row105)
    (single row106))
    (chain (single row107)
    (single row108)))))
    (chain (chain (chain (single row109)
    (chain (single row110)
    (single row111)))
    (chain (chain (single row112)
    (single row113))
    (chain (single row114)
    (single row115))))
    (chain (chain (chain (single row116)
    (single row117))
    (chain (single row118)
    (single row119)))
    (chain (chain (single row120)
    (single row121))
    (chain (single row122)
    (single row123)))))))
    (chain (chain (chain (chain (chain (single row124)
    (chain (single row125)
    (single row126)))
    (chain (chain (single row127)
    (single row128))
    (chain (single row129)
    (single row130))))
    (chain (chain (single row131)
    (chain (single row132)
    (single row133)))
    (chain (chain (single row134)
    (single row135))
    (chain (single row136)
    (single row137)))))
    (chain (chain (chain (single row138)
    (chain (single row139)
    (single row140)))
    (chain (chain (single row141)
    (single row142))
    (chain (single row143)
    (single row144))))
    (chain (chain (chain (single row145)
    (single row146))
    (chain (single row147)
    (single row148)))
    (chain (chain (single row149)
    (single row150))
    (chain (single row151)
    (single row152))))))
    (chain (chain (chain (chain (single row153)
    (chain (single row154)
    (single row155)))
    (chain (chain (single row156)
    (single row157))
    (chain (single row158)
    (single row159))))
    (chain (chain (chain (single row160)
    (single row161))
    (chain (single row162)
    (single row163)))
    (chain (chain (single row164)
    (single row165))
    (chain (single row166)
    (single row167)))))
    (chain (chain (chain (single row168)
    (chain (single row169)
    (single row170)))
    (chain (chain (single row171)
    (single row172))
    (chain (single row173)
    (single row174))))
    (chain (chain (chain (single row175)
    (single row176))
    (chain (single row177)
    (single row178)))
    (chain (chain (single row179)
    (single row180))
    (chain (single row181)
    (single row182))))))))
    (chain (chain (chain (chain (chain (chain (single row183)
    (chain (single row184)
    (single row185)))
    (chain (chain (single row186)
    (single row187))
    (chain (single row188)
    (single row189))))
    (chain (chain (single row190)
    (chain (single row191)
    (single row192)))
    (chain (chain (single row193)
    (single row194))
    (chain (single row195)
    (single row196)))))
    (chain (chain (chain (single row197)
    (chain (single row198)
    (single row199)))
    (chain (chain (single row200)
    (single row201))
    (chain (single row202)
    (single row203))))
    (chain (chain (chain (single row204)
    (single row205))
    (chain (single row206)
    (single row207)))
    (chain (chain (single row208)
    (single row209))
    (chain (single row210)
    (single row211))))))
    (chain (chain (chain (chain (single row212)
    (chain (single row213)
    (single row214)))
    (chain (chain (single row215)
    (single row216))
    (chain (single row217)
    (single row218))))
    (chain (chain (chain (single row219)
    (single row220))
    (chain (single row221)
    (single row222)))
    (chain (chain (single row223)
    (single row224))
    (chain (single row225)
    (single row226)))))
    (chain (chain (chain (single row227)
    (chain (single row228)
    (single row229)))
    (chain (chain (single row230)
    (single row231))
    (chain (single row232)
    (single row233))))
    (chain (chain (chain (single row234)
    (single row235))
    (chain (single row236)
    (single row237)))
    (chain (chain (single row238)
    (single row239))
    (chain (single row240)
    (single row241)))))))
    (chain (chain (chain (chain (chain (single row242)
    (chain (single row243)
    (single row244)))
    (chain (chain (single row245)
    (single row246))
    (chain (single row247)
    (single row248))))
    (chain (chain (single row249)
    (chain (single row250)
    (single row251)))
    (chain (chain (single row252)
    (single row253))
    (chain (single row254)
    (single row255)))))
    (chain (chain (chain (single row256)
    (chain (single row257)
    (single row258)))
    (chain (chain (single row259)
    (single row260))
    (chain (single row261)
    (single row262))))
    (chain (chain (chain (single row263)
    (single row264))
    (chain (single row265)
    (single row266)))
    (chain (chain (single row267)
    (single row268))
    (chain (single row269)
    (single row270))))))
    (chain (chain (chain (chain (single row271)
    (chain (single row272)
    (single row273)))
    (chain (chain (single row274)
    (single row275))
    (chain (single row276)
    (single row277))))
    (chain (chain (chain (single row278)
    (single row279))
    (chain (single row280)
    (single row281)))
    (chain (chain (single row282)
    (single row283))
    (chain (single row284)
    (single row285)))))
    (chain (chain (chain (single row286)
    (chain (single row287)
    (single row288)))
    (chain (chain (single row289)
    (single row290))
    (chain (single row291)
    (single row292))))
    (chain (chain (chain (single row293)
    (single row294))
    (chain (single row295)
    (single row296)))
    (chain (chain (single row297)
    (single row298))
    (chain (single row299)
    (single row300)))))))))

end Windows


theorem OMA.solution : OMA.R_oeis_a039824_R1_H2_R1_H1_R1.H1 := by
  intro n i m j hn hl _ _ a b c _ _ _ _ e
  have h := Windows.test_ok hn (Windows.all_rows n hl (by omega))
    (i := i) (j := j) (by rw [← sq]; omega) (by rw [← sq]; omega) e
  omega
