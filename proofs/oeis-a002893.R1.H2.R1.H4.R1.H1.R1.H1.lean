import OMAReductions.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396746
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397020
/-!
# Sunの多項式の既約性 (10000 < n ≤ 10300の奇数次数)

モニックな相反多項式の因子を考える。素数 p に対するLucasの合同式と
mod p² の持ち上げを組み合わせると、小さい因子の次数の上限を n % p まで下げられる。
この操作を繰り返し、2進の次数の下限、または一次・二次因子が存在しないことと比較する。
素数べきの場合は既存の定理を使う。表の判定はすべてLeanのカーネルで検証する。

Source: https://oeis.org/A002893. For related work in lower degrees, see
@vincentkoc's PR #258656. The argument here uses entire clusters for general
a, not just the single root -2. For the special case b=0 see also
@jiyongparkphysics's A002893.R1.H2 desk note 978669. Prime powers use
@qtyan0721's results in the imported R1. The Babbage congruence and binary bound
below reuse results of @teamwong111 (reductions/oeis-a002893.R3.lean).
-/

open Polynomial Finset
namespace SunCluster10001To10300Odd

/-! A lifting obstruction for a whole cluster of modular factors at once.

If a monic polynomial P reduces to F^p G and F divides UP - p modulo p²,
no irreducible factor of F modulo p can divide both factors in P = A B.
An A of degree less than p must then be supported entirely on G. -/

noncomputable def red (p : ℕ) (A : ℤ[X]) := A.map (Int.castRingHom (ZMod p))

@[simp] lemma red_mul (p : ℕ) (A B : ℤ[X]) :
    red p (A * B) = red p A * red p B := Polynomial.map_mul _
@[simp] lemma red_add (p : ℕ) (A B : ℤ[X]) :
    red p (A + B) = red p A + red p B := Polynomial.map_add _
@[simp] lemma red_sub (p : ℕ) (A B : ℤ[X]) :
    red p (A - B) = red p A - red p B := Polynomial.map_sub _
@[simp] lemma red_one (p : ℕ) : red p 1 = 1 := Polynomial.map_one _
@[simp] lemma red_p (p : ℕ) : red p (C (p : ℤ)) = 0 := by
  simp [red]

lemma red_surj (p : ℕ) : Function.Surjective (red p) := by
  exact Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective

lemma red_zero {p : ℕ} {P : ℤ[X]} (h : red p P = 0) : C (p : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun A => Polynomial.coeff A i) h
  simp only [red, coeff_map, Int.coe_castRingHom, coeff_zero] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

lemma red_factor {p : ℕ} {F P : ℤ[X]} (h : red p F ∣ red p P) :
    ∃ U V : ℤ[X], P = F * U + C (p : ℤ) * V := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := red_surj p u
  obtain ⟨V, hV⟩ := red_zero (p:=p) (P:=P - F*U) (by simp [hu])
  exact ⟨U, V, by rw [← hV]; ring⟩

lemma red_prod {p : ℕ} {R A B : ℤ[X]} (hA : red p R ∣ red p A)
    (hB : red p R ∣ red p B) :
    ∃ S T W : ℤ[X], A*B = R^2*S + C (p : ℤ)*R*T + C (p : ℤ)^2*W := by
  obtain ⟨a, a', rfl⟩ := red_factor hA
  obtain ⟨b, b', rfl⟩ := red_factor hB
  exact ⟨a*b, a*b'+a'*b, a'*b', by ring⟩

lemma lifted {p : ℕ} (hp : p.Prime) {A B F U : ℤ[X]}
    (hF : red p F ≠ 0) (hd : red p F ^ 2 ∣ red p (A*B))
    (h : red (p^2) F ∣ red (p^2) (U * (A*B) - C (p : ℤ))) :
    ∀ R : ℤ[X], red p R ≠ 0 → red p R ∣ red p F → red p R ∣ red p A →
    red p R ∣ red p B → IsUnit (red p R) := by
  let : Fact p.Prime := ⟨hp⟩
  let c : ℤ[X] := C (p : ℤ)
  have hc : c ≠ 0 := by simp [c, hp.ne_zero]
  have hc0 : red p c = 0 := red_p p
  obtain ⟨Q, W, hQ⟩ := red_factor h
  rw [Nat.cast_pow, map_pow] at hQ
  change U * (A*B) - c = F*Q + c^2*W at hQ
  have hfq : red p F ∣ red p Q := by
    have e := congrArg (red p) hQ
    rw [red_sub, hc0, sub_zero, red_mul, red_add, red_mul p F Q, red_mul p (c^2) W,
      pow_two c, red_mul p c c, hc0, mul_zero, zero_mul, add_zero] at e
    have d := dvd_mul_of_dvd_right hd (red p U)
    rw [e, pow_two] at d
    exact (mul_dvd_mul_iff_left hF).mp d
  intro R hr hrf hra hrb
  obtain ⟨a,b,c',he⟩ := red_prod hra hrb
  obtain ⟨a',b',d',he'⟩ := red_prod hrf (hrf.trans hfq)
  change A*B = R^2*a + c*R*b + c^2*c' at he
  change F*Q = R^2*a' + c*R*b' + c^2*d' at he'
  have e : c = R^2*(U*a-a') + c*R*(U*b-b') + c^2*(U*c'-d'-W) := by
    rw [he, he'] at hQ
    linear_combination -hQ
  have ez := congrArg (red p) e
  rw [red_add, red_add, red_mul, red_mul, red_mul, red_mul, pow_two R, pow_two c,
      red_mul, red_mul, hc0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at ez
  obtain ⟨D,hD⟩ := red_zero (p:=p) (P:=U*a-a') ((mul_eq_zero.mp ez.symm).resolve_left (mul_ne_zero hr hr))
  change U*a-a' = c*D at hD
  have one : (1:ℤ[X]) = R*(R*D + (U*b-b')) + c*(U*c'-d'-W) := by
    apply mul_left_cancel₀ hc
    rw [mul_one]
    rw [hD] at e
    linear_combination e
  apply isUnit_of_dvd_one
  refine ⟨red p (R*D+(U*b-b')), ?_⟩
  have eo := congrArg (red p) one
  rw [red_one, red_add, red_mul, red_mul, hc0, zero_mul, add_zero] at eo
  exact eo

theorem cluster_support {p : ℕ} (hp : p.Prime) {A P F U G : ℤ[X]}
    (ha : A.Monic) (hf : F.Monic)
    (hdiv : A ∣ P) (hsmall : A.natDegree < p)
    (hfac : red p P = red p F ^ p * red p G)
    (hcert : red (p^2) F ∣ red (p^2) (U * P - C (p : ℤ))) :
    red p A ∣ red p G := by
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : red p A ≠ 0 := (ha.map _).ne_zero
  have hf0 : red p F ≠ 0 := (hf.map _).ne_zero
  obtain ⟨B,rfl⟩ := hdiv
  have hd : red p F ^ 2 ∣ red p (A*B) := by
    rw [hfac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hp.two_le) _
  have cop : IsCoprime (red p A) (red p F) := by
    apply isCoprime_of_prime_dvd (fun h => ha0 h.1)
    intro r hr hrA hrF
    obtain ⟨R, rfl⟩ := red_surj p r
    have hrB : red p R ∣ red p B := by
      by_contra hb
      have hpow : red p R ^ p ∣ red p A * red p B := by
        rw [← red_mul, hfac]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrF _) _
      have ht := natDegree_le_of_dvd (hr.pow_dvd_of_dvd_mul_right p hb hpow) ha0
      have hrp := Irreducible.natDegree_pos hr.irreducible
      rw [natDegree_pow] at ht
      have ha' : (red p A).natDegree = A.natDegree := ha.natDegree_map _
      rw [ha'] at ht
      nlinarith
    exact hr.not_isUnit (lifted hp hf0 hd hcert R hr.ne_zero hrF hrA hrB)
  have hdiv' : red p A ∣ red p F ^ p * red p G := by
    rw [← hfac, red_mul]
    exact dvd_mul_right _ _
  exact (cop.pow_right (n:=p)).dvd_of_dvd_mul_left hdiv'

def wt (n k : ℕ) := n.choose k ^ 2 * k.centralBinom

noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), C (wt n (n-j) : ℤ) * X^j

theorem Pdesc (n : ℕ) :
    P n = ∑ k ∈ range (n+1), C (wt n k : ℤ) * X^(n-k) := by
  rw [P, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by omega : k ≤ n)]

theorem Pmd (n : ℕ) : (P n).Monic ∧ (P n).natDegree = n := by
  have hc (i : ℕ) : (P n).coeff i = if i ≤ n then (wt n (n-i) : ℤ) else 0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hd : (P n).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hc,hi.not_ge]) (by simp [hc,wt])
  exact ⟨by rw [Monic, ← coeff_natDegree, hd, hc]; simp [wt], hd⟩

lemma wt_lucas {a b i j p : ℕ} [Fact p.Prime] (hb : b*2 < p) (hj : j ≤ b) :
    (wt (a*p+b) (i*p+j) : ZMod p) = (wt a i : ZMod p) * wt b j := by
  have bin (u v r s : ℕ) (hr : r < p) (hs : s < p) :
      (((u*p+r).choose (v*p+s) : ℕ) : ZMod p) =
      (u.choose v : ZMod p) * (r.choose s : ZMod p) := by
    have hx := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p:=p) (n:=u*p+r) (k:=v*p+s)
    have hpp := (Fact.out : p.Prime).pos
    rw [Nat.add_comm (u*p), Nat.add_comm (v*p), Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
      Nat.add_mul_div_right _ _ hpp, Nat.add_mul_div_right _ _ hpp,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, zero_add, zero_add, Nat.add_comm r, Nat.add_comm s, Nat.mul_comm (r.choose s)] at hx
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  simp only [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow]
  rw [show 2*(i*p+j) = 2*i*p+2*j by ring, bin _ _ _ _ (by omega) (by omega),
    bin _ _ _ _ (by omega) (by omega)]
  ring

lemma blocks {M : Type*} [AddCommMonoid M] (a p : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (a*p), f k = ∑ i ∈ range a, ∑ j ∈ range p, f (i*p+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma lucas_product {a b p : ℕ} [Fact p.Prime] (hb : b*2 < p) :
    red p (P (a*p+b)) = red p (P a)^p * red p (P b) := by
  let f (n k : ℕ) := C (wt n k : ZMod p) * (X : (ZMod p)[X])^(n-k)
  have hred (n : ℕ) : red p (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [red, Pdesc, f, Polynomial.map_sum]
  have hp := (Fact.out : p.Prime).pos
  have hsum : ∑ k ∈ range (a*p+b+1), f (a*p+b) k =
      ∑ k ∈ range ((a+1)*p), f (a*p+b) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p+b<k)]
  rw [hred, hred, hred, hsum, blocks, ← frobenius_def, map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (b+1), f (a*p+b) (i*p+j) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      simp only [mem_range] at hj hj'
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (p:=p) (n:=a*p+b) (k:=i*p+j)
      rw [Nat.add_comm (a*p), Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : b < p), Nat.mod_eq_of_lt hj,
        Nat.choose_eq_zero_of_lt (by omega : b < j), zero_mul] at h
      rw [Nat.add_comm b, Nat.add_comm j] at h
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [Nat.cast_zero] at hz
      simp only [f, wt, Nat.cast_mul, Nat.cast_pow, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have he : a*p+b-(i*p+j) = (a-i)*p + (b-j) := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right p (show i ≤ a by omega)
        omega
      rw [frobenius_def]
      simp only [f, wt_lucas hb (by omega : j ≤ b), he, pow_add, mul_pow, ← map_pow,
        ZMod.pow_card, ← pow_mul, map_mul]
      ring
end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! The descending coefficient vector can be built with one exact division per
entry. This avoids unfolding the two-dimensional Pascal recursion in the kernel. -/

def coeffList (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x]
  | l+1, k, x => x :: coeffList n l (k+1) (x * ((n-k)^2 * (4*k+2)) / (k+1)^3)

def row (n : ℕ) := coeffList n n 0 1

lemma coeffList_len (n l k x : ℕ) : (coeffList n l k x).length = l+1 := by
  induction l generalizing k x with
  | zero => rfl
  | succ l ih => simp only [coeffList, List.length_cons, ih]

lemma row_len (n : ℕ) : (row n).length = n+1 := coeffList_len _ _ _ _

lemma wt_rec (n k : ℕ) : wt n k * ((n-k)^2 * (4*k+2)) / (k+1)^3 = wt n (k+1) := by
  have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
    unfold wt
    calc
      _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
        ring
  rw [he, Nat.mul_div_cancel _ (by positivity)]

noncomputable def word (m : ℕ) : List ℕ → (ZMod m)[X]
  | [] => 0
  | x :: xs => C (x : ZMod m) * X^xs.length + word m xs

lemma coeffList_sound (n m l k : ℕ) (hk : k+l=n) :
    word m (coeffList n l k (wt n k)) =
    ∑ i ∈ range (l+1), C (wt n (n-i) : ZMod m) * X^i := by
  induction l generalizing k with
  | zero =>
    have : k = n := by omega
    subst k
    simp [word, coeffList]
  | succ l ih =>
    rw [coeffList, wt_rec, word, coeffList_len, ih _ (by omega), sum_range_succ _ (l+1),
      show n-(l+1)=k by omega, add_comm]

lemma row_sound (n m : ℕ) : word m (row n) = red m (P n) := by
  have ht := coeffList_sound n m n 0 (zero_add _)
  have hz : wt n 0 = 1 := by simp [wt]
  rw [hz] at ht
  simpa only [row, red, P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, Int.coe_castRingHom, Int.cast_natCast] using ht

def negRow (m n : ℕ) := (row n).tail.map (fun x => (m - x%m)%m)

lemma negRow_len (m n : ℕ) : (negRow m n).length = n := by simp [negRow, row_len]

lemma negRow_sound {m n : ℕ} (hm : 0 < m) :
    red m (P n) = X^n - word m (negRow m n) := by
  have hneg (xs : List ℕ) :
      word m (xs.map (fun x => (m-x%m)%m)) = - word m xs := by
    induction xs with
    | nil => simp [word]
    | cons x xs ih =>
      have hx := (Nat.mod_lt x hm).le
      simp only [word, List.map_cons, List.length_map, ZMod.natCast_mod, Nat.cast_sub hx,
        ZMod.natCast_self, zero_sub, map_neg, ih]
      ring
  have hr : row n = 1 :: (row n).tail := by
    cases n with
    | zero => rfl
    | succ k => rfl
  rw [← row_sound, negRow, hneg]
  conv_lhs => rw [hr, word]
  simp [row_len]

/-! Packed arithmetic. Values are carried in base B, with one digit per coefficient.
Before each shift only the highest digit is reduced modulo m; all other operations
are done by integer multiplication and addition on entire coefficient vectors.
The budget invariant below rules out all cross-digit carries. -/

def digits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, j => if j = xs.length then x else digits xs j

def pack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x * b^xs.length + pack b xs

def num (b a : ℕ) (r : ℕ → ℕ) := ∑ i ∈ range a, r i * b^i
noncomputable def vec (m a : ℕ) (r : ℕ → ℕ) :=
  ∑ i ∈ range a, C (r i : ZMod m) * X^i

lemma pack_digits (b : ℕ) (xs : List ℕ) : pack b xs = num b xs.length (digits xs) := by
  induction xs with
  | nil => simp [pack, num]
  | cons x xs ih =>
    rw [pack, ih, List.length_cons, num, num, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma word_digits (m : ℕ) (xs : List ℕ) : word m xs = vec m xs.length (digits xs) := by
  induction xs with
  | nil => simp [word, vec]
  | cons x xs ih =>
    rw [word, ih, List.length_cons, vec, vec, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma negRow_small {m a : ℕ} (hm : 0 < m) (i : ℕ) : digits (negRow m a) i ≤ m := by
  unfold negRow
  generalize (row a).tail = xs
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    rw [List.map_cons, digits]
    split
    · exact (Nat.mod_lt _ hm).le
    · exact ih

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

lemma num_succ (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) r = num b k r + r k * b^k := sum_range_succ _ _

lemma vec_succ (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) r = vec m k r + C (r k : ZMod m) * X^k := sum_range_succ _ _

lemma num_lt {b k : ℕ} {r : ℕ → ℕ} (hr : ∀ i < k, r i < b) :
    num b k r < b^k := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    rw [num_succ, pow_succ']
    calc
      _ < b^k + r k*b^k := Nat.add_lt_add_right (ih (fun i hi => hr i (by omega))) _
      _ = (r k+1)*b^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hr k (by omega))

def shift (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i

lemma shift_num (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) (shift r) = num b k r * b := by
  rw [num, num, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

lemma shift_vec (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) (shift r) = vec m k r * X := by
  rw [vec, vec, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

def nextVec (m k : ℕ) (f z r : ℕ → ℕ) (x i : ℕ) :=
  shift r i + x%m * z i + (r k % m) * f i

def step (m b u f z r x : ℕ) := r%u * b + (x%m)*z + (r/u%m)*f

lemma next_num {m b k : ℕ} {f z r : ℕ → ℕ} (x : ℕ) (hr : ∀ i < k+1, r i < b) :
    step m b (b^k) (num b (k+1) f) (num b (k+1) z) (num b (k+1) r) x =
    num b (k+1) (nextVec m k f z r x) := by
  have hn := num_lt (k:=k) (r:=r) (b:=b) (fun i hi => hr i (by omega))
  have hb : 0 < b^k := by omega
  have e : num b (k+1) r % b^k = num b k r := by
    rw [num_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have d : num b (k+1) r / b^k = r k := by
    rw [num_succ, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hn, zero_add]
  rw [step, e, d, ← shift_num]
  simp only [num, nextVec, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma next_vec (m k : ℕ) (f z r : ℕ → ℕ) (x : ℕ) :
    vec m (k+1) (nextVec m k f z r x) =
    vec m (k+1) r * X + C (x : ZMod m) * vec m (k+1) z -
      C (r k : ZMod m) * (X^(k+1)-vec m (k+1) f) := by
  have he : vec m (k+1) (nextVec m k f z r x) =
      vec m (k+1) (shift r) + C (x : ZMod m) * vec m (k+1) z +
        C (r k : ZMod m) * vec m (k+1) f := by
    simp only [vec, nextVec, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, map_add,
      map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [he, shift_vec, vec_succ m k r, pow_succ]
  ring

def run (m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (step m b u f z) 0

lemma fold_sound {m b k d : ℕ} {f z : ℕ → ℕ}
    (hm : 0 < m) (hf : ∀ i < k+1, f i ≤ m) (hz : ∀ i < k+1, z i ≤ d) (cs : List ℕ)
    (r : ℕ → ℕ) (w : ℕ) (hr : ∀ i < k+1, r i ≤ w)
    (hb : w + cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < k+1, t i ≤ w + cs.length*(m*d+m*m)) ∧
      cs.foldl (step m b (b^k) (num b (k+1) f) (num b (k+1) z)) (num b (k+1) r) =
        num b (k+1) t ∧
      X^(k+1)-vec m (k+1) f ∣ vec m (k+1) r * X^cs.length +
        word m cs * vec m (k+1) z - vec m (k+1) t := by
  induction cs generalizing r w with
  | nil => exact ⟨r, by simpa using hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm (xs.length * _), ← add_assoc] at hb ⊢
    have hr' : ∀ i < k+1, nextVec m k f z r x i ≤ w + (m*d+m*m) := by
      intro i hi
      have hs : shift r i ≤ w := by
        cases i with
        | zero => exact Nat.zero_le _
        | succ i => exact hr i (by omega)
      have hd : x%m ≤ m := (Nat.mod_lt _ hm).le
      have he : r k%m ≤ m := (Nat.mod_lt _ hm).le
      unfold nextVec
      rw [add_assoc]
      exact Nat.add_le_add hs (Nat.add_le_add (Nat.mul_le_mul hd (hz _ hi)) (Nat.mul_le_mul he (hf _ hi)))
    obtain ⟨t, ht, hnum, Q, hQ⟩ := ih _ _ hr' hb
    refine ⟨t, ht, ?_, Q + C (r k : ZMod m) * X^xs.length, ?_⟩
    · rw [List.foldl_cons, next_num x (fun i hi => lt_of_le_of_lt (hr i hi) (by omega))]
      exact hnum
    · rw [next_vec] at hQ
      rw [word, pow_succ]
      linear_combination hQ

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

def reduceRow (m b a z : ℕ) (cs : List ℕ) :=
  run m b (b^(a-1)) (pack b (negRow m a)) z cs

lemma reduceRow_sound {m b a d : ℕ} (hm : 0 < m) (ha : 0 < a)
    {z : ℕ → ℕ} (hz : ∀ i < a, z i ≤ d) (cs : List ℕ)
    (hb : cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ cs.length*(m*d+m*m)) ∧
      reduceRow m b a (num b a z) cs = num b a t ∧
      red m (P a) ∣ word m cs * vec m a z - vec m a t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hf : ∀ i < k+1, digits (negRow m (k+1)) i ≤ m := fun i _ => negRow_small hm i
  have H := fold_sound (b:=b) hm hf hz cs (fun _ => 0) 0 (fun _ _ => le_rfl) (by omega)
  rw [reduceRow, run, pack_digits, negRow_len, negRow_sound hm, word_digits, negRow_len]
  simpa [num, vec] using H

def clean (m b p e : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (e % b^(i+1) / b^i % m == if i = 0 then p else 0) && clean m b p e i

lemma clean_at {m b p e a : ℕ} (h : clean m b p e a = true) :
    ∀ i < a, e % b^(i+1) / b^i % m = if i = 0 then p else 0 := by
  induction a with
  | zero => intro i hi; omega
  | succ a ih =>
    rw [clean, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    rcases eq_or_ne i a with rfl | hn
    · exact h.1
    · exact ih h.2 i (by omega)

lemma num_prefix {b a i : ℕ} {r : ℕ → ℕ} (hi : i ≤ a) (hr : ∀ j < i, r j < b) :
    num b a r % b^i = num b i r := by
  induction a, hi using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (num_lt hr)
  | succ a ha ih =>
    rw [num_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) (r a)), add_zero, Nat.mod_mod, ih]

lemma clean_sound {m b p a : ℕ} (ha : 0 < a) {r : ℕ → ℕ}
    (hr : ∀ i < a, r i < b) (h : clean m b p (num b a r) a = true) :
    vec m a r = C (p : ZMod m) := by
  have he (i : ℕ) (hi : i < a) : r i % m = if i=0 then p else 0 := by
    have H := clean_at h _ hi
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [num_prefix (show i+1 ≤ a by omega) (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add] at H
    exact H
  rw [vec, sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · have H := he 0 ha
    rw [if_pos rfl] at H
    rw [← ZMod.natCast_mod (r 0), H, pow_zero, mul_one]
  · intro j hj hj0
    have H := he j (mem_range.mp hj)
    rw [if_neg hj0] at H
    rw [← ZMod.natCast_mod (r j), H, Nat.cast_zero, map_zero, zero_mul]

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! When a=1 we only need the value at -2, where the middle coefficients
vanish modulo p². A division-free recurrence evaluates the two tails after
multiplication by explicit denominators. -/

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih => rw [bin, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def den (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => (k+1)^3 * den (k+1) l

def numer (n x k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => den k (l+1) * x^(l+1) + (n-k)^2 * (4*k+2) * numer n x (k+1) l

lemma den_eval (n x k l : ℕ) :
    den k l * ∑ j ∈ range (l+1), wt n (k+j) * x^(l-j) = wt n k * numer n x k l := by
  induction l generalizing k with
  | zero => simp [den, numer]
  | succ l ih =>
    have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
      unfold wt
      calc
        _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
        _ = _ := by
          rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
          ring
    rw [sum_range_succ', numer, den]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [show (∑ j ∈ range (l+1), wt n (k+(j+1)) * x^(l-j)) =
        ∑ j ∈ range (l+1), wt n (k+1+j) * x^(l-j) by
        exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]]
    linear_combination (norm := ring) (k+1)^3 * ih (k+1) - numer n x (k+1) l * he

def tailVal (p b x : ℕ) :=
  den p b * numer (p+b) x 0 b * x^p +
  den 0 b * (bin (p+b) b)^2 * 2 * numer (p+b) x p b

lemma tailVal_sound {p b : ℕ} (hp : p.Prime) (hb : b < p) (x : ℕ) :
    (tailVal p b x : ZMod (p^2)) = (den 0 b : ZMod (p^2)) * den p b *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  let n := p+b
  let f (k : ℕ) := wt n k * x^(n-k)
  have he : (red (p^2) (P n)).eval (x : ZMod (p^2)) =
      ∑ k ∈ range (n+1), (f k : ZMod (p^2)) := by
    simp [red, Pdesc, f, Polynomial.map_sum, eval_finsetSum]
  have low : (∑ k ∈ range p, (f k : ZMod (p^2))) =
      (∑ k ∈ range (b+1), (wt n k * x^(b-k) : ℕ) : ℕ) * (x : ZMod (p^2))^p := by
    rw [Nat.cast_sum, sum_mul]
    trans ∑ k ∈ range (b+1), (f k : ZMod (p^2))
    · symm
      apply sum_subset (range_mono (by omega))
      intro k hk hk'
      simp only [mem_range] at hk hk'
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply pow_dvd_pow_of_dvd
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
      rw [show n%p=b by simp [n, Nat.mod_eq_of_lt hb],
          Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : b<k), zero_mul] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      simp only [f, show n-k=b-k+p by unfold n;omega, pow_add, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  have high : (∑ k ∈ range (b+1), (f (p+k) : ZMod (p^2))) =
      ((∑ k ∈ range (b+1), wt n (p+k) * x^(b-k) : ℕ) : ZMod (p^2)) := by
    simp [f,n,Nat.add_sub_add_left]
  have low' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x 0 b)
  have high' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x p b)
  have hw : (wt n p : ZMod (p^2)) = (bin (p+b) b : ZMod (p^2))^2 * 2 := by
    have hc := OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast hp 1
    rw [pow_one] at hc
    rw [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow,
      hc, bin_eq, ← Nat.choose_symm (show b ≤ p+b by omega), Nat.add_sub_cancel]
  rw [show wt n 0 = 1 by simp [wt], Nat.cast_mul, Nat.cast_mul, Nat.cast_one, one_mul] at low'
  rw [Nat.cast_mul, Nat.cast_mul, hw] at high'
  simp only [zero_add] at low'
  rw [he, show n+1=p+(b+1) by unfold n;omega, sum_range_add, low, high]
  unfold tailVal
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

  linear_combination -(den p b : ZMod (p^2)) * (x : ZMod (p^2))^p * low' -
    (den 0 b : ZMod (p^2)) * high'

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

def primary (p b u : ℕ) :=
  u * tailVal p b (p^2-2) % p^2 == p

lemma primary_sound {p b u : ℕ} (hp : p.Prime) (hb : b < p) (h : primary p b u = true) :
    ∃ U : ℤ[X], red (p^2) (P 1) ∣ red (p^2) (U * P (p+b) - C (p : ℤ)) := by
  -- x is the natural representative of -2 modulo p².
  let x := p^2-2
  have hp2 := hp.two_le
  have hx : (x : ZMod (p^2)) = -2 := by
    rw [show x=p^2-2 by rfl, Nat.cast_sub (by nlinarith : 2 ≤ p^2), ZMod.natCast_self,
      Nat.cast_ofNat, zero_sub]
  have hw : wt 1 1 = 2 := by decide
  have hf : red (p^2) (P 1) = X - C (x : ZMod (p^2)) := by
    rw [hx, P, sum_range_succ, sum_range_one, Nat.sub_zero, hw, Nat.sub_self,
      show wt 1 0=1 by simp [wt]]
    norm_num [red]
    rw [show (2 : ZMod (p^2)) = 1+1 by norm_num, map_add, map_one]
    rw [one_add_one_eq_two]
    ring
  have hc : ((u : ZMod (p^2)) * (den 0 b : ZMod (p^2)) * den p b) *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) = (p : ZMod (p^2)) := by
    rw [primary, beq_iff_eq] at h
    have hh := congrArg (Nat.cast (R:=ZMod (p^2))) h
    rw [ZMod.natCast_mod, Nat.cast_mul, tailVal_sound hp hb] at hh
    simpa only [x, mul_assoc] using hh
  refine ⟨C ((u * den 0 b * den p b : ℕ) : ℤ), ?_⟩
  rw [hf, dvd_iff_isRoot, IsRoot, red_sub, red_mul, eval_sub, eval_mul]
  simp only [red, map_C, Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, Int.cast_mul, eval_C]
  exact sub_eq_zero.mpr hc

end SunCluster10001To10300Odd

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster10001To10300Odd
lemma one_add_X_pow_prime_decomp {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod (p ^ 2))[X],
      (1 + X : (ZMod (p ^ 2))[X]) ^ p = 1 + X ^ p + C (p : ZMod (p ^ 2)) * g ∧
      ∀ i, p ∣ i → g.coeff i = 0 := by
  let g : (ZMod (p ^ 2))[X] :=
    ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k
  refine ⟨g, ?_, ?_⟩
  · rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hp2 := hp.two_le; omega
    rw [hsplit, Finset.sum_insert (by simp [show (0 : ℕ) ≠ p by have := hp.two_le; omega]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, X ^ k * (p.choose k : (ZMod (p ^ 2))[X]) =
        ∑ k ∈ Finset.Ico 1 p, C (p : ZMod (p ^ 2)) * (C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk'.2
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
      conv_lhs => rw [← hmul]
      rw [← Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]; ring
    rw [hsum_eq]; ring
  · intro i hi
    dsimp [g]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hne : i ≠ k := fun h => by
      subst h; exact absurd (Nat.le_of_dvd (by omega) hi) (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {U δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (U + δ) ^ m = U ^ m + (m : R) * U ^ (m - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := add_pow_of_sq_zero (U := U) hδ (m + 1)
    calc (U + δ) ^ (m + 2)
        = (U + δ) ^ (m + 1) * (U + δ) := pow_succ _ _
      _ = (U ^ (m + 1) + ((m + 1 : ℕ) : R) * U ^ m * δ) * (U + δ) := by rw [ih]; rfl
      _ = U ^ (m + 1) * U + U ^ (m + 1) * δ + ((m + 1 : ℕ) : R) * (U ^ m * U) * δ +
            ((m + 1 : ℕ) : R) * U ^ m * δ ^ 2 := by ring
      _ = U ^ (m + 2) + ((m + 2 : ℕ) : R) * U ^ (m + 1) * δ := by
          rw [hδ, mul_zero, add_zero, ← pow_succ U (m + 1), ← pow_succ U m]
          push_cast; ring

lemma coeff_one_add_X_pow_pow_eq_zero {R : Type*} [CommRing R] {p m i : ℕ}
    (hi : ¬ p ∣ i) : ((1 + X ^ p : R[X]) ^ m).coeff i = 0 := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)), ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : i ≠ p * j := fun h => hi ⟨j, h⟩
  rw [if_neg hne, mul_zero]

lemma coeff_mul_eq_zero_of_dvd {R : Type*} [CommRing R] {p : ℕ} {f g : R[X]}
    (hf : ∀ i, ¬ p ∣ i → f.coeff i = 0) (hg : ∀ j, p ∣ j → g.coeff j = 0)
    {k : ℕ} (hk : p ∣ k) : (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  by_cases hx1 : p ∣ x.1
  · have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx1).mp (hsum ▸ hk)
    rw [hg x.2 hx2, mul_zero]
  · rw [hf x.1 hx1, zero_mul]

/-- One-step Babbage congruence: `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2]` for every prime `p`. -/
theorem choose_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨g, hg_eq, hg_zero⟩ := one_add_X_pow_prime_decomp hp
  have hp2 : (C (p : ZMod (p ^ 2)) * g : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
    have h0 : (C (p : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [mul_pow, h0, zero_mul]
  have hpow : (1 + X : (ZMod (p ^ 2))[X]) ^ (a * p) =
      (1 + X ^ p) ^ a +
      (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) * (C (p : ZMod (p ^ 2)) * g) := by
    rw [mul_comm a p, pow_mul, hg_eq]
    exact add_pow_of_sq_zero hp2 a
  have hc := congrArg (fun f => f.coeff (b * p)) hpow
  have hlhs : ((1 + X : (ZMod (p ^ 2))[X]) ^ (a * p)).coeff (b * p) =
      ((a * p).choose (b * p) : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b * p ≤ a * p
    · rw [Finset.sum_eq_single (b * p)]
      · simp
      · intro j _ hjb
        rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hrhs1 : ((1 + X ^ p : (ZMod (p ^ 2))[X]) ^ a).coeff (b * p) =
      (a.choose b : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b]
      · simp [← pow_mul, mul_comm p b]
      · intro j _ hjb
        rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : b * p ≠ p * j := fun h => hjb (Nat.mul_right_cancel hp.pos (by linarith))
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : b * p ≠ p * j := fun h => by
        have := Nat.mul_right_cancel hp.pos (by linarith : j * p = b * p); omega
      rw [if_neg hne, mul_zero]
  have hrhs2 : ((a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
      (C (p : ZMod (p ^ 2)) * g)).coeff (b * p) = 0 := by
    have hrearr : (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
        (C (p : ZMod (p ^ 2)) * g) =
        (C ((a * p : ℕ) : ZMod (p ^ 2)) * (1 + X ^ p) ^ (a - 1)) * g := by
      rw [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring
    rw [hrearr]
    apply coeff_mul_eq_zero_of_dvd (p := p)
    · intro i hi; rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow_pow_eq_zero hi, mul_zero]
    · exact hg_zero
    · exact ⟨b, mul_comm b p⟩
  rw [hlhs, Polynomial.coeff_add, hrhs1, hrhs2, add_zero] at hc
  exact hc
end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

lemma sparse {p : ℕ} (hp : p.Prime) (a : ℕ) :
    red (p^2) (P (a*p)) = (red (p^2) (P a)).comp (X^p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n k : ℕ) := C (wt n k : ZMod (p^2)) * (X : (ZMod (p^2))[X])^(n-k)
  have he (n : ℕ) : red (p^2) (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [f, red, Pdesc, Polynomial.map_sum]
  have hsum : ∑ k ∈ range (a*p+1), f (a*p) k =
      ∑ k ∈ range ((a+1)*p), f (a*p) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; have := hp.pos; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p<k)]
  rw [he, he, hsum, blocks, Polynomial.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · have hc : (wt (a*p) (i*p) : ZMod (p^2)) = (wt a i : ZMod (p^2)) := by
      have e := (choose_mul_prime_modEq_sq hp a i).pow 2
      have u := choose_mul_prime_modEq_sq hp (2*i) i
      rw [mul_assoc] at u
      rw [wt, wt, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.mul u)
    simp only [f, Nat.add_zero, hc, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      Nat.mul_comm p (a-i), Nat.sub_mul]
  · intro j hj hj0
    rw [mem_range] at hj
    have hc : p ∣ (a*p).choose (i*p+j) := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=a*p) (k:=i*p+j)
      rw [Nat.mul_mod_left, Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hj, Nat.choose_eq_zero_of_lt (by omega : 0<j), zero_mul,
        Nat.add_comm j] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    have hw : (wt (a*p) (i*p+j) : ZMod (p^2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) _)
    simp only [f,hw,map_zero,zero_mul]

/-! Sparsely evaluate P_a(X^p) by inserting runs of p-1 zeros. -/

def inflate (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => List.replicate (p-1) 0 ++ x :: inflate p xs

lemma inflate_len {p : ℕ} (hp : 0 < p) (xs : List ℕ) :
    (inflate p xs).length = p * xs.length := by
  induction xs with
  | nil => simp [inflate]
  | cons x xs ih =>
    simp only [inflate, List.length_append, List.length_replicate, List.length_cons, ih,
      Nat.mul_succ]
    omega

lemma word_inflate {p : ℕ} (hp : 0 < p) (m : ℕ) (xs : List ℕ) :
    word m (inflate p xs) = (word m xs).comp (X^p) := by
  have hw (l : ℕ) (cs : List ℕ) : word m (List.replicate l 0 ++ cs) = word m cs := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  induction xs with
  | nil => simp [inflate, word]
  | cons x xs ih => rw [inflate, hw, word, word, inflate_len hp, ih, add_comp,
      mul_comp, C_comp, pow_comp, X_comp, pow_mul]

def rep (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r => rep f k (f r)

lemma rep_eq (f : ℕ → ℕ) (n : ℕ) : rep f n = f^[n] := by
  induction n with
  | zero => rfl
  | succ k ih => funext r; rw [rep, ih]; rfl

def skip (f : ℕ → ℕ) (l r : ℕ) :=
  let f2 := fun x => f (f x)
  let f4 := fun x => f2 (f2 x)
  let f8 := fun x => f4 (f4 x)
  let f16 := fun x => f8 (f8 x)
  let f32 := fun x => f16 (f16 x)
  rep f (l%32) (rep f32 (l/32) r)

lemma skip_eq (f : ℕ → ℕ) (l r : ℕ) : skip f l r = f^[l] r := by
  change rep f (l%32) (rep (f^[32]) (l/32) r) = _
  rw [rep_eq, rep_eq, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]

def sparseRun (p m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (fun r x => step m b u f z (skip (fun s => s%u*b+(s/u%m)*f) (p-1) r) x) 0

lemma sparseRun_eq (p m b u f z : ℕ) (cs : List ℕ) :
    sparseRun p m b u f z cs = run m b u f z (inflate p cs) := by
  let t (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f z) r = t^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f z r 0 = t r by simp [step,t]]
      rfl
  unfold sparseRun run
  generalize (0:ℕ) = r
  induction cs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, inflate, List.foldl_append, hzero, List.foldl_cons, skip_eq, ih]

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

def cert (m a d len : ℕ) (u : List ℕ) (remainder : ℕ → ℕ) : Bool :=
  let w := len*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  clean m b d (reduceRow m b a (remainder b) u) a

lemma cert_sound {m a d : ℕ} (hm : 0 < m) (ha : 0 < a) {u cs : List ℕ}
    (h : cert m a d cs.length u (fun b => reduceRow m b a 1 cs) = true) :
    red m (P a) ∣ word m u * word m cs - C (d : ZMod m) := by
  let w := cs.length*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  have hw : w < b := by unfold b; omega
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by
    simp [num, one, ha]
  have ev : vec m a one = 1 := by
    simp [vec, one, ha]
  have h1 := reduceRow_sound hm ha hone cs (b:=b) hw
  rw [en, ev, mul_one (word m cs)] at h1
  obtain ⟨r, hr, er, dr⟩ := h1
  have h2 := reduceRow_sound (z:=r) (d:=w) hm ha hr u (b:=b) (by unfold b; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean m b d (reduceRow m b a (reduceRow m b a 1 cs) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => lt_of_le_of_lt (hs i hi) (by unfold b; omega)) h
  rw [vs] at ds
  convert dvd_add (dvd_mul_of_dvd_right dr (word m u)) ds using 1
  ring

def verify (n p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let a := n/p
  if a=1 then primary p (n%p) (u.headD 0)
  else if n%p=0 then
    cert m a p (p*(a+1)) u (fun b =>
      sparseRun p m b (b^(a-1)) (pack b (negRow m a)) 1 (row a))
  else
    cert m a p (n+1) u (fun b => reduceRow m b a 1 (row n))

lemma verify_sound {n p : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < n/p)
    (h : verify n p u = true) :
    ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ)) := by
  have hn := Nat.div_add_mod n p
  simp only [verify] at h
  split at h
  · rename_i h1
    have H := primary_sound hp (Nat.mod_lt n hp.pos) h
    rw [h1, mul_one] at hn
    rw [h1]
    rw [hn] at H
    exact H
  have hm := pow_pos hp.pos 2
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  split at h
  · rename_i hb
    have hlen : (inflate p (row (n/p))).length = p*(n/p+1) := by
      rw [inflate_len hp.pos, row_len]
    have hr (b : ℕ) : sparseRun p (p^2) b (b^(n/p-1)) (pack b (negRow (p^2) (n/p))) 1 (row (n/p)) =
        reduceRow (p^2) b (n/p) 1 (inflate p (row (n/p))) := sparseRun_eq _ _ _ _ _ _ _
    simp only [hr, ← hlen] at h
    have H := cert_sound hm ha h
    rw [word_inflate hp.pos, row_sound, ← sparse hp] at H
    rw [hb, add_zero, Nat.mul_comm p] at hn
    rw [hn] at H
    exact H
  · rw [← row_len] at h
    have H := cert_sound hm ha h
    rw [row_sound] at H
    exact H

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! When a is small, compute X^p mod P_a just once. Horner evaluation
at that residue then costs a further a(a+1) shifts, instead of ap. -/

def slice (b r : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => r%b^(i+1)/b^i :: slice b r i

lemma slice_len (b r i : ℕ) : (slice b r i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [slice, List.length_cons, ih]

lemma word_slice {b a m : ℕ} {r : ℕ → ℕ} (hr : ∀ i < a, r i < b)
    {i : ℕ} (hi : i ≤ a) : word m (slice b (num b a r) i) = vec m i r := by
  induction i with
  | zero => simp [word, slice, vec]
  | succ i ih =>
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [slice, word, slice_len, num_prefix hi (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add,
      ih (by omega), vec_succ, add_comm]

lemma power_rem {m b a p : ℕ} (hm : 1 < m) (ha : 0 < a) (hb : (p+1)*(m*1+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ (p+1)*(m*1+m*m)) ∧
      skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*pack b (negRow m a)) p 1 = num b a t ∧
      red m (P a) ∣ X^p - vec m a t := by
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by simp [num, one, ha]
  have ev : vec m a one = 1 := by simp [vec, one, ha]
  let f := pack b (negRow m a)
  let u := b^(a-1)
  let step0 (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f 1) r = step0^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f 1 r 0 = step0 r by simp [step,step0]]
      rfl
  have hw (l : ℕ) : word m (List.replicate l 0) = 0 := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  have hh : step m b u f 1 0 1 = 1 := by simp [step,Nat.mod_eq_of_lt hm]
  have h := reduceRow_sound (show 0 < m by omega) ha hone (1::List.replicate p 0) (b:=b)
    (by simpa only [List.length_cons, List.length_replicate] using hb)
  rw [en, ev, List.length_cons, List.length_replicate, word, hw,
    List.length_replicate, Nat.cast_one, map_one, one_mul, add_zero, mul_one, mul_one] at h
  have he : reduceRow m b a 1 (1::List.replicate p 0) = step0^[p] 1 := by
    rw [reduceRow, run, List.foldl_cons, hh, hzero]
  rw [he] at h
  rw [skip_eq]
  simpa only [step0, u, f, mul_one] using h

def constAdd (r : ℕ → ℕ) (c i : ℕ) := r i + if i=0 then c else 0

lemma num_const {b a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    num b a (constAdd r c) = num b a r + c := by
  simp [num, constAdd, add_mul, sum_add_distrib, ha]

lemma vec_const {m a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    vec m a (constAdd r (c%m)) = vec m a r + C (c : ZMod m) := by
  simp [vec, constAdd, Nat.cast_add, map_add, add_mul, sum_add_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · simp
  · intro j _ hj; simp [hj]

def horner (m b a t r x : ℕ) := reduceRow m b a t (slice b r a) + x%m

lemma horner_sound {m b a p w : ℕ} {t : ℕ → ℕ} (hm : 0 < m) (ha : 0 < a)
    (ht : ∀ i < a, t i ≤ w) (hd : red m (P a) ∣ X^p - vec m a t)
    (hb : a*(m*w+m*m)+m < b) (cs : List ℕ)
    (r : ℕ → ℕ) (hr : ∀ i < a, r i ≤ a*(m*w+m*m)+m) :
    ∃ s : ℕ → ℕ, (∀ i < a, s i ≤ a*(m*w+m*m)+m) ∧
      cs.foldl (horner m b a (num b a t)) (num b a r) = num b a s ∧
      red m (P a) ∣ vec m a r * (X^p)^cs.length + (word m cs).comp (X^p) - vec m a s := by
  induction cs generalizing r with
  | nil => exact ⟨r, hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    have h1 := reduceRow_sound hm ha ht (slice b (num b a r) a) (b:=b)
      (by rw [slice_len]; omega)
    rw [slice_len, word_slice (fun i hi => (hr i hi).trans_lt hb) le_rfl] at h1
    obtain ⟨s,hs,es,ds⟩ := h1
    let s' := constAdd s (x%m)
    have hs' : ∀ i < a, s' i ≤ a*(m*w+m*m)+m := by
      intro i hi
      exact Nat.add_le_add (hs i hi) (by split; exact (Nat.mod_lt x hm).le; omega)
    have en : horner m b a (num b a t) (num b a r) x = num b a s' := by
      rw [horner, es, num_const ha]
    have hstep : red m (P a) ∣ vec m a r * X^p + C (x : ZMod m) - vec m a s' := by
      rw [vec_const ha]
      convert dvd_add (dvd_mul_of_dvd_right hd (vec m a r)) ds using 1
      ring
    obtain ⟨u,hu,eu,du⟩ := ih _ hs'
    refine ⟨u,hu,?_,?_⟩
    · rw [List.foldl_cons, en, eu]
    · rw [word, add_comp, mul_comp, C_comp, pow_comp, X_comp, List.length_cons, pow_succ]
      convert dvd_add (dvd_mul_of_dvd_left hstep ((X^p)^xs.length)) du using 1
      ring

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

def firstWeight (m p : ℕ) := (p+1)*(m*1+m*m)

def nextWeight (m a p : ℕ) := a*(m*firstWeight m p+m*m)+m

def radix (m a p len : ℕ) :=
  firstWeight m p + nextWeight m a p + len*(m*nextWeight m a p+m*m)+1

def shortEval (m b a p : ℕ) :=
  let f := pack b (negRow m a)
  let t := skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*f) p 1
  (row a).foldl (horner m b a t) 0

def shortCheck (a p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let b := radix m a p u.length
  clean m b p (reduceRow m b a (shortEval m b a p) u) a

lemma shortEval_sound {a p : ℕ} (hp : p.Prime) (ha : 0 < a) {b : ℕ}
    (hb : firstWeight (p^2) p < b) (hb' : nextWeight (p^2) a p < b) :
    ∃ r : ℕ → ℕ, (∀ i < a, r i ≤ nextWeight (p^2) a p) ∧
      shortEval (p^2) b a p = num b a r ∧
      red (p^2) (P a) ∣ red (p^2) (P (a*p)) - vec (p^2) a r := by
  have hm : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨t,ht,et,dt⟩ := power_rem hm ha hb
  have h := horner_sound (show 0<p^2 by omega) ha ht dt hb' (row a) (fun _ => 0)
    (fun _ _ => Nat.zero_le _)
  rw [row_sound, ← sparse hp] at h
  simp only [show vec (p^2) a (fun _ => 0) = 0 by simp [vec], zero_mul, zero_add,
    show num b a (fun _ => 0) = 0 by simp [num]] at h
  unfold shortEval
  simp only [et]
  exact h

lemma shortCheck_sound {p a : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : shortCheck a p u = true) :
    ∃ U : ℤ[X], red (p^2) (P a) ∣ red (p^2) (U * P (a*p) - C (p : ℤ)) := by
  let m := p^2
  let b := radix m a p u.length
  have hm := pow_pos hp.pos 2
  have hb : firstWeight (p^2) p < b := by unfold b m radix; omega
  have hb' : nextWeight (p^2) a p < b := by unfold b m radix; omega
  obtain ⟨r, hr, er, dr⟩ := shortEval_sound hp ha hb hb'
  have h2 := reduceRow_sound hm ha hr u (b:=b) (by unfold b m radix; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean (p^2) b p (reduceRow (p^2) b a (shortEval (p^2) b a p) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => (hs i hi).trans_lt (by unfold b m radix; omega)) h
  rw [vs] at ds
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  convert dvd_add (dvd_mul_of_dvd_right dr (word (p^2) u)) ds using 1
  ring

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! A certificate for degree n with p ∣ n transports to np by composition
with X^p. Remove repeated powers of p before checking the numerical data. -/

def Carries (p n : ℕ) : Prop :=
  ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ))

lemma transport {p n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : Carries p n) : Carries p (n*p) := by
  obtain ⟨U,Q,hQ⟩ := h
  obtain ⟨V,hV⟩ := red_surj (p^2) ((red (p^2) U).comp (X^p))
  have hc : red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) := by simp [red]
  rw [red_sub, red_mul, hc] at hQ
  have H := congrArg (fun f : (ZMod (p^2))[X] => f.comp (X^p)) hQ
  simp only [sub_comp, mul_comp, C_comp] at H
  rw [← sparse hp (n / p), Nat.div_mul_cancel hn] at H
  refine ⟨V, Q.comp (X^p), ?_⟩
  rw [red_sub, red_mul, hc, hV, sparse hp n, Nat.mul_div_cancel _ hp.pos]
  exact H

def shrink (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => if n%(p*p)=0 then shrink p (n/p) k else n

lemma shrink_sound {p n : ℕ} (hp : p.Prime) (k : ℕ) (h : Carries p (shrink p n k)) :
    Carries p n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [shrink] at h
    split at h
    · rename_i h0
      obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h0
      have he : n=(a*p)*p := by rw [ha]; ring
      rw [he, Nat.mul_div_cancel _ hp.pos] at h
      rw [he]
      exact transport hp (dvd_mul_left _ _) (ih h)
    · exact h

/- The scalar z packs the coefficients of U as base-p digits, with the
highest-degree coefficient stored in the least significant digit. -/
def unpack (p z : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => z%p :: unpack p (z/p) k

def route (v p : ℕ) (u : List ℕ) : Bool :=
  if v%p=0 ∧ 1 < v/p ∧ 5*(v/p)^2 < v then shortCheck (v/p) p u
  else verify v p u

lemma route_sound {p v : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < v/p)
    (h : route v p u = true) : Carries p v := by
  unfold route at h
  split at h
  · rename_i hf
    have H := shortCheck_sound hp ha h
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hf.1)] at H
    exact H
  · exact verify_sound hp ha h

def quick (n p z : ℕ) : Bool :=
  let v := shrink p n 14
  decide (0 < v/p) && route v p (unpack p z (v/p))

lemma quick_sound {n p z : ℕ} (hp : p.Prime) (h : quick n p z = true) :
    Carries p n := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
  exact shrink_sound hp 14 (route_sound hp h.1 h.2)

end SunCluster10001To10300Odd

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster10001To10300Odd.Binary

lemma val_central_succ (n : ℕ) :
    padicValNat 2 (n+1) + padicValNat 2 (n+1).centralBinom =
      1 + padicValNat 2 n.centralBinom := by
  have hr := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ n)
  have ho : padicValNat 2 (2*n+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simpa only [padicValNat.mul (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (show 2 * (2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : 2 ≠ 0) (show 2*n+1 ≠ 0 by omega), padicValNat_self,
    ho, add_zero] using hr

lemma val_central_bound {k n : ℕ} (h : k ≤ n) :
    padicValNat 2 n.centralBinom + k ≤ padicValNat 2 k.centralBinom + n := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ m h ih =>
    have := val_central_succ m
    omega

end SunCluster10001To10300Odd.Binary
open Polynomial Finset

namespace SunCluster10001To10300Odd.Binary

lemma central_digit_sum (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
  have hd : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
      simp
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [← two_mul n, hd] at h
  simpa using h

lemma val_central_twice (n : ℕ) : padicValNat 2 (2*n).centralBinom = padicValNat 2 n.centralBinom := by
  rw [central_digit_sum, central_digit_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
    simp

lemma val_central_twice_add_one (n : ℕ) :
    padicValNat 2 (2*n+1).centralBinom = 1 + padicValNat 2 n.centralBinom := by
  have h := val_central_succ (2*n)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1), zero_add, val_central_twice] at h
  exact h

lemma val_central_weight (r : ℕ) {n k : ℕ} (hk : k < n) (hd : 2^r ∣ n) :
    2^r * padicValNat 2 n.centralBinom + k ≤
      2^r * padicValNat 2 k.centralBinom + n := by
  induction r generalizing n k with
  | zero =>
    simpa using val_central_bound hk.le
  | succ r ih =>
    obtain ⟨t, ht⟩ := hd
    let m := 2^r * t
    have hn : n = 2*m := by rw [ht, pow_succ' 2 r, mul_assoc]
    have hm : 2^r ∣ m := ⟨t, rfl⟩
    rw [hn] at hk ⊢
    let l := k/2
    have hl : l < m := by dsimp [l]; omega
    have hi := ih hl hm
    have hcases : k = 2*l ∨ k = 2*l+1 := by dsimp [l]; omega
    rw [pow_succ' 2 r, val_central_twice]
    have hp : 0 < 2^r := by positivity
    rcases hcases with he | ho
    · rw [he, val_central_twice]
      nlinarith only [hi]
    · rw [ho, val_central_twice_add_one]
      nlinarith only [hi, hp]

lemma val_central_gap {n k d r : ℕ} (hk : k < n) (hd : 2^r ∣ n) (hlt : d < 2^r) :
    d * padicValNat 2 n.centralBinom < d * padicValNat 2 k.centralBinom + (n-k) := by
  have h := val_central_weight r hk hd
  by_cases hc : padicValNat 2 n.centralBinom ≤ padicValNat 2 k.centralBinom
  · have := Nat.mul_le_mul_left d hc
    omega
  · let e := padicValNat 2 n.centralBinom - padicValNat 2 k.centralBinom
    have he : e + padicValNat 2 k.centralBinom = padicValNat 2 n.centralBinom := by dsimp [e]; omega
    have he0 : 0 < e := by dsimp [e]; omega
    rw [← he, mul_add] at h ⊢
    have := Nat.mul_lt_mul_of_pos_right hlt he0
    omega

/-- Expand the power of a sum. The strict valuation gain from each chosen
term adds up to a full extra factor of two in every product. -/
lemma sum_power_dvd {R : Type*} [CommRing R] {a : R} {d s : ℕ} (hd : 0 < d)
    (ha : (2 : R) ∣ a^d) (t : Finset ℕ) (c : ℕ → R) (v : ℕ → ℕ)
    (hc : ∀ j ∈ t, (2 : R)^(v j) ∣ c j)
    (hv : ∀ j ∈ t, d*s < d*v j + j) :
    (2 : R)^(d*s+1) ∣ (∑ j ∈ t, c j * a^j)^d := by
  classical
  rw [Finset.sum_pow']
  apply Finset.dvd_sum
  intro p hp
  have hp' (i : Fin d) := Fintype.mem_piFinset.mp hp i
  let V := ∑ i : Fin d, v (p i)
  let J := ∑ i : Fin d, p i
  have hE : d*(d*s+1) ≤ d*V + J := by
    have he := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => Nat.succ_le_iff.mpr (hv (p i) (hp' i)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, V, J] using he
  have hbound : d*s+1 ≤ V+J/d := by
    by_cases hh : d*s+1 ≤ V
    · exact hh.trans (Nat.le_add_right _ _)
    · let e := d*s+1-V
      have hsum : e+V=d*s+1 := by dsimp [e]; omega
      rw [← hsum, mul_add] at hE
      have hdiv : e ≤ J/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
      omega
  have hC : (2 : R)^V ∣ ∏ i : Fin d, c (p i) := by
    simpa only [V, prod_pow_eq_pow_sum] using
      (Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin d)))
        (fun i => (2 : R)^(v (p i))) (fun i => c (p i)) (fun i _ => hc _ (hp' i)))
  have hA : (2 : R)^(J/d) ∣ a^J := by
    have h1 := pow_dvd_pow_of_dvd ha (J/d)
    rw [← pow_mul] at h1
    exact h1.trans (pow_dvd_pow a (Nat.mul_div_le J d))
  apply (pow_dvd_pow (2 : R) hbound).trans
  rw [pow_add, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact mul_dvd_mul hC hA

lemma root_power {q : ℤ[X]} {d : ℕ}
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    (2 : AdjoinRoot q) ∣ (AdjoinRoot.root q)^d := by
  have h : C (2 : ℤ) ∣ X^d-q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have hz : (X^d-q).map (Int.castRingHom (ZMod 2)) = 0 := by simp [hmod]
    simpa using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
  simpa [map_ofNat] using map_dvd (AdjoinRoot.mk q) h

lemma scalar_dvd {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) {a b : ℤ}
    (h : (a : AdjoinRoot q) ∣ (b : AdjoinRoot q)) : a ∣ b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨((AdjoinRoot.modByMonicHom hm) w).coeff 0, ?_⟩
  have hr : (AdjoinRoot.mk q) (C b) = a • w := by simpa [zsmul_eq_mul] using hw
  have hr' := congrArg (fun z => ((AdjoinRoot.modByMonicHom hm) z).coeff 0) hr
  have hb : (C b : ℤ[X]) %ₘ q = C b := (modByMonic_eq_self_iff hm).mpr
    (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hd))
  simp only [AdjoinRoot.modByMonicHom_mk, hb, coeff_C_zero, map_smul, coeff_smul] at hr'
  simpa [zsmul_eq_mul] using hr'

/-- A monic factor reducing to X^d cannot have positive degree below the
largest power of two dividing the degree of the original polynomial. -/
lemma small_degree_not_dvd {n r d : ℕ} (hd : 2^r ∣ n) (hdpos : 0 < d) (hlt : d < 2^r)
    {q : ℤ[X]} (hm : q.Monic) (hdeg : q.natDegree = d)
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    ¬ q ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  intro h
  let s := padicValNat 2 n.centralBinom
  let a := AdjoinRoot.root q
  let c (j : ℕ) : AdjoinRoot q := ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : AdjoinRoot q)
  let v (j : ℕ) := padicValNat 2 (n-j).centralBinom
  let terms := (range (n+1)).erase 0
  have hw (j : ℕ) (hj : j ∈ terms) : d*s < d*v j+j := by
    have hjn : j ≤ n := by simpa using (mem_of_mem_erase hj : j ∈ range (n+1))
    have hjpos : j ≠ 0 := ne_of_mem_erase hj
    have hv := val_central_gap (k := n-j) (n := n) (by omega) hd hlt
    simpa only [s, v, Nat.sub_sub_self hjn] using hv
  have hc (j : ℕ) (_ : j ∈ terms) : (2 : AdjoinRoot q)^(v j) ∣ c j := by
    have hB : (2 : AdjoinRoot q) ^ padicValNat 2 (n-j).centralBinom ∣
        ((n-j).centralBinom : AdjoinRoot q) := by
      exact_mod_cast (map_dvd (Nat.castRingHom (AdjoinRoot q)) (pow_padicValNat_dvd (p:=2) (n:=(n-j).centralBinom)))
    simpa [c, v] using dvd_mul_of_dvd_right hB ((n.choose (n-j):AdjoinRoot q)^2)
  have hrest := sum_power_dvd hdpos (root_power hmod) terms c v hc hw
  have hsum : ∑ j ∈ range (n+1), c j * a^j = 0 := by
    simpa [c, a] using (AdjoinRoot.mk_eq_zero (f := q)).mpr h
  have hadd := sum_erase_add (range (n+1)) (fun j => c j * a^j) (by simp : 0 ∈ range (n+1))
  rw [hsum] at hadd
  have hrest' : ∑ j ∈ terms, c j * a^j = -(n.centralBinom : AdjoinRoot q) := by
    simpa only [terms, c, Nat.sub_zero, Nat.choose_self, one_pow, one_mul, pow_zero, mul_one]
      using eq_neg_of_add_eq_zero_left hadd
  change (2 : AdjoinRoot q)^(d*s+1) ∣ (∑ j ∈ terms, c j * a^j)^d at hrest
  rw [hrest', neg_pow, IsUnit.dvd_mul_left (IsUnit.pow d isUnit_neg_one)] at hrest
  have hi : ((2^(d*s+1) : ℕ) : ℤ) ∣ (n.centralBinom^d : ℕ) := by
    apply scalar_dvd hm (by omega)
    simpa using hrest
  have hn : 2^(padicValNat 2 (n.centralBinom^d)+1) ∣ n.centralBinom^d := by
    rw [padicValNat.pow]
    exact_mod_cast hi
  exact pow_succ_padicValNat_not_dvd (p := 2) (pow_ne_zero d (Nat.centralBinom_ne_zero n)) hn

end SunCluster10001To10300Odd.Binary

open Polynomial Finset
namespace SunCluster10001To10300Odd.Binary

lemma lift_reverse_factor {F : ℤ[X]} {G q : ℚ[X]} {n : ℕ}
    (hF : F.Monic) (hfr : F.map (algebraMap ℤ ℚ) = G.reverse)
    (h2 : F.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hG : G.coeff 0 ≠ 0) (hdvd : q ∣ G) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧ P ∣ F := by
  obtain ⟨s, hs⟩ := hdvd
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hs, mul_coeff_zero] at hG
    exact left_ne_zero_of_mul hG
  have hrev : q.reverse ∣ F.map (algebraMap ℤ ℚ) :=
    ⟨s.reverse, by rw [hfr, hs, reverse_mul_of_domain]⟩
  have hqn : q.reverse ≠ 0 := ne_zero_of_dvd_ne_zero (hF.map _).ne_zero hrev
  let u := q.reverse * C q.reverse.leadingCoeff⁻¹
  have um : u.Monic := monic_mul_leadingCoeff_inv hqn
  have ua : Associated u q.reverse :=
    (associated_mul_isUnit_left_iff (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)).isUnit)).mpr (Associated.refl _)
  have ud : u ∣ F.map (algebraMap ℤ ℚ) := ua.dvd_iff_dvd_left.mpr hrev
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF ud
  rw [um.leadingCoeff, C_1, mul_one] at hP
  have pm : P.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hP ▸ um)
  have pd : P ∣ F := hF.dvd_of_fraction_map_dvd_fraction_map pm (hP ▸ ud)
  have hd : P.natDegree = q.natDegree := by
    rw [← pm.natDegree_map (algebraMap ℤ ℚ), hP]
    dsimp only [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)), reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (.inr hq0), Nat.sub_zero]
  refine ⟨P, pm, hd, ?_, pd⟩
  have div := map_dvd (Int.castRingHom (ZMod 2)) pd
  rw [h2] at div
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) n).mp div
  have eq := eq_of_monic_of_associated (pm.map _) (monic_X_pow k) hassoc
  have hk := congrArg natDegree eq
  rw [pm.natDegree_map, natDegree_X_pow, hd] at hk
  rwa [hk]

lemma reverse_factor (n : ℕ) {q : ℚ[X]}
    (hq : q ∣ ∑ k ∈ range (n+1), C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℚ) * X^k) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧
      P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  let A (k : ℕ) := n.choose k ^ 2 * k.centralBinom
  let F : ℤ[X] := ∑ j ∈ range (n+1), C (A (n-j) : ℤ) * X^j
  let G : ℚ[X] := ∑ k ∈ range (n+1), C (A k : ℚ) * X^k
  have hcf (k : ℕ) : F.coeff k = if k ≤ n then (A (n-k) : ℤ) else 0 := by
    dsimp only [F]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hcg (k : ℕ) : G.coeff k = if k ≤ n then (A k : ℚ) else 0 := by
    dsimp only [G]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hz : A 0 = 1 := by simp [A]
  have hdF : F.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcf,hi.not_ge]) (by simp [hcf,hz])
  have hdG : G.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcg,hi.not_ge])
    (by simpa [hcg,A] using (Nat.centralBinom_pos n).ne')
  have hm : F.Monic := by rw [Monic, ← coeff_natDegree, hdF, hcf]; simp [hz]
  have hr : F.map (algebraMap ℤ ℚ) = G.reverse := by
    ext k
    rw [coeff_map, hcf, coeff_reverse, hdG]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, hcg, if_pos (Nat.sub_le _ _)]
      simp
    · rw [if_neg hk, revAt_eq_self_of_lt (by omega), hcg, if_neg hk, map_zero]
  have hmod : F.map (Int.castRingHom (ZMod 2)) = X ^ n := by
    ext k
    rw [coeff_map, hcf, coeff_X_pow]
    by_cases hk : k = n
    · subst k; simp [hz]
    by_cases hkn : k ≤ n
    · have hd : 2 ∣ A (n-k) :=
        dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
      simpa [hk, hkn] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    · simp [hk, hkn]
  exact lift_reverse_factor hm hr hmod (by simp [hcg,hz]) hq

end SunCluster10001To10300Odd.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster10001To10300Odd

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/- Trial division up to 102 suffices for the primes used here. -/
def primeCheck (p : ℕ) :=
  if p ≤ 102 then decide p.Prime
  else decide (p < 103^2 ∧ p.Coprime (Nat.factorial 102))

lemma primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    rw [decide_eq_true_eq] at h
    obtain ⟨hhi,hc⟩ := h
    by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have he := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    nlinarith

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! A final linear factor can be excluded cheaply by evaluating the two
small Lucas factors, instead of evaluating the original large polynomial. -/

def value (m x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c::cs => (c*x^cs.length + value m x cs) % m

lemma value_sound (m x : ℕ) (cs : List ℕ) :
    (value m x cs : ZMod m) = (word m cs).eval (x : ZMod m) := by
  induction cs with
  | nil => simp [value, word]
  | cons c cs ih => simp [value, word, ZMod.natCast_mod, ih]

def rootFree (n p : ℕ) :=
  (List.range p).all fun i =>
    (value p i (row (n/p)) * value p i (row (n%p))) % p != 0

lemma lucas (n p : ℕ) [Fact p.Prime] (hb : n%p*2 < p) :
    red p (P n) = red p (P (n/p))^p * red p (P (n%p)) := by
  have he := lucas_product (a:=n/p) hb
  rw [Nat.mul_comm (n/p) p, Nat.div_add_mod] at he
  exact he

lemma rootFree_sound {n p : ℕ} (hp : p.Prime) (hb : n%p*2 < p)
    (h : rootFree n p = true) (x : ZMod p) : ¬(red p (P n)).IsRoot x := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := List.all_eq_true.mp h x.val (List.mem_range.mpr (ZMod.val_lt x))
  rw [bne_iff_ne] at hv
  intro hx
  apply hv
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, value_sound, value_sound,
    row_sound, row_sound, ZMod.natCast_zmod_val]
  rw [IsRoot, lucas n p hb, eval_mul, eval_pow, ZMod.pow_card] at hx
  exact hx

/-! For the residual quadratic tests use an explicit inverse of
X^(p²) - X modulo P_b over the finite field. -/

def quadWord (p : ℕ) := 1 :: (List.replicate (p^2-2) 0 ++ [p-1, 0])

lemma quadWord_sound {p : ℕ} (hp : p.Prime) :
    word p (quadWord p) = (X : (ZMod p)[X])^(p^2)-X := by
  have hw (l : ℕ) (cs : List ℕ) : word p (List.replicate l 0 ++ cs) = word p cs := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  have h2 := hp.two_le
  have hlen : (List.replicate (p^2-2) 0 ++ [p-1,0] : List ℕ).length = p^2 := by
    rw [List.length_append, List.length_replicate]
    exact Nat.sub_add_cancel (by nlinarith : 2 ≤ p^2)
  rw [quadWord, word, hlen, hw, word, word, word]
  simp [Nat.cast_sub hp.one_lt.le]
  ring

def quadFree (p b : ℕ) (v : List ℕ) :=
  cert p b 1 (quadWord p).length v (fun z => reduceRow p z b 1 (quadWord p))

lemma quadFree_sound {p b : ℕ} {v : List ℕ} (hp : p.Prime) (hb : 0 < b)
    (h : quadFree p b v = true) {A : ℤ[X]} (hm : A.Monic)
    (hpos : 0 < A.natDegree) (hdeg : A.natDegree ≤ 2)
    (hd : red p A ∣ red p (P b)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have H := cert_sound (cs:=quadWord p) (u:=v) hp.pos hb h
  rw [quadWord_sound hp, Nat.cast_one, map_one] at H
  have he : (red p A).natDegree = A.natDegree := hm.natDegree_map _
  obtain ⟨R, hr, hR⟩ := exists_irreducible_of_natDegree_ne_zero
    (show (red p A).natDegree ≠ 0 by omega)
  have hlo := Irreducible.natDegree_pos hr
  have hhi := natDegree_le_of_dvd hR (show red p A ≠ 0 from (hm.map _).ne_zero)
  have hdiv : R.natDegree ∣ 2 := by
    rcases (show R.natDegree=1 ∨ R.natDegree=2 by omega) with he'|he' <;> simp [he']
  have hf := hr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdiv
  rw [Nat.card_zmod] at hf
  have h1 := dvd_mul_of_dvd_right hf (word p v)
  have h2 := hR.trans (hd.trans H)
  exact hr.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right h1).mp h2))

inductive EndTest where
  | binary (r : ℕ)
  | one (p : ℕ)
  | two (p : ℕ) (u v : List ℕ)

abbrev Chain := List (ℕ × ℕ)

def accepts (n : ℕ) (e : EndTest) : ℕ → Chain → Bool
  | d, [] => match e with
    | .binary r => decide (2^r ∣ n ∧ d < 2^r)
    | .one p => decide (d ≤ 1 ∧ primeCheck p = true ∧ n%p*2 < p) && rootFree n p
    | .two p u v =>
      decide (d ≤ 2 ∧ primeCheck p = true ∧ 0 < n/p ∧ d < p ∧ 0 < n%p ∧ n%p*2 < p) &&
        verify n p u && quadFree p (n%p) v
  | d, (p,u)::tail =>
      decide (primeCheck p = true ∧ d < p ∧ n%p*2 < p) &&
        quick n p u && accepts n e (n%p) tail

lemma support {n p : ℕ} {A : ℤ[X]} {u : List ℕ} (hp : p.Prime) (ha : 0 < n/p)
    (hb : n%p*2 < p) (hv : verify n p u = true) (hm : A.Monic) (hdiv : A ∣ P n)
    (hs : A.natDegree < p) : red p A ∣ red p (P (n%p)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,hU⟩ := verify_sound hp ha hv
  exact cluster_support hp hm (Pmd (n/p)).1 hdiv hs (lucas n p hb) hU

lemma excludes {n d : ℕ} {e : EndTest} {chain : Chain} {A : ℤ[X]} (hm : A.Monic)
    (hdiv : A ∣ P n) (hmod : red 2 A = X^A.natDegree) (hpos : 0 < A.natDegree)
    (hdeg : A.natDegree ≤ d) (h : accepts n e d chain = true) : False := by
  induction chain generalizing d with
  | nil =>
    cases e with
    | binary r =>
      simp only [accepts, decide_eq_true_eq] at h
      exact Binary.small_degree_not_dvd h.1 hpos (hdeg.trans_lt h.2) hm rfl hmod hdiv
    | one p =>
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs,hp,hb⟩,he⟩ := h
      have hp := primeCheck_sound hp
      let : Fact p.Prime := ⟨hp⟩
      have ha := hm.map (Int.castRingHom (ZMod p))
      have hd : (red p A).natDegree = 1 :=
        (hm.natDegree_map _).trans (by omega)
      obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq ha.ne_zero).mpr hd)
      exact rootFree_sound hp hb he x (hx.dvd (Polynomial.map_dvd _ hdiv))
    | two p u v =>
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hs,hp,ha,hlt,hb0,hb⟩,hv⟩,hx⟩ := h
      have hp := primeCheck_sound hp
      exact quadFree_sound hp hb0 hx hm hpos (hdeg.trans hs)
        (support hp ha hb hv hm hdiv (hdeg.trans_lt hlt))
  | cons edge tail ih =>
    obtain ⟨p,u⟩ := edge
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hd,hb⟩,hv⟩,ht⟩ := h
    have hp := primeCheck_sound hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := quick_sound hp hv
    have H := cluster_support hp hm (Pmd (n/p)).1 hdiv (hdeg.trans_lt hd) (lucas n p hb) hU
    have hG := (Pmd (n%p)).1
    have hi := natDegree_le_of_dvd H (show red p (P (n%p)) ≠ 0 from (hG.map _).ne_zero)
    rw [red, hm.natDegree_map, red, hG.natDegree_map, (Pmd _).2] at hi
    exact ih hi ht

lemma checked {n : ℕ} (e : EndTest) (chain : Chain)
    (h : (decide (0 < n) && accepts n e (n/2) chain) = true) : Irreducible (g n) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdeg := g_natDegree n
  have hp : 0 < (g n).natDegree := by omega
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hp)
    (not_isUnit_of_natDegree_pos _ hp)).mpr
  intro f _hf hfdeg hfdiv
  rw [mem_Ioc, hdeg] at hfdeg
  obtain ⟨A, hm, ha, hmod, hdiv⟩ := Binary.reverse_factor n hfdiv
  rw [← ha] at hfdeg hmod
  exact excludes hm (n:=n) hdiv hmod hfdeg.1 hfdeg.2 h.2

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

/-! A ticket gives either a prime-power argument or a complete degree
certificate. Each list covers consecutive odd integers starting at the indicated
lower endpoint. -/

inductive Ticket where
  | power (p r : ℕ)
  | solve (e : EndTest) (chain : Chain)

def Ticket.valid (n : ℕ) : Ticket → Bool
  | .power p r => decide (primeCheck p = true ∧ n = p^(r+1) ∧ (p=2 ∨ 2^(p-1) % (p^2) ≠ 1))
  | .solve e chain => decide (0 < n) && accepts n e (n/2) chain

def allValid : ℕ → List Ticket → Bool
  | _, [] => true
  | l, t::ts => t.valid l && allValid (l+2) ts

abbrev Scope (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → n % 2 = 1 → Irreducible (g n)

lemma certify (l : ℕ) (ts : List Ticket) (h : allValid l ts = true)
    (hlo : l % 2 = 1) : Scope l (l + 2*ts.length) := by
  intro n hl hu hn
  induction ts generalizing l with
  | nil => simp at hu; omega
  | cons t ts ih =>
    rw [allValid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hlt
    · obtain ⟨ht,_⟩ := h
      cases t with
      | power p r =>
        rw [Ticket.valid, decide_eq_true_eq] at ht
        obtain ⟨hp,hpow,hc⟩ := ht
        have hp := primeCheck_sound hp
        rw [hpow]
        by_cases he : p=2
        · subst p
          exact OMA.R_oeis_a002893_R1.PrimePower.barrucand_irreducible_two_pow (r+1)
        · apply OMA.R_oeis_a002893_R1.PrimePower.sun_primePower hp he
          intro hmod
          have hp2 := hp.two_le
          change 2^(p-1) % p^2 = 1 % p^2 at hmod
          rw [Nat.mod_eq_of_lt (by nlinarith : 1 < p^2)] at hmod
          exact (hc.resolve_left he) hmod
      | solve e chain => exact checked e chain ht
    · rw [List.length_cons] at hu
      exact ih (l+2) h.2 (by omega) (by omega) (by omega)

lemma append {l m u : ℕ} (a : Scope l m) (b : Scope m u) : Scope l u := by
  intro n hl hu hn
  rcases lt_or_ge n m with hm | hm
  · exact a n hl hm hn
  · exact b n hm hu hn

end SunCluster10001To10300Odd

namespace SunCluster10001To10300Odd

-- 奇数次数の数値表を8件ずつLeanのカーネルで確認する。
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10001 : Scope 10001 10017 :=
    certify 10001 [
      .solve (.binary 0) [(9973,5501),(137,69804084459569590399737137683429261855869239579714111660094381279303849740733072575757839116471947395283145338004226171776848100415506855367447967960010108)],
      .solve (.binary 0) [(9973,5195),(1429,1730639229351723252173)],
      .solve (.binary 0) [(9973,4157),(1429,6594889739916550940810),(29,1045090227384504498985493851069331347642789440979658455919416920009988269935708755755739975396653544824574983536621467326887683016287389478175712995452982106346501834796846858458099020233325672961142387162914902701488083304008141501074979698833964233450678929325695304514851389136388384371163285169793852629772566012137106753539679966655100197957768419371342773720197555003068580166755821638592005268427232599192454328780964828113162535308685595994662427039553277090192752893527836851321300005033354921579)],
      .power 10007 0,
      .power 10009 0,
      .solve (.binary 0) [(10009,6058),(71,885158068227531315844381893042646697682515266496953095568394633087785015953003975412882743591860668961721029703414836274719495821827015660981990579618190588725945912779121761590052676253331660424196726280089326814518159582910345950113498234860825346206346735755)],
      .solve (.binary 0) [(10009,6890),(31,38687112169155976519668408773753753408902533804153981508576083798686857462459905172173143036353872232805178779577326222408637865611123398044513361015660374338583241444672258756959419269237289255921870263641225921102348412671801102708000288484240143614986016173849793593675147321807535995453002771168444898051854546512535836631186844925758515737036110157519379270682946197132448993848527984134608888473822446316351729722260596791098556725024600023862270879282977748441238125505812295)],
      .solve (.binary 0) [(10009,3712),(2003,15223348725478536)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10017 : Scope 10017 10033 :=
    certify 10017 [
      .solve (.binary 0) [(10009,3502),(53,55417521158063555782376186724776813154186641691414165327008577210924342173293469675071434257496676323087988899597011827083236710957428919822748251163927103898674962475103406221530044643914957454616243028029232795391844001155167110186743150444258563939705403199610926638070629135912678644925671737978421037788479849029701697083)],
      .solve (.binary 0) [(10009,7884),(233,59090476626664518933836007335662219595288182651139983241290456823231998187739599571463186278699804830)],
      .solve (.binary 0) [(10009,2991),(911,140259326868663350548658750932375)],
      .solve (.binary 0) [(10009,7606),(257,4467102643778835108669372433944488740331876257333964257849650840299839297577874348223551690456)],
      .solve (.binary 0) [(10009,8930),(401,539542498577707045690395839684100297425509030617370865955426851)],
      .solve (.binary 0) [(10009,8437),(271,405375678856406124961447458382962933770902691826216174445668311693927187753503962596214268)],
      .solve (.binary 0) [(10009,5923),(3343,23017463910)],
      .solve (.binary 0) [(10009,3655),(1433,4299240267357047678445)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10033 : Scope 10033 10049 :=
    certify 10033 [
      .solve (.binary 0) [(10009,4057),(127,10994434764043028533352602656581688263062188996023886387596470413033112597911354622826800999991759574362454106490675742073812478090053745829349664419833970099882041111)],
      .solve (.binary 0) [(10009,2327),(223,3005295053901253971234269104615973014671805558528595617088668309491105631779266068712074145124378192087012)],
      .power 10037 0,
      .power 10039 0,
      .solve (.binary 0) [(10039,5615),(3347,19085445148)],
      .solve (.binary 0) [(10039,7342),(83,15884835969130244700528645088526762334071024212683357654114378140274937460602943965956771497782272937260179397407846715344515999177233224998493928705867294968864887567863407566015251321917447150526721506118224459150277888520676173953)],
      .solve (.binary 0) [(10039,6525),(41,59502271428231074209623982395076296845891561525851833581513718237029279740878058953820225728210487187104332315921692442975735004395644062142537065288070756375420355475427880731274604185505799312147052379412482463707325099010067298788096517918908753584121681123882958996632828553577655855769496669566437415916957309282117006654648506141241582822047316224224140701240225171357173832003830171817353)],
      .solve (.binary 0) [(10039,9028),(197,908656751727173886877215171602257469422203662636946369865823182438101908610148009042106546660368217334543414492619401)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10049 : Scope 10049 10065 :=
    certify 10049 [
      .solve (.binary 0) [(10039,5865),(773,1302477996558699324451452081148849225)],
      .solve (.two 157 [116, 4, 102, 115, 27, 69, 14, 0, 28, 129, 150, 111, 86, 129, 117, 57, 111, 152, 54, 77, 132, 141, 3, 72, 104, 52, 22, 131, 77, 102, 77, 141, 127, 35, 109, 147, 61, 127, 121, 130, 35, 63, 71, 57, 103, 31, 76, 1, 117, 0, 39, 38, 95, 64, 60, 93, 19, 78, 134, 91, 53, 104, 41, 52] [66, 155, 18]) [(10039,9493),(773,4831563533781610529966218440888033688)],
      .solve (.binary 0) [(10039,8931),(1117,310383156667673363673902635)],
      .solve (.binary 0) [(10039,7942),(2011,29159248990429652)],
      .solve (.binary 0) [(10039,7402),(113,14061261379787700628206732662857748029431278715925884141023723254005256652823692531184509661090780561565391547836136725646586136038700753037250216234582159293357461419120763854558112)],
      .solve (.binary 0) [(10039,313),(479,79080831832653234000092201733990948086200995010441219003)],
      .power 10061 0,
      .solve (.binary 0) [(10061,7567),(347,31707654392733928451435347523990486534032346893433671605673068080847626368)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10065 : Scope 10065 10081 :=
    certify 10065 [
      .solve (.binary 0) [(10061,6087),(61,186730042685151836138148609181528974532045985684953381349247700509009342929366687320933429165589907208883125643923408408010847108080656849776208041594693896449661439860355268860650067960260442972081234953871594790071135914263726146598870983261769807840490777372639029057340341525820566689218178)],
      .power 10067 0,
      .power 10069 0,
      .solve (.binary 0) [(10069,5151),(373,600161072347943674622243038783784437360794582329374769035487203374237)],
      .solve (.binary 0) [(10069,3466),(1439,12395517038475384874668)],
      .solve (.two 107 [103, 54, 92, 35, 25, 90, 59, 7, 63, 50, 31, 59, 67, 8, 90, 27, 26, 101, 96, 11, 65, 13, 87, 19, 95, 104, 69, 64, 59, 28, 79, 104, 49, 46, 55, 85, 77, 99, 10, 27, 11, 73, 24, 73, 59, 47, 99, 58, 38, 23, 40, 57, 49, 51, 6, 65, 66, 106, 68, 74, 33, 47, 104, 34, 79, 93, 25, 45, 46, 32, 55, 17, 93, 8, 73, 3, 82, 71, 27, 38, 77, 22, 85, 69, 24, 70, 5, 14, 20, 100, 35, 84, 10, 2] [23, 31, 16, 91, 54, 48, 93, 10, 99, 11, 50, 59, 43, 95, 73, 36, 81]) [(10069,9197),(1439,2449417809116250424796)],
      .solve (.binary 0) [(10069,437),(3359,24845319551)],
      .power 10079 0] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10081 : Scope 10081 10097 :=
    certify 10081 [
      .solve (.binary 0) [(10079,9908),(593,87660815850757384865310541219737111286154136472)],
      .solve (.binary 0) [(10079,7392),(3361,28173296125)],
      .solve (.binary 0) [(10079,6909),(2017,25138415700875867)],
      .solve (.binary 0) [(10079,4181),(131,3270984311699497457384200123485072837840688955493114071392610754067402592837812915726593701335803961376542426591294005765918284986243351507520883443557333901064285)],
      .solve (.binary 0) [(10079,5599),(59,22175426165970427464502121201801203011466174141396490866816210399972796226411447794342097325462965171107421738732513372244532395722086992979828651632033568380867994675516976446232594882362628332441249853540218094158000439582749345593869529151067079691307146700051498432959280553322884862532228398804248)],
      .power 10091 0,
      .power 10093 0,
      .solve (.binary 0) [(10093,2494),(673,1545906848821392448650482416990656179040252)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10097 : Scope 10097 10113 :=
    certify 10097 [
      .solve (.binary 0) [(10093,5928),(439,5800310646535107590063085797434536349722744655851981687896100)],
      .power 10099 0,
      .solve (.binary 0) [(10099,6799),(37,127123614417685622091624721592131285575892645680237422025760417862376928735141298364740029463927694375473019510326483271326128348697993757481887461844922632052550284676483931288205249825686736389635918408324394443183902139232347025428012896532398099965155600867108447505777737546893842324994436487562216450182675859188619136487913317940001214383316527475311839486136459163509532545383674793593432242002143438276628452989828835676)],
      .power 10103 0,
      .solve (.binary 0) [(10103,2520),(47,148376217482607130899755194352846140325945911305505663826127991072753749922003036795692152659730695862103359729107501841520739367727664547066556655770692481357101614668134253225300128842553002791974936750451776244585023252875809591394362115357487952686435924287632613092681839485998204658570586855095569325011981217675039855559859734720459989975186346208975894)],
      .solve (.binary 0) [(10103,8894),(1123,503742645779807299020610068)],
      .solve (.binary 0) [(10103,5134),(919,144180981634510796957870052460105)],
      .power 10111 0] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10113 : Scope 10113 10129 :=
    certify 10113 [
      .solve (.binary 0) [(10111,864),(3371,29903208734)],
      .solve (.one 37) [(10111,8150),(389,13929339280507180171095489635221684442974367094174308508420392407776)],
      .solve (.binary 0) [(10111,146),(151,51856240644491563332398318307690571315834404658747170950378062354506770450931282934991697859278847919802414812382758327469982768337691956086101527)],
      .solve (.binary 0) [(10111,4444),(3373,4550372059)],
      .solve (.binary 0) [(10111,2579),(349,24971792643347493228844747544825932627920700089524238996921858339384895962)],
      .solve (.binary 0) [(10111,2876),(191,7495102599521468604640951671569500569326728923708579245405848764817315845652110373363208155027723337630907521438051636359)],
      .solve (.one 157) [(10111,1961),(2531,31029187250976)],
      .solve (.binary 0) [(10111,6067),(41,211160338571808031020131152635146738526854477202195836992644452272624806060636445414679191133323524467784438835970371599690006717585476586462011123325204709638951774512715107201013096881014348531366173184557266577465584174160813235170075958316660271625124038291897335825071366715832948737165570407234685424391854658357120232455459905599108155792774861363200106522536475074354998722882638557553879625)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10129 : Scope 10129 10145 :=
    certify 10129 [
      .solve (.binary 0) [(10111,6705),(1447,9659072259558281665476)],
      .solve (.binary 0) [(10111,845),(307,8841011600109790517027735525536820775342693753322854372571424170257663018235972079)],
      .power 10133 0,
      .solve (.binary 0) [(10133,5654),(2027,8057037792200181)],
      .solve (.binary 0) [(10133,9862),(109,221987130588210489590131464491373856786724917685160013009929083974686460985405458677386631010949154217992468441828874400601604512863739291389821480501582768501685149880656602371935508777475)],
      .power 10139 0,
      .power 10141 0,
      .solve (.one 37) [(10141,523),(461,1743297609444586590826213896756108455213871213796268840321)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10145 : Scope 10145 10161 :=
    certify 10145 [
      .solve (.binary 0) [(10141,7583),(2029,11781044553754181)],
      .solve (.binary 0) [(10141,1499),(139,1684552477216804764241180097924350283957771938538210881973549137830695360345510267714196379574269047900574685160047929572828995008146017567100706181739294476)],
      .solve (.binary 0) [(10141,3484),(199,538689897295841637961784190626295950984487098639638900863589853734732471929079660316265181659374557177595127001174445)],
      .power 10151 0,
      .solve (.two 139 [44, 133, 86, 6, 33, 121, 91, 95, 96, 80, 85, 104, 30, 2, 27, 31, 66, 86, 51, 72, 74, 80, 51, 115, 22, 99, 82, 10, 58, 107, 118, 112, 131, 85, 91, 124, 57, 74, 108, 80, 126, 79, 126, 87, 9, 66, 96, 102, 56, 67, 67, 15, 106, 123, 16, 96, 3, 80, 82, 62, 68, 45, 20, 137, 57, 102, 109, 108, 101, 24, 49, 16, 55] [97, 10, 79, 25, 88, 113]) [(10151,679)],
      .solve (.binary 0) [(10151,1598),(677,1773484851639944166980749058942148751557606)],
      .solve (.binary 0) [(10151,1054),(1451,11286357594621995308087)],
      .power 10159 0] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10161 : Scope 10161 10177 :=
    certify 10161 [
      .solve (.binary 0) [(10159,9876),(1129,2749167357381340602034223572)],
      .power 10163 0,
      .solve (.binary 0) [(10163,1183),(107,520376423417834352923795305865120354295827493740985882423250398728870666388146228987514128639159274707176795490073750964656370690227591750353713199394858986130699740609091591118291761845033654)],
      .solve (.binary 0) [(10163,495),(3389,31223883295)],
      .power 10169 0,
      .solve (.binary 0) [(10169,1237),(1453,9085176037449419317421)],
      .solve (.binary 0) [(10169,7667),(3391,15774675433)],
      .solve (.binary 0) [(10169,2939),(37,40720072418152964490868744328242475173019749874944005694787909084943134199160123176294042564206955243304616611977704552691793158005046810921511533285599897454103330415421969013135125829593739390934663809773982492941998542749484156508000745818298179462687404589824790480616715279340940832608868852632764917426015440814892684459021626649121315579496233343368186682240926797548559546162806059913204974631310866068787972448402249605487)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10177 : Scope 10177 10193 :=
    certify 10177 [
      .power 10177 0,
      .solve (.binary 0) [(10177,8662),(29,555282778844083920408415766848033768910856144012020470279203584717530336295854899326524008156749387379231062006332246190652060073163863285132452461947421732161209855390982368479105472761115024372156003824493081797791096245702676120582593175847208212509529615844432025350013263248183824505191862341483717034054754440095153340507304002788831023125639793788816552592290588718741993493811036847955809705687996035511752820273620872179168707605478266715385439428762526890227727410642922255917593483699977337776779689711)],
      .power 10181 0,
      .solve (.binary 0) [(10181,332),(599,156677619888212389117766989198334561086340104887)],
      .solve (.binary 0) [(10181,4269),(97,30612500302001827282628182111409255968319651275907930145073577474605190169382333745629598205375279286349835135310470516964872848835446453679947356785446394397718256215596260157664259730379687409346962680929409)],
      .solve (.binary 0) [(10181,3085),(167,2405077977766513611992524352579148392640812519966131574826880988443193540486645148454113965446673229058221538598611702631384308977042097)],
      .solve (.binary 0) [(10181,10143),(443,2862137111081980863882926440656228249642705731497906714017709)],
      .solve (.binary 0) [(10181,7396),(79,4725186293922730381435357112475118097506339627920647609502957901412584747721524485138510801588554858740749445172227581220063546131585426322681442205079380184722561698753879172815560744947193777648737271584768819816029671630594371444146279252335)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10193 : Scope 10193 10209 :=
    certify 10193 [
      .power 10193 0,
      .solve (.binary 0) [(10193,3006),(2039,11796214686620012)],
      .solve (.binary 0) [(10193,8893),(103,11956166563639479202654240281650640402195851521461741003662687871026517553218701470374141417191099945486373604200078447474691359630296894810330588615622952027908953109841291400495235253582331044705666)],
      .solve (.binary 0) [(10193,836),(47,148983205496276932845163866610740655754543326549880595405406082859475658951147056464445616615403371768367114980636611271348197288161789264320225492635093332353557063792538192829630837949699324734110301760371580583977384461656964281473313159527725668959639267255796076205860701448998737034961980166642807201633374929691120630641012572758395473800397858656904605114)],
      .power 101 1,
      .solve (.binary 0) [(10193,10081),(179,794420061721877641402859379498136617319768671908181334306747048805371282504949394606426547280236265396028177177666211363348469)],
      .solve (.binary 0) [(10193,6025),(157,6002082716646662555890314732248961812498755865112513948675687363962604533107321595558558803143824971020626562034256327590829748646034608724124)],
      .solve (.binary 0) [(10193,8020),(173,299399304745510785271299359989385444573393976755877325551331393096845083379572266701232885703616215909664680589203150421791736344740)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10209 : Scope 10209 10225 :=
    certify 10209 [
      .solve (.binary 0) [(10193,6113),(83,82297368829185647487565669540421868504622482256868475634208033141031440312224909666267583195985001619629062204298911806598367225562576857335812226063992434832281088370032328755738778722878443874082310163816459995003843378591099724341924)],
      .power 10211 0,
      .solve (.binary 0) [(10211,1954),(1459,13099948615151236149649)],
      .solve (.binary 0) [(10211,9382),(227,6284589378384265098907191044273239616676640753094771537534524626065587986012659029182936602617389070512387)],
      .solve (.binary 0) [(10211,1106),(601,36775113257874520903613496581495411719975493836)],
      .solve (.binary 0) [(10211,6615),(929,130976477165573252442002045379643)],
      .solve (.binary 0) [(10211,4919),(3407,14243379674)],
      .power 10223 0] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10225 : Scope 10225 10241 :=
    certify 10225 [
      .solve (.binary 0) [(10223,4356),(409,764326504922755520062338607634092791295014531660268995111194703)],
      .solve (.binary 0) [(10223,2700),(487,249472615302111744176135820526194445549149492862489266782)],
      .solve (.binary 0) [(10223,7164),(193,12584052848362141631413037095997486022494104900713409703432019939488917128062705763819200552101826206928010538432611541010)],
      .solve (.binary 0) [(10223,640),(787,25565756949102445658298520889190167595)],
      .solve (.binary 0) [(10223,3912),(379,3559135430804163976006984451229086326283989681250060608791068832865781)],
      .solve (.binary 0) [(10223,6826),(89,99314610471666727627332139542916726132279647001229287955054598339227825511255747676503890843757112985287611466500001488024742479520590229656454791023851757530915003743707853635345766230983402845021413680047484189188411763170)],
      .solve (.binary 0) [(10223,6189),(353,64100535140771975789308200734594898366567777855169133427869153192514034581)],
      .solve (.binary 0) [(10223,5856),(3413,1688975522)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10241 : Scope 10241 10257 :=
    certify 10241 [
      .solve (.two 89 [2, 63, 65, 82, 22, 69, 4, 25, 72, 8, 76, 41, 24, 68, 77, 71, 50, 17, 52, 49, 39, 7, 81, 39, 35, 18, 56, 72, 38, 57, 21, 27, 68, 69, 70, 83, 80, 67, 60, 28, 28, 28, 67, 55, 24, 87, 18, 13, 13, 76, 8, 53, 67, 21, 9, 0, 55, 44, 23, 66, 8, 16, 76, 61, 51, 77, 49, 16, 22, 66, 5, 65, 8, 65, 52, 17, 47, 76, 52, 58, 64, 47, 56, 35, 65, 49, 84, 8, 3, 33, 58, 12, 51, 25, 20, 37, 6, 79, 31, 77, 28, 28, 28, 64, 67, 15, 28, 22, 50, 28, 18, 82, 40, 77, 23] [70, 2, 6, 21, 32, 43]) [(10223,9890),(3413,36385319843)],
      .power 10243 0,
      .solve (.binary 0) [(10243,6057),(683,1589315280332545962102877287245099539026751)],
      .power 10247 0,
      .solve (.binary 0) [(10247,3084),(277,1966075961490979691620200505767630850001953498389866269008329877976691910070074200022527972)],
      .solve (.binary 0) [(10247,3496),(67,1064504347667674925048051802144858415459953924532123930672445343355838333576836022356855336526466159377996501572036900209748661503623930624751852692406071038961764795670397215998839784205659648809070818364872604515469082317031902332295290173450268608228447368079853497257807597652)],
      .power 10253 0,
      .solve (.binary 0) [(10253,5714),(293,31027240277037750769687734269026269884184093322867406134387477953194560628612875257650)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10257 : Scope 10257 10273 :=
    certify 10257 [
      .solve (.binary 0) [(10253,7047),(263,14517009433732725361950162591964074148636684398740111647309260125521486904888404170149308219376)],
      .power 10259 0,
      .solve (.binary 0) [(10259,5157),(331,565743727911271445233687345193931775991869188695158168339893932365826349580587)],
      .solve (.binary 0) [(10259,390),(311,4469600699632738372764403911906695192613763921979737083454527463322332331703375104)],
      .solve (.binary 0) [(10259,2695),(2053,27570252286113762)],
      .power 10267 0,
      .solve (.binary 0) [(10267,2358),(163,893260774777477815152045672922404875128183716919574849160283134409149669129300364611914497868164152099275774727504911809219539726317544697)],
      .power 10271 0] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10273 : Scope 10273 10289 :=
    certify 10273 [
      .power 10273 0,
      .solve (.binary 0) [(10273,3739),(137,3930458583118686623313041070344116467196859995146015149706370236601750882270809327638583674345484613957576224114959351466290485396490993807817793425402053194681)],
      .solve (.binary 0) [(10273,4348),(239,991238893188544310324358580683086393260598202400647487451481262137010169693717111796145800797198307426)],
      .solve (.binary 0) [(10273,9406),(541,8009062615049267304388363354598953727583252539369305)],
      .solve (.binary 0) [(10273,5720),(149,649269026923103428519922922600352047774279179923758973228336033099936442767835588075541986133997221476563252169052671689250149581153842637264834750890)],
      .solve (.binary 0) [(10273,7266),(113,3411416684611673837109863618068581107168351960549494677337906522375413283882451167247856907938000448784289321107935592375964990363370183976540192624694849424951414497542972450447770086647)],
      .solve (.one 317) [(10273,6908),(857,89140444037293296905536103740893903)],
      .solve (.binary 0) [(10273,4790),(127,151132873559019892512310336575005144199234786473985183296767984187865188363504174475613624867090369581632449888874688020092879563050600311746241431891003808331165714384671)]] (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b10289 : Scope 10289 10301 :=
    certify 10289 [
      .power 10289 0,
      .solve (.binary 0) [(10289,8257),(251,21349221869294245413032416819560483919824523360382271327694738247797798690759152101548714815256133)],
      .solve (.binary 0) [(10289,959),(73,30059674503314206042781008329056864249363745471665894327047627024513205182225104376245109443036431213555415927806267726522253190283218469198778815665403751604394828888475797661828408278684514432484165040216312385578888386890238464027479884367712163872042974479957)],
      .solve (.binary 0) [(10289,7689),(71,21232249135886703911834369017952864058562062925291139727213886492309450695771026240822189463946682610286980844324459794042480642607394551157369122437581413056997570470382681681795775825699864174905268040694552125269264556324780522730122863388589011778181629878146626924)],
      .solve (.binary 0) [(10289,7641),(1471,14788983976840429587775)],
      .solve (.binary 0) [(10289,1673),(3433,19599332623)]] (by decide +kernel) (by decide)

private theorem degree_band : Scope 10001 10301 :=
  (append (append (append (append b10001 b10017) (append b10033 b10049)) (append (append b10065 b10081) (append b10097 (append b10113 b10129)))) (append (append (append b10145 b10161) (append b10177 (append b10193 b10209))) (append (append b10225 b10241) (append b10257 (append b10273 b10289)))))

end SunCluster10001To10300Odd

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro n hl hu hn _ _ _
  obtain ⟨k, hk⟩ := hn
  exact SunCluster10001To10300Odd.degree_band n (by omega) (by omega) (by omega)
