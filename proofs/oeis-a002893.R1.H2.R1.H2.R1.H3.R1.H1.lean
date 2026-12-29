import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H3_R1

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396746
/-!
# Sunの多項式の既約性 (次数601〜900)

モニックな相反多項式の因子を考える。素数 p に対するLucasの合同式と
mod p² の持ち上げを組み合わせると、小さい因子の次数の上限を n % p まで下げられる。
この操作を繰り返し、2進の次数の下限、または一次因子が存在しないことと比較する。
素数べきの場合は既存の定理を使う。表の判定はすべてLeanのカーネルで検証する。

Source: https://oeis.org/A002893. For related work in lower degrees, see
@vincentkoc's PR #258656. The argument here uses entire clusters for general
a, not just the single root -2. For the special case b=0 see also
@jiyongparkphysics's A002893.R1.H2 desk note 978669. Prime powers use
@qtyan0721's results in the imported R1. The Babbage congruence and binary bound
below reuse results of @teamwong111 (reductions/oeis-a002893.R3.lean).
-/

open Polynomial Finset
namespace SunCluster601To900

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
end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster601To900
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
end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster601To900.Binary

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

end SunCluster601To900.Binary
open Polynomial Finset

namespace SunCluster601To900.Binary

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

end SunCluster601To900.Binary

open Polynomial Finset
namespace SunCluster601To900.Binary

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

end SunCluster601To900.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster601To900

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster601To900

namespace SunCluster601To900

/- Trial division up to 100 suffices for the primes used here. -/
def primeCheck (p : ℕ) :=
  if p ≤ 100 then decide p.Prime
  else decide (p < 101^2 ∧ p.Coprime (Nat.factorial 100))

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

end SunCluster601To900

namespace SunCluster601To900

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

end SunCluster601To900

namespace SunCluster601To900

/-! A ticket gives either a prime-power argument or a complete degree
certificate. Each list covers consecutive integers starting at the indicated
lower endpoint. -/

inductive Ticket where
  | power (p r : ℕ)
  | solve (e : EndTest) (chain : Chain)

def Ticket.valid (n : ℕ) : Ticket → Bool
  | .power p r => decide (primeCheck p = true ∧ n = p^(r+1) ∧ (p=2 ∨ 2^(p-1) % (p^2) ≠ 1))
  | .solve e chain => decide (0 < n) && accepts n e (n/2) chain

def allValid : ℕ → List Ticket → Bool
  | _, [] => true
  | l, t::ts => t.valid l && allValid (l+1) ts

abbrev Scope (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → Irreducible (g n)

lemma certify (l : ℕ) (ts : List Ticket) (h : allValid l ts = true) : Scope l (l+ts.length) := by
  intro n hl hu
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
      exact ih (l+1) h.2 hlt (by omega)

lemma append {l m u : ℕ} (a : Scope l m) (b : Scope m u) : Scope l u := by
  intro n hl hu
  rcases lt_or_ge n m with hm | hm
  · exact a n hl hm
  · exact b n hm hu

end SunCluster601To900

namespace SunCluster601To900

-- 検算済みの表を次数の昇順に並べ、8件ずつカーネルで確認する。
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b601 : Scope 601 609 :=
    certify 601 [
      .power 601 0,
      .solve (.binary 1) [(601,50)],
      .solve (.binary 0) [(601,302),(67,17260117963433914)],
      .solve (.binary 2) [(601,248)],
      .solve (.binary 0) [(601,169),(11,139900)],
      .solve (.binary 1) [(601,296),(101,689160805656)],
      .power 607 0,
      .solve (.binary 5) [(607,354)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b609 : Scope 609 617 :=
    certify 609 [
      .solve (.binary 0) [(607,319),(29,4247869827913068170606839700551)],
      .solve (.binary 1) [(607,511),(61,599428389041935365)],
      .solve (.binary 0) [(607,275),(47,3069862290045179176942)],
      .solve (.binary 2) [(607,386),(17,75960236048321028779485202048257634280236952)],
      .power 613 0,
      .solve (.binary 1) [(613,51)],
      .solve (.binary 0) [(613,309),(41,701949415304226438264297)],
      .solve (.binary 3) [(613,503)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b617 : Scope 617 625 :=
    certify 617 [
      .power 617 0,
      .solve (.binary 1) [(617,257)],
      .power 619 0,
      .solve (.binary 2) [(619,361)],
      .solve (.binary 0) [(619,496),(23,3188572746384775255118219655641145265)],
      .solve (.binary 1) [(619,371),(311,91889)],
      .solve (.binary 0) [(619,46),(89,35941795898424)],
      .solve (.binary 4) [(619,517)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b625 : Scope 625 633 :=
    certify 625 [
      .power 5 3,
      .solve (.binary 1) [(619,22),(313,8742)],
      .solve (.binary 0) [(619,499),(19,748786601951195241116356367045469521564648)],
      .solve (.binary 2) [(619,107),(157,281608044)],
      .solve (.binary 0) [(619,535),(37,161672569879490038186786099)],
      .solve (.binary 1) [(619,270),(37,86247696845163667552957137)],
      .power 631 0,
      .solve (.binary 3) [(631,368)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b633 : Scope 633 641 :=
    certify 633 [
      .solve (.binary 0) [(631,517),(211,9355759)],
      .solve (.binary 1) [(631,13),(317,88695)],
      .solve (.binary 0) [(631,363),(127,11100655149)],
      .solve (.binary 2) [(631,456),(127,16333872900)],
      .solve (.binary 0) [(631,253),(13,2946365038601197114963884703899802764086164525653942059)],
      .solve (.binary 1) [(631,124),(29,118055382292799235953223813735501)],
      .solve (.binary 0) [(631,627),(71,30723928641833725)],
      .solve (.binary 7) [(631,45)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b641 : Scope 641 649 :=
    certify 641 [
      .power 641 0,
      .solve (.binary 1) [(641,267)],
      .power 643 0,
      .solve (.binary 2) [(643,375)],
      .solve (.binary 0) [(643,82),(43,487687622500893244869338)],
      .solve (.binary 1) [(643,626),(17,14391385262127848966052069486019708042829195532)],
      .power 647 0,
      .solve (.binary 3) [(647,593)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b649 : Scope 649 657 :=
    certify 649 [
      .solve (.binary 0) [(647,587),(59,29389914640905929241)],
      .solve (.binary 1) [(647,21),(13,7660564743432474004339428721319918484040097702161317631)],
      .solve (.binary 0) [(647,2),(31,13435810579415409835166578353105)],
      .solve (.binary 2) [(647,139),(163,551476816)],
      .power 653 0,
      .solve (.binary 1) [(653,272)],
      .solve (.binary 0) [(653,534),(131,16244046333)],
      .solve (.binary 4) [(653,321)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b657 : Scope 657 665 :=
    certify 657 [
      .solve (.binary 0) [(653,3),(73,5039456741763605)],
      .solve (.binary 1) [(653,181),(47,192516521751947541925245)],
      .power 659 0,
      .solve (.binary 2) [(659,604)],
      .power 661 0,
      .solve (.binary 1) [(661,55)],
      .solve (.binary 0) [(661,481),(17,532552424649622532347787636320418587383079845016)],
      .solve (.binary 3) [(661,292)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b665 : Scope 665 673 :=
    certify 665 [
      .solve (.binary 0) [(661,659),(19,420484962082753680719381407255157950253516242)],
      .solve (.binary 1) [(661,20),(37,11803535562412508325540710541)],
      .solve (.binary 0) [(661,455),(29,1786229262517217039079863733607731)],
      .solve (.binary 2) [(661,469),(167,745458683)],
      .solve (.binary 0) [(661,273),(223,6129467)],
      .solve (.binary 1) [(661,51),(67,1581787180729297300)],
      .solve (.binary 0) [(661,447),(61,9449782531843039744)],
      .solve (.binary 5) [(661,32)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b673 : Scope 673 681 :=
    certify 673 [
      .power 673 0,
      .solve (.binary 1) [(673,56)],
      .solve (.one 67) [(673,232),(337,11953)],
      .solve (.binary 2) [(673,541)],
      .power 677 0,
      .solve (.binary 1) [(677,282)],
      .solve (.binary 0) [(677,228),(97,26279718880326)],
      .solve (.binary 3) [(677,265)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b681 : Scope 681 689 :=
    certify 681 [
      .solve (.binary 0) [(677,38),(227,7043944)],
      .solve (.binary 1) [(677,183),(31,166604051156277074456002335728455)],
      .power 683 0,
      .solve (.binary 2) [(683,626)],
      .solve (.binary 0) [(683,122),(137,43208349790)],
      .solve (.binary 1) [(683,175),(7,30)],
      .solve (.binary 0) [(683,236),(229,6506681)],
      .solve (.binary 4) [(683,668)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b689 : Scope 689 697 :=
    certify 689 [
      .solve (.binary 0) [(683,649),(53,3245123806197865722100)],
      .solve (.binary 1) [(683,433),(23,24960945572828378883807112616783039456186)],
      .power 691 0,
      .solve (.binary 2) [(691,403)],
      .solve (.binary 0) [(691,217),(7,264039379665326475264438430657047980745488190469239560297365308484647254121685071413)],
      .solve (.binary 1) [(691,58),(347,15357)],
      .solve (.binary 0) [(691,230),(139,8493582670)],
      .solve (.binary 3) [(691,348)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b697 : Scope 697 705 :=
    certify 697 [
      .solve (.binary 0) [(691,65),(41,492764761549262134474110997)],
      .solve (.binary 1) [(691,135),(349,6507)],
      .solve (.binary 0) [(691,308),(233,4793182)],
      .solve (.binary 2) [(691,555),(233,6981095)],
      .power 701 0,
      .solve (.binary 1) [(701,292)],
      .solve (.binary 0) [(701,557),(37,489251125050369225234580176641)],
      .solve (.binary 6) [(701,571)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b705 : Scope 705 713 :=
    certify 705 [
      .solve (.binary 0) [(701,121),(47,3662589792800966172860146)],
      .solve (.binary 1) [(701,1),(353,91824)],
      .solve (.binary 0) [(701,528),(101,56682086621500)],
      .solve (.binary 2) [(701,433),(59,1638813187180820373488)],
      .power 709 0,
      .solve (.binary 1) [(709,59)],
      .solve (.binary 0) [(709,333),(79,27483760468750196)],
      .solve (.binary 3) [(709,331)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b713 : Scope 713 721 :=
    certify 713 [
      .solve (.binary 0) [(709,333),(31,7101497680146792098393851504438037)],
      .solve (.binary 1) [(709,182),(17,1280859006686055747179031240528898644695948728837402)],
      .solve (.binary 0) [(709,142),(13,7396788400277286418622959200946179825614461668032178143367236)],
      .solve (.binary 2) [(709,405),(179,853686555)],
      .solve (.binary 0) [(709,379),(239,406593)],
      .solve (.binary 1) [(709,12),(359,29828)],
      .power 719 0,
      .solve (.binary 4) [(719,659)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b721 : Scope 721 729 :=
    certify 721 [
      .solve (.binary 0) [(719,416),(103,20945947428822)],
      .solve (.binary 1) [(719,18),(19,55)],
      .solve (.binary 0) [(719,305),(241,4716879)],
      .solve (.binary 2) [(719,37),(181,344019567)],
      .solve (.binary 0) [(719,17),(29,625924504073665408324882153575238995)],
      .solve (.binary 1) [(719,141),(11,1379768)],
      .power 727 0,
      .solve (.binary 3) [(727,424)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b729 : Scope 729 737 :=
    certify 729 [
      .power 3 5,
      .solve (.binary 1) [(727,409),(73,1961441842350845222)],
      .solve (.binary 0) [(727,563),(43,2729940952894496034097208090)],
      .solve (.binary 2) [(727,64),(61,1849308001162057274872)],
      .power 733 0,
      .solve (.binary 1) [(733,61)],
      .solve (.one 211) [(733,263),(367,86794)],
      .solve (.binary 5) [(733,665)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b737 : Scope 737 745 :=
    certify 737 [
      .solve (.binary 0) [(733,150),(67,49532870259444030131)],
      .solve (.binary 1) [(733,85),(41,38779310715438314405015796565)],
      .power 739 0,
      .solve (.binary 2) [(739,431)],
      .solve (.binary 0) [(739,449),(19,62626309342449180668943411600838773628234070298961)],
      .solve (.binary 1) [(739,466),(53,1181172562643793902606146)],
      .power 743 0,
      .solve (.binary 3) [(743,681)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b745 : Scope 745 753 :=
    certify 745 [
      .solve (.binary 0) [(743,361),(149,37316484623)],
      .solve (.binary 1) [(743,642),(373,58497)],
      .solve (.binary 0) [(743,72),(83,165169350541979819)],
      .solve (.binary 2) [(743,669),(17,897221969737336516042434993987780881854879231145682140)],
      .solve (.binary 0) [(743,338),(107,56504682683647)],
      .solve (.binary 1) [(743,610),(107,119761405974708)],
      .power 751 0,
      .solve (.binary 4) [(751,438)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b753 : Scope 753 761 :=
    certify 753 [
      .solve (.binary 0) [(751,709),(251,5201550)],
      .solve (.binary 1) [(751,488),(29,101650139461563242795433700330104186537)],
      .solve (.binary 0) [(751,432),(151,3319481468)],
      .solve (.binary 2) [(751,295),(7,15982389397952359195664619974895072405438480977251200463486366033893387603883114285886168962)],
      .power 757 0,
      .solve (.binary 1) [(757,63)],
      .solve (.binary 0) [(757,96),(23,285727384970926199834561469508881140495597284)],
      .solve (.binary 3) [(757,82)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b761 : Scope 761 769 :=
    certify 761 [
      .power 761 0,
      .solve (.binary 1) [(761,317)],
      .solve (.binary 0) [(761,702),(109,176663635424309)],
      .solve (.binary 2) [(761,378)],
      .solve (.binary 0) [(761,386),(17,17938208978895665273338946369441896069601145997187560318)],
      .solve (.binary 1) [(761,331),(383,26575)],
      .solve (.binary 0) [(761,226),(59,70896416319421760597184)],
      .solve (.binary 8) [(761,379)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b769 : Scope 769 777 :=
    certify 769 [
      .power 769 0,
      .solve (.binary 1) [(769,64)],
      .solve (.binary 0) [(769,147),(257,7717090)],
      .solve (.binary 2) [(769,71)],
      .power 773 0,
      .solve (.binary 1) [(773,322)],
      .solve (.binary 0) [(773,344),(31,11167427897379513878491926276309425109)],
      .solve (.binary 3) [(773,660)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b777 : Scope 777 785 :=
    certify 777 [
      .solve (.binary 0) [(773,660),(37,369975065615168571598187298058006)],
      .solve (.binary 1) [(773,727),(389,103283)],
      .solve (.binary 0) [(773,1),(41,4070691514070322037811072227176)],
      .solve (.binary 2) [(773,17),(13,6373224549293586409909336961370631990843764642191769436087403426419)],
      .solve (.binary 0) [(773,489),(71,148781134230552563562)],
      .solve (.binary 1) [(773,470),(23,1531536235755554380666473149503645652185531707)],
      .solve (.binary 0) [(773,688),(29,2421451536459381528470791873315968050605)],
      .solve (.binary 4) [(773,505)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b785 : Scope 785 793 :=
    certify 785 [
      .solve (.binary 0) [(773,631),(157,50771243721)],
      .solve (.binary 1) [(773,134),(131,4399121096372)],
      .power 787 0,
      .solve (.binary 2) [(787,459)],
      .solve (.one 107) [(787,294),(197,737624054)],
      .solve (.binary 1) [(787,371),(79,2151968741927883415)],
      .solve (.binary 0) [(787,452),(113,129365295739936)],
      .solve (.binary 3) [(787,244)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b793 : Scope 793 801 :=
    certify 793 [
      .solve (.binary 0) [(787,26),(61,151049012425789198823379)],
      .solve (.binary 1) [(787,45),(397,148652)],
      .solve (.binary 0) [(787,477),(53,67300568240641788732991540)],
      .solve (.binary 2) [(787,64),(199,609728226)],
      .power 797 0,
      .solve (.binary 1) [(797,332)],
      .solve (.binary 0) [(797,430),(47,15263816072398252664408619477)],
      .solve (.binary 5) [(797,610)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b801 : Scope 801 809 :=
    certify 801 [
      .solve (.binary 0) [(797,775),(89,57492935333152321)],
      .solve (.binary 1) [(797,85),(401,8298)],
      .solve (.binary 0) [(797,376),(73,133028805311533678323)],
      .solve (.binary 2) [(797,390),(67,3172883771158330307961)],
      .solve (.binary 0) [(797,238),(23,450673771868568290214384449485582173241918812817)],
      .solve (.binary 1) [(797,321),(31,403888642288558543396815931161998035472)],
      .solve (.binary 0) [(797,378),(269,1070264)],
      .solve (.binary 3) [(797,351),(101,2565499696341867)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b809 : Scope 809 817 :=
    certify 809 [
      .power 809 0,
      .solve (.binary 1) [(809,337)],
      .power 811 0,
      .solve (.binary 2) [(811,473)],
      .solve (.binary 0) [(811,73),(271,12025132)],
      .solve (.binary 1) [(811,492),(37,14544057291859960242311025501124503)],
      .solve (.binary 0) [(811,301),(163,26891549138)],
      .solve (.binary 4) [(811,529)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b817 : Scope 817 825 :=
    certify 817 [
      .solve (.binary 0) [(811,2),(43,10213650331329713886510555688167)],
      .solve (.binary 1) [(811,157),(409,51657)],
      .solve (.binary 0) [(811,783),(13,13920959398942963887340021027748299155906638590272879010173388196657112)],
      .solve (.binary 2) [(811,599),(13,7912605423748504252857473187342366177539799001372204345054263502658028)],
      .power 821 0,
      .solve (.binary 1) [(821,342)],
      .power 823 0,
      .solve (.binary 3) [(823,480)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b825 : Scope 825 833 :=
    certify 825 [
      .solve (.one 43) [(823,312),(103,11088950350516992)],
      .solve (.binary 1) [(823,234),(59,3684913686956362345095403)],
      .power 827 0,
      .solve (.binary 2) [(827,758)],
      .power 829 0,
      .solve (.binary 1) [(829,69)],
      .solve (.binary 0) [(829,154),(277,18674400)],
      .solve (.binary 6) [(829,659)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b833 : Scope 833 841 :=
    certify 833 [
      .solve (.binary 0) [(829,159),(17,1152254005505030706919646388630456446347135383586982085718773)],
      .solve (.binary 1) [(829,741),(139,4228965555946)],
      .solve (.binary 0) [(829,463),(167,32516479766)],
      .solve (.binary 2) [(829,444),(19,51339690190855973945794066184675291316306823579534588512)],
      .solve (.binary 0) [(829,495),(31,8943248507818081632425468468030239326438)],
      .solve (.binary 1) [(829,108),(419,35694)],
      .power 839 0,
      .solve (.binary 3) [(839,769)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b841 : Scope 841 849 :=
    certify 841 [
      .power 29 1,
      .solve (.binary 1) [(839,404),(421,119551)],
      .solve (.binary 0) [(839,238),(281,5499754)],
      .solve (.binary 2) [(839,495),(211,1093362745)],
      .solve (.binary 0) [(839,604),(13,95542)],
      .solve (.binary 1) [(839,571),(47,706933582667712442472181513306)],
      .solve (.binary 0) [(839,51),(11,5387715)],
      .solve (.binary 4) [(839,82)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b849 : Scope 849 857 :=
    certify 849 [
      .solve (.binary 0) [(839,229),(283,18349326)],
      .solve (.binary 1) [(839,471),(17,25464813503642734228123665539747577470213676703284022899342934)],
      .solve (.binary 0) [(839,292),(37,1139568487931228475256539002203163298)],
      .solve (.binary 2) [(839,741),(71,15400113572397322772454)],
      .power 853 0,
      .solve (.binary 1) [(853,71)],
      .solve (.binary 0) [(853,271),(19,1995613642418778302865616271937360554990813537052018573917)],
      .solve (.binary 3) [(853,563)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b857 : Scope 857 865 :=
    certify 857 [
      .power 857 0,
      .solve (.binary 1) [(857,357)],
      .power 859 0,
      .solve (.binary 2) [(859,501)],
      .solve (.binary 0) [(859,395),(41,5721291377195154699245520942187650)],
      .solve (.binary 1) [(859,139),(431,22740)],
      .power 863 0,
      .solve (.binary 5) [(863,791)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b865 : Scope 865 873 :=
    certify 865 [
      .solve (.binary 0) [(863,386),(173,33627415177)],
      .solve (.binary 1) [(863,236),(433,90340)],
      .solve (.binary 0) [(863,434),(17,2122)],
      .solve (.binary 2) [(863,142),(31,18482713582824035378665277126862872061345)],
      .solve (.binary 0) [(863,450),(79,105116297551070628467)],
      .solve (.binary 1) [(863,661),(29,41082978450579378152989251435696258023735506)],
      .solve (.binary 0) [(863,793),(67,177737340545069633809485)],
      .solve (.binary 3) [(863,272),(109,10395355207597711)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b873 : Scope 873 881 :=
    certify 873 [
      .solve (.binary 0) [(863,350),(97,286299606335276806)],
      .solve (.binary 1) [(863,254),(23,5325413699845437353457931993742813016042760686024332)],
      .solve (.one 173) [(863,268),(19,55067686755438381853068560547771911726136893267329121049400)],
      .solve (.binary 2) [(863,659),(73,9959392845610541015760)],
      .power 877 0,
      .solve (.binary 1) [(877,73)],
      .solve (.binary 0) [(877,320),(293,21074628)],
      .solve (.binary 4) [(877,636)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b881 : Scope 881 889 :=
    certify 881 [
      .power 881 0,
      .solve (.binary 1) [(881,367)],
      .power 883 0,
      .solve (.binary 2) [(883,515)],
      .solve (.binary 0) [(883,872),(59,4030446366432380769474762)],
      .solve (.binary 1) [(883,629),(443,160225)],
      .power 887 0,
      .solve (.binary 3) [(887,813)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b889 : Scope 889 897 :=
    certify 889 [
      .solve (.binary 0) [(887,44),(127,32411501944467)],
      .solve (.binary 1) [(887,439),(89,9544358106150628290)],
      .solve (.binary 0) [(887,704),(11,1843560193131227018985820428876672798387181459723296731391882710045835453824486386407)],
      .solve (.binary 2) [(887,308),(223,1681656344)],
      .solve (.binary 0) [(887,587),(47,8243480757169027004559741983911)],
      .solve (.binary 1) [(887,692),(149,5341435826404)],
      .solve (.binary 0) [(887,15),(179,86107530354)],
      .solve (.binary 7) [(887,64)]] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem b897 : Scope 897 901 :=
    certify 897 [
      .solve (.binary 0) [(887,484),(23,122484316213956805770659519061192510855474101072183969)],
      .solve (.binary 1) [(887,577),(449,84048)],
      .solve (.binary 0) [(887,68),(31,14324103026688627403094612406682427986089160)],
      .solve (.binary 2) [(887,709),(31,16361621410186920578389740609673252750987024)]] (by decide +kernel)

private theorem degree_band : Scope 601 901 :=
  (append (append (append (append (append b601 b609) (append b617 b625)) (append (append b633 b641) (append b649 (append b657 b665)))) (append (append (append b673 b681) (append b689 (append b697 b705))) (append (append b713 b721) (append b729 (append b737 b745))))) (append (append (append (append b753 b761) (append b769 b777)) (append (append b785 b793) (append b801 (append b809 b817)))) (append (append (append b825 b833) (append b841 (append b849 b857))) (append (append b865 b873) (append b881 (append b889 b897))))))

end SunCluster601To900

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hl hu _ _ _ _
  exact SunCluster601To900.degree_band n (by omega) (by omega)
