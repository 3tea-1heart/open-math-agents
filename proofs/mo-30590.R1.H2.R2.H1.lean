import OMAReductions.R_mo_30590_R1_H2_R2

-- Step mo-30590.R1.H2.R2.H1: hypothesis H1 of reduction mo-30590.R1.H2.R2
-- Credit: @a458312
-- H1 := ∀ m n : ℕ, 69 ≤ m → m ≤ 700 → m ≤ n →     Nat.primeCounting (m+n) ≤ Nat.primeCounting m + Nat.primeCounting n

/-!
Window bound for the second Hardy–Littlewood problem.
Background: D. M. Gordon and G. Rodemich, Dense admissible sets,
on computations for admissible sets. The argument here is independent
of their numerical results. The earlier finite steps in this project
handle shifts through 68 and 134, respectively.

Slide to a prime first term. For each of the small primes that first
term fixes a forbidden residue of offsets. Test all prefixes together:
each base-2048 digit can hold a prefix count of surviving offsets, so domination
of packed digits certifies all lengths at once. There is no bound on n.
The final finite check uses kernel reduction.
-/

/-! Packed simultaneous interval bounds. Every digit occupies eleven bits.
The high bit is reserved for the result of a comparison. -/
namespace PrimeWindows

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => pack n f + 2048^n * f n

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

lemma pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2048) :
    pack n f < 2048^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have prev := ih fun i hi => h i (by omega)
    have cap := Nat.mul_le_mul_left (2048^n) (show f n + 1 ≤ 2048 from h n (by omega))
    rw [Nat.mul_succ] at cap
    rw [pack, pow_succ]
    omega

lemma sum_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ 1) : total n f ≤ n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

lemma units (n : ℕ) : 2047 * pack n (fun _ => 1) + 1 = 2048^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ, mul_one]
    omega

lemma telescope (n : ℕ) (f : ℕ → ℕ) :
    2047 * pack n (fun i => total (i+1) f) + pack n f = 2048^n * total n f := by
  induction n with
  | zero => simp [pack, total]
  | succ n ih =>
    rw [pack, pack, pow_succ, total]
    rw [mul_add 2047, add_assoc, add_left_comm (2047 * _) (pack n f), ← add_assoc, ih]
    ring

lemma prefix_digits {n : ℕ} (hn : n < 1024) {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ 1) :
    (pack n (fun _ => 1) * pack n f) % (2048^n) = pack n (fun i => total (i+1) f) := by
  have ha : 2047 * (pack n (fun _ => 1) * pack n f) + pack n f = 2048^n * pack n f := by
    conv => rhs; rw [← units n]
    ring
  have hc : Nat.Coprime (2048^n) 2047 := (show Nat.Coprime 2048 2047 by decide).pow_left n
  have h : pack n (fun _ => 1) * pack n f ≡ pack n (fun i => total (i+1) f) [MOD 2048^n] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (pack n f))
    rw [ha, telescope]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have bound : pack n (fun i => total (i+1) f) < 2048^n := by
    apply pack_lt
    intro i hi
    have := sum_lt (n := i+1) (f := f) fun u hu => hf u (by omega)
    omega
  exact Eq.trans h (Nat.mod_eq_of_lt bound)

lemma packed_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, ih, mul_add]
    omega

end PrimeWindows

/-! Digit extraction, intersection and simultaneous inequalities. -/
namespace PrimeWindows

lemma pack_mod {f : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, f j < 2048) (hi : i ≤ n) :
    pack n f % (2048 ^ i) = pack i f := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [pack]
  | succ n ih =>
    by_cases ht : i = n + 1
    · subst i
      exact Nat.mod_eq_of_lt (pack_lt h)
    have hle : i ≤ n := by omega
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2048 hle
    rw [pack, hk, mul_assoc, Nat.add_mul_mod_self_left]
    exact ih (fun j hj => h j (by omega)) hle

lemma pack_digit {f : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, f j < 2048) (hi : i < n) :
    pack n f / (2048 ^ i) % 2048 = f i := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, pack_mod h hi, pack]
  have low : pack i f < 2048 ^ i := pack_lt fun j hj => h j (by omega)
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add]

lemma pack_high {f : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, f j < 2048) (hi : i < n) :
    (pack n f).testBit (10 + 11*i) = true ↔ 1024 ≤ f i := by
  have eq : (2048:ℕ) ^ i = 2 ^ (11*i) := by rw [pow_mul]; rfl
  rw [Nat.testBit_add, ← eq]
  have hx := congrArg (fun z : ℕ => z.testBit 10) (pack_digit h hi)
  change (pack n f / 2048 ^ i % 2^11).testBit 10 = (f i).testBit 10 at hx
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by decide : 10 < 11), Bool.true_and] at hx
  rw [hx, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have := h i hi
  norm_num
  omega

lemma packed_and {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2048) (hg : ∀ i < n, g i < 2048) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    let a := pack (n+1) f
    let b := pack (n+1) g
    have low : (a &&& b) % 2048^n = pack n (fun i => f i &&& g i) := by
      have eq : (2048:ℕ) ^ n = 2 ^ (11*n) := by rw [pow_mul]; rfl
      rw [eq, Nat.and_mod_two_pow, ← eq]
      dsimp only [a,b]
      rw [pack_mod hf (Nat.le_succ n), pack_mod hg (Nat.le_succ n)]
      exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
    have top (v : ℕ → ℕ) (hv : ∀ i < n+1, v i < 2048) :
        pack (n+1) v / 2048^n = v n := by
      have hs : pack n v < 2048^n := pack_lt fun i hi => hv i (by omega)
      rw [pack, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
    have high : (a &&& b) / 2048^n = f n &&& g n := by
      have eq : (2048:ℕ) ^ n = 2 ^ (11*n) := by rw [pow_mul]; rfl
      rw [eq, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← eq]
      exact congrArg₂ (· &&& ·) (top f hf) (top g hg)
    have key := Nat.div_add_mod (a &&& b) (2048^n)
    rw [high, low, add_comm] at key
    exact key.symm

def passes (lim ones guard cap mask : ℕ) : Bool :=
  ((cap - (ones * mask) % lim) &&& guard) == guard

lemma passed {n : ℕ} (hn : n < 1024) {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i < 1024)
    (test : passes (2048^n) (pack n (fun _ => 1))
      (pack n (fun i => if 68 ≤ i then 1024 else 0))
      (pack n (fun i => 1024 + g i)) (pack n f) = true)
    (i : ℕ) (hlo : 68 ≤ i) (hi : i < n) : total (i+1) f ≤ g i := by
  let G := fun j : ℕ => if 68 ≤ j then 1024 else 0
  let E := fun j : ℕ => 1024 + g j - total (j+1) f
  have hu (j : ℕ) (hj : j < n) : total (j+1) f ≤ 1024 := by
    exact (sum_lt (f := f) fun u h => hf u (by omega)).trans (by omega)
  have he (j : ℕ) (hj : j < n) : E j < 2048 := by
    have := hg j hj
    dsimp only [E]
    omega
  have add : pack n E + pack n (fun j => total (j+1) f) = pack n (fun j => 1024 + g j) := by
    rw [← packed_add]
    suffices ∀ m ≤ n, pack m (fun j => E j + total (j+1) f) =
        pack m (fun j => 1024 + g j) from this n le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have p := hu m hm
      rw [pack, pack, ih (by omega), show E m + total (m+1) f = 1024 + g m by
        dsimp only [E]; omega]
  unfold passes at test
  rw [beq_iff_eq, prefix_digits hn hf, ← add, Nat.add_sub_cancel] at test
  have hG (j : ℕ) (_hj : j < n) : G j < 2048 := by
    unfold G
    split <;> decide
  have good : (pack n G).testBit (10 + 11*i) = true := by
    apply (pack_high hG hi).mpr
    simp [G, hlo]
  have ok := good
  change pack n E &&& pack n G = pack n G at test
  rw [← test, Nat.testBit_and, good, Bool.and_true] at ok
  have := (pack_high he hi).mp ok
  dsimp only [E] at this
  omega

end PrimeWindows

namespace PrimeWindows

def search (lim ones guard cap : ℕ) : List (List ℕ) → ℕ → Bool
  | [], mask => passes lim ones guard cap mask
  | row :: more, mask => passes lim ones guard cap mask ||
      row.all (fun r => search lim ones guard cap more (mask &&& r))

def col (p r i : ℕ) : ℕ := if i % p = r then 0 else 1

def row (N p : ℕ) : List ℕ :=
  (List.range' 1 (p-1)).map fun r => pack N (col p r)

def check (N : ℕ) (ps : List ℕ) : Bool :=
  search (2048^N) (pack N (fun _ => 1))
    (pack N (fun i => if 68 ≤ i then 1024 else 0))
    (pack N (fun i => 1024 + Nat.primeCounting (i+1)))
    (ps.map (row N)) (pack N (fun _ => 1))

end PrimeWindows

namespace PrimeWindows

lemma pc_step (v : ℕ) :
    Nat.primeCounting (v+1) = Nat.primeCounting v + if (v+1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (v+1)

lemma pc_le (v : ℕ) : Nat.primeCounting v ≤ v := by
  induction v with
  | zero => exact Nat.primeCounting_zero.le
  | succ k ih =>
    rw [pc_step]
    split <;> omega

lemma no_dvd {p q : ℕ} (hq : q.Prime) (hp : 2 ≤ p) (hlt : p < q) :
    ¬p ∣ q := by
  intro hd
  rcases hq.eq_one_or_self_of_dvd p hd with h|h <;> omega

lemma has_col {N p q : ℕ} (hq : q.Prime) (hp : 2 ≤ p) (hlt : p < q) :
    ∃ r, pack N (col p r) ∈ row N p ∧ ∀ i, (q+i).Prime → col p r i = 1 := by
  have hr : q % p ≠ 0 := fun h => no_dvd hq hp hlt (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hu := Nat.mod_lt q (show 0 < p by omega)
  let r := p - q%p
  refine ⟨r, List.mem_map.mpr ⟨r, List.mem_range'.mpr ?_, rfl⟩, ?_⟩
  · exact ⟨r-1, by dsimp only [r]; omega, by dsimp only [r]; omega⟩
  intro i hi
  unfold col
  apply if_neg
  intro e
  apply no_dvd hi hp (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, e, show q%p + r = p by dsimp only [r]; omega,
      Nat.mod_self]

def covers (N q : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < N, (q+i).Prime → f i = 1

lemma covers_count {N m n : ℕ} {f : ℕ → ℕ} (hc : covers N (n+1) f) (hm : m ≤ N) :
    Nat.primeCounting (n+m) ≤ Nat.primeCounting n + total m f := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have prev := ih (by omega)
    rw [← Nat.add_assoc, pc_step, total]
    split
    · next hp =>
      rw [hc m hm (by rwa [Nat.add_right_comm])]
      omega
    · omega

lemma search_bound {N n : ℕ} (hN : N < 1024) (hq : (n+1).Prime)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p ∧ p < n+1)
    (f : ℕ → ℕ) (hf : ∀ i < N, f i ≤ 1) (hc : covers N (n+1) f)
    (ok : search (2048^N) (pack N (fun _ => 1))
      (pack N (fun i => if 68 ≤ i then 1024 else 0))
      (pack N (fun i => 1024 + Nat.primeCounting (i+1)))
      (ps.map (row N)) (pack N f) = true)
    (i : ℕ) (hlo : 68 ≤ i) (hi : i < N) :
    Nat.primeCounting (n+(i+1)) ≤ Nat.primeCounting n + Nat.primeCounting (i+1) := by
  have hg (j : ℕ) (hj : j < N) : Nat.primeCounting (j+1) < 1024 :=
    (pc_le _).trans_lt (by omega)
  induction ps generalizing f with
  | nil =>
    rw [List.map_nil, search] at ok
    exact (covers_count hc hi).trans (Nat.add_le_add_left (passed hN hf hg ok i hlo hi) (Nat.primeCounting n))
  | cons p ps ih =>
    rw [List.map_cons, search, Bool.or_eq_true] at ok
    rcases ok with done|step
    · exact (covers_count hc hi).trans (Nat.add_le_add_left (passed hN hf hg done i hlo hi) (Nat.primeCounting n))
    have h := hp p List.mem_cons_self
    obtain ⟨r,mem,hcol⟩ := has_col (N := N) hq h.1 h.2
    have next := List.all_eq_true.mp step _ mem
    have small (j : ℕ) (_hj : j < N) : col p r j < 2048 := by
      unfold col
      split <;> decide
    rw [packed_and (fun j hj => (hf j hj).trans_lt (by decide)) small] at next
    apply ih (fun q hq' => hp q (List.mem_cons_of_mem _ hq')) _
      (fun j hj => Nat.and_le_left.trans (hf j hj)) _ next
    intro j hj hjp
    dsimp only
    rw [hc j hj hjp, hcol j hjp, Nat.and_self]

end PrimeWindows

namespace PrimeWindows

lemma shift {m n : ℕ}
    (h : ∀ a ≥ n, (a+1).Prime →
      Nat.primeCounting (a+m) ≤ Nat.primeCounting a + Nat.primeCounting m) :
    Nat.primeCounting (n+m) ≤ Nat.primeCounting n + Nat.primeCounting m := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (n+1)
  suffices ∀ d a, n ≤ a → p = a+1+d →
      Nat.primeCounting (a+m) ≤ Nat.primeCounting a + Nat.primeCounting m from
    this (p-(n+1)) n le_rfl (by omega)
  intro d
  induction d with
  | zero =>
    intro a ha he
    rw [he, Nat.add_zero] at hq
    exact h a ha hq
  | succ d ih =>
    intro a ha he
    by_cases hpr : (a+1).Prime
    · exact h a ha hpr
    have right := ih (a+1) (by omega) (by omega)
    rw [Nat.add_right_comm a 1 m, pc_step (a+m), pc_step a, if_neg hpr] at right
    omega

lemma finite_result {N : ℕ} {ps : List ℕ}
    (hN : N < 1024) (hp : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 69)
    (ok : check N ps = true) (m n : ℕ) (hlo : 69 ≤ m) (hi : m ≤ N) (hmn : m ≤ n) :
    Nat.primeCounting (m+n) ≤ Nat.primeCounting m + Nat.primeCounting n := by
  rw [Nat.add_comm m n, Nat.add_comm (Nat.primeCounting m)]
  apply shift
  intro a ha hq
  have good (p : ℕ) (h : p ∈ ps) : 2 ≤ p ∧ p < a+1 := by
    have := hp p h
    omega
  obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
  exact search_bound hN hq ps good (fun _ => 1) (by intros; exact le_rfl)
    (by intro j hj hjp; rfl) ok i (by omega) hi

end PrimeWindows

namespace PrimeWindows

def primeDigit (i : ℕ) : ℕ := if (i+1).Prime then 1 else 0

def capOf (N : ℕ) : ℕ :=
  pack N (fun _ => 1024) + (pack N (fun _ => 1) * pack N primeDigit) % (2048^N)

def fastCheck (N : ℕ) (ps : List ℕ) : Bool :=
  search (2048^N) (pack N (fun _ => 1))
    (pack N (fun i => if 68 ≤ i then 1024 else 0))
    (capOf N) (ps.map (row N)) (pack N (fun _ => 1))

lemma total_eq (i : ℕ) : total i primeDigit = Nat.primeCounting i := by
  induction i with
  | zero => exact Nat.primeCounting_zero.symm
  | succ i ih => rw [pc_step, total, ih]; rfl

lemma check_eq {N : ℕ} (hN : N < 1024) (ps : List ℕ) : fastCheck N ps = check N ps := by
  have digit (j : ℕ) (_hj : j < N) : primeDigit j ≤ 1 := by
    unfold primeDigit
    split <;> decide
  unfold fastCheck check capOf
  rw [prefix_digits hN digit, ← packed_add]
  simp only [total_eq]

end PrimeWindows

namespace PrimeWindows

def hit (p r i : ℕ) : ℕ := if i % p = r then 1 else 0

def every (N p r : ℕ) : ℕ :=
  ((2048 ^ (p*(N/p+1)) - 1) / (2048 ^ p - 1) * 2048 ^ r) % (2048 ^ N)

lemma telescope_hit {p r : ℕ} (hr : r < p) (N : ℕ) :
    ∃ u, N ≤ u ∧ u < N+p ∧ u % p = r ∧
       (2048^p-1) * pack N (hit p r) + 2048^r = 2048^u := by
  induction N with
  | zero =>
    exact ⟨r, Nat.zero_le _, by omega, Nat.mod_eq_of_lt hr, by simp [pack]⟩
  | succ N ih =>
    obtain ⟨u,hlo,hhi,hu,he⟩ := ih
    rw [pack, mul_add, add_right_comm _ _ (2048^r), he]
    by_cases h : N%p = r
    · have hdiv : p ∣ u - N := (Nat.modEq_iff_dvd' hlo).mp (h.trans hu.symm)
      have := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
      have ue : u = N := by omega
      refine ⟨N+p, by omega, by omega, by simpa using h, ?_⟩
      have hpos : 1 ≤ (2048:ℕ)^p := one_le_pow₀ (by decide)
      rw [ue, hit, if_pos h, mul_one, pow_add, mul_comm (2048^p-1), add_comm (2048^N), ← Nat.mul_succ,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    · have hne : N ≠ u := fun hnu => h (hnu ▸ hu)
      exact ⟨u, by omega, by omega, hu, by simp [hit,h]⟩

lemma every_eq {p r : ℕ} (hr : r < p) (N : ℕ) :
    every N p r = pack N (hit p r) := by
  let L := p * (N/p+1)
  have hl : N < L := Nat.lt_mul_div_succ N (by omega)
  have hdiv : 2048^p-1 ∣ 2048^L-1 := by
    dsimp only [L]
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2048^p) 1 (N/p+1)
  have hc : Nat.Coprime (2048 ^ N) (2048^p-1) := by
    apply Nat.Coprime.pow_left
    have hpow : 2048 ∣ 2048^p := by
      simpa only [pow_one] using Nat.pow_dvd_pow 2048 (show 1 ≤ p by omega)
    apply Nat.Coprime.of_dvd_left hpow
    rw [Nat.coprime_self_sub_right (one_le_pow₀ (by decide))]
    exact Nat.coprime_one_right _
  obtain ⟨u,hlo,_,_,he⟩ := telescope_hit hr N
  have cmp : (2048^L-1) / (2048^p-1) * 2048^r ≡ pack N (hit p r) [MOD 2048^N] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2048^r))
    rw [he, ← mul_assoc, Nat.mul_div_cancel' hdiv, ← Nat.succ_mul, Nat.succ_eq_add_one,
       Nat.sub_add_cancel (one_le_pow₀ (by decide))]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hl.le) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ hlo)).symm
  have ht : pack N (hit p r) < 2048^N := by
    apply pack_lt
    intro i hi
    unfold hit
    split <;> decide
  exact Eq.trans cmp (Nat.mod_eq_of_lt ht)

end PrimeWindows

namespace PrimeWindows

def smallPrime (n : ℕ) : Bool :=
  2 ≤ n && (List.range' 2 30).all (fun d => decide (n ≤ d) || n%d != 0)

lemma smallPrime_iff {n : ℕ} (hn : n < 1024) : smallPrime n = true ↔ n.Prime := by
  rw [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl,hd⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hl, ?_⟩
    intro m hm hhi hdiv
    have hu : n.sqrt < 32 := Nat.sqrt_lt.mpr hn
    have hh : n.sqrt < n := Nat.sqrt_lt_self hl
    have hd' := hd m (List.mem_range'.mpr ⟨m-2, by omega, by omega⟩)
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hd'
    have hz := Nat.dvd_iff_mod_eq_zero.mp hdiv
    omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hm
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases h : n ≤ 2 + 1*j
    · exact Or.inl h
    · exact Or.inr fun e => no_dvd hp (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr e)

lemma pack_congr {f g : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, f i = g i) :
    pack N f = pack N g := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pack, pack, h N (by omega), ih (fun i hi => h i (by omega))]

def smallDigits (N : ℕ) : ℕ :=
  pack N (fun i => if smallPrime (i+1) then 1 else 0)

lemma digits_eq {N : ℕ} (hN : N < 1024) : smallDigits N = pack N primeDigit := by
  apply pack_congr
  intro i hi
  simp only [primeDigit, smallPrime_iff (show i+1 < 1024 by omega)]

end PrimeWindows

namespace PrimeWindows

def rep (N : ℕ) : ℕ := (2048^N-1)/2047

lemma rep_eq (N : ℕ) : rep N = pack N (fun _ => 1) := by
  apply Nat.div_eq_of_eq_mul_right (by decide)
  have := units N
  omega

def lightRow (N p : ℕ) : List ℕ :=
  (List.range' 1 (p-1)).map fun r => rep N - every N p r

lemma lightRow_eq (N p : ℕ) : lightRow N p = row N p := by
  unfold lightRow row
  apply List.map_congr_left
  intro r hr
  have high : r < p := by
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hr
    omega
  have decomp : pack N (col p r) + pack N (hit p r) = pack N (fun _ => 1) := by
    rw [← packed_add]
    apply pack_congr
    intro i hi
    unfold col hit
    split <;> decide
  rw [rep_eq, every_eq high, ← decomp, Nat.add_sub_cancel]

def lightCap (N : ℕ) : ℕ := 1024 * rep N + (rep N * smallDigits N) % (2048^N)

lemma pack_const (N a : ℕ) : a * rep N = pack N (fun _ => a) := by
  rw [rep_eq]
  induction N with
  | zero => simp [pack]
  | succ N ih => rw [pack, pack, mul_add, ih, mul_one, mul_comm a]

lemma lightCap_eq {N : ℕ} (hN : N < 1024) : lightCap N = capOf N := by
  rw [lightCap, capOf, pack_const, rep_eq, digits_eq hN]

def lightCheck (N : ℕ) (ps : List ℕ) : Bool :=
  search (2048^N) (rep N) (pack N (fun i => if 68 ≤ i then 1024 else 0))
    (lightCap N) (ps.map (lightRow N)) (rep N)

lemma light_eq {N : ℕ} (hN : N < 1024) (ps : List ℕ) :
    lightCheck N ps = check N ps := by
  unfold lightCheck
  rw [← check_eq hN, fastCheck, lightCap_eq hN, rep_eq, funext (lightRow_eq N)]

end PrimeWindows

namespace PrimeWindows

def walk (N : ℕ) (ps : List ℕ) (v : ℕ) : Bool :=
  search (2048^N) (rep N) (pack N (fun i => if 68 ≤ i then 1024 else 0))
    (lightCap N) (ps.map (lightRow N)) v

lemma walk_step {N p v : ℕ} {ps : List ℕ}
    (h : ∀ r : ℕ, 1 ≤ r → r < p → walk N ps (v &&& (rep N - every N p r)) = true) :
    walk N (p::ps) v = true := by
  rw [walk, List.map_cons, search, Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp mem
  exact h _ (by omega) (by omega)

def firstFour (N a b c : ℕ) : ℕ :=
  rep N &&& (rep N - every N 2 1) &&& (rep N - every N 3 a) &&&
  (rep N - every N 5 b) &&& (rep N - every N 7 c)

lemma blocks {N : ℕ} {ps : List ℕ}
    (h : ∀ a b c : ℕ, 1 ≤ a → a < 3 → 1 ≤ b → b < 5 → 1 ≤ c → c < 7 →
      walk N ps (firstFour N a b c) = true) :
    lightCheck N (2::3::5::7::ps) = true := by
  change walk N (2::3::5::7::ps) (rep N) = true
  apply walk_step
  intro r hr hr'
  have : r = 1 := by omega
  subst r
  apply walk_step
  intro a ha ha'
  apply walk_step
  intro b hb hb'
  apply walk_step
  intro c hc hc'
  exact h a b c ha ha' hb hb' hc hc'

end PrimeWindows

namespace PrimeWindows

def group (N : ℕ) (ps : List ℕ) (a b c u : ℕ) : Bool :=
  (List.range' (1+5*u) 5).all fun r =>
    walk N ps (firstFour N a b c &&& (rep N - every N 11 r))

lemma split_groups {N : ℕ} {ps : List ℕ}
    (h : ∀ a b c u : ℕ, 1 ≤ a → a < 3 → 1 ≤ b → b < 5 → 1 ≤ c → c < 7 → u < 2 →
      group N ps a b c u = true) :
    lightCheck N (2::3::5::7::11::ps) = true := by
  apply blocks
  intro a b c ha ha' hb hb' hc hc'
  apply walk_step
  intro r hr hr'
  by_cases e : r < 6
  · exact List.all_eq_true.mp (h a b c 0 ha ha' hb hb' hc hc' (by decide)) _
      (List.mem_range'.mpr ⟨r-1, by omega, by omega⟩)
  · exact List.all_eq_true.mp (h a b c 1 ha ha' hb hb' hc hc' (by decide)) _
      (List.mem_range'.mpr ⟨r-6, by omega, by omega⟩)

end PrimeWindows

namespace PrimeWindows

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 7000 in
theorem all_groups : lightCheck 700 [2,3,5,7,11,13,17,19,23,29,31] = true := by
  apply split_groups
  intro a b c u ha ha' hb hb' hc hc' hu
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases u
  all_goals decide +kernel

theorem up_to_700 (m n : ℕ) (hm : 69 ≤ m) (hi : m ≤ 700) (hmn : m ≤ n) :
    Nat.primeCounting (m+n) ≤ Nat.primeCounting m + Nat.primeCounting n := by
  have hN : 700 < 1024 := by decide
  apply finite_result (ps := [2,3,5,7,11,13,17,19,23,29,31]) hN _ _ m n hm hi hmn
  · decide
  · rw [← light_eq hN]
    exact all_groups

end PrimeWindows

theorem OMA.solution : OMA.R_mo_30590_R1_H2_R2.H1 := PrimeWindows.up_to_700
