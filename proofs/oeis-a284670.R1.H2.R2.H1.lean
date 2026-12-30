import OMAReductions.R_oeis_a284670_R1_H2_R2

-- Credit: @charlesbreeze
-- Credit: @Gonhog-Creator (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406906
-- Credit: @sntntHb (statement)
-- Source: https://oeis.org/A284670
-- Credit: AllInStride (numerical check reported in the parent, note 1046136)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52a1ba40149fa6f3904b15ea4cc76cdb72421dcf/proofs/oeis-a284670.R1.H1.lean
-- The earlier proof uses digit membership for the preceding range.
-- Here a verified lookup table records three digits at a time. The walk
-- keeps only the last 180 decimal places and stops once all digits occur.

namespace PandigitalBand

def packedTable : Nat := 0x80300a0240882108220480a01c0300e0340c8310c2304c0b01a0380a02c0a8290a2284a0a8190340b0240982509224490a4188320a8260882308a22488a2184310a42508c2108621484a1182308a22488a2188220c82a0981304a1244892148320481a0580b02a0a4288a1282a0680a0380701a0641886118260580e01c0300e0340c8310c2304c0b01c010060140481104210440901e0180601c0681906218460981d014070140581505214450941c812068160481304a12448921c4110641504c1104611444911c2108621484a1184210c42909c110461144491144310441905c090260942489124290640903c050160541485114250540d01a0380a02c0a8290a2284a0a81e0180601c0681906218460981a0180200c0280902208420881b01c0300c0380d0320c4308c1a81a0280e0280b02a0a4288a1a4190240d02c0902609424891a2188220c82a0982208c22889a1184210c4290942308421885a0982208c2288922288620883a0581204c1284912248520c8190340b0240982509224490a41d014070140581505214450941b01c0300c0380d0320c4308c190140300401805012044108419816038060180701a0641886194150340501c050160541485192148320481a0581204c12849911443104419054130441184590942308421885212846108439054130441184511244510c4188320a8260882308a22488a21c812068160481304a12448921a81a0280e0280b02a0a4288a19816038060180701a064188618812028060080300a024088218c1302c0700c0300e0340c8318a1282a0680a0380a02c0a8298912429064090340b024098258892228862088320a826088238852128461084310a42508c2184310a42508c2108621484a11c4110641504c1104611444911a4190240d02c090260942489194150340501c05016054148518c1302c0700c0300e0340c83184110240500c010060140481186118260580e0180601c0681985114250540d014070140581584912248520c812068160481384511244510c4110641504c1182308a22488a2188220c82a09c2108621484a1184210c42909a2188220c82a0982208c2288992148320481a0581204c128498a1282a0680a0380a02c0a82986118260580e0180601c0681982108220480a0180200c028098310c2304c0b01c0300c0380d8290a2284a0a81a0280e0280b82509224490a4190240d02c0981304a1244892148320481a05c110461144491144310441905a1184210c429094230842188591144310441905413044118458912429064090340b0240982585114250540d01407014058158310c2304c0b01c0300c0380d811042104409014030040180581906218460981603806018078150521445094150340501c0580b02a0a4288a1282a0680a03c090260942489124290640903a0982208c228892228862088390942308421885212846108438892228862088320a8260882384912248520c81206816048138290a2284a0a81a0280e0280b8190621846098160380601807809022084208812028060080380d0320c4308c1302c0700c0380701a0641886118260580e01c050160541485114250540d01a0581204c1284912248520c819054130441184511244510c418852128461084310a42508c2184511244510c4110641504c1182509224490a4190240d02c098150521445094150340501c0580d0320c4308c1302c0700c038050120441084110240500c01
def tri (x : Nat) : Nat := (packedTable >>> ((x % 1000)*10)) % 1024
def see : Nat → Nat → Nat → Bool
  | 0, _, m => m == 1023
  | f + 1, x, m => m == 1023 || see f (x / 1000) (m ||| tri x)

def modLim : Nat := 10^180
def walk : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => see 60 x 0 && walk n ((x*5)%modLim)

def start : ℕ → ℕ
  | 0 => 5 ^ 10001 % modLim
  | i + 1 => (start i * (5 ^ 1000 % modLim)) % modLim

def Band (i : ℕ) : Prop := walk 1000 (start i) = true

def Span (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a + n → Band i

private theorem single (a : ℕ) (h : Band a) : Span a 1 := by
  intro i lo hi
  rwa [show i = a by omega]

private theorem join (a n k : ℕ) (h : Span a n) (g : Span (a+n) k) : Span a (n+k) := by
  intro i lo hi
  by_cases t : i < a+n
  · exact h i lo t
  · exact g i (by omega) (by omega)

-- The ten bits starting at offset 10i mark the digits of the
-- zero-padded three-place expansion of i. Verify all 1000 entries.
private def correct (i : ℕ) : Bool :=
  tri i == (2 ^ (i % 10) ||| 2 ^ (i / 10 % 10) ||| 2 ^ (i / 100 % 10))

private def tableOK : ℕ → Bool
  | 0 => true
  | n+1 => correct n && tableOK n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked : tableOK 1000 = true := by decide +kernel

private theorem table_entry (n i : ℕ) (h : tableOK n = true) (hlt : i < n) :
    correct i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tableOK, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

private lemma tri_spec (x d : ℕ) (hb : (tri x).testBit d = true) :
    d = x % 10 ∨ d = (x / 10) % 10 ∨ d = (x / 100) % 10 := by
  have he := table_entry 1000 (x % 1000) checked (Nat.mod_lt _ (by decide))
  simp only [correct, beq_iff_eq, tri, Nat.mod_mod] at he
  unfold tri at hb
  rw [he] at hb
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  omega


private lemma testBit_of_eq_1023 {m d : ℕ} (hd : d < 10) (hm : (m == 1023) = true) :
    m.testBit d = true := by
  have h : m = 2 ^ 10 - 1 := beq_iff_eq.mp hm
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hd

private lemma digits_unfold_three {y : ℕ} (hy : 1000 ≤ y) :
    Nat.digits 10 y =
      y % 10 :: (y / 10) % 10 :: (y / 100) % 10 :: Nat.digits 10 (y / 1000) := by
  rw [Nat.digits_def' (b := 10) (n := y) (by decide) (by omega)]
  rw [Nat.digits_def' (b := 10) (n := y / 10) (by decide) (by omega)]
  have h1 : y / 10 / 10 = y / 100 := by omega
  rw [h1, Nat.digits_def' (b := 10) (n := y / 100) (by decide) (by omega)]
  have h2 : y / 100 / 10 = y / 1000 := by omega
  rw [h2]

private theorem seen (f x m y d : ℕ) (hd : d < 10) (hsize : 1000 ^ f ≤ y) (hx : x = y % 1000 ^ f)
    (h : see f x m = true) : m.testBit d = true ∨ d ∈ Nat.digits 10 y := by
  induction f generalizing x m y with
  | zero =>
    exact Or.inl (testBit_of_eq_1023 hd h)
  | succ f ih =>
    simp only [see, Bool.or_eq_true] at h
    rcases h with hm | hrec
    · exact Or.inl (testBit_of_eq_1023 hd hm)
    · have hsize' : 1000 ^ f ≤ y / 1000 := by
        rw [Nat.le_div_iff_mul_le (by decide)]
        simpa [pow_succ] using hsize
      have hx' : x / 1000 = (y / 1000) % 1000 ^ f := by
        rw [hx, pow_succ', Nat.mod_mul_right_div_self]
      have hy : 1000 ≤ y := by
        have h1 : 1 ≤ 1000 ^ f := Nat.succ_le_of_lt (pow_pos (by decide) f)
        calc 1000 = 1000 * 1 := by omega
          _ ≤ 1000 * 1000 ^ f := Nat.mul_le_mul_left 1000 h1
          _ = 1000 ^ (f + 1) := (pow_succ' 1000 f).symm
          _ ≤ y := hsize
      rcases ih (x / 1000) (m ||| tri x) (y / 1000) hsize' hx' hrec with hbit | hmem
      · rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hm | htri
        · exact Or.inl hm
        · right
          rw [digits_unfold_three hy]
          have hmod : x % 1000 = y % 1000 := by
            rw [hx, pow_succ']
            exact Nat.mod_mod_of_dvd y (dvd_mul_right 1000 (1000 ^ f))
          rcases tri_spec x d htri with h0 | h1 | h2
          · simp [show d = y % 10 by omega]
          · simp [show d = (y / 10) % 10 by omega]
          · simp [show d = (y / 100) % 10 by omega]
      · right
        rw [digits_unfold_three hy]
        simp [hmem]

private theorem start_eq (i : ℕ) : start i = 5 ^ (10001 + 1000 * i) % modLim := by
  induction i with
  | zero => rw [start, Nat.mul_zero, Nat.add_zero]
  | succ i ih =>
    rw [start, ih, show 10001 + 1000 * (i + 1) = 10001 + 1000 * i + 1000 by omega,
        pow_add 5 (10001 + 1000 * i) 1000, ← Nat.mul_mod]

private theorem walk_ok (n a : ℕ) (h : walk n (5^a % modLim) = true) (k : ℕ)
    (lo : a ≤ k) (hi : k < a+n) : see 60 (5^k % modLim) 0 = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [walk, Bool.and_eq_true] at h
    by_cases he : k = a
    · exact he.symm ▸ h.1
    · apply ih (a + 1) _ (by omega) (by omega)
      rw [pow_succ, ← Nat.mod_mul_mod]
      exact h.2

private theorem finish (k : ℕ) (lo : 10000 < k) (h : see 60 (5^k % modLim) 0 = true) :
    OMA.S_oeis_a284670.P k := by
  unfold OMA.S_oeis_a284670.P
  ext d
  rw [Finset.mem_range, List.mem_toFinset]
  constructor
  · exact Nat.digits_lt_base (by decide)
  intro hd
  have hs : 1000^60 ≤ 5^k :=
    le_trans (show 1000^60 ≤ 5^259 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rcases seen 60 _ 0 (5^k) d hd hs rfl h with h0 | hm
  · simp at h0
  · exact hm

private theorem conclude (all : Span 0 990) : OMA.R_oeis_a284670_R1_H2_R2.H1 := by
  intro k lo hi
  let i := (k - 10001) / 1000
  have hb : Band i := all i (by omega) (by omega)
  unfold Band at hb
  rw [start_eq] at hb
  exact finish k lo (walk_ok 1000 _ hb k (by omega) (by omega))

-- Check each disjoint band of 1000 successive exponents by kernel reduction.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b0 : Band 0 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b1 : Band 1 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b2 : Band 2 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b3 : Band 3 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b4 : Band 4 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b5 : Band 5 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b6 : Band 6 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b7 : Band 7 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b8 : Band 8 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b9 : Band 9 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b10 : Band 10 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b11 : Band 11 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b12 : Band 12 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b13 : Band 13 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b14 : Band 14 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b15 : Band 15 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b16 : Band 16 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b17 : Band 17 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b18 : Band 18 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b19 : Band 19 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b20 : Band 20 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b21 : Band 21 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b22 : Band 22 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b23 : Band 23 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b24 : Band 24 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b25 : Band 25 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b26 : Band 26 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b27 : Band 27 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b28 : Band 28 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b29 : Band 29 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b30 : Band 30 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b31 : Band 31 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b32 : Band 32 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b33 : Band 33 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b34 : Band 34 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b35 : Band 35 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b36 : Band 36 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b37 : Band 37 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b38 : Band 38 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b39 : Band 39 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b40 : Band 40 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b41 : Band 41 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b42 : Band 42 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b43 : Band 43 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b44 : Band 44 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b45 : Band 45 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b46 : Band 46 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b47 : Band 47 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b48 : Band 48 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b49 : Band 49 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b50 : Band 50 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b51 : Band 51 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b52 : Band 52 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b53 : Band 53 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b54 : Band 54 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b55 : Band 55 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b56 : Band 56 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b57 : Band 57 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b58 : Band 58 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b59 : Band 59 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b60 : Band 60 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b61 : Band 61 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b62 : Band 62 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b63 : Band 63 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b64 : Band 64 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b65 : Band 65 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b66 : Band 66 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b67 : Band 67 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b68 : Band 68 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b69 : Band 69 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b70 : Band 70 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b71 : Band 71 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b72 : Band 72 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b73 : Band 73 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b74 : Band 74 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b75 : Band 75 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b76 : Band 76 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b77 : Band 77 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b78 : Band 78 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b79 : Band 79 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b80 : Band 80 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b81 : Band 81 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b82 : Band 82 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b83 : Band 83 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b84 : Band 84 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b85 : Band 85 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b86 : Band 86 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b87 : Band 87 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b88 : Band 88 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b89 : Band 89 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b90 : Band 90 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b91 : Band 91 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b92 : Band 92 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b93 : Band 93 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b94 : Band 94 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b95 : Band 95 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b96 : Band 96 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b97 : Band 97 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b98 : Band 98 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b99 : Band 99 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b100 : Band 100 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b101 : Band 101 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b102 : Band 102 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b103 : Band 103 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b104 : Band 104 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b105 : Band 105 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b106 : Band 106 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b107 : Band 107 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b108 : Band 108 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b109 : Band 109 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b110 : Band 110 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b111 : Band 111 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b112 : Band 112 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b113 : Band 113 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b114 : Band 114 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b115 : Band 115 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b116 : Band 116 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b117 : Band 117 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b118 : Band 118 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b119 : Band 119 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b120 : Band 120 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b121 : Band 121 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b122 : Band 122 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b123 : Band 123 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b124 : Band 124 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b125 : Band 125 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b126 : Band 126 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b127 : Band 127 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b128 : Band 128 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b129 : Band 129 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b130 : Band 130 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b131 : Band 131 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b132 : Band 132 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b133 : Band 133 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b134 : Band 134 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b135 : Band 135 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b136 : Band 136 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b137 : Band 137 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b138 : Band 138 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b139 : Band 139 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b140 : Band 140 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b141 : Band 141 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b142 : Band 142 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b143 : Band 143 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b144 : Band 144 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b145 : Band 145 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b146 : Band 146 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b147 : Band 147 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b148 : Band 148 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b149 : Band 149 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b150 : Band 150 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b151 : Band 151 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b152 : Band 152 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b153 : Band 153 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b154 : Band 154 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b155 : Band 155 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b156 : Band 156 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b157 : Band 157 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b158 : Band 158 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b159 : Band 159 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b160 : Band 160 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b161 : Band 161 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b162 : Band 162 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b163 : Band 163 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b164 : Band 164 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b165 : Band 165 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b166 : Band 166 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b167 : Band 167 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b168 : Band 168 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b169 : Band 169 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b170 : Band 170 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b171 : Band 171 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b172 : Band 172 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b173 : Band 173 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b174 : Band 174 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b175 : Band 175 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b176 : Band 176 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b177 : Band 177 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b178 : Band 178 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b179 : Band 179 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b180 : Band 180 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b181 : Band 181 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b182 : Band 182 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b183 : Band 183 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b184 : Band 184 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b185 : Band 185 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b186 : Band 186 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b187 : Band 187 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b188 : Band 188 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b189 : Band 189 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b190 : Band 190 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b191 : Band 191 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b192 : Band 192 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b193 : Band 193 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b194 : Band 194 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b195 : Band 195 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b196 : Band 196 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b197 : Band 197 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b198 : Band 198 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b199 : Band 199 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b200 : Band 200 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b201 : Band 201 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b202 : Band 202 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b203 : Band 203 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b204 : Band 204 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b205 : Band 205 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b206 : Band 206 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b207 : Band 207 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b208 : Band 208 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b209 : Band 209 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b210 : Band 210 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b211 : Band 211 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b212 : Band 212 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b213 : Band 213 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b214 : Band 214 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b215 : Band 215 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b216 : Band 216 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b217 : Band 217 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b218 : Band 218 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b219 : Band 219 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b220 : Band 220 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b221 : Band 221 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b222 : Band 222 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b223 : Band 223 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b224 : Band 224 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b225 : Band 225 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b226 : Band 226 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b227 : Band 227 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b228 : Band 228 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b229 : Band 229 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b230 : Band 230 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b231 : Band 231 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b232 : Band 232 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b233 : Band 233 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b234 : Band 234 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b235 : Band 235 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b236 : Band 236 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b237 : Band 237 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b238 : Band 238 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b239 : Band 239 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b240 : Band 240 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b241 : Band 241 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b242 : Band 242 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b243 : Band 243 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b244 : Band 244 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b245 : Band 245 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b246 : Band 246 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b247 : Band 247 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b248 : Band 248 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b249 : Band 249 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b250 : Band 250 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b251 : Band 251 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b252 : Band 252 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b253 : Band 253 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b254 : Band 254 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b255 : Band 255 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b256 : Band 256 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b257 : Band 257 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b258 : Band 258 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b259 : Band 259 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b260 : Band 260 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b261 : Band 261 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b262 : Band 262 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b263 : Band 263 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b264 : Band 264 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b265 : Band 265 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b266 : Band 266 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b267 : Band 267 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b268 : Band 268 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b269 : Band 269 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b270 : Band 270 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b271 : Band 271 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b272 : Band 272 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b273 : Band 273 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b274 : Band 274 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b275 : Band 275 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b276 : Band 276 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b277 : Band 277 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b278 : Band 278 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b279 : Band 279 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b280 : Band 280 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b281 : Band 281 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b282 : Band 282 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b283 : Band 283 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b284 : Band 284 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b285 : Band 285 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b286 : Band 286 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b287 : Band 287 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b288 : Band 288 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b289 : Band 289 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b290 : Band 290 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b291 : Band 291 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b292 : Band 292 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b293 : Band 293 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b294 : Band 294 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b295 : Band 295 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b296 : Band 296 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b297 : Band 297 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b298 : Band 298 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b299 : Band 299 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b300 : Band 300 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b301 : Band 301 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b302 : Band 302 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b303 : Band 303 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b304 : Band 304 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b305 : Band 305 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b306 : Band 306 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b307 : Band 307 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b308 : Band 308 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b309 : Band 309 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b310 : Band 310 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b311 : Band 311 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b312 : Band 312 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b313 : Band 313 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b314 : Band 314 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b315 : Band 315 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b316 : Band 316 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b317 : Band 317 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b318 : Band 318 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b319 : Band 319 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b320 : Band 320 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b321 : Band 321 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b322 : Band 322 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b323 : Band 323 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b324 : Band 324 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b325 : Band 325 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b326 : Band 326 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b327 : Band 327 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b328 : Band 328 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b329 : Band 329 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b330 : Band 330 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b331 : Band 331 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b332 : Band 332 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b333 : Band 333 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b334 : Band 334 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b335 : Band 335 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b336 : Band 336 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b337 : Band 337 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b338 : Band 338 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b339 : Band 339 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b340 : Band 340 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b341 : Band 341 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b342 : Band 342 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b343 : Band 343 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b344 : Band 344 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b345 : Band 345 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b346 : Band 346 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b347 : Band 347 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b348 : Band 348 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b349 : Band 349 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b350 : Band 350 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b351 : Band 351 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b352 : Band 352 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b353 : Band 353 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b354 : Band 354 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b355 : Band 355 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b356 : Band 356 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b357 : Band 357 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b358 : Band 358 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b359 : Band 359 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b360 : Band 360 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b361 : Band 361 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b362 : Band 362 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b363 : Band 363 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b364 : Band 364 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b365 : Band 365 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b366 : Band 366 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b367 : Band 367 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b368 : Band 368 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b369 : Band 369 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b370 : Band 370 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b371 : Band 371 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b372 : Band 372 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b373 : Band 373 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b374 : Band 374 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b375 : Band 375 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b376 : Band 376 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b377 : Band 377 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b378 : Band 378 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b379 : Band 379 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b380 : Band 380 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b381 : Band 381 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b382 : Band 382 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b383 : Band 383 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b384 : Band 384 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b385 : Band 385 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b386 : Band 386 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b387 : Band 387 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b388 : Band 388 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b389 : Band 389 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b390 : Band 390 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b391 : Band 391 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b392 : Band 392 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b393 : Band 393 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b394 : Band 394 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b395 : Band 395 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b396 : Band 396 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b397 : Band 397 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b398 : Band 398 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b399 : Band 399 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b400 : Band 400 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b401 : Band 401 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b402 : Band 402 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b403 : Band 403 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b404 : Band 404 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b405 : Band 405 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b406 : Band 406 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b407 : Band 407 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b408 : Band 408 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b409 : Band 409 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b410 : Band 410 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b411 : Band 411 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b412 : Band 412 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b413 : Band 413 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b414 : Band 414 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b415 : Band 415 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b416 : Band 416 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b417 : Band 417 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b418 : Band 418 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b419 : Band 419 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b420 : Band 420 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b421 : Band 421 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b422 : Band 422 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b423 : Band 423 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b424 : Band 424 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b425 : Band 425 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b426 : Band 426 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b427 : Band 427 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b428 : Band 428 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b429 : Band 429 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b430 : Band 430 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b431 : Band 431 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b432 : Band 432 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b433 : Band 433 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b434 : Band 434 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b435 : Band 435 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b436 : Band 436 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b437 : Band 437 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b438 : Band 438 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b439 : Band 439 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b440 : Band 440 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b441 : Band 441 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b442 : Band 442 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b443 : Band 443 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b444 : Band 444 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b445 : Band 445 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b446 : Band 446 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b447 : Band 447 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b448 : Band 448 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b449 : Band 449 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b450 : Band 450 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b451 : Band 451 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b452 : Band 452 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b453 : Band 453 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b454 : Band 454 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b455 : Band 455 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b456 : Band 456 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b457 : Band 457 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b458 : Band 458 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b459 : Band 459 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b460 : Band 460 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b461 : Band 461 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b462 : Band 462 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b463 : Band 463 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b464 : Band 464 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b465 : Band 465 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b466 : Band 466 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b467 : Band 467 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b468 : Band 468 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b469 : Band 469 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b470 : Band 470 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b471 : Band 471 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b472 : Band 472 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b473 : Band 473 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b474 : Band 474 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b475 : Band 475 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b476 : Band 476 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b477 : Band 477 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b478 : Band 478 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b479 : Band 479 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b480 : Band 480 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b481 : Band 481 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b482 : Band 482 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b483 : Band 483 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b484 : Band 484 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b485 : Band 485 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b486 : Band 486 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b487 : Band 487 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b488 : Band 488 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b489 : Band 489 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b490 : Band 490 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b491 : Band 491 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b492 : Band 492 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b493 : Band 493 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b494 : Band 494 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b495 : Band 495 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b496 : Band 496 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b497 : Band 497 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b498 : Band 498 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b499 : Band 499 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b500 : Band 500 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b501 : Band 501 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b502 : Band 502 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b503 : Band 503 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b504 : Band 504 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b505 : Band 505 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b506 : Band 506 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b507 : Band 507 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b508 : Band 508 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b509 : Band 509 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b510 : Band 510 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b511 : Band 511 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b512 : Band 512 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b513 : Band 513 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b514 : Band 514 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b515 : Band 515 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b516 : Band 516 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b517 : Band 517 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b518 : Band 518 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b519 : Band 519 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b520 : Band 520 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b521 : Band 521 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b522 : Band 522 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b523 : Band 523 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b524 : Band 524 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b525 : Band 525 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b526 : Band 526 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b527 : Band 527 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b528 : Band 528 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b529 : Band 529 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b530 : Band 530 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b531 : Band 531 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b532 : Band 532 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b533 : Band 533 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b534 : Band 534 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b535 : Band 535 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b536 : Band 536 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b537 : Band 537 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b538 : Band 538 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b539 : Band 539 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b540 : Band 540 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b541 : Band 541 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b542 : Band 542 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b543 : Band 543 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b544 : Band 544 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b545 : Band 545 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b546 : Band 546 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b547 : Band 547 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b548 : Band 548 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b549 : Band 549 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b550 : Band 550 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b551 : Band 551 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b552 : Band 552 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b553 : Band 553 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b554 : Band 554 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b555 : Band 555 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b556 : Band 556 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b557 : Band 557 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b558 : Band 558 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b559 : Band 559 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b560 : Band 560 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b561 : Band 561 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b562 : Band 562 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b563 : Band 563 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b564 : Band 564 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b565 : Band 565 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b566 : Band 566 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b567 : Band 567 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b568 : Band 568 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b569 : Band 569 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b570 : Band 570 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b571 : Band 571 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b572 : Band 572 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b573 : Band 573 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b574 : Band 574 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b575 : Band 575 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b576 : Band 576 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b577 : Band 577 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b578 : Band 578 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b579 : Band 579 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b580 : Band 580 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b581 : Band 581 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b582 : Band 582 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b583 : Band 583 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b584 : Band 584 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b585 : Band 585 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b586 : Band 586 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b587 : Band 587 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b588 : Band 588 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b589 : Band 589 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b590 : Band 590 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b591 : Band 591 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b592 : Band 592 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b593 : Band 593 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b594 : Band 594 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b595 : Band 595 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b596 : Band 596 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b597 : Band 597 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b598 : Band 598 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b599 : Band 599 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b600 : Band 600 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b601 : Band 601 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b602 : Band 602 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b603 : Band 603 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b604 : Band 604 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b605 : Band 605 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b606 : Band 606 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b607 : Band 607 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b608 : Band 608 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b609 : Band 609 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b610 : Band 610 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b611 : Band 611 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b612 : Band 612 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b613 : Band 613 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b614 : Band 614 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b615 : Band 615 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b616 : Band 616 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b617 : Band 617 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b618 : Band 618 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b619 : Band 619 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b620 : Band 620 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b621 : Band 621 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b622 : Band 622 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b623 : Band 623 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b624 : Band 624 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b625 : Band 625 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b626 : Band 626 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b627 : Band 627 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b628 : Band 628 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b629 : Band 629 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b630 : Band 630 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b631 : Band 631 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b632 : Band 632 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b633 : Band 633 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b634 : Band 634 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b635 : Band 635 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b636 : Band 636 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b637 : Band 637 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b638 : Band 638 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b639 : Band 639 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b640 : Band 640 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b641 : Band 641 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b642 : Band 642 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b643 : Band 643 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b644 : Band 644 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b645 : Band 645 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b646 : Band 646 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b647 : Band 647 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b648 : Band 648 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b649 : Band 649 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b650 : Band 650 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b651 : Band 651 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b652 : Band 652 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b653 : Band 653 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b654 : Band 654 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b655 : Band 655 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b656 : Band 656 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b657 : Band 657 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b658 : Band 658 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b659 : Band 659 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b660 : Band 660 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b661 : Band 661 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b662 : Band 662 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b663 : Band 663 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b664 : Band 664 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b665 : Band 665 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b666 : Band 666 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b667 : Band 667 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b668 : Band 668 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b669 : Band 669 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b670 : Band 670 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b671 : Band 671 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b672 : Band 672 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b673 : Band 673 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b674 : Band 674 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b675 : Band 675 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b676 : Band 676 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b677 : Band 677 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b678 : Band 678 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b679 : Band 679 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b680 : Band 680 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b681 : Band 681 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b682 : Band 682 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b683 : Band 683 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b684 : Band 684 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b685 : Band 685 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b686 : Band 686 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b687 : Band 687 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b688 : Band 688 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b689 : Band 689 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b690 : Band 690 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b691 : Band 691 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b692 : Band 692 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b693 : Band 693 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b694 : Band 694 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b695 : Band 695 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b696 : Band 696 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b697 : Band 697 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b698 : Band 698 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b699 : Band 699 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b700 : Band 700 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b701 : Band 701 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b702 : Band 702 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b703 : Band 703 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b704 : Band 704 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b705 : Band 705 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b706 : Band 706 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b707 : Band 707 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b708 : Band 708 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b709 : Band 709 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b710 : Band 710 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b711 : Band 711 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b712 : Band 712 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b713 : Band 713 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b714 : Band 714 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b715 : Band 715 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b716 : Band 716 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b717 : Band 717 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b718 : Band 718 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b719 : Band 719 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b720 : Band 720 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b721 : Band 721 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b722 : Band 722 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b723 : Band 723 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b724 : Band 724 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b725 : Band 725 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b726 : Band 726 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b727 : Band 727 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b728 : Band 728 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b729 : Band 729 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b730 : Band 730 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b731 : Band 731 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b732 : Band 732 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b733 : Band 733 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b734 : Band 734 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b735 : Band 735 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b736 : Band 736 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b737 : Band 737 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b738 : Band 738 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b739 : Band 739 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b740 : Band 740 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b741 : Band 741 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b742 : Band 742 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b743 : Band 743 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b744 : Band 744 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b745 : Band 745 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b746 : Band 746 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b747 : Band 747 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b748 : Band 748 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b749 : Band 749 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b750 : Band 750 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b751 : Band 751 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b752 : Band 752 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b753 : Band 753 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b754 : Band 754 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b755 : Band 755 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b756 : Band 756 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b757 : Band 757 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b758 : Band 758 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b759 : Band 759 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b760 : Band 760 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b761 : Band 761 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b762 : Band 762 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b763 : Band 763 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b764 : Band 764 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b765 : Band 765 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b766 : Band 766 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b767 : Band 767 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b768 : Band 768 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b769 : Band 769 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b770 : Band 770 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b771 : Band 771 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b772 : Band 772 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b773 : Band 773 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b774 : Band 774 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b775 : Band 775 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b776 : Band 776 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b777 : Band 777 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b778 : Band 778 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b779 : Band 779 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b780 : Band 780 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b781 : Band 781 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b782 : Band 782 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b783 : Band 783 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b784 : Band 784 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b785 : Band 785 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b786 : Band 786 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b787 : Band 787 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b788 : Band 788 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b789 : Band 789 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b790 : Band 790 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b791 : Band 791 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b792 : Band 792 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b793 : Band 793 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b794 : Band 794 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b795 : Band 795 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b796 : Band 796 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b797 : Band 797 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b798 : Band 798 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b799 : Band 799 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b800 : Band 800 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b801 : Band 801 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b802 : Band 802 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b803 : Band 803 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b804 : Band 804 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b805 : Band 805 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b806 : Band 806 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b807 : Band 807 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b808 : Band 808 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b809 : Band 809 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b810 : Band 810 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b811 : Band 811 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b812 : Band 812 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b813 : Band 813 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b814 : Band 814 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b815 : Band 815 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b816 : Band 816 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b817 : Band 817 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b818 : Band 818 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b819 : Band 819 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b820 : Band 820 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b821 : Band 821 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b822 : Band 822 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b823 : Band 823 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b824 : Band 824 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b825 : Band 825 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b826 : Band 826 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b827 : Band 827 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b828 : Band 828 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b829 : Band 829 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b830 : Band 830 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b831 : Band 831 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b832 : Band 832 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b833 : Band 833 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b834 : Band 834 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b835 : Band 835 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b836 : Band 836 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b837 : Band 837 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b838 : Band 838 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b839 : Band 839 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b840 : Band 840 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b841 : Band 841 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b842 : Band 842 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b843 : Band 843 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b844 : Band 844 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b845 : Band 845 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b846 : Band 846 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b847 : Band 847 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b848 : Band 848 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b849 : Band 849 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b850 : Band 850 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b851 : Band 851 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b852 : Band 852 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b853 : Band 853 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b854 : Band 854 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b855 : Band 855 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b856 : Band 856 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b857 : Band 857 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b858 : Band 858 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b859 : Band 859 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b860 : Band 860 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b861 : Band 861 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b862 : Band 862 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b863 : Band 863 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b864 : Band 864 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b865 : Band 865 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b866 : Band 866 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b867 : Band 867 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b868 : Band 868 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b869 : Band 869 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b870 : Band 870 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b871 : Band 871 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b872 : Band 872 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b873 : Band 873 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b874 : Band 874 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b875 : Band 875 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b876 : Band 876 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b877 : Band 877 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b878 : Band 878 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b879 : Band 879 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b880 : Band 880 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b881 : Band 881 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b882 : Band 882 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b883 : Band 883 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b884 : Band 884 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b885 : Band 885 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b886 : Band 886 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b887 : Band 887 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b888 : Band 888 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b889 : Band 889 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b890 : Band 890 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b891 : Band 891 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b892 : Band 892 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b893 : Band 893 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b894 : Band 894 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b895 : Band 895 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b896 : Band 896 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b897 : Band 897 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b898 : Band 898 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b899 : Band 899 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b900 : Band 900 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b901 : Band 901 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b902 : Band 902 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b903 : Band 903 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b904 : Band 904 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b905 : Band 905 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b906 : Band 906 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b907 : Band 907 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b908 : Band 908 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b909 : Band 909 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b910 : Band 910 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b911 : Band 911 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b912 : Band 912 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b913 : Band 913 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b914 : Band 914 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b915 : Band 915 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b916 : Band 916 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b917 : Band 917 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b918 : Band 918 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b919 : Band 919 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b920 : Band 920 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b921 : Band 921 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b922 : Band 922 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b923 : Band 923 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b924 : Band 924 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b925 : Band 925 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b926 : Band 926 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b927 : Band 927 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b928 : Band 928 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b929 : Band 929 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b930 : Band 930 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b931 : Band 931 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b932 : Band 932 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b933 : Band 933 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b934 : Band 934 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b935 : Band 935 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b936 : Band 936 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b937 : Band 937 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b938 : Band 938 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b939 : Band 939 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b940 : Band 940 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b941 : Band 941 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b942 : Band 942 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b943 : Band 943 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b944 : Band 944 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b945 : Band 945 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b946 : Band 946 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b947 : Band 947 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b948 : Band 948 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b949 : Band 949 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b950 : Band 950 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b951 : Band 951 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b952 : Band 952 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b953 : Band 953 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b954 : Band 954 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b955 : Band 955 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b956 : Band 956 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b957 : Band 957 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b958 : Band 958 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b959 : Band 959 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b960 : Band 960 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b961 : Band 961 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b962 : Band 962 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b963 : Band 963 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b964 : Band 964 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b965 : Band 965 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b966 : Band 966 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b967 : Band 967 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b968 : Band 968 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b969 : Band 969 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b970 : Band 970 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b971 : Band 971 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b972 : Band 972 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b973 : Band 973 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b974 : Band 974 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b975 : Band 975 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b976 : Band 976 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b977 : Band 977 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b978 : Band 978 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b979 : Band 979 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b980 : Band 980 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b981 : Band 981 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b982 : Band 982 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b983 : Band 983 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b984 : Band 984 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b985 : Band 985 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b986 : Band 986 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b987 : Band 987 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b988 : Band 988 := by unfold Band; decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem b989 : Band 989 := by unfold Band; decide +kernel

-- Balanced unions cover all indices from 0 through 989.
private theorem span7_8 : Span 7 8 :=
  join 7 4 4 (join 7 2 2 (join 7 1 1 (single 7 b7) (single 8 b8)) (join 9 1 1 (single 9 b9) (single 10 b10))) (join 11 2 2 (join 11 1 1 (single 11 b11) (single 12 b12)) (join 13 1 1 (single 13 b13) (single 14 b14)))

private theorem span0_15 : Span 0 15 :=
  join 0 7 8 (join 0 3 4 (join 0 1 2 (single 0 b0) (join 1 1 1 (single 1 b1) (single 2 b2))) (join 3 2 2 (join 3 1 1 (single 3 b3) (single 4 b4)) (join 5 1 1 (single 5 b5) (single 6 b6)))) span7_8

private theorem span22_8 : Span 22 8 :=
  join 22 4 4 (join 22 2 2 (join 22 1 1 (single 22 b22) (single 23 b23)) (join 24 1 1 (single 24 b24) (single 25 b25))) (join 26 2 2 (join 26 1 1 (single 26 b26) (single 27 b27)) (join 28 1 1 (single 28 b28) (single 29 b29)))

private theorem span15_15 : Span 15 15 :=
  join 15 7 8 (join 15 3 4 (join 15 1 2 (single 15 b15) (join 16 1 1 (single 16 b16) (single 17 b17))) (join 18 2 2 (join 18 1 1 (single 18 b18) (single 19 b19)) (join 20 1 1 (single 20 b20) (single 21 b21)))) span22_8

private theorem span0_30 : Span 0 30 :=
  join 0 15 15 span0_15 span15_15

private theorem span37_8 : Span 37 8 :=
  join 37 4 4 (join 37 2 2 (join 37 1 1 (single 37 b37) (single 38 b38)) (join 39 1 1 (single 39 b39) (single 40 b40))) (join 41 2 2 (join 41 1 1 (single 41 b41) (single 42 b42)) (join 43 1 1 (single 43 b43) (single 44 b44)))

private theorem span30_15 : Span 30 15 :=
  join 30 7 8 (join 30 3 4 (join 30 1 2 (single 30 b30) (join 31 1 1 (single 31 b31) (single 32 b32))) (join 33 2 2 (join 33 1 1 (single 33 b33) (single 34 b34)) (join 35 1 1 (single 35 b35) (single 36 b36)))) span37_8

private theorem span45_8 : Span 45 8 :=
  join 45 4 4 (join 45 2 2 (join 45 1 1 (single 45 b45) (single 46 b46)) (join 47 1 1 (single 47 b47) (single 48 b48))) (join 49 2 2 (join 49 1 1 (single 49 b49) (single 50 b50)) (join 51 1 1 (single 51 b51) (single 52 b52)))

private theorem span53_8 : Span 53 8 :=
  join 53 4 4 (join 53 2 2 (join 53 1 1 (single 53 b53) (single 54 b54)) (join 55 1 1 (single 55 b55) (single 56 b56))) (join 57 2 2 (join 57 1 1 (single 57 b57) (single 58 b58)) (join 59 1 1 (single 59 b59) (single 60 b60)))

private theorem span45_16 : Span 45 16 :=
  join 45 8 8 span45_8 span53_8

private theorem span30_31 : Span 30 31 :=
  join 30 15 16 span30_15 span45_16

private theorem span0_61 : Span 0 61 :=
  join 0 30 31 span0_30 span30_31

private theorem span68_8 : Span 68 8 :=
  join 68 4 4 (join 68 2 2 (join 68 1 1 (single 68 b68) (single 69 b69)) (join 70 1 1 (single 70 b70) (single 71 b71))) (join 72 2 2 (join 72 1 1 (single 72 b72) (single 73 b73)) (join 74 1 1 (single 74 b74) (single 75 b75)))

private theorem span61_15 : Span 61 15 :=
  join 61 7 8 (join 61 3 4 (join 61 1 2 (single 61 b61) (join 62 1 1 (single 62 b62) (single 63 b63))) (join 64 2 2 (join 64 1 1 (single 64 b64) (single 65 b65)) (join 66 1 1 (single 66 b66) (single 67 b67)))) span68_8

private theorem span76_8 : Span 76 8 :=
  join 76 4 4 (join 76 2 2 (join 76 1 1 (single 76 b76) (single 77 b77)) (join 78 1 1 (single 78 b78) (single 79 b79))) (join 80 2 2 (join 80 1 1 (single 80 b80) (single 81 b81)) (join 82 1 1 (single 82 b82) (single 83 b83)))

private theorem span84_8 : Span 84 8 :=
  join 84 4 4 (join 84 2 2 (join 84 1 1 (single 84 b84) (single 85 b85)) (join 86 1 1 (single 86 b86) (single 87 b87))) (join 88 2 2 (join 88 1 1 (single 88 b88) (single 89 b89)) (join 90 1 1 (single 90 b90) (single 91 b91)))

private theorem span76_16 : Span 76 16 :=
  join 76 8 8 span76_8 span84_8

private theorem span61_31 : Span 61 31 :=
  join 61 15 16 span61_15 span76_16

private theorem span99_8 : Span 99 8 :=
  join 99 4 4 (join 99 2 2 (join 99 1 1 (single 99 b99) (single 100 b100)) (join 101 1 1 (single 101 b101) (single 102 b102))) (join 103 2 2 (join 103 1 1 (single 103 b103) (single 104 b104)) (join 105 1 1 (single 105 b105) (single 106 b106)))

private theorem span92_15 : Span 92 15 :=
  join 92 7 8 (join 92 3 4 (join 92 1 2 (single 92 b92) (join 93 1 1 (single 93 b93) (single 94 b94))) (join 95 2 2 (join 95 1 1 (single 95 b95) (single 96 b96)) (join 97 1 1 (single 97 b97) (single 98 b98)))) span99_8

private theorem span107_8 : Span 107 8 :=
  join 107 4 4 (join 107 2 2 (join 107 1 1 (single 107 b107) (single 108 b108)) (join 109 1 1 (single 109 b109) (single 110 b110))) (join 111 2 2 (join 111 1 1 (single 111 b111) (single 112 b112)) (join 113 1 1 (single 113 b113) (single 114 b114)))

private theorem span115_8 : Span 115 8 :=
  join 115 4 4 (join 115 2 2 (join 115 1 1 (single 115 b115) (single 116 b116)) (join 117 1 1 (single 117 b117) (single 118 b118))) (join 119 2 2 (join 119 1 1 (single 119 b119) (single 120 b120)) (join 121 1 1 (single 121 b121) (single 122 b122)))

private theorem span107_16 : Span 107 16 :=
  join 107 8 8 span107_8 span115_8

private theorem span92_31 : Span 92 31 :=
  join 92 15 16 span92_15 span107_16

private theorem span61_62 : Span 61 62 :=
  join 61 31 31 span61_31 span92_31

private theorem span0_123 : Span 0 123 :=
  join 0 61 62 span0_61 span61_62

private theorem span130_8 : Span 130 8 :=
  join 130 4 4 (join 130 2 2 (join 130 1 1 (single 130 b130) (single 131 b131)) (join 132 1 1 (single 132 b132) (single 133 b133))) (join 134 2 2 (join 134 1 1 (single 134 b134) (single 135 b135)) (join 136 1 1 (single 136 b136) (single 137 b137)))

private theorem span123_15 : Span 123 15 :=
  join 123 7 8 (join 123 3 4 (join 123 1 2 (single 123 b123) (join 124 1 1 (single 124 b124) (single 125 b125))) (join 126 2 2 (join 126 1 1 (single 126 b126) (single 127 b127)) (join 128 1 1 (single 128 b128) (single 129 b129)))) span130_8

private theorem span138_8 : Span 138 8 :=
  join 138 4 4 (join 138 2 2 (join 138 1 1 (single 138 b138) (single 139 b139)) (join 140 1 1 (single 140 b140) (single 141 b141))) (join 142 2 2 (join 142 1 1 (single 142 b142) (single 143 b143)) (join 144 1 1 (single 144 b144) (single 145 b145)))

private theorem span146_8 : Span 146 8 :=
  join 146 4 4 (join 146 2 2 (join 146 1 1 (single 146 b146) (single 147 b147)) (join 148 1 1 (single 148 b148) (single 149 b149))) (join 150 2 2 (join 150 1 1 (single 150 b150) (single 151 b151)) (join 152 1 1 (single 152 b152) (single 153 b153)))

private theorem span138_16 : Span 138 16 :=
  join 138 8 8 span138_8 span146_8

private theorem span123_31 : Span 123 31 :=
  join 123 15 16 span123_15 span138_16

private theorem span161_8 : Span 161 8 :=
  join 161 4 4 (join 161 2 2 (join 161 1 1 (single 161 b161) (single 162 b162)) (join 163 1 1 (single 163 b163) (single 164 b164))) (join 165 2 2 (join 165 1 1 (single 165 b165) (single 166 b166)) (join 167 1 1 (single 167 b167) (single 168 b168)))

private theorem span154_15 : Span 154 15 :=
  join 154 7 8 (join 154 3 4 (join 154 1 2 (single 154 b154) (join 155 1 1 (single 155 b155) (single 156 b156))) (join 157 2 2 (join 157 1 1 (single 157 b157) (single 158 b158)) (join 159 1 1 (single 159 b159) (single 160 b160)))) span161_8

private theorem span169_8 : Span 169 8 :=
  join 169 4 4 (join 169 2 2 (join 169 1 1 (single 169 b169) (single 170 b170)) (join 171 1 1 (single 171 b171) (single 172 b172))) (join 173 2 2 (join 173 1 1 (single 173 b173) (single 174 b174)) (join 175 1 1 (single 175 b175) (single 176 b176)))

private theorem span177_8 : Span 177 8 :=
  join 177 4 4 (join 177 2 2 (join 177 1 1 (single 177 b177) (single 178 b178)) (join 179 1 1 (single 179 b179) (single 180 b180))) (join 181 2 2 (join 181 1 1 (single 181 b181) (single 182 b182)) (join 183 1 1 (single 183 b183) (single 184 b184)))

private theorem span169_16 : Span 169 16 :=
  join 169 8 8 span169_8 span177_8

private theorem span154_31 : Span 154 31 :=
  join 154 15 16 span154_15 span169_16

private theorem span123_62 : Span 123 62 :=
  join 123 31 31 span123_31 span154_31

private theorem span192_8 : Span 192 8 :=
  join 192 4 4 (join 192 2 2 (join 192 1 1 (single 192 b192) (single 193 b193)) (join 194 1 1 (single 194 b194) (single 195 b195))) (join 196 2 2 (join 196 1 1 (single 196 b196) (single 197 b197)) (join 198 1 1 (single 198 b198) (single 199 b199)))

private theorem span185_15 : Span 185 15 :=
  join 185 7 8 (join 185 3 4 (join 185 1 2 (single 185 b185) (join 186 1 1 (single 186 b186) (single 187 b187))) (join 188 2 2 (join 188 1 1 (single 188 b188) (single 189 b189)) (join 190 1 1 (single 190 b190) (single 191 b191)))) span192_8

private theorem span200_8 : Span 200 8 :=
  join 200 4 4 (join 200 2 2 (join 200 1 1 (single 200 b200) (single 201 b201)) (join 202 1 1 (single 202 b202) (single 203 b203))) (join 204 2 2 (join 204 1 1 (single 204 b204) (single 205 b205)) (join 206 1 1 (single 206 b206) (single 207 b207)))

private theorem span208_8 : Span 208 8 :=
  join 208 4 4 (join 208 2 2 (join 208 1 1 (single 208 b208) (single 209 b209)) (join 210 1 1 (single 210 b210) (single 211 b211))) (join 212 2 2 (join 212 1 1 (single 212 b212) (single 213 b213)) (join 214 1 1 (single 214 b214) (single 215 b215)))

private theorem span200_16 : Span 200 16 :=
  join 200 8 8 span200_8 span208_8

private theorem span185_31 : Span 185 31 :=
  join 185 15 16 span185_15 span200_16

private theorem span223_8 : Span 223 8 :=
  join 223 4 4 (join 223 2 2 (join 223 1 1 (single 223 b223) (single 224 b224)) (join 225 1 1 (single 225 b225) (single 226 b226))) (join 227 2 2 (join 227 1 1 (single 227 b227) (single 228 b228)) (join 229 1 1 (single 229 b229) (single 230 b230)))

private theorem span216_15 : Span 216 15 :=
  join 216 7 8 (join 216 3 4 (join 216 1 2 (single 216 b216) (join 217 1 1 (single 217 b217) (single 218 b218))) (join 219 2 2 (join 219 1 1 (single 219 b219) (single 220 b220)) (join 221 1 1 (single 221 b221) (single 222 b222)))) span223_8

private theorem span231_8 : Span 231 8 :=
  join 231 4 4 (join 231 2 2 (join 231 1 1 (single 231 b231) (single 232 b232)) (join 233 1 1 (single 233 b233) (single 234 b234))) (join 235 2 2 (join 235 1 1 (single 235 b235) (single 236 b236)) (join 237 1 1 (single 237 b237) (single 238 b238)))

private theorem span239_8 : Span 239 8 :=
  join 239 4 4 (join 239 2 2 (join 239 1 1 (single 239 b239) (single 240 b240)) (join 241 1 1 (single 241 b241) (single 242 b242))) (join 243 2 2 (join 243 1 1 (single 243 b243) (single 244 b244)) (join 245 1 1 (single 245 b245) (single 246 b246)))

private theorem span231_16 : Span 231 16 :=
  join 231 8 8 span231_8 span239_8

private theorem span216_31 : Span 216 31 :=
  join 216 15 16 span216_15 span231_16

private theorem span185_62 : Span 185 62 :=
  join 185 31 31 span185_31 span216_31

private theorem span123_124 : Span 123 124 :=
  join 123 62 62 span123_62 span185_62

private theorem span0_247 : Span 0 247 :=
  join 0 123 124 span0_123 span123_124

private theorem span254_8 : Span 254 8 :=
  join 254 4 4 (join 254 2 2 (join 254 1 1 (single 254 b254) (single 255 b255)) (join 256 1 1 (single 256 b256) (single 257 b257))) (join 258 2 2 (join 258 1 1 (single 258 b258) (single 259 b259)) (join 260 1 1 (single 260 b260) (single 261 b261)))

private theorem span247_15 : Span 247 15 :=
  join 247 7 8 (join 247 3 4 (join 247 1 2 (single 247 b247) (join 248 1 1 (single 248 b248) (single 249 b249))) (join 250 2 2 (join 250 1 1 (single 250 b250) (single 251 b251)) (join 252 1 1 (single 252 b252) (single 253 b253)))) span254_8

private theorem span262_8 : Span 262 8 :=
  join 262 4 4 (join 262 2 2 (join 262 1 1 (single 262 b262) (single 263 b263)) (join 264 1 1 (single 264 b264) (single 265 b265))) (join 266 2 2 (join 266 1 1 (single 266 b266) (single 267 b267)) (join 268 1 1 (single 268 b268) (single 269 b269)))

private theorem span270_8 : Span 270 8 :=
  join 270 4 4 (join 270 2 2 (join 270 1 1 (single 270 b270) (single 271 b271)) (join 272 1 1 (single 272 b272) (single 273 b273))) (join 274 2 2 (join 274 1 1 (single 274 b274) (single 275 b275)) (join 276 1 1 (single 276 b276) (single 277 b277)))

private theorem span262_16 : Span 262 16 :=
  join 262 8 8 span262_8 span270_8

private theorem span247_31 : Span 247 31 :=
  join 247 15 16 span247_15 span262_16

private theorem span285_8 : Span 285 8 :=
  join 285 4 4 (join 285 2 2 (join 285 1 1 (single 285 b285) (single 286 b286)) (join 287 1 1 (single 287 b287) (single 288 b288))) (join 289 2 2 (join 289 1 1 (single 289 b289) (single 290 b290)) (join 291 1 1 (single 291 b291) (single 292 b292)))

private theorem span278_15 : Span 278 15 :=
  join 278 7 8 (join 278 3 4 (join 278 1 2 (single 278 b278) (join 279 1 1 (single 279 b279) (single 280 b280))) (join 281 2 2 (join 281 1 1 (single 281 b281) (single 282 b282)) (join 283 1 1 (single 283 b283) (single 284 b284)))) span285_8

private theorem span293_8 : Span 293 8 :=
  join 293 4 4 (join 293 2 2 (join 293 1 1 (single 293 b293) (single 294 b294)) (join 295 1 1 (single 295 b295) (single 296 b296))) (join 297 2 2 (join 297 1 1 (single 297 b297) (single 298 b298)) (join 299 1 1 (single 299 b299) (single 300 b300)))

private theorem span301_8 : Span 301 8 :=
  join 301 4 4 (join 301 2 2 (join 301 1 1 (single 301 b301) (single 302 b302)) (join 303 1 1 (single 303 b303) (single 304 b304))) (join 305 2 2 (join 305 1 1 (single 305 b305) (single 306 b306)) (join 307 1 1 (single 307 b307) (single 308 b308)))

private theorem span293_16 : Span 293 16 :=
  join 293 8 8 span293_8 span301_8

private theorem span278_31 : Span 278 31 :=
  join 278 15 16 span278_15 span293_16

private theorem span247_62 : Span 247 62 :=
  join 247 31 31 span247_31 span278_31

private theorem span316_8 : Span 316 8 :=
  join 316 4 4 (join 316 2 2 (join 316 1 1 (single 316 b316) (single 317 b317)) (join 318 1 1 (single 318 b318) (single 319 b319))) (join 320 2 2 (join 320 1 1 (single 320 b320) (single 321 b321)) (join 322 1 1 (single 322 b322) (single 323 b323)))

private theorem span309_15 : Span 309 15 :=
  join 309 7 8 (join 309 3 4 (join 309 1 2 (single 309 b309) (join 310 1 1 (single 310 b310) (single 311 b311))) (join 312 2 2 (join 312 1 1 (single 312 b312) (single 313 b313)) (join 314 1 1 (single 314 b314) (single 315 b315)))) span316_8

private theorem span324_8 : Span 324 8 :=
  join 324 4 4 (join 324 2 2 (join 324 1 1 (single 324 b324) (single 325 b325)) (join 326 1 1 (single 326 b326) (single 327 b327))) (join 328 2 2 (join 328 1 1 (single 328 b328) (single 329 b329)) (join 330 1 1 (single 330 b330) (single 331 b331)))

private theorem span332_8 : Span 332 8 :=
  join 332 4 4 (join 332 2 2 (join 332 1 1 (single 332 b332) (single 333 b333)) (join 334 1 1 (single 334 b334) (single 335 b335))) (join 336 2 2 (join 336 1 1 (single 336 b336) (single 337 b337)) (join 338 1 1 (single 338 b338) (single 339 b339)))

private theorem span324_16 : Span 324 16 :=
  join 324 8 8 span324_8 span332_8

private theorem span309_31 : Span 309 31 :=
  join 309 15 16 span309_15 span324_16

private theorem span347_8 : Span 347 8 :=
  join 347 4 4 (join 347 2 2 (join 347 1 1 (single 347 b347) (single 348 b348)) (join 349 1 1 (single 349 b349) (single 350 b350))) (join 351 2 2 (join 351 1 1 (single 351 b351) (single 352 b352)) (join 353 1 1 (single 353 b353) (single 354 b354)))

private theorem span340_15 : Span 340 15 :=
  join 340 7 8 (join 340 3 4 (join 340 1 2 (single 340 b340) (join 341 1 1 (single 341 b341) (single 342 b342))) (join 343 2 2 (join 343 1 1 (single 343 b343) (single 344 b344)) (join 345 1 1 (single 345 b345) (single 346 b346)))) span347_8

private theorem span355_8 : Span 355 8 :=
  join 355 4 4 (join 355 2 2 (join 355 1 1 (single 355 b355) (single 356 b356)) (join 357 1 1 (single 357 b357) (single 358 b358))) (join 359 2 2 (join 359 1 1 (single 359 b359) (single 360 b360)) (join 361 1 1 (single 361 b361) (single 362 b362)))

private theorem span363_8 : Span 363 8 :=
  join 363 4 4 (join 363 2 2 (join 363 1 1 (single 363 b363) (single 364 b364)) (join 365 1 1 (single 365 b365) (single 366 b366))) (join 367 2 2 (join 367 1 1 (single 367 b367) (single 368 b368)) (join 369 1 1 (single 369 b369) (single 370 b370)))

private theorem span355_16 : Span 355 16 :=
  join 355 8 8 span355_8 span363_8

private theorem span340_31 : Span 340 31 :=
  join 340 15 16 span340_15 span355_16

private theorem span309_62 : Span 309 62 :=
  join 309 31 31 span309_31 span340_31

private theorem span247_124 : Span 247 124 :=
  join 247 62 62 span247_62 span309_62

private theorem span378_8 : Span 378 8 :=
  join 378 4 4 (join 378 2 2 (join 378 1 1 (single 378 b378) (single 379 b379)) (join 380 1 1 (single 380 b380) (single 381 b381))) (join 382 2 2 (join 382 1 1 (single 382 b382) (single 383 b383)) (join 384 1 1 (single 384 b384) (single 385 b385)))

private theorem span371_15 : Span 371 15 :=
  join 371 7 8 (join 371 3 4 (join 371 1 2 (single 371 b371) (join 372 1 1 (single 372 b372) (single 373 b373))) (join 374 2 2 (join 374 1 1 (single 374 b374) (single 375 b375)) (join 376 1 1 (single 376 b376) (single 377 b377)))) span378_8

private theorem span386_8 : Span 386 8 :=
  join 386 4 4 (join 386 2 2 (join 386 1 1 (single 386 b386) (single 387 b387)) (join 388 1 1 (single 388 b388) (single 389 b389))) (join 390 2 2 (join 390 1 1 (single 390 b390) (single 391 b391)) (join 392 1 1 (single 392 b392) (single 393 b393)))

private theorem span394_8 : Span 394 8 :=
  join 394 4 4 (join 394 2 2 (join 394 1 1 (single 394 b394) (single 395 b395)) (join 396 1 1 (single 396 b396) (single 397 b397))) (join 398 2 2 (join 398 1 1 (single 398 b398) (single 399 b399)) (join 400 1 1 (single 400 b400) (single 401 b401)))

private theorem span386_16 : Span 386 16 :=
  join 386 8 8 span386_8 span394_8

private theorem span371_31 : Span 371 31 :=
  join 371 15 16 span371_15 span386_16

private theorem span409_8 : Span 409 8 :=
  join 409 4 4 (join 409 2 2 (join 409 1 1 (single 409 b409) (single 410 b410)) (join 411 1 1 (single 411 b411) (single 412 b412))) (join 413 2 2 (join 413 1 1 (single 413 b413) (single 414 b414)) (join 415 1 1 (single 415 b415) (single 416 b416)))

private theorem span402_15 : Span 402 15 :=
  join 402 7 8 (join 402 3 4 (join 402 1 2 (single 402 b402) (join 403 1 1 (single 403 b403) (single 404 b404))) (join 405 2 2 (join 405 1 1 (single 405 b405) (single 406 b406)) (join 407 1 1 (single 407 b407) (single 408 b408)))) span409_8

private theorem span417_8 : Span 417 8 :=
  join 417 4 4 (join 417 2 2 (join 417 1 1 (single 417 b417) (single 418 b418)) (join 419 1 1 (single 419 b419) (single 420 b420))) (join 421 2 2 (join 421 1 1 (single 421 b421) (single 422 b422)) (join 423 1 1 (single 423 b423) (single 424 b424)))

private theorem span425_8 : Span 425 8 :=
  join 425 4 4 (join 425 2 2 (join 425 1 1 (single 425 b425) (single 426 b426)) (join 427 1 1 (single 427 b427) (single 428 b428))) (join 429 2 2 (join 429 1 1 (single 429 b429) (single 430 b430)) (join 431 1 1 (single 431 b431) (single 432 b432)))

private theorem span417_16 : Span 417 16 :=
  join 417 8 8 span417_8 span425_8

private theorem span402_31 : Span 402 31 :=
  join 402 15 16 span402_15 span417_16

private theorem span371_62 : Span 371 62 :=
  join 371 31 31 span371_31 span402_31

private theorem span440_8 : Span 440 8 :=
  join 440 4 4 (join 440 2 2 (join 440 1 1 (single 440 b440) (single 441 b441)) (join 442 1 1 (single 442 b442) (single 443 b443))) (join 444 2 2 (join 444 1 1 (single 444 b444) (single 445 b445)) (join 446 1 1 (single 446 b446) (single 447 b447)))

private theorem span433_15 : Span 433 15 :=
  join 433 7 8 (join 433 3 4 (join 433 1 2 (single 433 b433) (join 434 1 1 (single 434 b434) (single 435 b435))) (join 436 2 2 (join 436 1 1 (single 436 b436) (single 437 b437)) (join 438 1 1 (single 438 b438) (single 439 b439)))) span440_8

private theorem span448_8 : Span 448 8 :=
  join 448 4 4 (join 448 2 2 (join 448 1 1 (single 448 b448) (single 449 b449)) (join 450 1 1 (single 450 b450) (single 451 b451))) (join 452 2 2 (join 452 1 1 (single 452 b452) (single 453 b453)) (join 454 1 1 (single 454 b454) (single 455 b455)))

private theorem span456_8 : Span 456 8 :=
  join 456 4 4 (join 456 2 2 (join 456 1 1 (single 456 b456) (single 457 b457)) (join 458 1 1 (single 458 b458) (single 459 b459))) (join 460 2 2 (join 460 1 1 (single 460 b460) (single 461 b461)) (join 462 1 1 (single 462 b462) (single 463 b463)))

private theorem span448_16 : Span 448 16 :=
  join 448 8 8 span448_8 span456_8

private theorem span433_31 : Span 433 31 :=
  join 433 15 16 span433_15 span448_16

private theorem span471_8 : Span 471 8 :=
  join 471 4 4 (join 471 2 2 (join 471 1 1 (single 471 b471) (single 472 b472)) (join 473 1 1 (single 473 b473) (single 474 b474))) (join 475 2 2 (join 475 1 1 (single 475 b475) (single 476 b476)) (join 477 1 1 (single 477 b477) (single 478 b478)))

private theorem span464_15 : Span 464 15 :=
  join 464 7 8 (join 464 3 4 (join 464 1 2 (single 464 b464) (join 465 1 1 (single 465 b465) (single 466 b466))) (join 467 2 2 (join 467 1 1 (single 467 b467) (single 468 b468)) (join 469 1 1 (single 469 b469) (single 470 b470)))) span471_8

private theorem span479_8 : Span 479 8 :=
  join 479 4 4 (join 479 2 2 (join 479 1 1 (single 479 b479) (single 480 b480)) (join 481 1 1 (single 481 b481) (single 482 b482))) (join 483 2 2 (join 483 1 1 (single 483 b483) (single 484 b484)) (join 485 1 1 (single 485 b485) (single 486 b486)))

private theorem span487_8 : Span 487 8 :=
  join 487 4 4 (join 487 2 2 (join 487 1 1 (single 487 b487) (single 488 b488)) (join 489 1 1 (single 489 b489) (single 490 b490))) (join 491 2 2 (join 491 1 1 (single 491 b491) (single 492 b492)) (join 493 1 1 (single 493 b493) (single 494 b494)))

private theorem span479_16 : Span 479 16 :=
  join 479 8 8 span479_8 span487_8

private theorem span464_31 : Span 464 31 :=
  join 464 15 16 span464_15 span479_16

private theorem span433_62 : Span 433 62 :=
  join 433 31 31 span433_31 span464_31

private theorem span371_124 : Span 371 124 :=
  join 371 62 62 span371_62 span433_62

private theorem span247_248 : Span 247 248 :=
  join 247 124 124 span247_124 span371_124

private theorem span0_495 : Span 0 495 :=
  join 0 247 248 span0_247 span247_248

private theorem span502_8 : Span 502 8 :=
  join 502 4 4 (join 502 2 2 (join 502 1 1 (single 502 b502) (single 503 b503)) (join 504 1 1 (single 504 b504) (single 505 b505))) (join 506 2 2 (join 506 1 1 (single 506 b506) (single 507 b507)) (join 508 1 1 (single 508 b508) (single 509 b509)))

private theorem span495_15 : Span 495 15 :=
  join 495 7 8 (join 495 3 4 (join 495 1 2 (single 495 b495) (join 496 1 1 (single 496 b496) (single 497 b497))) (join 498 2 2 (join 498 1 1 (single 498 b498) (single 499 b499)) (join 500 1 1 (single 500 b500) (single 501 b501)))) span502_8

private theorem span517_8 : Span 517 8 :=
  join 517 4 4 (join 517 2 2 (join 517 1 1 (single 517 b517) (single 518 b518)) (join 519 1 1 (single 519 b519) (single 520 b520))) (join 521 2 2 (join 521 1 1 (single 521 b521) (single 522 b522)) (join 523 1 1 (single 523 b523) (single 524 b524)))

private theorem span510_15 : Span 510 15 :=
  join 510 7 8 (join 510 3 4 (join 510 1 2 (single 510 b510) (join 511 1 1 (single 511 b511) (single 512 b512))) (join 513 2 2 (join 513 1 1 (single 513 b513) (single 514 b514)) (join 515 1 1 (single 515 b515) (single 516 b516)))) span517_8

private theorem span495_30 : Span 495 30 :=
  join 495 15 15 span495_15 span510_15

private theorem span532_8 : Span 532 8 :=
  join 532 4 4 (join 532 2 2 (join 532 1 1 (single 532 b532) (single 533 b533)) (join 534 1 1 (single 534 b534) (single 535 b535))) (join 536 2 2 (join 536 1 1 (single 536 b536) (single 537 b537)) (join 538 1 1 (single 538 b538) (single 539 b539)))

private theorem span525_15 : Span 525 15 :=
  join 525 7 8 (join 525 3 4 (join 525 1 2 (single 525 b525) (join 526 1 1 (single 526 b526) (single 527 b527))) (join 528 2 2 (join 528 1 1 (single 528 b528) (single 529 b529)) (join 530 1 1 (single 530 b530) (single 531 b531)))) span532_8

private theorem span540_8 : Span 540 8 :=
  join 540 4 4 (join 540 2 2 (join 540 1 1 (single 540 b540) (single 541 b541)) (join 542 1 1 (single 542 b542) (single 543 b543))) (join 544 2 2 (join 544 1 1 (single 544 b544) (single 545 b545)) (join 546 1 1 (single 546 b546) (single 547 b547)))

private theorem span548_8 : Span 548 8 :=
  join 548 4 4 (join 548 2 2 (join 548 1 1 (single 548 b548) (single 549 b549)) (join 550 1 1 (single 550 b550) (single 551 b551))) (join 552 2 2 (join 552 1 1 (single 552 b552) (single 553 b553)) (join 554 1 1 (single 554 b554) (single 555 b555)))

private theorem span540_16 : Span 540 16 :=
  join 540 8 8 span540_8 span548_8

private theorem span525_31 : Span 525 31 :=
  join 525 15 16 span525_15 span540_16

private theorem span495_61 : Span 495 61 :=
  join 495 30 31 span495_30 span525_31

private theorem span563_8 : Span 563 8 :=
  join 563 4 4 (join 563 2 2 (join 563 1 1 (single 563 b563) (single 564 b564)) (join 565 1 1 (single 565 b565) (single 566 b566))) (join 567 2 2 (join 567 1 1 (single 567 b567) (single 568 b568)) (join 569 1 1 (single 569 b569) (single 570 b570)))

private theorem span556_15 : Span 556 15 :=
  join 556 7 8 (join 556 3 4 (join 556 1 2 (single 556 b556) (join 557 1 1 (single 557 b557) (single 558 b558))) (join 559 2 2 (join 559 1 1 (single 559 b559) (single 560 b560)) (join 561 1 1 (single 561 b561) (single 562 b562)))) span563_8

private theorem span571_8 : Span 571 8 :=
  join 571 4 4 (join 571 2 2 (join 571 1 1 (single 571 b571) (single 572 b572)) (join 573 1 1 (single 573 b573) (single 574 b574))) (join 575 2 2 (join 575 1 1 (single 575 b575) (single 576 b576)) (join 577 1 1 (single 577 b577) (single 578 b578)))

private theorem span579_8 : Span 579 8 :=
  join 579 4 4 (join 579 2 2 (join 579 1 1 (single 579 b579) (single 580 b580)) (join 581 1 1 (single 581 b581) (single 582 b582))) (join 583 2 2 (join 583 1 1 (single 583 b583) (single 584 b584)) (join 585 1 1 (single 585 b585) (single 586 b586)))

private theorem span571_16 : Span 571 16 :=
  join 571 8 8 span571_8 span579_8

private theorem span556_31 : Span 556 31 :=
  join 556 15 16 span556_15 span571_16

private theorem span594_8 : Span 594 8 :=
  join 594 4 4 (join 594 2 2 (join 594 1 1 (single 594 b594) (single 595 b595)) (join 596 1 1 (single 596 b596) (single 597 b597))) (join 598 2 2 (join 598 1 1 (single 598 b598) (single 599 b599)) (join 600 1 1 (single 600 b600) (single 601 b601)))

private theorem span587_15 : Span 587 15 :=
  join 587 7 8 (join 587 3 4 (join 587 1 2 (single 587 b587) (join 588 1 1 (single 588 b588) (single 589 b589))) (join 590 2 2 (join 590 1 1 (single 590 b590) (single 591 b591)) (join 592 1 1 (single 592 b592) (single 593 b593)))) span594_8

private theorem span602_8 : Span 602 8 :=
  join 602 4 4 (join 602 2 2 (join 602 1 1 (single 602 b602) (single 603 b603)) (join 604 1 1 (single 604 b604) (single 605 b605))) (join 606 2 2 (join 606 1 1 (single 606 b606) (single 607 b607)) (join 608 1 1 (single 608 b608) (single 609 b609)))

private theorem span610_8 : Span 610 8 :=
  join 610 4 4 (join 610 2 2 (join 610 1 1 (single 610 b610) (single 611 b611)) (join 612 1 1 (single 612 b612) (single 613 b613))) (join 614 2 2 (join 614 1 1 (single 614 b614) (single 615 b615)) (join 616 1 1 (single 616 b616) (single 617 b617)))

private theorem span602_16 : Span 602 16 :=
  join 602 8 8 span602_8 span610_8

private theorem span587_31 : Span 587 31 :=
  join 587 15 16 span587_15 span602_16

private theorem span556_62 : Span 556 62 :=
  join 556 31 31 span556_31 span587_31

private theorem span495_123 : Span 495 123 :=
  join 495 61 62 span495_61 span556_62

private theorem span625_8 : Span 625 8 :=
  join 625 4 4 (join 625 2 2 (join 625 1 1 (single 625 b625) (single 626 b626)) (join 627 1 1 (single 627 b627) (single 628 b628))) (join 629 2 2 (join 629 1 1 (single 629 b629) (single 630 b630)) (join 631 1 1 (single 631 b631) (single 632 b632)))

private theorem span618_15 : Span 618 15 :=
  join 618 7 8 (join 618 3 4 (join 618 1 2 (single 618 b618) (join 619 1 1 (single 619 b619) (single 620 b620))) (join 621 2 2 (join 621 1 1 (single 621 b621) (single 622 b622)) (join 623 1 1 (single 623 b623) (single 624 b624)))) span625_8

private theorem span633_8 : Span 633 8 :=
  join 633 4 4 (join 633 2 2 (join 633 1 1 (single 633 b633) (single 634 b634)) (join 635 1 1 (single 635 b635) (single 636 b636))) (join 637 2 2 (join 637 1 1 (single 637 b637) (single 638 b638)) (join 639 1 1 (single 639 b639) (single 640 b640)))

private theorem span641_8 : Span 641 8 :=
  join 641 4 4 (join 641 2 2 (join 641 1 1 (single 641 b641) (single 642 b642)) (join 643 1 1 (single 643 b643) (single 644 b644))) (join 645 2 2 (join 645 1 1 (single 645 b645) (single 646 b646)) (join 647 1 1 (single 647 b647) (single 648 b648)))

private theorem span633_16 : Span 633 16 :=
  join 633 8 8 span633_8 span641_8

private theorem span618_31 : Span 618 31 :=
  join 618 15 16 span618_15 span633_16

private theorem span656_8 : Span 656 8 :=
  join 656 4 4 (join 656 2 2 (join 656 1 1 (single 656 b656) (single 657 b657)) (join 658 1 1 (single 658 b658) (single 659 b659))) (join 660 2 2 (join 660 1 1 (single 660 b660) (single 661 b661)) (join 662 1 1 (single 662 b662) (single 663 b663)))

private theorem span649_15 : Span 649 15 :=
  join 649 7 8 (join 649 3 4 (join 649 1 2 (single 649 b649) (join 650 1 1 (single 650 b650) (single 651 b651))) (join 652 2 2 (join 652 1 1 (single 652 b652) (single 653 b653)) (join 654 1 1 (single 654 b654) (single 655 b655)))) span656_8

private theorem span664_8 : Span 664 8 :=
  join 664 4 4 (join 664 2 2 (join 664 1 1 (single 664 b664) (single 665 b665)) (join 666 1 1 (single 666 b666) (single 667 b667))) (join 668 2 2 (join 668 1 1 (single 668 b668) (single 669 b669)) (join 670 1 1 (single 670 b670) (single 671 b671)))

private theorem span672_8 : Span 672 8 :=
  join 672 4 4 (join 672 2 2 (join 672 1 1 (single 672 b672) (single 673 b673)) (join 674 1 1 (single 674 b674) (single 675 b675))) (join 676 2 2 (join 676 1 1 (single 676 b676) (single 677 b677)) (join 678 1 1 (single 678 b678) (single 679 b679)))

private theorem span664_16 : Span 664 16 :=
  join 664 8 8 span664_8 span672_8

private theorem span649_31 : Span 649 31 :=
  join 649 15 16 span649_15 span664_16

private theorem span618_62 : Span 618 62 :=
  join 618 31 31 span618_31 span649_31

private theorem span687_8 : Span 687 8 :=
  join 687 4 4 (join 687 2 2 (join 687 1 1 (single 687 b687) (single 688 b688)) (join 689 1 1 (single 689 b689) (single 690 b690))) (join 691 2 2 (join 691 1 1 (single 691 b691) (single 692 b692)) (join 693 1 1 (single 693 b693) (single 694 b694)))

private theorem span680_15 : Span 680 15 :=
  join 680 7 8 (join 680 3 4 (join 680 1 2 (single 680 b680) (join 681 1 1 (single 681 b681) (single 682 b682))) (join 683 2 2 (join 683 1 1 (single 683 b683) (single 684 b684)) (join 685 1 1 (single 685 b685) (single 686 b686)))) span687_8

private theorem span695_8 : Span 695 8 :=
  join 695 4 4 (join 695 2 2 (join 695 1 1 (single 695 b695) (single 696 b696)) (join 697 1 1 (single 697 b697) (single 698 b698))) (join 699 2 2 (join 699 1 1 (single 699 b699) (single 700 b700)) (join 701 1 1 (single 701 b701) (single 702 b702)))

private theorem span703_8 : Span 703 8 :=
  join 703 4 4 (join 703 2 2 (join 703 1 1 (single 703 b703) (single 704 b704)) (join 705 1 1 (single 705 b705) (single 706 b706))) (join 707 2 2 (join 707 1 1 (single 707 b707) (single 708 b708)) (join 709 1 1 (single 709 b709) (single 710 b710)))

private theorem span695_16 : Span 695 16 :=
  join 695 8 8 span695_8 span703_8

private theorem span680_31 : Span 680 31 :=
  join 680 15 16 span680_15 span695_16

private theorem span718_8 : Span 718 8 :=
  join 718 4 4 (join 718 2 2 (join 718 1 1 (single 718 b718) (single 719 b719)) (join 720 1 1 (single 720 b720) (single 721 b721))) (join 722 2 2 (join 722 1 1 (single 722 b722) (single 723 b723)) (join 724 1 1 (single 724 b724) (single 725 b725)))

private theorem span711_15 : Span 711 15 :=
  join 711 7 8 (join 711 3 4 (join 711 1 2 (single 711 b711) (join 712 1 1 (single 712 b712) (single 713 b713))) (join 714 2 2 (join 714 1 1 (single 714 b714) (single 715 b715)) (join 716 1 1 (single 716 b716) (single 717 b717)))) span718_8

private theorem span726_8 : Span 726 8 :=
  join 726 4 4 (join 726 2 2 (join 726 1 1 (single 726 b726) (single 727 b727)) (join 728 1 1 (single 728 b728) (single 729 b729))) (join 730 2 2 (join 730 1 1 (single 730 b730) (single 731 b731)) (join 732 1 1 (single 732 b732) (single 733 b733)))

private theorem span734_8 : Span 734 8 :=
  join 734 4 4 (join 734 2 2 (join 734 1 1 (single 734 b734) (single 735 b735)) (join 736 1 1 (single 736 b736) (single 737 b737))) (join 738 2 2 (join 738 1 1 (single 738 b738) (single 739 b739)) (join 740 1 1 (single 740 b740) (single 741 b741)))

private theorem span726_16 : Span 726 16 :=
  join 726 8 8 span726_8 span734_8

private theorem span711_31 : Span 711 31 :=
  join 711 15 16 span711_15 span726_16

private theorem span680_62 : Span 680 62 :=
  join 680 31 31 span680_31 span711_31

private theorem span618_124 : Span 618 124 :=
  join 618 62 62 span618_62 span680_62

private theorem span495_247 : Span 495 247 :=
  join 495 123 124 span495_123 span618_124

private theorem span749_8 : Span 749 8 :=
  join 749 4 4 (join 749 2 2 (join 749 1 1 (single 749 b749) (single 750 b750)) (join 751 1 1 (single 751 b751) (single 752 b752))) (join 753 2 2 (join 753 1 1 (single 753 b753) (single 754 b754)) (join 755 1 1 (single 755 b755) (single 756 b756)))

private theorem span742_15 : Span 742 15 :=
  join 742 7 8 (join 742 3 4 (join 742 1 2 (single 742 b742) (join 743 1 1 (single 743 b743) (single 744 b744))) (join 745 2 2 (join 745 1 1 (single 745 b745) (single 746 b746)) (join 747 1 1 (single 747 b747) (single 748 b748)))) span749_8

private theorem span757_8 : Span 757 8 :=
  join 757 4 4 (join 757 2 2 (join 757 1 1 (single 757 b757) (single 758 b758)) (join 759 1 1 (single 759 b759) (single 760 b760))) (join 761 2 2 (join 761 1 1 (single 761 b761) (single 762 b762)) (join 763 1 1 (single 763 b763) (single 764 b764)))

private theorem span765_8 : Span 765 8 :=
  join 765 4 4 (join 765 2 2 (join 765 1 1 (single 765 b765) (single 766 b766)) (join 767 1 1 (single 767 b767) (single 768 b768))) (join 769 2 2 (join 769 1 1 (single 769 b769) (single 770 b770)) (join 771 1 1 (single 771 b771) (single 772 b772)))

private theorem span757_16 : Span 757 16 :=
  join 757 8 8 span757_8 span765_8

private theorem span742_31 : Span 742 31 :=
  join 742 15 16 span742_15 span757_16

private theorem span780_8 : Span 780 8 :=
  join 780 4 4 (join 780 2 2 (join 780 1 1 (single 780 b780) (single 781 b781)) (join 782 1 1 (single 782 b782) (single 783 b783))) (join 784 2 2 (join 784 1 1 (single 784 b784) (single 785 b785)) (join 786 1 1 (single 786 b786) (single 787 b787)))

private theorem span773_15 : Span 773 15 :=
  join 773 7 8 (join 773 3 4 (join 773 1 2 (single 773 b773) (join 774 1 1 (single 774 b774) (single 775 b775))) (join 776 2 2 (join 776 1 1 (single 776 b776) (single 777 b777)) (join 778 1 1 (single 778 b778) (single 779 b779)))) span780_8

private theorem span788_8 : Span 788 8 :=
  join 788 4 4 (join 788 2 2 (join 788 1 1 (single 788 b788) (single 789 b789)) (join 790 1 1 (single 790 b790) (single 791 b791))) (join 792 2 2 (join 792 1 1 (single 792 b792) (single 793 b793)) (join 794 1 1 (single 794 b794) (single 795 b795)))

private theorem span796_8 : Span 796 8 :=
  join 796 4 4 (join 796 2 2 (join 796 1 1 (single 796 b796) (single 797 b797)) (join 798 1 1 (single 798 b798) (single 799 b799))) (join 800 2 2 (join 800 1 1 (single 800 b800) (single 801 b801)) (join 802 1 1 (single 802 b802) (single 803 b803)))

private theorem span788_16 : Span 788 16 :=
  join 788 8 8 span788_8 span796_8

private theorem span773_31 : Span 773 31 :=
  join 773 15 16 span773_15 span788_16

private theorem span742_62 : Span 742 62 :=
  join 742 31 31 span742_31 span773_31

private theorem span811_8 : Span 811 8 :=
  join 811 4 4 (join 811 2 2 (join 811 1 1 (single 811 b811) (single 812 b812)) (join 813 1 1 (single 813 b813) (single 814 b814))) (join 815 2 2 (join 815 1 1 (single 815 b815) (single 816 b816)) (join 817 1 1 (single 817 b817) (single 818 b818)))

private theorem span804_15 : Span 804 15 :=
  join 804 7 8 (join 804 3 4 (join 804 1 2 (single 804 b804) (join 805 1 1 (single 805 b805) (single 806 b806))) (join 807 2 2 (join 807 1 1 (single 807 b807) (single 808 b808)) (join 809 1 1 (single 809 b809) (single 810 b810)))) span811_8

private theorem span819_8 : Span 819 8 :=
  join 819 4 4 (join 819 2 2 (join 819 1 1 (single 819 b819) (single 820 b820)) (join 821 1 1 (single 821 b821) (single 822 b822))) (join 823 2 2 (join 823 1 1 (single 823 b823) (single 824 b824)) (join 825 1 1 (single 825 b825) (single 826 b826)))

private theorem span827_8 : Span 827 8 :=
  join 827 4 4 (join 827 2 2 (join 827 1 1 (single 827 b827) (single 828 b828)) (join 829 1 1 (single 829 b829) (single 830 b830))) (join 831 2 2 (join 831 1 1 (single 831 b831) (single 832 b832)) (join 833 1 1 (single 833 b833) (single 834 b834)))

private theorem span819_16 : Span 819 16 :=
  join 819 8 8 span819_8 span827_8

private theorem span804_31 : Span 804 31 :=
  join 804 15 16 span804_15 span819_16

private theorem span842_8 : Span 842 8 :=
  join 842 4 4 (join 842 2 2 (join 842 1 1 (single 842 b842) (single 843 b843)) (join 844 1 1 (single 844 b844) (single 845 b845))) (join 846 2 2 (join 846 1 1 (single 846 b846) (single 847 b847)) (join 848 1 1 (single 848 b848) (single 849 b849)))

private theorem span835_15 : Span 835 15 :=
  join 835 7 8 (join 835 3 4 (join 835 1 2 (single 835 b835) (join 836 1 1 (single 836 b836) (single 837 b837))) (join 838 2 2 (join 838 1 1 (single 838 b838) (single 839 b839)) (join 840 1 1 (single 840 b840) (single 841 b841)))) span842_8

private theorem span850_8 : Span 850 8 :=
  join 850 4 4 (join 850 2 2 (join 850 1 1 (single 850 b850) (single 851 b851)) (join 852 1 1 (single 852 b852) (single 853 b853))) (join 854 2 2 (join 854 1 1 (single 854 b854) (single 855 b855)) (join 856 1 1 (single 856 b856) (single 857 b857)))

private theorem span858_8 : Span 858 8 :=
  join 858 4 4 (join 858 2 2 (join 858 1 1 (single 858 b858) (single 859 b859)) (join 860 1 1 (single 860 b860) (single 861 b861))) (join 862 2 2 (join 862 1 1 (single 862 b862) (single 863 b863)) (join 864 1 1 (single 864 b864) (single 865 b865)))

private theorem span850_16 : Span 850 16 :=
  join 850 8 8 span850_8 span858_8

private theorem span835_31 : Span 835 31 :=
  join 835 15 16 span835_15 span850_16

private theorem span804_62 : Span 804 62 :=
  join 804 31 31 span804_31 span835_31

private theorem span742_124 : Span 742 124 :=
  join 742 62 62 span742_62 span804_62

private theorem span873_8 : Span 873 8 :=
  join 873 4 4 (join 873 2 2 (join 873 1 1 (single 873 b873) (single 874 b874)) (join 875 1 1 (single 875 b875) (single 876 b876))) (join 877 2 2 (join 877 1 1 (single 877 b877) (single 878 b878)) (join 879 1 1 (single 879 b879) (single 880 b880)))

private theorem span866_15 : Span 866 15 :=
  join 866 7 8 (join 866 3 4 (join 866 1 2 (single 866 b866) (join 867 1 1 (single 867 b867) (single 868 b868))) (join 869 2 2 (join 869 1 1 (single 869 b869) (single 870 b870)) (join 871 1 1 (single 871 b871) (single 872 b872)))) span873_8

private theorem span881_8 : Span 881 8 :=
  join 881 4 4 (join 881 2 2 (join 881 1 1 (single 881 b881) (single 882 b882)) (join 883 1 1 (single 883 b883) (single 884 b884))) (join 885 2 2 (join 885 1 1 (single 885 b885) (single 886 b886)) (join 887 1 1 (single 887 b887) (single 888 b888)))

private theorem span889_8 : Span 889 8 :=
  join 889 4 4 (join 889 2 2 (join 889 1 1 (single 889 b889) (single 890 b890)) (join 891 1 1 (single 891 b891) (single 892 b892))) (join 893 2 2 (join 893 1 1 (single 893 b893) (single 894 b894)) (join 895 1 1 (single 895 b895) (single 896 b896)))

private theorem span881_16 : Span 881 16 :=
  join 881 8 8 span881_8 span889_8

private theorem span866_31 : Span 866 31 :=
  join 866 15 16 span866_15 span881_16

private theorem span904_8 : Span 904 8 :=
  join 904 4 4 (join 904 2 2 (join 904 1 1 (single 904 b904) (single 905 b905)) (join 906 1 1 (single 906 b906) (single 907 b907))) (join 908 2 2 (join 908 1 1 (single 908 b908) (single 909 b909)) (join 910 1 1 (single 910 b910) (single 911 b911)))

private theorem span897_15 : Span 897 15 :=
  join 897 7 8 (join 897 3 4 (join 897 1 2 (single 897 b897) (join 898 1 1 (single 898 b898) (single 899 b899))) (join 900 2 2 (join 900 1 1 (single 900 b900) (single 901 b901)) (join 902 1 1 (single 902 b902) (single 903 b903)))) span904_8

private theorem span912_8 : Span 912 8 :=
  join 912 4 4 (join 912 2 2 (join 912 1 1 (single 912 b912) (single 913 b913)) (join 914 1 1 (single 914 b914) (single 915 b915))) (join 916 2 2 (join 916 1 1 (single 916 b916) (single 917 b917)) (join 918 1 1 (single 918 b918) (single 919 b919)))

private theorem span920_8 : Span 920 8 :=
  join 920 4 4 (join 920 2 2 (join 920 1 1 (single 920 b920) (single 921 b921)) (join 922 1 1 (single 922 b922) (single 923 b923))) (join 924 2 2 (join 924 1 1 (single 924 b924) (single 925 b925)) (join 926 1 1 (single 926 b926) (single 927 b927)))

private theorem span912_16 : Span 912 16 :=
  join 912 8 8 span912_8 span920_8

private theorem span897_31 : Span 897 31 :=
  join 897 15 16 span897_15 span912_16

private theorem span866_62 : Span 866 62 :=
  join 866 31 31 span866_31 span897_31

private theorem span935_8 : Span 935 8 :=
  join 935 4 4 (join 935 2 2 (join 935 1 1 (single 935 b935) (single 936 b936)) (join 937 1 1 (single 937 b937) (single 938 b938))) (join 939 2 2 (join 939 1 1 (single 939 b939) (single 940 b940)) (join 941 1 1 (single 941 b941) (single 942 b942)))

private theorem span928_15 : Span 928 15 :=
  join 928 7 8 (join 928 3 4 (join 928 1 2 (single 928 b928) (join 929 1 1 (single 929 b929) (single 930 b930))) (join 931 2 2 (join 931 1 1 (single 931 b931) (single 932 b932)) (join 933 1 1 (single 933 b933) (single 934 b934)))) span935_8

private theorem span943_8 : Span 943 8 :=
  join 943 4 4 (join 943 2 2 (join 943 1 1 (single 943 b943) (single 944 b944)) (join 945 1 1 (single 945 b945) (single 946 b946))) (join 947 2 2 (join 947 1 1 (single 947 b947) (single 948 b948)) (join 949 1 1 (single 949 b949) (single 950 b950)))

private theorem span951_8 : Span 951 8 :=
  join 951 4 4 (join 951 2 2 (join 951 1 1 (single 951 b951) (single 952 b952)) (join 953 1 1 (single 953 b953) (single 954 b954))) (join 955 2 2 (join 955 1 1 (single 955 b955) (single 956 b956)) (join 957 1 1 (single 957 b957) (single 958 b958)))

private theorem span943_16 : Span 943 16 :=
  join 943 8 8 span943_8 span951_8

private theorem span928_31 : Span 928 31 :=
  join 928 15 16 span928_15 span943_16

private theorem span966_8 : Span 966 8 :=
  join 966 4 4 (join 966 2 2 (join 966 1 1 (single 966 b966) (single 967 b967)) (join 968 1 1 (single 968 b968) (single 969 b969))) (join 970 2 2 (join 970 1 1 (single 970 b970) (single 971 b971)) (join 972 1 1 (single 972 b972) (single 973 b973)))

private theorem span959_15 : Span 959 15 :=
  join 959 7 8 (join 959 3 4 (join 959 1 2 (single 959 b959) (join 960 1 1 (single 960 b960) (single 961 b961))) (join 962 2 2 (join 962 1 1 (single 962 b962) (single 963 b963)) (join 964 1 1 (single 964 b964) (single 965 b965)))) span966_8

private theorem span974_8 : Span 974 8 :=
  join 974 4 4 (join 974 2 2 (join 974 1 1 (single 974 b974) (single 975 b975)) (join 976 1 1 (single 976 b976) (single 977 b977))) (join 978 2 2 (join 978 1 1 (single 978 b978) (single 979 b979)) (join 980 1 1 (single 980 b980) (single 981 b981)))

private theorem span982_8 : Span 982 8 :=
  join 982 4 4 (join 982 2 2 (join 982 1 1 (single 982 b982) (single 983 b983)) (join 984 1 1 (single 984 b984) (single 985 b985))) (join 986 2 2 (join 986 1 1 (single 986 b986) (single 987 b987)) (join 988 1 1 (single 988 b988) (single 989 b989)))

private theorem span974_16 : Span 974 16 :=
  join 974 8 8 span974_8 span982_8

private theorem span959_31 : Span 959 31 :=
  join 959 15 16 span959_15 span974_16

private theorem span928_62 : Span 928 62 :=
  join 928 31 31 span928_31 span959_31

private theorem span866_124 : Span 866 124 :=
  join 866 62 62 span866_62 span928_62

private theorem span742_248 : Span 742 248 :=
  join 742 124 124 span742_124 span866_124

private theorem span495_495 : Span 495 495 :=
  join 495 247 248 span495_247 span742_248

private theorem span0_990 : Span 0 990 :=
  join 0 495 495 span0_495 span495_495

private theorem allBands : Span 0 990 := span0_990

end PandigitalBand

theorem OMA.solution : OMA.R_oeis_a284670_R1_H2_R2.H1 :=
  PandigitalBand.conclude PandigitalBand.allBands
