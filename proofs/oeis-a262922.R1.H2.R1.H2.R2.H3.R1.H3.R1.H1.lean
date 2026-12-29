import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H3_R1

/-!
# A262922. Excluding a short excursion from the least flat value

Credit: @mjkang-estrella

Ctibor O. Zizka, https://oeis.org/A262922 .
This follows @Takagi-Masao's affine lane theory and uses the excursion sums
and reduced reset identity proved in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R2.lean .
The boundary case is posed in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R2.H3.R1.H3.R1.lean .

Put d = n - R, where n is the length of the excursion. The scaled
intercept identity says the initial value equals the sum over additions
of (d-i) times the product P of earlier divisors. A division at d forces
this budget to run out by d+2. Thus there are at least two final divisions.
The last gcd divides the scaling factor K left over after reduction at
the reset. If K were two, the penultimate gcd would divide both the
reset modulus and that modulus minus two, impossible since the last
gcd makes the reset modulus odd. Three works similarly with a third
division. These bounds, the minimum flat value and simple parity tests
rule out the remaining prefixes of length at most six.
-/

namespace ShortReset

variable {g : ℕ → ℕ} {n R C L K : ℕ}

def P (g : ℕ → ℕ) (n : ℕ) := ∏ i ∈ Finset.range n, g i
def W (g : ℕ → ℕ) (n : ℕ) := if g n = 1 then P g n else 0
def B (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, W g i
def E (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, i * W g i

lemma ps (g : ℕ → ℕ) (i : ℕ) : P g (i+1) = P g i * g i :=
  Finset.prod_range_succ g i
lemma bs (g : ℕ → ℕ) (i : ℕ) : B g (i+1) = B g i + W g i :=
  Finset.sum_range_succ (W g) i
lemma es (g : ℕ → ℕ) (i : ℕ) : E g (i+1) = E g i + i * W g i :=
  Finset.sum_range_succ (fun j => j * W g j) i

lemma monoP (h : ∀ i, 0 < g i) : Monotone (P g) :=
  monotone_nat_of_le_succ fun i => by rw [ps]; exact Nat.le_mul_of_pos_right _ (h i)

lemma dvdP (_h : ∀ i, 0 < g i) {i j : ℕ} (hij : i ≤ j) : P g i ∣ P g j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [ps]; exact dvd_mul_of_dvd_left ih _

lemma op (h : ∀ i, 0 < g i) (i : ℕ) :
    (g i = 1 ∧ W g i = P g i ∧ P g (i+1) = P g i) ∨
    (2 ≤ g i ∧ W g i = 0 ∧ 2 * P g i ≤ P g (i+1)) := by
  rw [ps]
  by_cases t : g i = 1
  · exact Or.inl ⟨t,if_pos t,by rw [t,mul_one]⟩
  have b : 2 ≤ g i := by have := h i; omega
  exact Or.inr ⟨b,if_neg t,by rw [mul_comm]; exact Nat.mul_le_mul_left _ b⟩

lemma tail (h : ∀ i, 0 < g i) {s d : ℕ} (hs : s ≤ n)
    (hd : d < s) (eq : C + E g n = d * B g n)
    (low : d * B g s < C + E g s + (s-d) * P g s) :
    C + E g s = d * B g s ∧ B g n = B g s ∧ ∀ i, s ≤ i → i < n → 2 ≤ g i := by
  have m (i : ℕ) (hi : s ≤ i) :
      E g s + s * (B g i - B g s) ≤ E g i ∧ B g s ≤ B g i ∧
      (B g i = B g s ∨ B g s + P g s ≤ B g i) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [es,bs,show B g i + W g i - B g s = B g i - B g s + W g i by omega,mul_add]
      have := Nat.mul_le_mul_right (W g i) hi
      have := monoP h hi
      rcases op h i with a|a <;> omega
  have hB : B g n = B g s := by
    have a := m n hs
    rcases a.2.2 with b|b
    · exact b
    have z := Nat.mul_le_mul_left (s-d) (show P g s ≤ B g n - B g s by omega)
    have c : s * (B g n - B g s) = d * (B g n - B g s) + (s-d)*(B g n - B g s) := by
      rw [← add_mul, Nat.add_sub_of_le hd.le]
    have b' : d * B g n = d * B g s + d * (B g n - B g s) := by
      rw [← mul_add,Nat.add_sub_of_le a.2.1]
    omega
  have q (i : ℕ) (hi : s ≤ i) (hn : i < n) : 2 ≤ g i := by
    have b := (m i hi).2.1
    have bm : Monotone (B g) := monotone_nat_of_le_succ fun j => by rw [bs]; omega
    have t := bm (show i+1 ≤ n by omega)
    rw [bs] at t
    have p := monoP h (Nat.zero_le i)
    rw [show P g 0 = 1 by simp [P]] at p
    rcases op h i with a|a <;> omega
  refine ⟨?_,hB,q⟩
  have w (i : ℕ) (hi : s ≤ i) (hn : i ≤ n) : E g i = E g s := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [es,ih (by omega),show W g i = 0 from if_neg (by have := q i hi hn; omega)]
      simp
  rwa [← hB,← w n hs le_rfl]


lemma last (h : ∀ i, 0 < g i) (hn : 2 ≤ n)
    (r : ∀ i, g i ∣ L + i) {m : ℕ} (hm : m ∣ L+n)
    (q : P g n = m*K) (t : 2 ≤ g (n-1)) (t' : 2 ≤ g (n-2)) :
    3 ≤ K ∧ (K = 3 → ¬ 3 ∣ P g (n-1) ∧ (3 ≤ n → g (n-3) = 1)) := by
  let a := g (n-1)
  have ra : a ∣ L+n-1 := by rw [show L+n-1=L+(n-1) by omega]; exact r _
  have ca : a.Coprime (L+n) := by
    have := Nat.dvd_sub (Nat.gcd_dvd_right a (L+n))
      ((Nat.gcd_dvd_left a (L+n)).trans ra)
    rw [show L+n-(L+n-1)=1 by omega] at this
    exact Nat.eq_one_of_dvd_one this
  have e : P g (n-1) * a = m*K := by
    unfold a
    rw [← ps,Nat.sub_add_cancel (by omega : 1 ≤ n),q]
  have dv : a ∣ K := (ca.of_dvd_right hm).dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _)
  have pos : 0 < K := by
    have b := monoP h (Nat.zero_le n)
    rw [q, show P g 0 = 1 by simp [P]] at b
    by_contra! f
    rw [show K = 0 by omega,mul_zero] at b
    omega
  change 2 ≤ a at t
  have ak := Nat.le_of_dvd pos dv
  have f (v : K ≤ 3) : a = K := by
    by_contra z
    have : a = 2 := by omega
    rw [this] at dv
    omega
  have b (v : K ≤ 3) : K.Coprime (L+n) ∧ P g (n-1) = m := by
    rw [f v] at ca e
    exact ⟨ca,Nat.eq_of_mul_eq_mul_right pos e⟩
  have small (v : K ≤ 3) (u : K ≤ n) : g (n-K) = 1 := by
    obtain ⟨cp,hp⟩ := b v
    have dg : g (n-K) ∣ P g (n-1) :=
      dvd_trans (show g (n-K) ∣ P g (n-K+1) by rw [ps]; exact dvd_mul_left _ _)
        (dvdP h (by omega))
    rw [hp] at dg
    have d := dg.trans hm
    have e' := Nat.dvd_sub d (r (n-K))
    rw [show L+n-(L+(n-K))=K by omega] at e'
    have dvd := Nat.dvd_gcd e' d
    rw [cp.gcd_eq_one] at dvd
    exact Nat.eq_one_of_dvd_one dvd
  constructor
  · by_contra! v
    have z := small (by omega) (by omega)
    rw [show K=2 by omega] at z
    omega
  · intro vk
    obtain ⟨cp,hp⟩ := b (by omega)
    constructor
    · intro d
      rw [hp] at d
      rw [vk] at cp
      have : 3 ∣ 1 := by rw [← cp.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) (d.trans hm)
      omega
    · intro hn'
      simpa [vk] using small (by omega) (by omega : K ≤ n)


structure Data (g : ℕ → ℕ) (R L : ℕ) (A : ℕ → ℕ) : Prop where
  gcd : ∀ j, g j = (A j).gcd (L+j)
  add : ∀ j, g j = 1 → A (j+1) = A j + (L+j) + R
  div : ∀ j, 2 ≤ g j → A j = A (j+1) * g j

variable {A : ℕ → ℕ}

lemma oddA (q : Data g R L A) (j : ℕ) (h : g j = 1) (m : (L+j)%2=0) :
    A j % 2 = 1 := by
  by_contra bad
  have d := Nat.dvd_gcd (show 2 ∣ A j by omega) (show 2 ∣ L+j by omega)
  rw [← q.gcd j,h] at d
  omega

lemma four (q : Data g R L A) (z : g 0 = 1) : ¬(g 1 = 1 ∧ g 2 = 1 ∧ g 3 = 1) := by
  rintro ⟨a,b,c⟩
  have h0 := q.add 0 z
  have h1 := q.add 1 a
  have h2 := q.add 2 b
  norm_num at h0 h1 h2
  by_cases k : L % 2 = 0
  · have := oddA q 0 z (by omega)
    have := oddA q 2 b (by omega)
    omega
  · have := oddA q 1 a (by omega)
    have := oddA q 3 c (by omega)
    omega

lemma ada (q : Data g R L A) (z : g 0 = 1)
    (a : 2 ≤ g 1) (b : g 2 = 1) (c : g 3 = 1) (d : 2 ≤ g 4) (e : g 5 = 1)
    (low : 2 ≤ A 0) (eq : A 0 + g 1 * g 4 = 4 + 3 * g 1) :
    g 4 = 2 ∧ (R = 4 → g 1 ≤ 7) := by
  have h0 := q.add 0 z
  have h1 := q.div 1 a
  have h2 := q.add 2 b
  have h3 := q.add 3 c
  have h4 := q.div 4 d
  norm_num at h0 h1 h2 h3 h4
  have d1 := Nat.gcd_dvd_right (A 1) (L+1)
  have d4 := Nat.gcd_dvd_right (A 4) (L+4)
  rw [← q.gcd 1] at d1
  rw [← q.gcd 4] at d4
  have t : g 4 ≤ 4 := by
    by_contra! v
    have := Nat.mul_le_mul_left (g 1) (show 5 ≤ g 4 by omega)
    omega
  have even : L%2=0 := by
    by_contra v
    have j := oddA q 3 c (by omega)
    have k := oddA q 5 e (by omega)
    have u : g 4 = 3 := by
      by_contra r
      have := (show 2 ∣ g 4 by omega).trans d4
      omega
    rw [u] at eq h4
    have m : A 1 % 2 = 1 := by omega
    have n : A 2 % 2 = 1 := by
      by_contra y
      have := dvd_mul_of_dvd_left (show 2 ∣ A 2 by omega) (g 1)
      omega
    omega
  have y := oddA q 2 b (by omega)
  have i := oddA q 0 z (by omega)
  have h := Nat.dvd_gcd (show 2 ∣ A 4 by omega) (show 2 ∣ L+4 by omega)
  rw [← q.gcd 4] at h
  have v : g 4 = 2 := by
    by_contra w
    rw [show g 4 = 4 by omega] at eq
    omega
  rw [v] at eq
  refine ⟨v,fun hr => ?_⟩
  have l := Nat.gcd_dvd_left (A 1) (L+1)
  rw [← q.gcd 1,show A 1 = (L+1)+g 1+7 by omega] at l
  exact Nat.le_of_dvd (by omega : 0 < 7) ((Nat.dvd_add_right (dvd_add d1 (dvd_refl _))).mp l)


lemma fin (_h : ∀ i, 0 < g i) (z : g 0 = 1) :
    P g 1 = 1 ∧ B g 1 = 1 ∧ E g 1 = 0 ∧ P g 2 = g 1 := by
  have p : P g 1 = 1 := by simp [P,z]
  have t : P g 2 = g 1 := by rw [ps g 1,p,one_mul]
  exact ⟨p,by simp [B,W,z,P],by simp [E],t⟩

lemma split4 (g : ℕ → ℕ) (d : 2 ≤ g 4) :
    (g 4 = 2 ∧ P g 5 = 2 * P g 4) ∨ (g 4 = 3 ∧ P g 5 = 3 * P g 4) ∨
    (g 4 = 4 ∧ P g 5 = 4 * P g 4) ∨ (5 ≤ g 4 ∧ 5 * P g 4 ≤ P g 5) := by
  rw [ps g 4,mul_comm (P g 4)]
  by_cases a : g 4 = 2
  · exact .inl ⟨a,by rw [a]⟩
  by_cases b : g 4 = 3
  · exact .inr (.inl ⟨b,by rw [b]⟩)
  by_cases c : g 4 = 4
  · exact .inr (.inr (.inl ⟨c,by rw [c]⟩))
  exact .inr (.inr (.inr ⟨by omega,Nat.mul_le_mul_right _ (by omega)⟩))

lemma counts {Z S : ℕ} (c : C ≤ Z) (k : 3 ≤ K) (s : S = Z*K) :
    3*C ≤ S ∧ (K = 3 ∧ 3 ∣ S ∨ 4*C ≤ S) ∧
    (3 ∣ S ∨ 4 ∣ S ∨ 5 ∣ S ∨ (6*C ≤ S ∧ (6 ∣ S ∨ 7 ∣ S ∨ 8 ∣ S ∨ 9*C ≤ S))) := by
  have lo := Nat.mul_le_mul c k
  have dv : K ∣ S := s ▸ dvd_mul_left _ _
  refine ⟨by omega,?_,?_⟩
  · by_cases h : K=3
    · exact .inl ⟨h,h ▸ dv⟩
    · have := Nat.mul_le_mul c (show 4 ≤ K by omega)
      omega
  · by_cases h : 9 ≤ K
    · have := Nat.mul_le_mul c h
      omega
    · by_cases u : 6 ≤ K
      · have := Nat.mul_le_mul c u
        interval_cases K <;> omega
      · interval_cases K <;> omega


set_option maxHeartbeats 10000000 in
lemma bound (q : Data g R L A) (h : ∀ i, 0 < g i) (z : g 0 = 1)
    (c : 2 ≤ A 0) {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ 4) (j : 2 ≤ g d) :
    d * B g (d+2) < A 0 + E g (d+2) + (d+2-d)*P g (d+2) := by
  have a := four q z
  obtain ⟨r,s,t,u⟩ := fin h z
  have h1 := op h 1
  have h2 := op h 2
  have h3 := op h 3
  have h4 := op h 4
  have h5 := op h 5
  norm_num only [Nat.reduceAdd] at h1 h2 h3 h4 h5
  interval_cases d <;> norm_num only [Nat.reduceAdd, Nat.reduceSub] <;>
    simp only [bs g 5,bs g 4,bs g 3,bs g 2,bs g 1,es g 5,es g 4,es g 3,es g 2,es g 1] <;>
    omega

set_option maxHeartbeats 10000000 in
lemma done (q : Data g R L A) (h : ∀ i, 0 < g i) (z : g 0 = 1)
    (c : 2 ≤ A 0) {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ 4) (j : 2 ≤ g d)
    (eq : A 0 + E g (d+2) = d * B g (d+2))
    {Z : ℕ} (cz : A 0 ≤ Z) (hk : 3 ≤ K) (s : B g (d+2) = Z*K)
    (kk : K = 3 → R = 4 ∧ ¬ 3 ∣ P g (d+1)) : False := by
  have a := four q z
  obtain ⟨r,s1,t,u⟩ := fin h z
  obtain ⟨b0,b1,b2⟩ := counts cz hk s
  have h1 := op h 1
  have h2 := op h 2
  have h3 := op h 3
  have h4 := op h 4
  have h5 := op h 5
  norm_num only [Nat.reduceAdd] at h1 h2 h3 h4 h5
  have v : d = 4 := by
    by_contra x
    have : d ≤ 3 := by omega
    clear b2 kk
    interval_cases d <;> norm_num only [Nat.reduceAdd] at eq b0 b1 <;>
      simp only [bs g 4,bs g 3,bs g 2,bs g 1,es g 4,es g 3,es g 2,es g 1] at eq b0 b1 <;> omega
  subst d
  norm_num only [Nat.reduceAdd] at eq b0 b1 b2 kk
  simp only [bs g 5,bs g 4,bs g 3,bs g 2,bs g 1,es g 5,es g 4,es g 3,es g 2,es g 1] at eq b0 b1 b2
  have j' := split4 g j
  by_cases pattern : 2 ≤ g 1 ∧ g 2 = 1 ∧ g 3 = 1 ∧ g 5 = 1
  · obtain ⟨p1,p2,p3,p5⟩ := pattern
    clear b2 j'
    have e : A 0 + g 1 * g 4 = 4 + 3 * g 1 := by
      have w : g 1 * g 4 = P g 5 := by rw [ps g 4,show P g 4 = g 1 by omega]
      omega
    have := ada q z p1 p2 p3 j p5 c e
    rw [ps g 4,this.1] at h4 h5
    omega
  · let total := B g 1 + W g 1 + W g 2 + W g 3 + W g 4 + W g 5
    have options :
        (total = 9 ∧ A 0 = 3 ∧ P g 5 = 6) ∨
        (total = 10 ∧ A 0 = 3) ∨ (total = 14 ∧ A 0 = 3) ∨ (total = 17 ∧ A 0 = 2) := by
      clear b1 b2 kk
      unfold total
      have a1 : g 1 = 1 ∧ g 5 = 1 ∧ (g 2 = 1 ∨ g 3 = 1) := by
        clear j'
        omega
      obtain ⟨a1,a5,a23⟩ := a1
      have w4 : W g 4 = 0 := by clear j'; omega
      have w1 : W g 1 = 1 := by clear j'; omega
      have w5 : W g 5 = P g 5 := by clear j'; omega
      rw [w1,w4,w5] at eq b0 ⊢
      clear h1 h4 h5
      rcases a23 with a2|a3
      · left
        omega
      · right
        have t2 : g 2 ≠ 1 := by omega
        have opts : P g 5 = 6 ∨ P g 5 = 8 ∨ P g 5 = 10 := by omega
        rcases opts with v|v|v
        · left; omega
        · right; left; omega
        · right; right; omega
    change (K = 3 ∧ 3 ∣ total ∨ 4 * A 0 ≤ total) at b1
    change (3 ∣ total ∨ 4 ∣ total ∨ 5 ∣ total ∨ (6*A 0 ≤ total ∧
      (6 ∣ total ∨ 7 ∣ total ∨ 8 ∣ total ∨ 9*A 0 ≤ total))) at b2
    clear h1 h2 h3 h4 h5 j' a pattern eq b0
    rcases options with p|p|p|p <;> omega

lemma short (q : Data g R L A) (h : ∀ i, 0 < g i) (z : g 0 = 1)
    (c : 2 ≤ A 0) (r : 4 ≤ R) (lo : R < n) (hi : n ≤ R+4) (j : 2 ≤ g (n-R))
    (eq : A 0 + R * B g n + E g n = n * B g n)
    {Z m : ℕ} (cz : A 0 ≤ Z) (hm : m ∣ L+n)
    (q1 : P g n = m*K) (s : B g n = Z*K) : False := by
  let d := n-R
  have dl : 1 ≤ d := by unfold d; omega
  have du : d ≤ 4 := by unfold d; omega
  have nd : n = R+d := by unfold d; omega
  have eq' : A 0 + E g n = d * B g n := by
    conv_rhs at eq => lhs; rw [nd]
    rw [add_mul] at eq
    omega
  obtain ⟨e,v,w⟩ := tail h (show d+2 ≤ n by omega) (by omega) eq' (bound q h z c dl du j)
  have m' (i : ℕ) : g i ∣ L+i := by rw [q.gcd]; exact Nat.gcd_dvd_right _ _
  obtain ⟨k,k'⟩ := last h (by omega : 2 ≤ n) m' hm q1
    (w (n-1) (by omega) (by omega)) (w (n-2) (by omega) (by omega))
  refine done q h z c dl du j e cz k (v.symm.trans s) (fun hk => ?_)
  obtain ⟨a,b⟩ := k' hk
  refine ⟨?_,fun t => a (t.trans (dvdP h (by omega)))⟩
  by_contra bad
  have := w (n-3) (by omega) (by omega)
  have := b (by omega)
  omega

end ShortReset


open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1 A262922.ResetLag ShortReset

namespace ShortReset

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

def fixed (R u T N i : ℕ) : Prop :=
  (∃ g, 2 ≤ g ∧ ∀ k, (sequence R u (N+i+k*T)).gcd (N+i+k*T+2) = g) ∨
    (∀ k, (sequence R u (N+i+k*T)).gcd (N+i+k*T+2) = 1)

lemma gap (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x y : ℕ} (hx : (d x).val = 0)
    (hy : 0 < (d y).val) (hy' : (d (y+1)).val = 0) (hxy : x ≤ y) :
    x + R < y := by
  classical
  let Q := fun j => 0 < (d (x+j)).val ∧ (d (x+j+1)).val = 0
  have ex : ∃ j, Q j := by
    refine ⟨y-x,?_⟩
    unfold Q
    rw [Nat.add_sub_of_le hxy]
    exact ⟨hy,hy'⟩
  have eq := Nat.find_spec ex
  obtain ⟨a,b⟩ := eq
  have zz := (reset_of_pos_to_zero hu hper haff
    (lane_trichotomy hper haff hu (x+Nat.find ex)) a b).2.2
  have f : ∀ j, j < Nat.find ex → fixed R u T N (x+j) := by
    intro j hj
    rcases lane_trichotomy hper haff hu (x+j) with ⟨g,hg⟩|⟨v,w,_⟩
    · have p := Nat.gcd_pos_of_pos_right (sequence R u (N+(x+j)+0*T))
        (by omega : 0 < N+(x+j)+0*T+2)
      rw [hg 0] at p
      by_cases h : g = 1
      · exact Or.inr (h ▸ hg)
      · exact Or.inl ⟨g,by omega,hg⟩
    · exact (Nat.find_min ex hj ⟨v,w⟩).elim
  have z := excursion_length_ge hu hT hper haff hx f zz
  have y' : Q (y-x) := by
    unfold Q
    rw [Nat.add_sub_of_le hxy]
    exact ⟨hy,hy'⟩
  have := Nat.find_min' ex y'
  omega

lemma regular (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x n : ℕ} (hx : (d x).val = 0)
    (hy : 0 < (d (x+n)).val) (hy' : (d (x+n+1)).val = 0)
    (hn : n ≤ R+4) : ∀ j, j < n → fixed R u T N (x+j) := by
  intro j hj
  rcases lane_trichotomy hper haff hu (x+j) with ⟨g,hg⟩|⟨v,w,_⟩
  · have p := Nat.gcd_pos_of_pos_right (sequence R u (N+(x+j)+0*T))
      (by omega : 0 < N+(x+j)+0*T+2)
    rw [hg 0] at p
    by_cases h : g = 1
    · exact Or.inr (h ▸ hg)
    · exact Or.inl ⟨g,by omega,hg⟩
  · have := gap hu hT hper haff hx v w (by omega)
    have := gap hu hT hper haff w hy hy' (by omega)
    omega

end ShortReset


set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro R u T N d hR hu hT hper haff _ hh _ _ hex
  obtain ⟨x,y,hx,minimal,hc,xy,small,hy,hy',g0,h0,hf⟩ := hex
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le xy
  have lo : R < n := by
    have := gap hu hT hper haff hx hy hy' xy
    omega
  have hi : n ≤ R+4 := by omega
  have lanes := regular hR hu hT hper haff hx hy hy' hi
  have res := (reset_of_pos_to_zero hu hper haff
    (lane_trichotomy hper haff hu (x+n)) hy hy').2.2
  have divn := hh.1 (x+n) hy hy' res
  let L := N+x+2
  let A := fun i => sequence R u (N+(x+i))
  let g := fun i => (A i).gcd (N+(x+i)+2)
  have pos (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_right _ (by omega)
  have data : Data g R L A := by
    constructor
    · intro i
      unfold g L
      rw [show N+(x+i)+2=N+x+2+i by omega]
    · intro i a
      change (sequence R u (N+(x+i))).gcd (N+(x+i)+2) = 1 at a
      unfold A L
      rw [show N+(x+(i+1))=N+(x+i)+1 by omega, OMA.S_oeis_a262922.sequence.eq_2,if_pos a]
      omega
    · intro i a
      have dv := Nat.gcd_dvd_left (A i) (N+(x+i)+2)
      change g i ∣ A i at dv
      have t : A (i+1) = A i / g i := by
        unfold A g
        rw [show N+(x+(i+1))=N+(x+i)+1 by omega,OMA.S_oeis_a262922.sequence.eq_2,if_neg (show g i ≠ 1 by omega)]
      rw [t,Nat.div_mul_cancel dv]
  have z : g 0 = 1 := by
    by_contra bad
    have l := minimal (x+1) (by
      rcases lanes 0 (by omega) with ⟨m,m2,s⟩|s
      · exact (lane_div_step hper haff m2 s).2.trans (by simp only [add_zero,hx,Nat.zero_div])
      · exact (bad (by simpa [g,A] using s 0)).elim)
    change A 0 ≤ A 1 at l
    have w := data.div 0 (by have := pos 0; omega)
    change A 0 = A 1 * g 0 at w
    have p : 0 < A 1 := positive hu _ _
    have := Nat.mul_le_mul_left (A 1) (show 2 ≤ g 0 by have := pos 0; omega)
    omega
  have j : 2 ≤ g (n-R) := by
    have a := hf 0
    simp only [zero_mul,add_zero,show x+n-R=x+(n-R) by omega] at a
    exact h0.trans a.ge
  have cZ : A 0 ≤ A n / g n := by
    have f := minimal (x+n+1) hy'
    rw [show N+(x+n+1)=N+(x+n)+1 by omega,OMA.S_oeis_a262922.sequence.eq_2,if_neg (by omega)] at f
    exact f
  have eq : A 0 + R * B g n + E g n = n * B g n := by
    have w := (excursion_scaled hu hT hper haff hx lanes res).2.2.1
    have e : E g n = ∑ i ∈ Finset.range n, if g i = 1 then i*P g i else 0 := by
      simp [E,W,mul_ite]
    rw [e]
    exact w
  obtain ⟨K,p,s⟩ := reset_scaled_split hu hT hper haff hx lanes res hy
  have m : (N+(x+n)+2) / g n ∣ L+n := by
    rw [show L+n=N+(x+n)+2 by unfold L; omega]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  exact short data pos z hc hR lo hi j eq cZ m p s

