import FormalConjectures.ErdosProblems.«875»

/-!
# Erdős 875

临界值及证明思路参考 Howe、Huffman、Kohlmeyer 和 Kruer 的
*Sharp growth and gap exponents for admissible sequences*, Hexagon 2611.00581。

上界只需控制间距，每轮用两种步长即可。下界直接对固定基数的子集和寻找近似周期，
用短整数关系的实线性张成空间控制维数，最后在一维和二维分别计数。
-/

noncomputable def OMA.answer : Set ℝ := Set.Ici ((5 + Real.sqrt 17) / 2)

namespace Gap875
open Filter Finset
noncomputable section

def c₀ : ℝ := (5 + Real.sqrt 17) / 2
def s : ℝ := (c₀ - 1) / 2

theorem sq_s : s * (2*s-2) = s+1 := by
  unfold s c₀
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]

theorem sc : 2*s+1 = c₀ := by unfold s; ring
theorem slo : 7/4 ≤ s := by
  unfold s c₀
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17), Real.sqrt_nonneg 17]

def deficit (a : ℕ → ℕ) (B : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ i ∈ S, ((B : ℤ) - a i)

/-- 若两份子集的亏量之差被参考值整除，则亏量相等。因此和相等就能推出基数相等。 -/
def Safe (a : ℕ → ℕ) (N B : ℕ) : Prop :=
  ∀ S ⊆ range N, ∀ T ⊆ range N, (B : ℤ) ∣ deficit a B S - deficit a B T →
    deficit a B S = deficit a B T

theorem close_eq {x y b : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x < b) (hy' : y < b) (hd : b ∣ x - y) : x = y := by
  rcases hd with ⟨k,hk⟩
  rcases lt_trichotomy k 0 with h|h|h
  · nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ b by omega)]
  · simp [h] at hk; omega
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ b by omega)]

theorem upgrade {a b : ℕ → ℕ} {N B M C K R : ℕ} (ha : Safe a N B)
    (he : ∀ i < N, b i = a i) (hc : C = B + B*K*R)
    (hnew : ∀ i, N ≤ i → i < M → ((B:ℤ)*K) ∣ (C:ℤ) - b i)
    (hbound : ∀ S ⊆ range M, 0 ≤ deficit b C S ∧ deficit b C S < (C:ℤ)*K)
    (hB : 0 < B) : Safe b M C := by
  have key (S : Finset ℕ) (hS : S ⊆ range M) :
      ((B:ℤ)*K) ∣ deficit b C S - deficit a B (S ∩ range N) := by
    have hcb : (B:ℤ)*K ∣ (C:ℤ) - B := by
      refine ⟨↑R, ?_⟩
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast hc)
    unfold deficit
    rw [← sum_sdiff (show S ∩ range N ⊆ S from inter_subset_left) (f := fun i => (C:ℤ) - b i),
        add_sub_assoc, ← sum_sub_distrib]
    apply dvd_add
    · apply dvd_sum
      intro i hi
      have hi := Finset.mem_sdiff.mp hi
      simp only [Finset.mem_inter, Finset.mem_range] at hi
      exact hnew i (by have := hi.2; by_contra! h; exact this ⟨hi.1,h⟩) (mem_range.mp (hS hi.1))
    · apply dvd_sum
      intro i hi
      rw [he i (mem_range.mp (mem_inter.mp hi).2)]
      rw [sub_sub_sub_cancel_right]
      exact hcb
  intro S hS T hT hd
  have hd' := dvd_sub (key S hS) (key T hT)
  rw [sub_sub_sub_comm] at hd'
  have hBC : B ∣ C := by
    refine ⟨1+K*R, ?_⟩
    rw [mul_add, mul_one, ← mul_assoc]; exact hc
  have ht : (B:ℤ) ∣ deficit b C S - deficit b C T := dvd_trans (by exact_mod_cast hBC) hd
  have h0 := ha _ (show S ∩ range N ⊆ range N from inter_subset_right) _ (show T ∩ range N ⊆ range N from inter_subset_right)
    ((dvd_sub_right ht).mp (dvd_trans (dvd_mul_right _ _) hd'))
  rw [h0, sub_self, sub_zero] at hd'
  obtain ⟨q,hq⟩ := hd
  rw [hq] at hd'
  have hpos : (B:ℤ) ≠ 0 := by positivity
  have hK : (K:ℤ) ∣ q := by
    have hq' : (B:ℤ)*K ∣ (B:ℤ)*q := by
      have hcb : (B:ℤ)*K ∣ (C:ℤ) - B := by
        refine ⟨↑R, ?_⟩
        exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast hc)
      have := dvd_sub hd' (dvd_mul_of_dvd_left hcb q)
      rw [sub_mul, sub_sub_cancel] at this
      exact this
    exact (mul_dvd_mul_iff_left hpos).mp hq'
  apply close_eq (hbound S hS).1 (hbound T hT).1 (hbound S hS).2 (hbound T hT).2
  rw [hq]
  exact mul_dvd_mul_left _ hK

theorem parameters {N B : ℕ} (hn : 1 ≤ N) (hb : 5000000*(B:ℝ) ≤ (N:ℝ)^(s+1)) :
    ∃ r : ℕ, N ≤ r ∧
      ((B* (8*r) : ℕ) : ℝ) ≤ (N:ℝ)^c₀ ∧
      ((B* (8*r)*(1+262144*r^2) : ℕ) : ℝ) ≤ (r:ℝ)^c₀ ∧
      5000000*((B+B*(8*r)*(2*r+r*(262144*r^2)+256*r^2) : ℕ) : ℝ) ≤
        ((N+2*r+256*r^2 : ℕ) : ℝ)^(s+1) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h1 := slo
  let r := ⌈(N:ℝ)^s⌉₊
  have hr : (N:ℝ)^s ≤ r := Nat.le_ceil _
  have hnr : (N:ℝ) ≤ r := (Real.self_le_rpow_of_one_le hn' (by linarith : 1 ≤ s)).trans hr
  have hr1 := hn'.trans hnr
  have hr2 : (r:ℝ) ≤ 2*(N:ℝ)^s := by
    have := Real.one_le_rpow hn' (by linarith : 0 ≤ s)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^s)]
  have hB' : 5000000*(B:ℝ) ≤ (r:ℝ)^(2*s-2) := by
    apply hb.trans
    calc
      _ = ((N:ℝ)^s)^(2*s-2) := by rw [← Real.rpow_mul (by positivity), sq_s]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hr (by linarith)
  refine ⟨r, by exact_mod_cast hnr, ?_, ?_, ?_⟩
  · push_cast
    rw [show c₀ = (s+1)+s by linarith [sc], Real.rpow_add (by linarith : (0:ℝ)<N)]
    nlinarith [mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N:ℝ)^s)]
  · push_cast
    rw [show c₀ = (2*s-2)+(↑(3:ℕ):ℝ) by push_cast; linarith [sc],
      Real.rpow_add (by linarith : (0:ℝ)<r), Real.rpow_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB' (by positivity))
    have hrr : (r:ℝ) ≤ (r:ℝ)^3 := le_self_pow₀ hr1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_left hrr (Nat.cast_nonneg (α := ℝ) B),
      show 0 ≤ (B:ℝ)*r^3 by positivity]
  · push_cast
    have h256 : (256:ℝ)*256*64 ≤ (256:ℝ)^(s+1) := by
      have he : (256:ℝ)^(11/4:ℝ) = 256*256*64 := by
        rw [show (256:ℝ) = (4:ℝ)^(4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← he]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine le_trans ?_ (Real.rpow_le_rpow (x := 256*(r:ℝ)^2) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith))
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity),
        show (↑(2:ℕ):ℝ)*(s+1) = (2*s-2)+↑(4:ℕ) by push_cast; ring,
        Real.rpow_add (by linarith : (0:ℝ)<r), Real.rpow_natCast]
    refine le_trans ?_ (mul_le_mul h256 (mul_le_mul_of_nonneg_right hB' (by positivity))
      (by positivity) (by positivity))
    have h2 := pow_le_pow_right₀ hr1 (by decide : 2 ≤ 4)
    have h3 := pow_le_pow_right₀ hr1 (by decide : 3 ≤ 4)
    have h4 := one_le_pow₀ hr1 (n := 4)
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) B),
      show 0 ≤ (B:ℝ)*r^4 by positivity]

theorem def_bound {a : ℕ → ℕ} {P k C D : ℕ} (ha : StrictMono a)
    (he : a (P+k) = C) (ht : C ≤ a P + D) (S : Finset ℕ) (hS : S ⊆ range (P+k)) :
    0 ≤ deficit a C S ∧ deficit a C S ≤ (P:ℤ)*C + k*D := by
  have hle (i : ℕ) (hi : i ∈ range (P+k)) : 0 ≤ (C:ℤ)-a i := by
    have := ha (mem_range.mp hi)
    omega
  constructor
  · exact sum_nonneg fun i hi => hle i (hS hi)
  refine (sum_le_sum_of_subset_of_nonneg hS fun i hi _ => hle i hi).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · simpa using sum_le_sum (s := range P) (fun i _ => show (C:ℤ)-a i ≤ C by omega)
  · simpa using sum_le_sum (s := range k) (fun i _ => show (C:ℤ)-a (P+i) ≤ D by
      have := ha.monotone (show P ≤ P+i by omega)
      omega)

structure Stage (n₀ : ℕ) where
  a : ℕ → ℕ
  n : ℕ
  pos : 1 ≤ n
  start : n₀ ≤ n
  mono : StrictMono a
  safe : Safe a n (a n)
  size : 5000000*(a n:ℝ) ≤ (n:ℝ)^(s+1)
  small : ∀ i, n₀ ≤ i → i < n → ((a (i+1) - a i : ℕ) : ℝ) ≤ ((i+1 : ℕ):ℝ)^c₀

/-- 先走 r 个小步，再走 r 个大步，最后恢复小步。大步开始时下标已超过 r。 -/
def row (r j : ℕ) := j + min (j-r) r * (262144*r^2)


theorem extend {n₀ : ℕ} (x : Stage n₀) :
    ∃ y : Stage n₀, x.n < y.n ∧ ∀ i ≤ x.n, y.a i = x.a i := by
  let N := x.n
  let B := x.a N
  have hn : 1 ≤ N := x.pos
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (x.mono (show 0 < N from hn))
  obtain ⟨r,hr,hsmall,hlarge,hsize⟩ := parameters x.pos x.size
  change N ≤ r at hr
  let K := 8*r
  let g := B*K
  let P := N+2*r
  let k := 256*r^2
  let M := P+k
  let R := 2*r+r*(262144*r^2)+k
  let C := B+g*R
  let b (i : ℕ) := if i < N then x.a i else B+g*row r (i-N)
  have hpos : 0 < r := by omega
  have hg : 0 < g := Nat.mul_pos hb (by unfold K; omega)
  have he (i : ℕ) (hi : i ≤ N) : b i = x.a i := by
    rcases lt_or_eq_of_le hi with h|rfl
    · exact if_pos h
    · simp [b,row,B]
  have he' (i : ℕ) (hi : N ≤ i) : b i = B+g*row r (i-N) := if_neg (not_lt.mpr hi)
  have hM : b M = C := by
    rw [he' _ (by unfold M P; omega), show M-N = 2*r+k by unfold M P; omega]
    unfold row
    rw [min_eq_right (by omega : r ≤ 2*r+k-r)]
    unfold C R
    ring
  have hmono : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i < N
    · rw [he i hi.le, he (i+1) hi]
      exact x.mono (by omega)
    rw [he' i (by omega), he' (i+1) (by omega)]
    apply Nat.add_lt_add_left
    apply Nat.mul_lt_mul_of_pos_left _ hg
    unfold row
    exact Nat.add_lt_add_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ (by omega))
  have ht : C ≤ b P + g*k := by
    rw [he' _ (by unfold P; omega), show P-N = 2*r by unfold P; omega]
    unfold row
    rw [min_eq_right (by omega : r ≤ 2*r-r)]
    unfold C R
    exact le_of_eq (by ring)
  have hsafe : Safe b M C := by
    refine upgrade (K := K) (R := R) x.safe (fun i hi => he i hi.le) rfl ?_ ?_ hb
    · intro i hi _
      rw [he' i hi]
      refine ⟨(R:ℤ) - row r (i-N), ?_⟩
      change ((C:ℕ):ℤ) - ↑(B+g*row r (i-N)) = (B:ℤ)*↑K*_
      unfold C g
      push_cast
      ring
    · intro S hS
      obtain ⟨h0,h1⟩ := def_bound (k := k) hmono hM ht S hS
      refine ⟨h0,h1.trans_lt ?_⟩
      suffices P*C+k*(g*k) < C*K by exact_mod_cast this
      have hP : P ≤ 3*r := by unfold P; omega
      have hC : 0 < C := by unfold C; omega
      have hc : g*(k*k) ≤ C*r := by
        unfold C R k
        nlinarith only [show 0 ≤ B*r by positivity, show 0 ≤ g*r^2 by positivity,
          show 0 ≤ g*r^3 by positivity, show 0 ≤ g*r^4 by positivity]
      unfold K
      nlinarith only [hc,Nat.mul_le_mul_right C hP, Nat.mul_pos hpos hC]
  have hMN : N < M := by unfold M P; omega
  refine ⟨⟨b,M,by omega,le_trans x.start hMN.le,hmono,hM.symm ▸ hsafe,?_,?_⟩,hMN,he⟩
  · rw [hM]; exact hsize
  intro i h₀ hi
  by_cases h : i < N
  · rw [he i h.le, he (i+1) h]; exact x.small i h₀ h
  have hpower {m : ℕ} (hle : m ≤ i+1) :
      (m:ℝ)^c₀ ≤ ((i+1:ℕ):ℝ)^c₀ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by linarith [sc,slo])
  rw [he' i (by omega), he' (i+1) (by omega)]
  by_cases hu : i < N+r
  · refine le_trans ?_ (hsmall.trans (hpower (m := N) (by omega)))
    suffices B+g*row r (i+1-N) - (B+g*row r (i-N)) ≤ g by exact_mod_cast this
    rw [show row r (i+1-N) = row r (i-N)+1 by
      simp [row,show i+1-N-r = 0 by omega, show i-N-r = 0 by omega]; omega,
      mul_add, mul_one]
    omega
  refine le_trans ?_ (hlarge.trans (hpower (by omega)))
  suffices B+g*row r (i+1-N) - (B+g*row r (i-N)) ≤ g*(1+262144*r^2) by
    exact_mod_cast this
  have hl : row r (i+1-N) ≤ row r (i-N)+(1+262144*r^2) := by
    unfold row
    have := Nat.mul_le_mul_right (262144*r^2)
      (show min (i+1-N-r) r ≤ min (i-N-r) r + 1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have := Nat.mul_le_mul_left g hl
  rw [mul_add] at this
  omega


theorem seed : ∃ n₀ : ℕ, Nonempty (Stage n₀) := by
  obtain ⟨N,hN,hp⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (((tendsto_rpow_atTop (by linarith [slo] : 0 < s-1)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 15000000))).exists
  change 15000000 ≤ (N:ℝ)^(s-1) at hp
  let a (i : ℕ) := N^2+1+i
  have hm : StrictMono a := fun i j hij => Nat.add_lt_add_left hij _
  refine ⟨N,⟨⟨a,N,hN,le_rfl,hm,?_,?_,by intros; omega⟩⟩⟩
  · have hbound (S : Finset ℕ) (hS : S ⊆ range N) :
        0 ≤ deficit a (a N) S ∧ deficit a (a N) S < a N := by
      have hh := def_bound (P := 0) (k := N) (C := a N) (D := N) hm
        (by simp) (by simp [a]) S (by simpa)
      refine ⟨hh.1, hh.2.trans_lt ?_⟩
      unfold a
      push_cast
      nlinarith
    intro S hS T hT
    exact close_eq (hbound S hS).1 (hbound T hT).1 (hbound S hS).2 (hbound T hT).2
  · have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [show s+1 = (s-1) + (↑(2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_add (by linarith : (0:ℝ)<N), Real.rpow_natCast]
    unfold a
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (N:ℝ))]


def Good (a : ℕ → ℕ) := ∀ S T : Finset ℕ, ∑ i ∈ S, a i = ∑ i ∈ T, a i → S.card = T.card

theorem Stage.good {n₀ : ℕ} (x : Stage n₀) (S T : Finset ℕ)
    (hS : S ⊆ range x.n) (hT : T ⊆ range x.n)
    (he : ∑ i ∈ S, x.a i = ∑ i ∈ T, x.a i) : S.card = T.card := by
  have hh : ∑ i ∈ S, (x.a i:ℤ) = ∑ i ∈ T, (x.a i:ℤ) := by exact_mod_cast he
  have eq : deficit x.a (x.a x.n) S - deficit x.a (x.a x.n) T =
      (x.a x.n:ℤ) * ((S.card:ℤ) - T.card) := by
    simp only [deficit, sum_sub_distrib, sum_const, nsmul_eq_mul, hh]
    ring
  rw [x.safe S hS T hT (by rw [eq]; exact dvd_mul_right _ _), sub_self] at eq
  have hp : 0 < (x.a x.n:ℤ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (x.mono (show 0 < x.n from x.pos)))
  have := (mul_eq_zero.mp eq.symm).resolve_left hp.ne'
  omega

theorem build : ∃ a : ℕ → ℕ, StrictMono a ∧ Good a ∧
    ∀ᶠ i in atTop, ((a (i+1)-a i : ℕ):ℝ) ≤ ((i+1:ℕ):ℝ)^c₀ := by
  obtain ⟨n₀,⟨x⟩⟩ := seed
  choose f hf using (extend (n₀ := n₀))
  let u (m : ℕ) : Stage n₀ := f^[m] x
  have hu (m : ℕ) : u (m+1) = f (u m) := Function.iterate_succ_apply' f m x
  have hm : StrictMono (fun m => (u m).n) := strictMono_nat_of_lt_succ fun m => by
    simp only [hu]; exact (hf (u m)).1
  let a (i : ℕ) := (u i).a i
  have ha {i m : ℕ} (h : i ≤ m) : a i = (u m).a i := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m ih h =>
      rw [h,hu,(hf (u m)).2 _ (ih.trans (hm.id_le m))]
  refine ⟨a,strictMono_nat_of_lt_succ (fun i => ?_),?_,?_⟩
  · rw [ha (Nat.le_succ i), ha (le_refl (i+1))]
    exact (u (i+1)).mono (by omega)
  · intro S T he
    let m := (S ∪ T).sup id + 1
    have h (i : ℕ) (hi : i ∈ S ∪ T) : i < m := Nat.lt_succ_of_le (le_sup (f := id) hi)
    have hs (V : Finset ℕ) (hv : V ⊆ S ∪ T) :
        V ⊆ range (u m).n ∧ ∑ i ∈ V, a i = ∑ i ∈ V, (u m).a i :=
      ⟨fun i hi => mem_range.mpr ((h i (hv hi)).trans_le (hm.id_le m)),
        sum_congr rfl fun i hi => ha (h i (hv hi)).le⟩
    obtain ⟨hs₁,hs₂⟩ := hs S subset_union_left
    obtain ⟨ht₁,ht₂⟩ := hs T subset_union_right
    exact (u m).good S T hs₁ ht₁ (hs₂.symm.trans (he.trans ht₂))
  · filter_upwards [eventually_ge_atTop n₀] with i hi
    rw [ha (Nat.le_succ i), ha (le_refl (i+1))]
    exact (u (i+1)).small i hi (hm.id_le (i+1))

def Possible (c : ℝ) := ∃ A : Set ℕ, A.Infinite ∧ Erdos875.IsAdmissible A ∧
      ∀ᶠ n : ℕ in atTop, (Erdos875.gap A n : ℝ) ≤ (n : ℝ) ^ c

theorem upper {c : ℝ} (hc : c₀ ≤ c) : Possible c := by
  classical
  obtain ⟨a,ha,hg,hs⟩ := build
  have hi := Set.infinite_range_of_injective ha.injective
  refine ⟨Set.range a,hi,?_,?_⟩
  · have pull (S : Finset ℕ) (h : (S : Set ℕ) ⊆ Set.range a) :
        ∃ T : Finset ℕ, T.image a = S := by
      have hb : Set.BijOn a (a ⁻¹' (S : Set ℕ)) ↑S := by
        refine ⟨fun _ hu => hu,ha.injective.injOn,?_⟩
        intro i hi
        obtain ⟨j,rfl⟩ := h hi
        exact ⟨j,hi,rfl⟩
      exact ⟨_,image_preimage_of_bij a S hb⟩
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨v,⟨S,hS,rfl,hv⟩,T,hT,rfl,hv'⟩
    obtain ⟨U,rfl⟩ := pull S hS
    obtain ⟨V,rfl⟩ := pull T hT
    rw [sum_image ha.injective.injOn] at hv hv'
    rw [card_image_of_injective _ ha.injective,card_image_of_injective _ ha.injective]
    exact hg U V (hv.trans hv'.symm)
  · have hin : (Set.ofPred (· ∈ Set.range a)).Infinite := hi
    have he := ((Nat.nth_strictMono hin).range_inj ha).mp (Nat.range_nth_of_infinite hin)
    obtain ⟨m,hm⟩ := eventually_atTop.1 hs
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold Erdos875.gap
    rw [he,Nat.succ_sub_one]
    exact (hm i (by omega)).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_pos i) hc)




/- 大间距引理。若奇偶两列的子集和各自只有有界空隙，基数差就是和之差的函数。
沿整数区间控制它的振幅，就会迫使子集基数至少线性增长，与 `few` 矛盾。 -/

def tot (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, a i

theorem tot_step (a : ℕ → ℕ) (n : ℕ) : tot a (n+1) = tot a n + a n := sum_range_succ _ _

theorem cover {a : ℕ → ℕ} (ha : StrictMono a) {D : ℕ}
    (h : ∀ n, a n ≤ tot a n + D) (t : ℕ) :
    ∃ S : Finset ℕ, ∑ i ∈ S, a i ≤ t ∧ t ≤ (∑ i ∈ S, a i) + D := by
  have claim (n t : ℕ) (ht : t ≤ tot a n + D) :
      ∃ S ⊆ range n, ∑ i ∈ S, a i ≤ t ∧ t ≤ (∑ i ∈ S, a i) + D := by
    induction n generalizing t with
    | zero => exact ⟨∅,empty_subset _,by simp,by simpa [tot] using ht⟩
    | succ n ih =>
      by_cases hc : t ≤ tot a n + D
      · obtain ⟨S,hS,hs⟩ := ih t hc
        exact ⟨S,hS.trans (range_mono (by omega)),hs⟩
      rw [tot_step] at ht
      obtain ⟨S,hS,h₁,h₂⟩ := ih (t-a n) (by omega)
      have hn : n ∉ S := fun hi => (lt_irrefl n) (mem_range.mp (hS hi))
      refine ⟨insert n S,?_,?_⟩
      · rw [range_add_one]; exact insert_subset_insert _ hS
      rw [sum_insert hn]
      have := h n
      omega
  have h₀ : t ≤ tot a (t+1) + D := by rw [tot_step]; have : t ≤ a t := ha.id_le t; omega
  obtain ⟨S,_,hs⟩ := claim _ _ h₀
  exact ⟨S,hs⟩

theorem osc (H : ℕ → ℤ) (Q : Finset ℤ) (J : ℕ)
    (hm : ∀ i, H i ∈ Q) (hstep : ∀ i, H i ≤ H (i+1) + J) (t : ℕ) :
    H 0 ≤ H t + (Q.card:ℤ)*(J+1) := by
  have sub : Icc (H t) (H 0) ⊆ (Q ×ˢ Icc (0:ℤ) J).image (fun p => p.1+p.2) := by
    intro y hyn
    obtain ⟨hy,hy'⟩ := mem_Icc.mp hyn
    clear hyn
    have ex : ∃ i, H i ≤ y ∧ y ≤ H i + J := by
      clear hm
      induction t with
      | zero => exact ⟨0,hy,by omega⟩
      | succ t ih =>
        by_cases h : H t ≤ y
        · exact ih h
        exact ⟨t+1,hy,by have := hstep t; omega⟩
    obtain ⟨i,hi,hj⟩ := ex
    exact mem_image.mpr ⟨(H i,y-H i),mem_product.mpr ⟨hm i,mem_Icc.mpr (by omega)⟩,
      by dsimp; omega⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_product,Int.card_Icc, Int.card_Icc, sub_zero, show ((J:ℤ)+1).toNat = J+1 by omega] at hh
  have hcast : ((H 0+1-H t).toNat:ℤ) ≤ (Q.card:ℤ)*(J+1) := by exact_mod_cast hh
  omega

def value (a : ℕ → ℕ) (S : Finset ℕ) : ℤ := ↑(∑ i ∈ S, a i)

theorem cross {a : ℕ → ℕ} (ha : Good a) :
    ∃ K : ℤ → ℤ, ∀ S T : Finset ℕ,
      K (value (fun i => a (2*i)) S - value (fun i => a (2*i+1)) T) =
        (S.card : ℤ) - T.card := by
  let x := fun i => a (2*i)
  let y := fun i => a (2*i+1)
  have comb (S T : Finset ℕ) : ∃ U : Finset ℕ, U.card = S.card+T.card ∧
      value a U = value x S + value y T := by
    have he : Function.Injective (fun i : ℕ => 2*i) := by intro i j; dsimp; omega
    have ho : Function.Injective (fun i : ℕ => 2*i+1) := by intro i j; dsimp; omega
    have hd : Disjoint (S.image fun i => 2*i) (T.image fun i => 2*i+1) := by
      rw [disjoint_left]
      intro i hi hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      obtain ⟨m,_,h⟩ := mem_image.mp hj
      omega
    refine ⟨_,card_union_of_disjoint hd |>.trans (by
      rw [card_image_of_injective _ he,card_image_of_injective _ ho]),?_⟩
    unfold value
    rw [sum_union hd,sum_image he.injOn,sum_image ho.injOn,Nat.cast_add]
  have ex (z : ℤ) : ∃ k : ℤ, ∀ S T, value x S - value y T = z → k = (S.card:ℤ)-T.card := by
    by_cases h : ∃ S T, value x S - value y T = z
    · obtain ⟨S,T,h⟩ := h
      refine ⟨(S.card:ℤ)-T.card,fun U V huv => ?_⟩
      obtain ⟨P,hp,hp'⟩ := comb S V
      obtain ⟨Q,hq,hq'⟩ := comb U T
      have e : value a P = value a Q := by omega
      unfold value at e
      have := ha P Q (by exact_mod_cast e)
      omega
    exact ⟨0,fun S T ht => False.elim (h ⟨S,T,ht⟩)⟩
  choose K hk using ex
  exact ⟨K,fun S T => hk _ S T rfl⟩


theorem few {x : ℕ → ℕ} (hx : StrictMono x) (S : Finset ℕ) (m : ℕ) :
    (S.card-m)*m ≤ ∑ i ∈ S, x i := by
  have h : S.card - m ≤ (S \ range m).card := by
    have := card_le_card (show S ∩ range m ⊆ range m from inter_subset_right)
    rw [card_range] at this
    have := card_sdiff_add_card_inter S (range m)
    omega
  calc
    _ ≤ (S \ range m).card * m := Nat.mul_le_mul_right _ h
    _ = ∑ _i ∈ S \ range m, m := by simp
    _ ≤ ∑ i ∈ S \ range m, x i := sum_le_sum fun i hi =>
      le_trans (le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))) (hx.id_le i)
    _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)


theorem sparse {x y : ℕ → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    {K : ℤ → ℤ} (hk : ∀ S T : Finset ℕ, K (value x S - value y T) = (S.card:ℤ)-T.card)
    (D : ℕ) (h₁ : ∀ n, x n ≤ tot x n + D) (h₂ : ∀ n, y n ≤ tot y n + D) :
    False := by
  choose F hf using cover hx h₁
  choose G hg using cover hy h₂
  let I := Icc (-(D:ℤ)-1) ((D:ℤ)+1)
  let M := I.sup fun z => (K z).natAbs
  have ctrl (S T : Finset ℕ) (h : value x S - value y T ∈ I) :
      (S.card:ℤ) - T.card ≤ M ∧ (T.card:ℤ) - S.card ≤ M := by
    have hh : (K (value x S-value y T)).natAbs ≤ M := le_sup (f := fun z => (K z).natAbs) h
    rw [hk] at hh
    omega
  have hf' (t : ℕ) : (t:ℤ)-D ≤ value x (F t) ∧ value x (F t) ≤ t := by
    unfold value; have := hf t; omega
  have hg' (t : ℕ) : (t:ℤ)-D ≤ value y (G t) ∧ value y (G t) ≤ t := by
    unfold value; have := hg t; omega
  have near (i j : ℕ) (h : i ≤ j+1) (h' : j ≤ i+1) :=
    ctrl (F i) (G j) (mem_Icc.mpr (by have := hf' i; have := hg' j; omega))
  let L := (2*D+1)*(4*M+1)
  let S := range (4*M+L+1)
  let d := ∑ i ∈ S, x i
  have h0 := ctrl S (G d) (mem_Icc.mpr (by
    have hh := hg' d
    change -(D:ℤ)-1 ≤ (d:ℤ)-value y (G d) ∧ (d:ℤ)-value y (G d) ≤ (D:ℤ)+1
    omega))
  have grow (t : ℕ) : (F t).card + 1 ≤ (F (t+d)).card := by
    let H (i : ℕ) := ((F (i+d)).card:ℤ) - (G i).card
    let Q := (Icc ((d:ℤ)-D) ((d:ℤ)+D)).image K
    have mem (i : ℕ) : H i ∈ Q := by
      refine mem_image.mpr ⟨_,mem_Icc.mpr ?_,hk (F (i+d)) (G i)⟩
      have := hf' (i+d); have := hg' i; omega
    have step (i : ℕ) : H i ≤ H (i+1) + ↑(4*M:ℕ) := by
      dsimp [H]
      have := near (i+d) (i+d) (by omega) (by omega)
      have := near (i+1+d) (i+d) (by omega) (by omega)
      have := near i i (by omega) (by omega)
      have := near i (i+1) (by omega) (by omega)
      omega
    have hc : Q.card ≤ 2*D+1 := card_image_le.trans (by rw [Int.card_Icc]; omega)
    have hh := osc H Q _ mem step t
    have hu : (Q.card:ℤ)*(↑(4*M:ℕ)+1) ≤ L := by
      exact_mod_cast Nat.mul_le_mul_right (4*M+1) hc
    have h0' := ctrl ∅ (G 0) (mem_Icc.mpr (by
      have := hg' 0; rw [show value x ∅ = 0 by simp [value]]; omega))
    have := near d d (by omega) (by omega)
    have := near t t (by omega) (by omega)
    have hs : S.card = 4*M+L+1 := card_range _
    simp only [H,zero_add] at hh
    rw [card_empty] at h0'
    omega
  have many (m : ℕ) : m ≤ (F (m*d)).card := by
    induction m with
    | zero => omega
    | succ m hm => rw [Nat.succ_mul]; exact le_trans (Nat.succ_le_succ hm) (grow _)
  let m := 2*(d+1)^2
  have := (few hx (F (m*d)) (d+1)).trans (hf (m*d)).1
  have h := many m
  have h' := Nat.mul_le_mul_right (d+1)
    (show m-(d+1) ≤ (F (m*d)).card-(d+1) by omega)
  have hl : m-(d+1)+(d+1) = m := Nat.sub_add_cancel (by unfold m; nlinarith)
  unfold m at *
  nlinarith


theorem big_jumps {a : ℕ → ℕ} (ha : StrictMono a) (hg : Good a) :
    ∃ᶠ i in atTop, tot a i < a (2*i+3) - a (2*i) := by
  by_contra! h
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  obtain ⟨K,hk⟩ := cross hg
  let D := a (2*n+3)
  have aux (e : ℕ) (he : e ≤ 1) (j : ℕ) :
      a (2*j+e) ≤ tot (fun i => a (2*i+e)) j + D := by
    by_cases hj : j ≤ n
    · have : a (2*j+e) ≤ D := ha.monotone (by omega)
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [tot_step]
    have h₁ : tot a i ≤ tot (fun l => a (2*l+e)) i :=
      sum_le_sum fun m _ => ha.monotone (by omega)
    have h₂ := ha.monotone (show 2*(i+1)+e ≤ 2*i+3 by omega)
    have h₃ := ha.monotone (show 2*i ≤ 2*i+e by omega)
    have := hn i (by omega)
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact sparse (x := fun i => a (2*i)) (y := fun i => a (2*i+1))
    (fun i j hij => ha (by omega)) (fun i j hij => ha (by omega))
    hk D (aux 0 (by decide)) (aux 1 le_rfl)


/- 前缀计数。把小于下一项的早期子集和保留，再用下一项平移全部旧和，得到两个不交的集合。 -/

def sums (a : ℕ → ℕ) (n : ℕ) := (range n).powerset.image (value a)
def Z (a : ℕ → ℕ) (n : ℕ) := (sums a n).card

theorem mem_sums {a : ℕ → ℕ} {i : ℤ} {n : ℕ} :
    i ∈ sums a n ↔ ∃ S ⊆ range n, value a S = i := by simp [sums]
theorem val_le {a : ℕ → ℕ} {S : Finset ℕ} {n} (hs : S ⊆ range n) :
    value a S ≤ tot a n := by unfold value; exact_mod_cast (sum_le_sum_of_subset hs : ∑ i ∈ S, a i ≤ tot a n)
theorem Zpos (a : ℕ → ℕ) (n : ℕ) : 0 < Z a n :=
  card_pos.mpr ⟨_,mem_sums.mpr ⟨∅,empty_subset _,rfl⟩⟩
theorem Zle (a : ℕ → ℕ) (n : ℕ) : Z a n ≤ tot a n + 1 := by
  have sub : sums a n ⊆ Icc (0:ℤ) (tot a n) := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp hx
    exact mem_Icc.mpr ⟨by unfold value; positivity, val_le hS⟩
  exact (card_le_card sub).trans (by rw [Int.card_Icc]; omega)

theorem Zstep {a : ℕ → ℕ} {m n : ℕ} (hle : m ≤ n) (h : tot a m < a n) :
    Z a n + Z a m ≤ Z a (n+1) := by
  let f (x : ℤ) := ↑(a n)+x
  have sub : sums a m ∪ (sums a n).image f ⊆ sums a (n+1) := by
    intro v hv
    rcases mem_union.mp hv with h₁|h₂
    · obtain ⟨S,hS,rfl⟩ := mem_sums.mp h₁
      exact mem_sums.mpr ⟨S,hS.trans (range_mono (by omega)),rfl⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₂
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp hu
    have hn : n ∉ S := fun hi => (lt_irrefl _) (mem_range.mp (hS hi))
    refine mem_sums.mpr ⟨insert n S,by rw [range_add_one]; exact insert_subset_insert _ hS,?_⟩
    simp [value,f,sum_insert hn]
  have dis : Disjoint (sums a m) ((sums a n).image f) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp hv
    obtain ⟨u,hu,he⟩ := mem_image.mp hw
    obtain ⟨T,hT,rfl⟩ := mem_sums.mp hu
    have := val_le (a := a) hS
    have := val_le (a := a) hT
    unfold f value at *
    omega
  have := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ (by unfold f; exact add_right_injective _),add_comm] at this
  exact this


theorem threshold {a : ℕ → ℕ} {n H : ℕ} (h : 0 < H) :
    ∃ m ≤ n, tot a m < H ∧ (m = n ∨ H ≤ tot a (m+1)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa [tot],Or.inl rfl⟩
  | succ n ih =>
    by_cases h₁ : tot a (n+1) < H
    · exact ⟨n+1,le_rfl,h₁,Or.inl rfl⟩
    obtain ⟨m,hm,ht,he⟩ := ih
    exact ⟨m,by omega,ht,Or.inr (by rcases he with rfl|hh <;> omega)⟩

theorem growth {p x y z : ℝ} (hp : 1 ≤ p) (hy : 0 < y) (hx : y ≤ x) (hz : x+y ≤ z) :
    x^p + p*y^p ≤ z^p := by
  have h₀ : 0 < x := by linarith
  have h₁ : 0 ≤ y/x := by positivity
  have hb := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ y/x) hp
  have hd := Real.rpow_le_self_of_le_one h₁ ((div_le_one h₀).mpr hx) hp
  have hh := mul_le_mul_of_nonneg_right
    (show 1+p*(y/x)^p ≤ (1+y/x)^p by nlinarith) (Real.rpow_nonneg h₀.le p)
  rw [add_mul,one_mul,mul_assoc, ← Real.mul_rpow h₁ h₀.le, div_mul_cancel₀ _ h₀.ne',
    ← Real.mul_rpow (by positivity) h₀.le,add_mul,one_mul,div_mul_cancel₀ _ h₀.ne'] at hh
  exact hh.trans (Real.rpow_le_rpow (by positivity) hz (by linarith))




theorem prefix_growth {a : ℕ → ℕ} (ha : ∀ i, 0 < a i)
    {p A : ℝ} (hp : 1 < p) (hA : 0 < A)
    (h₀ : (a 0:ℝ) ≤ (p-1)*A)
    (hgap : ∀ n, p*((a (n+1):ℝ)-a n) ≤ (p-1)^2*A*(Z a (n+1):ℝ)^p)
    (n : ℕ) : (tot a n:ℝ) ≤ A*(Z a n:ℝ)^p ∧
      (a n:ℝ) ≤ (p-1)*A*(Z a n:ℝ)^p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [tot,Z,sums] using And.intro (le_of_lt hA) h₀
    | succ n =>
      obtain ⟨m,hm,hlt,he⟩ := threshold (a := a) (n := n) (ha n)
      have htot : a n ≤ tot a (m+1) := he.elim (fun h => by rw [h,tot_step]; omega) id
      obtain ⟨hs,ht⟩ := ih m (by omega)
      have hn : (a n:ℝ) ≤ A*(p*(Z a m:ℝ)^p) := by
        rw [tot_step] at htot
        have hh : (a n:ℝ) ≤ tot a m + (a m:ℝ) := by exact_mod_cast htot
        linarith
      have hZ : Z a m ≤ Z a n := card_le_card (by
        intro v hv
        obtain ⟨S,hS,rfl⟩ := mem_sums.mp hv
        exact mem_sums.mpr ⟨S,hS.trans (range_mono hm),rfl⟩)
      have hu := growth hp.le (by exact_mod_cast Zpos a m : 0 < (Z a m:ℝ))
        (by exact_mod_cast hZ : (Z a m:ℝ) ≤ Z a n)
        (by exact_mod_cast Zstep hm hlt : (Z a n:ℝ) + Z a m ≤ Z a (n+1))
      have delta : A*(Z a n:ℝ)^p + a n ≤ A*(Z a (n+1):ℝ)^p := by
        linarith [mul_le_mul_of_nonneg_left hu hA.le]
      obtain ⟨hs',ht'⟩ := ih n (by omega)
      constructor
      · rw [tot_step, Nat.cast_add]; linarith
      · apply le_of_mul_le_mul_left _ (by linarith : 0 < p)
        linarith only [hgap n, ht', mul_le_mul_of_nonneg_left delta (sub_nonneg.mpr hp.le)]


open Topology
abbrev UF := Ultrafilter ℕ
/-- 在使 `Z` 的对数增长率趋于下极限的超滤子上，同时比较各个量的增长指数。 -/
structure Scale where
  l : UF
  top : (l : Filter ℕ) ≤ atTop

def Rate (w : Scale) (f : ℕ → ℝ) (d : ℝ) :=
  (∀ᶠ n in w.l.toFilter, 0 < f n) ∧
  Tendsto (fun n => Real.log (f n) / Real.log n) w.l.toFilter (𝓝 d)

namespace Rate
variable {w : Scale} {f g : ℕ → ℝ} {d e : ℝ}

theorem base (w : Scale) : Rate w (fun n => n) 1 := by
  have h := (eventually_gt_atTop 1).filter_mono w.top
  refine ⟨?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [h] with n hn; exact_mod_cast (show 0 < n by omega)
  filter_upwards [h] with n hn
  exact (div_self (Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ))).ne').symm

theorem const (w : Scale) {k : ℝ} (hk : 0 < k) : Rate w (fun _ => k) 0 :=
  ⟨Eventually.of_forall (fun _ => hk),
    (tendsto_const_nhds.div_atTop ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).mono_left w.top))⟩

theorem mul (hf : Rate w f d) (hg : Rate w g e) :
    Rate w (fun n => f n * g n) (d+e) := by
  refine ⟨(hf.1.and hg.1).mono (fun _ h => mul_pos h.1 h.2),(hf.2.add hg.2).congr' ?_⟩
  filter_upwards [hf.1,hg.1] with n h₁ h₂
  rw [Real.log_mul h₁.ne' h₂.ne',add_div]

theorem pow (hf : Rate w f d) (p : ℝ) : Rate w (fun n => f n ^ p) (p*d) := by
  refine ⟨hf.1.mono fun _ h => Real.rpow_pos_of_pos h _,(hf.2.const_mul p).congr' ?_⟩
  filter_upwards [hf.1] with n hn
  rw [Real.log_rpow hn,mul_div_assoc]

theorem le (hf : Rate w f d) (hg : Rate w g e)
    (h : ∀ᶠ n in w.l.toFilter, f n ≤ g n) : d ≤ e := by
  apply le_of_tendsto_of_tendsto hf.2 hg.2
  filter_upwards [hf.1,h,(eventually_ge_atTop 1).filter_mono w.top] with n hn he hi
  exact div_le_div_of_nonneg_right (Real.log_le_log hn he)
    (Real.log_nonneg (by exact_mod_cast hi))

theorem extract (hf : Rate w f d) (hg : Rate w g e) {u : ℕ → ℝ}
    (h : ∀ᶠ n in w.l.toFilter, f n ≤ u n ∧ u n ≤ g n) :
    ∃ v, Rate w u v ∧ d ≤ v ∧ v ≤ e := by
  let b (n : ℕ) := Real.log (u n) / Real.log n
  have hm : ∀ᶠ n in w.l.toFilter, b n ∈ Set.Icc (d-1) (e+1) := by
    filter_upwards [h,hf.1,hf.2.eventually (lt_mem_nhds (by linarith : d-1 < d)),
      hg.2.eventually (gt_mem_nhds (by linarith : e < e+1)),
      (eventually_ge_atTop 1).filter_mono w.top] with n hn h₁ h₂ h₃ hi
    have hp := Real.log_nonneg (by exact_mod_cast hi : 1 ≤ (n:ℝ))
    exact ⟨le_trans (le_of_lt h₂) (div_le_div_of_nonneg_right (Real.log_le_log h₁ hn.1) hp),
      le_trans (div_le_div_of_nonneg_right (Real.log_le_log (h₁.trans_le hn.1) hn.2) hp)
        (le_of_lt h₃)⟩
  obtain ⟨v,_,hv⟩ := isCompact_Icc.ultrafilter_le_nhds (w.l.map b)
    (le_principal_iff.mpr hm)
  have hu : Rate w u v := ⟨(hf.1.and h).mono (fun _ hh => hh.1.trans_le hh.2.1),hv⟩
  exact ⟨v,hu,hf.le hu (h.mono fun _ hh => hh.1),hu.le hg (h.mono fun _ hh => hh.2)⟩

end Rate


theorem Rate.lt {w : Scale} {f g : ℕ → ℝ} {d e : ℝ} (hf : Rate w f d) (hg : Rate w g e)
    (h : d < e) : ∀ᶠ n in w.l.toFilter, f n < g n := by
  by_contra! he
  exact h.not_ge (hg.le hf he)

theorem Rate.squeeze {w : Scale} {f g u : ℕ → ℝ} {d : ℝ} (hf : Rate w f d) (hg : Rate w g d)
    (h : ∀ᶠ n in w.l.toFilter, f n ≤ u n ∧ u n ≤ g n) : Rate w u d := by
  obtain ⟨v,hv,h₁,h₂⟩ := hf.extract hg h
  rwa [le_antisymm h₁ h₂]

theorem Rate.cmul {w : Scale} {f : ℕ → ℝ} {d k : ℝ} (hf : Rate w f d) (hk : 0 < k) :
    Rate w (fun i => k*f i) d := by simpa using (Rate.const w hk).mul hf

theorem Rate.up {w : Scale} {f : ℕ → ℝ} {d : ℝ} (hf : Rate w f d) (hd : 0 < d) :
    Tendsto f w.l.toFilter atTop := by
  apply tendsto_atTop.2
  intro b
  exact ((Rate.const w (show 0 < max b 1 by positivity)).lt hf hd).mono
    (fun _ h => (le_max_left _ _).trans h.le)

theorem Rate.natUp {w : Scale} {f : ℕ → ℕ} {d : ℝ}
    (hf : Rate w (fun i => f i) d) (hd : 0 < d) : Tendsto f w.l.toFilter atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(hf.up hd).eventually (eventually_ge_atTop (b:ℝ))] with i hi
  exact_mod_cast hi

theorem Rate.round {w : Scale} {d : ℝ} (hd : 0 < d) :
    Rate w (fun n => (⌊(n:ℝ)^d⌋₊:ℝ)) d := by
  have h : Rate w (fun n => (n:ℝ)^d) d := by simpa using (base w).pow d
  apply (h.cmul (show (0:ℝ)<1/2 by norm_num)).squeeze h
  filter_upwards [(h.up hd).eventually (eventually_ge_atTop 2)] with n hn
  exact ⟨by linarith [Nat.lt_floor_add_one ((n:ℝ)^d)], Nat.floor_le (by positivity)⟩

theorem nat_dom {x y : ℝ} (h : x < y) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^x < (n:ℝ)^y := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h) |>.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with n hn h₀
  rw [show y = (y-x)+x by ring,Real.rpow_add (by positivity)]
  exact mul_lt_mul_of_pos_right hn (by positivity)

structure Data (a : ℕ → ℕ) (c : ℝ) : Prop where
  inc : StrictMono a
  good : Good a
  pos : ∀ n, 0 < a n
  clo : 4.55 ≤ c
  chi : c < c₀
  gap : ∀ᶠ n in atTop, (a (n+1):ℝ) - a n ≤ ((n+1:ℕ):ℝ)^c
  cap : ∀ᶠ n in atTop, (a n:ℝ) ≤ (n:ℝ)^(c+1)
  low : ∃ᶠ n in atTop, (Z a n:ℝ) ≤ (n:ℝ)^c

theorem data_of {b : ℝ} (hp : Possible b) (hb : b < c₀) :
    ∃ (a : ℕ → ℕ) (c : ℝ), Data a c := by
  obtain ⟨A,hA,had,hgap⟩ := hp
  let u := Nat.nth (· ∈ A)
  have hi : (Set.ofPred (· ∈ A)).Infinite := hA
  have hu : StrictMono u := Nat.nth_strictMono hi
  let a (n) := u (n+1)
  have ha : StrictMono a := fun _ _ h => hu (Nat.succ_lt_succ h)
  have hpos (i) : 0 < a i := lt_of_le_of_lt (Nat.zero_le _) (hu (Nat.succ_pos i))
  have hg : Good a := by
    have hs (S : Finset ℕ) : ∑ i ∈ S, a i ∈ Erdos875.rSums A S.card :=
      ⟨S.image a, by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact Nat.nth_mem_of_infinite hi _,
        card_image_of_injective _ ha.injective, sum_image ha.injective.injOn⟩
    intro S T h
    by_cases h₁ : S.Nonempty
    · by_cases h₂ : T.Nonempty
      · exact Set.pairwiseDisjoint_iff.mp had (card_pos.mpr h₁) (card_pos.mpr h₂)
          ⟨_,hs S,h.symm ▸ hs T⟩
      · rw [not_nonempty_iff_eq_empty.mp h₂,sum_empty] at h
        exact ((sum_pos (fun i _ => hpos i) h₁).ne' h).elim
    rw [not_nonempty_iff_eq_empty.mp h₁,sum_empty] at h
    by_cases h₂ : T.Nonempty
    · exact ((sum_pos (fun i _ => hpos i) h₂).ne h).elim
    simp [not_nonempty_iff_eq_empty.mp h₁,not_nonempty_iff_eq_empty.mp h₂]
  have hlo : (4.55:ℝ) < c₀ := by
    unfold c₀
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17),Real.sqrt_nonneg 17]
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb hlo)
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have hd0 : 0 ≤ d := by linarith [(max_lt_iff.mp hd).2]
  have dd : ∀ᶠ n in atTop, (a (n+1):ℝ) - a n ≤ ((n+2:ℕ):ℝ)^d := by
    filter_upwards [(tendsto_add_atTop_nat 2).eventually hgap] with n hn
    change ((a (n+1) - a n : ℕ):ℝ) ≤ ((n+2:ℕ):ℝ)^b at hn
    rw [Nat.cast_sub (ha.monotone (Nat.le_succ n))] at hn
    exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      (max_lt_iff.mp hd).1.le)
  have hh (k : ℕ) : ∀ᶠ i in atTop, (a (2*i+k+1):ℝ) - a (2*i+k) ≤ (6:ℝ)^d * (i:ℝ)^d
      ∨ 2 < k := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp dd
    filter_upwards [eventually_ge_atTop (m+1)] with i hi
    by_cases h : 2 < k
    · exact Or.inr h
    left
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact (hm _ (by omega : m ≤ 2*i+k)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2*i+k+2 ≤ 6*i by omega)) hd0)
  have small : ∀ᶠ i in atTop, (a (i+1):ℝ)-a i ≤ (i:ℝ)^c/2 := by
    filter_upwards [dd,nat_dom hd' (2*3^d),eventually_ge_atTop 1] with i hi hh' hi1
    have h : ((i+2:ℕ):ℝ)^d ≤ (3:ℝ)^d*(i:ℝ)^d := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show i+2 ≤ 3*i by omega)) hd0
    linarith
  refine ⟨a,c,ha,hg,hpos,(max_lt_iff.mp hc).2.le,hc',?_,?_,?_⟩
  · filter_upwards [small] with n hn
    exact (hn.trans (half_le_self (by positivity))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by linarith))
  · obtain ⟨m,hm⟩ := eventually_atTop.mp small
    filter_upwards [eventually_ge_atTop m,nat_dom (show (0:ℝ)<c+1 by linarith) (2*a m),
      eventually_gt_atTop 0] with n hn hmn hn'
    rw [Real.rpow_zero, mul_one] at hmn
    have hu' (j) (hj : m ≤ j) (h : j ≤ n) : (a j:ℝ) ≤ a m + (j:ℝ)*(n:ℝ)^c/2 := by
      induction j,hj using Nat.le_induction with
      | base => exact le_add_of_nonneg_right (by positivity)
      | succ j hj ih =>
        have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ j)
          (by exact_mod_cast (show j ≤ n by omega) : (j:ℝ) ≤ n) (show 0 ≤ c by linarith)
        push_cast
        linarith [ih (by omega),hm j hj]
    rw [Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0)] at hmn ⊢
    linarith [hu' n hn le_rfl]
  · apply ((big_jumps ha hg).and_eventually ((hh 0).and ((hh 1).and ((hh 2).and
      ((nat_dom hd' (4*6^d)).and (eventually_ge_atTop 1)))))).mono
    rintro i ⟨h,h₀,h₁,h₂,h₃,h₄⟩
    have hz : (Z a i:ℝ) ≤ (a (2*i+3):ℝ)-a (2*i) := by
      have : Z a i + a (2*i) ≤ a (2*i+3) := by have := Zle a i; omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
    have h5 := Real.one_le_rpow (by exact_mod_cast h₄ : (1:ℝ) ≤ i) hd0
    have h6 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 6) hd0
    linarith [h₀.resolve_right (by decide), h₁.resolve_right (by decide),
      h₂.resolve_right (by decide), mul_nonneg (by linarith : 0 ≤ (6:ℝ)^d)
        (by linarith : 0 ≤ (i:ℝ)^d)]


structure Model (a : ℕ → ℕ) (c u : ℝ) (w : Scale) : Prop extends Data a c where
  nonneg : 0 ≤ u
  limit : u+1 ≤ c
  rate : Rate w (fun n => Z a n) (u+1)
  lower : ∀ t : ℝ, t < u+1 → ∀ᶠ n : ℕ in atTop, (n:ℝ)^t ≤ Z a n

variable {a : ℕ → ℕ} {c u : ℝ} {w : Scale}

theorem model (h : Data a c) : ∃ u w, Model a c u w := by
  let f (n : ℕ) := Real.logb n (Z a n)
  let U := liminf f atTop
  have hp (n) : 0 < (Z a n:ℝ) := by exact_mod_cast Zpos a n
  have hf : ∃ᶠ n in atTop, f n ≤ c := by
    apply (h.low.and_eventually (eventually_gt_atTop 1)).mono
    rintro n ⟨hn,hn'⟩
    exact (Real.logb_le_iff_le_rpow (by exact_mod_cast hn') (hp n)).mpr hn
  have hl : ∀ᶠ n in atTop, 1 ≤ f n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    apply (Real.le_logb_iff_rpow_le (by exact_mod_cast hn) (hp n)).mpr
    rw [Real.rpow_one]
    have sub : (range n).image (fun i => (a i:ℤ)) ⊆ sums a n := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_sums.mpr ⟨{j},singleton_subset_iff.mpr hj,by simp [value]⟩
    have ht := card_le_card sub
    rw [card_image_of_injective _ (by
      intro i j hij; dsimp at hij; exact h.inc.injective (by exact_mod_cast hij)),card_range] at ht
    exact_mod_cast ht
  have h₁ : IsBoundedUnder (· ≥ ·) atTop f := ⟨1,hl⟩
  have h₂ := IsCoboundedUnder.of_frequently_le hf
  obtain ⟨l,lt,hl'⟩ := mapClusterPt_iff_ultrafilter.mp (MapClusterPt.liminf h₂ h₁)
  have hU : 1 ≤ U := le_liminf_of_le h₂ hl
  refine ⟨U-1,⟨l,lt⟩,h,by linarith,by rw [sub_add_cancel]; exact liminf_le_of_frequently_le hf h₁,
    ?_,?_⟩
  · rw [sub_add_cancel]; exact ⟨Eventually.of_forall hp,hl'⟩
  intro t ht
  rw [sub_add_cancel] at ht
  filter_upwards [eventually_lt_of_lt_liminf (u := f) ht h₁,eventually_gt_atTop 1] with n hn hn'
  exact (Real.le_logb_iff_rpow_le (by exact_mod_cast hn') (hp n)).mp hn.le

theorem Model.early (h : Model a c u w) {p : ℝ} (hp : c/(u+1) < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, (tot a (n+1):ℝ) ≤ A * (Z a n:ℝ)^p := by
  have hu := h.nonneg
  have hp' : 1 < p := lt_of_le_of_lt ((one_le_div (by linarith)).mpr h.limit) hp
  have hh : c/p < u+1 := (div_lt_iff₀ (by linarith)).mpr
    (by linarith [(div_lt_iff₀ (by linarith : 0 < u+1)).mp hp])
  let r (n : ℕ) := p*((a (n+1):ℝ)-a n) / ((p-1)^2*(Z a (n+1):ℝ)^p)
  let C := p/(p-1)^2
  have hp0 : 0 < p := by linarith
  have hd (n) : 0 < (p-1)^2*(Z a (n+1):ℝ)^p := by
    have := Zpos a (n+1); have := sub_pos.mpr hp'; positivity
  have hr : ∀ᶠ n in atTop, r n ≤ C := by
    filter_upwards [h.gap,(tendsto_add_atTop_nat 1).eventually (h.lower _ hh)] with n hn he
    have hz : ((n+1:ℕ):ℝ)^c ≤ (Z a (n+1):ℝ)^p := by
      have := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((n+1:ℕ):ℝ)^(c/p)) he hp0.le
      rwa [← Real.rpow_mul (by positivity),div_mul_cancel₀ c hp0.ne'] at this
    unfold r C
    rw [div_le_iff₀ (hd n),← mul_assoc, div_mul_cancel₀ _ (by have := sub_pos.mpr hp'; positivity)]
    exact mul_le_mul_of_nonneg_left (hn.trans hz) hp0.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  obtain ⟨B,hB⟩ := ((range N).finite_toSet.image r).bddAbove
  let A := max (max B C) (1 + (a 0:ℝ)/(p-1))
  have hA : 1 + (a 0:ℝ)/(p-1) ≤ A := le_max_right _ _
  have h0 : 0 < A := by have := sub_pos.mpr hp'; exact lt_of_lt_of_le (by positivity) hA
  have h₀ : (a 0:ℝ) ≤ (p-1)*A := by
    rw [mul_comm,← div_le_iff₀ (by linarith : 0 < p-1)]; linarith
  have hgap (n) : p*((a (n+1):ℝ)-a n) ≤ (p-1)^2*A*(Z a (n+1):ℝ)^p := by
    have hle : r n ≤ A := by
      apply le_trans _ (le_max_left _ _)
      by_cases hn : n < N
      · exact le_trans (hB ⟨n,mem_range.mpr hn,rfl⟩) (le_max_left _ _)
      exact (hN _ (by omega)).trans (le_max_right _ _)
    rw [mul_comm ((p-1)^2),mul_assoc]
    exact (div_le_iff₀ (hd n)).mp hle
  refine ⟨A*p,by positivity,fun n => ?_⟩
  obtain ⟨h₁,h₂⟩ := prefix_growth h.pos hp' h0 h₀ hgap n
  rw [tot_step,Nat.cast_add]; linarith


def Layer (a : ℕ → ℕ) (m H : ℕ) (E : Finset ℤ) : Prop :=
  E.Nonempty ∧ (∀ x ∈ E, 0 ≤ x ∧ x < H) ∧
    ∃ k, ∀ x ∈ E, ∃ S ⊆ range m, value a S = x ∧ S.card = k

theorem getLayer (a : ℕ → ℕ) (m H : ℕ) (hH : 0 < H) :
    ∃ t E, t ≤ m ∧ (t = m ∨ H ≤ tot a (t+1)) ∧
      Layer a m H E ∧ Z a t ≤ (t+1)*E.card ∧ E.card ≤ Z a m := by
  obtain ⟨t,ht,h₁,h₂⟩ := threshold (a := a) (n := m) hH
  let V (k : ℕ) := ((range t).powersetCard k).image (value a)
  have sub : sums a t ⊆ (range (t+1)).biUnion V := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_sums.mp hx
    have hh : S.card ≤ t := (card_le_card hS).trans_eq (card_range _)
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),
      mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨hS,rfl⟩,rfl⟩⟩
  obtain ⟨k,_,hk⟩ := exists_max_image (range (t+1)) (fun k => (V k).card)
    (nonempty_range_iff.mpr (by omega))
  have hle : Z a t ≤ (t+1)*(V k).card := calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range (t+1), (V k).card := sum_le_sum hk
    _ = _ := by simp
  have hmem (x) (hx : x ∈ V k) : ∃ S ⊆ range t, value a S = x ∧ S.card = k := by
    obtain ⟨S,hS,he⟩ := mem_image.mp hx
    exact ⟨S,(mem_powersetCard.mp hS).1,he,(mem_powersetCard.mp hS).2⟩
  refine ⟨t,V k,ht,h₂,⟨card_pos.mp (Nat.pos_of_mul_pos_left
    ((Zpos a t).trans_le hle)),?_,k,?_⟩,hle,card_le_card ?_⟩
  · intro x hx
    obtain ⟨S,hS,rfl,_⟩ := hmem x hx
    exact ⟨by unfold value; positivity,lt_of_le_of_lt (val_le hS) (by exact_mod_cast h₁)⟩
  · intro x hx
    obtain ⟨S,hS,he⟩ := hmem x hx
    exact ⟨S,hS.trans (range_mono ht),he⟩
  · intro x hx
    obtain ⟨S,hS,rfl,_⟩ := hmem x hx
    exact mem_sums.mpr ⟨S,hS.trans (range_mono ht),rfl⟩


theorem Zmono (a : ℕ → ℕ) : Monotone (Z a) := by
  intro i j hij
  apply card_le_card
  intro x hx
  obtain ⟨S,hS,rfl⟩ := mem_sums.mp hx
  exact mem_sums.mpr ⟨S,hS.trans (range_mono hij),rfl⟩

theorem Model.count (h : Model a c u w) {m : ℕ → ℕ} {b : ℝ}
    (hm : Rate w (fun n => ↑(m n + 1 : ℕ)) b)
    (hm' : ∀ᶠ n in w.l.toFilter, m n ≤ n) :
    ∃ z, Rate w (fun n => Z a (m n)) z ∧ (u+1)*b ≤ z := by
  obtain ⟨z,hz,hz0,_⟩ := (Rate.const w zero_lt_one).extract h.rate
    (u := fun i => Z a (m i)) (by
      filter_upwards [hm'] with i hi
      exact ⟨by exact_mod_cast Zpos a (m i),by exact_mod_cast Zmono a hi⟩)
  refine ⟨z,hz,?_⟩
  by_cases hb : b ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [h.nonneg]) hb) hz0
  have hup : Tendsto m w.l.toFilter atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [(Rate.natUp hm (by linarith)).eventually (eventually_gt_atTop j)] with i hi
    omega
  have hr : Rate w (fun n => (m n:ℝ)) b := by
    apply (hm.cmul (show (0:ℝ)<1/2 by norm_num)).squeeze hm
    filter_upwards [hup.eventually (eventually_ge_atTop 1)] with n hn
    push_cast
    constructor <;> linarith [show (1:ℝ) ≤ m n by exact_mod_cast hn]
  apply le_of_tendsto (f := fun t : ℝ => t*b) (x := 𝓝[<] (u+1))
    ((tendsto_id.mul_const b).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hr.pow t).le hz (hup.eventually (h.lower t ht))


theorem Model.layer (h : Model a c u w) {m H : ℕ → ℕ} {b d : ℝ}
    (hm : Rate w (fun n => m n) b) (hd : Rate w (fun n => H n) d)
    (hm' : ∀ᶠ n in w.l.toFilter, m n ≤ n) :
    ∃ E : ℕ → Finset ℤ, ∃ e, Rate w (fun n => (E n).card) e ∧
      min (u*b) (u/c*d) ≤ e ∧ ∀ᶠ n in w.l.toFilter, Layer a (m n) (H n) (E n) := by
  choose! t E ht using (fun n => getLayer a (m n) (H n))
  have he := hd.1.mono fun n hn => ht n (Nat.cast_pos.mp hn)
  obtain ⟨b',hb',_,_⟩ := (Rate.const w zero_lt_one).extract
    ((Rate.base w).cmul (show (0:ℝ)<2 by norm_num))
    (u := fun n => ↑(t n+1:ℕ)) (by
      filter_upwards [he,hm',(eventually_ge_atTop 1).filter_mono w.top] with n hn hn' h1
      exact_mod_cast (show 1 ≤ t n+1 ∧ t n+1 ≤ 2*n by have := hn.1; omega))
  obtain ⟨z,hz,hzb⟩ := h.count hb' ((he.and hm').mono fun _ hn => hn.1.1.trans hn.2)
  obtain ⟨e,he',_,_⟩ := (Rate.const w zero_lt_one).extract h.rate
    (u := fun n => (E n).card) (by
      filter_upwards [he,hm'] with n hn hn'
      exact_mod_cast And.intro (card_pos.mpr hn.2.2.1.1) (hn.2.2.2.2.trans (Zmono a hn')))
  refine ⟨E,e,he',?_,he.mono (fun _ hn => hn.2.2.1)⟩
  have hze : z ≤ b'+e := hz.le (hb'.mul he') (by
    filter_upwards [he] with n hn
    exact_mod_cast hn.2.2.2.1)
  have hu := h.nonneg
  have hc := h.clo
  rcases Ultrafilter.eventually_or.mp (he.mono fun n hn => hn.2.1) with h₁|h₂
  · apply min_le_of_left_le
    have hbb : b ≤ b' := hm.le hb' (by
      filter_upwards [h₁] with n hn
      rw [hn]; exact_mod_cast Nat.le_succ _)
    nlinarith
  · apply min_le_of_right_le
    have hzc : d ≤ c/(u+1)*z := by
      apply ge_of_tendsto (f := fun p : ℝ => p*z) (x := 𝓝[>] (c/(u+1)))
        ((tendsto_id.mul_const z).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with p hp
      obtain ⟨A,hA,h₃⟩ := h.early hp
      apply hd.le ((hz.pow p).cmul hA)
      filter_upwards [h₂] with n hn
      exact le_trans (by exact_mod_cast hn : (H n:ℝ) ≤ tot a (t n+1)) (h₃ _)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < u+1)] at hzc
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < c)]
    have h₄ : u*z ≤ (u+1)*e := by nlinarith
    apply le_of_mul_le_mul_left _ (by linarith : 0 < u+1)
    linarith only [mul_le_mul_of_nonneg_left hzc hu,
      mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ c)]


/- 后段子集和的近似周期。`cost S z` 统计平移 z 后离开 S 的元素数。
若总有代价很大的差值，反复加入新的一对下标就会让和集增长过快。 -/

def miss (S : Finset ℤ) (z : ℤ) := S.filter fun x => x+z ∉ S
def cost (S : Finset ℤ) (z : ℤ) := (miss S z).card

theorem cost_add (S : Finset ℤ) (v z : ℤ) :
    cost S (v+z) ≤ cost S v + cost S z := by
  have sub : miss S (v+z) ⊆ miss S v ∪ (miss S z).image (fun x => x-v) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    by_cases hv : x+v ∈ S
    · exact mem_union_right _ (mem_image.mpr ⟨x+v,mem_filter.mpr ⟨hv,by rwa [add_assoc]⟩,
        add_sub_cancel_right _ _⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,hv⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem cost_eq (S : Finset ℤ) (z : ℤ) :
    cost S z + S.card = ((S.image (· + z)) ∪ S).card := by
  have he : (miss S z).image (· + z) = S.image (· + z) \ S := by
    ext x
    rw [Finset.mem_sdiff]
    simp only [mem_image,miss,mem_filter]
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩; exact ⟨⟨y,hy,rfl⟩,hz⟩
    rintro ⟨⟨y,hy,rfl⟩,hz⟩; exact ⟨y,⟨hy,hz⟩,rfl⟩
  rw [← card_sdiff_add_card,← he,card_image_of_injective _ (add_left_injective _)]
  rfl

theorem cost_neg (S : Finset ℤ) (v : ℤ) : cost S (-v) = cost S v := by
  have hh : ((S.image (· + -v) ∪ S).image (· + v)) = S.image (· + v) ∪ S := by
    rw [image_union,image_image,union_comm]; simp
  apply Nat.add_right_cancel (m := S.card)
  rw [cost_eq,cost_eq,← hh,card_image_of_injective _ (add_left_injective _)]

@[simp] theorem cost_zero (S : Finset ℤ) : cost S 0 = 0 := by
  have : miss S 0 = ∅ := by ext; simp [miss]
  simp [cost,this]

theorem cost_mul (S : Finset ℤ) (v z : ℤ) : cost S (z*v) ≤ z.natAbs * cost S v := by
  have aux (n : ℕ) : cost S ((n:ℤ)*v) ≤ n*cost S v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
      exact (cost_add _ _ _).trans (Nat.add_le_add_right ih _)
  rcases le_total 0 z with h|h
  · simpa [Int.natCast_natAbs,abs_of_nonneg h] using aux z.natAbs
  simpa [Int.natCast_natAbs,abs_of_nonpos h,neg_mul,cost_neg] using aux z.natAbs

def Realized (a : ℕ → ℕ) (I : Finset ℕ) (S : Finset ℤ) :=
  ∃ k, ∀ x ∈ S, ∃ T ⊆ I, value a T = x ∧ T.card = k

theorem Realized.le {I : Finset ℕ} {S : Finset ℤ} {n : ℕ} (hr : Realized a I S)
    (h : I ⊆ range n) : S.card ≤ Z a n := by
  obtain ⟨k,hk⟩ := hr
  apply card_le_card
  intro x hx
  obtain ⟨T,ht,rfl,_⟩ := hk x hx
  exact mem_sums.mpr ⟨T,ht.trans h,rfl⟩

theorem Realized.more {I : Finset ℕ} {S : Finset ℤ} {i j : ℕ}
    (hr : Realized a I S) (hi : i ∉ I) (hj : j ∉ I) :
    ∃ U, Realized a (insert i (insert j I)) U ∧
      U.card = cost S ((a i:ℤ)-a j)+S.card := by
  let V := S.image (· + ((a i:ℤ)-a j)) ∪ S
  refine ⟨V.image (· + (a j:ℤ)),?_,?_⟩
  · obtain ⟨k,hk⟩ := hr
    refine ⟨k+1,?_⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hv with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨T,ht,rfl,hk'⟩ := hk _ hy
      have hn : i ∉ T := fun h => hi (ht h)
      refine ⟨insert i T,insert_subset_insert _ (ht.trans (subset_insert _ _)),?_,
        by rw [card_insert_of_notMem hn,hk']⟩
      unfold value
      rw [sum_insert hn,Nat.cast_add]; ring
    obtain ⟨T,ht,rfl,hk'⟩ := hk _ h
    have hn : j ∉ T := fun h => hj (ht h)
    refine ⟨insert j T,(insert_subset_insert _ ht).trans (subset_insert _ _),?_,
      by rw [card_insert_of_notMem hn,hk']⟩
    unfold value
    rw [sum_insert hn,Nat.cast_add]; ring
  rw [card_image_of_injective _ (add_left_injective _),cost_eq]


structure Stock (a : ℕ → ℕ) (n m l : ℕ) (S D : Finset ℤ) : Prop where
  nz : S.Nonempty
  rep : Realized a (Ico (2*m) n) S
  large : m ≤ D.card
  bound : ∀ d ∈ D, 0 ≤ d ∧ d ≤ a n
  cheap : ∀ d ∈ D, l * cost S d ≤ S.card

theorem stock {n m l q : ℕ} (ha : StrictMono a) (hq : Z a n < 2^q)
    (hm : 0 < m) (hl : 0 < l) (hn : 3*m+2*(l*q) ≤ n) :
    ∃ S D, Stock a n m l S D := by
  by_contra! h
  let I := Ico (2*m) n
  have step (t : ℕ) (ht : t ≤ l*q)
      (J : Finset ℕ) (S : Finset ℤ) (hs : S.Nonempty)
      (hJ : J ⊆ I) (hcard : J.card ≤ 2*t) (hr : Realized a J S) :
      ∃ U V, U ⊆ I ∧ U.card ≤ 2*(t+1) ∧ Realized a U V ∧
        S.card + cost S 0 ≤ V.card ∧ S.card ≤ l*(V.card - S.card) := by
    have hc : m ≤ (I \ J).card := by
      rw [card_sdiff_of_subset hJ]
      unfold I
      rw [Nat.card_Ico]; omega
    have hI : (I \ J).Nonempty := card_pos.mp (hm.trans_le hc)
    obtain ⟨j,hj,hmax⟩ := exists_max_image (I \ J) a hI
    let f (i : ℕ) : ℤ := (a j:ℤ)-a i
    have hbad : ∃ i ∈ I \ J, S.card < l*cost S (f i) := by
      by_contra! hh
      obtain ⟨k,hk⟩ := hr
      apply h S ((I \ J).image f)
      refine ⟨hs,⟨k,?_⟩,?_,?_,?_⟩
      · intro x hx
        obtain ⟨T,hT,he⟩ := hk x hx
        exact ⟨T,hT.trans hJ,he⟩
      · rw [card_image_of_injective _ (by
          intro u v he; unfold f at he; exact ha.injective (by omega))]
        exact hc
      · intro d hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        have := hmax _ hi
        have := ha (mem_Ico.mp (mem_sdiff.mp hj).1).2
        unfold f; omega
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact hh i hi
    obtain ⟨i,hi,hbig⟩ := hbad
    obtain ⟨V,hV,he⟩ := hr.more (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).2
    refine ⟨_,V,insert_subset (mem_sdiff.mp hj).1 (insert_subset (mem_sdiff.mp hi).1 hJ),
      ?_,hV,?_,?_⟩
    · have := card_insert_le j (insert i J); have := card_insert_le i J; omega
    · rw [cost_zero]; omega
    rw [he,Nat.add_sub_cancel]
    exact hbig.le
  have bound (p : ℕ) (hp : p ≤ q) :
      ∃ J S, J ⊆ I ∧ J.card ≤ 2*(l*p) ∧ Realized a J S ∧ 2^p ≤ S.card := by
    induction p with
    | zero =>
      refine ⟨∅,{0},empty_subset _,by simp,⟨0,?_⟩,by simp⟩
      intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨∅,empty_subset _,by simp [value]⟩
    | succ p ih =>
      obtain ⟨J,S,hJ,hc,hr,hb⟩ := ih (by omega)
      have aux (r : ℕ) (h₀ : r ≤ l) :
          ∃ U V, U ⊆ I ∧ U.card ≤ 2*(l*p+r) ∧ Realized a U V ∧
            (l+r)*2^p ≤ l*V.card := by
        induction r with
        | zero => exact ⟨J,S,hJ,by simpa,hr,by simpa using Nat.mul_le_mul_left l hb⟩
        | succ r ih' =>
          obtain ⟨U,V,hU,hc',hr',hb'⟩ := ih' (by omega)
          have ht : l*p+r ≤ l*q :=
            by nlinarith [Nat.mul_le_mul_left l hp]
          have hv : 2^p ≤ V.card := by
            apply Nat.le_of_mul_le_mul_left _ hl
            exact (Nat.mul_le_mul_right _ (Nat.le_add_right l r)).trans hb'
          obtain ⟨U',V',hn',hc'',hr'',h₁,h₂⟩ := step _ ht U V
            (card_pos.mp ((by positivity : 0 < 2^p).trans_le hv)) hU hc' hr'
          refine ⟨U',V',hn',by simpa only [← add_assoc] using hc'',hr'',?_⟩
          rw [cost_zero] at h₁
          rw [Nat.mul_sub] at h₂
          have := Nat.mul_le_mul_left l (show V.card ≤ V'.card by omega)
          rw [← add_assoc,add_mul,one_mul]
          omega
      obtain ⟨U,V,hU,hc',hr',hv⟩ := aux l le_rfl
      refine ⟨U,V,hU,by rwa [Nat.mul_succ],hr',Nat.le_of_mul_le_mul_left ?_ hl⟩
      rw [pow_succ]; nlinarith
  obtain ⟨J,S,hJ,_,hr,hb⟩ := bound q le_rfl
  exact hq.not_ge (hb.trans (hr.le (fun i hi => mem_range.mpr (mem_Ico.mp (hJ hi)).2)))


def Light (S X : Finset ℤ) := ∀ x ∈ X, 2*cost S x ≤ S.card
def Sep (X : Finset ℤ) (H : ℕ) := ∀ x ∈ X, ∀ y ∈ X, x < y → x + H ≤ y

theorem Light.many {S X : Finset ℤ} (hs : S.Nonempty) (hx : Light S X) :
    ∃ z ∈ S, ∃ Y ⊆ X, X.card ≤ 2*Y.card ∧ ∀ y ∈ Y, z+y ∈ S := by
  let V (z : ℤ) := X.filter fun x => z+x ∈ S
  obtain ⟨z,hz,hmax⟩ := exists_max_image S (fun z => (V z).card) hs
  refine ⟨z,hz,V z,filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2⟩
  have hl (x : ℤ) (h : x ∈ X) :
      S.card ≤ 2 * (S.filter fun z => z+x ∈ S).card := by
    have := hx x h
    unfold cost miss at this
    have := card_filter_add_card_filter_not (s := S) (fun z => z+x ∈ S)
    omega
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hs)
  calc
    _ = ∑ _ ∈ X, S.card := by simp [mul_comm]
    _ ≤ ∑ x ∈ X, 2 * (S.filter fun z => z+x ∈ S).card := sum_le_sum hl
    _ = ∑ x ∈ X, ∑ z ∈ S, if z+x ∈ S then 2 else 0 := by
      simp [← sum_filter,mul_comm]
    _ = ∑ z ∈ S, 2 * (V z).card := by
      rw [sum_comm]; simp [V,← sum_filter,mul_comm]
    _ ≤ ∑ _ ∈ S, 2*(V z).card := sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hmax i hi)
    _ = _ := by simp

theorem value_union {T U : Finset ℕ} (a : ℕ → ℕ) (h : Disjoint T U) :
    value a (T ∪ U) = value a T + value a U := by simp [value,sum_union h]

/-- 先用一个小跨度的固定基数层平移，再加入不同数量的保留项。
由可容许性，各个基数的和互不相交，既受总和数限制，也受区间长度限制。 -/
theorem pad {S X E : Finset ℤ} {H m n j : ℕ}
    (ha : Good a) (hs : S.Nonempty ∧ Realized a (Ico (2*m) n) S)
    (hx : Light S X) (hsep : Sep X H) (he : Layer a j H E)
    (hj : j ≤ m) (hm : 2*m ≤ n) (V : ℕ) (hv : ∀ x ∈ X, -(V:ℤ) ≤ x ∧ x ≤ V) :
    X.card*E.card*j ≤ 2*Z a n ∧
    X.card*E.card*j ≤ 2*(2*V+tot a (2*j)+1) := by
  obtain ⟨hn,hr⟩ := hs
  obtain ⟨z,_,Y,hy,hc,hy'⟩ := hx.many hn
  obtain ⟨k,hk⟩ := hr
  obtain ⟨_,he',r,hr⟩ := he
  let p (i : ℕ) := Ico j (j+i)
  let T := (Y ×ˢ E) ×ˢ range j
  let f (b : (ℤ × ℤ) × ℕ) := z+b.1.1+b.1.2+value a (p b.2)
  have hmem (b) (hb : b ∈ T) : ∃ B ⊆ range n, value a B = f b ∧
      B.card = k+(r+b.2) ∧ z-(V:ℤ) ≤ f b ∧ f b ≤ z+V+tot a (2*j) := by
    rcases b with ⟨⟨x,y⟩,i⟩
    simp only [T,mem_product,mem_range] at hb
    obtain ⟨U,hU,hu,hu'⟩ := hk _ (hy' x hb.1.1)
    obtain ⟨W,hW,hw,hw'⟩ := hr y hb.1.2
    have hp : (p i).card = i := by simp [p]
    have hd : Disjoint W (p i) := disjoint_left.mpr fun t ht ht' =>
      (mem_range.mp (hW ht)).not_ge (mem_Ico.mp ht').1
    have hsub : W ∪ p i ⊆ range (2*j) := by
      intro t ht
      rcases mem_union.mp ht with h|h
      · exact mem_range.mpr (by have := mem_range.mp (hW h); omega)
      exact mem_range.mpr (by have := mem_Ico.mp h; omega)
    have hd' : Disjoint U (W ∪ p i) := disjoint_left.mpr fun t ht ht' => by
      have := mem_Ico.mp (hU ht)
      have := mem_range.mp (hsub ht')
      omega
    have hsub' : U ⊆ range n := fun t ht => mem_range.mpr (mem_Ico.mp (hU ht)).2
    refine ⟨U ∪ (W ∪ p i),union_subset hsub' (hsub.trans (range_mono (by omega))),?_,?_,?_⟩
    · rw [value_union a hd',value_union a hd,hu,hw]
      dsimp [f]; ring
    · rw [card_union_of_disjoint hd',card_union_of_disjoint hd,hu',hw',hp]
    have hu'' := val_le (a := a) hsub
    rw [value_union a hd,hw] at hu''
    have := (he' y hb.1.2).1
    have := hv x (hy hb.1.1)
    have : 0 ≤ value a (p i) := by unfold value; positivity
    dsimp [f]; omega
  have hinj : Set.InjOn f ↑T := by
    rintro ⟨⟨x,y⟩,i⟩ h ⟨⟨x',y'⟩,i'⟩ h' hfe
    obtain ⟨B,_,hB,hb,_⟩ := hmem _ h
    obtain ⟨B',_,hB',hb',_⟩ := hmem _ h'
    have ee := hB.trans (hfe.trans hB'.symm)
    unfold value at ee
    have := ha B B' (by exact_mod_cast ee)
    simp only [mem_coe,T,mem_product,mem_range] at h h'
    dsimp [f] at hfe
    have he₁ := he' y h.1.2
    have he₂ := he' y' h'.1.2
    have : i = i' := by omega
    subst i'
    have heq : x = x' := by
      rcases lt_trichotomy x x' with hlt|heq|hgt
      · have := hsep x (hy h.1.1) x' (hy h'.1.1) hlt; omega
      · exact heq
      have := hsep x' (hy h'.1.1) x (hy h.1.1) hgt; omega
    have : y = y' := by omega
    simp [heq,this]
  have sub : T.image f ⊆ sums a n ∩ Icc (z-(V:ℤ)) (z+V+tot a (2*j)) := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hB,he,_,hb'⟩ := hmem _ hb
    exact mem_inter.mpr ⟨mem_sums.mpr ⟨B,hB,he⟩,mem_Icc.mpr hb'⟩
  have h₁ := card_le_card (sub.trans inter_subset_left)
  have h₂ := card_le_card (sub.trans inter_subset_right)
  rw [card_image_of_injOn hinj] at h₁ h₂
  have ht : X.card*E.card*j ≤ 2*T.card := by
    simp only [T,card_product,card_range]
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  rw [Int.card_Icc] at h₂
  unfold Z
  omega


/- 短整数关系。选出实线性张成空间的一组基，向下取整各个系数，
这样能在保持整数值不变的同时，给代表向量的每个坐标一个统一上界。 -/

section Coordinates
variable {ι : Type} [Fintype ι]
abbrev W (ι : Type) := ι → ℝ
abbrev Form (ι : Type) := (ι → ℝ) →ₗ[ℝ] ℝ

def pt : (ι → ℤ) →+ W ι where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

def lin (b : ι → ℤ) : Form ι where
  toFun v := ∑ i, (b i:ℝ)*v i
  map_add' v w := by simp [mul_add,sum_add_distrib]
  map_smul' t v := by simp [mul_sum,mul_left_comm]

def dot (b v : ι → ℤ) := ∑ i, b i * v i

theorem lin_pt (b v : ι → ℤ) : lin b (pt v) = dot b v := by
  simp [lin,pt,dot]

def rels (b : ι → ℤ) (B : ℕ) : Set (W ι) :=
  {x | ∃ v, x = pt v ∧ dot b v = 0 ∧ ∀ i, |x i| ≤ B}

def kerB (b : ι → ℤ) (B : ℕ) := Submodule.span ℝ (rels b B)

theorem vanishes (b : ι → ℤ) (B : ℕ) : kerB b B ≤ LinearMap.ker (lin b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl,hv,_⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,lin_pt,hv,Int.cast_zero]

theorem round_rel {b : ι → ℤ} {B q : ℕ} (hq : Fintype.card ι ≤ q)
    {v : ι → ℤ} {x : W ι} (h : pt v - x ∈ kerB b B) (hx : ∀ i, |x i| ≤ B) :
    ∃ u : ι → ℤ, dot b u = dot b v ∧ ∀ i, |pt u i| ≤ (q+1:ℝ)*B := by
  classical
  obtain ⟨T,ht,hc,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (rels b B)
  have hsize : T.card ≤ q := by
    rw [hc]
    exact (Submodule.finrank_le _).trans (by simpa [W] using hq)
  unfold kerB at h
  rw [← hspan] at h
  obtain ⟨f,_,he⟩ := Submodule.mem_span_finset.mp h
  choose! g hg using (fun y (hy : y ∈ T) => ht hy)
  let u := v - ∑ y ∈ T, ⌊f y⌋ • g y
  have hu : pt u = pt v - ∑ y ∈ T, (⌊f y⌋:ℝ) • y := by
    unfold u
    rw [map_sub,map_sum]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [map_zsmul,← (hg y hy).1, Int.cast_smul_eq_zsmul]
  refine ⟨u,?_,?_⟩
  · have hz : ∑ y ∈ T, (⌊f y⌋:ℝ) • y ∈ kerB b B :=
      Submodule.sum_mem _ (fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span (ht hy)))
    have h0 := LinearMap.mem_ker.mp (vanishes b B hz)
    apply Int.cast_injective (α := ℝ)
    rw [← lin_pt,← lin_pt,hu,map_sub,h0,sub_zero]
  intro i
  have hu' : pt u = x + ∑ y ∈ T, (f y - (⌊f y⌋:ℝ)) • y := by
    simp only [sub_smul,sum_sub_distrib,he,hu]
    abel
  rw [hu',Pi.add_apply,Finset.sum_apply]
  refine (abs_add_le _ _).trans ((add_le_add (hx i) (abs_sum_le_sum_abs _ _)).trans ?_)
  have hq' : (T.card:ℝ) ≤ q := by exact_mod_cast hsize
  have hh : ∑ y ∈ T, |((f y - (⌊f y⌋:ℝ)) • y) i| ≤ ∑ _ ∈ T, (B:ℝ) := by
    refine sum_le_sum ?_
    intro y hy
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    have h1 : |f y - (⌊f y⌋:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (f y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((hg y hy).2.2 i)
  simp only [sum_const,nsmul_eq_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) B)]




variable [DecidableEq ι]

def axis (i : ι) : W ι := Pi.single i 1

omit [Fintype ι] in
theorem axis_bd (i j : ι) : |axis i j| ≤ 1 := by
  by_cases hi : j = i <;> simp [axis,hi]
omit [Fintype ι] in
theorem axis_pt (i : ι) : pt (Pi.single i 1) = axis i := by
  ext j
  by_cases hi : j = i <;> simp [axis,pt,hi]
theorem lin_ax (b : ι → ℤ) (i : ι) : lin b (axis i) = b i := by
  simp [lin,axis,Pi.single_apply]

structure Regular (b : ι → ℤ) (B : ℕ) (F : Form ι) : Prop where
  kill : kerB b B ≤ LinearMap.ker F
  bd : ∀ i, |F (axis i)| ≤ 1

theorem Regular.apply_bd {b : ι → ℤ} {B : ℕ} {F : Form ι}
    (hf : Regular b B F) {v : W ι} {A : ℝ} (hv : ∀ i, |v i| ≤ A) :
    |F v| ≤ Fintype.card ι * A := by
  have he : (∑ i, v i • axis i) = v := by
    ext j
    simp [axis,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ι) (_ : i ∈ univ) : |F (v i • axis i)| ≤ A := by
    rw [map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.bd i)).trans (hv i)
  simpa using (sum_le_sum h)

theorem normal {b : ι → ℤ} {B : ℕ} {F : Form ι}
    (h : kerB b B ≤ LinearMap.ker F) (hf : F ≠ 0) :
    ∃ i G, Regular b B G ∧ G (axis i) = 1 ∧ ∀ v, F v = 0 → G v = 0 := by
  have ex : ∃ i, F (axis i) ≠ 0 := by
    by_contra! hh
    apply hf
    apply LinearMap.ext
    intro v
    have he : (∑ i, v i • axis i) = v := by
      ext j
      simp [axis,Finset.sum_apply,Pi.single_apply]
    rw [← he,map_sum]; simp [hh]
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |F (axis i)|)
    ⟨j,mem_univ _⟩
  have hp := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
  refine ⟨i,(F (axis i))⁻¹ • F,⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    simp [LinearMap.mem_ker.mp (h hv)]
  · intro t
    simp only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa using hi t (mem_univ _))
  · simp [abs_pos.mp hp]
  · intro v hv; simp [hv]

theorem reg_equal {b : ι → ℤ} {B : ℕ} {F : Form ι} (hF : Regular b B F)
    {v u : ι → ℤ} (h : dot b v = dot b u) (hv : ∀ i, |pt v i| ≤ (B:ℝ)/2)
    (hu : ∀ i, |pt u i| ≤ (B:ℝ)/2) : F (pt v) = F (pt u) := by
  have hmem : pt v - pt u ∈ rels b B := by
    refine ⟨v-u,(map_sub _ _ _).symm,?_,?_⟩
    · apply Int.cast_injective (α := ℝ)
      rw [← lin_pt,map_sub,map_sub,lin_pt,lin_pt,h,sub_self,Int.cast_zero]
    intro i
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith [hv i,hu i])
  exact sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp (hF.kill (Submodule.subset_span hmem)))

def Reach (b : ι → ℤ) (B q r : ℕ) (E : Set ι) (X : Finset ℤ) :=
  ∀ z ∈ X, ∃ v, dot b v = z ∧ (∀ i, |pt v i| ≤ r) ∧
    ∀ F, Regular b B F → (∀ i ∈ E, F (axis i) = 0) → |F (pt v)| ≤ q

/-- 每多一个独立方向，就沿它平移 k 次。消去旧方向的线性泛函保证这些平移互不相交。 -/
theorem boost {b : ι → ℤ} {B q k r : ℕ} {E : Set ι} {X : Finset ℤ}
    {i : ι} {F : Form ι} (hr : Reach b B q r E X)
    (hF : Regular b B F) (hi : F (axis i) = 1) (hE : ∀ j ∈ E, F (axis j) = 0)
    (hq : 0 < q) (hB : 2*(r+3*q*k) ≤ B) :
    ∃ Y, Reach b B q (r+3*q*k) (insert i E) Y ∧ Y.card = X.card*k := by
  classical
  choose! v hv using hr
  let w (p : ℤ × ℕ) := v p.1 + (↑(3*q*p.2):ℤ) • (Pi.single i 1 : ι → ℤ)
  have hw (p : ℤ × ℕ) : pt (w p) = pt (v p.1) + (↑(3*q*p.2):ℝ) • axis i := by
    unfold w
    rw [map_add,map_zsmul,axis_pt,← Int.cast_smul_eq_zsmul ℝ]
    simp
  have hbd (p) (hp : p ∈ X ×ˢ range k) (j : ι) : |pt (w p) j| ≤ ↑(r+3*q*k:ℕ) := by
    obtain ⟨hp,hk⟩ := mem_product.mp hp
    rw [hw,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(3*q*p.2:ℕ)),Nat.cast_add]
    exact add_le_add ((hv _ hp).2.1 j)
      ((mul_le_of_le_one_right (by positivity) (axis_bd i j)).trans (by
        exact_mod_cast Nat.mul_le_mul_left (3*q) (mem_range.mp hk).le))
  let f (p : ℤ × ℕ) := dot b (w p)
  refine ⟨(X ×ˢ range k).image f,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine ⟨w p,rfl,hbd _ hp,?_⟩
    intro G hg hzero
    rw [hw,map_add,map_smul,hzero i (Set.mem_insert _ _),smul_zero,add_zero]
    exact (hv _ (mem_product.mp hp).1).2.2 G hg (fun j hj => hzero j (Set.mem_insert_of_mem _ hj))
  have hhalf (p) (hp : p ∈ X ×ˢ range k) (j : ι) : |pt (w p) j| ≤ (B:ℝ)/2 := by
    have h' : 2*(↑(r+3*q*k:ℕ):ℝ) ≤ B := by exact_mod_cast hB
    exact (hbd _ hp j).trans (by linarith)
  suffices Set.InjOn f ↑(X ×ˢ range k) by rw [card_image_of_injOn this,card_product,card_range]
  rintro ⟨x,t⟩ hx ⟨y,u⟩ hy he
  have h1 := hv x (mem_product.mp hx).1
  have h2 := hv y (mem_product.mp hy).1
  have eq := reg_equal hF he (hhalf _ hx) (hhalf _ hy)
  rw [hw,hw,map_add,map_add,map_smul,map_smul,hi] at eq
  simp only [smul_eq_mul,mul_one] at eq
  have ex := abs_le.mp (h1.2.2 F hF hE)
  have ey := abs_le.mp (h2.2.2 F hF hE)
  have h₁ : (3*q*t:ℕ) ≤ (3*q*u:ℕ) + (2*q:ℕ) := by
    have : (↑(3*q*t:ℕ):ℝ) ≤ ↑(3*q*u:ℕ) + 2*(q:ℝ) := by linarith
    exact_mod_cast this
  have h₂ : (3*q*u:ℕ) ≤ (3*q*t:ℕ) + (2*q:ℕ) := by
    have : (↑(3*q*u:ℕ):ℝ) ≤ ↑(3*q*t:ℕ) + 2*(q:ℝ) := by linarith
    exact_mod_cast this
  have : t = u := by
    rcases lt_trichotomy t u with hu|hu|hu
    · nlinarith [Nat.mul_le_mul_left (3*q) hu]
    · exact hu
    · nlinarith [Nat.mul_le_mul_left (3*q) hu]
  subst u
  have eq' := congrArg (Int.cast : ℤ → ℝ) he
  unfold f at eq'
  rw [← lin_pt,← lin_pt,hw,hw,map_add,map_add,lin_pt,lin_pt] at eq'
  dsimp only at eq'
  rw [h1.1,h2.1] at eq'
  have : x = y := by exact_mod_cast add_right_cancel eq'
  rw [this]


theorem dot_light {S : Finset ℤ} {b : ι → ℤ} {B q l : ℕ}
    (hq : Fintype.card ι ≤ q) (hl : 2*q*((q+1)*B) ≤ l) (hp : 0 < l)
    (hb : ∀ i, l*cost S (b i) ≤ S.card)
    (v : ι → ℤ) (hv : ∀ i, |pt v i| ≤ (q+1:ℝ)*B) :
    2*cost S (dot b v) ≤ S.card := by
  have aux (T : Finset ι) : l*cost S (∑ i ∈ T, b i*v i) ≤ T.card*((q+1)*B)*S.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,mul_comm (b i)]
      refine (Nat.mul_le_mul_left l ((cost_add _ _ _).trans
        (Nat.add_le_add_right (cost_mul _ _ _) _))).trans ?_
      have h₁ : (v i).natAbs ≤ (q+1)*B := by
        have hh : |(v i:ℝ)| ≤ (q+1:ℝ)*B := hv i
        simpa using (show ((v i).natAbs:ℝ) ≤ ↑((q+1)*B:ℕ) by simpa using hh)
          |> (fun ht => (Nat.cast_le (α := ℝ)).mp ht)
      rw [mul_add,add_mul,one_mul,add_mul,add_comm _ (_*S.card)]
      exact Nat.add_le_add (by
        rw [mul_left_comm]
        exact Nat.mul_le_mul h₁ (hb i)) ih
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  unfold dot
  have hh := aux univ
  rw [card_univ] at hh
  calc
    _ ≤ _ := Nat.mul_le_mul_left 2 hh
    _ = 2*Fintype.card ι*((q+1)*B)*S.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq)).trans hl)

end Coordinates

def subsums (T : Finset ℤ) := T.powerset.image (fun U => ∑ x ∈ U, x)

theorem basis_small {D : Finset ℤ} {A q : ℕ}
    (hb : ∀ d ∈ D, 0 ≤ d ∧ d ≤ A) (hq : D.card*A+1 < 2^q) (B : ℕ) :
    ∃ T ⊆ D, T.card ≤ q ∧ Reach (fun i : T => i.val) B q 1 ∅ D := by
  classical
  obtain ⟨T,ht⟩ := (D.powerset.filter (fun U => 2^U.card ≤ (subsums U).card)).exists_maximal
    ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,by simp [subsums]⟩⟩
  simp only [mem_filter,mem_powerset] at ht
  have hsub := ht.1.1
  have hs : subsums T ⊆ Icc (0:ℤ) (↑(D.card*A:ℕ)) := by
    intro z hz
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hz
    have hu := (mem_powerset.mp hU).trans hsub
    apply mem_Icc.mpr
    refine ⟨sum_nonneg (fun x hx => (hb x (hu hx)).1),?_⟩
    calc
      _ ≤ ∑ _ ∈ U, (A:ℤ) := sum_le_sum fun x hx => (hb _ (hu hx)).2
      _ ≤ _ := by simpa using (show (U.card:ℤ)*A ≤ (D.card:ℤ)*A from
        by exact_mod_cast Nat.mul_le_mul_right A (card_le_card hu))
  have hc : T.card ≤ q := by
    have haux := ht.1.2.trans (card_le_card hs)
    rw [Int.card_Icc] at haux
    exact le_of_not_gt (fun h => hq.not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans
      (haux.trans (by omega))))
  refine ⟨T,hsub,hc,?_⟩
  intro z hz
  have ex : ∃ x ∈ subsums T, x+z ∈ subsums T := by
    by_contra! h
    have hz' : z ∉ T := by
      intro h'
      apply h 0 (mem_image.mpr ⟨∅,by simp⟩)
      exact mem_image.mpr ⟨{z},by simp [h']⟩
    have hincl : (subsums T).image (· + z) ∪ subsums T ⊆ subsums (insert z T) := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hy
        have hu := mem_powerset.mp hU
        refine mem_image.mpr ⟨insert z U,mem_powerset.mpr (insert_subset_insert _ hu),?_⟩
        rw [sum_insert (fun h' => hz' (hu h')),add_comm]
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨U,mem_powerset.mpr ((mem_powerset.mp hU).trans (subset_insert _ _)),rfl⟩
    have hd : Disjoint ((subsums T).image (· + z)) (subsums T) := by
      apply disjoint_left.mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h y hy
    apply ht.not_gt ⟨insert_subset hz hsub,?_⟩ (ssubset_insert hz')
    rw [card_insert_of_notMem hz',pow_succ]
    have := card_le_card hincl
    rw [card_union_of_disjoint hd,card_image_of_injective _ (add_left_injective _)] at this
    have := ht.1.2
    omega
  obtain ⟨x,hx,hy⟩ := ex
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hx
  obtain ⟨V,hV,hv⟩ := mem_image.mp hy
  let v (i : T) : ℤ := (if i.val ∈ V then 1 else 0) - (if i.val ∈ U then 1 else 0)
  have hbd (i : T) : |pt v i| ≤ 1 := by
    change |(v i:ℝ)| ≤ 1
    unfold v; split_ifs <;> norm_num
  refine ⟨v,?_,by simpa using hbd,?_⟩
  · have aux (P : Finset ℤ) (hp : P ∈ T.powerset) :
        ∑ i : T, i.val * (if i.val ∈ P then 1 else 0) = ∑ i ∈ P, i := by
      rw [← sum_subtype T (fun _ => Iff.rfl) (fun i => i*(if i ∈ P then 1 else 0))]
      simp [mul_ite,inter_eq_right.mpr (mem_powerset.mp hp)]
    unfold dot v
    simp only [mul_sub,sum_sub_distrib,aux V hV,aux U hU]
    omega
  intro F hF _
  exact (hF.apply_bd hbd).trans (by simp; exact_mod_cast hc)


structure Plane (S : Finset ℤ) (N V L : ℕ) where
  G : ℤ → ℝ → Prop
  add : ∀ {x y x' y'}, G x y → G x' y' → G (x+x') (y+y')
  mul : ∀ {x y}, G x y → ∀ j : ℤ, G (j*x) (j*y)
  small : ∀ {x y}, G x y → |x| ≤ 10*(V:ℤ) → |y| ≤ 10*(N:ℝ) → 2*cost S x ≤ S.card
  far : G (V:ℤ) 0
  points : Finset ℤ
  count : L ≤ points.card
  inside : ∀ x ∈ points, |x| ≤ V ∧ ∃ y, G x y ∧ |y| ≤ N

section PlaneBuild
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℤ} {B q k : ℕ} {S D : Finset ℤ}

theorem full {i j : ι} {F : Form ι} (hF : Regular b B F) (hi : F (axis i) = 0)
    (hj : F (axis j) = 1 ∨ F = 0 ∧ j = i) (hX : 0 < b i)
    (hmax : ∀ G, Regular b B G → G (axis i) = 0 → G (axis j) = 0 → G = 0)
    {v : W ι} (h₁ : lin b v = 0) (h₂ : F v = 0) : v ∈ kerB b B := by
  by_contra hv
  obtain ⟨G,hg,hkill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let g := G - (G (axis i) / (b i:ℝ)) • lin b
  have gi : g (axis i) = 0 := by
    simp [g,lin_ax,div_mul_cancel₀ _ (show (b i:ℝ) ≠ 0 by positivity)]
  let H := g - (g (axis j)) • F
  have h0 : H (axis i) = 0 := by simp [H,gi,hi]
  have h1 : H (axis j) = 0 := by
    rcases hj with h|⟨_,rfl⟩
    · simp [H,h]
    exact h0
  have hker : kerB b B ≤ LinearMap.ker H := by
    intro x hx
    have hh : G x ∈ (⊥ : Submodule ℝ ℝ) := hkill ▸ Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    have hx₁ := LinearMap.mem_ker.mp (vanishes b B hx)
    have hx₂ := LinearMap.mem_ker.mp (hF.kill hx)
    change G x = 0 at hh
    simp [H,g,hx₁,hx₂,hh]
  have hh : H ≠ 0 := by
    intro h
    have he : H v = 0 := by rw [h]; rfl
    simp [H,g,h₁,h₂,hg] at he
  obtain ⟨r,R,hr,he,hz⟩ := normal hker hh
  rw [hmax R hr (hz _ h0) (hz _ h1)] at he
  simp at he

def lattice (b : ι → ℤ) (F : Form ι) (x : ℤ) (y : ℝ) :=
  ∃ v, dot b v = x ∧ F (pt v) = y

omit [DecidableEq ι] in
theorem lattice_mul {F : Form ι} {x : ℤ} {y : ℝ} (h : lattice b F x y) (j : ℤ) :
    lattice b F (j*x) (j*y) := by
  obtain ⟨v,rfl,rfl⟩ := h
  refine ⟨j • v,?_,?_⟩
  · apply Int.cast_injective (α := ℝ)
    rw [← lin_pt,map_zsmul,map_zsmul,lin_pt,Int.cast_mul,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
  rw [map_zsmul,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]

theorem lattice_ax (b : ι → ℤ) (F : Form ι) (i : ι) : lattice b F (b i) (F (axis i)) := by
  refine ⟨Pi.single i 1,?_,by rw [axis_pt]⟩
  apply Int.cast_injective (α := ℝ)
  rw [← lin_pt,axis_pt,lin_ax]

theorem reach_light {r l : ℕ} {E : Set ι} {X : Finset ℤ}
    (hr : Reach b B q r E X) (hr' : r ≤ B)
    (hq : Fintype.card ι ≤ q) (hl : 2*q*((q+1)*B) ≤ l) (hp : 0 < l)
    (hb : ∀ i, l*cost S (b i) ≤ S.card) : Light S X := by
  intro z hz
  obtain ⟨v,rfl,hv,_⟩ := hr _ hz
  exact dot_light hq hl hp hb v fun i => (hv i).trans ((show (r:ℝ) ≤ B by exact_mod_cast hr').trans
    (by nlinarith [show 0 ≤ (q:ℝ)*B by positivity]))

theorem buildPlane {N r l M : ℕ} {E : Set ι} {X : Finset ℤ} {i j : ι} {F : Form ι}
    (hr : Reach b B q r E X) (hr' : q*r ≤ N) (hB : 40*N ≤ B)
    (hq : Fintype.card ι ≤ q) (hl : 2*q*((q+1)*B) ≤ l) (hp : 0 < l)
    (hb : ∀ i, l*cost S (b i) ≤ S.card)
    (hF : Regular b B F) (hi : F (axis i) = 0)
    (hj : F (axis j) = 1 ∨ F = 0 ∧ j = i) (hX : 0 < M) (hM : b i = M)
    (hmax : ∀ t, |b t| ≤ M)
    (hfull : ∀ G, Regular b B G → G (axis i) = 0 → G (axis j) = 0 → G = 0) :
    ∃ P : Plane S N (N*M) X.card, F ≠ 0 ∨ ∀ x y, P.G x y → y = 0 := by
  have h0 : 0 < b i := by omega
  have hadd : ∀ {x y x' y'}, lattice b F x y → lattice b F x' y' →
      lattice b F (x+x') (y+y') := by
    rintro _ _ _ _ ⟨v,rfl,rfl⟩ ⟨w,rfl,rfl⟩
    refine ⟨v+w,?_,by rw [map_add,map_add]⟩
    simp [dot,mul_add,sum_add_distrib]
  have hsmall {x y} (h : lattice b F x y) (hx : |x| ≤ 10*(↑(N*M:ℕ):ℤ))
      (hy : |y| ≤ 10*(N:ℝ)) : 2*cost S x ≤ S.card := by
    obtain ⟨v,hv,hy'⟩ := h
    let t := ((x:ℝ)-y*(b j:ℝ))/M
    let u := t • axis i + y • axis j
    have h₁ : lin b (pt v-u) = 0 := by
      rw [map_sub,lin_pt,hv]
      simp only [u,map_add,map_smul,lin_ax,hM,smul_eq_mul,t,Int.cast_natCast]
      rw [div_mul_cancel₀ _ (by positivity)]; ring
    have h₂ : F (pt v-u) = 0 := by
      rcases hj with h|⟨h,_⟩
      · simp [u,hi,h,hy']
      simp [h]
    have ht : |t| ≤ 20*(N:ℝ) := by
      unfold t
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<M),div_le_iff₀ (by positivity)]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have hh : |(x:ℝ)| ≤ 10*((N:ℝ)*M) := by exact_mod_cast hx
      have hhh : |(b j:ℝ)| ≤ M := by exact_mod_cast hmax j
      linarith [mul_le_mul hy hhh (abs_nonneg _) (by positivity)]
    have hu (k) : |u k| ≤ B := by
      simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have : 40*(N:ℝ) ≤ B := by exact_mod_cast hB
      linarith [mul_le_of_le_one_right (abs_nonneg t) (axis_bd i k),
        mul_le_of_le_one_right (abs_nonneg y) (axis_bd j k)]
    obtain ⟨w,hw,hh⟩ := round_rel hq (full hF hi hj h0 hfull h₁ h₂) hu
    rw [← hv,← hw]
    exact dot_light hq hl hp hb w hh
  have hfar : lattice b F (N*M:ℕ) 0 := by
    simpa [hi,hM] using lattice_mul (lattice_ax b F i) N
  have hin (x) (hx : x ∈ X) : |x| ≤ ↑(N*M:ℕ) ∧ ∃ y, lattice b F x y ∧ |y| ≤ N := by
    obtain ⟨v,rfl,hv,_⟩ := hr x hx
    have hle : (Fintype.card ι:ℝ)*r ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_right r hq).trans hr'
    refine ⟨?_,_,⟨v,rfl,rfl⟩,(hF.apply_bd hv).trans hle⟩
    have hh : |lin b (pt v)| ≤ (N:ℝ)*M := by
      change |∑ z, (b z:ℝ)*pt v z| ≤ _
      apply (abs_sum_le_sum_abs _ _).trans
      have hh (z : ι) (_ : z ∈ univ) : |(b z:ℝ)*pt v z| ≤ (r:ℝ)*M := by
        rw [abs_mul,mul_comm]
        exact mul_le_mul (hv z) (by exact_mod_cast hmax z) (abs_nonneg _) (by positivity)
      have he := sum_le_sum hh
      simp only [sum_const,card_univ,nsmul_eq_mul] at he
      rw [← mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    rw [lin_pt] at hh
    exact_mod_cast hh
  refine ⟨⟨lattice b F,hadd,fun h j => lattice_mul h j,hsmall,hfar,X,le_rfl,hin⟩,?_⟩
  by_cases h : F = 0
  · right
    rintro _ _ ⟨v,_,rfl⟩
    simp [h]
  exact Or.inl h
end PlaneBuild


theorem dimension {n m l q k N : ℕ} {S D : Finset ℤ} (hs : Stock a n m l S D)
    (hq : D.card*a n+1 < 2^q) (hp : 0 < q) (hk : 0 < k)
    (hm : 2 ≤ m) (hN : N = 10*q*q*k) (hl : l = 2*q*((q+1)*(40*N))) :
    (∃ X, Light S X ∧ m*k*k*k ≤ X.card) ∨
    ∃ V L, 0 < V ∧ V ≤ N*a n ∧ m*k ≤ L ∧
      ∃ P : Plane S N V L, m*k*k ≤ L ∨ ∀ x y, P.G x y → y = 0 := by
  let B := 40*N
  obtain ⟨T,ht,htq,hr⟩ := basis_small hs.bound hq B
  let b (i : T) := i.val
  have hT : Fintype.card T ≤ q := by simpa using htq
  have hb (i : T) := hs.cheap i.val (ht i.property)
  have hbp (i : T) := hs.bound i.val (ht i.property)
  have hex : ∃ i, 0 < b i := by
    by_contra! h
    have hh (i : T) : b i = 0 := le_antisymm (h i) (hbp i).1
    have sub : D ⊆ {0} := by
      intro d hd
      obtain ⟨v,hv,_⟩ := hr d hd
      change dot b v = d at hv
      simp [dot,hh] at hv
      exact mem_singleton.mpr hv.symm
    have := hs.large.trans (card_le_card sub)
    rw [card_singleton] at this; omega
  obtain ⟨i₀,hi₀⟩ := hex
  obtain ⟨i,_,hi⟩ := exists_max_image univ b ⟨i₀,mem_univ _⟩
  have hx := hi₀.trans_le (hi _ (mem_univ _))
  let M := (b i).toNat
  have hM : b i = ↑M := by unfold M; omega
  have hMp : 0 < M := by omega
  have hMa : M ≤ a n := by have hh : b i ≤ a n := (hbp i).2; omega
  have hmax (j : T) : |b j| ≤ M := by
    rw [abs_of_nonneg (hbp j).1,← hM]; exact hi _ (mem_univ _)
  let F := (b i:ℝ)⁻¹ • lin b
  have hF : Regular b B F := by
    constructor
    · intro x h
      simp [F,LinearMap.mem_ker.mp (vanishes b B h)]
    intro j
    simp only [F,LinearMap.smul_apply,lin_ax,smul_eq_mul,abs_mul,abs_inv]
    rw [inv_mul_le_iff₀ (abs_pos.mpr (by positivity)),mul_one]
    exact_mod_cast (by rw [hM,abs_of_nonneg (by positivity : (0:ℤ) ≤ M)]; exact hmax j : |b j| ≤ |b i|)
  have hFi : F (axis i) = 1 := by simp [F,lin_ax,inv_mul_cancel₀ (by positivity : (b i:ℝ) ≠ 0)]
  have h₁ : 1 ≤ q*k := Nat.mul_pos hp hk
  have h₂ : q*k ≤ N := by rw [hN]; nlinarith [Nat.mul_le_mul_right (q*k) hp]
  have hbnd : q*(1+3*q*k+3*q*k) ≤ N := by
    rw [hN]; nlinarith [Nat.mul_le_mul_left q h₁]
  have hpos : 0 < N := by omega
  have hlp : 0 < l := by rw [hl]; positivity
  have hl' : 2*q*((q+1)*B) ≤ l := hl.ge
  have hv : 0 < N*M := by positivity
  have hu := Nat.mul_le_mul_left N hMa
  obtain ⟨X,hX,hxc⟩ := boost (b := b) (k := k) hr hF hFi (by simp) hp
    (by unfold B; nlinarith)
  have hlow : m*k ≤ X.card := by rw [hxc]; exact Nat.mul_le_mul_right k hs.large
  by_cases h : ∃ G, Regular b B G ∧ G (axis i) = 0 ∧ G ≠ 0
  · obtain ⟨G,hG,hgi,hgne⟩ := h
    obtain ⟨j,Y,hY,hyj,hy⟩ := normal hG.kill hgne
    have hyi := hy _ hgi
    obtain ⟨U,hU,huc⟩ := boost (k := k) hX hY hyj (by simp [hyi]) hp
      (by unfold B; nlinarith)
    by_cases h₃ : ∃ Z', Regular b B Z' ∧ Z' (axis i) = 0 ∧ Z' (axis j) = 0 ∧ Z' ≠ 0
    · obtain ⟨Z',hZ,hzi,hzj,hzne⟩ := h₃
      obtain ⟨r,R,hR,hrr,hz⟩ := normal hZ.kill hzne
      obtain ⟨V,hV,hvc⟩ := boost (k := k) hU hR hrr
        (by simp [hz _ hzi,hz _ hzj]) hp (by unfold B; nlinarith)
      left
      refine ⟨V,reach_light hV (by unfold B; nlinarith) hT hl' hlp hb,?_⟩
      rw [hvc,huc]
      exact Nat.mul_le_mul_right k (Nat.mul_le_mul_right k hlow)
    push Not at h₃
    obtain ⟨P,_⟩ := buildPlane (b := b) hU hbnd le_rfl hT hl' hlp hb hY hyi
      (j := j) (Or.inl hyj) hMp hM hmax h₃
    have hv' : m*k*k ≤ U.card := huc.symm ▸ Nat.mul_le_mul_right k hlow
    exact Or.inr ⟨_,_,hv,hu,le_trans (Nat.le_mul_of_pos_right _ hk) hv',P,Or.inl hv'⟩
  push Not at h
  have hz : Regular b B 0 := ⟨by simp,by simp⟩
  obtain ⟨P,hP⟩ := buildPlane (b := b) hX (by nlinarith : q*(1+3*q*k) ≤ N)
    le_rfl hT hl' hlp hb hz rfl (j := i) (Or.inr ⟨rfl,rfl⟩) hMp hM hmax
    (fun G hG he _ => h G hG he)
  exact Or.inr ⟨_,_,hv,hu,hlow,P,Or.inr (hP.resolve_left (by simp))⟩


def Block (S : Finset ℤ) (V H M : ℕ) :=
  ∃ X : Finset ℤ, Light S X ∧ Sep X H ∧ M ≤ X.card ∧ ∀ x ∈ X, |x| ≤ 10*(V:ℤ)

theorem sep_count {X : Finset ℤ} {d : ℕ} (hd : 0 < d) (h : Sep X d)
    {A : ℤ} {V : ℕ} (hv : ∀ x ∈ X, A ≤ x ∧ x ≤ A+V) :
    X.card*d ≤ V+d := by
  let f (p : ℤ × ℕ) := p.1+p.2
  have he : Set.MapsTo f ↑(X ×ˢ range d) ↑(Ico A (A+V+d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hh,hi⟩ := mem_product.mp hx
    obtain ⟨h₁,h₂⟩ := hv x hh
    have := mem_range.mp hi
    exact mem_Ico.mpr (by dsimp [f]; omega)
  have hin : Set.InjOn f ↑(X ×ˢ range d) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy heq
    simp only [mem_coe,mem_product,mem_range] at hx hy
    dsimp [f] at heq
    have : x = y := by
      rcases lt_trichotomy x y with h'|h'|h'
      · have := h _ hx.1 _ hy.1 h'; omega
      · exact h'
      have := h _ hy.1 _ hx.1 h'; omega
    simp [this,show i = j by omega]
  have := card_le_card_of_injOn f he hin
  rw [card_product,card_range,Int.card_Ico] at this
  omega

theorem thin {X : Finset ℤ} {h m : ℕ} (hh : 0 < h)
    (hub : ∀ x ∈ X, (X.filter (fun y => |y-x| < h)).card ≤ m) :
    ∃ Y ⊆ X, Sep Y h ∧ X.card ≤ Y.card*m := by
  classical
  obtain ⟨Y,hY⟩ := (X.powerset.filter (fun Y => Sep Y h)).exists_maximal
    ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,by simp [Sep]⟩⟩
  simp only [mem_filter,mem_powerset] at hY
  let B := fun x : ℤ => X.filter fun y => |y-x| < h
  have hs : X ⊆ Y.biUnion B := by
    intro y hy
    by_contra h'
    have hne (x) (hx : x ∈ Y) : (h:ℤ) ≤ |y-x| := le_of_not_gt fun hlt =>
      h' (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hlt⟩⟩)
    have hno : y ∉ Y := fun h => by have hh := hne y h; simp at hh; omega
    apply hY.not_gt ⟨insert_subset hy hY.1.1,?_⟩ (ssubset_insert hno)
    intro i hi j hj he
    rcases mem_insert.mp hi with ei|hi
    · rcases mem_insert.mp hj with ej|hj
      · omega
      have := hne _ hj
      rw [abs_of_neg (by omega : y-j < 0)] at this; omega
    rcases mem_insert.mp hj with ej|hj
    · have := hne _ hi
      rw [abs_of_pos (by omega : 0 < y-i)] at this; omega
    exact hY.1.2 _ hi _ hj he
  refine ⟨Y,hY.1.1,hY.1.2,(card_le_card hs).trans (card_biUnion_le.trans ?_)⟩
  simpa using sum_le_sum (s := Y) (fun x hx => hub x (hY.1.1 hx))


theorem prod_sep {α : Type} {T : Finset α} {f : α → ℤ} {S : Finset ℤ} {V d : ℕ}
    (hin : Set.InjOn f ↑T) (h : ∀ i ∈ T, 2*cost S (f i) ≤ S.card ∧ |f i| ≤ 10*(V:ℤ))
    (hs : ∀ i ∈ T, ∀ j ∈ T, f i < f j → f i + d ≤ f j) : Block S V d T.card := by
  refine ⟨T.image f,?_,?_,(card_image_of_injOn hin).ge,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (h i hi).1
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hs i hi j hj
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (h i hi).2

namespace Plane
variable {N V C : ℕ} {S : Finset ℤ} (P : Plane S N V C)
theorem sub {x y x' y'} (p : P.G x y) (q : P.G x' y') :
    P.G (x-x') (y-y') := by
  simpa [sub_eq_add_neg] using P.add p (P.mul q (-1))

theorem prog {d l : ℕ} (hd : 0 < d) (hl : d*l ≤ V)
    (hg : ∀ i : ℕ, i < l → ∃ y, P.G ((i:ℤ)*d) y ∧ |y| ≤ 10*(N:ℝ)) :
    Block S (d*l) d l := by
  let f (i : ℕ) := (i:ℤ)*d
  suffices Block S (d*l) d (range l).card by simpa
  refine prod_sep (f := f) ?_ ?_ ?_
  · intro i _ j _ he
    exact_mod_cast mul_right_cancel₀ (by positivity : (d:ℤ) ≠ 0) he
  · intro i hi
    obtain ⟨y,hy,hy'⟩ := hg _ (mem_range.mp hi)
    have hv : |f i| ≤ ↑(d*l:ℕ) := by
      unfold f
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left d (mem_range.mp hi).le : i*d ≤ d*l)
    exact ⟨P.small hy (by omega) hy',by omega⟩
  intro i _ j _ he
  unfold f at *
  have hh : (i:ℤ) < j := (mul_lt_mul_iff_left₀ (by positivity : (0:ℤ) < d)).mp he
  nlinarith [mul_le_mul_of_nonneg_right (by omega : (i:ℤ)+1 ≤ j) (by positivity : (0:ℤ) ≤ d)]


def Narrow (P : Plane S N V C) (d : ℕ) :=
  ∀ x y, P.G x y → |y| ≤ 2*(N:ℝ) → 0 < x → (d:ℤ) ≤ x

theorem space {d : ℕ} (hmin : P.Narrow d) {X : Finset ℤ}
    (hin : ∀ x ∈ X, ∃ y, P.G x y ∧ |y| ≤ N) : Sep X d := by
  intro x hx z hz he
  obtain ⟨y,hy,hy'⟩ := hin x hx
  obtain ⟨u,hu,hu'⟩ := hin z hz
  have hh := hmin _ _ (P.sub hu hy)
    ((abs_sub _ _).trans (by linarith)) (by omega)
  omega

theorem point_space {d : ℕ} (hmin : P.Narrow d) : Sep P.points d :=
  P.space hmin (fun x hx => (P.inside x hx).2)

theorem point_light : Light S P.points := by
  intro x hx
  obtain ⟨hx,y,hy,hy'⟩ := P.inside x hx
  exact P.small hy (by omega) (by linarith [abs_nonneg y])

theorem volume {d : ℕ} (hd : 0 < d) (hmin : P.Narrow d) (hdv : d ≤ V) :
    C*d ≤ 3*V := by
  have hh := sep_count hd (P.point_space hmin) (A := -(V:ℤ)) (V := 2*V) (fun x hx => by
    have := abs_le.mp (P.inside x hx).1; omega)
  exact (Nat.mul_le_mul_right d P.count).trans (by omega)

theorem strip {d H l : ℕ} {t : ℝ} (hd : 0 < d) (ht : t ≠ 0)
    (hmin : P.Narrow d) (hl : 2*(N:ℝ) ≤ 2*l*|t|) (hpos : 0 < l) (hh : 0 < H)
    (hdet : ∀ x y, P.G x y → |y| ≤ 2*(N:ℝ) → 0 < x →
      (x:ℝ)*t ≠ y*d → (H:ℤ) ≤ x) :
    ∃ F, C ≤ F*(5*l) ∧ Block S V H F := by
  have aux {x z : ℤ} (hx : x ∈ P.points) (hz : z ∈ P.points)
      (he : x < z) (hs : z-x < H) : z-x ≤ ↑(2*l*d:ℕ) := by
    obtain ⟨y,hy,hy'⟩ := (P.inside x hx).2
    obtain ⟨u,hu,hu'⟩ := (P.inside z hz).2
    have h₁ : |u-y| ≤ 2*(N:ℝ) := (abs_sub _ _).trans (by linarith)
    have heq : ((z-x:ℤ):ℝ)*t = (u-y)*d := by
      by_contra h
      exact hs.not_ge (hdet _ _ (P.sub hu hy) h₁ (by omega) h)
    have := congrArg abs heq
    rw [abs_mul,abs_mul,abs_of_nonneg (by exact_mod_cast (show 0 ≤ z-x by omega) :
      (0:ℝ) ≤ ↑(z-x:ℤ)),abs_of_nonneg (by positivity : (0:ℝ) ≤ d)] at this
    have h' := mul_le_mul_of_nonneg_right (h₁.trans hl) (Nat.cast_nonneg (α := ℝ) d)
    have : ((z-x:ℤ):ℝ) ≤ 2*l*d := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr ht)
      linarith
    exact_mod_cast this
  have near (x) (hx : x ∈ P.points) :
      (P.points.filter fun z => |z-x| < H).card ≤ 5*l := by
    let U := P.points.filter fun z => |z-x| < H
    have hu : U ⊆ P.points := filter_subset _ _
    have hb : ∀ z ∈ U, x-↑(2*l*d:ℕ) ≤ z ∧ z ≤ x-↑(2*l*d:ℕ)+↑(4*l*d:ℕ) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      have he := abs_lt.mp he
      have : 4*l*d = 2*l*d + 2*l*d := by ring
      rcases lt_trichotomy x z with h|h|h
      · have := aux hx hz h (by omega); omega
      · omega
      have := aux hz hx h (by omega); omega
    have hs : Sep U d := fun _ hi _ hj => P.point_space hmin _ (hu hi) _ (hu hj)
    apply Nat.le_of_mul_le_mul_right _ hd
    exact (sep_count hd hs hb).trans (by nlinarith)
  obtain ⟨Y,hy,hsep,hc⟩ := thin hh near
  exact ⟨Y.card,P.count.trans hc,Y,fun z hz => P.point_light _ (hy hz),hsep,le_rfl,
    fun x hx => by have := (P.inside x (hy hx)).1; omega⟩


/-- 沿第二个方向走一步后，用第一个方向的整数倍抵消纵坐标的漂移。
行列式非零保证不同的参数对给出不同的点。 -/
theorem rectangle {d H l : ℕ} {t y : ℝ}
    (hmin : P.Narrow d) (hd : P.G d t) (ht : t ≠ 0) (hy : P.G H y)
    (hdet : (H:ℝ)*t ≠ y*d) (hyp : |y| ≤ 2*(N:ℝ))
    (hl₁ : (l:ℝ)*|t| ≤ 2*N) (hl₂ : 2*(N:ℝ) ≤ 2*l*|t|)
    (hdv : d*l ≤ V) (hh : 0 < H)
    (hvert : ∀ u, P.G 0 u → |u| ≤ 2*(N:ℝ) → u = 0) (hl : 0 < l)
    (hdir : ∀ x z, P.G x z → |z| ≤ 2*(N:ℝ) → 0 < x →
      (x:ℝ)*t ≠ z*d → (H:ℤ) ≤ x) :
    ∃ M F, V*l ≤ M*max H (d*l) ∧ Block S V d M ∧ M ≤ F*(5*l) ∧ Block S V H F := by
  let r := V / max H (d*l)
  let T := range (r+1) ×ˢ range l
  let k (p : ℕ × ℕ) : ℤ := (p.2:ℤ) - ⌊(p.1:ℝ)*y/t⌋
  let f (p : ℕ × ℕ) := (p.1:ℤ)*H + k p*d
  let g (p : ℕ × ℕ) := (p.1:ℝ)*y + (k p:ℝ)*t
  have hg (p) : P.G (f p) (g p) := by
    simpa [f,g] using P.add (P.mul hy p.1) (P.mul hd (k p))
  have height (p) (hp : p ∈ T) : 0 ≤ g p / t ∧ g p / t ≤ l := by
    have hh : g p/t = (p.1:ℝ)*y/t + (k p:ℝ) := by
      unfold g; rw [add_div,mul_div_cancel_right₀ _ ht]
    rw [hh]
    have h₁ := Int.floor_le ((p.1:ℝ)*y/t)
    have h₂ := Int.lt_floor_add_one ((p.1:ℝ)*y/t)
    have h₃ : (p.2:ℝ)+1 ≤ l := by exact_mod_cast (mem_range.mp (mem_product.mp hp).2)
    unfold k
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have diff (p) (hp : p ∈ T) (q) (hq : q ∈ T) : |g p-g q| ≤ 2*(N:ℝ) := by
    have h₁ := height p hp
    have h₂ := height q hq
    have h : |(g p-g q)/t| ≤ l := by
      rw [sub_div,abs_le]; constructor <;> linarith
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht)] at h
    exact h.trans hl₁
  have lim (p) (hp : p ∈ T) : 2*cost S (f p) ≤ S.card ∧ |f p| ≤ 10*(V:ℤ) := by
    have hi := height p hp
    have hh : |g p| ≤ 2*(N:ℝ) := by
      have hv := (abs_of_nonneg hi.1).le.trans hi.2
      rw [abs_div,div_le_iff₀ (abs_pos.mpr ht)] at hv
      exact hv.trans hl₁
    have hr : p.1*max H (d*l) ≤ V := (Nat.mul_le_mul_right _
      (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp).1))).trans (Nat.div_mul_le_self _ _)
    have hH := (Nat.mul_le_mul_left p.1 (le_max_left H (d*l))).trans hr
    have hl := (Nat.mul_le_mul_left p.1 (le_max_right H (d*l))).trans hr
    have hk : |(k p:ℝ)| ≤ (l:ℝ) + p.1*(2*l:ℝ) := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr ht)
      rw [← abs_mul,show (k p:ℝ)*t = g p - p.1*y by unfold g; ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1),add_mul,mul_assoc (p.1:ℝ)]
      apply add_le_add
      · have hv := (abs_of_nonneg hi.1).le.trans hi.2
        rwa [abs_div,div_le_iff₀ (abs_pos.mpr ht)] at hv
      exact mul_le_mul_of_nonneg_left (hyp.trans hl₂) (by positivity)
    have hk' : |k p| ≤ (l:ℤ)+p.1*(2*l:ℤ) := by exact_mod_cast hk
    have hb : |f p| ≤ 10*(V:ℤ) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
        abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
      have h₁ : (p.1:ℤ)*H ≤ V := by exact_mod_cast hH
      have h₂ : (p.1:ℤ)*(d*l) ≤ V := by exact_mod_cast hl
      have h₃ : (d:ℤ)*l ≤ V := by exact_mod_cast hdv
      nlinarith [mul_le_mul_of_nonneg_right hk' (Int.natCast_nonneg d)]
    exact ⟨P.small (hg p) hb (by linarith [abs_nonneg (g p)]),hb⟩
  have hin : Set.InjOn f ↑T := by
    intro p hp q hq he
    have hh := P.sub (hg p) (hg q)
    rw [he,sub_self] at hh
    have hu := hvert _ hh (diff p hp q hq)
    have hex : (p.1:ℝ)*H + (k p:ℝ)*d = (q.1:ℝ)*H + (k q:ℝ)*d := by
      unfold f at he; exact_mod_cast he
    unfold g at hu
    have hj : ((p.1:ℝ)-q.1)*((H:ℝ)*t-y*d) = 0 := by
      linear_combination t*hex - (d:ℝ)*hu
    have h₁ : p.1 = q.1 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (sub_ne_zero.mpr hdet))
    rw [h₁,add_sub_add_left_eq_sub] at hu
    have he' : k p = k q := by
      exact_mod_cast mul_right_cancel₀ ht (sub_eq_zero.mp hu)
    unfold k at he'
    rw [h₁] at he'
    exact Prod.ext h₁ (by omega)
  have hf0 (i) (hi : i ∈ range (r+1)) : (i,0) ∈ T :=
    mem_product.mpr ⟨hi,mem_range.mpr hl⟩
  have hbig : Block S V H (r+1) := by
    suffices Block S V H (range (r+1)).card by simpa
    refine prod_sep (f := fun i => f (i,0)) ?_ (fun i hi => lim _ (hf0 i hi)) ?_
    · intro i hi j hj he
      exact congrArg Prod.fst (hin (hf0 i hi) (hf0 j hj) he)
    intro i hi j hj he
    have hne : j ≠ i := fun h => he.ne (by rw [h])
    have hh := hdir _ _ (P.sub (hg (j,0)) (hg (i,0)))
      (diff _ (hf0 _ hj) _ (hf0 _ hi)) (by omega)
    have hdet' : ((f (j,0)-f (i,0):ℤ):ℝ)*t ≠ (g (j,0)-g (i,0))*d := by
      unfold f g
      push_cast
      intro ee
      apply (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne : (j:ℝ) ≠ i)) (sub_ne_zero.mpr hdet))
      linear_combination ee
    have := hh hdet'
    omega
  refine ⟨T.card,r+1,?_,prod_sep hin lim ?_,?_,hbig⟩
  · have hr : V < (r+1)*max H (d*l) := by
      have := Nat.mod_lt V (show 0 < max H (d*l) by omega)
      have h := Nat.mod_add_div V (max H (d*l))
      unfold r
      rw [add_mul,one_mul,mul_comm]; omega
    simp only [T,card_product,card_range]
    nlinarith [Nat.mul_le_mul_right l hr.le]
  · intro p hp q hq h
    have := hmin _ _ (P.sub (hg q) (hg p)) (diff q hq p hp) (by omega)
    omega
  simp only [T,card_product,card_range]
  exact Nat.mul_le_mul_left _ (by omega)


def Single (S : Finset ℤ) (V W : ℕ) := ∃ d l : ℕ,
  0 < d ∧ 0 < l ∧ W ≤ 6*l ∧ d*l ≤ V ∧ Block S (d*l) d l

def Double (S : Finset ℤ) (V W : ℕ) := ∃ d l H F M : ℕ,
  0 < d ∧ 0 < l ∧ 0 < H ∧ H ≤ V ∧
  M ≤ F*(5*l) ∧ W ≤ M ∧ V*l ≤ M*max H (d*l) ∧ d*l ≤ V ∧
  Block S (d*l) d l ∧ Block S V d M ∧ Block S V H F

theorem one {W d : ℕ} (hw : W ≤ C) (hd : 0 < d) (hdv : d ≤ V) (hmin : P.Narrow d)
    (h : ∀ i : ℕ, i*d ≤ V → ∃ y, P.G ((i:ℤ)*d) y ∧ |y| ≤ 10*(N:ℝ)) : Single S V W := by
  have hl := Nat.mul_div_le V d
  have hlp := (Nat.div_pos hdv hd)
  refine ⟨d,V/d,hd,hlp,?_,hl,P.prog hd hl ?_⟩
  · have hh := P.volume hd hmin hdv
    have h₁ := Nat.mod_add_div V d
    have h₂ := Nat.mod_lt V hd
    apply Nat.le_of_mul_le_mul_right _ hd
    nlinarith [Nat.mul_le_mul_right d hw,Nat.mul_le_mul_left d hlp]
  exact fun i hi => h i ((Nat.mul_le_mul_right d hi.le).trans (Nat.div_mul_le_self _ _))

theorem split {W R : ℕ} (hN : 0 < N) (hv : 0 < V)
    (hw : W ≤ C) (hr : R ≤ C ∨ ∀ x y, P.G x y → y = 0) :
    Single S V W ∨ Double S V R := by
  classical
  have he : ∃ d : ℕ, 0 < d ∧ ∃ t : ℝ, P.G d t ∧ |t| ≤ 2*(N:ℝ) :=
    ⟨V,hv,0,P.far,by simp⟩
  let d := Nat.find he
  obtain ⟨hd,t,ht,ht'⟩ := Nat.find_spec he
  change 0 < d at hd
  change P.G d t at ht
  have hdv : d ≤ V := Nat.find_min' he ⟨hv,0,P.far,by simp⟩
  have hmin : P.Narrow d := by
    intro x y h hy hx
    have : d ≤ x.toNat := Nat.find_min' he ⟨by omega,y,by simpa [hx.le],hy⟩
    omega
  by_cases hvert : ∃ u, P.G 0 u ∧ |u| ≤ 2*(N:ℝ) ∧ u ≠ 0
  · obtain ⟨u,hu,hu',hu₀⟩ := hvert
    left
    apply P.one hw hd hdv hmin
    intro i _
    let k := ⌊(i:ℝ)*t/u⌋
    have hh := P.sub (P.mul ht i) (P.mul hu k)
    simp only [mul_zero,sub_zero,Int.cast_natCast] at hh
    refine ⟨_,hh,?_⟩
    have hf : |(i:ℝ)*t/u - k| ≤ 1 := by
      unfold k
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one ((i:ℝ)*t/u)]
    rw [show (i:ℝ)*t - k*u = ((i:ℝ)*t/u-k)*u by
      rw [sub_mul,div_mul_cancel₀ _ hu₀],abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (by linarith [abs_nonneg u])
  push Not at hvert
  by_cases hfat : (V:ℝ)*|t| ≤ 2*N*d
  · left
    apply P.one hw hd hdv hmin
    intro i hi
    refine ⟨_,P.mul ht i,?_⟩
    rw [Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<d)
    have hi' : (i:ℝ)*d ≤ V := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg t),show 0 ≤ (N:ℝ)*d by positivity]
  have ht0 : t ≠ 0 := fun h => hfat (by simp [h]; positivity)
  have hR := hr.resolve_right (fun h => ht0 (h _ _ ht))
  let l := ⌊2*(N:ℝ)/|t|⌋₊
  have hl : 0 < l := Nat.floor_pos.mpr ((one_le_div (abs_pos.mpr ht0)).mpr ht')
  have hl' : (l:ℝ)*|t| ≤ 2*N := (le_div_iff₀ (abs_pos.mpr ht0)).mp
    (Nat.floor_le (by positivity))
  have hl₂ : 2*(N:ℝ) ≤ 2*l*|t| := (div_le_iff₀ (abs_pos.mpr ht0)).mp
    ((Nat.lt_floor_add_one _).le.trans (by
      change (l:ℝ)+1 ≤ 2*l; linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]))
  have hlv : d*l ≤ V := by
    have : (d:ℝ)*l ≤ V := le_of_mul_le_mul_right (by
      linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) d)]) (abs_pos.mpr ht0)
    exact_mod_cast this
  have hprog : Block S (d*l) d l := by
    apply P.prog hd hlv
    intro i hi
    refine ⟨_,P.mul ht i,?_⟩
    rw [Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le : (i:ℝ) ≤ l)
      (abs_nonneg _)).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hfar : (V:ℝ)*t ≠ (0:ℝ)*d := by simp [ht0,hv.ne']
  have he' : ∃ H : ℕ, 0 < H ∧ ∃ y, P.G H y ∧ |y| ≤ 2*(N:ℝ) ∧ (H:ℝ)*t ≠ y*d :=
    ⟨V,hv,0,P.far,by simp,hfar⟩
  let H := Nat.find he'
  obtain ⟨hh,y,hy,hyp,hdet⟩ := Nat.find_spec he'
  have hv' : H ≤ V := Nat.find_min' he' ⟨hv,0,P.far,by simp,hfar⟩
  have hdir : ∀ x z, P.G x z → |z| ≤ 2*(N:ℝ) → 0 < x →
      (x:ℝ)*t ≠ z*d → (H:ℤ) ≤ x := by
    intro x z hx hz hx' hne
    have h : H ≤ x.toNat := Nat.find_min' he' ⟨by omega,z,by simpa [hx'.le],hz,
      by rw [← Int.cast_natCast,Int.toNat_of_nonneg hx'.le]; exact hne⟩
    omega
  obtain ⟨M,J,hM,hM',hJ,hJ'⟩ := P.rectangle hmin ht ht0 hy hdet hyp hl' hl₂ hlv hh hvert hl hdir
  right
  rcases le_total C M with h|h
  · exact ⟨d,l,H,J,M,hd,hl,hh,hv',hJ,hR.trans h,hM,hlv,hprog,hM',hJ'⟩
  obtain ⟨F,hF,hB⟩ := P.strip hd ht0 hmin hl₂ hl hh hdir
  refine ⟨d,l,H,F,C,hd,hl,hh,hv',hF,hR,hM.trans (Nat.mul_le_mul_right _ h),hlv,hprog,?_,hB⟩
  exact ⟨P.points,P.point_light,P.point_space hmin,P.count,
    fun x hx => by have := (P.inside x hx).1; omega⟩

end Plane


/- 指数比较。`v` 表示跨度的指数，`d` 表示最小间距的指数，`x` 表示点数的指数。
在等差数列情形可用 `v = x + d`，而一般点集只保证 `x + d ≤ v`。 -/

abbrev NR (w : Scale) (f : ℕ → ℕ) (d : ℝ) := Rate w (fun n => (f n:ℝ)) d

theorem nle {x y : ℝ} {f g : ℕ → ℕ} (hf : NR w f x) (hg : NR w g y)
    (h : ∀ᶠ n in w.l.toFilter, f n ≤ g n) : x ≤ y :=
  hf.le hg (h.mono (fun _ he => Nat.cast_le.mpr he))

theorem nmul {x y : ℝ} {f g : ℕ → ℕ} (hf : NR w f x) (hg : NR w g y) :
    NR w (fun n => f n*g n) (x+y) := by simpa [NR] using hf.mul hg

theorem nc {k : ℕ} (w : Scale) (hk : 0 < k) : NR w (fun _ => k) 0 :=
  Rate.const w (Nat.cast_pos.mpr hk)

theorem nrpow {k : ℕ} : NR w (fun i => i^k) (k:ℝ) := by
  simpa [NR] using ((Rate.base w).pow (k:ℝ))

theorem extractN {x : ℝ} {f g : ℕ → ℕ} (hf : NR w f x)
    (h : ∀ᶠ i in w.l.toFilter, 0 < g i ∧ g i ≤ f i) :
    ∃ d, NR w g d ∧ 0 ≤ d ∧ d ≤ x :=
  (Rate.const w zero_lt_one).extract hf (h.mono fun n hn =>
    ⟨by exact_mod_cast (show 1 ≤ g n from hn.1),Nat.cast_le.mpr hn.2⟩)

theorem Block.gap {S : Finset ℤ} {V H M : ℕ} (h : Block S V H M) (hp : 0 < H) :
    M*H ≤ 20*V+H := by
  obtain ⟨X,_,hs,hc,hb⟩ := h
  exact (Nat.mul_le_mul_right _ hc).trans (sep_count hp hs (A := -10*(V:ℤ))
    (by intro x hx; have := abs_le.mp (hb x hx); omega))

structure Scene (a : ℕ → ℕ) (c u : ℝ) (w : Scale) (S : ℕ → Finset ℤ)
    (m : ℕ → ℕ) : Prop extends Model a c u w where
  size : NR w m 1
  rep : ∀ᶠ n in w.l.toFilter, (S n).Nonempty ∧ Realized a (Ico (2*m n) n) (S n) ∧ 2*m n ≤ n

variable {m V D L : ℕ → ℕ} {S : ℕ → Finset ℤ} {v d x : ℝ}

set_option maxHeartbeats 600000 in
theorem Scene.bounds (h : Scene a c u w S m) (hv : NR w V v) (hd : NR w D d)
    (hx : NR w L x)
    (hb : ∀ᶠ n in w.l.toFilter, D n ≤ V n ∧ Block (S n) (V n) (D n) (L n))
    (hv' : v ≤ c+2) (_hx' : 0 ≤ x) (hd' : 0 ≤ d) :
    x+d ≤ v ∧ (v ≤ x+d → x ≤ (c+1-(c+2)*(u/c))*d) ∧
    (2 ≤ x → x + (u/c)*d ≤ u ∧ (c+2)*(x+(u/c)*d) ≤ (c+1)*v) := by
  have hh : x+d ≤ v := by
    have := nle (nmul hx hd) (nmul (nc w (by decide : 0 < 21)) hv) (by
      filter_upwards [hb,hd.1] with n hn hp
      have := hn.2.gap (Nat.cast_pos.mp hp)
      have := hn.1; omega)
    linarith
  have hc := h.clo
  have hu := h.nonneg
  have hu' := h.limit
  have huc : 0 ≤ u/c := div_nonneg hu (by linarith)
  have hcu : c*(u/c) = u := mul_div_cancel₀ _ (by linarith)
  have hmu : 2 ≤ c*(c+1-(c+2)*(u/c)) := by
    linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ c+2 by linarith),
      congrArg (fun y : ℝ => (c+2)*y) hcu]
  have hmu' : 0 ≤ c+1-(c+2)*(u/c) := nonneg_of_mul_nonneg_right (by linarith) (by linarith : 0 < c)
  refine ⟨hh,?_⟩
  by_cases hz : v ≤ 0
  · exact ⟨fun _ => by nlinarith,fun hh => by linarith⟩
  let p := v/(c+2)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hp' : p ≤ 1 := (div_le_one (by linarith)).mpr hv'
  have hvp : p*(c+2) = v := div_mul_cancel₀ _ (by linarith)
  have step (j : ℝ) (hj : 0 < j) (hj' : j < 1) :
      x + min (u*j) (u/c*d) + j ≤ u+1 ∧
        (j < p → x + min (u*j) (u/c*d) + j ≤ v) := by
    let b (n : ℕ) := ⌊(n:ℝ)^j⌋₊
    have hr : NR w b j := Rate.round hj
    have hm : ∀ᶠ n in w.l.toFilter, b n ≤ m n :=
      (hr.lt h.size hj').mono fun _ h => (Nat.cast_lt.mp h).le
    obtain ⟨E,e,he,hmin,he'⟩ := h.toModel.layer hr hd (by
      filter_upwards [hm,h.rep] with n hn ht; have := ht.2.2; omega)
    have hpad : ∀ᶠ n in w.l.toFilter,
        L n*(E n).card*b n ≤ 2*Z a n ∧
        L n*(E n).card*b n ≤ 2*(2*(10*V n)+tot a (2*b n)+1) := by
      filter_upwards [hb,he',hm,h.rep] with n hn hE hbm hrep
      obtain ⟨X,hX,hsep,hL,hx⟩ := hn.2
      have hpair := pad h.good ⟨hrep.1,hrep.2.1⟩ hX hsep hE hbm hrep.2.2 (10*V n)
        (by intro z hz; have := abs_le.mp (hx z hz); omega)
      have hh := Nat.mul_le_mul_right (b n) (Nat.mul_le_mul_right (E n).card hL)
      exact ⟨hh.trans hpair.1,hh.trans hpair.2⟩
    have hh := nmul (nmul hx (show NR w (fun n => (E n).card) e from he)) hr
    constructor
    · have := nle hh (nmul (nc w (by decide : 0 < 2)) h.rate)
        (hpad.mono fun _ hh => hh.1)
      linarith
    intro hjp
    have ht := nmul (nc w (by decide : 0 < 2)) hr
    have h1 := (ht.pow (c+2)).lt hv (by nlinarith)
    have h2 := (ht.natUp (by linarith)).eventually h.cap
    have h3 := nle hh (nmul (nc w (by decide : 0 < 44)) hv) (by
      filter_upwards [hpad,h1,h2,hv.1,ht.1] with n hn hlt hcap hn' ht'
      have hle : (tot a (2*b n):ℝ) ≤ (↑(2*b n:ℕ):ℝ)^(c+2) := by
        have hle : tot a (2*b n) ≤ 2*b n*a (2*b n) := by
          simpa [tot] using sum_le_sum (s := range (2*b n)) (f := a) (g := fun _ => a (2*b n))
            (fun i hi => h.inc.monotone (mem_range.mp hi).le)
        rw [show c+2 = c+1+1 by ring,Real.rpow_add_one ht'.ne',mul_comm (_ ^ (c+1):ℝ)]
        exact (show (tot a (2*b n):ℝ) ≤ (↑(2*b n:ℕ):ℝ)*a (2*b n) by exact_mod_cast hle).trans
          (mul_le_mul_of_nonneg_left hcap ht'.le)
      have hlt' := Nat.cast_lt.mp (hle.trans_lt hlt)
      omega)
    linarith
  have g : x + min (u*1) (u/c*d) + 1 ≤ u+1 := by
    apply le_of_tendsto (x := 𝓝[<] (1:ℝ))
      (f := fun j => x + min (u*j) (u/c*d) + j)
      ((show Continuous (fun j : ℝ => x + min (u*j) (u/c*d) + j) by fun_prop).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
      with j hj hj'
    exact (step j hj' hj).1
  have r : x + min (u*p) (u/c*d) + p ≤ v := by
    apply le_of_tendsto (x := 𝓝[<] p)
      (f := fun j => x + min (u*j) (u/c*d) + j)
      ((show Continuous (fun j : ℝ => x + min (u*j) (u/c*d) + j) by fun_prop).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hp).filter_mono nhdsWithin_le_nhds] with j hj hj'
    exact (step j hj' (lt_of_lt_of_le hj hp')).2 hj
  by_cases hdc : d ≤ c*p
  · have hle : u/c*d ≤ u*p := by
      nlinarith [mul_le_mul_of_nonneg_left hdc huc,congrArg (fun z : ℝ => z*p) hcu]
    rw [min_eq_right hle] at r
    rw [min_eq_right (hle.trans (mul_le_mul_of_nonneg_left hp' hu))] at g
    have htot : (c+2)*(x+u/c*d) ≤ (c+1)*v := by
      nlinarith only [mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ c+2),hvp]
    exact ⟨fun he => by linarith only [htot,mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ c+1)],
      fun _ => ⟨by linarith,htot⟩⟩
  · have hx2 : x < 2*p := by linarith only [hdc,hh,hvp]
    refine ⟨fun _ => ?_,fun h => by linarith⟩
    nlinarith only [hx2,mul_le_mul_of_nonneg_right hmu hp.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge hdc) hmu']


theorem mu_pos (h : Model a c u w) :
    0 < c+1-(c+2)*(u/c) := by
  have hc := h.clo
  have hh : c*(u/c) = u := mul_div_cancel₀ _ (by linarith)
  apply pos_of_mul_pos_right _ (show 0 ≤ c by linarith)
  linarith [mul_le_mul_of_nonneg_left h.limit (show 0 ≤ c+2 by linarith),
    congrArg (fun z : ℝ => z*(c+2)) hh]

theorem quad (h : Model a c u w) :
    (c+1-(c+2)*(u/c))*(u-2) < 2*(u/c) := by
  have hc := h.clo
  have hh : c*(u/c) = u := mul_div_cancel₀ _ (by linarith)
  have he : c^2-5*c+2 < 0 := by
    have hu := h.chi
    unfold c₀ at hu
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ c)
  have hsq := mul_nonneg (show 0 ≤ c+2 by linarith) (sq_nonneg (u-(c+1)/2))
  have hn := mul_neg_of_pos_of_neg (by linarith : 0 < c+1) he
  linarith only [hsq,hn,congrArg (fun z : ℝ => ((c+2)*(u-2)+2)*z) hh]

theorem single_impossible (h : Model a c u w) {x d : ℝ}
    (h2 : 2 ≤ x) (_hd : 0 ≤ d) (h₁ : x ≤ (c+1-(c+2)*(u/c))*d)
    (h₂ : x+u/c*d ≤ u) : False := by
  have ht := div_nonneg h.nonneg (by linarith [h.clo] : 0 ≤ c)
  have hm := mu_pos h
  linarith only [quad h, mul_le_mul_of_nonneg_left (by linarith : 2 ≤ (c+1-(c+2)*(u/c))*d) ht,
    mul_le_mul_of_nonneg_left (by linarith : u/c*d ≤ u-2) hm.le]

theorem double_impossible (h : Model a c u w) {y f l m : ℝ}
    (hm : 3 ≤ m) (hd : 0 ≤ d) (_hy : 0 ≤ y)
    (hfm : m ≤ f+l) (hv : v+l ≤ m+max y (d+l))
    (hl : l ≤ (c+1-(c+2)*(u/c))*d)
    (h₁ : m+(u/c)*d ≤ u ∧ (c+2)*(m+(u/c)*d) ≤ (c+1)*v)
    (h₂ : 2 ≤ f → f+(u/c)*y ≤ u ∧ (c+2)*(f+(u/c)*y) ≤ (c+1)*v) : False := by
  have hc := h.clo
  let t := u/c
  let r := c+1-(c+2)*t
  have hr : 0 < r := mu_pos h
  have he : c*t = u := mul_div_cancel₀ _ (by linarith)
  have h3 : 3 ≤ u := le_trans hm (le_trans
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg h.nonneg (by linarith)) hd)) h₁.1)
  have hc' : c < 4.57 := by
    have hu := h.chi
    unfold c₀ at hu
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  have ht : 0.65 ≤ t := by nlinarith [show 0 ≤ t from div_nonneg h.nonneg (by linarith)]
  have hsum : r+t ≤ 2-1.2*(u-3) := by
    unfold r
    have hh : c*t ≤ 4.57*t := by nlinarith
    nlinarith
  have hu := h.limit
  change l ≤ r*d at hl
  have htd : t*d ≤ u-3 := by unfold t; linarith [h₁.1]
  have htl : t*l ≤ r*(u-3) := by
    linarith only [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_left htd hr.le]
  have hl1 : l ≤ 1 := by
    by_contra! hl'
    nlinarith only [htl,mul_le_mul_of_nonneg_left hl'.le (by linarith : 0 ≤ t),ht,
      mul_le_mul_of_nonneg_right (by linarith : r ≤ 1.35-1.2*(u-3)) (by linarith : 0 ≤ u-3),
      sq_nonneg ((u-3)-9/16)]
  obtain ⟨hf₁,hf₂⟩ := h₂ (by linarith)
  rcases max_choice y (d+l) with hmax|hmax <;> rw [hmax] at hv
  · have hfy : m-l ≤ r*y := by
      unfold r t
      linarith only [hf₂,mul_le_mul_of_nonneg_left hv (show 0 ≤ c+1 by linarith),
        mul_le_mul_of_nonneg_left hfm (show 0 ≤ c+2 by linarith)]
    have h' : (r+t)*(3-l) ≤ r*u := by
      have hl' : 3-l+t*y ≤ u := by unfold t; linarith
      linarith only [mul_le_mul_of_nonneg_left hl' hr.le,
        mul_le_mul_of_nonneg_left (show 3-l ≤ r*y by linarith) (show 0 ≤ t by linarith)]
    have hg : u*t^2 ≤ (r+t)^2*(u-3) := by
      linarith only [mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ t),
        mul_le_mul_of_nonneg_left htl (by linarith : 0 ≤ r+t)]
    have hle : (r+t)^2*(u-3) ≤ (2-1.2*(u-3))^2*(u-3) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hsum _) (by linarith)
    have hsq : 1 < u*t^2 := by
      nlinarith only [h3,mul_le_mul_of_nonneg_left (show (0.65:ℝ)^2 ≤ t^2 by nlinarith) (show 0 ≤ u by linarith)]
    linarith only [hsq,hg,hle,mul_nonneg (sq_nonneg (u-3-5/9))
      (show 0 ≤ 20/9-(u-3) by linarith)]
  · exact single_impossible h (by linarith : 2 ≤ m) hd (by
      linarith only [h₁.2,mul_le_mul_of_nonneg_left hv (show 0 ≤ c+1 by linarith)]) h₁.1


theorem Scene.noSingle (h : Scene a c u w S m) {W : ℕ → ℕ}
    (hV : NR w V v) (hv : v ≤ c+2) (hW : NR w W 2)
    (bad : ∀ᶠ n in w.l.toFilter, Plane.Single (S n) (V n) (W n)) : False := by
  choose! D L H using fun n (hn : Plane.Single (S n) (V n) (W n)) => hn
  have he := bad.mono fun n hn => H n hn
  obtain ⟨d,hd,hd₀,_⟩ := extractN (g := D) hV (by
    filter_upwards [he] with n hn
    exact ⟨hn.1,(Nat.le_mul_of_pos_right _ hn.2.1).trans hn.2.2.2.1⟩)
  obtain ⟨x,hx,hx₀,_⟩ := extractN (g := L) hV (by
    filter_upwards [he] with n hn
    exact ⟨hn.2.1,(Nat.le_mul_of_pos_left _ hn.1).trans hn.2.2.2.1⟩)
  have h2 : 2 ≤ x := by
    have := nle hW (nmul (nc w (by decide : 0 < 6)) hx) (he.mono fun _ hn => hn.2.2.1)
    linarith
  have hv' := (nle (nmul hd hx) hV (he.mono fun _ hn => hn.2.2.2.1)).trans hv
  obtain ⟨_,h₁,h₂⟩ := h.bounds (nmul hd hx) hd hx (he.mono fun n hn =>
    ⟨Nat.le_mul_of_pos_right _ hn.2.1,hn.2.2.2.2⟩) hv' hx₀ hd₀
  exact single_impossible h.toModel h2 hd₀ (h₁ (by linarith)) (h₂ h2).1

theorem Block.size {S : Finset ℤ} {V H M : ℕ} (h : Block S V H M) (hv : 0 < V) :
    M ≤ 21*V := by
  obtain ⟨X,_,_,hc,hb⟩ := h
  have sub : X ⊆ Icc (-10*(V:ℤ)) (10*(V:ℤ)) := fun x hx => mem_Icc.mpr (by
    have := abs_le.mp (hb x hx); omega)
  have := hc.trans (card_le_card sub)
  rw [Int.card_Icc] at this
  omega

theorem Scene.noDouble (h : Scene a c u w S m) {W : ℕ → ℕ}
    (hV : NR w V v) (hv : v ≤ c+2) (hW : NR w W 3)
    (bad : ∀ᶠ n in w.l.toFilter, Plane.Double (S n) (V n) (W n)) : False := by
  choose! D L H F M he using fun n (hn : Plane.Double (S n) (V n) (W n)) => hn
  have hs := bad.mono fun n hn => he n hn
  have hp : ∀ᶠ n in w.l.toFilter, 0 < D n ∧ 0 < L n ∧ 0 < H n ∧ 0 < F n ∧
      0 < M n ∧ D n ≤ V n ∧ L n ≤ V n := by
    filter_upwards [hs,hW.1] with i hi hi'
    obtain ⟨hd,hl,hh,_,hf,hm,_,hvl,_⟩ := hi
    have hm' := (Nat.cast_pos.mp hi').trans_le hm
    exact ⟨hd,hl,hh,Nat.pos_of_mul_pos_right (hm'.trans_le hf),hm',
      (Nat.le_mul_of_pos_right _ hl).trans hvl,(Nat.le_mul_of_pos_left _ hd).trans hvl⟩
  obtain ⟨d,hd,hd₀,_⟩ := extractN (g := D) hV (hp.mono fun _ hi => ⟨hi.1,hi.2.2.2.2.2.1⟩)
  obtain ⟨l,hl,hl₀,_⟩ := extractN (g := L) hV (hp.mono fun _ hi => ⟨hi.2.1,hi.2.2.2.2.2.2⟩)
  obtain ⟨y,hy,hy₀,_⟩ := extractN (g := H) hV (hs.mono fun _ hi => ⟨hi.2.2.1,hi.2.2.2.1⟩)
  have hr := nmul (nc w (by decide : 0 < 21)) hV
  obtain ⟨f,hf,hf₀,_⟩ := extractN (g := F) hr (by
    filter_upwards [hp,hs,hV.1] with i hi hh hv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hB⟩ := hh
    exact ⟨hi.2.2.2.1,hB.size (Nat.cast_pos.mp hv)⟩)
  obtain ⟨z,hz,hz₀,_⟩ := extractN (g := M) hr (by
    filter_upwards [hp,hs,hV.1] with i hi hh hv
    obtain ⟨_,_,_,_,_,_,_,_,_,hB,_⟩ := hh
    exact ⟨hi.2.2.2.2.1,hB.size (Nat.cast_pos.mp hv)⟩)
  have hm : 3 ≤ z := nle hW hz (by
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.2.1)
  have hfm : z ≤ f+l := by
    have := nle hz (nmul hf (nmul (nc w (by decide : 0 < 5)) hl))
      (hs.mono fun i hi => hi.2.2.2.2.1)
    linarith
  have hvz : v+l ≤ z+max y (d+l) := by
    have he : ∀ᶠ n in w.l.toFilter,
        V n*L n ≤ M n*H n ∨ V n*L n ≤ M n*(D n*L n) := by
      filter_upwards [hs] with i hi
      have hh := hi.2.2.2.2.2.2.1
      rw [mul_max_of_nonneg _ _ (Nat.zero_le _),le_max_iff] at hh
      exact hh
    rcases Ultrafilter.eventually_or.mp he with hb|hb
    · exact (nle (nmul hV hl) (nmul hz hy) hb).trans (by gcongr; exact le_max_left _ _)
    exact (nle (nmul hV hl) (nmul hz (nmul hd hl)) hb).trans (by gcongr; exact le_max_right _ _)
  have hvd := (nle (nmul hd hl) hV (hs.mono fun _ hi => hi.2.2.2.2.2.2.2.1)).trans hv
  have h₁ := h.bounds (nmul hd hl) hd hl (by
    filter_upwards [hs] with n hi
    exact ⟨Nat.le_mul_of_pos_right _ hi.2.1,hi.2.2.2.2.2.2.2.2.1⟩) hvd hl₀ hd₀
  have h₂ := h.bounds hV hd hz (by
    filter_upwards [hs,hp] with n hi hi'
    exact ⟨hi'.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.2.1⟩) hv hz₀ hd₀
  have h₃ := h.bounds hV hy hf (by
    filter_upwards [hs] with n hi
    exact ⟨hi.2.2.2.1,hi.2.2.2.2.2.2.2.2.2.2⟩) hv hf₀ hy₀
  exact double_impossible h.toModel hm hd₀ hy₀ hfm hvz (h₁.2.1 (by linarith)) (h₂.2.2 (by linarith)) h₃.2.2


theorem light_size {n m l : ℕ} {S D X : Finset ℤ} (ha : Good a) (hs : Stock a n m l S D)
    (hm : 2*m ≤ n) (hx : Light S X) : X.card*m ≤ 2*Z a n := by
  let U := X.sup Int.natAbs
  have he : Layer a m 1 {0} := by
    refine ⟨by simp,by simp,0,?_⟩
    intro x h
    rw [mem_singleton.mp h]
    exact ⟨∅,empty_subset _,by simp [value]⟩
  have hsep : Sep X 1 := fun x _ y _ h => by omega
  have hv (x) (h : x ∈ X) : -(U:ℤ) ≤ x ∧ x ≤ U := by
    have : x.natAbs ≤ U := le_sup (f := Int.natAbs) h
    omega
  simpa using (pad ha ⟨hs.nz,hs.rep⟩ hx hsep he le_rfl hm U hv).1

def qlog (n : ℕ) := Nat.log 2 (n^16)+1

theorem qrate (w : Scale) : NR w qlog 0 := by
  have h₀ : Rate w (fun n => Real.log n) 0 := by
    refine ⟨?_,?_⟩
    · filter_upwards [(eventually_gt_atTop 1).filter_mono w.top] with n hn
      exact Real.log_pos (by exact_mod_cast hn)
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left w.top)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (Rate.const w zero_lt_one).squeeze
    (h₀.cmul (by positivity : 0 < 16/Real.log 2 + 1)) ?_
  have he : Tendsto (fun n : ℕ => Real.log n) w.l.toFilter atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left w.top
  filter_upwards [he.eventually (eventually_ge_atTop 1),
    (eventually_gt_atTop 0).filter_mono w.top] with n hn hn'
  have h := Real.natLog_le_logb (n^16) 2
  rw [Real.logb,Nat.cast_pow,Real.log_pow,← div_mul_eq_mul_div] at h
  unfold qlog
  push_cast at *
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n^16))],by linarith⟩


theorem naddzero {f g : ℕ → ℕ} (hf : NR w f 0) (hg : NR w g 0) :
    NR w (fun i => f i + g i) 0 := by
  have hu : NR w (fun i => 2*(f i*g i)) 0 := by
    simpa using nmul (nc w (by decide : 0 < 2)) (nmul hf hg)
  apply hf.squeeze hu
  filter_upwards [hf.1,hg.1] with i hi hi'
  have ha : 0 < f i := Nat.cast_pos.mp hi
  have hb : 0 < g i := Nat.cast_pos.mp hi'
  exact_mod_cast And.intro (Nat.le_add_right (f i) (g i))
    (by linarith [Nat.le_mul_of_pos_right (f i) hb,Nat.le_mul_of_pos_left (g i) ha] :
      f i+g i ≤ 2*(f i*g i))

def scaleCost (q : ℕ) := 2*q*((q+1)*(40*(10*q*q)))
def denom (q : ℕ) := 3 + 2*scaleCost q*q + 10*q*q
def width (n : ℕ) := n / denom (qlog n)
def side (n : ℕ) := 10*qlog n*qlog n*width n
def budget (n : ℕ) := 2*qlog n*((qlog n+1)*(40*side n))

theorem width_rate (w : Scale) : NR w width 1 := by
  have hq := qrate w
  have hn : NR w (fun n => 10*qlog n*qlog n) 0 := by
    simpa using nmul (nmul (nc w (by decide : 0 < 10)) hq) hq
  have hs : NR w (fun n => scaleCost (qlog n)) 0 := by
    have h := naddzero hq (nc w (by decide : 0 < 1))
    simpa [scaleCost] using nmul (nmul (nc w (by decide : 0 < 2)) hq)
      (nmul h (nmul (nc w (by decide : 0 < 40)) hn))
  have hd : NR w (fun n => denom (qlog n)) 0 := by
    exact naddzero (naddzero (nc w (by decide : 0 < 3)) (by
      simpa using nmul (nmul (nc w (by decide : 0 < 2)) hs) hq)) hn
  have hw : ∀ᶠ n in w.l.toFilter, 0 < width n ∧ width n ≤ n := by
    filter_upwards [hd.lt (Rate.base w) zero_lt_one,hd.1] with i hi hi'
    exact ⟨Nat.div_pos (Nat.cast_lt.mp hi).le (Nat.cast_pos.mp hi'),Nat.div_le_self _ _⟩
  obtain ⟨x,hx,_,hx'⟩ := extractN (g := width) (Rate.base w) hw
  have he : 1 ≤ 0+(0+x) := by
    refine nle (Rate.base w) (nmul (nc w (by decide : 0 < 2)) (nmul hd hx)) ?_
    filter_upwards [hw,hd.1] with n hn hD
    have h : 0 < denom (qlog n) := Nat.cast_pos.mp hD
    have hle := Nat.le_mul_of_pos_right (denom (qlog n)) hn.1
    have h₁ := Nat.mod_add_div n (denom (qlog n))
    have h₂ := Nat.mod_lt n h
    unfold width at *
    omega
  rwa [show (1:ℝ) = x by linarith]

theorem budget_ok (n : ℕ) : 3*width n+2*(budget n*qlog n) ≤ n ∧ side n ≤ n := by
  have h : 3*width n+2*(budget n*qlog n)+side n = denom (qlog n)*width n := by
    unfold budget denom scaleCost side
    ring
  have := Nat.mul_div_le n (denom (qlog n))
  change denom (qlog n)*width n ≤ n at this
  omega

theorem numbers (h : Model a c u w) :
    ∀ᶠ n in w.l.toFilter, Z a n < 2^qlog n ∧ (a n+1)*a n+1 < 2^qlog n := by
  have hc : c < 5 := by
    have := h.chi
    unfold c₀ at this
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  filter_upwards [h.cap.filter_mono w.top,(eventually_ge_atTop 2).filter_mono w.top] with n hn hn'
  have ha : a n ≤ n^6 := by
    have he := hn.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (show c+1 ≤ (↑(6:ℕ):ℝ) by push_cast; linarith))
    rw [Real.rpow_natCast] at he
    exact_mod_cast he
  have hZ : Z a n ≤ n*a n+1 := by
    refine (Zle _ _).trans (Nat.add_le_add_right ?_ _)
    simpa [tot] using sum_le_sum (s := range n) (f := a) (g := fun _ => a n)
      (fun j hj => h.inc.monotone (mem_range.mp hj).le)
  have h₁ : a n+1 ≤ n^7 := by
    rw [show (7:ℕ) = 6+1 from rfl,pow_succ]
    nlinarith [one_le_pow₀ (by omega : 1 ≤ n) (n := 6)]
  have h₂ : n*n^6+1 ≤ n^16 := by
    have := pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 8 ≤ 16)
    nlinarith [Nat.mul_le_mul_right (n^7) hn',one_le_pow₀ (by omega : 1 ≤ n) (n := 7)]
  have h₃ : n^7*n^6+1 ≤ n^16 := by
    have := pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 14 ≤ 16)
    nlinarith [Nat.mul_le_mul_right (n^13) hn',one_le_pow₀ (by omega : 1 ≤ n) (n := 13)]
  have h4 : n^16 < 2^qlog n := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨(hZ.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left n ha) 1).trans h₂)).trans_lt h4,
    ((Nat.add_le_add_right (Nat.mul_le_mul h₁ ha) 1).trans h₃).trans_lt h4⟩


theorem refute (h : Model a c u w) : False := by
  classical
  have hr := width_rate w
  have he : ∀ᶠ n in w.l.toFilter, 2 ≤ width n :=
    (Rate.natUp hr zero_lt_one).eventually (eventually_ge_atTop 2)
  have hm (n) : 2*width n ≤ n := by have := (budget_ok n).1; omega
  have hq (n) : 0 < qlog n := Nat.succ_pos _
  have hl : ∀ᶠ n in w.l.toFilter, 0 < budget n := by
    filter_upwards [he] with i hi
    have : 0 < width i := by omega
    have := hq i
    unfold budget side; positivity
  have ex : ∀ᶠ n in w.l.toFilter,
      ∃ S D, Stock a n (width n) (budget n) S D := by
    filter_upwards [numbers h,he,hl] with n hn hh hp
    exact stock h.inc hn.1 (by omega) hp (budget_ok n).1
  choose! S D hd using fun n (hn : ∃ S D, Stock a n (width n) (budget n) S D) => hn
  have hs := ex.mono fun n hn => hd n hn
  have hscene : Scene a c u w S width :=
    ⟨h,hr,hs.mono fun i hi => ⟨hi.nz,hi.rep,hm i⟩⟩
  have ht : ∀ᶠ n in w.l.toFilter,
      width n*width n*width n*width n*width n > 2*Z a n := by
    have hc : c < 5 := by
      have := h.chi
      unfold c₀ at this
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
    have hv := (nmul (nc w (by decide : 0 < 2)) h.rate).lt
      (nmul (nmul (nmul (nmul hr hr) hr) hr) hr) (by linarith [h.limit])
    exact hv.mono fun n hn => Nat.cast_lt.mp hn
  have cases' : ∀ᶠ n in w.l.toFilter, ∃ V, 0 < V ∧ V ≤ n*a n ∧
      (Plane.Single (S n) V (width n*width n) ∨
       Plane.Double (S n) V (width n*width n*width n)) := by
    filter_upwards [hs,he,ht,numbers h] with n hn hh ht' hnum
    have hc : (D n).card ≤ a n+1 := by
      have hsub : D n ⊆ Icc (0:ℤ) (a n) :=
        fun x hx => mem_Icc.mpr (hn.bound x hx)
      have hh := card_le_card hsub
      rw [Int.card_Icc] at hh; omega
    have hq' := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right (a n) hc) 1) hnum.2
    rcases dimension hn hq' (hq n) (by omega : 0 < width n) hh (N := side n) rfl rfl with
      ⟨X,hX,hc⟩ | ⟨V,L,hV,hv,hL,P,hp⟩
    · exact False.elim (ht'.not_ge ((Nat.mul_le_mul_right _ hc).trans
        (light_size h.good hn (hm n) hX)))
    have hp' : 0 < side n := by
      have := hq n
      have : 0 < width n := by omega
      unfold side; positivity
    exact ⟨V,hV,hv.trans (Nat.mul_le_mul_right _ (budget_ok n).2),P.split hp' hV hL hp⟩
  choose! V hv using fun n (hn : ∃ V, 0 < V ∧ V ≤ n*a n ∧
      (Plane.Single (S n) V (width n*width n) ∨
       Plane.Double (S n) V (width n*width n*width n))) => hn
  have hh := cases'.mono fun n hn => hv n hn
  have top : Rate w (fun n => (n:ℝ)^(c+2)) (c+2) := by
    simpa using (Rate.base w).pow (c+2)
  obtain ⟨v,hv,_,hv'⟩ := (Rate.const w zero_lt_one).extract top (u := fun n => V n) (by
    filter_upwards [hh,h.cap.filter_mono w.top,(Rate.base w).1] with n hn hi hp
    refine ⟨by exact_mod_cast hn.1,?_⟩
    rw [show c+2 = c+1+1 by ring,Real.rpow_add_one hp.ne']
    exact (by exact_mod_cast hn.2.1 : (V n:ℝ) ≤ (n:ℝ)*a n).trans
      (by rw [mul_comm (_ ^ (c+1) : ℝ)]; exact mul_le_mul_of_nonneg_left hi hp.le))
  rcases Ultrafilter.eventually_or.mp (hh.mono (fun i hi => hi.2.2)) with hb|hb
  · have htwo := nmul hr hr
    rw [show (1:ℝ)+1 = 2 by norm_num] at htwo
    exact hscene.noSingle hv hv' htwo hb
  have hthree := nmul (nmul hr hr) hr
  rw [show (1:ℝ)+1+1 = 3 by norm_num] at hthree
  exact hscene.noDouble hv hv' hthree hb

theorem lower {c : ℝ} (hc : Possible c) : c₀ ≤ c := by
  by_contra! h
  obtain ⟨a,b,hd⟩ := data_of hc h
  obtain ⟨u,w,hm⟩ := model hd
  exact refute hm

end
end Gap875

theorem OMA.solution : Erdos875.erdos_875.answer = OMA.answer → type_of% @Erdos875.erdos_875 := by
  intro h
  rw [h]
  ext c
  exact ⟨Gap875.lower,Gap875.upper⟩

