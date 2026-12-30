import OMAReductions.R_oeis_a213537_R2

-- Reduction oeis-a213537.R2.H2.R1 of step oeis-a213537.R2.H2
-- Credit: @dchaplinsky

/-!
Successive full collisions in Benstock's A213536. Use the shifted indices
P = r+7 and Q = k+7. Give each intermediate non-unit difference z weight
min (sqrt (Q+4)) (minFac z). We prove the required final run of unit
differences when either the ratio Q/P is below 17/6 with an explicit
square-root margin, or the total weight is small. The early range is
checked directly. The second hypothesis is the open growth problem.

The first hypothesis is a finite-state inequality. A certificate uses
V(x,m) = digit (x mod 6 + 6*(m mod 15)) in base 64, least significant
digit first, of the following natural number.
1309852846382726366503952407831595727208776481272290943781395585208068777070358606597895830389589939930357681811570695516265376472019449522341091082293810408244000
It suffices to check odd z from 3 to 53 and the largest admissible
elapsed time of each residue modulo 6. Larger z follow from w ≤ 2*z.
-/
namespace OMA.R_oeis_a213537_R2_H2_R1
open OMA.S_oeis_a213537
open Finset

/-- Potential for transitions from phase x with candidate m, after
w steps to a jump of size d. The bound telescopes in accumulate. -/
def H1 : Prop :=
    ∃ V : ℕ → ℕ → ℕ, (∀ x m, V x m ≤ 43) ∧
      ∀ x m w d : ℕ, 3 ≤ d → d % 2 = 1 → 0 < w → w ≤ 2*d →
      (m%3=0 → w ≤ (8-x%6)%6 + 1) →
      (m%3=2 → w ≤ (9-x%6)%6 + 1) →
      (m%5=0 ∨ m%5=1 → w ≤ 10) →
      (d%5=0 → if (x+w)%2=1 then m%5=0 else m%5=1) →
      5*w + V x m ≤ 11*(d-1) + V (x+w) (m+(d-1))

/-- A bound on the growth between successive returns or a bound on
the aggregate of the truncated least prime factors of intervening jumps. -/
def H2 : Prop :=
  ∀ r k : ℕ, 493 ≤ k → r < k → b r = 2*r+14 → b k = 2*k+14 →
    (∀ j, r < j → j < k → b j ≠ 2*j+14) →
    6*(k+7)+54+10*(k+11).sqrt < 17*(r+7) ∨
    r + 2*(k+11).sqrt + 2*(∑ u ∈ Ioo r k, if d u=1 then 0 else
        min (k+11).sqrt (d u).minFac) < k

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/220973 (via LTS Wiki)
-- Credit: @sunidhiashtekar adapting @Mapika for the lower envelope and parity.
lemma step (k : ℕ) : b (k+1) = b k + d k := by
  have h : b k ≤ b (k+1) := by rw [b]; omega
  unfold d
  omega

lemma as_gcd (k : ℕ) : d k = Nat.gcd (if k%2=0 then k+7 else k+3) (b k) := by
  simp [d,b]; split <;> simp_all

lemma envelope (j : ℕ) : 2*j+14 ≤ b j ∧ b j%2 = j%2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have odd : d j%2=1 := by
      by_contra h
      have dvd : 2 ∣ d j := Nat.dvd_of_mod_eq_zero (by omega)
      rw [as_gcd] at dvd
      have l := dvd.trans (Nat.gcd_dvd_left _ _)
      have r := dvd.trans (Nat.gcd_dvd_right _ _)
      split_ifs at * <;> omega
    rw [step]
    by_cases e : b j=2*j+14
    · rw [as_gcd, if_pos (show j%2=0 by omega),e,show 2*j+14=(j+7)*2 by omega,
        Nat.gcd_mul_right_right]
      omega
    · omega

lemma odd_jump (j : ℕ) : d j % 2 = 1 := by
  have a := (envelope j).2
  have c := (envelope (j+1)).2
  rw [step] at c
  omega

lemma hit_jump {r : ℕ} (h : b r = 2*r+14) : d r = r+7 := by
  have := (envelope r).2
  rw [as_gcd, if_pos (by omega),h,show 2*r+14=(r+7)*2 by omega,Nat.gcd_mul_right_right]

lemma affine {i j m : ℕ} (h : b (i+1)=i+8+m)
    (q : ∀ t, i<t → t<j → d t=1) {u : ℕ} (lo : i<u) (hi : u≤j) : b u=u+7+m := by
  induction u with
  | zero => omega
  | succ u ih =>
    rcases (show i=u ∨ i<u by omega) with rfl | lt
    · omega
    · have := ih lt (by omega)
      rw [step,q _ lt (by omega)]
      omega

lemma block {i j p u : ℕ} (q : ∀ t, i<t → t<j → d t=1)
    (lo : i<u) (hi : u<j) (hp : 1<p)
    (a : p ∣ (if u%2=0 then u+7 else u+3)) (c : p ∣ b u) : False := by
  have x := Nat.dvd_gcd a c
  rw [← as_gcd,q _ lo hi] at x
  exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) x)

lemma factor_bound {i j m p : ℕ} (h : b (i+1)=i+8+m) (ij : i<j)
    (q : ∀ t, i<t → t<j → d t=1) (hp : 1<p) (dv : p ∣ d j) : j-i ≤ 2*p := by
  by_contra! lg
  let t := j-2*p
  have lo : i<t := by unfold t; omega
  have hi : t<j := by unfold t; omega
  rw [as_gcd] at dv
  have l := dv.trans (Nat.gcd_dvd_left _ _)
  have r := dv.trans (Nat.gcd_dvd_right _ _)
  have pp : p ∣ 2*p := dvd_mul_left _ _
  apply block q lo hi hp
  · have eq : (if t%2=0 then t+7 else t+3) = (if j%2=0 then j+7 else j+3)-2*p := by
      unfold t
      split_ifs <;> omega
    rw [eq]
    exact Nat.dvd_sub l pp
  · have eq : b t=b j-2*p := by
      rw [affine h q lo hi.le, affine h q ij le_rfl]
      unfold t
      omega
    rw [eq]
    exact Nat.dvd_sub r pp

lemma limits {i j m : ℕ} (h : b (i+1)=i+8+m) (ij : i<j)
    (q : ∀ t, i<t → t<j → d t=1) :
    (m%3=0 → j-i ≤ (8-(i+7)%6)%6 + 1) ∧
    (m%3=2 → j-i ≤ (9-(i+7)%6)%6 + 1) ∧
    (m%5=0 ∨ m%5=1 → j-i ≤ 10) ∧
    (d j%5=0 → if (i+7+(j-i))%2=1 then m%5=0 else m%5=1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hm
    by_contra! lg
    let u := i+((8-(i+7)%6)%6+1)
    have lo : i<u := by unfold u; omega
    have hi : u<j := by unfold u; omega
    have e : (u+7)%6=3 := by unfold u; omega
    apply block q lo hi (show 1<3 by decide)
    · rw [if_pos (by omega)]
      omega
    · rw [affine h q lo hi.le]
      omega
  · intro hm
    by_contra! lg
    let u := i+((9-(i+7)%6)%6+1)
    have lo : i<u := by unfold u; omega
    have hi : u<j := by unfold u; omega
    have e : (u+7)%6=4 := by unfold u; omega
    apply block q lo hi (show 1<3 by decide)
    · rw [if_neg (by omega)]
      omega
    · rw [affine h q lo hi.le]
      omega
  · intro hm
    by_contra! lg
    let u := i+((14-m%5-(i+7)%10)%10+1)
    have lo : i<u := by unfold u; omega
    have hi : u<j := by unfold u; omega
    have e : (u+7)%10=5-m%5 := by unfold u; omega
    apply block q lo hi (show 1<5 by decide)
    · split_ifs <;> omega
    · rw [affine h q lo hi.le]
      omega
  · intro hd
    have dv : 5 ∣ d j := Nat.dvd_of_mod_eq_zero hd
    rw [as_gcd] at dv
    have l := dv.trans (Nat.gcd_dvd_left _ _)
    have r := dv.trans (Nat.gcd_dvd_right _ _)
    rw [affine h q ij le_rfl] at r
    split_ifs at * <;> omega

lemma growth {i j : ℕ} (h : i ≤ j) : b i + j ≤ b j + i := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have := odd_jump j
    rw [step]
    omega

lemma earlier {i j m : ℕ} (h : b (i+1)=i+8+m) (ij : i<j)
    (q : ∀ t, i<t → t<j → d t=1)
    {p : ℕ} (hp : 1<p) (dv : p ∣ b j - (if j%2=0 then j+7 else j+3)) : j-i ≤ 2*p := by
  by_contra! lg
  let a := if j%2=0 then j+7 else j+3
  have ha : j+3 ≤ a ∧ a ≤ j+7 := by unfold a; split <;> omega
  let c := if a%2=0 then 0 else p
  let r := (a+c)/2 % p
  have small : r < p := Nat.mod_lt _ (by omega)
  have align : p ∣ a - 2*r := by
    have pc : p ∣ c := by unfold c; split <;> simp
    have odd : p%2=1 := by
      by_contra sep
      have ht := (envelope j).2
      have := dvd_trans (show 2 ∣ p by omega) dv
      have hj := (envelope j).1
      split_ifs at dv this <;> omega
    have eq : a+c=2*((a+c)/2) := by unfold c; split <;> omega
    have mod : p ∣ (a+c)/2-r := Nat.dvd_sub_mod _
    have aux : p ∣ 2*((a+c)/2-r) := dvd_mul_of_dvd_right mod 2
    rw [show 2*((a+c)/2-r) = (a-2*r)+c by omega] at aux
    exact (Nat.dvd_add_iff_left pc).mpr aux

  let u := j-2*r
  have lo : i<u := by unfold u; omega
  have hi : u≤j := by unfold u; omega
  have ua : (if u%2=0 then u+7 else u+3) = a-2*r := by
    unfold u a
    split_ifs <;> omega
  by_cases e : u=j
  · have pj : p ∣ d j := by
      rw [as_gcd]
      rw [e] at ua
      have pa := ua.symm ▸ align
      apply Nat.dvd_gcd pa
      have hlow := (envelope j).1
      have e' : b j = b j - (if j%2=0 then j+7 else j+3) + (if j%2=0 then j+7 else j+3) := by
        split <;> omega
      exact e'.symm ▸ Nat.dvd_add dv pa
    exact (not_le.mpr lg) (factor_bound h ij q hp pj)
  · apply block q lo (by omega : u<j) hp
    · exact ua.symm ▸ align
    · have eq : b u=(b j-a)+(a-2*r) := by
        rw [affine h q lo hi,affine h q ij le_rfl]
        unfold u
        omega
      rw [eq]
      exact Nat.dvd_add dv align

lemma short_gap {i j k m : ℕ} (h : b (i+1)=i+8+m) (ij : i<j) (jk : j<k)
    (q : ∀ t, i<t → t<j → d t=1) (jump : d j≠1) (off : b j≠2*j+14) (hit : b k=2*k+14) :
    j-i ≤ 2*min (k+11).sqrt (d j).minFac := by
  have odd := odd_jump j
  have bd := (envelope j).1
  let a := if j%2=0 then j+7 else j+3
  have ha : j+3 ≤ a ∧ a ≤ j+7 := by unfold a; split <;> omega
  have gd : d j = Nat.gcd a (b j) := as_gcd _
  have pa : d j ∣ a := gd.symm ▸ Nat.gcd_dvd_left _ _
  have pb : d j ∣ b j := gd.symm ▸ Nat.gcd_dvd_right _ _
  have ub := Nat.le_of_dvd (by omega) pa
  have comp : ¬ (b j-a).Prime := by
    intro pr
    have := (Nat.dvd_prime pr).mp (Nat.dvd_sub pb pa)
    omega
  have cap := growth jk.le
  have sq := Nat.minFac_sq_le_self (by omega : 0 < b j-a) comp
  have small : (b j-a).minFac ≤ (k+11).sqrt := Nat.le_sqrt.mpr (by rw [pow_two] at sq; omega)
  have f := earlier h ij q (Nat.minFac_prime (by omega : b j-a≠1)).one_lt (Nat.minFac_dvd _)
  have g := factor_bound h ij q (Nat.minFac_prime jump).one_lt (Nat.minFac_dvd _)
  omega

lemma sum_interval {r i j : ℕ} (a : r ≤ i) (lt : i<j) (f : ℕ → ℕ) :
    (∑ u ∈ Ioc r i, f u) + f j ≤ ∑ u ∈ Ioc r j, f u := by
  have eq : insert j (Ioc r i) ⊆ Ioc r j := by
    intro u hu
    simp only [mem_insert, mem_Ioc] at *
    omega
  rw [Nat.add_comm, ← sum_insert (show j ∉ Ioc r i by simp only [mem_Ioc]; omega)]
  exact sum_le_sum_of_subset_of_nonneg eq (fun _ _ _ => Nat.zero_le _)

lemma accumulate (V : ℕ → ℕ → ℕ)
    (pot : ∀ x m w z : ℕ, 3 ≤ z → z%2 = 1 → 0 < w → w ≤ 2*z →
      (m%3=0 → w ≤ (8-x%6)%6 + 1) →
      (m%3=2 → w ≤ (9-x%6)%6 + 1) →
      (m%5=0 ∨ m%5=1 → w ≤ 10) →
      (z%5=0 → if (x+w)%2=1 then m%5=0 else m%5=1) →
      5*w + V x m ≤ 11*(z-1) + V (x+w) (m+(z-1)))
    {r k : ℕ} (a : b r=2*r+14) (c : b k=2*k+14)
    (none : ∀ j, r<j → j<k → b j≠2*j+14) (j : ℕ) (lo : r≤j) (hi : j<k) (jump : d j≠1) :
    let M (t : ℕ) := b (t+1)-(t+8)
    (5*j + 11*M r + V (r+7) (M r) ≤ 5*r + 11*M j + V (j+7) (M j)) ∧
    j ≤ r + 2 * ∑ u ∈ Ioc r j, if d u=1 then 0 else min (k+11).sqrt (d u).minFac := by
  let M (t : ℕ) := b (t+1)-(t+8)
  let f (u : ℕ) := if d u=1 then 0 else min (k+11).sqrt (d u).minFac
  change (5*j + 11*M r + V (r+7) (M r) ≤ 5*r + 11*M j + V (j+7) (M j)) ∧
    j ≤ r + 2 * ∑ u ∈ Ioc r j, f u
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases eq : r=j
    · subst j; omega
    let S := (Ico r j).filter (fun u => d u ≠ 1)
    have ne : S.Nonempty := ⟨r, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,
      by rw [hit_jump a]; omega⟩⟩
    let i := S.max' ne
    obtain ⟨ri,ij⟩ := mem_Ico.mp (mem_filter.mp (S.max'_mem ne)).1
    change r ≤ i at ri
    change i<j at ij
    have old := ih i ij ri (by omega) (mem_filter.mp (S.max'_mem ne)).2
    have q : ∀ t, i<t → t<j → d t=1 := by
      intro t it tj
      by_contra ht
      have ti : t ≤ i := S.le_max' t (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,tj⟩,ht⟩)
      omega
    have h : b (i+1)=i+8+M i := by
      have := (envelope (i+1)).1
      unfold M
      omega
    have od := odd_jump j
    have dj : 3≤d j := by omega
    constructor
    · have h0 := factor_bound h ij q (by omega : 1<d j) dvd_rfl
      obtain ⟨l1,l2,l3,l4⟩ := limits h ij q
      have p := pot (i+7) (M i) (j-i) (d j) dj od (by omega) h0 l1 l2 l3 l4
      have mj : M i+(d j-1)=M j := by
        have := affine h q ij le_rfl
        change M i+(d j-1)=b (j+1)-(j+8)
        rw [step]
        omega
      rw [mj,show i+7+(j-i)=j+7 by omega] at p
      omega
    · have short := short_gap h ij hi q jump (none j (by omega) hi) c
      have mass := sum_interval ri ij f
      have fj : f j = min (k+11).sqrt (d j).minFac := if_neg jump
      omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma initial {k t : ℕ} (a : 10≤k) (bnd : k≤492) (c : b k=2*k+14)
    (lo : k≤t+2*(k+11).sqrt) (hi : t<k) : d t=1 := by
  have check : (List.range 493).all (fun j => if 10≤j ∧ b j=2*j+14 then
        (List.range j).all fun u => decide (j≤u+2*(j+11).sqrt → d u=1)
      else true) = true := by decide +kernel
  rw [List.all_eq_true] at check
  have z := check k (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro a c), List.all_eq_true, List.mem_range,decide_eq_true_eq] at z
  exact z t hi lo

theorem main : H1 → H2 → OMA.R_oeis_a213537_R2.H2 := by
  rintro ⟨V,cap,pot⟩ test k hk hit t lo hi
  by_cases sm : k≤492
  · exact initial hk sm hit lo hi
  let S := (range k).filter (fun u => b u = 2*u+14)
  have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide +kernel⟩⟩
  let r := S.max' ne
  have hr : r<k ∧ b r=2*r+14 := by
    simpa only [S, mem_filter,mem_range] using (show r∈S from S.max'_mem ne)
  have none : ∀ j, r<j → j<k → b j≠2*j+14 := by
    intro j lt ub h
    have le : j≤r := S.le_max' j (mem_filter.mpr ⟨mem_range.mpr ub,h⟩)
    omega
  have gr := growth (show r+1 ≤ k by omega)
  rw [step, hit_jump hr.2] at gr
  have wid : 4*(k+11).sqrt ≤ k := by
    have sq := Nat.sqrt_le' (k+11)
    nlinarith
  by_contra ht
  have rt : r≤t := by omega
  have bounds := accumulate V pot hr.2 hit none t rt hi ht
  rcases test r k (by omega) hr.1 hr.2 hit none with near | sparse
  · have a := bounds.1
    have g := growth (show t+1≤k by omega)
    dsimp only at a
    rw [step r,hit_jump hr.2] at a
    have := cap (t+7) (b (t+1)-(t+8))
    omega
  · let f (u : ℕ) := if d u=1 then 0 else min (k+11).sqrt (d u).minFac
    have inc : Ioc r t ⊆ Ioo r k := by
      intro u hu
      simp only [mem_Ioc,mem_Ioo] at *
      omega
    have mass : (∑ u ∈ Ioc r t, f u) ≤ ∑ u ∈ Ioo r k, f u :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
    have bd : t ≤ r+2*∑ u ∈ Ioc r t, f u := bounds.2
    change r + 2*(k+11).sqrt + 2*(∑ u ∈ Ioo r k, f u) < k at sparse
    omega

end OMA.R_oeis_a213537_R2_H2_R1
