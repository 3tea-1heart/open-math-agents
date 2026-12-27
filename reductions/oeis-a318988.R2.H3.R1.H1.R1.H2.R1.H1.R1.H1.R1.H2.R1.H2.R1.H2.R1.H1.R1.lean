import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- If all prime divisors of |z| lie in C, its gcd with a power of
-- the product of C cannot stop growing while still below |z|.
lemma noPlateau (C : Finset ℕ) (z : ℤ)
    (smooth : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z → p ∈ C)
    (k : ℕ) :
    let B := ∏ p ∈ C, p
    let n := z.natAbs
    Nat.gcd n (B^k) < n → Nat.gcd n (B^k) ≠ Nat.gcd n (B^(k+1)) := by
  intro B n lt eq
  let d := Nat.gcd n (B^k)
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have db : d ∣ B^k := Nat.gcd_dvd_right _ _
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨m,hm⟩ := dn
  have ne : m ≠ 1 := by
    intro e
    rw [e,mul_one] at hm
    exact (ne_of_lt lt) hm.symm
  obtain ⟨p,hp,pm⟩ := Nat.exists_prime_and_dvd ne
  have pn : p ∣ n := by
    rw [hm]
    exact dvd_trans pm (Nat.dvd_mul_left m d)
  have pc := smooth p hp (Int.ofNat_dvd_left.mpr pn)
  have pb : p ∣ B := Finset.dvd_prod_of_mem (fun i : ℕ => i) pc
  have pdn : d*p ∣ n := by
    rw [hm]
    exact Nat.mul_dvd_mul (dvd_refl d) pm
  have pdb : d*p ∣ B^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul db pb
  have pdd : d*p ∣ d := by
    change d*p ∣ Nat.gcd n (B^k)
    rw [eq]
    exact Nat.dvd_gcd pdn pdb
  have le : d*p ≤ d*1 := by simpa only [mul_one] using Nat.le_of_dvd dp pdd
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left le dp)) hp.one_lt

-- Monotonicity of (r-1)/r, after clearing all denominators.
lemma projectRatio (r R A B : ℕ) (rp : 0 < r) (rr : R ≤ r)
    (h : A * (r-1) ≤ B*r) : A * (R-1) ≤ B*R := by
  have cross : (R-1)*r ≤ (r-1)*R := by
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, Nat.mul_comm R r]
    omega
  apply Nat.le_of_mul_le_mul_right _ rp
  calc
    _ = A*((R-1)*r) := mul_assoc _ _ _
    _ ≤ A*((r-1)*R) := Nat.mul_le_mul_left A cross
    _ = A*(r-1)*R := (mul_assoc _ _ _).symm
    _ ≤ B*r*R := Nat.mul_le_mul_right R h
    _ = _ := by rw [mul_assoc, mul_comm r R, ← mul_assoc]

lemma forgetPrime (S : Finset ℕ) (r f : ℕ) (hr : r.Prime) (mem : r ∈ S)
    (hf : f ∣ ∏ p ∈ S, p) (hn : ¬r ∣ f) :
    f ∣ ∏ p ∈ S.erase r, p := by
  rw [← Finset.mul_prod_erase S (fun p : ℕ => p) mem] at hf
  exact (hr.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hf

-- A bounded search for the first positive solution suffices.
lemma firstRoot {D : ℤ} (a : Pell.Solution₁ D) (ha : Pell.IsFundamental a) :
    a.y ≤ a.x ∧
    ∀ u v : ℤ, 1 < u → u < a.x → 0 < v → v ≤ u → u^2-D*v^2 ≠ 1 := by
  constructor
  · have hd : 1 ≤ D := by
      have := Pell.Solution₁.d_pos_of_one_lt_x ha.1
      omega
    have le : a.y^2 ≤ D*a.y^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (sq_nonneg a.y)
    by_contra h
    have sq := pow_le_pow_left₀ ha.x_pos.le (lt_of_not_ge h).le 2
    have e := a.prop
    omega
  · intro u v hu small _ _ norm
    let b : Pell.Solution₁ D := Pell.Solution₁.mk u v norm
    exact (not_le_of_gt small) (ha.x_le_x (a := b) hu)

-- An entirely bounded test on 21 small primes. No largest prime remains.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ Y : Finset ℕ, Y.card=12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2<q) → (∀ q ∈ C ∪ Y, q≤113) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*4095 ≤
      400000000000001*(∏ q ∈ Y,q)*4096 →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ Y,q) → g ∣ B →
    (3*f*g)%4=3 →
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ x y : ℤ, 1 < x → 0 < y → y ≤ x →
    x ≤ (↑(2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) : ℕ) : ℤ) →
    x^2-3*(f : ℤ)*g*y^2 = 1 →
    (∀ u v : ℤ, 1 < u → u < x → 0 < v → v ≤ u → u^2-3*(f : ℤ)*g*v^2 ≠ 1) →
    let n := (x-s).natAbs
    (Nat.gcd n (B^20) < n ∧ Nat.gcd n (B^20) = Nat.gcd n (B^21))

-- In the bounded range two obstructions on the opposite shift suffice.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card=22 → 3∈S → Disjoint C S →
    r∈S → r<4096 → (∀ q ∈ S, q.Prime ∧ 2<q) → (∀ q ∈ C ∪ S, q≤r) →
    (∀ q ∈ (C ∪ S).erase r, q≤239) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → ¬r ∣ f → g ∣ B →
    (3*f*g)%4=3 →
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ x y : ℤ, 1 < x → 0 < y → y ≤ x →
    x ≤ (↑(2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) : ℕ) : ℤ) →
    x^2-3*(f : ℤ)*g*y^2 = 1 →
    (∀ u v : ℤ, 1 < u → u < x → 0 < v → v ≤ u → u^2-3*(f : ℤ)*g*v^2 ≠ 1) →
    let n := (x-s).natAbs
    (Nat.gcd n (B^20) < n ∧ Nat.gcd n (B^20) = Nat.gcd n (B^21)) ∨
    (5 ∈ C ∧ (5 : ℤ) ∣ x+s) ∨ (r < 179 ∧ (179 : ℤ) ∣ x+s)

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro large finite C nine cp B V ratio S r count three dis rz sp top small tight br
    f g s fd miss gd parity filter a ha height left right
  have stop := noPlateau C (a.x-s) left 20
  obtain ⟨le,first⟩ := firstRoot a ha
  by_cases big : 4096 ≤ r
  · let Y := S.erase r
    have card : Y.card = 12 := by
      unfold Y
      rw [Finset.card_erase_of_mem rz]
      omega
    have mem : 3 ∈ Y := Finset.mem_erase.mpr ⟨by omega,three⟩
    have sep : Disjoint C Y := Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp dis h (Finset.mem_of_mem_erase h')
    have up : ∀ q ∈ C ∪ Y, q ≤ 113 := by
      intro q hq
      apply tight big q
      rcases Finset.mem_union.mp hq with hc | hy
      · exact Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp dis hc (e.symm ▸ rz),
          Finset.mem_union_left _ hc⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
          Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩
    have shrink : 2*400000000000000*(∏ q ∈ Y, (q-1))*4095 ≤
        400000000000001*(∏ q ∈ Y,q)*4096 := by
      apply projectRatio r 4096 _ _ (by omega) big
      unfold Y
      rw [mul_assoc (2*400000000000000), mul_assoc 400000000000001, Finset.prod_erase_mul S (fun q => q-1) rz,
        Finset.prod_erase_mul S (fun q => q) rz]
      exact br
    have out := large C nine cp ratio Y card mem sep
      (fun q h => sp q (Finset.mem_of_mem_erase h)) up shrink f g s
      (forgetPrime S r f (sp r rz).1 rz fd miss) gd parity
      (filter.imp (fun h => ⟨h.1,h.2.1,h.2.2.1,
        fun q hq => h.2.2.2.1 q (Finset.mem_of_mem_erase hq),h.2.2.2.2⟩)
        (fun h => ⟨h.1,h.2.1,h.2.2.1,
        fun q hq => h.2.2.2.1 q (Finset.mem_of_mem_erase hq),h.2.2.2.2⟩))
      a.x a.y ha.1 ha.2.1 le height a.prop first
    exact stop out.1 out.2
  · have out := finite C nine cp ratio S r count three dis rz (lt_of_not_ge big) sp top
      small br f g s fd miss gd parity filter a.x a.y ha.1 ha.2.1 le height a.prop first
    rcases out with hg | ⟨five,div⟩ | ⟨limit,div⟩
    · exact stop hg.1 hg.2
    · exact Finset.disjoint_left.mp dis five (right 5 (by decide) div)
    · exact (not_le_of_gt limit) (top 179 (Finset.mem_union_right _ (right 179 (by norm_num) div)))

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
