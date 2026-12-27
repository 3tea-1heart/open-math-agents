import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

lemma sorrelRam {r f g : ℕ} {u v s J A : ℤ}
    (hr : r.Prime) (hrf : r ∣ f) (hnJ : ¬ (r : ℤ) ∣ J)
    (hs : s*s = 1) (norm : u^2 - 3*(f : ℤ)*g*v^2 = 1)
    (splitJ : J = (u-s)*A^2) : (r : ℤ) ∣ u+s := by
  have hprod : (r : ℤ) ∣ (u-s)*(u+s) := by
    obtain ⟨k, hk⟩ := hrf
    refine ⟨3*(k : ℤ)*g*v^2, ?_⟩
    calc
      _ = u^2 - s*s := by ring
      _ = 3*(f : ℤ)*g*v^2 := by rw [hs, ← norm]; ring
      _ = _ := by rw [hk, Nat.cast_mul]; ring
  refine ((Nat.prime_iff_prime_int.mp hr).dvd_or_dvd hprod).resolve_left ?_
  intro hleft
  apply hnJ
  rw [splitJ]
  exact dvd_mul_of_dvd_left hleft _

lemma sorrel_prime_power {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    ∃ (j : ℕ) (b : Pell.Solution₁ d), Nat.Prime (2*j+1) ∧ (2*j+1) ∣ n ∧
      b = a ^ (n / (2*j+1)) ∧ 1 < b.x ∧ 0 < b.y ∧ a^n = b^(2*j+1) := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hp2 : p ≠ 2 := by
    intro he
    obtain ⟨m, hm⟩ := ho
    obtain ⟨k, hk⟩ := hpn
    rw [he] at hk
    omega
  obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
  have hpos : 0 < n / (2*j+1) :=
    Nat.div_pos (Nat.le_of_dvd (zero_lt_one.trans hn) hpn) hp.pos
  have hy : 0 < (a ^ (n / (2*j+1))).y := by
    rw [← Nat.succ_pred_eq_of_pos hpos]
    exact Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 _
  refine ⟨j, a ^ (n / (2*j+1)), hp, hpn, rfl, ?_, hy, ?_⟩
  · have hx := Pell.Solution₁.x_pow_pos ha.x_pos (n / (2*j+1))
    by_contra h
    have he : (a ^ (n / (2*j+1))).x = 1 := by omega
    rw [Pell.Solution₁.eq_one_of_x_eq_one ha.d_pos.ne' he, Pell.Solution₁.y_one] at hy
    exact lt_irrefl _ hy
  · rw [← pow_mul, Nat.div_mul_cancel hpn]

lemma sorrelSquarefree {C : Finset ℕ} {g : ℕ}
    (hc : ∀ p ∈ C, p.Prime) (hg : g ∣ ∏ p ∈ C, p) : Squarefree g := by
  apply Squarefree.squarefree_of_dvd hg
  refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun p : ℕ => p) ?_ ?_
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hc p hp) (hc q hq)).mpr hne)
  · intro p hp
    exact (Nat.prime_iff.mp (hc p hp)).squarefree

lemma sorrelSquareNat {J g y t A : ℕ} (hj : 0 < J) (hg : Squarefree g)
    (hy : J = g * y^2) (ha : J = t * A^2) :
    ∃ w : ℕ, t = g * w^2 := by
  have hA : A ≠ 0 := by
    intro h
    exact hj.ne' (by simpa [h] using ha)
  have hy0 : y ≠ 0 := by
    intro h
    exact hj.ne' (by simpa [h] using hy)
  have hd : A * A ∣ g * (y * y) := by
    rw [← pow_two, ← pow_two, ← hy, ha]
    exact ⟨t, Nat.mul_comm _ _⟩
  have hdiv : A ∣ y := by
    rw [← Nat.factorization_le_iff_dvd hA hy0, Finsupp.le_def]
    intro p
    have hv := (Nat.factorization_le_iff_dvd (mul_ne_zero hA hA)
      (mul_ne_zero hg.ne_zero (mul_ne_zero hy0 hy0))).mpr hd p
    rw [Nat.factorization_mul hA hA,
      Nat.factorization_mul hg.ne_zero (mul_ne_zero hy0 hy0),
      Nat.factorization_mul hy0 hy0] at hv
    simp only [Finsupp.add_apply] at hv
    have hp := hg.natFactorization_le_one p
    omega
  obtain ⟨w, hw⟩ := hdiv
  have hA2 : 0 < A^2 := Nat.pow_pos (Nat.pos_of_ne_zero hA)
  refine ⟨w, Nat.eq_of_mul_eq_mul_right hA2 ?_⟩
  calc
    t * A^2 = J := ha.symm
    _ = g * (A*w)^2 := by rw [hy, hw]
    _ = g * w^2 * A^2 := by ring

lemma sorrelSquareInt {J g y : ℕ} {t A : ℤ} (hj : 0 < J) (hg : Squarefree g)
    (hy : J = g * y^2) (ha : (J : ℤ) = t * A^2) :
    ∃ w : ℕ, t = (g : ℤ) * (w : ℤ)^2 := by
  have ht : 0 ≤ t := by
    by_contra hn
    have hlt : t < 0 := by omega
    have hle : t * A^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le (sq_nonneg A)
    omega
  have hn : J = t.natAbs * A.natAbs^2 := by
    rw [← Int.natAbs_natCast J, ha, Int.natAbs_mul, Int.natAbs_pow]
  obtain ⟨w, hw⟩ := sorrelSquareNat hj hg hy hn
  refine ⟨w, (Int.natAbs_of_nonneg ht).symm.trans ?_⟩
  exact_mod_cast hw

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

-- The second entry records the coefficient of b.y.
lemma sorrelPair {H : ℤ} (b : Pell.Solution₁ H) (j : ℕ) :
    let T : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (1, 0)
      (fun _ z => (z.1*b.x+(b.x^2-1)*z.2, z.1+b.x*z.2))
    (b^j).x = (T j).1 ∧ (b^j).y = b.y*(T j).2 := by
  intro T
  induction j with
  | zero =>
    change (b^0).x = 1 ∧ (b^0).y = b.y * 0
    simp
  | succ j ih =>
    obtain ⟨hx, hy⟩ := ih
    have hn : b.x^2 - 1 = H*b.y^2 := by
      have h : b.x^2 - H*b.y^2 = 1 := b.prop
      omega
    have step : T (j+1) =
        ((T j).1*b.x + (b.x^2-1)*(T j).2, (T j).1 + b.x*(T j).2) := rfl
    rw [step, pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, hx, hy, hn]
    constructor <;> ring

-- Work at a root whose odd prime power has the given first coordinate.
lemma primeRoot {f g J Z m : ℕ} {s : ℤ} {a : Pell.Solution₁ (3*(f : ℤ)*g)}
    (ha : Pell.IsFundamental a) (hm : 0 < m)
    (hs : s=1 ∨ s= -1) (ax : (a^(2*m+1)).x=(J : ℤ)+s)
    (orient : 3*(Z : ℤ)=(J : ℤ)+2*s) :
    ∃ (j : ℕ) (u v : ℤ), Nat.Prime (2*j+1) ∧ 1 < u ∧
      u^2-3*(f : ℤ)*g*v^2=1 ∧
      let z := Nat.rec (motive := fun _ => ℤ × ℤ) (1, 0)
        (fun _ z => (z.1*u+(u^2-1)*z.2, z.1+u*z.2)) j
      (J : ℤ)=(u-s)*(z.1+(u+s)*z.2)^2 ∧
      3*(Z : ℤ)=(u+s)*(z.1+(u-s)*z.2)^2 := by
  obtain ⟨j,b,prime,_,_,lower,positive,eq⟩ :=
    sorrel_prime_power (n:=2*m+1) ha (by omega) ⟨m,rfl⟩
  refine ⟨j,b.x,b.y,prime,lower,b.prop,?_⟩
  obtain ⟨d,dy,left,right⟩ := OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.oddSquares b j s hs
  obtain ⟨hx,hy⟩ := sorrelPair b j
  rw [← eq, ax, hx, mul_left_cancel₀ positive.ne' (dy.symm.trans hy)] at left right
  exact ⟨by omega, by omega⟩

lemma onPlusSide {Y S : Finset ℕ} {Z r : ℕ} {u s Q : ℤ}
    (three : 3 ∈ S) (sz : S=Z.primeFactors) (zp : 0<Z)
    (big : 241≤r) (hy : Y=S.erase r) (ram : (r : ℤ) ∣ u+s)
    (right : 3*(Z : ℤ)=(u+s)*Q^2) :
    (∀ q ∈ Y, (q : ℤ) ∣ (u+s)*Q^2) ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u+s)*Q^2 →
      p ∈ Y ∨ (241≤p ∧ (p : ℤ) ∣ u+s)) := by
  rw [← right]
  constructor
  · intro q hq
    rw [hy] at hq
    have mem := Finset.mem_of_mem_erase hq
    rw [sz] at mem
    have h : q ∣ Z := (Nat.mem_primeFactors.mp mem).2.1
    exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
  · intro p hp dp
    by_cases ep : p = r
    · exact Or.inr ⟨ep.symm ▸ big,ep.symm ▸ ram⟩
    left
    rw [hy]
    refine Finset.mem_erase.mpr ⟨ep,?_⟩
    have dv : p ∣ 3*Z := by exact_mod_cast dp
    rcases hp.dvd_mul.mp dv with h|h
    · have h3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
      exact h3.symm ▸ three
    · rw [sz]
      exact Nat.mem_primeFactors.mpr ⟨hp,h,zp.ne'⟩

-- A prime-index test on 21 small primes and a pair of integer recurrences.
-- If an extra prime divides the plus side, it already divides the smaller shift.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card=9 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ Y : Finset ℕ, Y.card=12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
      400000000000001*(∏ q ∈ Y,q)*241 →
  ∀ (g : ℕ) (s : ℤ), g ∣ B →
    ((s=1 ∧ g%4=1 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0)) ∨
     (s= -1 ∧ g%4=3 ∧ (∀ q ∈ Y, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)))) →
  ∀ (u : ℤ) (w j : ℕ), 240≤u → u-s=(g : ℤ)*(w : ℤ)^2 → (2*j+1).Prime →
    let z := Nat.rec (motive := fun _ => ℤ × ℤ) (1, 0)
      (fun _ z => (z.1*u+(u^2-1)*z.2, z.1+u*z.2)) j
    let A := z.1 + (u+s)*z.2
    let Q := z.1 + (u-s)*z.2
    C=((u-s)*A^2).natAbs.primeFactors →
    (∀ q ∈ Y, (q : ℤ) ∣ (u+s)*Q^2) →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u+s)*Q^2 →
      p ∈ Y ∨ (241≤p ∧ (p : ℤ) ∣ u+s)) → False

-- No power index remains. In the nine-prime range above 239 the given
-- coordinate must itself be the first positive solution of the norm equation.
def H2 : Prop :=
  ∀ C : Finset ℕ, 8≤C.card → C.card≤21 → (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V<B →
  ∀ (S : Finset ℕ) (r : ℕ), S.card+C.card=22 → 3∈S → Disjoint C S →
    r∈S → (∀ q ∈ S, q.Prime ∧ 2<q) → (∀ q ∈ C ∪ S, q≤r) →
    (∀ q ∈ (C ∪ S).erase r, q≤239) →
    (4096≤r → ∀ q ∈ (C ∪ S).erase r, q≤113) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ e : ℕ → ℕ, (∀ p ∈ C, e p < 12) →
    let K := ∏ p ∈ C,p^(e p)
    (K%36=25 ∨ K%36=11) →
    (∀ q : ℕ, q.Prime → 5≤q → q≤239 →
      ∃ t : ℕ, t<q ∧
        let v := K*t^12
        ((K%36=25 ∧ (q∈S ↔ v+2 ≡ 0 [MOD q]) ∧
            (q<229 → ¬(v ≡ 1 [MOD q]) ∧ ¬(v+3 ≡ 0 [MOD q]))) ∨
         (K%36=11 ∧ (q∈S ↔ v ≡ 2 [MOD q]) ∧
            (q<229 → ¬(v+1 ≡ 0 [MOD q]) ∧ ¬(v ≡ 3 [MOD q]))))) →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ S,q) → g ∣ B →
    (C.card=9 → r ∣ f) → (3*f*g)%4=3 →
    ((s=1 ∧ f%4=1 ∧ g%4=1 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s= -1 ∧ f%4=3 ∧ g%4=3 ∧
        (∀ q ∈ S, ∃ w : ℕ, w<q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w<p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ U : ℕ, (∀ p : ℕ, p.Prime → p ∣ U → p ∈ C) →
    let J := K*U^12
    J < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) →
    C=J.primeFactors →
  ∀ k E D Z : ℕ, S=Z.primeFactors → 1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D) →
    (∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) →
  ∀ X y : ℕ, Z=f*X^2 → J=g*y^2 →
    (C.card=9 → 241≤r →
      ∀ u v : ℤ, 1 < u → u < (J : ℤ)+s → 0 < v →
        u^2-3*(f : ℤ)*g*v^2 ≠ 1) → False

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro one two C lo hi cp B V ratio S r count three dis rz sp top small tight br
    e exp K k36 tests f g s fd gd keep parity filter a ha U good J height cj
    k E D Z sz big div lay et dt sq low X y zf jg m d ax _ _ _
  refine two C lo hi cp ratio S r count three dis rz sp top small tight br
    e exp k36 tests f g s fd gd keep parity filter U good height cj k E D Z
    sz big div lay et dt sq low X y zf jg ?_
  intro nine large x t hx less _ norm
  by_cases hm : m=0
  · rw [hm, Nat.mul_zero, Nat.zero_add, pow_one] at ax
    let pt : Pell.Solution₁ (3*(f : ℤ)*g) := Pell.Solution₁.mk x t norm
    exact (not_le_of_gt (ax.symm ▸ less : x < a.x)) (ha.x_le_x (a:=pt) hx)
  have ep : (3*Z=k+3 ∧ J=k+1) ∨ (3*Z=k+1 ∧ J=k+3) :=
    lay.imp (fun h => h.2.2) (fun h => h.2.2)
  have jp : 0<J := by omega
  have zp : 0<Z := by omega
  have par : g%4=J%4 := by
    have hj : J%4 ≠ 0 := by omega
    rw [jg] at hj ⊢
    exact OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.stripSquare4 g y hj
  have sign : s=1 ∨ s= -1 := filter.imp (fun h => h.1) (fun h => h.1)
  have orient : 3*(Z : ℤ)=(J : ℤ)+2*s := by
    rcases filter with h|h <;> have := h.1 <;> have := h.2.2.1 <;> omega
  obtain ⟨j,u,v,pr,lb,nm,left,right⟩ :=
    primeRoot ha (Nat.pos_of_ne_zero hm) sign ax orient
  have free := sorrelSquarefree (fun q hp => (cp q hp).1) gd
  obtain ⟨w,sw⟩ := sorrelSquareInt jp free jg left
  have unit : s*s=1 := by rcases sign with rfl|rfl <;> decide
  have miss : ¬ (r : ℤ) ∣ (J : ℤ) := by
    intro dr
    have dv : r ∣ J := by exact_mod_cast dr
    have mem : r ∈ C := by
      rw [cj]
      exact Nat.mem_primeFactors.mpr ⟨(sp r rz).1,dv,jp.ne'⟩
    exact Finset.disjoint_left.mp dis mem rz
  have ram := sorrelRam (sp r rz).1 (keep nine) miss unit nm left
  have lu : 240 ≤ u := by
    have le := Int.le_of_dvd (show 0 < u+s by omega) ram
    omega
  let Y := S.erase r
  have card : Y.card = 12 := by
    unfold Y
    rw [Finset.card_erase_of_mem rz]
    omega
  have mem : 3 ∈ Y := Finset.mem_erase.mpr ⟨by omega,three⟩
  have sep : Disjoint C Y := Finset.disjoint_left.mpr fun _ h h' =>
    Finset.disjoint_left.mp dis h (Finset.mem_of_mem_erase h')
  have up : ∀ q ∈ Y, q.Prime ∧ 2<q ∧ q≤239 := by
    intro q hq
    obtain ⟨ne,mq⟩ := Finset.mem_erase.mp hq
    exact ⟨(sp q mq).1,(sp q mq).2,small q
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_union_right _ mq⟩)⟩
  have shrink : 2*400000000000000*(∏ q ∈ Y, (q-1))*240 ≤
      400000000000001*(∏ q ∈ Y,q)*241 := by
    apply projectRatio r 241 _ _ (by omega) large
    unfold Y
    rw [mul_assoc (2*400000000000000), mul_assoc 400000000000001,
      Finset.prod_erase_mul S (fun q => q-1) rz, Finset.prod_erase_mul S (fun q => q) rz]
    exact br
  have side := onPlusSide (Y:=Y) three sz zp large rfl ram right
  refine one C nine cp ratio Y card mem sep up shrink g s gd
    (filter.imp (fun h => ⟨h.1,h.2.2.1,
      fun q hq => h.2.2.2.1 q (Finset.mem_of_mem_erase hq)⟩)
      (fun h => ⟨h.1,h.2.2.1,fun q hq => h.2.2.2.1 q (Finset.mem_of_mem_erase hq)⟩))
    u w j lu sw pr ?_ side.1 side.2
  rw [← left, Int.natAbs_natCast, cj]

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
