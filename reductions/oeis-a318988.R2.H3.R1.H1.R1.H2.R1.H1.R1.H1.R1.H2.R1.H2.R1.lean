import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Nat Finset in
lemma cassiaSmallRatio (J D : ℕ) (hj : 10000 ≤ J) (hc : Nat.Coprime J 6)
    (hd : 2 ∣ D) (hs : D ≤ J+3) (he : D.totient = J.totient)
    (F : Finset ℕ) (n : ℕ) (size : J.primeFactors.card ≤ F.card)
    (low : ∀ p ∈ F, 0 < p ∧ p ≤ n)
    (cover : ∀ i : Fin (n+1), i.val.Prime → ¬ i.val ∣ 6 →
      i.val ∈ J.primeFactors → i.val ∈ F)
    (rate : 3201*(∏ t ∈ F, t) ≤ 6400*(∏ t ∈ F, (t-1))) : False := by
  have cmp := OMA.R_oeis_a318988_R2_H3_R1.exchange
    (fun p => p) (fun p => p-1) J.primeFactors F size (fun p _ => Nat.sub_le _ _) (by
      intro q hq hn p hp _
      have qp := Nat.prime_of_mem_primeFactors hq
      have nq : ¬ q ∣ 6 := by
        intro hq6
        have g := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hq6
        rw [hc.gcd_eq_one] at g
        exact qp.not_dvd_one g
      have high : n < q := by
        by_contra! leq
        exact hn (cover ⟨q, by omega⟩ qp nq hq)
      have small := low p hp
      have cross : q*(p-1)+q = (q-1)*p+p := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (p-1).succ = p by omega, show (q-1).succ = q by omega]
      omega)
  have bound : 3201*(∏ t ∈ J.primeFactors, t) ≤
      6400*(∏ t ∈ J.primeFactors, (t-1)) := by
    have pos : 0 < ∏ t ∈ F, t := Finset.prod_pos fun p h => (low p h).1
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      _ = (∏ t ∈ J.primeFactors, t)*(3201*(∏ t ∈ F, t)) := by ac_rfl
      _ ≤ (∏ t ∈ J.primeFactors, t)*(6400*(∏ t ∈ F, (t-1))) :=
        Nat.mul_le_mul_left _ rate
      _ = 6400*((∏ t ∈ J.primeFactors, t)*(∏ t ∈ F, (t-1))) := by ac_rfl
      _ ≤ 6400*((∏ t ∈ J.primeFactors, (t-1))*(∏ t ∈ F, t)) :=
        Nat.mul_le_mul_left _ cmp
      _ = _ := by ac_rfl
  have mul := Nat.mul_le_mul_left (J / ∏ t ∈ J.primeFactors, t) bound
  rw [mul_left_comm _ 3201, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd J),
      mul_left_comm _ 6400, ← Nat.totient_eq_div_primeFactors_mul] at mul
  have ev := OMA.R_oeis_a318988_R2_H3_R1.even_bound D hd
  rw [he] at ev
  omega

open Nat Finset in
lemma minSeven (J D : ℕ) (hj : 10000 ≤ J) (hc : Nat.Coprime J 6)
    (hd : 2 ∣ D) (hs : D ≤ J+3) (he : D.totient = J.totient) :
    7 ≤ J.primeFactors.card := by
  by_contra! hsmall
  let F : Finset ℕ := {5,7,11,13,17,19}
  refine cassiaSmallRatio J D hj hc hd hs he F 19 ?_ ?_ ?_ ?_
  · rw [show F.card = 6 by decide]
    omega
  · intro p hp
    simp [F] at hp
    omega
  · have tbl : ∀ i : Fin 20, i.val.Prime → ¬ i.val ∣ 6 → i.val ∈ F := by decide
    exact fun i hi hn _ => tbl i hi hn
  · decide

open Nat Finset in
lemma sevenForces (J D : ℕ) (hj : 10000 ≤ J) (hc : Nat.Coprime J 6)
    (hd : 2 ∣ D) (hs : D ≤ J+3) (he : D.totient = J.totient)
    (size : J.primeFactors.card = 7) :
    ({5,7,11,13,17,19} : Finset ℕ) ⊆ J.primeFactors := by
  intro p hp
  by_contra miss
  let G : Finset ℕ := {5,7,11,13,17,19,23,29}
  have pg : p ∈ G := by simp [G]; simp at hp; omega
  refine cassiaSmallRatio J D hj hc hd hs he (G.erase p) 29 ?_ ?_ ?_ ?_
  · have h := Finset.card_erase_add_one pg
    have g : G.card = 8 := by decide
    omega
  · intro t ht
    have hg := Finset.mem_of_mem_erase ht
    simp [G] at hg
    omega
  · have tbl : ∀ i : Fin 30, i.val.Prime → ¬ i.val ∣ 6 → i.val ∈ G := by decide
    intro i hi hn hm
    refine Finset.mem_erase.mpr ⟨?_, tbl i hi hn⟩
    intro eq
    exact miss (eq ▸ hm)
  · simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma splitProd (J d : ℕ) (hj : J ≠ 0) :
    ∃ U : ℕ, (∀ p : ℕ, p.Prime → p ∣ U → p ∈ J.primeFactors) ∧
      J = (∏ p ∈ J.primeFactors, p^(J.factorization p % d))*U^d := by
  let U := ∏ p ∈ J.primeFactors, p^(J.factorization p / d)
  have hu : U ∣ J := by
    calc
      U ∣ ∏ p ∈ J.primeFactors, p^(J.factorization p) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
          pow_dvd_pow p (Nat.div_le_self _ _)
      _ = J := (Nat.prod_primeFactors_pow_factorization hj).symm
  refine ⟨U, fun p hp hd => hp.mem_primeFactors (hd.trans hu) hj, ?_⟩
  calc
    J = ∏ p ∈ J.primeFactors, p^(J.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hj
    _ = (∏ p ∈ J.primeFactors, p^(J.factorization p % d))*U^d := by
      unfold U
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add, Nat.mul_comm (J.factorization p / d) d,
        Nat.mod_add_div]

lemma periodProd (J m d : ℕ) (hj : J ≠ 0)
    (h : ∀ p ∈ J.primeFactors, p^d ≡ 1 [MOD m]) :
    J ≡ (∏ p ∈ J.primeFactors, p^(J.factorization p % d)) [MOD m] := by
  have step (p e : ℕ) (hp : p^d ≡ 1 [MOD m]) :
      p^e ≡ p^(e % d) [MOD m] := by
    have v := (hp.pow (e / d)).mul_left (p^(e % d))
    rwa [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at v
  have reduceFactors (S : Finset ℕ) (hs : ∀ p ∈ S, p^d ≡ 1 [MOD m]) :
      (∏ p ∈ S, p^(J.factorization p)) ≡ (∏ p ∈ S, p^(J.factorization p % d)) [MOD m] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact (step p _ (hs p (Finset.mem_insert_self _ _))).mul
        (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  have result := reduceFactors J.primeFactors h
  rwa [← Nat.prod_primeFactors_pow_factorization hj] at result

lemma mod36 (J d : ℕ) (hj : J ≠ 0) (hc : Nat.Coprime J 6) (hd : d=6 ∨ d=12) :
    J % 36 = (∏ p ∈ J.primeFactors, p^(J.factorization p % d)) % 36 := by
  have table : ∀ a : Fin 36, Nat.gcd a.val 6 = 1 → a.val^6 ≡ 1 [MOD 36] := by decide
  refine periodProd J 36 d hj ?_
  intro p hp
  have cp := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc
  have red := Nat.mod_modEq p 36
  have cg : Nat.gcd (p % 36) 6 = 1 :=
    (red.of_dvd (by decide : 6 ∣ 36)).gcd_eq.trans cp.gcd_eq_one
  have small : (p % 36)^6 ≡ 1 [MOD 36] :=
    table ⟨p % 36, Nat.mod_lt p (by decide)⟩ cg
  have h6 : p^6 ≡ 1 [MOD 36] := (red.symm.pow 6).trans small
  rcases hd with rfl | rfl
  · exact h6
  · rw [show 12 = 6 * 2 by decide, pow_mul]
    simpa only [one_pow] using h6.pow 2

-- The two tests coming from 3*E require q ≠ 3.
lemma localTests (J Z D E q : ℕ) (hq : q.Prime) (qo : 2 < q) (hsmall : q < 229)
    (hs : 3*Z = J+2 ∧ 3*E+1 = J ∧ D = J+3 ∨ J = 3*Z+2 ∧ J+1 = 3*E ∧ J = D+3)
    (low : ∀ p : ℕ, p.Prime → 2 < p → p ∣ E*D → 229 ≤ p)
    (hne : q ≠ 3) :
    (3*Z = J+2 → ¬ (J ≡ 1 [MOD q]) ∧ ¬ (J+3 ≡ 0 [MOD q])) ∧
    (J = 3*Z+2 → ¬ (J+1 ≡ 0 [MOD q]) ∧ ¬ (J ≡ 3 [MOD q])) := by
  have noE : ¬ (3*E ≡ 0 [MOD q]) := by
    intro h
    rcases hq.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp h) with h3 | he
    · have hle := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · exact (Nat.not_le_of_lt hsmall) (low q hq qo (dvd_mul_of_dvd_left he D))
  have noD : ¬ (D ≡ 0 [MOD q]) := by
    intro h
    exact (Nat.not_le_of_lt hsmall)
      (low q hq qo (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp h) E))
  constructor
  · intro hZ
    rcases hs with ⟨_, he, hd⟩ | ⟨h, _, _⟩
    · constructor
      · intro h
        apply noE
        apply Nat.ModEq.add_right_cancel' 1
        rw [he, Nat.zero_add]
        exact h
      · rw [← hd]
        exact noD
    · omega
  · intro hZ
    rcases hs with ⟨h, _, _⟩ | ⟨_, he, hd⟩
    · omega
    · constructor
      · rw [he]
        exact noE
      · intro h
        apply noD
        apply Nat.ModEq.add_right_cancel' 3
        rw [← hd, Nat.zero_add]
        exact h

open Nat Finset in
lemma ratioBound (Z E : ℕ) (hz : 400000000000000 ≤ Z) (he : E ≤ Z+1)
    (ev : 2 ∣ E) (et : E.totient = Z.totient) :
    2*400000000000000*(∏ p ∈ Z.primeFactors, (p-1)) ≤
      400000000000001*(∏ p ∈ Z.primeFactors, p) := by
  have bound := OMA.R_oeis_a318988_R2_H3_R1.even_bound E ev
  rw [et] at bound
  have gate : 2*400000000000000*Z.totient ≤ 400000000000001*Z := by omega
  let B := ∏ p ∈ Z.primeFactors, p
  let V := ∏ p ∈ Z.primeFactors, (p-1)
  have cross : B*Z.totient = V*Z := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change B*(Z/B*V) = V*Z
    rw [← Nat.mul_assoc, Nat.mul_comm B (Z/B),
      Nat.div_mul_cancel (Nat.prod_primeFactors_dvd Z), Nat.mul_comm Z V]
  suffices h : 2*400000000000000*V*Z ≤ 400000000000001*B*Z by
    exact Nat.le_of_mul_le_mul_right h (by omega)
  calc
    _ = 2*400000000000000*(V*Z) := Nat.mul_assoc _ _ _
    _ = 2*400000000000000*Z.totient*B := by rw [← cross]; ac_rfl
    _ ≤ 400000000000001*Z*B := Nat.mul_le_mul_right B gate
    _ = _ := by ac_rfl

lemma ratioFromGap (B V u : ℕ) (X : Finset ℕ)
    (lt : V*(2*u*(∏ t ∈ X, t)) < B*(u*(∏ t ∈ X, (t-1)))) :
    2*V<B := by
  have cmp : (∏ t ∈ X, (t-1)) ≤ ∏ t ∈ X, t :=
    Finset.prod_le_prod' fun t _ => Nat.sub_le t 1
  by_contra! h
  apply (not_le_of_gt lt)
  calc
    _ ≤ 2*V*(u*(∏ t ∈ X, t)) := Nat.mul_le_mul h (Nat.mul_le_mul_left u cmp)
    _ = _ := by ac_rfl

-- The prefix and logarithmic estimates adapt the companion argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384217
-- Credit: @AvPrince26
lemma prefixHeight (B V : ℕ) (X : Finset ℕ) (hb : 0 < B)
    (hp : ∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
        L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L) :
    ((X.card+2)*B)*(∏ t ∈ X, t) ≤ ((X.card+2)*B)^(2^X.card) := by
  let K := (X.card+2)*B
  have pos : 0 < K := Nat.mul_pos (by omega) hb
  have grow : ∀ i : ℕ, i ≤ X.card →
      ∃ Y : Finset ℕ, Y ⊆ X ∧ Y.card = i ∧ K*(∏ t ∈ Y, t) ≤ K^(2^i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨Y, sub, cardY, bound⟩ := ih (by omega)
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      obtain ⟨gap, z, hz, _, _, upper⟩ := hp Y sub (by omega)
      change R < L at gap
      change (L-R)*z < (X.card+2-Y.card)*L at upper
      have pred : (∏ q ∈ Y, (q-1)) ≤ ∏ q ∈ Y, q :=
        Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
      have small : z < K^(2^i) := calc
        z = 1*z := (one_mul z).symm
        _ ≤ (L-R)*z := Nat.mul_le_mul_right z (Nat.sub_pos_of_lt gap)
        _ < (X.card+2-Y.card)*L := upper
        _ ≤ (X.card+2)*(B*(∏ q ∈ Y, q)) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left B pred)
        _ = K*(∏ q ∈ Y, q) := (Nat.mul_assoc _ _ _).symm
        _ ≤ K^(2^i) := bound
      obtain ⟨zx, fresh⟩ := Finset.mem_sdiff.mp hz
      refine ⟨insert z Y, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | h
        · exact zx
        · exact sub h
      · rw [Finset.card_insert_of_notMem fresh, cardY]
      · rw [Finset.prod_insert fresh]
        calc
          K*(z*(∏ t ∈ Y, t)) = z*(K*(∏ t ∈ Y, t)) := by ac_rfl
          _ ≤ z*K^(2^i) := Nat.mul_le_mul_left z bound
          _ ≤ K^(2^i)*K^(2^i) :=
            (Nat.mul_lt_mul_of_pos_right small (pow_pos pos _)).le
          _ = K^(2^(i+1)) := by rw [pow_succ 2 i, pow_mul, pow_two]
  obtain ⟨Y, sub, cardY, bound⟩ := grow X.card le_rfl
  have eq : Y = X := Finset.eq_of_subset_of_card_le sub cardY.ge
  rw [eq] at bound
  exact bound

lemma lastHeight (B V u P T h l Z : ℕ) (hb : 0 < B) (hv : V ≤ B) (hu : 2 ≤ u)
    (hp : 0 < P) (ht : T ≤ P) (hh : h ≤ 3)
    (hz : Z+l=2*u*P*((B*(u*T)+V*h-V*l)/(B*(u*T)-V*(2*u*P)))+h) :
    Z ≤ 16*B*u^2*P^2 := by
  have up : 0 < u := by omega
  have one : 1 ≤ u*P := Nat.mul_pos up hp
  have large : B ≤ B*(u*P) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B one
  have cut : (B*(u*T)+V*h-V*l)/(B*(u*T)-V*(2*u*P)) ≤ 4*(B*(u*P)) := by
    calc
      _ ≤ B*(u*T)+V*h := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ B*(u*P)+B*3 := Nat.add_le_add
        (Nat.mul_le_mul_left B (Nat.mul_le_mul_left u ht)) (Nat.mul_le_mul hv hh)
      _ ≤ 4*(B*(u*P)) := by omega
  have pos : 0 < B*u^2*P^2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_pos (Nat.mul_pos hb (Nat.mul_pos up up)) (Nat.mul_pos hp hp)
  have zle : Z ≤ Z+l := by omega
  rw [hz] at zle
  have bound := zle.trans (Nat.add_le_add (Nat.mul_le_mul_left (2*u*P) cut) hh)
  rw [show 2*u*P*(4*(B*(u*P))) = 8*(B*u^2*P^2) by ring] at bound
  rw [show 16*B*u^2*P^2 = 16*(B*u^2*P^2) by ring]
  omega

lemma logHeight (B V u P a Z : ℕ) (hb : 0 < B) (hv : V ≤ B) (hV : 0 < V)
    (hu : 2 ≤ u) (hu2 : 2 ∣ u) (hd : u*2^(a+1) ∣ V)
    (hp : ((a+2)*B)*P ≤ ((a+2)*B)^(2^a))
    (hz : Z ≤ 16*B*u^2*P^2) :
    Z < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) := by
  let l := Nat.log 2 B
  let n : ℕ := 2^(V.factorization 2 - 2)
  have hn : 0 < n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le (V.factorization 2 - 2))
  have ub : u ≤ B :=
    (Nat.le_of_dvd hV (dvd_trans (dvd_mul_right u (2^(a+1))) hd)).trans hv
  have av : 2^(a+1) ≤ V := by
    have h := Nat.mul_le_mul_right (2^(a+1)) (show 1 ≤ u by omega)
    rw [one_mul] at h
    exact h.trans (Nat.le_of_dvd hV hd)
  have ab : a+2 ≤ B := by
    have h : a+1 < 2^(a+1) := Nat.lt_two_pow_self
    exact (Nat.succ_le_of_lt h).trans (av.trans hv)
  have an : 2^a ≤ n := by
    have d : 2^(a+2) ∣ V := by
      rw [pow_succ' 2 (a+1)]
      exact (Nat.mul_dvd_mul_right hu2 _).trans hd
    have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hV)).mp d
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have bl : B ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two B).le
  have cp : 0 < (a+2)*B := Nat.mul_pos (by omega) hb
  have pl : P ≤ 2^((l+1)*2*n) := by
    calc
      P ≤ ((a+2)*B)*P := by
        simpa only [one_mul] using Nat.mul_le_mul_right P (show 1 ≤ (a+2)*B from cp)
      _ ≤ ((a+2)*B)^(2^a) := hp
      _ ≤ ((a+2)*B)^n := Nat.pow_le_pow_right cp an
      _ ≤ ((2^(l+1))^2)^n := Nat.pow_le_pow_left (by
        rw [pow_two]
        exact Nat.mul_le_mul (ab.trans bl) bl) _
      _ = _ := by rw [pow_mul 2 ((l+1)*2) n, pow_mul 2 (l+1) 2]
  let t := 4+(l+1)+(l+1)*2
  have ht : t + (l+1)*2*n*2 < (12+8*l)*n := by
    have ht' := Nat.mul_le_mul_left t (show 1 ≤ n from hn)
    rw [mul_one] at ht'
    calc
      _ ≤ t*n + (l+1)*2*n*2 := Nat.add_le_add ht' (Nat.le_refl _)
      _ = (t + (l+1)*2*2)*n := by
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold t; omega) hn
  calc
    Z ≤ 16*B*u^2*P^2 := hz
    _ ≤ 16*2^(l+1)*(2^(l+1))^2*(2^((l+1)*2*n))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 bl)
        (Nat.pow_le_pow_left (ub.trans bl) 2)) (Nat.pow_le_pow_left pl 2)
    _ = 2^(t+(l+1)*2*n*2) := by
      unfold t
      rw [show (16 : ℕ) = 2^4 by decide, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right Nat.one_lt_two ht

-- Residues of exponents select a local test before the remaining
-- multiple of d in each exponent has been chosen.
lemma testResidue (J Z D E d K U : ℕ) (S : Finset ℕ)
    (hz : Z ≠ 0) (mem : ∀ q : ℕ, q≤239 → (q∈S ↔ q∈Z.primeFactors))
    (hk : J%36 = K%36) (fac : J = K*U^d)
    (hs : 3*Z = J+2 ∧ 3*E+1 = J ∧ D = J+3 ∧ J%36=25 ∨
      J = 3*Z+2 ∧ J+1 = 3*E ∧ J = D+3 ∧ J%36=11)
    (low : ∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) :
    ∀ q : ℕ, q.Prime → 5≤q → q≤239 →
      ∃ t : ℕ, t<q ∧
        let v := K*t^d
        ((K%36=25 ∧ (q∈S ↔ v+2 ≡ 0 [MOD q]) ∧
            (q<229 → ¬(v ≡ 1 [MOD q]) ∧ ¬(v+3 ≡ 0 [MOD q]))) ∨
         (K%36=11 ∧ (q∈S ↔ v ≡ 2 [MOD q]) ∧
            (q<229 → ¬(v+1 ≡ 0 [MOD q]) ∧ ¬(v ≡ 3 [MOD q])))) := by
  intro q hq h5 h239
  refine ⟨U%q,Nat.mod_lt U hq.pos,?_⟩
  let v := K*(U%q)^d
  have eq : v ≡ J [MOD q] := by
    rw [fac]
    exact ((show U%q ≡ U [MOD q] from Nat.mod_mod U q).pow d).mul_left K
  have div : q ∈ S ↔ 3*Z ≡ 0 [MOD q] := by
    rw [mem q h239, Nat.modEq_zero_iff_dvd]
    constructor
    · exact fun h => dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) 3
    · intro h
      rcases hq.dvd_mul.mp h with h3|hZ
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
      exact hq.mem_primeFactors hZ hz
  have clean := fun (sm : q<229) => localTests J Z D E q hq (by omega) sm
    (by rcases hs with h|h <;> omega) low (by omega)
  rcases hs with ⟨a,_,_,b⟩|⟨a,_,_,b⟩
  · left
    refine ⟨hk.symm.trans b,?_,?_⟩
    · rw [div,a]
      exact ⟨fun h => (eq.add_right 2).trans h,fun h => (eq.add_right 2).symm.trans h⟩
    · intro sm
      obtain ⟨f,g⟩ := (clean sm).1 a
      exact ⟨fun h => f (eq.symm.trans h),fun h => g ((eq.add_right 3).symm.trans h)⟩
  · right
    refine ⟨hk.symm.trans b,?_,?_⟩
    · rw [div]
      have eq' : v ≡ 3*Z+2 [MOD q] := by rw [← a]; exact eq
      constructor
      · intro h
        exact eq'.trans (by simpa only [zero_add] using h.add_right 2)
      · intro h
        apply Nat.ModEq.add_right_cancel' 2
        rw [zero_add]
        exact eq'.symm.trans h
    · intro sm
      obtain ⟨f,g⟩ := (clean sm).2 a
      exact ⟨fun h => f ((eq.add_right 1).symm.trans h),fun h => g (eq.symm.trans h)⟩

open Nat Finset in
lemma clip (S : Finset ℕ) (r : ℕ) (hr : r ∈ S)
    (hp : ∀ q ∈ S, q.Prime ∧ 2 < q)
    (h : ∀ q ∈ S.erase r, q ≤ 239)
    (ratio : 2*400000000000000*(∏ p ∈ S, (p-1)) ≤ 400000000000001*(∏ p ∈ S, p)) :
    ∃ T : Finset ℕ, T.card = S.card ∧
      (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ≤ 241) ∧
      (∀ q : ℕ, q ≤ 239 → (q ∈ T ↔ q ∈ S)) ∧
      2*400000000000000*(∏ p ∈ T, (p-1)) ≤ 400000000000001*(∏ p ∈ T, p) := by
  by_cases small : r ≤ 239
  · refine ⟨S, rfl, ?_, fun _ _ => Iff.rfl, ratio⟩
    intro q hq
    refine ⟨(hp q hq).1, (hp q hq).2, ?_⟩
    by_cases eq : q = r
    · omega
    · have low := h q (Finset.mem_erase.mpr ⟨eq, hq⟩)
      omega
  have ne : r ≠ 240 := by
    intro eq
    exact (by norm_num : ¬ Nat.Prime 240) (eq ▸ (hp r hr).1)
  have large : 241 ≤ r := by omega
  have fresh : 241 ∉ S.erase r := by
    intro hm
    have low := h 241 hm
    omega
  refine ⟨insert 241 (S.erase r), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one hr]
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact ⟨by norm_num, by decide, le_rfl⟩
    · have prime := hp q (Finset.mem_of_mem_erase hm)
      have low := h q hm
      exact ⟨prime.1, prime.2, by omega⟩
  · intro q hq
    have nq : q ≠ 241 := by omega
    have nr : q ≠ r := by omega
    simp [nq, nr]
  · rw [← Finset.mul_prod_erase S (fun p => p-1) hr,
        ← Finset.mul_prod_erase S (fun p => p) hr] at ratio
    rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
    let A := 2*400000000000000*(∏ p ∈ S.erase r, (p-1))
    let B := 400000000000001*(∏ p ∈ S.erase r, p)
    have orig : (r-1)*A ≤ r*B := by
      unfold A B
      rw [mul_left_comm (r-1) (2*400000000000000),
          mul_left_comm r 400000000000001]
      exact ratio
    have scaled : r*(240*A) ≤ r*(241*B) := calc
      _ = (240*r)*A := by ac_rfl
      _ ≤ (241*(r-1))*A := Nat.mul_le_mul_right A (by omega)
      _ = 241*((r-1)*A) := Nat.mul_assoc _ _ _
      _ ≤ 241*(r*B) := Nat.mul_le_mul_left _ orig
      _ = _ := by ac_rfl
    have res : 240*A ≤ 241*B := by
      by_contra! bad
      exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left bad (hp r hr).1.pos)
    rw [mul_left_comm (2*400000000000000) (241-1),
        mul_left_comm 400000000000001 241]
    exact res

-- This first question uses just two small prime sets and exponents modulo six.
-- The possible prime above 239 is replaced by the optimistic value 241.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card=7 → ({5,7,11,13,17,19} : Finset ℕ) ⊆ C →
    (∀ p ∈ C, p.Prime ∧ 5≤p ∧ p≤239) →
    2*(∏ p ∈ C, (p-1)) < ∏ p ∈ C,p →
  ∀ S : Finset ℕ, S.card=15 → 3∈S → Disjoint C S →
    (∀ q ∈ S, q.Prime ∧ 2<q ∧ q≤241) →
    2*400000000000000*(∏ q ∈ S, (q-1)) ≤ 400000000000001*(∏ q ∈ S,q) →
  ∀ e : ℕ → ℕ, (∀ p ∈ C, e p < 6) →
    let K := ∏ p ∈ C,p^(e p)
    (K%36=25 ∨ K%36=11) →
    (∀ q : ℕ, q.Prime → 5≤q → q≤239 →
      ∃ t : ℕ, t<q ∧
        let v := K*t^6
        ((K%36=25 ∧ (q∈S ↔ v+2 ≡ 0 [MOD q]) ∧
            (q<229 → ¬(v ≡ 1 [MOD q]) ∧ ¬(v+3 ≡ 0 [MOD q]))) ∨
         (K%36=11 ∧ (q∈S ↔ v ≡ 2 [MOD q]) ∧
            (q<229 → ¬(v+1 ≡ 0 [MOD q]) ∧ ¬(v ≡ 3 [MOD q]))))) → False

-- First screen the supports with the exponents reduced modulo twelve.
-- Only surviving classes require a search for the remaining factor U.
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
  ∀ U : ℕ, (∀ p : ℕ, p.Prime → p ∣ U → p ∈ C) →
    let J := K*U^12
    J < 2 ^ ((12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)) →
    C=J.primeFactors →
  ∀ k E D Z : ℕ, S=Z.primeFactors → 1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D) →
    (∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) → False

lemma finishCase (one : H1) (two : H2)
    (J Z k D E r : ℕ)
    (size : J.primeFactors.card ≤ 21) (cp : ∀ q ∈ J.primeFactors, q.Prime ∧ 2<q ∧ q≤239)
    (ratio : 2*(∏ p ∈ J.primeFactors,(p-1)) < ∏ p ∈ J.primeFactors,p)
    (height : J < 2 ^ ((12+8*Nat.log 2 (∏ p ∈ J.primeFactors,p))*
      2^((∏ p ∈ J.primeFactors,(p-1)).factorization 2 - 2)))
    (miss : ¬ r∣J) (big : 1268393623316648≤k) (div : k%4=0)
    (lay : ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)))
    (et : E.totient=Z.totient) (dt : D.totient=J.totient)
    (three : 3∣Z*J) (hc : (Z*J).primeFactors.card=22)
    (hr : r ∈ (Z*J).primeFactors) (top : ∀ q ∈ (Z*J).primeFactors, q≤r)
    (small : ∀ q ∈ (Z*J).primeFactors.erase r, q≤239)
    (tight : 4096≤r → ∀ q ∈ (Z*J).primeFactors.erase r, q≤113)
    (sq : ∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E*D)
    (low : ∀ p : ℕ, p.Prime → 2<p → p∣E*D → 229≤p) : False := by
  obtain ⟨_,_,_,co,_⟩ :=
    OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1.translate big div lay et dt
  have basics : 10000 ≤ J ∧ ¬ 2 ∣ J ∧ ¬ 3 ∣ J ∧ 2 ∣ D ∧ D ≤ J+3 ∧
      400000000000000 ≤ Z ∧ ¬ 2 ∣ Z ∧ 2 ∣ E ∧ E ≤ Z+1 := by
    rcases lay with h|h <;> omega
  obtain ⟨hj,odd,nd,evenD,closeD,hz,oz,evenE,closeE⟩ := basics
  have six : J.Coprime 6 := by
    change J.Coprime (2*3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm,
       (Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm⟩
  have min := minSeven J D hj six evenD closeD dt
  have th := (Nat.prime_three.dvd_mul.mp three).resolve_right nd
  have z3 : 3 ∈ Z.primeFactors := Nat.prime_three.mem_primeFactors th (by omega)
  have orient : 3*Z = J+2 ∧ 3*E+1 = J ∧ D = J+3 ∧ J%36=25 ∨
      J = 3*Z+2 ∧ J+1 = 3*E ∧ J = D+3 ∧ J%36=11 := by
    rcases lay with h|h <;> omega
  have cp' : ∀ p ∈ J.primeFactors, p.Prime ∧ 5≤p ∧ p≤239 := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := cp p hp
    have ne3 : p ≠ 3 := fun e => nd (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have ne4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
    exact ⟨pr,by omega,hi⟩
  have zp : ∀ q ∈ Z.primeFactors, q.Prime ∧ 2<q := by
    intro q hq
    have pp := Nat.prime_of_mem_primeFactors hq
    have ne : q ≠ 2 := fun e => oz (e ▸ Nat.dvd_of_mem_primeFactors hq)
    have := pp.two_le
    exact ⟨pp,by omega⟩
  have bound := ratioBound Z E hz closeE evenE et
  have rp := Nat.prime_of_mem_primeFactors hr
  have rz := rp.mem_primeFactors
    ((rp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).resolve_right miss) (by omega)
  have count := hc
  rw [co.primeFactors_mul, Finset.card_union_of_disjoint co.disjoint_primeFactors] at count
  rw [co.primeFactors_mul, Finset.union_comm] at top small tight
  by_cases eq : J.primeFactors.card = 7
  · have force := sevenForces J D hj six evenD closeD dt eq
    obtain ⟨S,sc,sp,mem,br⟩ := clip Z.primeFactors r rz zp (fun q hq =>
      small q (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
        Finset.mem_union_right _ (Finset.mem_of_mem_erase hq)⟩)) bound
    have dis : Disjoint J.primeFactors S := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hs
      exact Finset.disjoint_left.mp co.disjoint_primeFactors
        ((mem p (cp p hp).2.2).mp hs) hp
    obtain ⟨U,_,fac⟩ := splitProd J 6 (by omega)
    have red := mod36 J 6 (by omega) six (Or.inl rfl)
    exact one _ eq force cp' ratio S (by omega) ((mem 3 (by decide)).mpr z3) dis sp br
      (fun p => J.factorization p % 6) (fun _ _ => Nat.mod_lt _ (by decide))
      (by rw [← red]; omega)
      (testResidue J Z D E 6 _ U S (by omega) mem red fac orient low)
  · obtain ⟨U,good,fac⟩ := splitProd J 12 (by omega)
    have red := mod36 J 12 (by omega) six (Or.inr rfl)
    have late := two J.primeFactors (by omega) size cp' ratio Z.primeFactors r count z3
      co.disjoint_primeFactors.symm rz zp top small tight bound
      (fun p => J.factorization p % 12) (fun _ _ => Nat.mod_lt _ (by decide))
      (by rw [← red]; omega)
      (testResidue J Z D E 12 _ U Z.primeFactors (by omega) (fun _ _ => Iff.rfl)
        red fac orient low) U good
    dsimp only at late
    rw [← fac] at late
    exact late height rfl k E D Z rfl big div lay et dt sq low

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro one two C len cp B V u X hu hu2 _ hx hd _ pref l h orient
    A M G N gap _ b _ _ _ D k Z J E r cz hz miss big div lay et dt
    x y three hc hr top small tight sq low
  have hb : 0 < B := Finset.prod_pos fun q hq => (cp q hq).1.pos
  have hv : V ≤ B := Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
  have vp : 0 < V := Finset.prod_pos fun q hq => Nat.sub_pos_of_lt
    (Nat.lt_trans (by decide : 1 < 2) (cp q hq).2.1)
  have pp : 0 < ∏ t ∈ X, t := Finset.prod_pos fun q hq => (hx q hq).1.pos
  have ht : (∏ t ∈ X, (t-1)) ≤ ∏ t ∈ X, t :=
    Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
  have bound := lastHeight B V u _ _ h l J hb hv hu pp ht (by omega) hz
  have height := logHeight B V u _ X.card J hb hv vp hu hu2 hd
    (prefixHeight B V X hb pref) bound
  have ratio := ratioFromGap B V u X gap
  change 2*(∏ p ∈ C, (p-1)) < (∏ p ∈ C,p) at ratio
  change J < 2 ^ ((12+8*Nat.log 2 (∏ p ∈ C,p))*
      2^((∏ p ∈ C,(p-1)).factorization 2 - 2)) at height
  rw [cz] at ratio height len cp
  exact finishCase one two J Z k D E r len cp ratio height miss big div lay et dt
    three hc hr top small tight sq low

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
