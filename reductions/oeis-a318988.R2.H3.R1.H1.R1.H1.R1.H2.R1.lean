import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387751
-- The square decomposition and the prime-count argument are adapted
-- from the other sign. Here both support ratios are strict.
open Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1 (even_parts even_pred extend grow odd_gcd)

-- Peel squares from the cofactor of the radical. This keeps every
-- mandatory prime in the coefficient even if its valuation was even.
lemma peel {O : ℕ} (po : 0 < O) (m : ℕ) (pm : 0 < m) (hm : m ∣ O) :
    ∃ f u : ℕ, f ∣ (∏ p ∈ O.primeFactors, p) ∧ m = f*u^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases sm : Squarefree m
    · refine ⟨m,1,?_,by simp⟩
      have sub : m.primeFactors ⊆ O.primeFactors := by
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors hp).trans hm) po.ne'
      have dv : (∏ p ∈ m.primeFactors, p) ∣ ∏ p ∈ O.primeFactors, p :=
        ⟨∏ p ∈ O.primeFactors \ m.primeFactors, p, by
          rw [← Finset.prod_sdiff sub, Nat.mul_comm]⟩
      rwa [Nat.prod_primeFactors_of_squarefree sm] at dv
    · unfold Squarefree at sm
      push Not at sm
      obtain ⟨a,⟨b,hb⟩,na⟩ := sm
      have one : a ≠ 1 := fun e => na (e.symm ▸ isUnit_one)
      have bp : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hb; omega)
      have ap : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul,zero_mul] at hb; omega)
      have less : b < m := by
        have aa : 1 < a*a := by nlinarith [show 2 ≤ a by omega]
        have := Nat.mul_lt_mul_of_pos_right aa bp
        rwa [one_mul,← hb] at this
      have db : b ∣ m := by rw [hb]; exact dvd_mul_left _ _
      obtain ⟨f,u,fd,bu⟩ := ih b less bp (db.trans hm)
      exact ⟨f,a*u,fd,by rw [hb,bu]; ring⟩

lemma shape {O : ℕ} (po : 0 < O) (odd : ¬2 ∣ O) :
    let A := ∏ p ∈ O.primeFactors, p
    ∃ f u : ℕ, f ∣ A ∧ 0 < u ∧ O = A*f*u^2 ∧ O%8 = (A*f)%8 := by
  intro A
  have d : A ∣ O := Nat.prod_primeFactors_dvd O
  obtain ⟨m,hm⟩ := d
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
  obtain ⟨f,u,fd,eq⟩ := peel po m mp (show m ∣ O by rw [hm]; exact dvd_mul_left _ _)
  have oform : O = A*f*u^2 := by rw [hm,eq,mul_assoc]
  have uo : ¬2 ∣ u := fun h => odd (oform.symm ▸
    (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) (A*f)))
  have parity : u^2%8 = 1 := by
    have chk : ∀ a : Fin 8, a.val%2 ≠ 0 → a.val^2%8 = 1 := by decide
    rw [Nat.pow_mod]
    exact chk ⟨u%8,by omega⟩ (by change u%8%2 ≠ 0; omega)
  refine ⟨f,u,fd,by omega,oform,?_⟩
  rw [oform,Nat.mul_mod,parity,mul_one,Nat.mod_mod]

-- When no odd prime occurs on the even side, every predecessor on
-- the other side must be a power of two. This forces a small radical.
lemma mustOccur {E O u : ℕ} (big : 510 < E)
    (hi : ∀ p ∈ O.primeFactors, 2 < p ∧ p ≤ 113)
    (dv : u ∣ ∏ p ∈ O.primeFactors, (p-1))
    (fact : E = 2*u*(∏ p ∈ E.primeFactors.erase 2, p))
    (tot : E.totient = u*(∏ p ∈ E.primeFactors.erase 2, (p-1)))
    (eq : E.totient = O.totient) : (E.primeFactors.erase 2).Nonempty := by
  by_contra empty
  have ew := Finset.not_nonempty_iff_eq_empty.mp empty
  rw [ew,prod_empty,mul_one] at fact tot
  let S : Finset ℕ := {3,5,17}
  have chk : ∀ p : Fin 114, p.val.Prime → 2 < p.val →
      p.val ∈ S ∨ ∃ q : Fin 57, q.val.Prime ∧ 2 < q.val ∧ q.val ∣ p.val-1 := by
    decide +kernel
  have sub : O.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pl,pu⟩ := hi p hp
    rcases chk ⟨p,by omega⟩ (Nat.prime_of_mem_primeFactors hp) pl with good|⟨q,pr,gt,dq⟩
    · exact good
    have div : q.val ∣ O.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      exact dvd_mul_of_dvd_right (dq.trans
        (Finset.dvd_prod_of_mem (fun p => p-1) hp)) _
    rw [← eq,tot] at div
    have mem : q.val ∈ E.primeFactors.erase 2 :=
      mem_erase.mpr ⟨by omega,pr.mem_primeFactors
        (show q.val ∣ E by rw [fact]; exact dvd_mul_of_dvd_right div _) (by omega)⟩
    exact False.elim (empty ⟨_,mem⟩)
  have bd : (∏ p ∈ O.primeFactors, (p-1)) ∣ ∏ p ∈ S, (p-1) :=
    ⟨∏ p ∈ S \ O.primeFactors, (p-1),by rw [← Finset.prod_sdiff sub,Nat.mul_comm]⟩
  have lim : (∏ p ∈ S, (p-1)) = 128 := by decide
  rw [lim] at bd
  have low := Nat.le_of_dvd (by decide : 0 < 128) (dv.trans bd)
  omega

-- If V is the product of the predecessors on the odd side and
-- 2^(i+h) does not divide V then there are at most i odd primes
-- on the even side. Use h=3 for a multiple of eight, h=2 otherwise.
lemma height {E O K : ℕ} (big : 510 < E) (fe : 4 ∣ E)
    (sm : ∀ p ∈ O.primeFactors, 2 < p ∧ p ≤ 113)
    (odd : ¬2 ∣ O) (co : E.Coprime O)
    (lo : E ≤ O+3) (hi : O ≤ E+3)
    (eq : E.totient = O.totient) (top : K ≤ 6*E) :
    let B := ∏ p ∈ O.primeFactors, p
    let V := ∏ p ∈ O.primeFactors, (p-1)
    2*V < B ∧
    ∀ h : ℕ, (h = 2 ∨ (h = 3 ∧ 8 ∣ E)) →
    ∀ i : ℕ, i ≤ 17 → ¬ 2^(i+h) ∣ V → K ≤ (18*B)^(2^i) := by
  intro B V
  have pe : 0 < E := by omega
  have bp : 0 < B := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have vp : 0 < V := Finset.prod_pos fun _ h =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have vb : V ≤ B := Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  let W := E.primeFactors.erase 2
  let u := E / ∏ p ∈ E.primeFactors, p
  let v := O / B
  obtain ⟨hw,ee,et,du,fu⟩ := even_parts pe fe
  change E = 2*u*(∏ p ∈ W, p) at ee
  have prod : O = v*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm
  have cross : u*(∏ p ∈ W, (p-1)) = v*V := by
    rw [← et, eq]
    exact Nat.totient_eq_div_primeFactors_mul O
  have vd : v ∣ O := ⟨B,prod⟩
  have cp : u.Coprime v :=
    Nat.Coprime.of_dvd (show u ∣ E from ⟨∏ p ∈ E.primeFactors, p,
      (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd E)).symm⟩) vd co
  have dv : u ∣ V := cp.dvd_of_dvd_mul_left ⟨∏ p ∈ W, (p-1),cross.symm⟩
  have hu : 2 ≤ u := by
    have up : 0 < u := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero,zero_mul] at ee; omega)
    exact Nat.le_of_dvd up du
  have e : B*(u*(∏ p ∈ W, (p-1))) = V*O := by rw [cross,prod]; ac_rfl
  constructor
  · have ne := mustOccur big sm dv ee et eq
    have loss := OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1.strict_loss
      (W := W) (fun p hp => (hw p hp).1.pos) ne
    have pred : (∏ p ∈ W, (p-1)) + 1 ≤ ∏ p ∈ W, p := loss
    have drop : 2*V*O+4*B ≤ E*B := by
      rw [mul_assoc, ← e,ee]
      nlinarith only [Nat.mul_le_mul_right B hu, Nat.mul_le_mul_right B
        (Nat.mul_le_mul_left u pred)]
    by_contra! h
    nlinarith only [drop,Nat.mul_le_mul_right O h,Nat.mul_le_mul_right B lo,bp]
  intro h hh i bound hd
  have small : W.card ≤ i := by
    by_contra! big
    have power : 2^(h-1) ∣ u := by
      rcases hh with rfl|⟨rfl,eight⟩
      · exact du
      · exact fu eight
    have count : 2^(i+1) ∣ ∏ p ∈ W, (p-1) :=
      (pow_dvd_pow (2 : ℕ) big).trans (even_pred hw)
    have even : 2^(i+h) ∣ v*V := by
      rw [← cross,show i+h = h-1+(i+1) by omega,pow_add]
      exact Nat.mul_dvd_mul power count
    have cv : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hv => odd (hv.trans vd))
    exact hd ((cv.pow_left _).dvd_of_dvd_mul_left even)
  have size : (18*B)*(∏ p ∈ W, p) ≤ (18*B)^(2^W.card) := by
    apply grow
    rw [ee] at lo hi
    exact fun _ hx lt => extend (W := W) (fun p h => (hw p h).2)
      (small.trans bound) hu vp e lo hi hx lt
  have ub := (Nat.le_of_dvd vp dv).trans vb
  apply top.trans
  rw [ee,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 6*(2*u) ≤ 18*B by omega)).trans
    (size.trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by decide) small)))

lemma coprimeShift (E O : ℕ) (odd : ¬3 ∣ O)
    (gap : E+3 = O) : E.Coprime O := by
  have a := Nat.gcd_dvd_left E O
  have b := Nat.gcd_dvd_right E O
  have dvd : E.gcd O ∣ 3 := (Nat.dvd_add_right a).mp (show E.gcd O ∣ E+3 by rwa [gap])
  rcases (Nat.dvd_prime Nat.prime_three).mp dvd with r|r
  · exact r
  · exact False.elim (odd (r ▸ b))

lemma supports {z j : ℕ} (zp : 0 < z) (jp : 0 < j) (co : z.Coprime j)
    (zo : ¬2 ∣ z) (jo : ¬2 ∣ j)
    (hi : ∀ p ∈ (z*j).primeFactors, p ≤ 113) :
    Disjoint z.primeFactors j.primeFactors ∧
    (z*j).primeFactors = z.primeFactors ∪ j.primeFactors ∧
    (∀ p ∈ z.primeFactors ∪ j.primeFactors, p.Prime ∧ 2 < p ∧ p ≤ 113) := by
  have eq := Nat.primeFactors_mul zp.ne' jp.ne'
  refine ⟨?_,eq,?_⟩
  · apply Finset.disjoint_left.mpr
    intro p hz hj
    have d := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hz) (Nat.dvd_of_mem_primeFactors hj)
    rw [co.gcd_eq_one] at d
    exact (Nat.prime_of_mem_primeFactors hz).ne_one (Nat.eq_one_of_dvd_one d)
  · rw [← eq]
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    refine ⟨pr,lt_of_le_of_ne pr.two_le ?_,hi p hp⟩
    rintro rfl
    exact (Nat.prime_two.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).elim zo jo

lemma filters {z j a b u v : ℕ} (ze : 3*z = a*u^2) (je : j = b*v^2)
    (link : 3*z+2 = j) :
    (∀ p ∈ z.primeFactors, ∃ w : ℕ, w < p ∧ b*w^2%p = 2%p) ∧
    (∀ p ∈ j.primeFactors, ∃ w : ℕ, w < p ∧ (a*w^2+2)%p = 0) := by
  have cut (C t p : ℕ) : Nat.ModEq p (C*(t%p)^2) (C*t^2) :=
    ((show Nat.ModEq p (t%p) t from Nat.mod_mod _ _).pow 2).mul_left C
  constructor
  · intro p hp
    refine ⟨v%p,Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos,?_⟩
    have eq : b*(v%p)^2%p = b*v^2%p := cut b v p
    have h := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 3
    rw [eq,← je,← link,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod]
  · intro p hp
    refine ⟨u%p,Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos,?_⟩
    have eq : (a*(u%p)^2+2)%p = (a*u^2+2)%p := (cut a u p).add_right 2
    rw [eq,← ze,link]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hp)

-- Both odd arguments are 3 modulo eight.
def H1 : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*V < B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 3 → (B*g)%8 = 3 →
      let a := 3*A*f
      let b := B*g
      (∀ p ∈ P, ∃ w : ℕ, w < p ∧ b*w^2%p = 2%p) →
      (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ (a*w^2+2)%p = 0) →
      ∀ u v : ℕ, 0 < u → 0 < v →
        let K := b*v^2+1
        K ≤ (2^108)^(2^17) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+2) ∣ T → K ≤ (18*A)^(2^i)) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+3) ∣ V → K ≤ (18*B)^(2^i)) →
        a*u^2+2 ≠ b*v^2

-- Both odd arguments are 7 modulo eight.
def H2 : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*V < B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 7 → (B*g)%8 = 7 →
      let a := 3*A*f
      let b := B*g
      (∀ p ∈ P, ∃ w : ℕ, w < p ∧ b*w^2%p = 2%p) →
      (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ (a*w^2+2)%p = 0) →
      ∀ u v : ℕ, 0 < u → 0 < v →
        let K := b*v^2+1
        K ≤ (2^108)^(2^17) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+3) ∣ T → K ≤ (18*A)^(2^i)) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+2) ∣ V → K ≤ (18*B)^(2^i)) →
        a*u^2+2 ≠ b*v^2

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro three seven z j tr res link E D y x low cap count req high _large _small both
  change 1268393623316648 ≤ j-3 at low
  have zp : 0 < z := by omega
  have jp : 0 < j := by omega
  have zo : ¬2 ∣ z := by omega
  have jo : ¬2 ∣ j := by omega
  have cop := odd_gcd zo (Or.inr link)
  obtain ⟨dis,un,prime⟩ := supports zp jp cop zo jo high
  change (z*j).primeFactors.card = 21 at count
  change ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ (z*j).primeFactors at req
  rw [un] at count req
  have inP := Nat.prime_three.mem_primeFactors tr zp.ne'
  let A := ∏ p ∈ z.primeFactors, p
  let B := ∏ p ∈ j.primeFactors, p
  obtain ⟨f,u,fd,up,zu,modz⟩ := shape zp zo
  obtain ⟨g,v,gd,vp,jv,modj⟩ := shape jp jo
  have ae : 3*z = 3*A*f*u^2 := by rw [zu]; ring
  have norm : 3*A*f*u^2+2 = B*g*v^2 := by rw [← ae,link,← jv]
  obtain ⟨rP,rQ⟩ := filters ae jv link
  have ce : E.Coprime z := by
    rw [Nat.coprime_comm]
    unfold E
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have cd := coprimeShift D j (by omega) (by unfold D; omega)
  change j = B*g*v^2 at jv
  obtain ⟨left,hp⟩ := height (K := B*g*v^2+1) (E := E) (by unfold E; omega)
    (by unfold E; omega) (fun p h => (prime p (mem_union_left _ h)).2)
    zo ce (by unfold E; omega) (by unfold E; omega) both.1 (by unfold E; omega)
  obtain ⟨right,hq⟩ := height (K := B*g*v^2+1) (E := D) (by unfold D; omega)
    (by unfold D; omega) (fun p h => (prime p (mem_union_right _ h)).2)
    jo cd (by unfold D; omega) (by unfold D; omega) both.2 (by unfold D; omega)
  rw [jv] at cap
  rcases (show z%8 = 3 ∨ z%8 = 7 by omega) with hz|hz
  · exact three _ _ dis inP count req prime left right f g fd gd (modz.symm.trans hz)
      (modj.symm.trans (by omega)) rP rQ u v up vp cap
      (hp 2 (Or.inl rfl)) (hq 3 (Or.inr ⟨rfl,by unfold D; omega⟩)) norm
  · exact seven _ _ dis inP count req prime left right f g fd gd (modz.symm.trans hz)
      (modj.symm.trans (by omega)) rP rQ u v up vp cap
      (hp 3 (Or.inr ⟨rfl,by unfold E; omega⟩)) (hq 2 (Or.inl rfl)) norm

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1
