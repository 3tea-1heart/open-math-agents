import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

-- Reduction Erdos853.erdos_853.parts.i.R1.H2.R2 of step Erdos853.erdos_853.parts.i.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R2

/-!
Even prime gaps from two finite counts of products of primes.

Fix k and put z = 2^(k+2). In (z,z³] sieve out all multiples of primes
at most z. Collect in S the starts of gaps of length 2k between
consecutive survivors. Every prime in this interval survives, so no
interior point of such a gap can be prime.

The survivors can still be composite. Each composite survivor is a
product of precisely two primes p ≤ q with z < p ≤ q ≤ z². Indeed
its smallest prime factor exceeds z and the quotient is below z²,
so a composite quotient would give a smaller prime factor.

For a fixed distance, each product specifies at most one start on
each side. The finite cover in count_gaps gives a quantitative lower
bound on the number of genuine prime starts by subtracting two counts
of ordered-by-size factor pairs from the number of sieved starts.
The same product may occur on both sides. Squares are included.

It suffices to bound each one-sided count by half the total, with
strict inequality on the left. Both estimates remain open. They
involve a single finite sieve per k and no assumption of infinitely
many occurrences of any prescribed gap.
-/

private lemma two_factors {z m : ℕ} (hz : 1 ≤ z) (hlo : z < m) (hhi : m ≤ z^3)
    (rough : z < m.minFac) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, z < p ∧ p ≤ q ∧ q ≤ z^2 ∧ p.Prime ∧ q.Prime ∧ p*q = m := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpz : z < p := rough
  have eq : p*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hb : q < z^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [eq]
    calc
      _ ≤ z^3 := hhi
      _ = z*z^2 := by ring
      _ < p*z^2 := Nat.mul_lt_mul_of_pos_right hpz (by positivity)
  have hq : q.Prime := by
    by_contra hn
    have hmin : p ≤ q.minFac := by
      apply Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      exact dvd_trans (Nat.minFac_dvd q) (by rw [← eq];exact Nat.dvd_mul_left _ _)
    have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hn
    have := Nat.pow_le_pow_left (show z ≤ q.minFac by omega) 2
    omega
  exact ⟨p,q,hpz,hpq,hb.le,hp,hq,eq⟩

private lemma count_gaps (k z : ℕ) (hz : 1 ≤ z) :
  let S := (Finset.Ioc z (z^3-2*k)).filter fun n =>
    z < n.minFac ∧ z < (n+2*k).minFac ∧
    ((Finset.Ico 1 (2*k)).filter fun j => z < (n+j).minFac) = ∅
  let F := (Finset.Ioc z (z^2)).filter Nat.Prime
  let L := (F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∈ S
  let R := (F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2-2*k ∈ S
  S.card ≤ (S.filter fun n => n.Prime ∧ (n+2*k).Prime).card + L.card + R.card := by
  intro S F L R
  let G := S.filter fun n => n.Prime ∧ (n+2*k).Prime
  let left := L.image (fun t => t.1*t.2)
  let right := R.image (fun t => t.1*t.2-2*k)
  have cover : S ⊆ G ∪ left ∪ right := by
    intro n hn
    obtain ⟨lim,ha,hb,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨low,up⟩ := Finset.mem_Ioc.mp lim
    have mem (p q : ℕ) (hp : z < p) (hpq : p ≤ q) (hq : q ≤ z^2)
        (p₁ : p.Prime) (p₂ : q.Prime) : (p,q) ∈ F ×ˢ F :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp,hpq.trans hq⟩,p₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.trans_le hpq,hq⟩,p₂⟩⟩
    by_cases h : n.Prime
    · by_cases h' : (n+2*k).Prime
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hn,h,h'⟩))))
      · obtain ⟨p,q,hp,hpq,hq,p₁,p₂,eq⟩ :=
          two_factors hz (show z < n+2*k by omega) (by omega) hb h'
        have e : p*q-2*k = n := by omega
        exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
          ⟨(p,q),Finset.mem_filter.mpr ⟨mem p q hp hpq hq p₁ p₂,hpq,show p*q-2*k ∈ S by rwa [e]⟩,e⟩))
    · obtain ⟨p,q,hp,hpq,hq,p₁,p₂,eq⟩ := two_factors hz low (by omega) ha h
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(p,q),Finset.mem_filter.mpr ⟨mem p q hp hpq hq p₁ p₂,hpq,show p*q ∈ S by rwa [eq]⟩,eq⟩))))
  have cardL : left.card ≤ L.card := Finset.card_image_le
  have cardR : right.card ≤ R.card := Finset.card_image_le
  change S.card ≤ G.card + L.card + R.card
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left cardL _)) cardR))

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
  let z := 2^(k+2)
  let S := (Finset.Ioc z (z^3-2*k)).filter fun n =>
    z < n.minFac ∧ z < (n+2*k).minFac ∧
    ((Finset.Ico 1 (2*k)).filter fun j => z < (n+j).minFac) = ∅
  let F := (Finset.Ioc z (z^2)).filter Nat.Prime
  2 * ((F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∈ S).card < S.card

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
  let z := 2^(k+2)
  let S := (Finset.Ioc z (z^3-2*k)).filter fun n =>
    z < n.minFac ∧ z < (n+2*k).minFac ∧
    ((Finset.Ico 1 (2*k)).filter fun j => z < (n+j).minFac) = ∅
  let F := (Finset.Ioc z (z^2)).filter Nat.Prime
  2 * ((F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2-2*k ∈ S).card ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1.H2 := by
  intro h₁ h₂ k hk
  let z := 2^(k+2)
  let S := (Finset.Ioc z (z^3-2*k)).filter fun n =>
    z < n.minFac ∧ z < (n+2*k).minFac ∧
    ((Finset.Ico 1 (2*k)).filter fun j => z < (n+j).minFac) = ∅
  let F := (Finset.Ioc z (z^2)).filter Nat.Prime
  let L := (F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∈ S
  let R := (F ×ˢ F).filter fun t => t.1 ≤ t.2 ∧ t.1*t.2-2*k ∈ S
  let G := S.filter fun n => n.Prime ∧ (n+2*k).Prime
  have hl : 2 * L.card < S.card := h₁ k hk
  have hr : 2 * R.card ≤ S.card := h₂ k hk
  have upper : S.card ≤ G.card + L.card + R.card :=
    count_gaps k z (Nat.one_le_pow _ _ (by decide))
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
  obtain ⟨hs,pp,pq⟩ := Finset.mem_filter.mp hp
  obtain ⟨lim,_,_,empty⟩ := Finset.mem_filter.mp hs
  have hzp := (Finset.mem_Ioc.mp lim).1
  refine ⟨p,pp,pq,?_⟩
  intro m lo hi prime
  have hj : m-p ∈ Finset.Ico 1 (2*k) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have bad : m-p ∈ (Finset.Ico 1 (2*k)).filter (fun j => z < (p+j).minFac) := by
    apply Finset.mem_filter.mpr
    refine ⟨hj,?_⟩
    rw [Nat.add_sub_of_le lo.le, prime.minFac_eq]
    exact hzp.trans lo
  rw [empty] at bad
  exact Finset.notMem_empty _ bad

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R2
