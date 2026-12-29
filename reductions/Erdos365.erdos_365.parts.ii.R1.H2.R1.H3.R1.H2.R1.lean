import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1

/-!
# Proper Pell powers and a cubic factor in x²−1

A refinement of #386186 for @bennybuoy's discriminant step #277134.
For d dividing r*z, put g = gcd(d,z) and c = d/g. Then c divides r.
Write z = g*h. We count g at fixed c in x²−1 = c*g³*h².
The large-index range costs at most (m+1)³ values of d.

H1 is the integer specialization of OpenAI's log_radical_bound to
1 + (x²−1) = x² with loss 1/A. The comparison with a prime cover w
uses rad(x²(x²−1)) ≤ w. H1 is a hypothesis, not an external import.
H2 may choose any fixed A and only concerns the surviving narrow range.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1_H2_R1
open Pell Finset

def H1 : Prop :=
  ∀ A : ℕ, 3 ≤ A → ∃ T : ℕ, ∀ x w : ℕ, 1 < x → T ≤ x → x ≤ w →
    (∀ p : ℕ, p.Prime → p ∣ x^2 * (x^2-1) → p ∣ w) →
    (x^2)^A ≤ w^A * x^2

def H2 : Prop :=
  ∃ A k M : ℕ, 3 ≤ A ∧ ∀ m : ℕ, M ≤ m → ∀ c : ℕ, 2 ≤ c → c ≤ m+1 →
    Nat.log 2 m * (A*c) < 4*(m+2) →
    ∃ S : Finset ℕ, S.card ≤ m^k ∧
      ∀ g h x : ℕ, Squarefree (c*g) → c.Coprime h → 0 < h → 1 < x →
        x^2 = 1 + c*g^3*h^2 → x^c ≤ 2*2^m+1 →
        (m+1)^3 < c*g → g^A ≤ c^A*x^4 → g ∈ S

lemma conductor_bound {A T d x z r : ℕ} (abc : ∀ x w : ℕ, 1 < x → T ≤ x → x ≤ w →
      (∀ p : ℕ, p.Prime → p ∣ x^2 * (x^2-1) → p ∣ w) →
      (x^2)^A ≤ w^A * x^2)
    (hx : 1 < x) (ht : T ≤ x) (hz : 0 < z) (hr : 0 < r)
    (eq : x^2 = 1 + d*z^2) (div : d ∣ r*z) :
    d^A ≤ (r^2)^A * x^4 := by
  have high := abc x (x*(r*z)) hx ht (by
    have hp : 0 < r*z := by positivity
    simpa using Nat.mul_le_mul_left x hp) (by
    intro p hp h
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _
    rw [eq,Nat.add_sub_cancel_left] at h
    apply dvd_mul_of_dvd_right
    rcases hp.dvd_mul.mp h with h|h
    · exact h.trans div
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _)
  have x0 : 0 < x := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((x^2)^A)^2 by positivity)
  calc
    _ ≤ ((x*(r*z))^A)^2 * (x^2)^2 * d^A := by
      have H := Nat.pow_le_pow_left high 2
      rw [mul_pow] at H
      exact Nat.mul_le_mul_right _ H
    _ = ((x^2)^A * (r^2)^A * (z^2*d)^A) * x^4 := by
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ ((x^2)^A * (r^2)^A * (x^2)^A) * x^4 := by
      have h : z^2*d ≤ x^2 := by rw [mul_comm]; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    _ = _ := by ring

lemma tail {A T d x z r m : ℕ} (abc : ∀ x w : ℕ, 1 < x → T ≤ x → x ≤ w →
      (∀ p : ℕ, p.Prime → p ∣ x^2 * (x^2-1) → p ∣ w) →
      (x^2)^A ≤ w^A * x^2) (hA : 0 < A)
    (hT : T ≤ m) (hm : 1 ≤ m) (hx : 1 < x) (hz : 0 < z) (hr : 0 < r)
    (eq : x^2 = 1 + d*z^2) (div : d ∣ r*z)
    (cap : x^r ≤ 2*2^m+1)
    (far : 4*(m+2) ≤ Nat.log 2 m * (A*r)) : d ≤ (m+1)^3 := by
  have hc : x^r < 2^(m+2) := by
    rw [pow_add]
    have h : 0 < 2^m := by positivity
    norm_num
    omega
  have rsmall : r ≤ m+1 := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show m+2 ≤ r by omega)).trans
      (Nat.pow_le_pow_left hx r)
    omega
  by_cases ht : T ≤ x
  · have hs : x^4 ≤ m^A := by
      apply le_of_not_gt
      intro bad
      have gr : (m^A)^r < (x^4)^r := Nat.pow_lt_pow_left bad hr.ne'
      have ll := Nat.pow_le_pow_right (by decide : 0 < 2) far
      rw [pow_mul 2 (Nat.log 2 m),mul_comm 4 (m+2),pow_mul] at ll
      have hh := ll.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : m ≠ 0)) _)
      rw [← pow_mul m,← pow_mul x,mul_comm 4 r,pow_mul x] at gr
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hc.le 4).trans hh)) gr
    have b := conductor_bound abc hx ht hz hr eq div
    have e : d^A ≤ (r^2*m)^A := b.trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs)
    have h : d ≤ r^2*m := le_of_not_gt (fun h => (Nat.pow_lt_pow_left h hA.ne').not_ge e)
    exact h.trans (by rw [show (m+1)^3=(m+1)^2*(m+1) by ring]
                      exact Nat.mul_le_mul (Nat.pow_le_pow_left rsmall _) (by omega))
  · have h : d ≤ x^2 := by
      have := Nat.mul_le_mul_left d (show 1 ≤ z^2 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hz.ne'))
      omega
    exact h.trans ((Nat.pow_le_pow_left (show x ≤ m+1 by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))



lemma least_index {d z r : ℕ} (hd : 0 < d) (div : d ∣ r*z) :
    d / Nat.gcd d z ∣ r := by
  let g := Nat.gcd d z
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hc : Nat.Coprime (d / g) (z / g) := Nat.coprime_div_gcd_div_gcd hg
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d z),mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right d z)]
  exact div

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro h1 ⟨A,k,M,hA,count⟩
  obtain ⟨T,abc⟩ := h1 A hA
  refine ⟨max 6 (k+2)+1,max 2 (max T M),fun m hm => ?_⟩
  let I := (Icc 2 (m+1)).filter (fun c => Nat.log 2 m * (A*c) < 4*(m+2))
  have sets (c) (hc : c ∈ I) := count m (by omega) c
    (mem_Icc.mp (mem_filter.mp hc).1).1 (mem_Icc.mp (mem_filter.mp hc).1).2
    (mem_filter.mp hc).2
  choose! S cardS memS using sets
  let U := fun c => (S c).image (fun g => c*g)
  refine ⟨Icc 1 ((m+1)^3) ∪ I.biUnion U,?_,?_⟩
  · have hm2 : m+1 ≤ m^2 := by nlinarith [show 2 ≤ m by omega]
    have hi : I.card ≤ m^2 :=
      (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have hsmall : (Icc 1 ((m+1)^3)).card ≤ m^6 := by
      simp only [Nat.card_Icc,Nat.add_sub_cancel]
      rw [show 6 = 2*3 by decide,pow_mul]
      exact Nat.pow_le_pow_left hm2 _
    have hlarge : (I.biUnion U).card ≤ m^(k+2) := by
      calc
        _ ≤ ∑ c ∈ I, (U c).card := card_biUnion_le
        _ ≤ ∑ _c ∈ I, m^k := sum_le_sum fun c hc => card_image_le.trans (cardS c hc)
        _ = I.card * m^k := by simp
        _ ≤ m^2 * m^k := Nat.mul_le_mul_right _ hi
        _ = _ := by rw [pow_add,mul_comm]
    apply (card_union_le _ _).trans
    have hl := hsmall.trans (Nat.pow_le_pow_right (by omega : 0 < m) (le_max_left 6 (k+2)))
    have hr := hlarge.trans (Nat.pow_le_pow_right (by omega : 0 < m) (le_max_right 6 (k+2)))
    rw [pow_succ]
    exact (Nat.add_le_add hl hr).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  intro d hd a ha non r hr cap div
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  rw [mem_union]
  by_cases small : d ≤ (m+1)^3
  · exact Or.inl (mem_Icc.mpr ⟨hd0,small⟩)
  right
  let x := a.x.toNat
  let z := a.y.toNat
  have hx : 1 < x := by have := ha.1; unfold x; omega
  have hz : 0 < z := by have := ha.2.1; unfold z; omega
  have tx : (x : ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  have tz : (z : ℤ) = a.y := Int.toNat_of_nonneg ha.2.1.le
  have eq : x^2 = 1+d*z^2 := by
    have e := a.prop_x
    rw [← tx,← tz] at e
    exact_mod_cast e
  rw [← tz] at div non
  rw [← tx] at cap
  have dn : d ∣ r*z := by exact_mod_cast div
  have cn : x^r ≤ 2*2^m+1 := by exact_mod_cast cap
  let g := Nat.gcd d z
  let c := d/g
  let h := z/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  have dc : c*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have zh : h*g = z := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : 2 ≤ c := by
    by_contra! hlt
    have ce : c = 1 := by
      have cp : 0 < c := Nat.pos_of_ne_zero (by intro h0; rw [h0,zero_mul] at dc; omega)
      omega
    rw [ce,one_mul] at dc
    apply non
    have dz : d ∣ z := dc ▸ (show g ∣ z from Nat.gcd_dvd_right _ _)
    exact_mod_cast dz
  have cr : c ≤ r := Nat.le_of_dvd (by omega) (least_index hd0 dn)
  have cm : c ≤ m+1 := by
    by_contra! high
    have h0 := (Nat.pow_le_pow_right (by decide : 0 < 2) (show m+2 ≤ r by omega)).trans
      ((Nat.pow_le_pow_left hx r).trans cn)
    rw [pow_add] at h0
    have hp : 0 < 2^m := by positivity
    norm_num at h0
    omega
  have capc := (Nat.pow_le_pow_right (by omega : 0 < x) cr).trans cn
  have cd : d ∣ c*z := by
    refine ⟨h,?_⟩
    calc
      _ = c*(h*g) := by rw [zh]
      _ = c*g*h := by ring
      _ = d*h := by rw [dc]
  have ci : c ∈ I := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hc,cm⟩,?_⟩
    by_contra! far
    exact small (tail abc (by omega) (by omega) (by omega : 1 ≤ m) hx hz (by omega) eq cd capc far)
  refine mem_biUnion.mpr ⟨c,ci,mem_image.mpr ⟨g,?_,dc⟩⟩
  have ht : T ≤ x := by
    by_contra! hlt
    have hdx : d ≤ x^2 := by
      have := Nat.mul_le_mul_left d (show 1 ≤ z^2 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hz.ne'))
      omega
    exact small (hdx.trans ((Nat.pow_le_pow_left (show x ≤ m+1 by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))))
  apply memS c ci g h x (by rwa [dc]) (Nat.coprime_div_gcd_div_gcd hg)
    (Nat.pos_of_ne_zero (by intro h0; rw [h0,zero_mul] at zh; omega)) hx _ capc
    (by rw [dc];omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < c^A by positivity)
    rw [← mul_pow,dc,← mul_assoc,← mul_pow,← sq]
    exact conductor_bound abc hx ht hz (by omega) eq cd
  · calc
      _ = 1 + (c*g)*(h*g)^2 := by rw [dc,zh,eq]
      _ = _ := by ring

end OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1_H3_R1_H2_R1

