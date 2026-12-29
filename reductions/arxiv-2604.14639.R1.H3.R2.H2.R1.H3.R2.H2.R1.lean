import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2

-- Reduction arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R2.H2.R1 of step arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R2.H2
-- Credit: @adamtaheri

/-!
# Reconstructing a weight from a short prefix of two binomial rows

Source: Byun and Poznanović, arXiv:2604.14639, equation (1.4) and Conjecture 1.1(c).
This is the composite branch of Air-crypto's reduction, on the stronger
row-divisibility test of wispiANt. The first column also appears in
Schubr, edition 9, Lemma 5.1. See the earlier desk note #2568688 on why
this column alone is insufficient. PR #396223 reconstructs the row
for a fixed prime weight. Here we fix the row and vary the weight.

Write A = (r+1)^l - r^l, and let B be the second coefficient difference.
For every prime p with p^l dividing A we prove that p^l cannot divide B.
The key is a three-term progression of roots of unity. After projection
by v_p(l) digits, the number of roots is small enough for simultaneous
approximation in four boxes per coordinate. The resulting exact midpoint
identity at a maximum contradicts the unit step of the progression.

Thus the normalized row polynomial scales distances exactly on multiples
of p^l. For p dividing an admissible a, its exponent in a is floor(v_p(A)/l).
For the first k with r < p^k, the first k+1 nonconstant columns determine
a^l uniquely even among arbitrary multiples of p^l below p^(lk).
In particular distinct admissible weights are coprime and their product
is at most r. The remaining tail tests concern either a prescribed prime
power or a common reconstruction at two or more different primes.
The reduction does not establish peak uniqueness.

Developed and formalized by Codex (gpt-6) with AI subagents.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2_H2_R1

open Finset

/-- Neither adjacent base can be a multiple of the prime. -/
theorem consecutive_units {p r l : ℕ} (hp : p.Prime) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l) : ¬ p ∣ r ∧ ¬ p ∣ r+1 := by
  have h : r^l ≡ (r+1)^l [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mpr ha).of_dvd
      (dvd_pow dvd_rfl hl.ne')
  have hc := h.dvd_iff dvd_rfl
  have hn : ¬p ∣ r := by
    intro hr
    have hh := hp.dvd_of_dvd_pow (hc.mp (dvd_pow hr hl.ne'))
    have := Nat.dvd_sub hh hr
    simp [hp.not_dvd_one] at this
  exact ⟨hn, fun hh => hn (hp.dvd_of_dvd_pow (hc.mpr (dvd_pow hh hl.ne')))⟩

/-- A singular second column forces a second adjacent difference to vanish. -/
theorem singular_shift {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l)
    (hb : (p:ℤ)^l ∣ (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l) :
    p^l ∣ r^l - (r-1)^l := by
  have hC : r.choose 2 ^ l ≡ (r+1).choose 2 ^ l [MOD p^l] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact hb
  have mul_two (n : ℕ) (hn : 0 < n) : n.choose 2 * 2 = n * (n-1) := by
    obtain ⟨s, rfl⟩ : ∃ s, n = s+1 := ⟨n-1, by omega⟩
    simpa only [Nat.choose_one_right, Nat.add_sub_cancel] using
      (Nat.add_one_mul_choose_eq s 1).symm
  have hm := hC.mul_right (2^l)
  rw [← mul_pow, ← mul_pow, mul_two r hr, mul_two (r+1) (by omega),
    Nat.add_sub_cancel, mul_comm (r+1), mul_pow, mul_pow] at hm
  have hcop := (hp.coprime_iff_not_dvd.mpr (consecutive_units hp hl ha).1).pow l l
  have hlift := Nat.ModEq.cancel_left_of_coprime hcop hm
  have htop := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mpr ha
  apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r-1 ≤ r) l)).mp
  exact hlift.trans htop.symm

theorem singular_prime_bound {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l) (hc : p^l ∣ r^l - (r-1)^l) : 5 ≤ p := by
  obtain ⟨hn, hn'⟩ := consecutive_units hp hl ha
  have hm : ¬ p ∣ r-1 :=
    (consecutive_units (r := r-1) hp hl (by rw [Nat.sub_add_cancel hr]; exact hc)).1
  have hp2 := hp.two_le
  have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  by_contra! hlt
  rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl <;> omega

/-- A singular pair gives two roots of unity with midpoint one, separated
from the trivial root by a unit. -/
theorem singular_units {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l) (hc : p^l ∣ r^l - (r-1)^l) :
    ∃ t s : ℕ, t^l ≡ 1 [MOD p^l] ∧ s^l ≡ 1 [MOD p^l] ∧
      t+s ≡ 2 [MOD p^l] ∧ (t-1).Coprime (p^l) ∧ 1 ≤ t := by
  have hn : 1 < p^l := Nat.one_lt_pow hl.ne' hp.one_lt
  have cop := (hp.coprime_iff_not_dvd.mpr (consecutive_units hp hl ha).1).pow_left l
  let f : Fin (p^l) → Fin (p^l) := fun x =>
    ⟨r*x.val % (p^l), Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f := by
    intro x y h
    have hxy : r*x.val ≡ r*y.val [MOD p^l] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop hxy).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective inj ⟨1, hn⟩
  let u := v.val
  have hu : r*u ≡ 1 [MOD p^l] := by
    change r*u % (p^l) = 1 % (p^l)
    rw [Nat.mod_eq_of_lt hn]
    exact congrArg Fin.val hv
  have hu' : (r*u).Coprime (p^l) := hu.gcd_eq.trans (Nat.coprime_one_left _)
  have hpw (z : ℕ) (hz : z^l ≡ r^l [MOD p^l]) : (z*u)^l ≡ 1 [MOD p^l] := by
    rw [mul_pow]
    apply (hz.mul_right (u^l)).trans
    rw [← mul_pow]
    simpa only [one_pow] using hu.pow l
  refine ⟨u+1, (r-1)*u, ?_, ?_, ?_, ?_, by omega⟩
  · have ht : u+1 ≡ (r+1)*u [MOD p^l] := by
      rw [add_mul, one_mul, add_comm (r*u)]
      exact hu.symm.add_left u
    exact (ht.pow l).trans (hpw (r+1)
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)).mpr ha).symm)
  · exact hpw (r-1) ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : r-1 ≤ r) l)).mpr hc)
  · have eq : u + 1 + (r-1)*u = r*u + 1 := by
      rw [Nat.sub_mul, one_mul]
      have hh := Nat.le_mul_of_pos_left u hr
      omega
    rw [eq]
    exact hu.add_right 1
  · rw [Nat.add_sub_cancel]
    exact (Nat.coprime_mul_iff_left.mp hu').2

/-- Count distinct roots modulo p by synthetic division in Horner form. -/
theorem root_count {U : Finset ℕ} {p l : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hroot : ∀ x ∈ U, x^l ≡ 1 [MOD p])
    (hinj : ∀ x ∈ U, ∀ y ∈ U, x ≡ y [MOD p] → x = y) :
    U.card ≤ min l (p-1) := by
  refine le_min ?_ ?_
  · let H (c : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun i v => x * v + c i) n
    have hs (c : ℕ → ℕ) (n x : ℕ) : H c (n+1) x = x * H c n x + c n := rfl
    have hz (c : ℕ → ℕ) (x : ℕ) : H c 0 x = 1 := rfl
    have count (n : ℕ) (c : ℕ → ℕ) (V : Finset ℕ)
        (hV : ∀ x ∈ V, H c n x ≡ 0 [MOD p])
        (hI : ∀ x ∈ V, ∀ y ∈ V, x ≡ y [MOD p] → x = y) :
        V.card ≤ n := by
      induction n generalizing c V with
      | zero =>
        have he : V = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨x, hx⟩
          exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hV x hx))
        simp [he]
      | succ n ih =>
        by_cases hv : V.Nonempty
        · let a := V.min' hv
          have ha : a ∈ V := V.min'_mem hv
          let d (i : ℕ) := H c (i+1) a
          have div (x j : ℕ) :
              H c (j+1) x + a * H d j x = H c (j+1) a + x * H d j x := by
            induction j with
            | zero => simp only [hs, hz]; ring
            | succ j ih' =>
              rw [hs c (j+1) x, hs c (j+1) a, hs d j x]
              change x * H c (j+1) x + c (j+1) + a * (x * H d j x + H c (j+1) a) =
                a * H c (j+1) a + c (j+1) + x * (x * H d j x + H c (j+1) a)
              calc
                _ = x * (H c (j+1) x + a * H d j x) + c (j+1) + a * H c (j+1) a := by ring
                _ = _ := by rw [ih']; ring
          have hnext (x : ℕ) (hx : x ∈ V.erase a) : H d n x ≡ 0 [MOD p] := by
            obtain ⟨hxa, hxV⟩ := mem_erase.mp hx
            have hax : a ≤ x := V.min'_le x hxV
            have hd : a * H d n x ≡ x * H d n x [MOD p] :=
              Nat.ModEq.add_left_cancel ((hV x hxV).trans (hV a ha).symm) (div x n ▸ Nat.ModEq.rfl)
            have hprod := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right (H d n x) hax)).mp hd
            rw [← Nat.sub_mul] at hprod
            exact Nat.modEq_zero_iff_dvd.mpr ((hp.dvd_mul.mp hprod).resolve_left
              (fun h => hxa (hI a ha x hxV ((Nat.modEq_iff_dvd' hax).mpr h)).symm))
          have bound := ih d (V.erase a) hnext (fun x hx y hy =>
            hI x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
          rw [card_erase_of_mem ha] at bound
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hv]
    let c (i : ℕ) := if i+1 = l then p-1 else 0
    have low (x j : ℕ) (hj : j < l) : H c j x = x^j := by
      induction j with
      | zero => rw [hz, pow_zero]
      | succ j ih =>
        rw [hs, ih (by omega), show c j = 0 from if_neg (by omega), add_zero, pow_succ']
    apply count l c U _ hinj
    intro x hx
    have hlast : l - 1 + 1 = l := by omega
    have he : H c l x = x^l + (p - 1) := by
      have h := hs c (l-1) x
      rw [hlast, low x (l-1) (by omega), show c (l-1) = p - 1 from if_pos hlast,
        ← pow_succ', hlast] at h
      exact h
    rw [he]
    refine ((hroot x hx).add_right (p-1)).trans ?_
    rw [show 1 + (p-1) = p by have := hp.pos; omega]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  · have he : ((range p).erase 0).card = p - 1 := by
      rw [card_erase_of_mem (mem_range.mpr hp.pos), card_range]
    rw [← he]
    refine card_le_card_of_injOn (fun x => x % p) ?_ ?_
    · intro x hx
      refine mem_erase.mpr ⟨?_, mem_range.mpr (Nat.mod_lt x hp.pos)⟩
      intro heq
      have hd : p ∣ x := Nat.dvd_of_mod_eq_zero heq
      exact hp.not_dvd_one (((hroot x hx).dvd_iff dvd_rfl).mp (dvd_pow hd hl.ne'))
    · intro x hx y hy hxy
      exact hinj x hx y hy hxy

/-- The possible loss of precision from lifting the exponent is already
    covered by the cap of p-1 on the number of nonzero residues. -/
theorem growth_bound {p l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hl : 0 < l) :
    4 ^ (min l (p - 1)) < p ^ (l - padicValNat p l) := by
  have growth (v : ℕ) (hv : 1 ≤ v) : p - 1 + v ≤ p^v := by
    induction v, hv using Nat.le_induction with
    | base => rw [pow_one]; omega
    | succ v hv ih =>
      have := Nat.pow_lt_pow_right hp.one_lt (show v < v + 1 by omega)
      omega
  have lim : min l (p - 1) ≤ l - padicValNat p l := by
    rcases Nat.eq_zero_or_pos (padicValNat p l) with h | h
    · omega
    · have hh := (growth _ h).trans (Nat.le_of_dvd hl (pow_padicValNat_dvd (p := p) (n := l)))
      omega
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (show 4 < p by omega)
    (show min l (p - 1) ≠ 0 by omega)) (Nat.pow_le_pow_right hp.pos lim)

/-- Coloring dilates of U by residue quarters produces a nonconstant
    small lift of a harmonic vector. At a maximum it must be invariant
    under multiplication by t, contradicting coprimality. -/
theorem collision {M t s : ℕ} {U : Finset ℕ} (hU : U.Nonempty) (hbound : 4^U.card < M)
    (ht : ∀ u ∈ U, u*t%M ∈ U) (hs : ∀ u ∈ U, u*s%M ∈ U)
    (hsum : t+s ≡ 2 [MOD M]) (hunit : ∀ u ∈ U, u.Coprime M)
    (hdiff : (t-1).Coprime M) (ht1 : 1 ≤ t) : False := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hbound
  let R (a : Fin M) (u : ℕ) := a.val * u % M
  let color (a : Fin M) (u : ↥U) : Fin 4 :=
    ⟨4 * R a u.val / M, (Nat.div_lt_iff_lt_mul hM).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) (by decide))⟩
  have hcard : Fintype.card (↥U → Fin 4) < Fintype.card (Fin M) := by
    simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using hbound
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt color hcard
  let w (u : ℕ) := (R x u : ℤ) - R y u
  have hsmall (u : ℕ) (hu : u ∈ U) : -(M : ℤ) < 4*w u ∧ 4*w u < M := by
    have hc : 4 * R x u / M = 4 * R y u / M :=
      congrArg Fin.val (congrFun heq ⟨u,hu⟩)
    have h₁ := Nat.mul_div_le (4 * R x u) M
    have h₂ := Nat.lt_mul_div_succ (4 * R x u) hM
    have h₃ := Nat.mul_div_le (4 * R y u) M
    have h₄ := Nat.lt_mul_div_succ (4 * R y u) hM
    rw [hc] at h₁ h₂
    rw [mul_add, mul_one] at h₂ h₄
    unfold w
    omega
  obtain ⟨u, hu, hmax⟩ := U.exists_max_image w hU
  have hres (a : Fin M) (v : ℕ) : R a (u*v%M) ≡ a.val * (u*v) [MOD M] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq (u*v) M).mul_left a.val)
  have hharm (a : Fin M) :
      R a (u*t%M) + R a (u*s%M) ≡ R a u * 2 [MOD M] := by
    apply ((hres a t).add (hres a s)).trans
    rw [← mul_add, ← mul_add]
    apply ((hsum.mul_left u).mul_left a.val).trans
    rw [← mul_assoc]
    exact ((Nat.mod_modEq (a.val*u) M).mul_right 2).symm
  have hsame : w (u*t%M) = w u := by
    have hv := Nat.modEq_iff_dvd.mp ((hharm x).add (hharm y).symm)
    push_cast at hv
    have hm₁ := hmax _ (ht u hu)
    have hm₂ := hmax _ (hs u hu)
    have h₁ := hsmall _ (ht u hu)
    have h₂ := hsmall _ (hs u hu)
    have h₃ := hsmall _ hu
    unfold w at *
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega)
    omega
  have he : R x (u*t%M) + R y u = R y (u*t%M) + R x u := by
    unfold w at hsame
    omega
  have hcross : x.val * (u*t) + y.val*u ≡ y.val * (u*t) + x.val*u [MOD M] := by
    apply ((hres x t).add (Nat.mod_modEq (y.val*u) M)).symm.trans
    change R x (u*t%M) + R y u ≡ _ [MOD M]
    rw [he]
    exact (hres y t).add (Nat.mod_modEq (x.val*u) M)
  have hprod : x.val * (u*(t-1)) ≡ y.val * (u*(t-1)) [MOD M] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (x.val*u + y.val*u))
    convert hcross using 1 <;> rw [show t = (t-1)+1 from (Nat.sub_add_cancel ht1).symm] <;>
      simp only [Nat.add_sub_cancel] <;> ring
  have hxy := Nat.ModEq.cancel_right_of_coprime ((hunit u hu).mul_left hdiff).symm hprod
  exact hne (Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt))

/-- Reduction modulo p is injective on the image of the l-th roots modulo
    p^l after dropping v_p(l) digits. LTE is used on units of equal residue. -/
theorem root_project {p l x y : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hx : x^l ≡ 1 [MOD p^l]) (hy : y^l ≡ 1 [MOD p^l]) (hxy : x ≡ y [MOD p]) :
    x ≡ y [MOD p^(l-padicValNat p l)] := by
  let : Fact p.Prime := ⟨hp⟩
  have aux {a b : ℕ} (hab : a < b) (ha : a^l ≡ 1 [MOD p^l])
      (hb : b^l ≡ 1 [MOD p^l]) (h : a ≡ b [MOD p]) :
      a ≡ b [MOD p^(l-padicValNat p l)] := by
    have hu : ¬ p ∣ b := fun hd =>
      hp.not_dvd_one ((hb.dvd_iff (dvd_pow_self p hl.ne')).mp (dvd_pow hd hl.ne'))
    have hw := Nat.pow_lt_pow_left hab hl.ne'
    have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hw)).mp (ha.trans hb.symm).dvd'
    rw [padicValNat.pow_sub_pow ho hab h.dvd' hu hl.ne'] at hv
    rw [Nat.modEq_iff_dvd' hab.le, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hab)]
    omega
  rcases lt_trichotomy x y with h | h | h
  · exact aux h hx hy hxy
  · rw [h]
  · exact (aux h hy hx hxy.symm).symm

/-- A nonconstant three-term progression of l-th roots with unit difference
    is impossible modulo p^l. Four boxes per coordinate suffice. -/
theorem no_progression {p l t s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hl : 0 < l)
    (ht : t^l ≡ 1 [MOD p^l]) (hs : s^l ≡ 1 [MOD p^l])
    (hsum : t+s ≡ 2 [MOD p^l]) (hdiff : (t-1).Coprime (p^l)) (ht1 : 1 ≤ t) : False := by
  let M := p^(l-padicValNat p l)
  let V := (range (p^l)).filter (fun x => x^l ≡ 1 [MOD p^l])
  let U := V.image (fun x => x%M)
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hv : padicValNat p l < l :=
    lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd hl pow_padicValNat_dvd)
  have hd : M ∣ p^l := pow_dvd_pow _ (by omega : l-padicValNat p l ≤ l)
  have he : p ∣ M := dvd_pow_self p (by omega : l-padicValNat p l ≠ 0)
  have unit (x : ℕ) (hx : x ∈ U) : x^l ≡ 1 [MOD p] := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (((Nat.mod_modEq a M).of_dvd he).pow l).trans
      ((mem_filter.mp ha).2.of_dvd (he.trans hd))
  have inj (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) (h : x ≡ y [MOD p]) : x = y := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have e := (((Nat.mod_modEq a M).of_dvd he).symm.trans h).trans
      ((Nat.mod_modEq b M).of_dvd he)
    exact root_project hp ho hl (mem_filter.mp ha).2 (mem_filter.mp hb).2 e
  have close (w : ℕ) (hw : w^l ≡ 1 [MOD p^l]) (x : ℕ) (hx : x ∈ U) :
      x*w%M ∈ U := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨a*w%(p^l), mem_filter.mpr ⟨mem_range.mpr
      (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩, ?_⟩
    · apply ((Nat.mod_modEq (a*w) (p^l)).pow l).trans
      rw [mul_pow]
      simpa only [mul_one] using (mem_filter.mp ha).2.mul hw
    · exact (Nat.mod_mod_of_dvd _ hd).trans (Nat.mod_mul_mod _ _ _).symm
  have nonempty : U.Nonempty := by
    refine ⟨1%M, mem_image.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, rfl⟩⟩
    · exact one_lt_pow₀ hp.one_lt hl.ne'
    · rw [one_pow]
  have small : 4^U.card < M :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (root_count hp hl unit inj)) (growth_bound hp hp5 hl)
  apply collision nonempty small (close t ht) (close s hs) (hsum.of_dvd hd) _ _ ht1
  · intro x hx
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr fun hd' =>
      hp.not_dvd_one (((unit x hx).dvd_iff dvd_rfl).mp (dvd_pow hd' hl.ne'))).symm
  · exact hdiff.of_dvd_right hd

/-- No prime l-th power divides two consecutive positive l-th power differences. -/
theorem adjacent_exclusion {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l) : ¬ p^l ∣ r^l - (r-1)^l := by
  intro hc
  have hp5 := singular_prime_bound hp hr hl ha hc
  obtain ⟨t,s,ht,hs,hsum,hdiff,ht1⟩ := singular_units hp hr hl ha hc
  exact no_progression hp hp5 hl ht hs hsum hdiff ht1

theorem second_regular {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l - r^l) :
    ¬ (p:ℤ)^l ∣ (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l :=
  fun hb => adjacent_exclusion hp hr hl ha (singular_shift hp hr hl ha hb)

/-- In the polynomial in the weight power, all columns after the linear
    term give a multiple of the common prime power in the secant slope. -/
theorem secant {r l p m k x y : ℕ} (hk : 0 < k) (hx : p^m ∣ x) (hy : p^m ∣ y) :
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ) : ℤ)^l) * (x:ℤ)^(i+1)
    let B : ℤ := (((r+1).choose 2 : ℕ) : ℤ)^l - ((r.choose 2 : ℕ) : ℤ)^l
    ∃ t : ℤ, G k x - G k y = ((x:ℤ)-y) * (B + (p:ℤ)^m*t) := by
  intro G B
  have hx' : (p : ℤ)^m ∣ (x : ℤ) := by exact_mod_cast hx
  have hy' : (p : ℤ)^m ∣ (y : ℤ) := by exact_mod_cast hy
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    simp only [G, B, sum_range_one, zero_add, pow_one]
    ring
  | succ k hk ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := hx'
    obtain ⟨v, hv⟩ := hy'.trans (dvd_pow_self (y : ℤ) (by omega : k ≠ 0))
    obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (x : ℤ) (y : ℤ) k
    have hpow : (x : ℤ)^(k+1) - (y : ℤ)^(k+1) =
        ((x : ℤ)-y) * (p : ℤ)^m * (u*w + v) := by
      calc
        _ = (x : ℤ) * ((x : ℤ)^k - (y : ℤ)^k) + ((x : ℤ)-y) * (y : ℤ)^k := by
          rw [pow_succ, pow_succ]
          ring
        _ = _ := by rw [hw, hv, hu]; ring
    let C : ℤ := (((r+1).choose (k+2) : ℕ) : ℤ)^l - ((r.choose (k+2) : ℕ) : ℤ)^l
    refine ⟨t + C * (u*w + v), ?_⟩
    have step (z : ℕ) : G (k+1) z = G k z + C * (z:ℤ)^(k+1) := by
      unfold G C
      rw [sum_range_succ]
    rw [step, step, add_sub_add_comm, ht, ← mul_sub, hpow]
    ring

/-- Terms beyond the first k in G have at least m(k+1) powers of p. -/
theorem trim {r l p m k x : ℕ} (hx : p^m ∣ x) (hk : k ≤ r) :
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ) : ℤ)^l) * (x:ℤ)^(i+1)
    (p:ℤ)^(m*(k+1)) ∣ G r x - G k x := by
  intro G
  have hx' : (p : ℤ)^m ∣ (x : ℤ) := by exact_mod_cast hx
  have aux (s : ℕ) (hs : k ≤ s) : (p : ℤ)^(m*(k+1)) ∣ G s x - G k x := by
    induction s, hs using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ s hs ih =>
      unfold G
      rw [sum_range_succ, add_sub_right_comm]
      apply dvd_add ih
      apply dvd_mul_of_dvd_right
      rw [pow_mul]
      exact (pow_dvd_pow_of_dvd hx' (k+1)).trans (pow_dvd_pow _ (Nat.succ_le_succ hs))
  exact aux r hk

/-- The exact valuation of the second coefficient is below one full block. -/
theorem second_value {p r l : ℕ} (hp : p.Prime) (hr : 0 < r) (hl : 0 < l)
    (ha : p^l ∣ (r+1)^l-r^l) :
    let B : ℤ := (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l
    let v := padicValNat p B.natAbs
    v < l ∧ (p:ℤ)^v ∣ B ∧ ¬ (p:ℤ)^(v+1) ∣ B := by
  intro B v
  let : Fact p.Prime := ⟨hp⟩
  have hreg : ¬ (p:ℤ)^l ∣ B := second_regular hp hr hl ha
  have hn : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun he => hreg (he ▸ dvd_zero _)
  have iff (n : ℕ) : (p:ℤ)^n ∣ B ↔ n ≤ v := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact padicValNat_dvd_iff_le hn
  exact ⟨lt_of_not_ge (fun h => hreg ((iff l).mpr h)), (iff v).mpr le_rfl,
    fun h => Nat.not_succ_le_self _ ((iff (v+1)).mp h)⟩

/-- Exact distance scaling of the weight polynomial on multiples of p^l. -/
theorem distance_iff {r l p k x y v : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hx : p^l ∣ x) (hy : p^l ∣ y) (hv : v < l) :
    let B : ℤ := (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    (p:ℤ)^v ∣ B → (¬ (p:ℤ)^(v+1) ∣ B) →
      ∀ n : ℕ, (p:ℤ)^(v+n) ∣ G k x - G k y ↔ (p:ℤ)^n ∣ (x:ℤ)-y := by
  intro B G hB hB' n
  obtain ⟨t,ht⟩ := secant (r := r) (l := l) hk hx hy
  have htop : (p:ℤ)^(v+1) ∣ (p:ℤ)^l*t := dvd_mul_of_dvd_left (pow_dvd_pow _ hv) _
  have hlow : (p:ℤ)^v ∣ B + (p:ℤ)^l*t :=
    dvd_add hB ((pow_dvd_pow _ (Nat.le_succ v)).trans htop)
  obtain ⟨u,hu⟩ := hlow
  have hunit : ¬ (p:ℤ) ∣ u := by
    intro hd
    apply hB'
    apply (dvd_add_left htop).mp
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hd
  have hpi := Nat.prime_iff_prime_int.mp hp
  change (p:ℤ)^(v+n) ∣ G k x - G k y ↔ _
  have hstep : G k x - G k y = ((x:ℤ)-y)*(B+(p:ℤ)^l*t) := ht
  rw [hstep, hu, pow_add, mul_left_comm, mul_dvd_mul_iff_left (pow_ne_zero v hpi.ne_zero)]
  exact ⟨fun h => hpi.pow_dvd_of_dvd_mul_right n hunit h, fun h => dvd_mul_of_dvd_left h _⟩

/-- Integer-valued variant of the counting argument in `lift_by_count`
    from open-math-agents PR #396223, adapted for multiples of P. -/
theorem int_lift {P A m : ℕ} (hp : 0 < P) (ha : 0 < A) (hm : 0 < m)
    (F : ℕ → ℤ) (hdiv : ∀ x, P ∣ x → (A:ℤ) ∣ F x)
    (hsep : ∀ x y, P ∣ x → P ∣ y → (A:ℤ)*m ∣ F x - F y → (P:ℤ)*m ∣ (x:ℤ)-y) :
    ∃ x, x < P*m ∧ P ∣ x ∧ (A:ℤ)*m ∣ F x := by
  let q (i : Fin m) := F (P*i.val) / A
  have hmz : 0 < (m : ℤ) := Int.ofNat_lt.mpr hm
  have hq (i : Fin m) : (A : ℤ) * q i = F (P*i.val) := by
    obtain ⟨t, ht⟩ := hdiv (P*i.val) (dvd_mul_right _ _)
    unfold q
    rw [ht, mul_comm (A:ℤ) t, Int.mul_ediv_cancel _ (by exact_mod_cast ha.ne'), mul_comm]
  let f : Fin m → Fin m := fun i =>
    ⟨(q i % m).toNat, (Int.toNat_lt (Int.emod_nonneg _ hmz.ne')).mpr (Int.emod_lt_of_pos _ hmz)⟩
  have hf (i : Fin m) : ((f i).val : ℤ) = q i % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmz.ne')
  have hinj : Function.Injective f := by
    intro i j hij
    have h : (m : ℤ) ∣ q i - q j := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ← hf i, ← hf j, hij, sub_self, Int.zero_emod]
    have hh := Int.mul_dvd_mul_left (A:ℤ) h
    rw [mul_sub, hq i, hq j] at hh
    have he : P*j.val ≡ P*i.val [MOD P*m] := by
      rw [Nat.modEq_iff_dvd, Int.natCast_mul P m]
      exact hsep _ _ (dvd_mul_right _ _) (dvd_mul_right _ _) hh
    have hji := he.eq_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt hp)
      (Nat.mul_lt_mul_of_pos_left i.isLt hp)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp hji.symm)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨0, hm⟩
  refine ⟨P*i.val, Nat.mul_lt_mul_of_pos_left i.isLt hp, dvd_mul_right _ _, ?_⟩
  have h : (m : ℤ) ∣ q i := by
    rw [Int.dvd_iff_emod_eq_zero, ← hf i, hi]
    rfl
  rw [← hq i]
  exact Int.mul_dvd_mul_left _ h

/-- The first power of p strictly greater than r uses fewer than r digits. -/
theorem short_precision {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ∃ k : ℕ, 0 < k ∧ k < r ∧ p^(k-1) ≤ r ∧ r < p^k := by
  induction r, hr using Nat.le_induction with
  | base =>
    rcases eq_or_lt_of_le hp with h | h
    · subst p
      exact ⟨2, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, by simp, by simpa using h⟩
  | succ r _ ih =>
    obtain ⟨k, hk, hkr, hlo, hhi⟩ := ih
    rcases eq_or_lt_of_le (show r + 1 ≤ p^k from hhi) with h | h
    · refine ⟨k+1, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_sub_cancel] using h.ge
      · exact h.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
    · exact ⟨k, hk, by omega, Nat.le_succ_of_le hlo, h⟩

/-- At composite odd weights r is at least 9, so at most one third of
    the possible column indices are needed for this precision. -/
theorem short_precision_bound {r p k : ℕ} (hp : 3 ≤ p) (hk : 0 < k)
    (hlo : p^(k-1) ≤ r) :
    (5 ≤ r → k+k ≤ r) ∧ (9 ≤ r → k+k+k ≤ r) := by
  by_cases hsmall : k < 3
  · omega
  have hbig : 3 ≤ k := by omega
  have hpower (n : ℕ) (hn : 3 ≤ n) : n+n+n ≤ (3:ℕ)^(n-1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n+1-1 = (n-1)+1 by omega, pow_succ]
      omega
  have ht := (hpower k hbig).trans ((Nat.pow_le_pow_left hp (k-1)).trans hlo)
  omega

/-- A modular comparison at this precision recovers an ordinary natural number. -/
theorem recover_nat {x y p n : ℕ} (hx : x < p^n) (hy : y < p^n)
    (hd : (p : ℤ)^n ∣ ((x:ℤ)-y)) : x=y := by
  have he : y ≡ x [MOD p^n] := Nat.modEq_iff_dvd.mpr (by simpa only [Nat.cast_pow] using hd)
  show x = y
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he.symm

/-- A solution at any precision at least one block exists and is unique
    once the initial divisibility holds. The truncation length k is arbitrary. -/
theorem unique_weight_lift {p r l k n : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hl : 0 < l) (hk : 0 < k) (hn : l ≤ n) (ha : p^l ∣ (r+1)^l-r^l) :
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let B : ℤ := (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l
    let v := padicValNat p B.natAbs
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    (p:ℤ)^(v+l) ∣ A →
      ∃! x : ℕ, x < p^n ∧ p^l ∣ x ∧ (p:ℤ)^(v+n) ∣ A + G k x := by
  intro A B v G hA
  obtain ⟨hv,hb,hb'⟩ := second_value hp hr hl ha
  have scale (x y : ℕ) (hx : p^l ∣ x) (hy : p^l ∣ y) (d : ℕ) :
      (p:ℤ)^(v+d) ∣ G k x - G k y ↔ (p:ℤ)^d ∣ (x:ℤ)-y :=
    distance_iff (r := r) hp hk hx hy hv hb hb' d
  have hbase (x : ℕ) (hx : p^l ∣ x) : (p:ℤ)^(v+l) ∣ A + G k x := by
    have hg : G k 0 = 0 := by simp [G]
    have hd := (scale x 0 hx (dvd_zero _) l).mpr (by
      rw [Int.natCast_zero, sub_zero]; exact_mod_cast hx)
    rw [hg, sub_zero] at hd
    exact dvd_add hA hd
  have hn' : (p:ℤ)^l * ↑(p^(n-l)) = (p:ℤ)^n := by
    rw [Int.natCast_pow, ← pow_add, Nat.add_sub_of_le hn]
  have hv' : ↑(p^(v+l)) * (↑(p^(n-l)) : ℤ) = (p:ℤ)^(v+n) := by
    rw [Int.natCast_pow, Int.natCast_pow, ← pow_add, add_assoc, Nat.add_sub_of_le hn]
  obtain ⟨x, hx, hdx, hfx⟩ := int_lift (pow_pos hp.pos l) (pow_pos hp.pos (v+l))
    (pow_pos hp.pos (n-l)) (fun z => A + G k z)
    (fun z hz => by rw [Int.natCast_pow]; exact hbase z hz) (by
      intro x y h₁ h₂ h
      rw [hv', add_sub_add_left_eq_sub] at h
      rw [Int.natCast_pow, hn']
      exact (scale x y h₁ h₂ n).mp h)
  rw [hv'] at hfx
  rw [← pow_add, Nat.add_sub_of_le hn] at hx
  refine ⟨x, ⟨hx, hdx, hfx⟩, ?_⟩
  rintro y ⟨hy,hdy,hfy⟩
  have he := dvd_sub hfy hfx
  rw [add_sub_add_left_eq_sub] at he
  exact recover_nat hy hx ((scale y x hdy hdx n).mp he)

/-- The normalized consecutive-row difference is a polynomial in the
weight power, with coefficient differences independent of the weight. -/
-- Adapted from row_normalize in PR 396223 and the row_two lemma by wispiANt.
theorem expand_row {r a l : ℕ} (ha : 0 < a) (hl : 0 < l) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * a^i)^l
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    ((a:ℤ)^(l*(r+1)) ∣ (D (r+1):ℤ) - D r) ↔ (a:ℤ)^(l*r) ∣ A + G r (a^l) := by
  intro D A G
  let F (z : ℕ) := z^l + ∑ i ∈ range r, (z.choose (i+2))^l * (a^l)^(i+1)
  have expand (z : ℕ) :
      (∑ i ∈ range (r+2), (z.choose i * a^i)^l) = 1 + a^l * F z := by
    unfold F
    rw [sum_range_succ', sum_range_succ', mul_add, mul_sum]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add,
      Nat.choose_one_right, pow_one]
    have e : (∑ i ∈ range r, (z.choose (i+1+1) * a^(i+1+1))^l) =
        ∑ i ∈ range r, a^l * ((z.choose (i+2))^l * (a^l)^(i+1)) := by
      apply sum_congr rfl
      intro i _
      rw [mul_pow, pow_succ a (i+1), mul_pow, ← pow_mul, mul_comm (i+1) l, pow_mul]
      ring
    rw [e]
    ring
  have er : D r = 1 + a^l * F r := by
    rw [← expand r, sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r+1),
      zero_mul, zero_pow hl.ne', add_zero]
  have es : D (r+1) = 1 + a^l * F (r+1) := expand _
  have diff : (F (r+1) : ℤ) - F r = A + G r (a^l) := by
    unfold A G F
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sum, Nat.cast_mul,
      sub_mul, sum_sub_distrib]
    ring
  rw [← diff, es, er, mul_add l r 1, mul_one, add_comm (l*r) l, pow_add,
    Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_dvd_mul_iff_left (by positivity : (a:ℤ)^l ≠ 0)

/-- The constant term must vanish modulo the weight power. -/
theorem first_difference {r a l : ℕ} (hr : 0 < r) (_ha : 0 < a) (_hl : 0 < l) :
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    (a:ℤ)^(l*r) ∣ A + G r (a^l) → a^l ∣ (r+1)^l-r^l := by
  intro A G h
  have hG : (a:ℤ)^l ∣ G r (a^l) := by
    apply Finset.dvd_sum
    intro i _
    rw [Nat.cast_pow a l]
    exact dvd_mul_of_dvd_right (dvd_pow dvd_rfl (Nat.succ_ne_zero i)) _
  have hA : (a:ℤ)^l ∣ A := by
    have hh := (pow_dvd_pow (a:ℤ) (Nat.le_mul_of_pos_right l hr)).trans h
    simpa only [add_sub_cancel_right] using dvd_sub hh hG
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub (Nat.pow_le_pow_left (by omega : r ≤ r+1) l)]
  push_cast
  exact hA

/-- For every prime appearing in an admissible weight, its exponent is
    the largest allowed by the first coefficient. -/
theorem full_valuation {p a l r : ℕ} (hp : p.Prime) (hl : 0 < l) (hr : 2 ≤ r)
    (ha : 0 < a) (hpa : p ∣ a) :
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let B : ℤ := (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    ¬ (p:ℤ)^l ∣ B → (a:ℤ)^(l*r) ∣ A + G r (a^l) →
      padicValNat p ((r+1)^l-r^l) / l = padicValNat p a := by
  intro A B G hB hd
  let : Fact p.Prime := ⟨hp⟩
  have hs : ∃ t : ℤ, G r (a^l) - G r 0 =
      (((a^l : ℕ) : ℤ) - (0 : ℕ)) * (B + (p : ℤ)^l*t) :=
    secant (r := r) (l := l) (k := r) (by omega)
      (pow_dvd_pow_of_dvd hpa l) (dvd_zero _)
  obtain ⟨t, ht⟩ := hs
  have hzero : G r 0 = 0 := by
    unfold G
    apply sum_eq_zero
    intro i _
    rw [Int.natCast_zero, zero_pow (Nat.succ_ne_zero i), mul_zero]
  rw [hzero, sub_zero, Int.natCast_zero, sub_zero, Int.natCast_pow] at ht
  have hdouble : (a : ℤ)^l * (a : ℤ)^l ∣ (a : ℤ)^(l*r) := by
    rw [← pow_add, ← mul_two]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left l hr)
  obtain ⟨z, hz⟩ := hdouble.trans hd
  rw [ht] at hz
  let C := (a : ℤ)^l*z - (B + (p : ℤ)^l*t)
  have hAC : A = (a : ℤ)^l * C := by
    unfold C
    linear_combination hz
  have hnot : ¬ (p : ℤ)^l ∣ C := by
    intro hc
    apply hB
    have hpa' : (p : ℤ)^l ∣ (a : ℤ)^l := by exact_mod_cast pow_dvd_pow_of_dvd hpa l
    have hdv := dvd_sub (dvd_sub (dvd_mul_of_dvd_left hpa' z) (dvd_mul_right ((p : ℤ)^l) t)) hc
    have he : (a : ℤ)^l * z - (p : ℤ)^l * t - C = B := by
      unfold C
      ring
    rw [← he]
    exact hdv
  have hC : C.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun he => hnot (he ▸ dvd_zero _)
  have hlow : padicValNat p C.natAbs < l := by
    by_contra! hlt
    apply hnot
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact (padicValNat_dvd_iff_le hC).mpr hlt
  have hnat : (r+1)^l - r^l = a^l * C.natAbs := by
    have hcast : (((r+1)^l - r^l : ℕ) : ℤ) = A := by
      rw [Int.natCast_sub (Nat.pow_le_pow_left (by omega) l)]
      unfold A
      push_cast
      rfl
    have he := congrArg Int.natAbs (hcast.trans hAC)
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using he
  rw [hnat, padicValNat.mul (pow_pos ha l).ne' hC, padicValNat.pow,
    Nat.mul_add_div hl, Nat.div_eq_of_lt hlow, add_zero]

/-- If the full row test passes then the first k+1 nonconstant columns
    already determine the weight power, even among all multiples of p^l. -/
theorem read_weight {p a r l k : ℕ} (hp : p.Prime) (hl : 0 < l) (ha : 0 < a)
    (har : a ≤ r) (hpa : p ∣ a) (hk : 0 < k) (hkr : k < r) (hb : r < p^k) :
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let G (k x : ℕ) := ∑ i ∈ range k,
      ((((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l) * (x:ℤ)^(i+1)
    (a:ℤ)^(l*r) ∣ A + G r (a^l) →
      ∀ x : ℕ, (x < p^(l*k) ∧ p^l ∣ x ∧ (p:ℤ)^(l*(k+1)) ∣ A + G k x) ↔ x = a^l := by
  intro A G hfull
  let B : ℤ := (((r+1).choose 2:ℕ):ℤ)^l - ((r.choose 2:ℕ):ℤ)^l
  let v := padicValNat p B.natAbs
  have hr : 0 < r := ha.trans_le har
  have hpx : p^l ∣ a^l := pow_dvd_pow_of_dvd hpa l
  have hA := hpx.trans (first_difference hr ha hl hfull)
  obtain ⟨hv, hB, hB'⟩ := second_value hp hr hl hA
  have hab : a^l < p^(l*k) := by
    rw [Nat.mul_comm l k, pow_mul]
    exact Nat.pow_lt_pow_left (lt_of_le_of_lt har hb) hl.ne'
  have hshort : (p:ℤ)^(l*(k+1)) ∣ A + G k (a^l) := by
    have hq : (p:ℤ)^(l*(k+1)) ∣ (a:ℤ)^(l*r) :=
      (pow_dvd_pow _ (Nat.mul_le_mul_left _ hkr)).trans
        (pow_dvd_pow_of_dvd (by exact_mod_cast hpa) _)
    have hw : (p:ℤ)^(l*(k+1)) ∣ G r (a^l) - G k (a^l) := trim hpx hkr.le
    have h := dvd_sub (hq.trans hfull) hw
    rwa [add_sub_assoc, sub_sub_cancel] at h
  have hv' : v + l*k ≤ l*(k+1) := by
    have : v < l := hv
    rw [Nat.mul_succ]
    omega
  have hsmall := (pow_dvd_pow (p:ℤ) hv').trans hshort
  have hstart : (p:ℤ)^(v+l) ∣ A := by
    have hg : G k 0 = 0 := by simp [G]
    have h0 : (p:ℤ)^(v+l) ∣ G k (a^l) - G k 0 :=
      (distance_iff (r := r) hp hk hpx (dvd_zero _) hv hB hB' l).mpr
        (by rw [Int.natCast_zero, sub_zero]; exact_mod_cast hpx)
    rw [hg, sub_zero] at h0
    exact (dvd_add_left h0).mp ((pow_dvd_pow _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right l hk) v)).trans hsmall)
  have hu := unique_weight_lift hp hr hl hk (Nat.le_mul_of_pos_right l hk) hA hstart
  intro x
  constructor
  · rintro ⟨hx,hpx',hf⟩
    exact hu.unique ⟨hx,hpx',(pow_dvd_pow _ hv').trans hf⟩ ⟨hab,hpx,hsmall⟩
  · rintro rfl
    exact ⟨hab, hpx, hshort⟩

/-- A family of pairwise coprime weights passing the first-column test
has product at most the positive row index. -/
theorem packing {r l : ℕ} (hr : 0 < r) (hl : 0 < l) (S : Finset ℕ)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.Coprime b)
    (hd : ∀ a ∈ S, a^l ∣ (r+1)^l-r^l) :
    (∏ a ∈ S, a)^l ∣ (r+1)^l-r^l ∧ (∏ a ∈ S, a) ≤ r := by
  have hcop (a : ℕ) (T : Finset ℕ) (h : ∀ b ∈ T, a.Coprime b) :
      a.Coprime (∏ b ∈ T, b) := by
    induction T using Finset.induction_on with
    | empty => simpa only [prod_empty] using Nat.coprime_one_right a
    | @insert b T hb ih =>
      rw [prod_insert hb, Nat.coprime_mul_iff_right]
      exact ⟨h b (mem_insert_self b T), ih (fun c hct => h c (mem_insert_of_mem hct))⟩
  have hdv : (∏ a ∈ S, a)^l ∣ (r+1)^l-r^l := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hc' := hcop a S (fun b hb => hc a (mem_insert_self a S) b
        (mem_insert_of_mem hb) (fun e => ha (e.symm ▸ hb)))
      rw [prod_insert ha, mul_pow]
      apply (hc'.pow l l).mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self a S))
      exact ih (fun b hb c hcs => hc b (mem_insert_of_mem hb) c (mem_insert_of_mem hcs))
        (fun b hb => hd b (mem_insert_of_mem hb))
  refine ⟨hdv, ?_⟩
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdv
  by_contra! h
  have hlower := Nat.pow_le_pow_left (show r + 1 ≤ ∏ a ∈ S, a from h) l
  have hpos := pow_pos hr l
  exact (Nat.not_le_of_lt (Nat.sub_lt (pow_pos (Nat.succ_pos r) l) hpos)) (hlower.trans hle)

theorem comp_nine {a : ℕ} (ha : 3 ≤ a) (ho : Odd a) (hc : ¬ a.Prime) : 9 ≤ a := by
  obtain ⟨n, hn⟩ := ho
  by_contra! hlt
  rcases (by omega : a = 3 ∨ a = 5 ∨ a = 7) with rfl|rfl|rfl <;> exact hc (by decide)

/-- Split off the full prime power. Any nontrivial cofactor supplies
a distinct prime. -/
theorem split_primes {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (_hpa : p ∣ a) :
    a = p^(padicValNat p a) ∨ ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ p ≠ q := by
  obtain ⟨b, hb⟩ := pow_padicValNat_dvd (p := p) (n := a)
  by_cases he : b = 1
  · left
    simpa only [he, mul_one] using hb
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd he
  refine Or.inr ⟨q, hq, hd.trans (show b ∣ a from ⟨p^padicValNat p a,
    hb.trans (mul_comm _ _)⟩), ?_⟩
  intro h
  subst q
  have hbad : p^(padicValNat p a + 1) ∣ a := by
    rw [pow_succ]
    exact (mul_dvd_mul_left (p^padicValNat p a) hd).trans (dvd_of_eq hb.symm)
  exact Nat.not_succ_le_self _ ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one ha.ne').mp hbad)

/-- At fixed r and l all distinct weights satisfying full divisibility
    are pairwise coprime. Even their product is at most r. -/
theorem weight_product {r l : ℕ} (hr : 3 ≤ r) (hl : 0 < l) (S : Finset ℕ)
    (hpos : ∀ a ∈ S, 0 < a) :
    let D (a z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * a^i)^l
    (∀ a ∈ S, (a:ℤ)^(l*(r+1)) ∣ (D a (r+1):ℤ) - D a r) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.Coprime b) ∧
      (∏ a ∈ S, a)^l ∣ (r+1)^l-r^l ∧ (∏ a ∈ S, a) ≤ r := by
  intro D h
  have full (a : ℕ) (ha : a ∈ S) := (expand_row (r := r) (hpos a ha) hl).mp (h a ha)
  have hfirst (a : ℕ) (ha : a ∈ S) : a^l ∣ (r+1)^l-r^l :=
    first_difference (by omega : 0 < r) (hpos a ha) hl (full a ha)
  have bound (a : ℕ) (ha : a ∈ S) : a ≤ r := by
    have he := packing (by omega : 0 < r) hl {a} (by simp) (by simpa using hfirst a ha)
    simpa using he.2
  have hc (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hne : a ≠ b) : a.Coprime b := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpb
    have hu := consecutive_units hp hl ((pow_dvd_pow_of_dvd hpa l).trans (hfirst a ha))
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      by_contra! ht
      have he : p = 2 := by omega
      subst p
      omega
    obtain ⟨k,hk,hkr,_,hhi⟩ := short_precision hr hp3
    have xa := read_weight hp hl (hpos a ha) (bound a ha) hpa hk hkr hhi (full a ha)
    have xb := read_weight hp hl (hpos b hb) (bound b hb) hpb hk hkr hhi (full b hb)
    exact False.elim (hne ((Nat.pow_left_inj hl.ne').mp ((xb _).mp ((xa _).mpr rfl))))
  exact ⟨hc, packing (by omega) hl S hc hfirst⟩

/-- Once the weight power x is reconstructed, the discarded prefix
    enters the remaining test only through an exact integer carry. -/
theorem carry_iff {k r x l : ℕ} (hx : 0 < x) (hk : k < r) :
    let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
    let C (i : ℕ) := (((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l
    let P (j : ℕ) := A + ∑ i ∈ range j, C i * (x:ℤ)^(i+1)
    ((x:ℤ)^r ∣ P r) ↔
      (x:ℤ)^(k+1) ∣ P k ∧
        (x:ℤ)^(r-(k+1)) ∣ P k / (x:ℤ)^(k+1) +
          ∑ i ∈ range (r-k), C (k+i) * (x:ℤ)^i := by
  intro A C P
  let T := ∑ i ∈ range (r-k), C (k+i) * (x:ℤ)^i
  have hP : P r = P k + (x:ℤ)^(k+1)*T := by
    have hh := sum_range_add (fun i => C i * (x:ℤ)^(i+1)) k (r-k)
    rw [Nat.add_sub_of_le hk.le] at hh
    unfold P T
    rw [hh, ← add_assoc, mul_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [show k+i+1=k+1+i by omega, pow_add]
    ring
  have hr : (x:ℤ)^r = (x:ℤ)^(k+1)*(x:ℤ)^(r-(k+1)) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hcan (h : (x:ℤ)^(k+1) ∣ P k) :
      (x:ℤ)^r ∣ P r ↔ (x:ℤ)^(r-(k+1)) ∣ P k / (x:ℤ)^(k+1) + T := by
    rw [hP, hr]
    have he : P k + (x:ℤ)^(k+1)*T = (x:ℤ)^(k+1)*(P k / (x:ℤ)^(k+1) + T) := by
      rw [mul_add, Int.mul_ediv_cancel' h]
    rw [he, mul_dvd_mul_iff_left (by positivity : (x:ℤ)^(k+1) ≠ 0)]
  constructor
  · intro hd
    have hfirst := (pow_dvd_pow (x:ℤ) hk).trans hd
    rw [hP, dvd_add_left (dvd_mul_right _ _)] at hfirst
    exact ⟨hfirst, (hcan hfirst).mp hd⟩
  · rintro ⟨h₁,h₂⟩
    exact (hcan h₁).mpr h₂

/-- For a prime power the row determines the entire weight by a single
valuation. Only the tail after the short reconstruction remains. -/
def H1 : Prop :=
  ∀ r l p : ℕ, 9 ≤ r → 0 < l → p.Prime → 3 ≤ p →
    let e := padicValNat p ((r+1)^l-r^l) / l
    let x := (p^e)^l
    let C (i : ℕ) := (((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l
    let P (j y : ℕ) := ((r:ℤ)+1)^l-(r:ℤ)^l + ∑ i ∈ range j, C i * (y:ℤ)^(i+1)
    2 ≤ e → p^e ≤ r →
    ∀ k : ℕ, 0 < k → 3*k ≤ r → p^(k-1) ≤ r → r < p^k →
      (∀ y : ℕ, (y < p^(l*k) ∧ p^l ∣ y ∧ (p:ℤ)^(l*(k+1)) ∣ P k y) ↔ y = x) →
      (x:ℤ)^(k+1) ∣ P k x →
      ¬ (x:ℤ)^(r-(k+1)) ∣ P k x / (x:ℤ)^(k+1) +
        ∑ i ∈ range (r-k), C (k+i) * (x:ℤ)^i

/-- With at least two prime divisors the independently reconstructed
weight powers must coincide. Every prime exponent is prescribed by the row. -/
def H2 : Prop :=
  ∀ r l x : ℕ, 9 ≤ r → 0 < l → 0 < x → x ≤ r^l →
    let C (i : ℕ) := (((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l
    let P (j y : ℕ) := ((r:ℤ)+1)^l-(r:ℤ)^l + ∑ i ∈ range j, C i * (y:ℤ)^(i+1)
    (∀ u : ℕ, u.Prime → u ∣ x →
      3 ≤ u ∧ padicValNat u x = l * (padicValNat u ((r+1)^l-r^l) / l) ∧
      ∀ j : ℕ, 0 < j → 3*j ≤ r → u^(j-1) ≤ r → r < u^j →
        ∀ y : ℕ, (y < u^(l*j) ∧ u^l ∣ y ∧ (u:ℤ)^(l*(j+1)) ∣ P j y) ↔ y = x) →
    ∀ p q k : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ x → q ∣ x →
      0 < k → 3*k ≤ r → p^(k-1) ≤ r → r < p^k →
      (x:ℤ)^(k+1) ∣ P k x →
      ¬ (x:ℤ)^(r-(k+1)) ∣ P k x / (x:ℤ)^(k+1) +
        ∑ i ∈ range (r-k), C (k+i) * (x:ℤ)^i

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2.H2 := by
  intro h₁ h₂ a l r ha hc ho hl hr hbound hd
  have har : a ≤ r := hbound.1
  have ha0 : 0 < a := by omega
  have hr9 := (comp_nine ha ho hc).trans har
  let A : ℤ := ((r:ℤ)+1)^l-(r:ℤ)^l
  let C (i : ℕ) := (((r+1).choose (i+2) : ℕ) : ℤ)^l - ((r.choose (i+2) : ℕ):ℤ)^l
  let P (j y : ℕ) := A + ∑ i ∈ range j, C i * (y:ℤ)^(i+1)
  have hf : (a:ℤ)^(l*r) ∣ P r (a^l) := (expand_row ha0 hl).mp hd
  have hfirst := first_difference (r := r) hr ha0 hl hf
  have hthree (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) : 3 ≤ p := by
    have := hp.two_le
    have he : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hpa)
    omega
  have he (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) :
      padicValNat p ((r+1)^l-r^l) / l = padicValNat p a :=
    full_valuation hp hl (by omega : 2 ≤ r) ha0 hpa
      (second_regular hp hr hl ((pow_dvd_pow_of_dvd hpa l).trans hfirst)) hf
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hp3 := hthree p hp hpa
  obtain ⟨k,hk,hkr,hlo,hhi⟩ := short_precision (by omega : 3 ≤ r) hp3
  have hk3 : 3*k ≤ r := by
    have := (short_precision_bound hp3 hk hlo).2 hr9
    omega
  have hpow : ((a^l : ℕ):ℤ)^r ∣ P r (a^l) := by rw [Int.natCast_pow, ← pow_mul]; exact hf
  obtain ⟨hpre,htail⟩ := (carry_iff (l := l) (pow_pos ha0 l) hkr).mp hpow
  rcases split_primes hp ha0 hpa with heq | ⟨q,hq,hqa,hne⟩
  · have hpure := h₁ r l p hr9 hl hp hp3
    dsimp only at hpure
    rw [he p hp hpa] at hpure
    have he2 : 2 ≤ padicValNat p a := by
      by_contra! h
      rcases (by omega : padicValNat p a = 0 ∨ padicValNat p a = 1) with h | h
      · rw [h, pow_zero] at heq
        omega
      · rw [h, pow_one] at heq
        exact hc (heq.symm ▸ hp)
    rw [← heq] at hpure
    exact hpure he2 har k hk hk3 hlo hhi (read_weight hp hl ha0 har hpa hk hkr hhi hf) hpre htail
  · refine h₂ r l (a^l) hr9 hl (pow_pos ha0 _) (Nat.pow_le_pow_left har _) ?_
      p q k hp hq hne (dvd_pow hpa hl.ne') (dvd_pow hqa hl.ne') hk hk3 hlo hhi hpre htail
    intro u hu hux
    let : Fact u.Prime := ⟨hu⟩
    have hua := hu.dvd_of_dvd_pow hux
    refine ⟨hthree u hu hua, ?_, ?_⟩
    · rw [padicValNat.pow, he u hu hua]
    · intro j hj hj3 _ hjhi
      exact read_weight hu hl ha0 har hua hj (by omega) hjhi hf

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2_H2_R1
