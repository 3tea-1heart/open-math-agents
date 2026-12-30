import OMAReductions.R_oeis_a266191_R1_H1_R1

/-!
# A266191. Small adjacent products from two one-term tail estimates
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191. Target from @MonMothma1ABY (#392646).
The period-three law and halving argument follow #344571, which credits
@JensFred (#138224) and @AtTheGallows (#240814).

Consider the first 11^d + 3 terms. An oversized odd part is itself
an earlier term or the term in question. Up to exponent 2^d each such
odd part costs at most 2^d positions by injectivity. Handle the remaining
positions by a valuation tail estimate. Deleting the two pairs incident
to each exceptional position still leaves enough pairs in each residue
class inside the original time window. Both tail estimates remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open Classical

/-- A bound only on actual large odd values, on arbitrarily large scales. -/
def H1 : Prop := ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
  ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 16^d ≤ x)).card ≤ 5^d

/-- A bound only on positions divisible by a very large power of two
in value. No restriction on the size of their odd parts. -/
def H2 : Prop := ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
  ((Finset.range (11^d+2)).filter (fun i => 2^d ≤ padicValNat 2 (a (i+2)))).card ≤ 10^d

lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)

/-- At the first step use 6 as a witness. Thereafter shift the
departing term until it exceeds the sum of the entire list. -/
lemma choice_spec (i : ℕ) : 0 < a (i+4) ∧ a (i+4) ∉ terms i ∧
    IsFibbinary (a (i+4) * a (i+3) * a (i+2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i+3) * a (i+2)) := by
    cases i with
    | zero =>
      rw [two,three]
      exact ⟨6,by decide,by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j+2),by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j+2) * a (j+1+3) * a (j+1+2) =
            a (j+4) * a (j+3) * a (j+2) by ring]⟩
  obtain ⟨b,hb,hf⟩ := exists_base
  let e := (terms i).sum+1
  have hbig : (terms i).sum < b*2^e := by
    have hp : e < 2^e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2^e) hb)
  have le_sum (l : List ℕ) (m : ℕ) (h : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with he | hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  have hfree : b*2^e ∉ terms i := fun hm => hbig.not_ge (le_sum _ _ hm)
  rw [a_next,← (tail_values i).1,← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b*2^e,by positivity,hfree,?_⟩
  rw [(tail_values i).1,(tail_values i).2,
    show b*2^e*a (i+3)*a (i+2) = b*a (i+3)*a (i+2)*2^e by ring,fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

lemma positive (i : ℕ) : 0 < a (i+2) := by
  match i with
  | 0 => rw [two]; decide
  | 1 => rw [three]; decide
  | i+2 => exact (choice_spec i).1

lemma ordered {i j : ℕ} (h : i < j) : a (i+2) ≠ a (j+2) := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    rw [this,two,three]
    decide
  | j+2 =>
    intro he
    exact (choice_spec j).2.1 (he ▸ mem_index (i := i+1) (by omega))

lemma injective_shift : Function.Injective (fun i => a (i+2)) := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (ordered h he).elim
  · exact h
  · exact (ordered h he.symm).elim

lemma down (n x : ℕ) (hx : 0 < x) (h : 2*x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero => simp [terms] at h ⊢; omega
  | succ n ih =>
    rw [terms,List.mem_append,List.mem_singleton,← a_next] at h ⊢
    rcases h with hm | he
    · exact Or.inl (ih hm)
    left
    by_contra hm
    have hf := (choice_spec n).2.2
    rw [← he,mul_comm (2:ℕ) x,show x*2*a (n+3)*a (n+2) =
      x*(a (n+2)*a (n+3))*2^1 by ring,fib_scale] at hf
    have := (winner hx hm hf).2
    omega

lemma core_mem (n x e : ℕ) (hx : 0 < x) (h : 2^e*x ∈ terms n) : x ∈ terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (down n _ (by positivity) h)

lemma core_odd {x : ℕ} (h : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) h.ne'; omega)

lemma core_unique {x u e : ℕ} (h : x = 2^e * u) (ho : Odd u) : x.divMaxPow 2 = u := by
  have hp : 0 < x := by rw [h]; have := ho.pos; positivity
  have hc := core_odd hp
  have he := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hpow : 2^padicValNat 2 x * x.divMaxPow 2 = 2^e*u := he.trans h
  rcases lt_trichotomy (padicValNat 2 x) e with hlt|heq|hgt
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^padicValNat 2 x by positivity) hpow
    rw [this,pow_succ',mul_assoc] at hc
    exact (by have := Nat.odd_iff.mp hc; omega)
  · rw [heq] at hpow
    exact Nat.mul_left_cancel (by positivity) hpow
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^e by positivity) hpow
    rw [← this,pow_succ',mul_assoc] at ho
    exact (by have := Nat.odd_iff.mp ho; omega)

lemma core_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  apply core_unique (e := padicValNat 2 x + padicValNat 2 y) _ ((core_odd hx).mul (core_odd hy))
  rw [pow_add,mul_mul_mul_comm (2^_) (2^_), Nat.pow_padicValNat_mul_divMaxPow,
    Nat.pow_padicValNat_mul_divMaxPow]

lemma core_fib {x : ℕ} (hf : IsFibbinary x) : IsFibbinary (x.divMaxPow 2) := by
  apply (fib_scale _ (padicValNat 2 x)).mp
  rwa [mul_comm,Nat.pow_padicValNat_mul_divMaxPow]

lemma pattern (i : ℕ) :
    (a (i+2)).divMaxPow 2 % 4 = (if i%3 = 0 then 1 else 3) ∧
    (a (i+3)).divMaxPow 2 % 4 = (if i%3 = 2 then 1 else 3) := by
  induction i with
  | zero =>
    have h2 := core_unique (x := 2) (u := 1) (e := 1) rfl (by decide)
    have h3 := core_unique (x := 3) (u := 3) (e := 0) rfl (by decide)
    rw [two,three,h2,h3]
    decide
  | succ i ih =>
    have hx := positive i
    have hy := positive (i+1)
    have hz := positive (i+2)
    have hf := core_fib (choice_spec i).2.2
    rw [core_mul (Nat.mul_pos hz hy) hx,core_mul hz hy] at hf
    have ho := ((core_odd hz).mul (core_odd hy)).mul (core_odd hx)
    have hr : ((a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2)%4 = 1 := by
      let z := (a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2
      have hz0 : z%2 = 1 := Nat.odd_iff.mp ho
      have hb := (fib_bits z).mp hf 0
      rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq] at hb
      change z%4 = 1
      simp [hz0] at hb
      omega
    rw [Nat.mul_mod,Nat.mul_mod ((a (i+4)).divMaxPow 2) ((a (i+3)).divMaxPow 2) 4,ih.1,ih.2] at hr
    change (a (i+3)).divMaxPow 2 % 4 = _ ∧ (a (i+4)).divMaxPow 2 % 4 = _
    rw [ih.2]
    split_ifs at * <;> omega

lemma residue (i : ℕ) :
    (a (i+2)*a (i+3)).divMaxPow 2 % 4 = if i%3 = 1 then 1 else 3 := by
  rw [core_mul (positive i) (positive (i+1)),Nat.mul_mod,(pattern i).1,(pattern i).2]
  split_ifs <;> omega

/-- Charge a large core either to a high valuation or to its actual odd
value and low exponent. -/
lemma charge (d : ℕ)
    (ha : ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 16^d ≤ x)).card ≤ 5^d)
    (hb : ((Finset.range (11^d+2)).filter
      (fun i => 2^d ≤ padicValNat 2 (a (i+2)))).card ≤ 10^d) :
    ((Finset.range (11^d+2)).filter (fun i => 16^d ≤ (a (i+2)).divMaxPow 2)).card ≤
      2 * 10^d := by
  let I := Finset.range (11^d+2)
  let A := (terms (11^d)).toFinset.filter (fun x => Odd x ∧ 16^d ≤ x)
  let E := fun i => padicValNat 2 (a (i+2))
  let C := fun i => (a (i+2)).divMaxPow 2
  let S := I.filter (fun i => 16^d ≤ C i)
  let L := S.filter (fun i => E i < 2^d)
  let T := I.filter (fun i => 2^d ≤ E i)
  have he (i : ℕ) : 2^E i * C i = a (i+2) := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hl : L.card ≤ (Finset.range (2^d) ×ˢ A).card := by
    apply Finset.card_le_card_of_injOn (fun i => (E i,C i))
    · intro i hi
      obtain ⟨hi,hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi,hbig⟩ := Finset.mem_filter.mp hi
      have hin : i < 11^d+2 := Finset.mem_range.mp hi
      have ho : Odd (C i) := core_odd (positive i)
      have hm : C i ∈ terms (11^d) := by
        apply core_mem _ _ (E i) ho.pos
        rw [he]
        exact mem_index (i := i+1) (by omega)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,ho,hbig⟩⟩
    · intro i _ j _ heq
      exact injective_shift ((he i).symm.trans
        ((congrArg (fun p : ℕ × ℕ => 2^p.1 * p.2) heq).trans (he j)))
  have hsub : S ⊆ L ∪ T := by
    intro i hi
    rcases lt_or_ge (E i) (2^d) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,h⟩)
  rw [Finset.card_product, Finset.card_range] at hl
  have hL : L.card ≤ 10^d := by
    exact hl.trans ((Nat.mul_le_mul_left (2^d) ha).trans_eq (mul_pow 2 5 d).symm)
  change S.card ≤ _
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le L T).trans
    ((Nat.add_le_add hL hb).trans_eq (two_mul _).symm))

lemma retain {J S : Finset ℕ} {g : ℕ → ℕ} (hg : Function.Injective g) :
    J.card ≤ (J.filter (fun j => g j ∉ S)).card + S.card := by
  have hcard : (J.filter (fun j => g j ∈ S)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn g
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · exact hg.injOn
  have h := Finset.card_filter_add_card_filter_not (s := J) (p := fun j => g j ∈ S)
  omega

lemma adjacent (d r : ℕ) (hr : r = 1 ∨ r = 3)
    (bad : ((Finset.range (11^d+2)).filter
      (fun i => 16^d ≤ (a (i+2)).divMaxPow 2)).card ≤ 2 * 10^d) :
    11^d / 3 ≤ ((Finset.range (16^d)).filter (fun i =>
      (a (i+2)*a (i+3)).divMaxPow 2 < 256^d ∧
      (a (i+2)*a (i+3)).divMaxPow 2 % 4 = r)).card + 4 * 10^d := by
  let J := Finset.range (11^d / 3)
  let S := (Finset.range (11^d+2)).filter (fun i => 16^d ≤ (a (i+2)).divMaxPow 2)
  let g := fun j : ℕ => 3*j + (if r = 1 then 1 else 2)
  let A := J.filter (fun j => g j ∉ S)
  let W := A.filter (fun j => g j+1 ∉ S)
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  have h₁ : J.card ≤ A.card + S.card := retain hg
  have h₂ : A.card ≤ W.card + S.card :=
    retain (g := fun j => g j + 1) (fun i j h => hg (Nat.add_right_cancel h))
  have hs (i : ℕ) (hi : i < 11^d+2) (h : i ∉ S) : (a (i+2)).divMaxPow 2 < 16^d := by
    exact lt_of_not_ge (fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he⟩))
  have hsize : 11^d ≤ 16^d := Nat.pow_le_pow_left (by decide) _
  refine le_trans (b := W.card + 4*10^d) ?_ (Nat.add_le_add_right ?_ _)
  · change S.card ≤ _ at bad
    unfold J at h₁
    rw [Finset.card_range] at h₁
    omega
  · apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj,hc⟩ := Finset.mem_filter.mp ha
      have hj' : j < 11^d/3 := Finset.mem_range.mp hj
      have hgj : g j < 11^d := by unfold g; split <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hgj.trans_le hsize),?_,?_⟩
      · rw [core_mul (positive _) (positive (g j+1))]
        exact (Nat.mul_lt_mul_of_lt_of_lt (hs _ (by omega) hc)
          (hs _ (by omega) hb)).trans_eq (mul_pow 16 16 d).symm
      · rw [residue]
        unfold g
        split_ifs <;> omega
    · exact hg.injOn

lemma gap (d : ℕ) : (d+10)*10^d ≤ 10*11^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right 11 ih, Nat.zero_le (d * 10^d)]

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1.H1 := by
  intro h₁ h₂ r hr K
  obtain ⟨D,hD⟩ := h₂
  obtain ⟨d,hd,ha⟩ := h₁ (D + 30*K + 200)
  have h := adjacent d r hr (charge d ha (hD d (by omega)))
  have hgap := (Nat.mul_le_mul_right (10^d) (show 30*K+200 ≤ d+10 by omega)).trans (gap d)
  have hp : 0 < 10^d := by positivity
  rw [add_mul,mul_assoc] at hgap
  refine ⟨d,?_⟩
  dsimp only
  omega

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1
