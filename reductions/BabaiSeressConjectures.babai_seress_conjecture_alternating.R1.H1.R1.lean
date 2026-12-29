import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1
import Mathlib

/-!
For permutations g and h, disagreement of gh and hg can occur only on
the intersection of their supports and on two incoming boundaries.
This gives a cut estimate for a short conjugate of g. In the interval
between one third and one half, the resulting gain is proportional to
the distance from one half. Charging the expanded word length against
the tenth power of that distance keeps the total cost polynomial.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1_H1_R1

open OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1
open Equiv

/-- Reach a nonidentity word moving at most half the points minus 120. -/
def H1 : Prop :=
  ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ →
    ∃ l : List (alternatingGroup (Fin n)),
      (∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) ∧ l.length ≤ n ^ C ∧ l.prod ≠ 1 ∧
      2 * (l.prod : Perm (Fin n)).support.card + 240 ≤ n

/-- Short transport of two directed cycle systems of equal size.
For a uniform relabeling the intersection has mean k²/n, and each
incoming boundary has mean k²(n-k)/(n(n-1)). The additive allowance
permits pinning one crossing and approximating the pair statistics. -/
def H2 : Prop :=
  ∃ D N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ → ∀ (g b : Perm (Fin n)) (k : ℕ),
    g.support.card = k → b.support.card = k → n < 3 * k → 2 * k ≤ n →
    ∃ w : List (alternatingGroup (Fin n)),
      (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ D ∧
      let u : Perm (Fin n) := w.prod
      let h := u * b * u⁻¹
      let I := g.support ∩ h.support
      (∃ x ∈ I, g⁻¹ x ∉ I) ∧
      2 * n * (I.card + (I.filter fun x => g⁻¹ x ∉ I).card +
        (I.filter fun x => h⁻¹ x ∉ I).card) ≤ 2 * k * k + n * k + 20 * n

/-- Pull disagreement back along hg. Off the common support one of
the two permutations fixes the point, so the other must enter it. -/
lemma cut_bound {n : ℕ} (g h : Perm (Fin n)) (I : Finset (Fin n))
    (hI : I = g.support ∩ h.support) :
    (g * h * g⁻¹ * h⁻¹).support.card ≤ I.card +
      (I.filter fun x => g⁻¹ x ∉ I).card + (I.filter fun x => h⁻¹ x ∉ I).card := by
  let A := I.filter fun x => g⁻¹ x ∉ I
  let B := I.filter fun x => h⁻¹ x ∉ I
  let U := I ∪ A.image (fun x => g⁻¹ x) ∪ B.image (fun x => h⁻¹ x)
  have cover (x : Fin n) (hx : g (h x) ≠ h (g x)) : x ∈ U := by
    by_cases hi : x ∈ I
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    by_cases hg : g x = x
    · have hh : h x ≠ x := by
        intro he
        exact hx (by rw [he, hg, he])
      have hm : h x ∈ I := by
        rw [hI, Finset.mem_inter, Perm.mem_support, Perm.apply_mem_support, Perm.mem_support]
        exact ⟨by simpa only [hg] using hx, hh⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨h x, Finset.mem_filter.mpr ⟨hm, by simpa using hi⟩, by simp⟩)
    have hh : h x = x := by
      by_contra hn
      exact hi (hI.symm ▸ Finset.mem_inter.mpr ⟨Perm.mem_support.mpr hg, Perm.mem_support.mpr hn⟩)
    have hm : g x ∈ I := by
      rw [hI, Finset.mem_inter, Perm.apply_mem_support, Perm.mem_support, Perm.mem_support]
      exact ⟨hg, by simpa only [hh] using hx.symm⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨g x, Finset.mem_filter.mpr ⟨hm, by simpa using hi⟩, by simp⟩))
  have sub : (g * h * g⁻¹ * h⁻¹).support ⊆ U.image (fun x => h (g x)) := by
    intro y hy
    let x := g⁻¹ (h⁻¹ y)
    have he : h (g x) = y := by simp [x]
    refine Finset.mem_image.mpr ⟨x, cover x ?_, he⟩
    rw [he]
    exact Perm.mem_support.mp hy
  calc
    _ ≤ U.card := (Finset.card_le_card sub).trans Finset.card_image_le
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      Finset.card_image_le)

lemma crossing {n : ℕ} (g h : Perm (Fin n)) (I : Finset (Fin n))
    (hI : I = g.support ∩ h.support) (hit : ∃ x ∈ I, g⁻¹ x ∉ I) :
    g * h * g⁻¹ * h⁻¹ ≠ 1 := by
  obtain ⟨x, hx, hy⟩ := hit
  rw [hI, Finset.mem_inter] at hx hy
  have hfix : h (g⁻¹ x) = g⁻¹ x := by
    by_contra hn
    exact hy ⟨Perm.apply_mem_support.mp (by simpa using hx.1), Perm.mem_support.mpr hn⟩
  intro he
  have eq := DFunLike.congr_fun he (h x)
  simp only [Perm.mul_apply, perm_inv_apply_self, hfix, perm_apply_inv_self, Perm.one_apply] at eq
  exact Perm.mem_support.mp hx.2 eq.symm

lemma gain {n k j : ℕ} (hn : n < 3 * k) (hk : 2 * k + 240 ≤ n)
    (hj : 2 * n * j ≤ 2 * k * k + n * k + 20 * n) :
    j < k ∧ 5 * (n - 2 * k) ≤ 4 * (n - 2 * j) := by
  have hmul := Nat.mul_le_mul_right (n - 2*k) hn.le
  have h3 := Nat.mul_le_mul_left n hk
  have h4 : n * (8 * j + n) ≤ n * (10 * k) := by
    zify [show 2*k ≤ n by omega] at hmul hj h3 ⊢
    linarith
  have := Nat.le_of_mul_le_mul_left h4 (by omega)
  omega

/-- Every generator occurrence is counted, including both copies of
the conjugator and both copies of its inverse. -/
lemma expand_word {G : Type} [Group G] {S : Set G} (l w : List G)
    (hl : ∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) (hw : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S)
    (M : ℕ) (hlM : l.length ≤ M) (hwM : w.length ≤ M) :
    ∃ v : List G, (∀ a ∈ v, a ∈ S ∨ a⁻¹ ∈ S) ∧ v.length ≤ 8 * M ∧
      v.prod = l.prod * (w.prod * l.prod * w.prod⁻¹) * l.prod⁻¹ *
        (w.prod * l.prod * w.prod⁻¹)⁻¹ := by
  obtain ⟨li, hli, eli, pli⟩ := symWord_inv hl
  obtain ⟨wi, hwi, ewi, pwi⟩ := symWord_inv hw
  let parts := [l.prod, w.prod, l.prod, w.prod⁻¹, l.prod⁻¹, w.prod, l.prod⁻¹, w.prod⁻¹]
  have hparts : ∀ x ∈ parts, ∃ r : List G,
      (∀ a ∈ r, a ∈ S ∨ a⁻¹ ∈ S) ∧ r.length ≤ M ∧ r.prod = x := by
    intro x hx
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨l, hl, hlM, rfl⟩
      | exact ⟨w, hw, hwM, rfl⟩
      | exact ⟨li, hli, eli.le.trans hlM, pli⟩
      | exact ⟨wi, hwi, ewi.le.trans hwM, pwi⟩
  obtain ⟨v, hv, hvM, hp⟩ := symWord_list_prod parts hparts
  refine ⟨v, hv, hvM, ?_⟩
  rw [hp]
  simp [parts, mul_assoc]

/-- One expansion multiplies cost by at most eight. The gain in the
tenth power of the deficit absorbs that factor. -/
lemma charge {a b : ℕ} (h : 5 * a ≤ 4 * b) : 8 * a ^ 10 ≤ b ^ 10 := by
  have hp := Nat.pow_le_pow_left h 10
  rw [mul_pow, mul_pow] at hp
  omega

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1.H1 := by
  intro start transport
  obtain ⟨C, N, seed⟩ := start
  obtain ⟨D, P, move⟩ := transport
  refine ⟨max C D + 10, max (max N P) 2, ?_⟩
  intro n hn S hS
  have hn1 : 1 ≤ n := by omega
  have descend (k : ℕ) (l : List (alternatingGroup (Fin n)))
      (hl : ∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) (hl1 : l.prod ≠ 1)
      (hlk : (l.prod : Perm (Fin n)).support.card = k) (hk : 2 * k + 240 ≤ n) :
      ∃ v : List (alternatingGroup (Fin n)),
        (∀ a ∈ v, a ∈ S ∨ a⁻¹ ∈ S) ∧ v.prod ≠ 1 ∧
        3 * (v.prod : Perm (Fin n)).support.card ≤ n ∧
        v.length * (n - 2 * k) ^ 10 ≤ max l.length (n ^ D) * n ^ 10 := by
    induction k using Nat.strong_induction_on generalizing l with
    | h k ih =>
      by_cases small : 3 * k ≤ n
      · exact ⟨l, hl, hl1, by omega, Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_left (Nat.sub_le _ _) _)⟩
      let g : Perm (Fin n) := l.prod
      obtain ⟨w, hw, hwD, hit, cost⟩ :=
        move n (by omega) S hS g g k hlk hlk (by omega) (by omega)
      let u : Perm (Fin n) := w.prod
      let b := u * g * u⁻¹
      let I := g.support ∩ b.support
      let M := max l.length (n ^ D)
      obtain ⟨r, hr, hrM, hrp⟩ :=
        expand_word l w hl hw M (le_max_left _ _) (hwD.trans (le_max_right _ _))
      have er : (r.prod : Perm (Fin n)) = g * b * g⁻¹ * b⁻¹ := by
        rw [hrp]
        rfl
      have hr1 : r.prod ≠ 1 := by
        intro e
        apply crossing g b I rfl hit
        rw [← er, e]
        rfl
      let j := (r.prod : Perm (Fin n)).support.card
      have hj : 2 * n * j ≤ 2 * k * k + n * k + 20 * n := by
        unfold j
        rw [er]
        exact (Nat.mul_le_mul_left _ (cut_bound g b I rfl)).trans cost
      obtain ⟨hlt, hgap⟩ := gain (by omega : n < 3 * k) hk hj
      obtain ⟨v, hv, hv1, hsmall, hlen⟩ := ih j hlt r hr hr1 rfl (by omega)
      refine ⟨v, hv, hv1, hsmall, ?_⟩
      have hmax : max r.length (n ^ D) ≤ 8 * M :=
        max_le hrM ((le_max_right l.length (n ^ D)).trans (by unfold M; omega))
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
      calc
        8 * (v.length * (n - 2 * k) ^ 10) = v.length * (8 * (n - 2 * k) ^ 10) := by ring
        _ ≤ v.length * (n - 2 * j) ^ 10 := Nat.mul_le_mul_left _ (charge hgap)
        _ ≤ max r.length (n ^ D) * n ^ 10 := hlen
        _ ≤ 8 * M * n ^ 10 := Nat.mul_le_mul_right _ hmax
        _ = 8 * (M * n ^ 10) := Nat.mul_assoc _ _ _
  obtain ⟨l, hl, hlC, hl1, hk⟩ := seed n (by omega) S hS
  obtain ⟨v, hv, hv1, hsmall, hlen⟩ := descend _ l hl hl1 rfl hk
  refine ⟨v, hv, ?_, hv1, hsmall⟩
  rw [pow_add]
  have hmax : max l.length (n ^ D) ≤ n ^ max C D :=
    max_le (hlC.trans (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      (Nat.pow_le_pow_right hn1 (le_max_right _ _))
  exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 10)).trans
    (hlen.trans (Nat.mul_le_mul_right _ hmax))

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R1_H1_R1
