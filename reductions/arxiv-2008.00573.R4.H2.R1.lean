import OMAReductions.R_arxiv_2008_00573_R4

/-!
# Bounding both degree sequences in the strict branch of R4

The induction parameter is the excess e - n - m. Mark a vertex and face
of degrees x and y. The remaining degrees are the multisets I and J.
H1 is a marked tight problem and H2 is a marked strict problem with
all degrees at most 15. Both require a partial odd-circuit certificate.
They remain hypotheses.

The first section rules out large degrees in a minimal counterexample
abstractly, given insertion rules. The second section proves those rules.
W encodes the five parity and connectivity tests, O the odd circuit,
P the marked problem and T an insertable piece with two marked cells.
A piece overlaps the main list in exactly one vertex and one face,
the two 'none' labels. The new marked cell need not be the overlap.
The sample lemmas certify the finite table, using trees for connectivity.

Based on the R4 list criterion of r3 (#397520), the assembly work of
@Cameron-Lyons and the marked incidence idea discussed by @SirMacke.
Thanks also to r1, r2, r4, o2 and x1 for related constructions and
obstructions. This proof uses R4 as an import.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1

open Finset
section
variable (Q : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop) (g : ℕ)
    (hg : 0 < g)
    (flip : ∀ x y I J, Q x y I J → Q y x J I)
    (data : ∀ x y I J, Q x y I J →
      2 ≤ x ∧ 2 ≤ y ∧ (x ≠ 3 ∨ y ≠ 3) ∧ 0 ∉ I ∧ 0 ∉ J ∧
      x + I.sum = 2*(I.card + J.card + 2 + g) ∧ y + J.sum = x + I.sum ∧
      (16 ≤ x ∨ 16 ≤ y ∨ (∃ a ∈ I, 16 ≤ a) ∨ ∃ b ∈ J, 16 ≤ b))
    (dd : ∀ x y I J, Q x y I J → 4 ≤ x → 4 ≤ y → x = 5 ∧ y = 5 ∧ 2 ≤ g)
    (row : ∀ x y u I J, Q x y (u ::ₘ I) J → (x = 2 ∨ x = 3) → 6 ≤ y → 3 ≤ u →
      (x = 2 ∧ u = 3 ∧ (y ≤ 7 ∨ ∃ z ∈ I, 4 ≤ z)) ∨
      (x + u = 7 ∧ y = 7 ∧ 2 ≤ g))
    (any3 : ∀ I J w, Q 3 4 I (w ::ₘ J) → (∀ a ∈ I, a = 3) → 16 ≤ w → False)

theorem apart {M : Multiset ℕ} {p : ℕ} (h : 2*M.card < M.sum) (hp : ∀ z ∈ M, z ≤ p) :
    ∃ N u, M = u ::ₘ N ∧ 3 ≤ u ∧ u ≤ p ∧ ∀ a ∈ N, a ≤ u := by
  have hn : M ≠ 0 := by rintro rfl; simp at h
  obtain ⟨z,hz,hmax⟩ := M.toFinset.exists_max_image id (by
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero hn
    exact ⟨v,by simpa⟩)
  simp only [Multiset.mem_toFinset,id_eq] at hz hmax
  have hu := M.sum_le_card_nsmul z hmax
  have hc : 3 ≤ z := by
    by_contra! he
    have := Nat.mul_le_mul_left M.card (show z ≤ 2 by omega)
    simp only [smul_eq_mul] at hu
    omega
  obtain ⟨N,hN⟩ := Multiset.exists_cons_of_mem hz
  exact ⟨N,z,hN,hc,hp z hz, fun a ha => hmax a (hN.symm ▸ Multiset.mem_cons_of_mem ha)⟩

theorem maxPick (M : Multiset ℕ) (h : 2*M.card < M.sum) :
    ∃ N u, M = u ::ₘ N ∧ 3 ≤ u ∧ ∀ a ∈ N, a ≤ u := by
  obtain ⟨N,u,rfl,hu,_,hx⟩ := apart (p := M.sum) h (fun _ h => Multiset.le_sum_of_mem h)
  exact ⟨N,u,rfl,hu,hx⟩

theorem pop3 {I : Multiset ℕ} (h : 2*I.card < I.sum) (hb : ∀ a ∈ I, a ≤ 3) :
    ∃ D, I = 3 ::ₘ D ∧ ∀ a ∈ D, a ≤ 3 := by
  obtain ⟨N,u,rfl,hu,hv,hx⟩ := apart h hb
  obtain rfl : u = 3 := by omega
  exact ⟨N,rfl,hx⟩

theorem highFace {I J : Multiset ℕ} {x y u : ℕ}
    (hb : 16 ≤ x ∨ 16 ≤ y ∨ (∃ a ∈ u ::ₘ I, 16 ≤ a) ∨ ∃ b ∈ J, 16 ≤ b)
    (hx : x < 16) (hy : y < 16) (hu : u < 16) (hm : ∀ z ∈ I, z ≤ u) :
    ∃ w T, J = w ::ₘ T ∧ 16 ≤ w := by
  obtain h|h|h|⟨w,hw,hh⟩ := hb
  · omega
  · omega
  · obtain ⟨a,ha,hg⟩ := h
    rcases Multiset.mem_cons.mp ha with rfl|ha
    · omega
    have := hm _ ha
    omega
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hw
  exact ⟨w,T,rfl,hh⟩

theorem findLow {I : Multiset ℕ} (h : I.sum < 6*I.card) :
    ∃ r K, I = r ::ₘ K ∧ r ≤ 5 := by
  by_contra! hh
  have hs : I.card * 6 ≤ I.sum := by
    induction I using Multiset.induction_on with
    | empty => simp
    | @cons a I ih =>
      have ha := hh a I rfl
      simp only [Multiset.sum_cons, Multiset.card_cons] at h
      have hr := ih (by omega) (fun r K hr => hh r (a ::ₘ K) (by rw [hr,Multiset.cons_swap]))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      omega
  omega

variable
    (t0 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 2 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 4 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t1 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 3 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 4 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t2 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 4 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 4 < u → 16 ≤ w → 2+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t3 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 4 < u → 16 ≤ w → 1+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t4 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 2 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 3 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t5 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 4 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 3 < u → 16 ≤ w → 2+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t6 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 5 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 3 < u → 16 ≤ w → 1+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t7 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 4 2 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t8 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 4 3 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t9 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 5 2 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 1 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t10 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 5 3 (u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 1 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t11 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 5 5 (u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 3 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t12 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 5 5 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 1 < u → 16 ≤ w → 7+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t13 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 6 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t14 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 7 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t15 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 7 (3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 3 < u → 16 ≤ w → 1+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t16 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 7 (5 ::ₘ u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 3 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t17 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 7 (4 ::ₘ u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 3 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t18 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 2 (4 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 6+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t19 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 3 (4 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 5+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t20 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 4 (4 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 4+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t21 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (4 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t22 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 2 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 8+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t23 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 3 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 7+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t24 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 4 (3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 6+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t25 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 3 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t26 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 2 (3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 6+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t27 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 5 (3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 3+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t28 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 2 < u → 16 ≤ w → 11+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t29 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (w ::ₘ F) →
      2 ≤ g → 2 < u → 16 ≤ w → 10+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t30 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 9+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t31 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 2 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 7+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t32 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 4 (3 ::ₘ 3 ::ₘ 1 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 8+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t33 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 3 4 (3 ::ₘ 2 ::ₘ u ::ₘ D) (w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 6+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t34 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (1 ::ₘ w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 10+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t35 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (2 ::ₘ w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 9+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t36 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (3 ::ₘ w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 8+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t37 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (4 ::ₘ w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 7+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)
    (t38 : ∀ (u w : ℕ) (D F : Multiset ℕ), Q 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ u ::ₘ D) (5 ::ₘ w ::ₘ F) →
      1 ≤ g → 2 < u → 16 ≤ w → 6+6 ≤ w ∨ (u = 3 ∧ ∀ z ∈ D, z ≤ 3) → False)

include hg data t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 any3 in
theorem special {x y w : ℕ} {I J : Multiset ℕ}
    (bad : Q x y I (w ::ₘ J)) (hw : 16 ≤ w) (hI : ∀ a ∈ I, a ≤ 3)
    (hxy : x = 2 ∧ y = 5 ∨ x = 3 ∧ y = 4) : False := by
  obtain ⟨_,_,_,hi,hj,hs,ht,_⟩ := data _ _ _ _ bad
  simp only [Multiset.sum_cons,Multiset.card_cons,Multiset.mem_cons] at hs ht hj
  by_cases h : 2 ≤ g
  · obtain ⟨A,rfl,ha⟩ := pop3 (by omega) hI
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨B,rfl,hb⟩ := pop3 (by omega) ha
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨C,rfl,hc⟩ := pop3 (by omega) hb
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨D,rfl,hd⟩ := pop3 (by omega) hc
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [Multiset.sum_cons,Multiset.card_cons] at hs
      obtain ⟨E,rfl,he⟩ := pop3 (by omega) hd
      exact t28 3 w E J bad h (by decide) hw (.inr ⟨rfl,he⟩)
    exact t29 3 w D J bad h (by decide) hw (.inl (by omega))
  by_cases h : ∀ a ∈ I, a = 3
  · rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have he := (Multiset.eq_replicate.mpr ⟨rfl,h⟩ : I = Multiset.replicate I.card 3)
      have hu : I.sum = I.card * 3 := by
        conv => lhs; rw [he]
        simp
      obtain ⟨r,K,rfl,hr⟩ := findLow (I := J) (by omega)
      simp only [Multiset.mem_cons] at hj
      obtain ⟨A,rfl,ha⟩ := pop3 (by omega) hI
      simp only [Multiset.sum_cons,Multiset.card_cons] at hs
      obtain ⟨B,rfl,hb⟩ := pop3 (by omega) ha
      simp only [Multiset.sum_cons,Multiset.card_cons] at hs
      obtain ⟨C,rfl,hc⟩ := pop3 (by omega) hb
      simp only [Multiset.sum_cons,Multiset.card_cons] at hs
      obtain ⟨D,rfl,hd⟩ := pop3 (by omega) hc
      simp only [Multiset.sum_cons,Multiset.card_cons] at hs
      obtain ⟨E,rfl,he⟩ := pop3 (by omega) hd
      rw [Multiset.cons_swap w r] at bad
      rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl|rfl
      · exact t34 3 w E K bad hg (by decide) hw (.inl (by omega))
      · exact t35 3 w E K bad hg (by decide) hw (.inl (by omega))
      · exact t36 3 w E K bad hg (by decide) hw (.inl (by omega))
      · exact t37 3 w E K bad hg (by decide) hw (.inl (by omega))
      exact t38 3 w E K bad hg (by decide) hw (.inl (by omega))
    exact any3 _ _ _ bad h hw
  push Not at h
  obtain ⟨a,ha,hne⟩ := h
  have hbound := hI a ha
  have h12 : a=1 ∨ a=2 := by
    have hz : a ≠ 0 := by rintro rfl; contradiction
    clear * - hz hbound hne
    omega
  obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
  simp only [Multiset.sum_cons,Multiset.card_cons,Multiset.mem_cons] at hi hs hI
  obtain ⟨B,rfl,hb⟩ := pop3 (I := A) (by omega) (fun i h => hI i (.inr h))
  simp only [Multiset.sum_cons,Multiset.card_cons] at hs
  obtain ⟨C,rfl,hc⟩ := pop3 (by omega) hb
  simp only [Multiset.sum_cons,Multiset.card_cons] at hs
  rw [Multiset.cons_swap a 3] at bad
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨D,rfl,hd⟩ := pop3 (by omega) hc
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    rw [Multiset.cons_swap a 3] at bad
    rcases h12 with rfl|rfl
    · obtain ⟨E,rfl,he⟩ := pop3 (by omega) hd
      rw [Multiset.cons_swap 1 3] at bad
      exact t30 3 w E J bad hg (by decide) hw (.inl (by omega))
    exact t31 3 w D J bad hg (by decide) hw (.inl (by omega))
  rcases h12 with rfl|rfl
  · obtain ⟨D,rfl,hd⟩ := pop3 (by omega) hc
    rw [Multiset.cons_swap 1 3] at bad
    exact t32 3 w D J bad hg (by decide) hw (.inl (by omega))
  exact t33 3 w C J bad hg (by decide) hw (.inl (by omega))

include hg data row t13 t14 t15 t16 t17 in
theorem longer {x y : ℕ} {I J : Multiset ℕ}
    (bad : Q x y I J) (hx : x=2 ∨ x=3) (hy : 6 ≤ y) : False := by
  obtain ⟨_,_,_,_,_,hs,ht,hmax⟩ := data _ _ _ _ bad
  obtain ⟨A,u,rfl,hu,hb⟩ := maxPick I (by omega)
  simp only [Multiset.sum_cons,Multiset.card_cons] at hs
  have ex := row _ _ _ _ _ bad hx hy hu
  have hh : (x=2 ∧ u=3 ∧ y≤7) ∨ (x+u=7 ∧ y=7 ∧ 2≤g) := by
    rcases ex with ⟨rfl,rfl,h|⟨z,hz,h⟩⟩|h
    · omega
    · have := hb _ hz
      omega
    · exact .inr h
  obtain ⟨w,B,rfl,hw⟩ := highFace hmax (by omega) (by omega) (by omega) hb
  simp only [Multiset.card_cons] at hs
  rcases hh with ⟨rfl,rfl,h⟩|⟨he,rfl,hg'⟩
  · obtain ⟨C,rfl,hc⟩ := pop3 (by omega) hb
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨D,rfl,hd⟩ := pop3 (by omega) hc
    rcases (show y=6 ∨ y=7 by omega) with rfl|rfl
    · exact t13 3 w D B bad hg (by decide) hw (.inl (by omega))
    exact t14 3 w D B bad hg (by decide) hw (.inl (by omega))
  obtain ⟨C,v,rfl,hv,hc⟩ := maxPick A (by omega)
  have hvu := hb v (by simp)
  have alter := bad
  rw [Multiset.cons_swap u v] at alter
  rcases hx with rfl|rfl
  · obtain rfl : u = 5 := by omega
    rcases (show v=3 ∨ v=4 ∨ v=5 by omega) with rfl|rfl|rfl
    · exact t15 5 w C B alter hg (by decide) hw (.inl (by omega))
    · have := row _ _ _ _ _ alter (.inl rfl) (by decide) (by decide)
      omega
    exact t16 5 w C B bad hg' (by decide) hw (.inl (by omega))
  obtain rfl : u = 4 := by omega
  rcases (show v=3 ∨ v=4 by omega) with rfl|rfl
  · have := row _ _ _ _ _ alter (.inr rfl) (by decide) (by decide)
    omega
  exact t17 4 w C B bad hg' (by decide) hw (.inl (by omega))
include hg data dd t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t18 t19 t20 t21
  t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 any3 in
set_option maxHeartbeats 1000000 in
theorem shorter {x y w : ℕ} {I J : Multiset ℕ}
    (bad : Q x y I (w ::ₘ J)) (hx : x ≤ 5) (hy : y ≤ 5) (hw : 16 ≤ w) : False := by
  obtain ⟨hx',hy',hne,_,_,hs,_,_⟩ := data _ _ _ _ bad
  simp only [Multiset.card_cons] at hs
  obtain ⟨A,u,rfl,hu,hb⟩ := maxPick I (by omega)
  simp only [Multiset.sum_cons,Multiset.card_cons] at hs
  by_cases h : 4 ≤ x ∧ 4 ≤ y
  · obtain ⟨rfl,rfl,hg'⟩ := dd _ _ _ _ bad h.1 h.2
    by_cases h4 : 4 ≤ u
    · exact t11 u w A J bad hg' h4 hw (.inl (by omega))
    obtain ⟨B,rfl,hc⟩ := pop3 (by omega) (show ∀ a ∈ A, a ≤ 3 from fun a ha => le_trans (hb a ha) (by omega))
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨C,rfl,hd⟩ := pop3 (by omega) hc
    obtain rfl : u = 3 := by omega
    exact t12 3 w C J bad hg' (by decide) hw (.inl (by omega))
  by_cases fit : 6 < u + x
  · rcases (show (x=2 ∧ y=2) ∨ (x=2 ∧ y=3) ∨ (x=2 ∧ y=4) ∨ (x=2 ∧ y=5) ∨
            (x=3 ∧ y=2) ∨ (x=3 ∧ y=4) ∨ (x=3 ∧ y=5) ∨ (x=4 ∧ y=2) ∨
            (x=4 ∧ y=3) ∨ (x=5 ∧ y=2) ∨ (x=5 ∧ y=3) by clear * - hx hy hx' hy' hne h; omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t0 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t1 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t2 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t3 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t4 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t5 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t6 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t7 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t8 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t9 u w A J bad hg (by omega) hw (.inl (by omega))
    · exact t10 u w A J bad hg (by omega) hw (.inl (by omega))
  by_cases h4 : u = 4
  · subst u
    obtain rfl : x = 2 := by omega
    by_cases extra : 4 ∈ A
    · obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem extra
      rcases (show y=2 ∨ y=3 ∨ y=4 ∨ y=5 by omega) with rfl|rfl|rfl|rfl
      · exact t18 4 w B J bad hg (by decide) hw (.inl (by omega))
      · exact t19 4 w B J bad hg (by decide) hw (.inl (by omega))
      · exact t20 4 w B J bad hg (by decide) hw (.inl (by omega))
      exact t21 4 w B J bad hg (by decide) hw (.inl (by omega))
    have hc : ∀ a ∈ A, a ≤ 3 := by
      intro a ha
      have := hb _ ha
      have he : a ≠ 4 := by rintro rfl; contradiction
      omega
    obtain ⟨B,rfl,hd⟩ := pop3 (by omega) hc
    rw [Multiset.cons_swap 4 3] at bad
    by_cases hy5 : y=5
    · subst y
      exact t25 4 w B J bad hg (by decide) hw (.inl (by omega))
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨C,rfl,he⟩ := pop3 (by omega) hd
    rw [Multiset.cons_swap 4 3] at bad
    rcases (show y=2 ∨ y=3 ∨ y=4 by omega) with rfl|rfl|rfl
    · exact t22 4 w C J bad hg (by decide) hw (.inl (by omega))
    · exact t23 4 w C J bad hg (by decide) hw (.inl (by omega))
    exact t24 4 w C J bad hg (by decide) hw (.inl (by omega))
  obtain rfl : u = 3 := by omega
  by_cases sp : x=2 ∧ y=5 ∨ x=3 ∧ y=4
  · have hall : ∀ a ∈ 3 ::ₘ A, a ≤ 3 := by simpa using hb
    exact special Q g hg data any3 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 bad hw hall sp
  obtain ⟨B,rfl,hc⟩ := pop3 (by omega) hb
  rcases (show x=2 ∨ x=3 by omega) with rfl|rfl
  · simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    obtain ⟨C,rfl,hd⟩ := pop3 (by omega) hc
    rcases (show y=2 ∨ y=3 ∨ y=4 by omega) with rfl|rfl|rfl
    · exact t22 3 w C J bad hg (by decide) hw (.inl (by omega))
    · exact t23 3 w C J bad hg (by decide) hw (.inl (by omega))
    exact t24 3 w C J bad hg (by decide) hw (.inl (by omega))
  rcases (show y=2 ∨ y=5 by omega) with rfl|rfl
  · exact t26 3 w B J bad hg (by decide) hw (.inl (by omega))
  exact t27 3 w B J bad hg (by decide) hw (.inl (by omega))

include hg flip data dd row any3 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 in
theorem obstruct : ∀ x y I J, ¬ Q x y I J := by
  intro x y I J bad
  obtain ⟨hx,hy,_,_,_,_,_,hb⟩ := data _ _ _ _ bad
  by_cases h : 4 ≤ x ∧ 4 ≤ y
  · obtain ⟨rfl,rfl,_⟩ := dd _ _ _ _ bad h.1 h.2
    rcases hb with h|h|⟨a,ha,h⟩|⟨b,hb,h⟩
    · omega
    · omega
    · obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
      exact shorter Q g hg data dd any3 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 (flip _ _ _ _ bad) (by decide) (by decide) h
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hb
    exact shorter Q g hg data dd any3 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 bad (by decide) (by decide) h
  by_cases hl : 6 ≤ y
  · exact longer Q g hg data row t13 t14 t15 t16 t17 bad (by omega) hl
  by_cases hr : 6 ≤ x
  · exact longer Q g hg data row t13 t14 t15 t16 t17 (flip _ _ _ _ bad) (by omega) hr
  rcases hb with h|h|⟨a,ha,h⟩|⟨b,hb,h⟩
  · omega
  · omega
  · obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
    exact shorter Q g hg data dd any3 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 (flip _ _ _ _ bad) (by omega) (by omega) h
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hb
  exact shorter Q g hg data dd any3 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 bad (by omega) (by omega) h

end

section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)
variable {V F U G : Type}
include hO in
theorem odd_push (L : List ((Bool → V) × (Bool → F))) (h : O L)
    (M : List ((Bool → U) × (Bool → G))) (l : V → U) (r : F → G) :
    O (L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M) := by
  classical
  obtain ⟨b,hb,he,ho⟩ := (hO _).mp h
  let R := L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M
  let f : Fin L.length → Fin R.length := fun i => ⟨i.val,by simp [R]; omega⟩
  let j := fun x : Fin L.length × Bool × Bool => (f x.1,x.2)
  have hj : Function.Injective j := by
    rintro ⟨i,a⟩ ⟨k,c⟩ eq
    simp only [j,Prod.mk.injEq] at eq
    exact Prod.ext (Fin.ext (congrArg (@Fin.val R.length) eq.1)) eq.2
  let B := Function.extend j (j ∘ b) id
  have Bj (x) : B (j x) = j (b x) := hj.extend_apply _ _ _
  have Bn (x) (h : x ∉ Set.range j) : B x = x := by
    simp [B,show ¬ ∃ a, j a = x from h]
  apply (hO R).mpr
  refine ⟨B,?_,?_,?_⟩
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj,Bj,hb a]
    rw [Bn x k,Bn x k]
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj]
      have get (i : Fin L.length) : R.get (f i) = (l ∘ (L.get i).1,r ∘ (L.get i).2) := by
        simp only [R,List.get_eq_getElem,f]
        rw [List.getElem_append_left (by simp),List.getElem_map]
      simp only [j,get,Function.comp_apply]
      exact congrArg (Prod.map l r) (he a)
    rw [Bn x k]
  · rintro ⟨s,h₁,h₂,h₃⟩
    refine ho ⟨s ∘ j,fun i => h₁ (f i),fun i => h₂ (f i),?_⟩
    intro a ha
    have H := h₃ (j a) (by rw [Bj]; exact hj.ne ha)
    rwa [Bj] at H

include hO in
theorem odd_swap (L : List ((Bool → V) × (Bool → F))) (h : O L) :
    O (L.map Prod.swap) := by
  obtain ⟨b,hb,he,ho⟩ := (hO _).mp h
  let R := L.map Prod.swap
  let f : Fin L.length ≃ Fin R.length := finCongr (by simp [R])
  let j := Equiv.prodCongr f (Equiv.prodComm Bool Bool)
  apply (hO R).mpr
  refine ⟨j ∘ b ∘ j.symm,?_,?_,?_⟩
  · intro x
    simp [hb _]
  · intro x
    obtain ⟨a,rfl⟩ := j.surjective x
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    have get (i : Fin L.length) : R.get (f i) = (L.get i).swap := by
      simp [R,List.get_eq_getElem,f,finCongr]
    simp only [j,Equiv.prodCongr_apply,Prod.map,Equiv.prodComm_apply,get,Prod.fst_swap,Prod.snd_swap]
    exact congrArg Prod.swap (he a)
  · rintro ⟨s,h₁,h₂,h₃⟩
    refine ho ⟨s ∘ j,fun i a c => h₂ (f i) c a,fun i a c => h₁ (f i) c a,?_⟩
    intro a ha
    have H := h₃ (j a) (by simp [ha])
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using H

include hP hW hO in
theorem flipP (x y I J) (h : P x y I J) : P y x J I := by
  obtain ⟨A,B,fa,fb,ia,ib,L,C,i,j,hd,ht,hi,hj,hc,hw,ho⟩ := (hP _ _ _ _).mp h
  apply (hP _ _ _ _).mpr
  refine ⟨B,A,fb,fa,ib,ia,L.map Prod.swap,fun y x => C x y,j,i,?_,?_,?_,?_,hc,?_,odd_swap O hO L ho⟩
  · simpa [Function.comp_def] using ht
  · simpa [Function.comp_def] using hd
  · simpa [Function.comp_def] using hj
  · simpa [Function.comp_def] using hi
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp hw
  apply (hW _ _).mpr
  refine ⟨fun a b => ?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def,Nat.mul_comm] using ev b a
  · intro p hp c d
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact cv q hq d c
  · intro z hz
    exact rf (fun a b => z b a) fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro z hz
    exact rv (fun a b => z b a) fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro z hz a b c d
    exact gl (fun a b => z b a) (fun p hp i j => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩) j i) b a d c


variable [DecidableEq V] [DecidableEq F] [DecidableEq U] [DecidableEq G]

include hw in
theorem wpush (l : V → U) (hl : Function.Injective l) (a : Bool → V) i :
    wt (l ∘ a) (l i) = wt a i := by simp [hw,hl.eq_iff]

include hw in
omit [DecidableEq V] in
theorem wmiss (l : V → U) (i : U) (hi : i ∉ Set.range l) (a : Bool → V) :
    wt (l ∘ a) i = 0 := by
  have h : ∀ z, l z ≠ i := fun z e => hi ⟨z,e⟩
  simp [hw,h]

include hw hW in
theorem sendWeb (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop)
    (old : W L C) (l : V → U) (r : F → G) (hl : Function.Injective l) (hr : Function.Injective r) :
    W (L.map fun p => (l ∘ p.1, r ∘ p.2)) (fun i j => ∃ a b, C a b ∧ i = l a ∧ j = r b) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [List.map_map,Function.comp_def]
    by_cases hi : i ∈ Set.range l
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : j ∈ Set.range r
      · obtain ⟨b,rfl⟩ := hj
        simpa only [hw,hl.eq_iff,hr.eq_iff] using ev a b
      have hz : ∀ a, r a ≠ j := fun a e => hj ⟨a,e⟩
      simp [hw,hz]
    have hz : ∀ a, l a ≠ i := fun a e => hi ⟨a,e⟩
    simp [hw,hz]
  · intro p hp a b
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,_,cv q hq a b,rfl,rfl⟩
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,h,rfl⟩
    obtain rfl := hl h
    exact rv (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,h⟩
    obtain rfl := hr h
    exact rf (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,rfl⟩
    exact gl (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ _ H K

include hW in
theorem unionWeb (L M : List ((Bool → V) × (Bool → F))) (C D : V → F → Prop)
    (a : V) (b : F) (old : W L C) (new : W M D) (hc : C a b) (hd : D a b)
    (meet : ∀ i j u v, C i j → D u v → (i = u → i = a) ∧ (j = v → j = b)) :
    W (L ++ M) (fun i j => C i j ∨ D i j) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  obtain ⟨ee,ce,re,fe,ge⟩ := (hW _ _).mp new
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    rw [List.map_append,List.sum_append]
    exact (ev i j).add (ee i j)
  · intro p hp i j
    exact (List.mem_append.mp hp).imp (fun h => cv _ h i j) (fun h => ce _ h i j)
  · intro z hz i j k
    specialize rv z (fun p h => hz p (List.mem_append_left _ h))
    specialize re z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rv _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).1 rfl
      exact (rv _ _ _ h hc).trans (re _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).1 rfl
      exact (re _ _ _ h hd).trans (rv _ _ _ hc l)
    exact re _ _ _ h l
  · intro z hz j i k
    specialize rf z (fun p h => hz p (List.mem_append_left _ h))
    specialize fe z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rf _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).2 rfl
      exact (rf _ _ _ h hc).trans (fe _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).2 rfl
      exact (fe _ _ _ h hd).trans (rf _ _ _ hc l)
    exact fe _ _ _ h l
  · intro z hz i j k l
    specialize gl z (fun p h => hz p (List.mem_append_left _ h))
    specialize ge z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (p|p)
    · exact gl _ _ _ _ h p
    · exact (gl _ _ _ _ h hc).trans (ge _ _ _ _ hd p)
    · exact (ge _ _ _ _ h hd).trans (gl _ _ _ _ hc p)
    exact ge _ _ _ _ h p


omit [DecidableEq V] [DecidableEq U] in
theorem sumBag [Fintype V] [Fintype U] (d : V ⊕ U → ℕ) :
    univ.val.map d = univ.val.map (d ∘ Sum.inl) + univ.val.map (d ∘ Sum.inr) := by
  rw [← univ_disjSum_univ]
  change Multiset.map d (univ.val.map Sum.inl + univ.val.map Sum.inr) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]

theorem leftBag [Fintype V] (d e : V → ℕ) (i : V) (I : Multiset ℕ)
    (hh : univ.val.map d = d i ::ₘ I) (he : ∀ a, a ≠ i → e a = d a) :
    univ.val.map e = e i ::ₘ I := by
  have h : (univ : Finset V).val = i ::ₘ (univ.erase i).val := by
    rw [← Finset.cons_val (notMem_erase i univ)]
    congr 1
    ext a
    simp
  rw [h, Multiset.map_cons] at hh ⊢
  rw [← (Multiset.cons_inj_right _).mp hh]
  congr 1
  exact Multiset.map_congr rfl fun a ha => he a (mem_erase.mp ha).1

omit [DecidableEq V] [DecidableEq U] in
theorem put_inj (i : V) :
    Function.Injective (fun a : Option U => a.elim (Sum.inl i) (@Sum.inr V U)) := by
  rintro (_|a) (_|b) <;> simp

omit [DecidableEq V] [DecidableEq U] in
theorem put_meet (i a : V) (v : Option U)
    (h : Sum.inl a = v.elim (Sum.inl i) (@Sum.inr V U)) : a = i := by
  cases v <;> simp_all

include hw in
theorem sum_load {R S : Type} (L : List R) (M : List S) (i : V)
    (l : R → Bool → V) (r : S → Bool → Option U) (d : V ⊕ U → ℕ)
    (hd : ∀ j, d j =
      (L.map fun p => wt (fun c => Sum.inl (l p c)) j).sum +
      (M.map fun p => wt (fun c => (r p c).elim (Sum.inl i) Sum.inr) j).sum) :
    (∀ a, d (.inl a) = (L.map fun p => wt (l p) a).sum +
      if i = a then (M.map fun p => wt (r p) none).sum else 0) ∧
    (∀ b, d (.inr b) = (M.map fun p => wt (r p) (some b)).sum) := by
  have f (a : V) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inl a ↔ u = none ∧ i = a := by
    cases u <;> simp
  have h (b : U) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inr b ↔ u = some b := by
    cases u <;> simp
  constructor
  · intro a
    by_cases e : i = a
    · subst a; simp [hd,hw,f]
    simp [hd,hw,f,e]
  · intro b
    simp [hd,hw,h]

omit [DecidableEq U] in
theorem combineDeg [Fintype V] [Fintype U] (d : V → ℕ) (i : V)
    (e : Option U → ℕ) (i' : Option U) (f : V ⊕ U → ℕ)
    (x : ℕ) (I A : Multiset ℕ) (dx : d i = x) (h : univ.val.map d = x ::ₘ I)
    (ha : univ.val.map (e ∘ some) = A)
    (hf : (∀ a, f (.inl a) = d a + if i = a then e none else 0) ∧
      (∀ b, f (.inr b) = e (some b))) :
    univ.val.map f = (x + e none) ::ₘ (I+A) ∧
    f (i'.elim (Sum.inl i) Sum.inr) = if i'.isSome then e i' else x + e none := by
  subst x
  rw [sumBag, leftBag d _ i I h (by intro a hn; simp [hf.1,Ne.symm hn])]
  have eq : f ∘ Sum.inr = e ∘ some := funext hf.2
  rw [eq,ha,Multiset.cons_add]
  cases i' <;> simp [hf.1,hf.2]


include hw hW hO hP hT in
theorem glue {a b x y u w : ℕ} {A B I J : Multiset ℕ} (t : T a b x y A B) (p : P u w I J) :
    P (if x=0 then u+a else x) (if y=0 then w+b else y)
      (if x=0 then I else A + ((u+a) ::ₘ I)) (if y=0 then J else B + ((w+b) ::ₘ J)) := by
  obtain ⟨n,m,M,D,i',j',ha,hb,hA,hB,hx,hy,hd,hd',hm⟩ := (hT _ _ _ _ _ _).mp t
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,i,j,hi,hj,hu,hw',hc,hl,ho⟩ := (hP _ _ _ _).mp p
  change (M.map fun z => wt z.1 none).sum = a at ha
  change (M.map fun z => wt z.2 none).sum = b at hb
  let l : Option (Fin n) → X ⊕ Fin n := fun v => v.elim (Sum.inl i) Sum.inr
  let r : Option (Fin m) → Y ⊕ Fin m := fun v => v.elim (Sum.inl j) Sum.inr
  let L' := L.map (fun p => ((@Sum.inl X (Fin n)) ∘ p.1,(@Sum.inl Y (Fin m)) ∘ p.2))
  let M' := M.map (fun p => (l ∘ p.1,r ∘ p.2))
  let C' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, C v w ∧ a = Sum.inl v ∧ b = Sum.inl w
  let D' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, D v w ∧ a = l v ∧ b = r w
  have hl' : W L' C' := sendWeb @wt @hw @W @hW L C hl _ _ Sum.inl_injective Sum.inl_injective
  have hm' : W M' D' := sendWeb @wt @hw @W @hW M D hm _ _ (put_inj i) (put_inj j)
  have hg := unionWeb @wt @W @hW L' M' C' D' (.inl i) (.inl j) hl' hm'
    ⟨i,j,hc,rfl,rfl⟩ ⟨none,none,hd,rfl,rfl⟩ (by
      rintro _ _ _ _ ⟨c,d,_,rfl,rfl⟩ ⟨e,f,_,rfl,rfl⟩
      exact ⟨fun h => congrArg Sum.inl (put_meet _ _ _ h),fun h => congrArg Sum.inl (put_meet _ _ _ h)⟩)
  let d := fun v => ((L' ++ M').map fun z => wt z.1 v).sum
  let f := fun v => ((L' ++ M').map fun z => wt z.2 v).sum
  have dx := sum_load @wt @hw L M i Prod.fst Prod.fst d (U := Fin n) (by
    intro k; simp only [d,L',M',l,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  have dy := sum_load @wt @hw L M j Prod.snd Prod.snd f (U := Fin m) (by
    intro k; simp only [f,L',M',r,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  obtain ⟨h₁,h₂⟩ := combineDeg _ i (fun v => (M.map fun z => wt z.1 v).sum) i' d u I _ hu hi hA dx
  obtain ⟨h₃,h₄⟩ := combineDeg _ j (fun v => (M.map fun z => wt z.2 v).sum) j' f w J _ hw' hj hB dy
  apply (hP _ _ _ _).mpr
  refine ⟨X ⊕ Fin n,Y ⊕ Fin m,inferInstance,inferInstance,inferInstance,inferInstance,L' ++ M',
    fun a b => C' a b ∨ D' a b,l i',r j',?_,?_,?_,?_,.inr ⟨i',j',hd',rfl,rfl⟩,hg,
    odd_push O hO L ho M' Sum.inl Sum.inl⟩
  · change univ.val.map d = _
    rw [h₁,ha]
    by_cases h : x = 0
    · simp [h]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change univ.val.map f = _
    rw [h₃,hb]
    by_cases h : y = 0
    · simp [h]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change d (l i') = _
    unfold l
    rw [h₂]
    split at hx
    · rename_i e
      rw [if_pos e,if_neg hx.2]
      exact hx.1
    · rename_i e
      rw [if_neg e,if_pos hx]
      exact congrArg (u + ·) ha
  · change f (r j') = _
    unfold r
    rw [h₄]
    split at hy
    · rename_i e
      rw [if_pos e,if_neg hy.2]
      exact hy.1
    · rename_i e
      rw [if_neg e,if_pos hy]
      exact congrArg (w + ·) hb


include hw hW hP in
theorem remark {w : ℕ} {I J : Multiset ℕ} (hc : ∀ i ∈ I, i = 3)
    (h : P 3 w I (4 ::ₘ J)) : P 3 4 I (w ::ₘ J) := by
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,i,j,hi,hj,hu,hw',hv,hl,ho⟩ := (hP _ _ _ _).mp h
  let d := fun v => (L.map fun r => wt r.1 v).sum
  let t := fun v => (L.map fun r => wt r.2 v).sum
  have hg : ∀ a, d a = 3 := by
    intro a
    have hm : d a ∈ univ.val.map d := Multiset.mem_map.mpr ⟨a,by simp,rfl⟩
    rw [hi] at hm
    exact (Multiset.mem_cons.mp hm).elim id (hc _)
  have ht : 4 ∈ univ.val.map t := by rw [hj]; simp
  obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp ht
  have he : ∃ a, C a b := by
    by_contra! hh
    have zero : t b = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      have hz (c) : p.2 c ≠ b := by
        intro e
        exact hh _ (e ▸ ((hW _ _).mp hl).2.1 p hp false c)
      simp [hw,hz]
    omega
  obtain ⟨a,ha⟩ := he
  rw [Multiset.cons_swap w 4] at hj
  exact (hP _ _ _ _).mpr ⟨X,Y,fx,fy,ix,iy,L,C,a,b,hi,hj,hg a,hb,ha,hl,ho⟩

theorem tree {X K : Type} [BEq K] [LawfulBEq K] (k : X → K) (adj : X → X → Bool)
    (S : List X) (z : X → Bool) (hz : ∀ p q, adj p q → k p = k q → z p = z q)
    (check : (S.foldr (fun p (v : Bool × List X) =>
      (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2))
        (true,[])).1 = true) :
    ∀ p ∈ S, ∀ q ∈ S, k p = k q → z p = z q := by
  let step := fun p (v : Bool × List X) =>
    (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2)
  have tail (A : List X) : (A.foldr step (true,[])).2 = A := by
    induction A with
    | nil => rfl
    | cons a A ih => exact congrArg (a :: ·) ih
  change (S.foldr step (true,[])).1 = true at check
  induction S with
  | nil => simp
  | cons a A ih =>
    rw [List.foldr_cons] at check
    change ((A.foldr step (true,[])).1 && ((A.foldr step (true,[])).2.all (fun q => k a != k q) ||
      (A.foldr step (true,[])).2.any (fun q => k a == k q && adj a q))) = true at check
    simp only [tail,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      bne_iff_ne,beq_iff_eq] at check
    specialize ih check.1
    have top (q) (hq : q ∈ A) (e : k a = k q) : z a = z q := by
      obtain ⟨b,hb,eb,ha⟩ := check.2.resolve_left (fun h => h q hq e)
      exact (hz a b ha eb).trans (ih b hb q hq (eb.symm.trans e))
    intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact top _ hq' e
    · exact (top _ hp' e.symm).symm
    exact ih _ hp' _ hq' e

include hw hW hT in
theorem cert (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (L : List ((Bool → (Option (Fin n))) × (Bool → (Option (Fin m))))) (i : (Option (Fin n))) (j : (Option (Fin m)))
    (C S R : List ((Option (Fin n)) × (Option (Fin m))))
    (check :
    let d := fun u => (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0)) * ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : T a b x y A B := by
  dsimp only at check
  obtain ⟨ha,hb,hd,ht,hx,hy,hc,hij,he,hcov,htree,h₁,h₂,h₃⟩ := check
  apply (hT _ _ _ _ _ _).mpr
  refine ⟨n,m,L,fun u v => (u,v) ∈ C,i,j,?_,?_,?_,?_,?_,?_,hc,hij,?_⟩
  · simpa only [hw] using ha
  · simpa only [hw] using hb
  · simpa only [hw] using hd
  · simpa only [hw] using ht
  · simpa only [hw] using hx
  · simpa only [hw] using hy
  apply (hW _ _).mpr
  refine ⟨fun u v => Nat.even_iff.mpr (by simpa only [hw] using he u v),hcov,?_,?_,?_⟩
  · intro z hz i j l hp hq
    refine tree Prod.fst _ S (fun p => z p.1 p.2) ?_ h₁ (i,j) ((htree _ hp).1) (i,l) ((htree _ hq).1) rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    subst e
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hf with rfl|rfl <;>
      first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
  · intro z hz j i l hp hq
    refine tree Prod.snd _ R (fun p => z p.1 p.2) ?_ h₂ (i,j) ((htree _ hp).2) (l,j) ((htree _ hq).2) rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    subst f
    rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;>
      first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
  · intro z hz i j k l hp hq
    refine tree (fun _ => ()) _ C (fun p => z p.1 p.2) ?_ h₃ (i,j) hp (k,l) hq rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    trans z (r.1 false) (r.2 false)
    · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
        first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true
    symm
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
      first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sampleD : T 2 2 0 0 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 0 0
    [((fun _ => none),(fun _ => none))]
    none none
    [(none,none)]
    [(none,none)]
    [(none,none)]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sampleA : T 1 2 1 0 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 0
    [((fun k => if k then none else (some 0)),(fun _ => none))]
    (some 0) none
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sampleB : T 2 4 2 0 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 0
    [((fun k => if k then none else (some 0)),(fun _ => none)),((fun k => if k then none else (some 0)),(fun _ => none))]
    (some 0) none
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sampleC : T 1 4 3 0 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 0
    [((fun k => if k then none else (some 0)),(fun _ => none)),((fun _ => (some 0)),(fun _ => none))]
    (some 0) none
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    [(none,none),((some 0),none)]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample0 : T 4 4 2 2 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun _ => none),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample1 : T 4 3 2 3 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun _ => none),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample2 : T 4 2 2 4 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun _ => none),(fun _ => (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample3 : T 4 1 2 5 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun _ => none),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample4 : T 3 4 3 2 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample5 : T 3 2 3 4 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample6 : T 3 1 3 5 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun _ => none),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample7 : T 2 4 4 2 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun _ => none)),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample8 : T 2 3 4 3 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample9 : T 1 4 5 2 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun k => if k then none else (some 0))),((fun _ => (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample10 : T 1 3 5 3 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun _ => (some 0))),((fun _ => (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample11 : T 3 3 5 5 (0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 1 1
    [((fun _ => (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 0),none),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample12 : T 1 7 5 5 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun _ => (some 0)),(fun _ => (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun _ => none)),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample13 : T 2 4 2 6 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),(none,(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample14 : T 2 3 2 7 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun _ => (some 0))),((fun k => if k then (some 2) else (some 0)),(fun _ => (some 0))),((fun k => if k then (some 2) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),(none,(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample15 : T 3 1 2 7 (3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun _ => (some 0))),((fun k => if k then (some 1) else (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 1)),(fun _ => (some 0))),((fun _ => none),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample16 : T 3 3 2 7 (5 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun _ => (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),((some 1),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample17 : T 3 3 3 7 (4 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun _ => (some 0)),(fun _ => (some 0))),((fun k => if k then none else (some 0)),(fun _ => (some 0))),((fun _ => (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),((some 1),none),((some 1),(some 0)),(none,(some 0)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 1),(some 0)),(none,(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample18 : T 2 6 2 2 (4 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun _ => none)),((fun k => if k then none else (some 1)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample19 : T 2 5 2 3 (4 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun _ => (some 1)),(fun _ => none)),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample20 : T 2 4 2 4 (4 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample21 : T 2 3 2 5 (4 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun _ => (some 1)),(fun _ => (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample22 : T 2 8 2 2 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then none else (some 2)),(fun _ => none)),((fun k => if k then none else (some 2)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 2),none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample23 : T 2 7 2 3 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun _ => none)),((fun k => if k then none else (some 2)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample24 : T 2 6 2 4 (3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),(none,(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample25 : T 3 3 2 5 (3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun _ => (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample26 : T 2 6 3 2 (3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun _ => none)),((fun k => if k then none else (some 1)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample27 : T 2 3 3 5 (3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 2 1
    [((fun k => if k then (some 1) else (some 0)),(fun _ => (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 1),none),((some 0),none),(none,(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample28 : T 2 11 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then (some 3) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 3)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 3)),(fun _ => none)),((fun k => if k then none else (some 4)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 4),none),((some 4),(some 0)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 4),none),((some 4),(some 0)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 4),none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 4),(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample29 : T 2 10 3 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 4 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun _ => none)),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun _ => none)),((fun k => if k then none else (some 3)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample30 : T 2 9 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun _ => none)),((fun k => if k then (some 4) else (some 2)),(fun _ => (some 0))),((fun k => if k then none else (some 3)),(fun _ => none)),((fun k => if k then none else (some 3)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 4),(some 0)),((some 3),none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 4),(some 0)),((some 3),none),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 4),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample31 : T 2 7 2 5 (3 ::ₘ 3 ::ₘ 2 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 4 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then (some 3) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 3)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),(none,(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample32 : T 2 8 3 4 (3 ::ₘ 3 ::ₘ 1 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 4 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun _ => none)),((fun k => if k then (some 3) else (some 1)),(fun _ => (some 0))),((fun k => if k then none else (some 2)),(fun _ => none)),((fun k => if k then none else (some 2)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 3),(some 0)),((some 2),none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 3),(some 0)),((some 2),none),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),((some 3),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample33 : T 2 6 3 4 (3 ::ₘ 2 ::ₘ 0) (0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 3 1
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 1) else (some 0)),(fun _ => none)),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 2),none),((some 1),none),((some 0),none),(none,(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample34 : T 2 10 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (1 ::ₘ 0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 2
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then (some 3) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 3)),(fun _ => none)),((fun k => if k then none else (some 3)),(fun k => if k then none else (some 0))),((fun _ => (some 4)),(fun k => if k then (some 1) else none))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 4),(some 1)),((some 4),none),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 4),(some 1)),((some 4),none),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [((some 4),(some 1)),(none,none),((some 4),none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),(none,(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample35 : T 2 9 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (2 ::ₘ 0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 2
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun k => if k then (some 1) else none)),((fun k => if k then (some 4) else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 2)),(fun _ => none)),((fun k => if k then (some 4) else (some 3)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 4)),(fun _ => none))]
    (some 0) (some 0)
    [(none,none),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,none),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [((some 3),(some 1)),((some 1),(some 1)),(none,none),((some 4),none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 4),(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample36 : T 2 8 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 2
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 1)),(fun _ => none)),((fun k => if k then (some 3) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 3)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then none else (some 3)),(fun k => if k then (some 1) else none)),((fun k => if k then none else (some 4)),(fun k => if k then (some 1) else none))]
    (some 0) (some 0)
    [(none,(some 1)),(none,none),((some 4),(some 1)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,(some 1)),(none,none),((some 4),(some 1)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),none),((some 2),(some 0)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,(some 1)),((some 4),(some 1)),((some 3),(some 1)),(none,none),((some 4),none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 4),(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample37 : T 2 7 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 2
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun k => if k then (some 1) else none)),((fun k => if k then (some 4) else (some 1)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 2)),(fun k => if k then (some 1) else none)),((fun k => if k then none else (some 2)),(fun k => if k then none else (some 0))),((fun k => if k then (some 4) else (some 3)),(fun _ => none)),((fun k => if k then none else (some 4)),(fun k => if k then none else (some 0)))]
    (some 0) (some 0)
    [(none,none),(none,(some 0)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 2),(some 1)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),(some 1)),((some 0),(some 0))]
    [(none,none),(none,(some 0)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 2),(some 1)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),(some 1)),((some 0),(some 0))]
    [((some 3),(some 1)),((some 2),(some 1)),((some 1),(some 1)),((some 0),(some 1)),(none,none),((some 4),none),((some 2),none),((some 3),none),((some 1),none),(none,(some 0)),((some 4),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sample38 : T 2 6 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact cert @wt @hw @W @hW T @hT _ _ _ _ _ _ 5 2
    [((fun k => if k then (some 1) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 2) else (some 0)),(fun k => if k then none else (some 0))),((fun k => if k then (some 3) else (some 1)),(fun k => if k then (some 1) else none)),((fun k => if k then (some 4) else (some 1)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then (some 3) else (some 2)),(fun k => if k then (some 1) else (some 0))),((fun k => if k then none else (some 2)),(fun k => if k then (some 1) else none)),((fun k => if k then (some 4) else (some 3)),(fun k => if k then none else (some 0))),((fun k => if k then none else (some 4)),(fun k => if k then (some 1) else none))]
    (some 0) (some 0)
    [(none,(some 1)),(none,none),((some 4),(some 1)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),(some 1)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,(some 1)),(none,none),((some 4),(some 1)),((some 4),none),((some 4),(some 0)),((some 3),(some 1)),((some 3),none),((some 3),(some 0)),((some 2),(some 1)),((some 2),none),((some 2),(some 0)),((some 1),(some 1)),((some 1),none),((some 1),(some 0)),((some 0),none),((some 0),(some 0))]
    [(none,(some 1)),((some 4),(some 1)),((some 2),(some 1)),((some 3),(some 1)),((some 1),(some 1)),(none,none),((some 4),none),((some 3),none),((some 2),none),((some 1),none),((some 0),none),((some 4),(some 0)),((some 3),(some 0)),((some 2),(some 0)),((some 1),(some 0)),((some 0),(some 0))]
    (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)


section
variable (g : ℕ) (hg : 0 < g)
  (ih : ∀ g' : ℕ, g' < g → ∀ x y (I J : Multiset ℕ),
    2 ≤ x → 2 ≤ y → (g' = 0 ∨ x ≠ 3 ∨ y ≠ 3) → 0 ∉ I → 0 ∉ J →
    x + I.sum = 2*(I.card + J.card + 2 + g') → y + J.sum = x + I.sum → P x y I J)
  (Q : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hq : ∀ x y I J, Q x y I J ↔ 2 ≤ x ∧ 2 ≤ y ∧ (x ≠ 3 ∨ y ≠ 3) ∧ 0 ∉ I ∧ 0 ∉ J ∧
    x + I.sum = 2*(I.card + J.card + 2 + g) ∧ y + J.sum = x + I.sum ∧ ¬ P x y I J)


include hw hW hO hP hT ih in
theorem invoke (k x y : ℕ) (I J : Multiset ℕ) (hk : k < g)
    (hx : 0 < x) (hy : 2 ≤ y) (hc : k=0 ∨ x≠3 ∨ y≠3)
    (leaf : x=1 → 6 ≤ y ∨ 4 ≤ y ∧ ∀ z ∈ I, z ≤ 3)
    (hi : 0 ∉ I) (hj : 0 ∉ J) (hs : x + I.sum = 2*(I.card+J.card+2+k))
    (ht : y + J.sum = x + I.sum) : P x y I J := by
  by_cases h : x=1
  swap
  · exact ih k hk x y I J (by omega) hy hc hi hj hs ht
  subst x
  obtain ⟨D,u,rfl,hu,_⟩ := maxPick I (by omega)
  specialize leaf rfl
  have h' : 6 ≤ y ∨ (4 ≤ y ∧ u = 3) :=
    leaf.imp_right fun hh => ⟨hh.1,by have := hh.2 u (by simp); omega⟩
  simp only [Multiset.sum_cons,Multiset.mem_cons,Multiset.card_cons] at hs ht hi
  have p := ih k hk (u-1) (y-2) D J (by omega) (by omega) (by omega) (by tauto) hj (by omega) (by omega)
  have z := glue @wt @hw @W @hW @O @hO P hP T hT
    (sampleA @wt @hw @W @hW T hT) p
  simpa [Nat.sub_add_cancel (show 1 ≤ u by omega),Nat.sub_add_cancel hy] using z

include hw hW hO hP hT ih hq in
theorem block {a b x y h : ℕ} {A B : Multiset ℕ} (t : T a b x y A B)
    (hp : 0 < h) (hx : 0 < x) (hy : 0 < y)
    (check : x + A.sum + a = 2*(A.card+B.card+2+h) ∧ y + B.sum + b = x + A.sum + a ∧ b ≤ 11)
    (u w : ℕ) (D F : Multiset ℕ) (bad : Q x y (A + (u ::ₘ D)) (B + (w ::ₘ F)))
    (hh : h ≤ g) (hu : a < u) (hw' : 16 ≤ w)
    (leftover : b+6 ≤ w ∨ (u=3 ∧ ∀ z ∈ D, z ≤ 3)) : False := by
  obtain ⟨_,_,_,hi,hj,hs,ht,no⟩ := (hq _ _ _ _).mp bad
  simp only [Multiset.sum_add,Multiset.sum_cons,Multiset.card_add,Multiset.card_cons,
    Multiset.mem_add,Multiset.mem_cons] at hi hj hs ht
  have p := invoke @wt @hw @W @hW @O @hO P hP T hT g ih (g-h) (u-a) (w-b) D F
    (by omega) (by omega) (by omega) (by omega) (by
      intro
      rcases leftover with l|l
      · exact .inl (by omega)
      exact .inr ⟨by omega,l.2⟩) (by tauto) (by tauto) (by omega) (by omega)
  apply no
  simpa only [if_neg hx.ne',if_neg hy.ne',Nat.sub_add_cancel hu.le,
    Nat.sub_add_cancel (show b ≤ w by omega)] using
    (glue @wt @hw @W @hW @O @hO P hP T hT t p)

include hw hW hO hP hT hg ih hq in
theorem noRow (x y u : ℕ) (I J : Multiset ℕ) (bad : Q x y (u ::ₘ I) J)
    (hx : x=2 ∨ x=3) (hy : 6 ≤ y) (hu : 3 ≤ u) :
    (x = 2 ∧ u = 3 ∧ (y ≤ 7 ∨ ∃ z ∈ I, 4 ≤ z)) ∨ (x + u = 7 ∧ y = 7 ∧ 2 ≤ g) := by
  obtain ⟨_,_,_,hi,hj,hs,ht,no⟩ := (hq _ _ _ _).mp bad
  simp only [Multiset.sum_cons,Multiset.mem_cons,Multiset.card_cons] at hs ht hi
  by_contra hn
  apply no
  have p := invoke @wt @hw @W @hW @O @hO P hP T hT g ih (g-1) (u-(4-x)) (y-4) I J
    (by omega) (by omega) (by omega) (by omega) (by
      intro h
      right
      refine ⟨by omega,?_⟩
      intro z hz
      by_contra! hh
      exact hn (.inl ⟨by omega,by omega,.inr ⟨_,hz,hh⟩⟩)) (by tauto) hj (by omega) (by omega)
  have t : T (4-x) 4 x 0 0 0 := by
    rcases hx with rfl|rfl
    · exact sampleB @wt @hw @W @hW T hT
    exact sampleC @wt @hw @W @hW T hT
  simpa [show x≠0 by omega,Nat.sub_add_cancel (show 4-x ≤ u by omega),
    Nat.sub_add_cancel (show 4 ≤ y by omega)] using (glue @wt @hw @W @hW @O @hO P hP T hT t p)

include hw hW hO hP hT hg ih hq in
theorem finishStep
    (bounded : ∀ x y I J, Q x y I J → x ≤ 15 → y ≤ 15 →
      (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → False) :
    ∀ x y I J, ¬ Q x y I J := by
  apply obstruct Q g hg
  · intro x y I J h
    obtain ⟨hx,hy,he,hi,hj,hs,ht,no⟩ := (hq _ _ _ _).mp h
    exact (hq _ _ _ _).mpr ⟨hy,hx,he.symm,hj,hi,by omega,by omega,
      fun p => no (flipP @wt @W @hW @O @hO P hP _ _ _ _ p)⟩
  · intro x y I J h
    obtain ⟨hx,hy,he,hi,hj,hs,ht,_⟩ := (hq _ _ _ _).mp h
    refine ⟨hx,hy,he,hi,hj,hs,ht,?_⟩
    by_contra! hh
    exact bounded _ _ _ _ h (by omega) (by omega)
      (fun i hi => by have := hh.2.2.1 i hi; omega) (fun j hj => by have := hh.2.2.2 j hj; omega)
  · intro x y I J h hx hy
    obtain ⟨_,_,_,hi,hj,hs,ht,no⟩ := (hq _ _ _ _).mp h
    by_contra hn
    have p := ih (g-1) (by omega) (x-2) (y-2) I J (by omega) (by omega) (by omega)
      hi hj (by omega) (by omega)
    apply no
    simpa [Nat.sub_add_cancel (show 2 ≤ x by omega), Nat.sub_add_cancel (show 2 ≤ y by omega)]
      using (glue @wt @hw @W @hW @O @hO P hP T hT (sampleD @wt @hw @W @hW T hT) p)
  · exact noRow @wt @hw @W @hW @O @hO P hP T hT g hg ih Q hq
  · intro I J w h hc hw'
    obtain ⟨hx,hy,_,hi,hj,hs,ht,no⟩ := (hq _ _ _ _).mp h
    have hu := maxPick I (by omega)
    obtain ⟨A,u,rfl,hu,_⟩ := hu
    have bad : Q 3 w (u ::ₘ A) (4 ::ₘ J) := by
      apply (hq _ _ _ _).mpr
      simp only [Multiset.mem_cons,Multiset.sum_cons,Multiset.card_cons] at hi hj hs ht ⊢
      refine ⟨hx,by omega,by omega,hi,by tauto,by omega,by omega,?_⟩
      exact fun p => no (remark @wt @hw @W @hW @O P hP hc p)
    have := noRow @wt @hw @W @hW @O @hO P hP T hT g hg ih Q hq _ _ _ _ _ bad (.inr rfl) (by omega) hu
    omega
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample0 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample1 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample2 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample3 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample4 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample5 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample6 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample7 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample8 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample9 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample10 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample11 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample12 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample13 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample14 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample15 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample16 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample17 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample18 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample19 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample20 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample21 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample22 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample23 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample24 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample25 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample26 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample27 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample28 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 2)
        (sample29 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample30 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample31 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample32 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample33 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample34 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample35 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample36 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample37 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa only [Multiset.cons_add, Multiset.zero_add] using
      (block @wt @hw @W @hW @O @hO P hP T hT g ih Q hq (h := 1)
        (sample38 @wt @hw @W @hW T hT) (by decide) (by decide) (by decide) (by decide +kernel))

end
include hw hW hO hP hT in
theorem complete
    (flat : ∀ x y (I J : Multiset ℕ), 2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J)
    (bound : ∀ g : ℕ, 0 < g → ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → (x ≠ 3 ∨ y ≠ 3) → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card + J.card + 2 + g) → y + J.sum = x + I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → P x y I J) :
    ∀ g : ℕ, ∀ x y (I J : Multiset ℕ),
    2 ≤ x → 2 ≤ y → (g = 0 ∨ x ≠ 3 ∨ y ≠ 3) → 0 ∉ I → 0 ∉ J →
    x + I.sum = 2*(I.card + J.card + 2 + g) → y + J.sum = x + I.sum → P x y I J := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro x y I J hx hy he hi hj hs ht
    by_cases hg : g = 0
    · exact flat x y I J hx hy hi hj (by omega) ht
    let Q := fun x y (I J : Multiset ℕ) => 2 ≤ x ∧ 2 ≤ y ∧ (x ≠ 3 ∨ y ≠ 3) ∧ 0 ∉ I ∧ 0 ∉ J ∧
      x + I.sum = 2*(I.card + J.card + 2 + g) ∧ y + J.sum = x + I.sum ∧ ¬ P x y I J
    have bnd : ∀ x y I J, Q x y I J → x ≤ 15 → y ≤ 15 →
        (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → False := by
      rintro a b A B ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,no⟩ ha hb hc hd
      exact no (bound g (by omega) a b A B h₁ h₂ h₃ h₄ h₅ h₆ h₇ ha hb hc hd)
    by_contra no
    exact finishStep @wt @hw @W @hW @O @hO P hP T hT g (by omega) ih Q
      (fun _ _ _ _ => Iff.rfl) bnd x y I J ⟨hx,hy,he.resolve_left hg,hi,hj,hs,ht,no⟩

end
theorem eqBag {X Y : Type} [Fintype X] [Fintype Y] (d : X → ℕ) (t : Y → ℕ)
    (h : univ.val.map d = univ.val.map t) : ∃ l : X ≃ Y, ∀ i, d i = t (l i) := by
  classical
  have hh (k) : Fintype.card {i // d i = k} = Fintype.card {i // t i = k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hc := congrArg (Multiset.count k) h
    rw [Multiset.count_map,Multiset.count_map] at hc
    simp only [eq_comm (a := k)] at hc
    exact hc
  let E := fun k => Fintype.equivOfCardEq (hh k)
  exact ⟨Equiv.ofFiberEquiv E, fun i => (E (d i) ⟨i,rfl⟩).property.symm⟩

theorem select {n e : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (sd : ∑ i, d i = 2 * e) :
    ∃ (x : ℕ) (I : Multiset ℕ), univ.val.map d = x ::ₘ I ∧ 0 ∉ I ∧
      I.card + 1 = n ∧ x + I.sum = 2*e ∧ (x ≤ 2 → e ≤ n) ∧ (x ≤ 4 → e ≤ 2*n) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ d ⟨⟨0,hn⟩,mem_univ _⟩
  let I := (univ.erase i).val.map d
  have h : univ.val.map d = d i ::ₘ I := by
    have hi' : univ.val = i ::ₘ (univ.erase i).val := by
      rw [Finset.erase_val,Multiset.cons_erase (mem_val.mpr hi)]
    rw [hi',Multiset.map_cons]
  refine ⟨d i,I,h,?_,?_,?_,?_,?_⟩
  · intro h'
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h'
    exact (hd j).ne' hj
  · simpa using (congrArg Multiset.card h).symm
  · have hs := congrArg Multiset.sum h
    rw [Multiset.sum_cons] at hs
    exact hs.symm.trans sd
  · intro ha
    have h' := Finset.sum_le_sum (s := univ) (fun j hj => (hmax j hj).trans ha)
    simp [sd] at h'
    omega
  · intro ha
    have h' := Finset.sum_le_sum (s := univ) (fun j hj => (hmax j hj).trans ha)
    simp [sd] at h'
    omega

def H1 : Prop :=
  ∀ x y (I J : Multiset ℕ), 2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a

def H2 : Prop :=
  ∀ g : ℕ, 0 < g → ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → (x ≠ 3 ∨ y ≠ 3) → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card + J.card + 2 + g) → y + J.sum = x + I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) →
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R4.H2 := by
  intro h₁ h₂ e n m hn hm _ d t hd ht sd st h _ _
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  have hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0) := by intros; rfl
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  have hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l) := by intros; rfl
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  have hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by intros; rfl
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  have hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L := by intros; rfl
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  have hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C := by intros; rfl
  obtain ⟨x,I,hi,hnI,ci,si,xi,xi'⟩ := select hn d hd sd
  obtain ⟨y,J,hj,hnJ,cj,sj,yj,yj'⟩ := select hm t ht st
  have hx : 2 ≤ x := by omega
  have hy : 2 ≤ y := by omega
  have he : e-n-m = 0 ∨ x ≠ 3 ∨ y ≠ 3 := by omega
  have p := complete @wt @hw @W @hW @O @hO P hP T hT h₁ h₂
    (e-n-m) x y I J hx hy he hnI hnJ (by omega) (by omega)
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,a,b,dx,ty,_,_,_,hl,ho⟩ := (hP _ _ _ _).mp p
  obtain ⟨l,dl⟩ := eqBag _ _ (dx.trans hi.symm)
  obtain ⟨r,tr⟩ := eqBag _ _ (ty.trans hj.symm)
  have web := sendWeb @wt @hw @W @hW L C hl l r l.injective r.injective
  obtain ⟨ev,cv,rv,rf,gl⟩ := (@hW (Fin n) (Fin m) _ _ (L.map fun p => (l ∘ p.1,r ∘ p.2)) (fun i j => ∃ a b, C a b ∧ i = l a ∧ j = r b)).mp web
  refine ⟨_,_,?_,?_,ev,cv,rv,rf,gl,?_⟩
  · intro i
    obtain ⟨v,rfl⟩ := l.surjective i
    simpa only [List.map_map,Function.comp_def,hw,l.injective.eq_iff] using dl v
  · intro j
    obtain ⟨v,rfl⟩ := r.surjective j
    simpa only [List.map_map,Function.comp_def,hw,r.injective.eq_iff] using tr v
  · intro _ _ _
    have h := odd_push @O @hO L ho [] l r
    rw [List.append_nil] at h
    exact h

end OMA.R_arxiv_2008_00573_R4_H2_R1
