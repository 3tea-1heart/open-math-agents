import OMAReductions.R_opg_partitioning_edge_connectivity_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OPGBlockH1

open OMA.S_opg_partitioning_edge_connectivity Finset Relation

private lemma two_cyclic_conn {k : ℕ} [NeZero k] (r : Fin k) :
    let q : Fin k × Fin k → Sym2 (Bool × Fin k) := fun z => s((false, z.1), (true, z.2))
    let A : Set (Fin k × Fin k) := { z | z.2 = z.1 + r ∨ z.2 = z.1 + r + 1 }
    EdgeConn 1 q A := by
  intro q A F hF x y
  have hF_empty : ∀ e : Fin k × Fin k, e ∉ F := by
    intro e he
    have := Finset.card_pos.mpr ⟨e, he⟩
    omega
  let adj : Bool × Fin k → Bool × Fin k → Prop :=
    fun u v => ∃ e ∈ A, e ∉ F ∧ q e = s(u, v)
  have hadj_symm : ∀ {u v}, adj u v → adj v u := by
    rintro u v ⟨e, heA, heF, heq⟩
    exact ⟨e, heA, heF, heq.trans Sym2.eq_swap⟩
  have hstep1 : ∀ i : Fin k, adj (false, i) (true, i + r) := fun i =>
    ⟨(i, i + r), Or.inl rfl, hF_empty _, rfl⟩
  have hstep2 : ∀ i : Fin k, adj (false, i) (true, i + r + 1) := fun i =>
    ⟨(i, i + r + 1), Or.inr rfl, hF_empty _, rfl⟩
  have hinc : ∀ i : Fin k, ReflTransGen adj (false, i) (false, i + 1) := by
    intro i
    have h1 : adj (false, i) (true, i + r + 1) := hstep2 i
    have h2 : adj (true, i + r + 1) (false, i + 1) := by
      have heq : (i + 1) + r = i + r + 1 := add_right_comm i 1 r
      rw [← heq]
      exact hadj_symm (hstep1 (i + 1))
    exact ReflTransGen.tail (ReflTransGen.single h1) h2
  have hreach_nat : ∀ n : ℕ, ReflTransGen adj (false, (0 : Fin k)) (false, Fin.ofNat k n) := by
    intro n
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih =>
      have hsucc : Fin.ofNat k (n + 1) = Fin.ofNat k n + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.add_mod]
      rw [hsucc]
      exact ih.trans (hinc (Fin.ofNat k n))
  have hreach_false : ∀ i : Fin k, ReflTransGen adj (false, (0 : Fin k)) (false, i) := by
    intro i
    have hi : Fin.ofNat k i.val = i := Fin.ext (by simp)
    rw [← hi]
    exact hreach_nat i.val
  have hreach_all : ∀ v : Bool × Fin k, ReflTransGen adj (false, (0 : Fin k)) v := by
    rintro ⟨fl, i⟩
    cases fl with
    | false => exact hreach_false i
    | true =>
      have h1 := hreach_false (i - r)
      have h2 : adj (false, i - r) (true, i) := by
        simpa [sub_add_cancel] using hstep1 (i - r)
      exact h1.tail h2
  have hsymm : ∀ {u v}, ReflTransGen adj u v → ReflTransGen adj v u := by
    intro u v h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hstep ih => exact (ReflTransGen.single (hadj_symm hstep)).trans ih
  exact (hsymm (hreach_all x)).trans (hreach_all y)

private lemma bad_pairs_le_left {k : ℕ} [NeZero k] (X Y : Finset (Fin k)) :
    ((X ×ˢ Y).filter (fun e : Fin k × Fin k => e.2 = e.1 ∨ e.2 = e.1 + 1)).card ≤ 2 * X.card := by
  classical
  let f0 : Fin k → Fin k × Fin k := fun i => (i, i)
  let f1 : Fin k → Fin k × Fin k := fun i => (i, i + 1)
  have hsub : (X ×ˢ Y).filter (fun e : Fin k × Fin k => e.2 = e.1 ∨ e.2 = e.1 + 1) ⊆
      X.image f0 ∪ X.image f1 := by
    rintro ⟨i, j⟩ h
    simp only [mem_filter, mem_product, mem_union, mem_image, f0, f1] at h ⊢
    rcases h.2 with hje | hje
    · exact Or.inl ⟨i, h.1.1, by simp [hje]⟩
    · exact Or.inr ⟨i, h.1.1, by simp [hje]⟩
  calc ((X ×ˢ Y).filter _).card
      ≤ (X.image f0 ∪ X.image f1).card := card_le_card hsub
    _ ≤ (X.image f0).card + (X.image f1).card := card_union_le _ _
    _ ≤ X.card + X.card := add_le_add card_image_le card_image_le
    _ = 2 * X.card := by omega

private lemma bad_pairs_le_right {k : ℕ} [NeZero k] (X Y : Finset (Fin k)) :
    ((X ×ˢ Y).filter (fun e : Fin k × Fin k => e.2 = e.1 ∨ e.2 = e.1 + 1)).card ≤ 2 * Y.card := by
  classical
  let g0 : Fin k → Fin k × Fin k := fun j => (j, j)
  let g1 : Fin k → Fin k × Fin k := fun j => (j - 1, j)
  have hsub : (X ×ˢ Y).filter (fun e : Fin k × Fin k => e.2 = e.1 ∨ e.2 = e.1 + 1) ⊆
      Y.image g0 ∪ Y.image g1 := by
    rintro ⟨i, j⟩ h
    simp only [mem_filter, mem_product, mem_union, mem_image, g0, g1] at h ⊢
    rcases h.2 with hje | hje
    · exact Or.inl ⟨j, h.1.2, by simp [hje]⟩
    · exact Or.inr ⟨j, h.1.2, by simp [hje]⟩
  calc ((X ×ˢ Y).filter _).card
      ≤ (Y.image g0 ∪ Y.image g1).card := card_le_card hsub
    _ ≤ (Y.image g0).card + (Y.image g1).card := card_union_le _ _
    _ ≤ Y.card + Y.card := add_le_add card_image_le card_image_le
    _ = 2 * Y.card := by omega

private lemma good_pairs_bounds {k : ℕ} [NeZero k] (X Y : Finset (Fin k)) :
    let G := (X ×ˢ Y).filter (fun e : Fin k × Fin k => ¬(e.2 = e.1 ∨ e.2 = e.1 + 1))
    X.card * Y.card ≤ G.card + 2 * X.card ∧ X.card * Y.card ≤ G.card + 2 * Y.card := by
  classical
  intro G
  have hsum : G.card + ((X ×ˢ Y).filter (fun e : Fin k × Fin k => e.2 = e.1 ∨ e.2 = e.1 + 1)).card =
      X.card * Y.card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not, card_product]
  have hL := bad_pairs_le_left X Y
  have hR := bad_pairs_le_right X Y
  omega

private lemma cut_arith {b x1 y1 x2 y2 c1 c2 : ℕ}
    (hb : 2 ≤ b)
    (hx : x1 + x2 = b + 3) (hy : y1 + y2 = b + 3)
    (hne : 0 < x1 + y2) (hproper : x1 + y2 < 2 * (b + 3))
    (h1L : x1 * y1 ≤ c1 + 2 * x1) (h1R : x1 * y1 ≤ c1 + 2 * y1)
    (h2L : x2 * y2 ≤ c2 + 2 * x2) (h2R : x2 * y2 ≤ c2 + 2 * y2) :
    b ≤ c1 + c2 := by
  by_cases hx1 : x1 ≤ 1
  · by_cases hy2 : y2 = 0
    · nlinarith
    · nlinarith
  · by_cases hx2 : x2 ≤ 1
    · by_cases hy1 : y1 = 0
      · nlinarith
      · nlinarith
    · by_cases hy1 : y1 ≤ 1
      · nlinarith
      · by_cases hy2 : y2 ≤ 1
        · nlinarith
        · nlinarith

theorem h1_proof :
    ∀ b : ℕ, 1 ≤ b →
      let k := 1 + b + 2
      let q : Fin k × Fin k → Sym2 (Bool × Fin k) := fun z => s((false, z.1), (true, z.2))
      ∃ J : Set _, EdgeConn 1 q J ∧ EdgeConn b q Jᶜ := by
  classical
  intro b hb
  let k := 1 + b + 2
  let q : Fin k × Fin k → Sym2 (Bool × Fin k) := fun z => s((false, z.1), (true, z.2))
  let J : Set (Fin k × Fin k) := { z | z.2 = z.1 ∨ z.2 = z.1 + 1 }
  refine ⟨J, ?_, ?_⟩
  · have hJ : J = { z : Fin k × Fin k | z.2 = z.1 + (0 : Fin k) ∨ z.2 = z.1 + (0 : Fin k) + 1 } := by
      ext ⟨i, j⟩; simp [J]
    rw [hJ]
    exact two_cyclic_conn (0 : Fin k)
  · by_cases hb1 : b = 1
    · subst hb1
      have hJc : Jᶜ = { z : Fin k × Fin k | z.2 = z.1 + (2 : Fin k) ∨ z.2 = z.1 + (2 : Fin k) + 1 } := by
        ext ⟨i, j⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, J]
        have : ∀ (a c : Fin 4), ¬(c = a ∨ c = a + 1) ↔ c = a + 2 ∨ c = a + 2 + 1 := by decide
        exact this i j
      rw [hJc]
      exact two_cyclic_conn (2 : Fin k)
    · have hb2 : 2 ≤ b := by omega
      intro F hF x y
      let adj : Bool × Fin k → Bool × Fin k → Prop :=
        fun u v => ∃ e ∈ Jᶜ, e ∉ F ∧ q e = s(u, v)
      have hadj_symm : ∀ {u v}, adj u v → adj v u := by
        rintro u v ⟨e, heJ, heF, heq⟩
        exact ⟨e, heJ, heF, heq.trans Sym2.eq_swap⟩
      by_contra hno
      let S : Finset (Bool × Fin k) := univ.filter (fun v => ReflTransGen adj x v)
      have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, ReflTransGen.refl⟩
      have hyS : y ∉ S := fun hy => hno (mem_filter.mp hy).2
      let A : Finset (Fin k) := univ.filter (fun i => (false, i) ∈ S)
      let B : Finset (Fin k) := univ.filter (fun j => (true, j) ∈ S)
      let C1 := (A ×ˢ Bᶜ).filter (fun e : Fin k × Fin k => ¬(e.2 = e.1 ∨ e.2 = e.1 + 1))
      let C2 := (Aᶜ ×ˢ B).filter (fun e : Fin k × Fin k => ¬(e.2 = e.1 ∨ e.2 = e.1 + 1))
      have hdisj : Disjoint C1 C2 := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [C1, C2, mem_filter, mem_product, mem_compl] at h1 h2
        exact h2.1.1 h1.1.1
      have hsubF : C1 ∪ C2 ⊆ F := by
        intro e he
        by_contra heF
        simp only [mem_union, C1, C2, mem_filter, mem_product, mem_compl] at he
        rcases he with ⟨⟨hiA, hjB⟩, hneJ⟩ | ⟨⟨hiA, hjB⟩, hneJ⟩
        · have hiS : ReflTransGen adj x (false, e.1) := (mem_filter.mp (mem_filter.mp hiA).2).2
          have hstep : adj (false, e.1) (true, e.2) := ⟨e, hneJ, heF, rfl⟩
          have hjS : (true, e.2) ∈ S := mem_filter.mpr ⟨mem_univ _, hiS.tail hstep⟩
          exact hjB (mem_filter.mpr ⟨mem_univ _, hjS⟩)
        · have hjS : ReflTransGen adj x (true, e.2) := (mem_filter.mp (mem_filter.mp hjB).2).2
          have hstep : adj (true, e.2) (false, e.1) := hadj_symm ⟨e, hneJ, heF, rfl⟩
          have hiS : (false, e.1) ∈ S := mem_filter.mpr ⟨mem_univ _, hjS.tail hstep⟩
          exact hiA (mem_filter.mpr ⟨mem_univ _, hiS⟩)
      have hcard_le : C1.card + C2.card ≤ F.card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card hsubF
      have hAx : A.card + Aᶜ.card = b + 3 := by
        rw [card_add_card_compl, Fintype.card_fin]; dsimp [k]; omega
      have hBy : Bᶜ.card + B.card = b + 3 := by
        rw [add_comm, card_add_card_compl, Fintype.card_fin]; dsimp [k]; omega
      have hne : 0 < A.card + B.card := by
        rcases x with ⟨fl, i⟩
        cases fl with
        | false =>
          have : i ∈ A := mem_filter.mpr ⟨mem_univ _, hxS⟩
          have := Finset.card_pos.mpr ⟨i, this⟩
          omega
        | true =>
          have : i ∈ B := mem_filter.mpr ⟨mem_univ _, hxS⟩
          have := Finset.card_pos.mpr ⟨i, this⟩
          omega
      have hproper : A.card + B.card < 2 * (b + 3) := by
        rcases y with ⟨fl, i⟩
        cases fl with
        | false =>
          have hi : i ∈ Aᶜ := mem_compl.mpr (fun h => hyS (mem_filter.mp h).2)
          have := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        | true =>
          have hi : i ∈ Bᶜ := mem_compl.mpr (fun h => hyS (mem_filter.mp h).2)
          have := Finset.card_pos.mpr ⟨i, hi⟩
          omega
      have hb1' := good_pairs_bounds A Bᶜ
      change A.card * Bᶜ.card ≤ C1.card + 2 * A.card ∧ A.card * Bᶜ.card ≤ C1.card + 2 * Bᶜ.card at hb1'
      have hb2' := good_pairs_bounds Aᶜ B
      change Aᶜ.card * B.card ≤ C2.card + 2 * Aᶜ.card ∧ Aᶜ.card * B.card ≤ C2.card + 2 * B.card at hb2'
      have hge := cut_arith hb2 hAx hBy hne hproper hb1'.1 hb1'.2 hb2'.1 hb2'.2
      omega

end OPGBlockH1

theorem OMA.solution : OMA.R_opg_partitioning_edge_connectivity_R2_H1_R1.H1 := OPGBlockH1.h1_proof
