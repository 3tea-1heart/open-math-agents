import OMAReductions.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1

-- Step opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1
-- Credit: @benfavre
-- Proof via a biased two-term Erdos-Szekeres potential function Phi(s, t) anchored at (n, n):
--   Phi(s, t) = R * ((1 - p)^(-s) * p^(n - t) + p^(n - s) * (1 - p)^(-t)),
-- satisfying Phi(s, t) = Phi(s - 1, t) + Phi(s, t - 1) exactly, Phi(s, n) >= R, Phi(n, t) >= R,
-- and Phi(m, m) = 2 * R * (1 - p)^(-m) * p^(-(m - n)).

open OMA.S_opg_diagonal_ramsey_numbers

namespace BiasedRamseyProof

private def HasRamsey {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  (⊤ : SimpleGraph (Fin s)).IsContained G ∨ (⊤ : SimpleGraph (Fin t)).IsContained Gᶜ

private lemma top_isContained_zero {V : Type*} (G : SimpleGraph V) :
    (⊤ : SimpleGraph (Fin 0)).IsContained G :=
  ⟨{ toHom := { toFun := Fin.elim0, map_rel' := fun {a} => a.elim0 }
     injective' := fun a => a.elim0 }⟩

private lemma top_isContained_mono {V : Type*} {G : SimpleGraph V} {a b : ℕ} (hab : a ≤ b)
    (h : (⊤ : SimpleGraph (Fin b)).IsContained G) :
    (⊤ : SimpleGraph (Fin a)).IsContained G :=
  ((SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained).trans h

private lemma hasRamsey_mono {V : Type*} {G : SimpleGraph V} {s₁ s₂ t₁ t₂ : ℕ}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (h : HasRamsey G s₂ t₂) : HasRamsey G s₁ t₁ :=
  h.imp (top_isContained_mono hs) (top_isContained_mono ht)

private lemma hasRamsey_of_comap {V W : Type*} {G : SimpleGraph V} (f : W → V)
    (hf : Function.Injective f) {s t : ℕ} (h : HasRamsey (G.comap f) s t) :
    HasRamsey G s t := by
  rcases h with h1 | h1
  · left
    obtain ⟨e⟩ := h1
    refine ⟨{ toHom := { toFun := fun i => f (e i)
                         map_rel' := fun {i j} hij => e.toHom.map_rel hij }
              injective' := hf.comp e.injective }⟩
  · right
    obtain ⟨e⟩ := h1
    refine ⟨{ toHom := { toFun := fun i => f (e i)
                         map_rel' := fun {i j} hij => by
                           have h2 := e.toHom.map_rel hij
                           simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj] at h2 ⊢
                           exact ⟨fun hEq => h2.1 (hf hEq), h2.2⟩ }
              injective' := hf.comp e.injective }⟩

private lemma extend_clique {V : Type*} {G : SimpleGraph V} (v : V) {s : ℕ}
    (h : (⊤ : SimpleGraph (Fin s)).IsContained (G.comap (Subtype.val : {w : V // G.Adj v w} → V))) :
    (⊤ : SimpleGraph (Fin (s + 1))).IsContained G := by
  obtain ⟨e⟩ := h
  let g : Fin (s + 1) → V := Fin.lastCases v (fun i => (e i).val)
  have hadj : ∀ i j : Fin (s + 1), i ≠ j → G.Adj (g i) (g j) := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _; simpa [g] using (e j').property
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; simpa [g] using (e i').property.symm
      · intro hij
        have hne : i' ≠ j' := fun hEq => hij (by simp [hEq])
        have hrel := e.toHom.map_rel (show (⊤ : SimpleGraph (Fin s)).Adj i' j' from hne)
        simpa [g, SimpleGraph.comap_adj] using hrel
  refine ⟨{ toHom := { toFun := g, map_rel' := fun {i j} hij => hadj i j hij }
            injective' := fun i j hij => by
              by_contra hne
              have := hadj i j hne
              change g i = g j at hij
              rw [hij] at this
              exact G.loopless.irrefl _ this }⟩

private lemma extend_indep {V : Type*} {G : SimpleGraph V} (v : V) {t : ℕ}
    (h : (⊤ : SimpleGraph (Fin t)).IsContained
      ((G.comap (Subtype.val : {w : V // w ≠ v ∧ ¬ G.Adj v w} → V))ᶜ)) :
    (⊤ : SimpleGraph (Fin (t + 1))).IsContained Gᶜ := by
  obtain ⟨e⟩ := h
  let g : Fin (t + 1) → V := Fin.lastCases v (fun i => (e i).val)
  have hadj : ∀ i j : Fin (t + 1), i ≠ j → Gᶜ.Adj (g i) (g j) := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, SimpleGraph.compl_adj]
        exact ⟨(e j').property.1.symm, (e j').property.2⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, SimpleGraph.compl_adj]
        exact ⟨(e i').property.1, fun h1 => (e i').property.2 h1.symm⟩
      · intro hij
        have hne : i' ≠ j' := fun hEq => hij (by simp [hEq])
        have hrel := e.toHom.map_rel (show (⊤ : SimpleGraph (Fin t)).Adj i' j' from hne)
        simp only [g, Fin.lastCases_castSucc, SimpleGraph.compl_adj, SimpleGraph.comap_adj] at hrel ⊢
        exact ⟨fun hEq => hrel.1 (Subtype.ext hEq), hrel.2⟩
  refine ⟨{ toHom := { toFun := g, map_rel' := fun {i j} hij => hadj i j hij }
            injective' := fun i j hij => by
              by_contra hne
              have := hadj i j hne
              change g i = g j at hij
              rw [hij] at this
              exact Gᶜ.loopless.irrefl _ this }⟩

private lemma card_neighbors_add_nonneighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card {w : V // G.Adj v w} + Fintype.card {w : V // w ≠ v ∧ ¬ G.Adj v w} + 1 =
      Fintype.card V := by
  classical
  have h1 : Fintype.card {w : V // G.Adj v w} = (Finset.univ.filter (fun w => G.Adj v w)).card :=
    Fintype.card_subtype _
  have h2 : Fintype.card {w : V // w ≠ v ∧ ¬ G.Adj v w} =
      (Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)).card :=
    Fintype.card_subtype _
  rw [h1, h2]
  have hdisj1 : Disjoint (Finset.univ.filter (fun w => G.Adj v w))
      (Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) := by
    rw [Finset.disjoint_filter]
    intro w _ ha hb
    exact hb.2 ha
  have hv1 : v ∉ Finset.univ.filter (fun w => G.Adj v w) := by
    simp
  have hv2 : v ∉ Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) := by
    simp
  have hunion : insert v (Finset.univ.filter (fun w => G.Adj v w) ∪
      Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) = Finset.univ := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hw : w = v
    · exact Or.inl hw
    · by_cases ha : G.Adj v w
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ⟨hw, ha⟩)
  have hvnot : v ∉ Finset.univ.filter (fun w => G.Adj v w) ∪
      Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) := by
    simp [hv1, hv2]
  have hc := congrArg Finset.card hunion
  rw [Finset.card_insert_of_notMem hvnot, Finset.card_union_of_disjoint hdisj1,
    Finset.card_univ] at hc
  omega

private lemma erdos_szekeres_pow :
    ∀ k : ℕ, ∀ s t : ℕ, s + t = k →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        2 ^ (s + t) ≤ Fintype.card V → HasRamsey G s t := by
  intro k
  induction k with
  | zero =>
    intro s t hst V _ G _
    have hs : s = 0 := by omega
    subst hs
    exact Or.inl (top_isContained_zero G)
  | succ k ih =>
    intro s t hst V _ G hcard
    classical
    rcases s with _ | s
    · exact Or.inl (top_isContained_zero G)
    rcases t with _ | t
    · exact Or.inr (top_isContained_zero Gᶜ)
    have hVpos : 0 < Fintype.card V := by
      have hpow : 1 ≤ 2 ^ (s + 1 + (t + 1)) := Nat.one_le_pow _ _ (by decide)
      omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
    have hsplit := card_neighbors_add_nonneighbors G v
    have hpow2 : 2 ^ (s + 1 + (t + 1)) = 2 ^ (s + (t + 1)) + 2 ^ (s + 1 + t) := by
      have e1 : s + 1 + (t + 1) = (s + t + 1) + 1 := by omega
      have e2 : s + (t + 1) = s + t + 1 := by omega
      have e3 : s + 1 + t = s + t + 1 := by omega
      rw [e1, e2, e3, pow_succ]
      ring
    by_cases h1 : 2 ^ (s + (t + 1)) ≤ Fintype.card {w : V // G.Adj v w}
    · rcases ih s (t + 1) (by omega) (G.comap (Subtype.val : {w : V // G.Adj v w} → V)) h1 with
        hc | hi
      · exact Or.inl (extend_clique v hc)
      · exact hasRamsey_of_comap Subtype.val Subtype.val_injective (Or.inr hi)
    · have h2 : 2 ^ (s + 1 + t) ≤ Fintype.card {w : V // w ≠ v ∧ ¬ G.Adj v w} := by omega
      rcases ih (s + 1) t (by omega)
          (G.comap (Subtype.val : {w : V // w ≠ v ∧ ¬ G.Adj v w} → V)) h2 with hc | hi
      · exact hasRamsey_of_comap Subtype.val Subtype.val_injective (Or.inl hc)
      · exact Or.inr (extend_indep v hi)

private lemma ramseySet_nonempty (k : ℕ) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}.Nonempty := by
  refine ⟨2 ^ (k + k), fun C => ?_⟩
  exact erdos_szekeres_pow (k + k) k k rfl C (by simp)

private lemma diagonalRamsey_spec (k : ℕ) (C : SimpleGraph (Fin (diagonalRamsey k))) :
    HasRamsey C k k :=
  Nat.sInf_mem (ramseySet_nonempty k) C

private lemma diagonalRamsey_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ diagonalRamsey k := by
  by_contra h
  have hz : diagonalRamsey k = 0 := by omega
  have hspec := diagonalRamsey_spec k (⊥ : SimpleGraph (Fin (diagonalRamsey k)))
  rw [hz] at hspec
  rcases hspec with h1 | h1
  · obtain ⟨e⟩ := h1
    exact Fin.elim0 (e ⟨0, hk⟩)
  · obtain ⟨e⟩ := h1
    exact Fin.elim0 (e ⟨0, hk⟩)

private lemma hasRamsey_of_card_ge {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : diagonalRamsey n ≤ Fintype.card V) : HasRamsey G n n := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (diagonalRamsey n) → V := fun i => e (Fin.castLE hcard i)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective hcard)
  exact hasRamsey_of_comap f hf (diagonalRamsey_spec n (G.comap f))

private noncomputable def phi (R : ℝ) (n : ℕ) (p : ℝ) (s t : ℕ) : ℝ :=
  R * ((1 - p) ^ (-(s : ℤ)) * p ^ ((n : ℤ) - t) + p ^ ((n : ℤ) - s) * (1 - p) ^ (-(t : ℤ)))

private lemma zpow_ge_one_of_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {z : ℤ} (hz : z ≤ 0) :
    (1 : ℝ) ≤ x ^ z := by
  have hk : ∃ k : ℕ, z = -(k : ℤ) := ⟨(-z).toNat, by omega⟩
  obtain ⟨k, rfl⟩ := hk
  rw [zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hx0 k)]
  exact pow_le_one₀ hx0.le hx1

private lemma phi_recurrence (R : ℝ) (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s t : ℕ) :
    phi R n p (s + 1) (t + 1) = phi R n p s (t + 1) + phi R n p (s + 1) t := by
  have h1p : (1 - p) ≠ 0 := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  unfold phi
  have e1 : -((s + 1 : ℕ) : ℤ) + 1 = -(s : ℤ) := by push_cast; ring
  have e2 : (n : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = (n : ℤ) - (t : ℤ) := by push_cast; ring
  have e3 : (n : ℤ) - ((s + 1 : ℕ) : ℤ) + 1 = (n : ℤ) - (s : ℤ) := by push_cast; ring
  have e4 : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by push_cast; ring
  have a1 : (1 - p) ^ (-(s : ℤ)) = (1 - p) ^ (-((s + 1 : ℕ) : ℤ)) * (1 - p) := by
    rw [← zpow_add_one₀ h1p, e1]
  have a2 : p ^ ((n : ℤ) - (t : ℤ)) = p ^ ((n : ℤ) - ((t + 1 : ℕ) : ℤ)) * p := by
    rw [← zpow_add_one₀ hpne, e2]
  have a3 : p ^ ((n : ℤ) - (s : ℤ)) = p ^ ((n : ℤ) - ((s + 1 : ℕ) : ℤ)) * p := by
    rw [← zpow_add_one₀ hpne, e3]
  have a4 : (1 - p) ^ (-(t : ℤ)) = (1 - p) ^ (-((t + 1 : ℕ) : ℤ)) * (1 - p) := by
    rw [← zpow_add_one₀ h1p, e4]
  rw [a1, a2, a3, a4]
  ring

private lemma phi_ge_R_of_eq {R : ℝ} (hR : 0 ≤ R) {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s t : ℕ} (h : s = n ∨ t = n) : R ≤ phi R n p s t := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  unfold phi
  have hterm1 : 0 ≤ (1 - p) ^ (-(s : ℤ)) * p ^ ((n : ℤ) - t) := by positivity
  have hterm2 : 0 ≤ p ^ ((n : ℤ) - s) * (1 - p) ^ (-(t : ℤ)) := by positivity
  rcases h with hsn | htn
  · have hge : (1 : ℝ) ≤ p ^ ((n : ℤ) - s) * (1 - p) ^ (-(t : ℤ)) := by
      rw [hsn, sub_self, zpow_zero, one_mul]
      exact zpow_ge_one_of_nonpos h1p0 h1p1 (by omega)
    nlinarith
  · have hge : (1 : ℝ) ≤ (1 - p) ^ (-(s : ℤ)) * p ^ ((n : ℤ) - t) := by
      rw [htn, sub_self, zpow_zero, mul_one]
      exact zpow_ge_one_of_nonpos h1p0 h1p1 (by omega)
    nlinarith

private lemma phi_ge_one_of_ge {R : ℝ} (hR : 1 ≤ R) {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s t : ℕ} (h : n ≤ s ∨ n ≤ t) : 1 ≤ phi R n p s t := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  unfold phi
  have hterm1 : 0 ≤ (1 - p) ^ (-(s : ℤ)) * p ^ ((n : ℤ) - t) := by positivity
  have hterm2 : 0 ≤ p ^ ((n : ℤ) - s) * (1 - p) ^ (-(t : ℤ)) := by positivity
  rcases h with hs | ht
  · have h1 : (1 : ℝ) ≤ p ^ ((n : ℤ) - s) := zpow_ge_one_of_nonpos hp0 hp1.le (by omega)
    have h2 : (1 : ℝ) ≤ (1 - p) ^ (-(t : ℤ)) := zpow_ge_one_of_nonpos h1p0 h1p1 (by omega)
    nlinarith
  · have h1 : (1 : ℝ) ≤ (1 - p) ^ (-(s : ℤ)) := zpow_ge_one_of_nonpos h1p0 h1p1 (by omega)
    have h2 : (1 : ℝ) ≤ p ^ ((n : ℤ) - t) := zpow_ge_one_of_nonpos hp0 hp1.le (by omega)
    nlinarith

private lemma biased_ramsey (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ k : ℕ, ∀ s t : ℕ, s + t = k → (n ≤ s ∨ n ≤ t) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        phi (diagonalRamsey n : ℝ) n p s t - 1 < (Fintype.card V : ℝ) →
        HasRamsey G s t := by
  have hR1 : (1 : ℝ) ≤ (diagonalRamsey n : ℝ) := by
    exact_mod_cast diagonalRamsey_pos hn
  intro k
  induction k with
  | zero =>
    intro s t hst _ V _ G _
    have hs : s = 0 := by omega
    subst hs
    exact Or.inl (top_isContained_zero G)
  | succ k ih =>
    intro s t hst hinv V _ G hcard
    classical
    rcases s with _ | s
    · exact Or.inl (top_isContained_zero G)
    rcases t with _ | t
    · exact Or.inr (top_isContained_zero Gᶜ)
    by_cases hbase : s + 1 ≤ n ∧ t + 1 ≤ n
    · have heq : s + 1 = n ∨ t + 1 = n := by omega
      have hphiR : (diagonalRamsey n : ℝ) ≤ phi (diagonalRamsey n : ℝ) n p (s + 1) (t + 1) :=
        phi_ge_R_of_eq (by linarith) hp0 hp1 heq
      have hcard_gt : (diagonalRamsey n : ℝ) - 1 < (Fintype.card V : ℝ) := by linarith
      have hcard_nat : diagonalRamsey n ≤ Fintype.card V := by
        by_contra hlt
        have hle : Fintype.card V + 1 ≤ diagonalRamsey n := by omega
        have hle' : (Fintype.card V : ℝ) + 1 ≤ (diagonalRamsey n : ℝ) := by exact_mod_cast hle
        linarith
      exact hasRamsey_mono hbase.1 hbase.2 (hasRamsey_of_card_ge G hcard_nat)
    · have hgt : n < s + 1 ∨ n < t + 1 := by omega
      have hphi1 : (1 : ℝ) ≤ phi (diagonalRamsey n : ℝ) n p (s + 1) (t + 1) :=
        phi_ge_one_of_ge hR1 hp0 hp1 hinv
      have hVpos : 0 < Fintype.card V := by
        have hposR : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
        exact_mod_cast hposR
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
      have hsplit : (Fintype.card {w : V // G.Adj v w} : ℝ) +
          (Fintype.card {w : V // w ≠ v ∧ ¬ G.Adj v w} : ℝ) + 1 = (Fintype.card V : ℝ) := by
        exact_mod_cast card_neighbors_add_nonneighbors G v
      have hrec := phi_recurrence (diagonalRamsey n : ℝ) n hp0 hp1 s t
      by_cases h1 : phi (diagonalRamsey n : ℝ) n p s (t + 1) - 1 <
          (Fintype.card {w : V // G.Adj v w} : ℝ)
      · have hinv1 : n ≤ s ∨ n ≤ t + 1 := by omega
        rcases ih s (t + 1) (by omega) hinv1
            (G.comap (Subtype.val : {w : V // G.Adj v w} → V)) h1 with hc | hi
        · exact Or.inl (extend_clique v hc)
        · exact hasRamsey_of_comap Subtype.val Subtype.val_injective (Or.inr hi)
      · have h2 : phi (diagonalRamsey n : ℝ) n p (s + 1) t - 1 <
            (Fintype.card {w : V // w ≠ v ∧ ¬ G.Adj v w} : ℝ) := by linarith
        have hinv2 : n ≤ s + 1 ∨ n ≤ t := by omega
        rcases ih (s + 1) t (by omega) hinv2
            (G.comap (Subtype.val : {w : V // w ≠ v ∧ ¬ G.Adj v w} → V)) h2 with hc | hi
        · exact hasRamsey_of_comap Subtype.val Subtype.val_injective (Or.inl hc)
        · exact Or.inr (extend_indep v hi)

private lemma diagonalRamsey_le_bound {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (diagonalRamsey m : ℝ) ≤
      4 * (diagonalRamsey n : ℝ) * ((1 - p)⁻¹) ^ m * (p⁻¹) ^ (m - n) := by
  set P := phi (diagonalRamsey n : ℝ) n p m m
  set M := Nat.floor P + 1
  have hR1 : (1 : ℝ) ≤ (diagonalRamsey n : ℝ) := by exact_mod_cast diagonalRamsey_pos hn
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hP_eq : P = 2 * (diagonalRamsey n : ℝ) * ((1 - p)⁻¹) ^ m * (p⁻¹) ^ (m - n) := by
    have hz1 : (1 - p) ^ (-(m : ℤ)) = ((1 - p)⁻¹) ^ m := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hz2 : p ^ ((n : ℤ) - m) = (p⁻¹) ^ (m - n) := by
      have he : (n : ℤ) - (m : ℤ) = -((m - n : ℕ) : ℤ) := by omega
      rw [he, zpow_neg, zpow_natCast, inv_pow]
    change phi (diagonalRamsey n : ℝ) n p m m = _
    unfold phi
    rw [hz1, hz2]
    ring
  have hP_ge2 : (2 : ℝ) ≤ P := by
    rw [hP_eq]
    have ha : (1 : ℝ) ≤ ((1 - p)⁻¹) ^ m :=
      one_le_pow₀ (one_le_inv₀ h1p0 |>.mpr h1p1)
    have hb : (1 : ℝ) ≤ (p⁻¹) ^ (m - n) :=
      one_le_pow₀ (one_le_inv₀ hp0 |>.mpr hp1.le)
    have hmul : (1 : ℝ) ≤ ((1 - p)⁻¹) ^ m * (p⁻¹) ^ (m - n) := by nlinarith
    nlinarith
  have hM_gt : P - 1 < (M : ℝ) := by
    have hlt : P < (Nat.floor P : ℝ) + 1 := Nat.lt_floor_add_one P
    have hMc : (M : ℝ) = (Nat.floor P : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hRamseyM : diagonalRamsey m ≤ M := by
    apply Nat.sInf_le
    intro C
    exact biased_ramsey n hn hp0 hp1 (m + m) m m rfl (Or.inl hnm) C (by simpa using hM_gt)
  have hRm_le : (diagonalRamsey m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hRamseyM
  have hfloor : (Nat.floor P : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hMc : (M : ℝ) = (Nat.floor P : ℝ) + 1 := by exact_mod_cast rfl
  linarith [hP_eq, hP_ge2, hRm_le, hfloor, hMc]

end BiasedRamseyProof

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1.H1 := by
  intro ε hε
  let p : ℝ := min (1 / 2) (ε / 12)
  have hp0 : 0 < p := lt_min (by norm_num) (by linarith)
  have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_le_eps : p ≤ ε / 12 := min_le_right _ _
  have hp1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  let δ : ℝ := min 1 (ε * p / 3)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_ep : δ ≤ ε * p / 3 := min_le_right _ _
  refine ⟨δ, hδ0, max 1 (Nat.ceil (9 / ε)), ?_⟩
  intro n m hNn hnm hmle
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hNn
  have hnceil : Nat.ceil (9 / ε) ≤ n := le_trans (le_max_right _ _) hNn
  have hn_ge : 9 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnceil)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hRm_pos : (0 : ℝ) < (diagonalRamsey m : ℝ) := by
    exact_mod_cast (show 0 < diagonalRamsey m by
      have := BiasedRamseyProof.diagonalRamsey_pos (show 1 ≤ m by omega)
      omega)
  have hRn_pos : (0 : ℝ) < (diagonalRamsey n : ℝ) := by
    exact_mod_cast (show 0 < diagonalRamsey n by
      have := BiasedRamseyProof.diagonalRamsey_pos hn1
      omega)
  have hbound := BiasedRamseyProof.diagonalRamsey_le_bound hn1 hnm hp0 hp1
  have hlog_le : Real.log (diagonalRamsey m : ℝ) ≤
      Real.log (4 * (diagonalRamsey n : ℝ) * ((1 - p)⁻¹) ^ m * (p⁻¹) ^ (m - n)) :=
    Real.log_le_log hRm_pos hbound
  have hlog_expand :
      Real.log (4 * (diagonalRamsey n : ℝ) * ((1 - p)⁻¹) ^ m * (p⁻¹) ^ (m - n)) =
        Real.log 4 + Real.log (diagonalRamsey n : ℝ) +
          (m : ℝ) * Real.log (1 - p)⁻¹ + ((m - n : ℕ) : ℝ) * Real.log p⁻¹ := by
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hRn : (diagonalRamsey n : ℝ) ≠ 0 := hRn_pos.ne'
    have h1p_pow : ((1 - p)⁻¹) ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero h1p0.ne')
    have hp_pow : (p⁻¹) ^ (m - n) ≠ 0 := pow_ne_zero (m - n) (inv_ne_zero hp0.ne')
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero h4 hRn) h1p_pow) hp_pow,
      Real.log_mul (mul_ne_zero h4 hRn) h1p_pow,
      Real.log_mul h4 hRn, Real.log_pow, Real.log_pow]
  have hlog4 : Real.log 4 ≤ (ε / 3) * (n : ℝ) := by
    have h4 : Real.log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (3 : ℝ) ≤ (ε / 3) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hn_ge (show (0 : ℝ) ≤ ε / 3 by positivity)
      have hcancel : (ε / 3) * (9 / ε) = 3 := by field_simp; ring
      linarith
    linarith
  have hlog_1mp : Real.log (1 - p)⁻¹ ≤ 2 * p := by
    have h1 : Real.log (1 - p)⁻¹ ≤ (1 - p)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1p0)
    have h2 : (1 - p)⁻¹ - 1 ≤ 2 * p := by
      rw [sub_le_iff_le_add]
      have hmul : (1 : ℝ) ≤ (2 * p + 1) * (1 - p) := by nlinarith
      exact (inv_le_iff_one_le_mul₀' h1p0).mpr (by linarith)
    linarith
  have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by nlinarith
  have hterm_m : (m : ℝ) * Real.log (1 - p)⁻¹ ≤ (ε / 3) * (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (1 - p)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ h1p0).mpr (by linarith))
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      (m : ℝ) * Real.log (1 - p)⁻¹ ≤ (m : ℝ) * (2 * p) :=
        mul_le_mul_of_nonneg_left hlog_1mp hm_nn
      _ ≤ (2 * (n : ℝ)) * (2 * p) :=
        mul_le_mul_of_nonneg_right hm_le_2n (by positivity)
      _ = 4 * p * (n : ℝ) := by ring
      _ ≤ (ε / 3) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  have hterm_d : ((m - n : ℕ) : ℝ) * Real.log p⁻¹ ≤ (ε / 3) * (n : ℝ) := by
    have hsub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
    have hd_le : ((m - n : ℕ) : ℝ) ≤ δ * (n : ℝ) := by linarith
    have hd_nn : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlog_p : Real.log p⁻¹ ≤ p⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
      linarith
    have hlog_p_nn : 0 ≤ Real.log p⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ hp0).mpr hp1.le)
    have hδp : δ * p⁻¹ ≤ ε / 3 := by
      have hmul := mul_le_mul_of_nonneg_right hδ_le_ep (inv_nonneg.mpr hp0.le)
      have hcancel : (ε * p / 3) * p⁻¹ = ε / 3 := by field_simp
      linarith
    calc
      ((m - n : ℕ) : ℝ) * Real.log p⁻¹ ≤ (δ * (n : ℝ)) * Real.log p⁻¹ :=
        mul_le_mul_of_nonneg_right hd_le hlog_p_nn
      _ ≤ (δ * (n : ℝ)) * p⁻¹ :=
        mul_le_mul_of_nonneg_left hlog_p (by positivity)
      _ = (δ * p⁻¹) * (n : ℝ) := by ring
      _ ≤ (ε / 3) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδp hn_pos.le
  linarith [hlog_le, hlog_expand, hlog4, hterm_m, hterm_d]
