import OMAReductions.R_mo_429329_R2

-- Credit: @GusEllerm

open OMA.S_mo_429329

private noncomputable def lq (p : ℕ) : Laurent p :=
  AddMonoidAlgebra.single (1, 0) 1

private noncomputable def lqi (p : ℕ) : Laurent p :=
  AddMonoidAlgebra.single (-1, 0) 1

private noncomputable def lt (p : ℕ) : Laurent p :=
  AddMonoidAlgebra.single (0, 1) 1

private noncomputable def lti (p : ℕ) : Laurent p :=
  AddMonoidAlgebra.single (0, -1) 1

private lemma lq_mul_lqi (p : ℕ) : lq p * lqi p = 1 := by
  simp [lq, lqi, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private lemma lt_mul_lti (p : ℕ) : lt p * lti p = 1 := by
  simp [lt, lti, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private noncomputable def ev {n : ℕ} (p a b : ℕ) : PairIndex n → Laurent p :=
  fun r => basisEntry p a b r

private lemma ev_eq_single {n : ℕ} (p : ℕ) (s : PairIndex n) :
    ev p s.val.1.val s.val.2.val = Pi.single s (1 : Laurent p) := by
  funext r
  by_cases h : r = s
  · subst h
    simp [ev, basisEntry, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    simp only [ev, basisEntry]
    rw [if_neg]
    intro ⟨h1, h2⟩
    apply h
    apply Subtype.ext
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma mulVec_ev {n : ℕ} (p : ℕ) (M : Matrices n p) (a b : ℕ) (hab : a < b) (hb : b < n) :
    M.mulVec (ev p a b) = fun r => M r ⟨(⟨a, lt_trans hab hb⟩, ⟨b, hb⟩), hab⟩ := by
  let s : PairIndex n := ⟨(⟨a, lt_trans hab hb⟩, ⟨b, hb⟩), hab⟩
  have hs : ev p a b = Pi.single s (1 : Laurent p) := ev_eq_single p s
  rw [hs]
  funext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, s]

private lemma mat_eq_of_mulVec_ev {n : ℕ} {p : ℕ} {A B : Matrices n p}
    (h : ∀ (a b : ℕ), a < b → b < n → A.mulVec (ev p a b) = B.mulVec (ev p a b)) :
    A = B := by
  apply Matrix.ext
  intro r s
  have h1 := congrFun (h s.val.1.val s.val.2.val s.property s.val.2.isLt) r
  rw [mulVec_ev, mulVec_ev] at h1
  exact h1

private lemma gen_mulVec_i1_lt {n p : ℕ} (g : Generator n) {k : ℕ}
    (hk1 : g.val + 1 < k) (hkn : k < n) :
    (generatorMatrix p g).mulVec (ev p (g.val + 1) k) =
      lq p • ev p g.val k + (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
        (1 - lq p) • ev p (g.val + 1) k := by
  rw [mulVec_ev p _ (g.val + 1) k hk1 hkn]
  funext r
  simp [generatorMatrix, ev, lq]

private lemma gen_mulVec_i_i1 {n p : ℕ} (g : Generator n) (hgn : g.val + 1 < n) :
    (generatorMatrix p g).mulVec (ev p g.val (g.val + 1)) =
      -(lt p * lq p ^ 2) • ev p g.val (g.val + 1) := by
  rw [mulVec_ev p _ g.val (g.val + 1) (Nat.lt_succ_self g.val) hgn]
  funext r
  simp [generatorMatrix, ev, lq, lt]

private lemma gen_mulVec_i_gt {n p : ℕ} (g : Generator n) {k : ℕ}
    (hk1 : g.val + 1 < k) (hkn : k < n) :
    (generatorMatrix p g).mulVec (ev p g.val k) = ev p (g.val + 1) k := by
  rw [mulVec_ev p _ g.val k (by omega) hkn]
  funext r
  simp only [generatorMatrix, ev]
  rw [if_neg (by omega), if_neg (by omega), if_true]

private lemma gen_mulVec_lt_i1 {n p : ℕ} (g : Generator n) {j : ℕ}
    (hj : j < g.val) (hgn : g.val + 1 < n) :
    (generatorMatrix p g).mulVec (ev p j (g.val + 1)) =
      lq p • ev p j g.val + (1 - lq p) • ev p j (g.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p g.val (g.val + 1) := by
  rw [mulVec_ev p _ j (g.val + 1) (by omega) hgn]
  funext r
  simp only [generatorMatrix, ev, lq, lt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_true]

private lemma gen_mulVec_lt_i {n p : ℕ} (g : Generator n) {j : ℕ}
    (hj : j < g.val) (hgn : g.val < n) :
    (generatorMatrix p g).mulVec (ev p j g.val) = ev p j (g.val + 1) := by
  rw [mulVec_ev p _ j g.val hj hgn]
  funext r
  simp only [generatorMatrix, ev]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_true]

private lemma gen_mulVec_disj {n p : ℕ} (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hkn : k < n)
    (hj0 : j ≠ g.val) (hj1 : j ≠ g.val + 1) (hk0 : k ≠ g.val) (hk1 : k ≠ g.val + 1) :
    (generatorMatrix p g).mulVec (ev p j k) = ev p j k := by
  rw [mulVec_ev p _ j k hjk hkn]
  funext r
  simp only [generatorMatrix, ev]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

private noncomputable def invGeneratorMatrix {n : ℕ} (p : ℕ) (g : Generator n) : Matrices n p :=
  fun r s =>
    let i := g.val
    let j := s.val.1.val
    let k := s.val.2.val
    let qi := lqi p
    let ti := lti p
    let e := fun a b => basisEntry p a b r
    if i + 1 = j then
      e i k
    else if i = j ∧ i + 1 = k then
      -(ti * qi ^ 2) * e j k
    else if i = j then
      qi * e (i + 1) k + (1 - qi) * e i k + (1 - qi) * ti * qi * e i (i + 1)
    else if i + 1 = k then
      e j i
    else if i = k then
      qi * e j (i + 1) + (1 - qi) * e j i - (1 - qi) * qi * e i (i + 1)
    else
      e j k

private lemma generatorMatrix_mul_inv {n p : ℕ} (hn : 4 ≤ n) (g : Generator n) :
    generatorMatrix p g * invGeneratorMatrix p g = 1 := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hq : lq p * lqi p = 1 := lq_mul_lqi p
  have ht : lt p * lti p = 1 := lt_mul_lti p
  apply mat_eq_of_mulVec_ev
  intro j k hjk hkn
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  by_cases hj1 : g.val + 1 = j
  · subst hj1
    have hinv : (invGeneratorMatrix p g).mulVec (ev p (g.val + 1) k) = ev p g.val k := by
      rw [mulVec_ev p _ (g.val + 1) k hjk hkn]
      funext r; simp [invGeneratorMatrix, ev]
    rw [hinv, gen_mulVec_i_gt g hjk hkn]
  · by_cases hj0 : g.val = j
    · subst hj0
      by_cases hk1 : g.val + 1 = k
      · subst hk1
        have hinv : (invGeneratorMatrix p g).mulVec (ev p g.val (g.val + 1)) =
            -(lti p * lqi p ^ 2) • ev p g.val (g.val + 1) := by
          rw [mulVec_ev p _ g.val (g.val + 1) hjk hkn]
          funext r; simp [invGeneratorMatrix, ev]
        rw [hinv, Matrix.mulVec_smul, gen_mulVec_i_i1 g hgn]
        funext r
        simp only [Pi.smul_apply, smul_eq_mul]
        have hprod : (-(lti p * lqi p ^ 2)) * (-(lt p * lq p ^ 2)) = 1 := by
          calc
            (-(lti p * lqi p ^ 2)) * (-(lt p * lq p ^ 2)) =
                (lt p * lti p) * (lq p * lqi p) ^ 2 := by ring
            _ = 1 := by rw [ht, hq]; ring
        rw [← mul_assoc, hprod, one_mul]
      · have hk1' : g.val + 1 < k := by omega
        have hinv : (invGeneratorMatrix p g).mulVec (ev p g.val k) =
            lqi p • ev p (g.val + 1) k + (1 - lqi p) • ev p g.val k +
              ((1 - lqi p) * lti p * lqi p) • ev p g.val (g.val + 1) := by
          rw [mulVec_ev p _ g.val k hjk hkn]
          funext r
          simp only [invGeneratorMatrix, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [if_neg (by omega), if_neg (by omega), if_true]
        rw [hinv, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, gen_mulVec_i1_lt g hk1' hkn, gen_mulVec_i_gt g hk1' hkn,
          gen_mulVec_i_i1 g hgn]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (ev p g.val k r - ev p (g.val + 1) k r +
          lq p * ev p g.val (g.val + 1) r -
          (1 - lqi p) * lti p * lt p * lq p * ev p g.val (g.val + 1) r) * hq +
          (1 - lqi p) * lq p * ev p g.val (g.val + 1) r * (-ht)
    · by_cases hk1 : g.val + 1 = k
      · subst hk1
        have hinv : (invGeneratorMatrix p g).mulVec (ev p j (g.val + 1)) = ev p j g.val := by
          rw [mulVec_ev p _ j (g.val + 1) hjk hkn]
          funext r
          simp only [invGeneratorMatrix, ev]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_true]
        rw [hinv, gen_mulVec_lt_i g (by omega) (by omega)]
      · by_cases hk0 : g.val = k
        · subst hk0
          have hinv : (invGeneratorMatrix p g).mulVec (ev p j g.val) =
              lqi p • ev p j (g.val + 1) + (1 - lqi p) • ev p j g.val -
                ((1 - lqi p) * lqi p) • ev p g.val (g.val + 1) := by
            rw [mulVec_ev p _ j g.val hjk hkn]
            funext r
            simp only [invGeneratorMatrix, ev, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_true]
          rw [hinv, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, gen_mulVec_lt_i1 g hjk hgn, gen_mulVec_lt_i g hjk (by omega),
            gen_mulVec_i_i1 g hgn]
          funext r
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (ev p j g.val r - ev p j (g.val + 1) r +
            (1 - lqi p) * lt p * lq p * ev p g.val (g.val + 1) r -
            lq p * lt p * ev p g.val (g.val + 1) r) * hq
        · have hinv : (invGeneratorMatrix p g).mulVec (ev p j k) = ev p j k := by
            rw [mulVec_ev p _ j k hjk hkn]
            funext r
            simp only [invGeneratorMatrix, ev]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
          rw [hinv, gen_mulVec_disj g hjk hkn (by omega) (by omega) (by omega) (by omega)]

private lemma far_comm_mixed {n p : ℕ} (g h : Generator n) (hgh : g.val + 2 ≤ h.val)
    {j k : ℕ} (hjg : j = g.val ∨ j = g.val + 1) (hkh : k = h.val ∨ k = h.val + 1) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec (ev p j k)) =
      (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec (ev p j k)) := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hhn : h.val + 1 < n := by have := h.isLt; omega
  let Mg := generatorMatrix p g
  let Mh := generatorMatrix p h
  have hg_0h : Mg.mulVec (ev p g.val h.val) = ev p (g.val + 1) h.val :=
    gen_mulVec_i_gt g (by omega) (by omega)
  have hg_0h1 : Mg.mulVec (ev p g.val (h.val + 1)) = ev p (g.val + 1) (h.val + 1) :=
    gen_mulVec_i_gt g (by omega) hhn
  have hg_1h : Mg.mulVec (ev p (g.val + 1) h.val) =
      lq p • ev p g.val h.val + (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
        (1 - lq p) • ev p (g.val + 1) h.val :=
    gen_mulVec_i1_lt g (by omega) (by omega)
  have hg_1h1 : Mg.mulVec (ev p (g.val + 1) (h.val + 1)) =
      lq p • ev p g.val (h.val + 1) + (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
        (1 - lq p) • ev p (g.val + 1) (h.val + 1) :=
    gen_mulVec_i1_lt g (by omega) hhn
  have hg_hh1 : Mg.mulVec (ev p h.val (h.val + 1)) = ev p h.val (h.val + 1) :=
    gen_mulVec_disj g (by omega) hhn (by omega) (by omega) (by omega) (by omega)
  have hh_0h : Mh.mulVec (ev p g.val h.val) = ev p g.val (h.val + 1) :=
    gen_mulVec_lt_i h (by omega) (by omega)
  have hh_1h : Mh.mulVec (ev p (g.val + 1) h.val) = ev p (g.val + 1) (h.val + 1) :=
    gen_mulVec_lt_i h (by omega) (by omega)
  have hh_0h1 : Mh.mulVec (ev p g.val (h.val + 1)) =
      lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) :=
    gen_mulVec_lt_i1 h (by omega) hhn
  have hh_1h1 : Mh.mulVec (ev p (g.val + 1) (h.val + 1)) =
      lq p • ev p (g.val + 1) h.val + (1 - lq p) • ev p (g.val + 1) (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) :=
    gen_mulVec_lt_i1 h (by omega) hhn
  have hh_gg1 : Mh.mulVec (ev p g.val (g.val + 1)) = ev p g.val (g.val + 1) :=
    gen_mulVec_disj h (by omega) hgn (by omega) (by omega) (by omega) (by omega)
  change Mg.mulVec (Mh.mulVec (ev p j k)) = Mh.mulVec (Mg.mulVec (ev p j k))
  rcases hjg with rfl | rfl <;> rcases hkh with rfl | rfl
  · rw [hh_0h, hg_0h1, hg_0h, hh_1h]
  · rw [hh_0h1, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hg_0h, hg_0h1, hg_hh1, hh_1h1]
  · rw [hh_1h, hg_1h1, hg_1h, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hh_0h, hh_gg1, hh_1h]
  · have hL : Mg.mulVec (Mh.mulVec (ev p (g.val + 1) (h.val + 1))) =
        lq p • (lq p • ev p g.val h.val + (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
          (1 - lq p) • ev p (g.val + 1) h.val) +
        (1 - lq p) • (lq p • ev p g.val (h.val + 1) + (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
          (1 - lq p) • ev p (g.val + 1) (h.val + 1)) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) := by
      rw [hh_1h1, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hg_1h, hg_1h1, hg_hh1]
    have hR : Mh.mulVec (Mg.mulVec (ev p (g.val + 1) (h.val + 1))) =
        lq p • (lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1)) +
        (lq p ^ 2 - lq p) • ev p g.val (g.val + 1) +
        (1 - lq p) • (lq p • ev p (g.val + 1) h.val + (1 - lq p) • ev p (g.val + 1) (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1)) := by
      rw [hg_1h1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hh_0h1, hh_gg1, hh_1h1]
    rw [hL, hR]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma far_comm_h_disj {n p : ℕ} (g h : Generator n) (hgh : g.val + 2 ≤ h.val)
    {j k : ℕ} (hjk : j < k) (hkn : k < n)
    (hkh : ¬ (k = h.val ∨ k = h.val + 1)) (hjg : j = g.val ∨ j = g.val + 1) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec (ev p j k)) =
      (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec (ev p j k)) := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hdisj : ∀ a b, a < b → b < n → (a = g.val ∨ a = g.val + 1) →
      (b = k ∨ b = g.val + 1) → (generatorMatrix p h).mulVec (ev p a b) = ev p a b := by
    intro a b hab hbn ha hb
    exact gen_mulVec_disj h hab hbn (by omega) (by omega) (by omega) (by omega)
  rw [hdisj j k hjk hkn hjg (Or.inl rfl)]
  rcases hjg with rfl | rfl
  · by_cases hk1 : k = g.val + 1
    · subst hk1
      rw [gen_mulVec_i_i1 g hgn, Matrix.mulVec_smul,
        hdisj g.val (g.val + 1) (by omega) hgn (Or.inl rfl) (Or.inr rfl)]
    · rw [gen_mulVec_i_gt g (by omega) hkn,
        hdisj (g.val + 1) k (by omega) hkn (Or.inr rfl) (Or.inl rfl)]
  · rw [gen_mulVec_i1_lt g hjk hkn, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hdisj g.val k (by omega) hkn (Or.inl rfl) (Or.inl rfl),
      hdisj g.val (g.val + 1) (by omega) hgn (Or.inl rfl) (Or.inr rfl),
      hdisj (g.val + 1) k hjk hkn (Or.inr rfl) (Or.inl rfl)]

private lemma far_comm_g_disj {n p : ℕ} (g h : Generator n) (hgh : g.val + 2 ≤ h.val)
    {j k : ℕ} (hjk : j < k) (hkn : k < n)
    (hjg : ¬ (j = g.val ∨ j = g.val + 1)) (hkg : ¬ (k = g.val ∨ k = g.val + 1)) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec (ev p j k)) =
      (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec (ev p j k)) := by
  have hhn : h.val + 1 < n := by have := h.isLt; omega
  have gdisj : ∀ a b, a < b → b < n → a ≠ g.val → a ≠ g.val + 1 →
      b ≠ g.val → b ≠ g.val + 1 → (generatorMatrix p g).mulVec (ev p a b) = ev p a b :=
    fun a b hab hbn ha0 ha1 hb0 hb1 => gen_mulVec_disj g hab hbn ha0 ha1 hb0 hb1
  rw [gdisj j k hjk hkn (by omega) (by omega) (by omega) (by omega)]
  by_cases hjh1 : j = h.val + 1
  · subst hjh1
    rw [gen_mulVec_i1_lt h hjk hkn, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      gdisj h.val k (by omega) hkn (by omega) (by omega) (by omega) (by omega),
      gdisj h.val (h.val + 1) (by omega) hhn (by omega) (by omega) (by omega) (by omega),
      gdisj (h.val + 1) k hjk hkn (by omega) (by omega) (by omega) (by omega)]
  · by_cases hjh0 : j = h.val
    · subst hjh0
      by_cases hkh1 : k = h.val + 1
      · subst hkh1
        rw [gen_mulVec_i_i1 h hhn, Matrix.mulVec_smul,
          gdisj h.val (h.val + 1) (by omega) hhn (by omega) (by omega) (by omega) (by omega)]
      · rw [gen_mulVec_i_gt h (by omega) hkn,
          gdisj (h.val + 1) k (by omega) hkn (by omega) (by omega) (by omega) (by omega)]
    · by_cases hkh1 : k = h.val + 1
      · subst hkh1
        rw [gen_mulVec_lt_i1 h (by omega) hhn, Matrix.mulVec_sub, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gdisj j h.val (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          gdisj j (h.val + 1) (by omega) hhn (by omega) (by omega) (by omega) (by omega),
          gdisj h.val (h.val + 1) (by omega) hhn (by omega) (by omega) (by omega) (by omega)]
      · by_cases hkh0 : k = h.val
        · subst hkh0
          rw [gen_mulVec_lt_i h (by omega) (by omega),
            gdisj j (h.val + 1) (by omega) hhn (by omega) (by omega) (by omega) (by omega)]
        · rw [gen_mulVec_disj h hjk hkn (by omega) (by omega) (by omega) (by omega),
            gdisj j k hjk hkn (by omega) (by omega) (by omega) (by omega)]

private lemma far_comm {n p : ℕ} (g h : Generator n) (hgh : g.val + 2 ≤ h.val) :
    generatorMatrix p g * generatorMatrix p h = generatorMatrix p h * generatorMatrix p g := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  apply mat_eq_of_mulVec_ev
  intro j k hjk hkn
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hjg : j = g.val ∨ j = g.val + 1
  · by_cases hkh : k = h.val ∨ k = h.val + 1
    · exact far_comm_mixed g h hgh hjg hkh
    · exact far_comm_h_disj g h hgh hjk hkn hkh hjg
  · by_cases hkg : k = g.val ∨ k = g.val + 1
    · have hdisj : ∀ a b, a < b → b < n → (a = j ∨ a = g.val) →
          (b = g.val ∨ b = g.val + 1) → (generatorMatrix p h).mulVec (ev p a b) = ev p a b := by
        intro a b hab hbn ha hb
        exact gen_mulVec_disj h hab hbn (by omega) (by omega) (by omega) (by omega)
      rw [hdisj j k hjk hkn (Or.inl rfl) hkg]
      rcases hkg with rfl | rfl
      · rw [gen_mulVec_lt_i g (by omega) (by omega),
          hdisj j (g.val + 1) (by omega) hgn (Or.inl rfl) (Or.inr rfl)]
      · rw [gen_mulVec_lt_i1 g (by omega) hgn, Matrix.mulVec_sub, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hdisj j g.val (by omega) (by omega) (Or.inl rfl) (Or.inl rfl),
          hdisj j (g.val + 1) (by omega) hgn (Or.inl rfl) (Or.inr rfl),
          hdisj g.val (g.val + 1) (by omega) hgn (Or.inr rfl) (Or.inr rfl)]
    · exact far_comm_g_disj g h hgh hjk hkn hjg hkg

private lemma braid_inside {n p : ℕ} (g h : Generator n) (hgh : g.val + 1 = h.val)
    {j k : ℕ} (hjk : j < k) (hj : j = g.val ∨ j = h.val) (hk : k = h.val ∨ k = h.val + 1) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec
      ((generatorMatrix p g).mulVec (ev p j k))) =
    (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec
      ((generatorMatrix p h).mulVec (ev p j k))) := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hhn : h.val + 1 < n := by have := h.isLt; omega
  have hg2 : g.val + 2 < n := by omega
  have h1 : g.val + 1 = h.val := hgh
  have h2 : g.val + 2 = h.val + 1 := by omega
  let Mg := generatorMatrix p g
  let Mh := generatorMatrix p h
  have hg_01 : Mg.mulVec (ev p g.val h.val) = -(lt p * lq p ^ 2) • ev p g.val h.val := by
    simpa [Mg, h1] using gen_mulVec_i_i1 (p := p) g hgn
  have hg_02 : Mg.mulVec (ev p g.val (h.val + 1)) = ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i_gt (p := p) g (k := g.val + 2) (by omega) hg2
  have hg_12 : Mg.mulVec (ev p h.val (h.val + 1)) =
      lq p • ev p g.val (h.val + 1) + (lq p ^ 2 - lq p) • ev p g.val h.val +
        (1 - lq p) • ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i1_lt (p := p) g (k := g.val + 2) (by omega) hg2
  have hh_01 : Mh.mulVec (ev p g.val h.val) = ev p g.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i (p := p) h (j := g.val) (by omega) (by omega)
  have hh_02 : Mh.mulVec (ev p g.val (h.val + 1)) =
      lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i1 (p := p) h (j := g.val) (by omega) hhn
  have hh_12 : Mh.mulVec (ev p h.val (h.val + 1)) = -(lt p * lq p ^ 2) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_i_i1 (p := p) h hhn
  change Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p j k))) =
    Mh.mulVec (Mg.mulVec (Mh.mulVec (ev p j k)))
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · rw [hg_01, Matrix.mulVec_smul, hh_01, Matrix.mulVec_smul, hg_02, hh_12]
  · have hL : Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p g.val (h.val + 1)))) =
        -(lt p * lq p ^ 2) • (lq p • ev p g.val (h.val + 1) +
          (lq p ^ 2 - lq p) • ev p g.val h.val + (1 - lq p) • ev p h.val (h.val + 1)) := by
      rw [hg_02, hh_12, Matrix.mulVec_smul, hg_12]
    have hR1 : Mg.mulVec (Mh.mulVec (ev p g.val (h.val + 1))) =
        lq p • (-(lt p * lq p ^ 2) • ev p g.val h.val) +
          (1 - lq p) • ev p h.val (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • (lq p • ev p g.val (h.val + 1) +
            (lq p ^ 2 - lq p) • ev p g.val h.val + (1 - lq p) • ev p h.val (h.val + 1)) := by
      rw [hh_02, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hg_01, hg_02, hg_12]
    rw [hL, hR1]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hh_01, hh_02, hh_12]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · omega
  · have hR : Mh.mulVec (Mg.mulVec (Mh.mulVec (ev p h.val (h.val + 1)))) =
        -(lt p * lq p ^ 2) • (lq p • (lq p • ev p g.val h.val +
          (1 - lq p) • ev p g.val (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1)) +
          (lq p ^ 2 - lq p) • ev p g.val (h.val + 1) +
          (1 - lq p) • (-(lt p * lq p ^ 2) • ev p h.val (h.val + 1))) := by
      rw [hh_12, Matrix.mulVec_smul, hg_12, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hh_02, hh_01, hh_12]
    have hL1 : Mh.mulVec (Mg.mulVec (ev p h.val (h.val + 1))) =
        lq p • (lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1)) +
          (lq p ^ 2 - lq p) • ev p g.val (h.val + 1) +
          (1 - lq p) • (-(lt p * lq p ^ 2) • ev p h.val (h.val + 1)) := by
      rw [hg_12, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hh_02, hh_01, hh_12]
    rw [hL1, hR]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hg_01, hg_02, hg_12]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma braid_right {n p : ℕ} (g h : Generator n) (hgh : g.val + 1 = h.val)
    {j k : ℕ} (hkgt : h.val + 1 < k) (hkn : k < n)
    (hj : j = g.val ∨ j = h.val ∨ j = h.val + 1) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec
      ((generatorMatrix p g).mulVec (ev p j k))) =
    (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec
      ((generatorMatrix p h).mulVec (ev p j k))) := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hhn : h.val + 1 < n := by have := h.isLt; omega
  have hg2 : g.val + 2 < n := by omega
  have h1 : g.val + 1 = h.val := hgh
  have h2 : g.val + 2 = h.val + 1 := by omega
  let Mg := generatorMatrix p g
  let Mh := generatorMatrix p h
  have hg_01 : Mg.mulVec (ev p g.val h.val) = -(lt p * lq p ^ 2) • ev p g.val h.val := by
    simpa [Mg, h1] using gen_mulVec_i_i1 (p := p) g hgn
  have hg_02 : Mg.mulVec (ev p g.val (h.val + 1)) = ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i_gt (p := p) g (k := g.val + 2) (by omega) hg2
  have hg_12 : Mg.mulVec (ev p h.val (h.val + 1)) =
      lq p • ev p g.val (h.val + 1) + (lq p ^ 2 - lq p) • ev p g.val h.val +
        (1 - lq p) • ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i1_lt (p := p) g (k := g.val + 2) (by omega) hg2
  have hh_01 : Mh.mulVec (ev p g.val h.val) = ev p g.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i (p := p) h (j := g.val) (by omega) (by omega)
  have hh_02 : Mh.mulVec (ev p g.val (h.val + 1)) =
      lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i1 (p := p) h (j := g.val) (by omega) hhn
  have hh_12 : Mh.mulVec (ev p h.val (h.val + 1)) = -(lt p * lq p ^ 2) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_i_i1 (p := p) h hhn
  have hg_0k : Mg.mulVec (ev p g.val k) = ev p h.val k := by
    simpa [Mg, h1] using gen_mulVec_i_gt (p := p) g (k := k) (by omega) hkn
  have hg_1k : Mg.mulVec (ev p h.val k) =
      lq p • ev p g.val k + (lq p ^ 2 - lq p) • ev p g.val h.val +
        (1 - lq p) • ev p h.val k := by
    simpa [Mg, h1] using gen_mulVec_i1_lt (p := p) g (k := k) (by omega) hkn
  have hg_2k : Mg.mulVec (ev p (h.val + 1) k) = ev p (h.val + 1) k :=
    gen_mulVec_disj g (by omega) hkn (by omega) (by omega) (by omega) (by omega)
  have hh_0k : Mh.mulVec (ev p g.val k) = ev p g.val k :=
    gen_mulVec_disj h (by omega) hkn (by omega) (by omega) (by omega) (by omega)
  have hh_1k : Mh.mulVec (ev p h.val k) = ev p (h.val + 1) k :=
    gen_mulVec_i_gt h hkgt hkn
  have hh_2k : Mh.mulVec (ev p (h.val + 1) k) =
      lq p • ev p h.val k + (lq p ^ 2 - lq p) • ev p h.val (h.val + 1) +
        (1 - lq p) • ev p (h.val + 1) k :=
    gen_mulVec_i1_lt h hkgt hkn
  change Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p j k))) =
    Mh.mulVec (Mg.mulVec (Mh.mulVec (ev p j k)))
  rcases hj with rfl | rfl | rfl
  · rw [hg_0k, hh_1k, hg_2k, hh_0k, hg_0k, hh_1k]
  · have hL : Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p h.val k))) =
        lq p • ev p h.val k + (lq p ^ 2 - lq p) • ev p h.val (h.val + 1) +
          (1 - lq p) • ev p (h.val + 1) k := by
      rw [hg_1k]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hh_0k, hh_01, hh_1k, hg_0k, hg_02, hg_2k]
    rw [hL, hh_1k, hg_2k, hh_2k]
  · have hmid : Mg.mulVec (Mh.mulVec (ev p (h.val + 1) k)) =
        lq p • (lq p • ev p g.val k + (lq p ^ 2 - lq p) • ev p g.val h.val +
          (1 - lq p) • ev p h.val k) +
        (lq p ^ 2 - lq p) • (lq p • ev p g.val (h.val + 1) +
          (lq p ^ 2 - lq p) • ev p g.val h.val + (1 - lq p) • ev p h.val (h.val + 1)) +
        (1 - lq p) • ev p (h.val + 1) k := by
      rw [hh_2k, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hg_1k, hg_12, hg_2k]
    rw [hg_2k, hmid]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hh_0k, hh_01, hh_1k, hh_02, hh_12, hh_2k]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma braid_left {n p : ℕ} (g h : Generator n) (hgh : g.val + 1 = h.val)
    {j k : ℕ} (hjlt : j < g.val) (hk : k = g.val ∨ k = h.val ∨ k = h.val + 1) :
    (generatorMatrix p g).mulVec ((generatorMatrix p h).mulVec
      ((generatorMatrix p g).mulVec (ev p j k))) =
    (generatorMatrix p h).mulVec ((generatorMatrix p g).mulVec
      ((generatorMatrix p h).mulVec (ev p j k))) := by
  have hgn : g.val + 1 < n := by have := g.isLt; omega
  have hhn : h.val + 1 < n := by have := h.isLt; omega
  have hg2 : g.val + 2 < n := by omega
  have h1 : g.val + 1 = h.val := hgh
  have h2 : g.val + 2 = h.val + 1 := by omega
  let Mg := generatorMatrix p g
  let Mh := generatorMatrix p h
  have hg_01 : Mg.mulVec (ev p g.val h.val) = -(lt p * lq p ^ 2) • ev p g.val h.val := by
    simpa [Mg, h1] using gen_mulVec_i_i1 (p := p) g hgn
  have hg_02 : Mg.mulVec (ev p g.val (h.val + 1)) = ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i_gt (p := p) g (k := g.val + 2) (by omega) hg2
  have hg_12 : Mg.mulVec (ev p h.val (h.val + 1)) =
      lq p • ev p g.val (h.val + 1) + (lq p ^ 2 - lq p) • ev p g.val h.val +
        (1 - lq p) • ev p h.val (h.val + 1) := by
    simpa [Mg, h1, h2] using gen_mulVec_i1_lt (p := p) g (k := g.val + 2) (by omega) hg2
  have hh_01 : Mh.mulVec (ev p g.val h.val) = ev p g.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i (p := p) h (j := g.val) (by omega) (by omega)
  have hh_02 : Mh.mulVec (ev p g.val (h.val + 1)) =
      lq p • ev p g.val h.val + (1 - lq p) • ev p g.val (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_lt_i1 (p := p) h (j := g.val) (by omega) hhn
  have hh_12 : Mh.mulVec (ev p h.val (h.val + 1)) = -(lt p * lq p ^ 2) • ev p h.val (h.val + 1) := by
    simpa [Mh] using gen_mulVec_i_i1 (p := p) h hhn
  have hg_j0 : Mg.mulVec (ev p j g.val) = ev p j h.val := by
    simpa [Mg, h1] using gen_mulVec_lt_i (p := p) g hjlt (by omega)
  have hg_j1 : Mg.mulVec (ev p j h.val) =
      lq p • ev p j g.val + (1 - lq p) • ev p j h.val -
        ((lq p ^ 2 - lq p) * lt p) • ev p g.val h.val := by
    simpa [Mg, h1] using gen_mulVec_lt_i1 (p := p) g hjlt hgn
  have hg_j2 : Mg.mulVec (ev p j (h.val + 1)) = ev p j (h.val + 1) :=
    gen_mulVec_disj g (by omega) hhn (by omega) (by omega) (by omega) (by omega)
  have hh_j0 : Mh.mulVec (ev p j g.val) = ev p j g.val :=
    gen_mulVec_disj h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hh_j1 : Mh.mulVec (ev p j h.val) = ev p j (h.val + 1) :=
    gen_mulVec_lt_i h (by omega) (by omega)
  have hh_j2 : Mh.mulVec (ev p j (h.val + 1)) =
      lq p • ev p j h.val + (1 - lq p) • ev p j (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) :=
    gen_mulVec_lt_i1 h (by omega) hhn
  change Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p j k))) =
    Mh.mulVec (Mg.mulVec (Mh.mulVec (ev p j k)))
  rcases hk with rfl | rfl | rfl
  · rw [hg_j0, hh_j1, hg_j2, hh_j0, hg_j0, hh_j1]
  · have hL : Mg.mulVec (Mh.mulVec (Mg.mulVec (ev p j h.val))) =
        lq p • ev p j h.val + (1 - lq p) • ev p j (h.val + 1) -
          ((lq p ^ 2 - lq p) * lt p) • ev p h.val (h.val + 1) := by
      rw [hg_j1, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hh_j0, hh_j1, hh_01, Matrix.mulVec_sub, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hg_j0, hg_j2, hg_02]
    rw [hL, hh_j1, hg_j2, hh_j2]
  · have hmid : Mg.mulVec (Mh.mulVec (ev p j (h.val + 1))) =
        lq p • (lq p • ev p j g.val + (1 - lq p) • ev p j h.val -
          ((lq p ^ 2 - lq p) * lt p) • ev p g.val h.val) +
        (1 - lq p) • ev p j (h.val + 1) -
        ((lq p ^ 2 - lq p) * lt p) • (lq p • ev p g.val (h.val + 1) +
          (lq p ^ 2 - lq p) • ev p g.val h.val + (1 - lq p) • ev p h.val (h.val + 1)) := by
      rw [hh_j2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hg_j1, hg_j2, hg_12]
    rw [hg_j2, hmid]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      hh_j0, hh_j1, hh_01, hh_j2, hh_02, hh_12]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma braid_rel {n p : ℕ} (g h : Generator n) (hgh : g.val + 1 = h.val) :
    generatorMatrix p g * generatorMatrix p h * generatorMatrix p g =
      generatorMatrix p h * generatorMatrix p g * generatorMatrix p h := by
  apply mat_eq_of_mulVec_ev
  intro j k hjk hkn
  simp only [← Matrix.mulVec_mulVec]
  by_cases hj : j = g.val ∨ j = h.val ∨ j = h.val + 1
  · by_cases hk : k = h.val ∨ k = h.val + 1
    · rcases hj with hj' | hj' | rfl
      · exact braid_inside g h hgh hjk (Or.inl hj') hk
      · exact braid_inside g h hgh hjk (Or.inr hj') hk
      · omega
    · exact braid_right g h hgh (by omega) hkn hj
  · by_cases hk : k = g.val ∨ k = h.val ∨ k = h.val + 1
    · exact braid_left g h hgh (by omega) hk
    · have hgd : (generatorMatrix p g).mulVec (ev p j k) = ev p j k :=
        gen_mulVec_disj g hjk hkn (by omega) (by omega) (by omega) (by omega)
      have hhd : (generatorMatrix p h).mulVec (ev p j k) = ev p j k :=
        gen_mulVec_disj h hjk hkn (by omega) (by omega) (by omega) (by omega)
      simp only [hgd, hhd]

theorem OMA.solution : OMA.R_mo_429329_R2.H1 := by
  intro n p hn _
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have hmul : (generatorMatrix p g).det * (invGeneratorMatrix p g).det = 1 := by
      rw [← Matrix.det_mul, generatorMatrix_mul_inv hn g, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  · intro g h hgh
    exact far_comm g h hgh
  · intro g h hgh
    exact braid_rel g h hgh
