import OMAStatements.S_mo_215259

open OMA.S_mo_215259

namespace OmegaLimit

variable {X : Type} {B : Type} [CompleteBooleanAlgebra B] {π : ℕ → ClosureOperator B}

private lemma club_mono {P Q : Set X → Prop} (h : OnClub P)
    (f : ∀ M, P M → Q M) : OnClub Q := by
  obtain ⟨F, hc, hp⟩ := h
  exact ⟨F, hc, fun M hm hM => f M (hp M hm hM)⟩

private lemma club_and {P Q : Set X → Prop} (hp : OnClub P) (hq : OnClub Q) :
    OnClub (fun M => P M ∧ Q M) := by
  obtain ⟨F, hf, hf'⟩ := hp
  obtain ⟨G, hg, hg'⟩ := hq
  refine ⟨fun l => F l ∪ G l, fun l => (hf l).union (hg l), fun M hc h => ?_⟩
  exact ⟨hf' M hc fun l hl x hx => h l hl (.inl hx),
    hg' M hc fun l hl x hx => h l hl (.inr hx)⟩

private lemma club_all {P : ℕ → Set X → Prop} (h : ∀ n, OnClub (P n)) :
    OnClub (fun M => ∀ n, P n M) := by
  unfold OnClub at h
  choose F hc hp using h
  refine ⟨fun l => ⋃ n, F n l, fun l => Set.countable_iUnion fun n => hc n l, ?_⟩
  exact fun M hm hM n => hp n M hm fun l hl x hx => hM l hl (Set.mem_iUnion.mpr ⟨n, hx⟩)

private lemma proj_bot (H : IsInverseLimit π) (n : ℕ) : π n ⊥ = ⊥ := by
  simpa using H.joins n ∅

private lemma proj_compl (H : IsInverseLimit π) (n : ℕ) (p : B) :
    π n (π n p)ᶜ = (π n p)ᶜ := by
  refine le_antisymm (le_compl_iff_disjoint_right.mpr ?_) ((π n).le_closure _)
  rw [disjoint_iff, ← H.cut, compl_inf_self, proj_bot H]

private lemma proj_proj (H : IsInverseLimit π) {n m : ℕ} (h : n ≤ m) (p : B) :
    π n (π m p) = π n p :=
  le_antisymm (((π n).monotone (H.nested n m h p)).trans_eq ((π n).idempotent p))
    ((π n).monotone ((π m).le_closure p))

private lemma proj_fixed (H : IsInverseLimit π) {n m : ℕ} (h : n ≤ m) (p : B) :
    π m (π n p) = π n p :=
  le_antisymm ((H.nested n m h _).trans_eq ((π n).idempotent p)) ((π m).le_closure _)

private lemma proj_sup (H : IsInverseLimit π) (n : ℕ) {I : Sort*} (f : I → B) :
    π n (⨆ i, f i) = ⨆ i, π n (f i) := by
  rw [iSup, H.joins, iSup_range]

-- 投影互不相交时，混合各线程所得的上确界仍然是线程。
private lemma mix_threads (H : IsInverseLimit π) (n : ℕ) {C : Set B}
    (hd : C.PairwiseDisjoint (π n)) (ht : ∀ t ∈ C, IsThread π t) :
    IsThread π (sSup C) ∧ ∀ t ∈ C, sSup C ⊓ π n t ≤ t := by
  have cut : ∀ t ∈ C, sSup C ⊓ π n t ≤ t := by
    intro t ht'
    rw [inf_comm, inf_sSup_eq]
    refine iSup₂_le fun u hu => ?_
    by_cases e : t = u
    · subst u
      exact inf_le_right
    · exact ((hd ht' hu e).mono_right ((π n).le_closure u)).le_bot.trans bot_le
  refine ⟨?_, cut⟩
  let b := ⨅ m, π m (sSup C)
  have hb : b ≤ π n (sSup C) := iInf_le _ n
  change b ≤ sSup C
  rw [← inf_eq_left.mpr hb, H.joins, inf_iSup_eq]
  refine iSup_le fun t => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun h => le_trans (le_trans ?_ (ht t h)) (le_sSup h)
  refine le_iInf fun m => ?_
  let k := max n m
  have he : π k (π n t) = π n t := proj_fixed H (le_max_left n m) _
  calc
    b ⊓ π n t ≤ π k (sSup C) ⊓ π n t := inf_le_inf_right _ (iInf_le _ k)
    _ = π k (sSup C ⊓ π n t) := by
      simpa only [he] using (H.cut k (sSup C) (π n t)).symm
    _ ≤ π k t := (π k).monotone (cut t h)
    _ ≤ π m t := H.nested m k (le_max_right n m) t

-- 在决定覆盖指标的线程中，选投影两两不交的极大家族。
private lemma maximal_threads (H : IsInverseLimit π) (n : ℕ) (p : B)
    (A : CountableOrd → B) (hA : iSup A = ⊤) :
    ∃ C : Set B, C.PairwiseDisjoint (π n) ∧
      (∀ t ∈ C, IsThread π t ∧ t ≤ p ∧ ∃ i, t ≤ A i) ∧ π n (sSup C) = π n p := by
  let T := {t : B | IsThread π t ∧ t ≤ p ∧ ∃ i, t ≤ A i}
  let S := {C : Set B | C ⊆ T ∧ C.PairwiseDisjoint (π n)}
  have hz : ∃ C, Maximal (· ∈ S) C := by
    apply zorn_subset
    intro c hc hchain
    exact ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1,
      (hchain.pairwiseDisjoint_sUnion (π n)).mpr fun s hs => (hc hs).2⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
  obtain ⟨C, hc, hmax⟩ := hz
  refine ⟨C, hc.2, fun _ h => hc.1 h, le_antisymm
    ((π n).monotone (sSup_le fun _ h => (hc.1 h).2.1)) ?_⟩
  suffices hp : p ≤ π n (sSup C) from
    ((π n).monotone hp).trans_eq ((π n).idempotent _)
  rw [← disjoint_compl_right_iff, disjoint_iff]
  let b := p ⊓ (π n (sSup C))ᶜ
  change b = ⊥
  by_contra hb
  have hi : ∃ i, b ⊓ A i ≠ ⊥ := by
    by_contra! h
    apply hb
    calc
      b = b ⊓ iSup A := by rw [hA, inf_top_eq]
      _ = ⊥ := by rw [inf_iSup_eq]; simp [h]
  obtain ⟨i, hi⟩ := hi
  obtain ⟨t, hne, htb, ht⟩ := H.dense _ hi
  have hbt : t ≤ b := htb.trans inf_le_left
  have hmem : t ∈ T := ⟨ht, hbt.trans inf_le_left, i, htb.trans inf_le_right⟩
  have hd : Disjoint (π n t) (π n (sSup C)) :=
    le_compl_iff_disjoint_right.mp
      (((π n).monotone (hbt.trans inf_le_right)).trans_eq (proj_compl H n _))
  have hins : insert t C ∈ S := by
    refine ⟨Set.insert_subset hmem hc.1, Set.pairwiseDisjoint_insert.mpr ⟨hc.2, ?_⟩⟩
    exact fun u hu _ => hd.mono_right ((π n).monotone (le_sSup hu))
  have htc : t ∈ C := hmax hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hne (le_bot_iff.mp (hd ((π n).le_closure t)
    ((le_sSup htc).trans ((π n).le_closure _))))

-- 用新线程 r 将极限上的覆盖 A 拉回第 n 级的覆盖 D。
private lemma refine_cover (H : IsInverseLimit π) (n : ℕ) (p : B)
    (A : CountableOrd → B) (hA : iSup A = ⊤) :
    ∃ (r : B) (D : CountableOrd → B), IsThread π r ∧ r ≤ p ∧ π n r = π n p ∧
      iSup D = ⊤ ∧ (∀ i, π n (D i) = D i) ∧ ∀ i, r ⊓ D i ≤ A i := by
  obtain ⟨C, hd, ht, hp⟩ := maximal_threads H n p A hA
  obtain ⟨hthread, hcut⟩ := mix_threads H n hd fun t h => (ht t h).1
  let r := sSup C
  let D := fun i => (π n (r ⊓ (A i)ᶜ))ᶜ
  refine ⟨r, D, hthread, sSup_le (fun t h => (ht t h).2.1), hp, ?_,
    fun i => proj_compl H n _, ?_⟩
  · have hsub : π n r ≤ iSup D := by
      unfold r
      rw [H.joins]
      refine iSup₂_le fun t h => ?_
      obtain ⟨i, hi⟩ := (ht t h).2.2
      refine le_trans ?_ (le_iSup D i)
      change π n t ≤ (π n (r ⊓ (A i)ᶜ))ᶜ
      rw [le_compl_iff_disjoint_left, disjoint_iff, ← H.cut, inf_right_comm,
        (disjoint_compl_right_iff.mpr ((hcut t h).trans hi)).eq_bot, proj_bot H]
    have hc : (π n r)ᶜ ≤ iSup D := by
      let i : CountableOrd := Ordinal.ToType.mk ⟨0, Ordinal.omega0_pos.trans
        Ordinal.omega0_lt_omega_one⟩
      exact (compl_le_compl ((π n).monotone (inf_le_left : r ⊓ (A i)ᶜ ≤ r))).trans
        (le_iSup D i)
    exact top_unique (sup_compl_eq_top (x := π n r) ▸ sup_le hsub hc)
  · intro i
    rw [← disjoint_compl_right_iff, disjoint_iff, inf_right_comm]
    exact ((π n).le_closure (r ⊓ (A i)ᶜ)).disjoint_compl_right.eq_bot

private def covers (M : Set (Param B)) : Set (CountableOrd → B) :=
  {A | Sum.inr (Sum.inl A) ∈ M ∧ iSup A = ⊤}

private noncomputable def inside (M : Set (Param B)) (A : CountableOrd → B) : B :=
  ⨆ i, ⨆ (_ : Sum.inr (Sum.inr i) ∈ M), A i

private lemma sg_le {M : Set (Param B)} {ρ : B → B} {A : CountableOrd → B}
    (ha : A ∈ covers M) (hf : ∀ i, ρ (A i) = A i) : sg M ρ ≤ inside M A :=
  iInf₂_le A ⟨ha.1, ha.2, hf⟩

private lemma proj_upper (H : IsInverseLimit π) (n : ℕ) (M : Set (Param B)) (p : B) :
    π n (p ⊓ sg M id) ≤ π n p ⊓ sg M (π n) := by
  refine le_inf ((π n).monotone inf_le_left) (le_iInf₂ fun A ha => ?_)
  have hs : sg M id ≤ inside M A := sg_le ⟨ha.1, ha.2.1⟩ (fun _ => rfl)
  refine ((π n).monotone (inf_le_right.trans hs)).trans ?_
  unfold inside
  rw [proj_sup H]
  refine iSup_le fun i => ?_
  rw [proj_sup H]
  exact iSup_le fun hi => (ha.2.2 i).le.trans (le_iSup₂ (f := fun j (_ : Sum.inr (Sum.inr j) ∈ M) => A j) i hi)

private def Ready (π : ℕ → ClosureOperator B) (n : ℕ) (M : Set (Param B)) : Prop :=
  M.Countable ∧ (covers M).Nonempty ∧
  (∀ p : B, Sum.inl p ∈ M → Sum.inl (π n p) ∈ M) ∧
  ∀ p : B, Sum.inl p ∈ M → ∀ A ∈ covers M, ∃ r : B, Sum.inl r ∈ M ∧
    IsThread π r ∧ r ≤ p ∧ π n r = π n p ∧ r ⊓ sg M (π n) ≤ inside M A

-- 将细化运算加入生成 club 的函数族，使每次选择都可在同一个 M 中进行。
private lemma club_ready (H : IsInverseLimit π) (n : ℕ) : OnClub (Ready π n) := by
  classical
  choose R D spec using refine_cover H n
  let topName : CountableOrd → B := fun _ => ⊤
  let F : List (Param B) → Set (Param B)
    | [] => {Sum.inr (Sum.inl topName)}
    | [.inl p] => {Sum.inl (π n p)}
    | [.inl p, .inr (.inl A)] =>
      ⋃ h : iSup A = ⊤, {Sum.inl (R p A h), Sum.inr (Sum.inl (D p A h))}
    | _ => ∅
  refine ⟨F, ?_, ?_⟩
  · intro l
    unfold F
    split
    · exact Set.countable_singleton _
    · exact Set.countable_singleton _
    · exact Set.countable_iUnion fun _ => (Set.countable_singleton _).insert _
    · exact Set.countable_empty
  intro M hM hF
  refine ⟨hM, ⟨topName, hF [] (by simp) (Set.mem_singleton _), ?_⟩, ?_, ?_⟩
  · let i : CountableOrd := Ordinal.ToType.mk ⟨0, Ordinal.omega0_pos.trans
      Ordinal.omega0_lt_omega_one⟩
    exact top_unique (le_iSup topName i)
  · intro p hp
    exact hF [.inl p] (by simpa using hp) (Set.mem_singleton _)
  · intro p hp A ha
    have hmem : ({Sum.inl (R p A ha.2), Sum.inr (Sum.inl (D p A ha.2))} :
        Set (Param B)) ⊆ M := by
      refine Set.Subset.trans ?_ (hF [.inl p, .inr (.inl A)] (by simp [hp, ha.1]))
      intro x hx
      exact Set.mem_iUnion.mpr ⟨ha.2, hx⟩
    obtain ⟨ht, hr, he, hd, hfix, hdec⟩ := spec p A ha.2
    refine ⟨R p A ha.2, hmem (by simp), ht, hr, he, ?_⟩
    have hdM : D p A ha.2 ∈ covers M := ⟨hmem (by simp), hd⟩
    refine (inf_le_inf_left _ (sg_le hdM hfix)).trans ?_
    unfold inside
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    exact iSup_le fun hi => (hdec i).trans (le_iSup₂ (f := fun j (_ : Sum.inr (Sum.inr j) ∈ M) => A j) i hi)

private lemma enumerate_covers {M : Set (Param B)} (hc : M.Countable)
    (hne : (covers M).Nonempty) : ∃ A : ℕ → CountableOrd → B, covers M = Set.range A := by
  have h : (covers M).Countable := by
    let f : (CountableOrd → B) → Param B := fun A => Sum.inr (Sum.inl A)
    have hf : Function.Injective f := fun _ _ he => Sum.inl.inj (Sum.inr.inj he)
    exact (hc.preimage hf).mono fun _ ha => ha.1
  exact h.exists_eq_range hne

-- 沿着可数多个覆盖下降，每次保持当前级的投影不变。
private lemma descending {M : Set (Param B)} (hr : ∀ n, Ready π n M)
    (k : ℕ) {p : B} (hp : Sum.inl p ∈ M) {A : ℕ → CountableOrd → B}
    (ha : covers M = Set.range A) :
    ∃ g : ℕ → B, g 0 = p ∧ (∀ n, Sum.inl (g n) ∈ M) ∧
      ∀ n, IsThread π (g (n + 1)) ∧ g (n + 1) ≤ g n ∧
        π (k + n) (g (n + 1)) = π (k + n) (g n) ∧
        g (n + 1) ⊓ sg M (π (k + n)) ≤ inside M (A n) := by
  let C := {x : B // Sum.inl x ∈ M}
  have step : ∀ n : ℕ, ∀ x : C, ∃ y : C, IsThread π y.val ∧ y.val ≤ x.val ∧
      π (k + n) y.val = π (k + n) x.val ∧
      y.val ⊓ sg M (π (k + n)) ≤ inside M (A n) := by
    intro n x
    have hn : A n ∈ covers M := ha.symm ▸ Set.mem_range_self n
    obtain ⟨y, hy, h⟩ := (hr (k + n)).2.2.2 x.val x.property (A n) hn
    exact ⟨⟨y, hy⟩, h⟩
  choose f hf using step
  let g : ℕ → C := Nat.rec (motive := fun _ => C) ⟨p, hp⟩ f
  exact ⟨fun n => (g n).val, rfl, fun n => (g n).property, fun n => hf n (g n)⟩

-- 将每一级的半泛度与下降序列的投影取交。逐步嵌入的等式给出相容性。
private lemma fusion (H : IsInverseLimit π) {M : Set (Param B)} (hr : ∀ n, Ready π n M)
    (hs : ∀ n, ∀ b : B, Sum.inl b ∈ M → π (n + 1) b = b →
      π n (b ⊓ sg M (π (n + 1))) = π n b ⊓ sg M (π n))
    (k : ℕ) (p : B) (hp : Sum.inl p ∈ M) :
    π k (p ⊓ sg M id) = π k p ⊓ sg M (π k) := by
  refine le_antisymm (proj_upper H k M p) ?_
  obtain ⟨A, ha⟩ := enumerate_covers (hr 0).1 (hr 0).2.1
  obtain ⟨g, h0, hm, hg⟩ := descending hr k hp ha
  have hanti : Antitone g := antitone_nat_of_succ_le fun n => (hg n).2.1
  let x := fun n => π (k + n) (g n) ⊓ sg M (π (k + n))
  have hcoh : ∀ n, π (k + n) (x (n + 1)) = x n := by
    intro n
    have hmem := (hr (k + n + 1)).2.2.1 _ (hm (n + 1))
    change π (k + n) (π (k + n + 1) (g (n + 1)) ⊓ sg M (π (k + n + 1))) =
      π (k + n) (g n) ⊓ sg M (π (k + n))
    rw [hs (k + n) _ hmem ((π _).idempotent _), proj_proj H (Nat.le_succ _),
      (hg n).2.2.1]
  let q := iInf x
  have hq : ∀ n, q ≤ g (n + 1) := by
    intro n
    refine le_trans (le_iInf fun m => ?_) (hg n).1
    let j := max (n + 1) m
    calc
      q ≤ x j := iInf_le x j
      _ ≤ π (k + j) (g j) := inf_le_left
      _ ≤ π m (g j) := H.nested m (k + j)
        ((le_max_right (n + 1) m).trans (Nat.le_add_left j k)) _
      _ ≤ π m (g (n + 1)) := (π m).monotone (hanti (le_max_left _ _))
  have hqp : q ≤ p := (hq 0).trans ((hg 0).2.1.trans_eq h0)
  have hsg : q ≤ sg M id := by
    refine le_iInf₂ fun a h => ?_
    have ham : a ∈ covers M := ⟨h.1, h.2.1⟩
    rw [ha] at ham
    obtain ⟨n, rfl⟩ := ham
    have hqn : q ≤ sg M (π (k + n)) := (iInf_le x n).trans inf_le_right
    exact (le_inf (hq n) hqn).trans (hg n).2.2.2
  have he : π k q = π k p ⊓ sg M (π k) := by
    change π k (iInf x) = _
    rw [H.realize k x hcoh]
    change π k (g 0) ⊓ sg M (π k) = _
    rw [h0]
  exact he.ge.trans ((π k).monotone (le_inf hqp hsg))

private lemma embeds (H : IsInverseLimit π)
    (hs : ∀ n, SemiproperEmbedding (π n) (π (n + 1))) (k : ℕ) :
    SemiproperEmbedding (π k) id := by
  unfold SemiproperEmbedding at hs ⊢
  exact club_mono (club_and (club_all (club_ready H)) (club_all hs))
    fun _ hm p hp _ => fusion H hm.1 hm.2 k p hp

private lemma limit_semiproper (H : IsInverseLimit π) (h0 : Semiproper (π 0))
    (he : SemiproperEmbedding (π 0) id) : Semiproper (B := B) id := by
  unfold Semiproper at h0 ⊢
  unfold SemiproperEmbedding at he
  refine club_mono (club_and (club_ready H 0) (club_and h0 he)) ?_
  rintro M ⟨hr, hb, hi⟩ p hp _ hne hbot
  have hpi : π 0 p ≠ ⊥ := fun e => hne (le_bot_iff.mp (((π 0).le_closure p).trans_eq e))
  apply hb _ (hr.2.2.1 p hp) ((π 0).idempotent p) hpi
  rw [← hi p hp rfl, hbot, proj_bot H]

end OmegaLimit

theorem OMA.solution : type_of% @OMA.S_mo_215259.main := by
  intro B inst π H h0 hs
  have he := OmegaLimit.embeds H hs
  exact ⟨OmegaLimit.limit_semiproper H h0 (he 0), he⟩
