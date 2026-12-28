import OMAStatements.S_mo_81798

open Filter Finset

namespace OMA.S_mo_81798

private theorem stableColor {r : ℕ} (U : Ultrafilter ℕ) (f : ℕ → Fin r) :
    ∃ i : Fin r, ∀ᶠ x in U, f x = i := by
  apply (Ultrafilter.eventually_exists_iff (f := U) (P := fun i x => f x = i)).mp
  exact Eventually.of_forall fun x => ⟨f x, rfl⟩

-- 从 d 元集逐层向下着色，使每个较小集合的颜色在添入新元素时几乎处处保持。
private theorem coherentColors {r : ℕ} (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (d : ℕ) (c : Finset ℕ → Fin r) :
    ∃ C : Finset ℕ → Fin r,
      (∀ s, s.card = d → C s = c s) ∧
      ∀ s, s.card < d → ∀ᶠ x in U, C (insert x s) = C s := by
  induction d generalizing c with
  | zero =>
    exact ⟨c, fun _ _ => rfl, fun s hs => (Nat.not_lt_zero s.card hs).elim⟩
  | succ d ih =>
    choose b hb using fun s : Finset ℕ => stableColor U (fun x => c (insert x s))
    obtain ⟨B, hB, hstep⟩ := ih b
    refine ⟨fun s => if s.card ≤ d then B s else c s, ?_, ?_⟩
    · intro s hs
      exact if_neg (by omega)
    · intro s hs
      have hsd : s.card ≤ d := Nat.le_of_lt_succ hs
      have fresh : ∀ᶠ x in U, x ∉ s := s.eventually_cofinite_notMem.filter_mono hU
      by_cases he : s.card = d
      · filter_upwards [fresh, hb s] with x hx hcol
        have hgt : ¬ (insert x s).card ≤ d := by
          rw [card_insert_of_notMem hx, he]
          exact Nat.not_succ_le_self _
        rw [if_neg hgt, if_pos hsd, hB s he]
        exact hcol
      · filter_upwards [fresh, hstep s (lt_of_le_of_ne hsd he)] with x hx hcol
        have hle : (insert x s).card ≤ d := by
          rw [card_insert_of_notMem hx]
          omega
        rw [if_pos hle, if_pos hsd]
        exact hcol

-- 先固定一个点，再把同色集扩充到超过该点的大小，从而控制最小元素。
private theorem largeHomogeneous {P : ℕ → Prop} (hP : ∃ᶠ x in atTop, P x)
    {r : ℕ} (d m : ℕ) (c : Finset ℕ → Fin r) :
    ∃ (H : Finset ℕ) (hH : H.Nonempty),
      (∀ p ∈ H, P p) ∧ m ≤ H.card ∧ H.min' hH < H.card ∧
      ∃ i : Fin r, ∀ t ∈ H.powersetCard d, c t = i := by
  obtain ⟨U, hu⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hP)
  have hU : (U : Filter ℕ) ≤ cofinite := by
    rw [Nat.cofinite_eq_atTop]
    exact hu.trans inf_le_left
  have hPU : ∀ᶠ x in U, P x := le_principal_iff.mp (hu.trans inf_le_right)
  obtain ⟨C, hC, hstep⟩ := coherentColors U hU d c
  let Good (S : Finset ℕ) : Prop :=
    (∀ p ∈ S, P p) ∧ ∀ t ⊆ S, t.card ≤ d → C t = C ∅
  have extend (S : Finset ℕ) (hS : Good S) : ∃ x, x ∉ S ∧ Good (insert x S) := by
    have hall : ∀ᶠ x in U, ∀ t ∈ S.powerset.filter (fun t => t.card < d),
        C (insert x t) = C t := by
      apply (eventually_all_finset _).mpr
      exact fun t ht => hstep t (mem_filter.mp ht).2
    have fresh : ∀ᶠ x in U, x ∉ S := S.eventually_cofinite_notMem.filter_mono hU
    obtain ⟨x, hx, hp, hxC⟩ := (fresh.and (hPU.and hall)).exists
    refine ⟨x, hx, (forall_mem_insert x S P).mpr ⟨hp, hS.1⟩, ?_⟩
    intro t ht hd
    by_cases hxt : x ∈ t
    · have hsub : t.erase x ⊆ S := subset_insert_iff.mp ht
      have hlt : (t.erase x).card < d := by
        have := card_erase_add_one hxt
        omega
      have h := hxC (t.erase x) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hlt⟩)
      rw [insert_erase hxt] at h
      exact h.trans (hS.2 _ hsub hlt.le)
    · exact hS.2 t ((subset_insert_iff_of_notMem hxt).mp ht) hd
  obtain ⟨x, _, hx⟩ := extend ∅ (by simp [Good])
  have grow (n : ℕ) : ∃ S : Finset ℕ, Good S ∧ x ∈ S ∧ n ≤ S.card := by
    induction n with
    | zero => exact ⟨insert x ∅, hx, mem_insert_self _ _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨S, hS, hmem, hn⟩ := ih
      obtain ⟨y, hy, hgood⟩ := extend S hS
      refine ⟨insert y S, hgood, mem_insert_of_mem hmem, ?_⟩
      rw [card_insert_of_notMem hy]
      exact Nat.succ_le_succ hn
  obtain ⟨H, hH, hmem, hsize⟩ := grow (max m (x + 1))
  obtain ⟨hm, hxlt⟩ := max_le_iff.mp hsize
  refine ⟨H, ⟨x, hmem⟩, hH.1, hm, lt_of_le_of_lt (H.min'_le x hmem) hxlt, C ∅, ?_⟩
  intro t ht
  obtain ⟨htH, htd⟩ := mem_powersetCard.mp ht
  exact (hC t htd).symm.trans (hH.2 t htH htd.le)

end OMA.S_mo_81798

open OMA.S_mo_81798

theorem OMA.solution : type_of% @OMA.S_mo_81798.main := by
  intro q a hq
  constructor
  · intro ha d r m hr
    -- 反设每个初段都有坏着色。对每个固定的 d 元集取颜色的超滤极限。
    by_contra h
    rw [not_exists] at h
    choose c hc using fun N => not_forall.mp (h N)
    let f (s : Finset ℕ) (N : ℕ) : Fin r :=
      if hs : s ∈ (Icc 1 N).powersetCard d then c N ⟨s, hs⟩ else ⟨0, hr⟩
    choose col hcol using fun s => stableColor (hyperfilter ℕ) (f s)
    obtain ⟨H, hH, hpr, hsize, hmin, i, hi⟩ :=
      largeHomogeneous (Nat.frequently_atTop_prime_and_modEq hq.ne' ha) d (max d m) col
    -- H 只有有限多个 d 元子集，故能在同一个初段同时恢复它们的颜色。
    have hlarge : ∀ᶠ N in hyperfilter ℕ, H ⊆ Icc 1 N := by
      filter_upwards [(eventually_ge_atTop (H.max' hH)).filter_mono Nat.hyperfilter_le_atTop]
        with N hN
      intro p hp
      exact mem_Icc.mpr ⟨(hpr p hp).1.pos, (H.le_max' p hp).trans hN⟩
    have heq : ∀ᶠ N in hyperfilter ℕ, ∀ s ∈ H.powersetCard d, f s N = col s :=
      (eventually_all_finset _).mpr fun s _ => hcol s
    obtain ⟨N, hN, he⟩ := (hlarge.and heq).exists
    apply hc N
    refine ⟨H, hH, hN, hpr, hsize, hmin, i, ?_⟩
    intro s hs
    have hm : s.val ∈ H.powersetCard d :=
      mem_powersetCard.mpr ⟨hs, (mem_powersetCard.mp s.property).2⟩
    have he' := (he s.val hm).trans (hi s.val hm)
    simpa only [f, dif_pos s.property] using he'
  · intro h
    -- 非互素剩余类中的素数只能是 gcd(a,q) 本身。
    obtain ⟨N, hN⟩ := h 1 1 2 (by decide)
    obtain ⟨H, _, _, hpr, hsize, _⟩ := hN (fun _ => 0)
    by_contra hnc
    have hne : a.gcd q ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hnc
    have hsingle : H ⊆ {a.gcd q} := by
      intro p hp
      obtain ⟨hpp, he⟩ := hpr p hp
      apply mem_singleton.mpr
      apply (hpp.dvd_iff_eq hne).mp
      rw [← he.gcd_eq]
      exact Nat.gcd_dvd_left _ _
    have hle : H.card ≤ 1 := card_le_one_iff_subset_singleton.mpr ⟨_, hsingle⟩
    omega
