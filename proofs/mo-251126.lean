import OMAStatements.S_mo_251126

-- If the heights h x are unbounded on B, then for some m and some cylinder part C of B the point m lies below h x on C and its
-- heights are still unbounded there (else a countable supremum bounds them). Iterating gives a code whose order is ill founded.

open Cardinal Ordinal OMA.S_mo_251126 Filter
theorem P {x α β} (h : Codes x α) (k : Codes x β) : α ≤ β := by
  obtain ⟨g, -, a, b⟩ := h
  obtain ⟨h, -, c, d⟩ := k
  have e m : x m m → g m ≤ h m := by
    refine (InvImage.wf g wellFounded_lt).induction (C := fun m => x m m → g m ≤ h m) m fun m i j => le_of_forall_lt fun δ k => ?_
    obtain ⟨n, l, rfl⟩ := a.ge (k.trans (a.le ⟨m, j, rfl⟩))
    exact (i n k l).trans_lt (lt_of_not_ge fun q => k.not_ge ((b m n).1 ((d m n).2 ⟨j, l, q⟩)).2.2)
  refine le_of_forall_lt fun δ k => ?_
  obtain ⟨n, l, rfl⟩ := a.ge k
  exact (e n l).trans_lt (c.le ⟨n, l, rfl⟩)
theorem P2 (α : CO) : ∃ x, Codes x α := by
  classical
  have : Countable (Set.Iio α.1) := by
    have := lift_lt.{0, 1}.2 (lt_omega_iff_card_lt.1 α.2)
    rw [Set.countable_coe_iff, countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal]
    simpa
  obtain ⟨e, h⟩ := exists_injective_nat (Set.Iio α.1)
  refine ⟨fun m n => m ∈ Set.range e ∧ n ∈ Set.range e ∧ e.extend (↑) 0 m ≤ e.extend Subtype.val (0 : ℕ → Ordinal.{0}) n, e.extend (↑) 0, ?_, ?_, by simp⟩ <;> simp only [decide_eq_true_eq, le_refl, and_true, and_self, Set.setOf_mem_eq]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ i
    simp_all [h.extend_apply]
    exact congrArg e (Subtype.ext i)
  · ext
    simp [← Set.range_comp, Function.extend_comp h]
theorem P3 {α h : (ℕ → ℕ) → Ordinal.{0}} {f : (ℕ → ℕ) → Real2} {G : (ℕ → ℕ) → ℕ → Ordinal.{0}} (g : ∀ x, G x '' {n | f x n n = true} = Set.Iio (α x)) {B : Set (ℕ → ℕ)} (a : ∀ x ∈ B, h x ≤ α x) (u : ∀ β < ω₁, ∃ x ∈ B, β < h x) (n : ℕ) : ∃ m, ∃ C ⊆ B, (∀ x ∈ C, ∀ y ∈ C, ∀ i < n, x i = y i) ∧ (∀ x ∈ C, f x m m ∧ G x m < h x) ∧ ∀ β < ω₁, ∃ x ∈ C, β < G x m := by
  by_contra! k
  have (p : ℕ × (Fin n → ℕ)) := k p.1 {x ∈ B | (∀ i : Fin n, x i = p.2 i) ∧ f x p.1 p.1 ∧ G x p.1 < h x} (fun _ => And.left) (fun x a y b i c => (a.2.1 ⟨i, c⟩).trans (b.2.1 ⟨i, c⟩).symm) fun x a => a.2.2
  choose b c d using this
  obtain ⟨x, i, j⟩ := u _ (iSup_lt_omega_one fun p => (isSuccLimit_omega 1).succ_lt (c p))
  obtain ⟨m, l, e⟩ := (g x).ge (j.trans_le (a x i))
  have := d (m, fun i => x i) x ⟨i, fun _ => rfl, l, e ▸ j⟩
  exact ((Order.lt_succ _).trans_le (Ordinal.le_iSup (fun p => Order.succ (b p)) (m, fun i : Fin n => x i))).not_ge (e ▸ this)
theorem P4 : ∀ X ∈ DefinableSets {A | MeasureTheory.AnalyticSet A}, ∃ β : CO, ∀ α ∈ X, α < β := by
  rintro _ ⟨A, a, b, rfl⟩
  rw [Set.mem_setOf_eq, MeasureTheory.AnalyticSet] at a
  obtain rfl | ⟨f, c, rfl⟩ := a
  · exact ⟨⟨0, omega_pos 1⟩, by simp⟩
  choose α G i g l using fun x => b (f x) ⟨x, rfl⟩
  by_contra! k
  have ⟨m, C, _, _, u, v⟩ := P3 (B := Set.univ) g (fun x _ => le_rfl) (fun β d => by
    obtain ⟨γ, ⟨_, ⟨x, rfl⟩, j⟩, e⟩ := k ⟨_, (isSuccLimit_omega 1).succ_lt d⟩
    exact ⟨x, trivial, (Order.lt_succ β).trans_le (le_trans e (P j ⟨G x, i x, g x, l x⟩))⟩) 0
  let σ := {p : Set (ℕ → ℕ) × ℕ // (∀ x ∈ p.1, f x p.2 p.2) ∧ ∀ β < ω₁, ∃ x ∈ p.1, β < G x p.2}
  have F (s : σ) n : ∃ t : σ, t.1.1 ⊆ s.1.1 ∧ (∀ x ∈ t.1.1, ∀ y ∈ t.1.1, ∀ i < n, x i = y i) ∧ ∀ x ∈ t.1.1, G x t.1.2 < G x s.1.2 := by
    have ⟨m, C, a, b, u, v⟩ := P3 g (fun x h => ((g x).le ⟨_, s.2.1 x h, rfl⟩).le) s.2.2 n
    exact ⟨⟨(C, m), fun x h => (u x h).1, v⟩, a, b, fun x h => (u x h).2⟩
  choose F p q r using F
  let s : ℕ → σ := Nat.rec ⟨(C, m), fun x h => (u x h).1, v⟩ fun n s => F s (n + 1)
  choose x y _ using fun n => (s n).2.2 0 (omega_pos 1)
  have A : Antitone fun n => (s n).1.1 := antitone_nat_of_succ_le fun n => p (s n) _
  have T : Tendsto x atTop (nhds fun i => x (i + 1) i) := tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i + 1, fun j h => q (s i) (i + 1) (x (i + 1)) (y (i + 1)) (x j) (A h (y j)) i (by omega)⟩)
  have E m n := (((continuous_apply_apply m n).comp c).tendsto _).comp T
  simp only [nhds_discrete, tendsto_pure] at E
  refine not_strictAnti_of_wellFoundedLT (fun n => G (fun i => x (i + 1) i) (s n).1.2) (strictAnti_nat_of_succ_lt fun n => ?_)
  obtain ⟨j, a, b, h⟩ := ((E (s n).1.2 (s (n + 1)).1.2).and ((E (s (n + 1)).1.2 (s n).1.2).and (eventually_ge_atTop (n + 1)))).exists
  have := r (s n) (n + 1) (x j) (A h (y j))
  have := (s n).2.1 (x j) (A (n.le_succ.trans h) (y j))
  have := (s (n + 1)).2.1 (x j) (A h (y j))
  have := l (x j)
  have := l fun i => x (i + 1) i
  simp only [Function.comp] at a b
  grind
theorem P5 (a : CO) : ∃ b, a < b := ⟨⟨_, (isSuccLimit_omega 1).succ_lt a.2⟩, Order.lt_succ a.1⟩
theorem P6 (D : Set (Set CO)) (d : Dichotomy D) (r : CO → ℕ → Bool) (h : ∀ n, {α | r α n = true} ∈ D) : (∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β) ∧ ¬ r.Injective := by
  have n n : ∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α n = r β n := by
    obtain ⟨C, a, b⟩ | ⟨C, a, b⟩ := d _ (h n)
    · exact ⟨C, a, fun x i y j => (b i).trans (b j).symm⟩
    · have b x (h : x ∈ C) := Set.disjoint_left.1 b h
      exact ⟨C, a, by simp_all⟩
  choose C a b using n
  have c := IsClub.iInter_of_countable (by simp [Ordinal.cof_Iio, aleph0_lt_aleph_one.ne']) a
  have e x (h : x ∈ ⋂ n, C n) y (k : y ∈ ⋂ n, C n) : r x = r y := funext fun n => b n _ (Set.mem_iInter.1 h n) _ (Set.mem_iInter.1 k n)
  refine ⟨⟨_, c, e⟩, fun i => ?_⟩
  obtain ⟨x, k, -⟩ := c.isCofinal ⟨0, omega_pos 1⟩
  obtain ⟨y, l⟩ := P5 x
  obtain ⟨z, m, o⟩ := c.isCofinal y
  exact (l.trans_le o).ne (i (e x k z m))
theorem OMA.solution : type_of% @OMA.S_mo_251126.main := by
  refine ⟨P4, fun X h => ?_, P6, fun h => ?_⟩
  · obtain ⟨b, c⟩ := P4 X h
    refine .inr ⟨.Ici b, ⟨fun d e ⟨x, f⟩ _ a h => (e f).trans (h.1 f), fun a => ⟨max a b, Set.mem_Ici.2 (le_max_right ..), le_max_left ..⟩⟩, Set.disjoint_left.2 fun a h k => (c a k).not_ge h⟩
  · choose c k using P2
    refine (P6 _ h (fun α n => c α n.unpair.1 n.unpair.2) fun n => ⟨{x | ∃ α : CO, c α n.unpair.1 n.unpair.2 ∧ Codes x α}, trivial, fun x ⟨α, _, h⟩ => ⟨α, h⟩, ?_⟩).2 fun α β e => ?_
    · ext α
      refine ⟨fun h => ⟨_, ⟨α, h, k α⟩, k α⟩, fun ⟨x, ⟨β, h, i⟩, j⟩ => ?_⟩
      rwa [show α = β from Subtype.ext ((P j i).antisymm (P i j))]
    · have : c α = c β := by
        ext m n
        simpa using congr($e (m.pair n))
      exact Subtype.ext ((P (k α) (this ▸ k β)).antisymm (P (k β) (this ▸ k α)))
