import OMAStatements.S_mo_487284

section

open OMA.S_mo_487284 Cardinal Ordinal ZFSet

noncomputable abbrev o (x : Ordinal) := x.toZFSet

/-! ### Derived connectives -/

def fI (p q : Fm) : Fm := .neg (.and p (.neg q))

def fE (p : Fm) : Fm := .neg (.all (.neg p))

def fQ (p q : Fm) : Fm := .and (fI p q) (fI q p)

/-- The variable 0 is an ordinal. -/
def fO : Fm := .and (.ball 0 (.ball 0 (.mem 0 2))) (.ball 0 (.ball 0 (.ball 0 (.mem 0 2))))

variable {M R : Set ZFSet} {v : ℕ → ZFSet} {x y : ZFSet} {k : Ordinal}

lemma cons_mem (hx : x ∈ M) (hv : ∀ n, v n ∈ M) : ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

lemma sat_fQ {p q : Fm} : Sat M R (fQ p q) v ↔ (Sat M R p v ↔ Sat M R q v) := by simp [fQ, fI, Sat, iff_def]

/-- Formulas with bounded quantifiers are absolute for transitive classes. -/
lemma abs0 (hM : Trans M) (p : Fm) (h : D0 p) (v) (hv : ∀ n, v n ∈ M) :
    Sat M R p v ↔ Sat Set.univ ∅ p v := by
  induction p generalizing v with
  | ball j p ih =>
    exact ⟨fun h1 x _ hx => (ih h _ (cons_mem (hM _ (hv j) x hx) hv)).1 (h1 x (hM _ (hv j) x hx) hx),
      fun h1 x hxM hx => (ih h _ (cons_mem hxM hv)).2 (h1 x trivial hx)⟩
  | _ => simp_all [Sat, D0]

lemma sat_fO {a : ZFSet} (hM : Trans M) (ha : a ∈ M) : Sat M R fO (cons a v) ↔ a.IsOrdinal :=
  (abs0 (R := R) hM fO ⟨trivial, trivial⟩ (fun _ => a) fun _ => ha).trans
    ⟨fun h => ⟨fun y h1 z h2 => h.1 y trivial h1 z trivial h2, fun h3 h2 h1 => h.2 _ trivial h1 _ trivial h2 _ trivial h3⟩,
      fun h => ⟨fun _ _ h1 _ _ h2 => h.mem_trans h2 h1, fun _ _ h1 _ _ h2 _ _ h3 => (h.mem h1).mem_trans h3 h2⟩⟩

lemma ext_mem (hM : Trans M) (hx : x ∈ M) (hy : y ∈ M) (h : ∀ z ∈ M, (z ∈ x ↔ z ∈ y)) : x = y :=
  ZFSet.ext fun z => ⟨fun hz => (h z (hM x hx z hz)).1 hz, fun hz => (h z (hM y hy z hz)).2 hz⟩

lemma inter_r : x ∩ y ⊆ y := fun _ h => (mem_inter.1 h).2

lemma vk_trans : Trans (Vk k) := fun _ hx _ hy => (rank_lt_of_mem hy).trans hx

lemma vk_mono (h : x ⊆ y) (hy : y ∈ Vk k) : x ∈ Vk k := (rank_mono h).trans_lt hy

/-- No fresh subsets. -/
theorem no_fresh (hE : Extension k) (hs : LocallySigma1 M k) {A : ZFSet} (hA : A ⊆ o k)
    (h : ∀ a < k, A ∩ o a ∈ M) : A ∈ M := by
  obtain ⟨p, hp, q, hq, h1, h2⟩ := hs
  have hk : ∀ z ∈ o k, z ∈ Vk k := fun z hz => (rank_lt_of_mem hz).trans_eq (rank_toZFSet k)
  obtain ⟨X, S, hX, hVX, hkX, he⟩ := hE A fun z hz => hk z (hA hz)
  have hR : ∀ z ∈ Vk k, (z ∈ A ↔ z ∈ S) := fun z hz => he (.pred 0) (fun _ => z) fun _ => hz
  have h3 := (he (.and (.all (fE (.all (fQ (.mem 0 1) (.and (.pred 0) (.mem 0 2))))))
      (.all (fI (fE (.and fO (.all (fQ (.mem 0 2) (.and (.pred 0) (.mem 0 1)))))) (fE p))))
      (fun _ => q) fun _ => hq).1
    ⟨fun a ha hne => hne (A ∩ a) (vk_mono inter_r ha) fun _ _ => sat_fQ.2 mem_inter,
      fun x hx hn => hn.2 fun hw => hn.1 fun a ha hs => by
        have e : x = A ∩ a := ext_mem vk_trans hx (vk_mono inter_r ha) fun z hz =>
          (sat_fQ.1 (hs.2 z hz)).trans mem_inter.symm
        obtain ⟨w, hw', h4⟩ := h2 x (by rw [e, ← ((sat_fO vk_trans ha).1 hs.1).toZFSet_rank_eq]; exact h _ ha) hx
        exact hw w hw' ((abs0 vk_trans p hp _ (cons_mem hw' (cons_mem hx fun _ => hq))).2 h4)⟩
  by_contra hn
  refine h3.1 (o k) hkX fun x hx hs => ?_
  have e : x = A := by
    ext z
    refine ⟨fun hz => ?_, fun hz => (sat_fQ.1 (hs z (hVX (hk z (hA hz))))).2 ⟨(hR z (hk z (hA hz))).1 hz, hA hz⟩⟩
    have h4 := (sat_fQ.1 (hs z (hX x hx z hz))).1 hz
    exact (hR z (hk z h4.2)).2 h4.1
  refine h3.2 x hx ⟨fun hne => hne (o k) hkX ⟨(sat_fO hX hkX).2 (isOrdinal_toZFSet k), hs⟩,
    fun hpe => hpe fun w hw h5 => hn (e ▸ h1 x w ((abs0 hX p hp _ (cons_mem hw (cons_mem hx fun _ => hVX hq))).1 h5))⟩

/-- The branch property in the universe. -/
theorem branch (hk : Order.IsSuccLimit k) (hE : Extension k) : BranchIn Set.univ k := by
  intro T _ hT
  have r : ∀ a, ∀ y ⊆ o a, (insert (o a) y).rank = Order.succ a := fun a y hy => by
    rw [rank_insert, rank_toZFSet, max_eq_left]
    exact (rank_mono hy).trans (by simp)
  have hV : ∀ a < k, ∀ x, insert (o a) (x ∩ o a) ∈ Vk k := fun a ha _ => (r a _ inter_r).trans_lt (hk.succ_lt ha)
  have hm : ∀ z x y : ZFSet, z ∈ insert y (x ∩ y) ↔ ¬(¬z = y ∧ ¬(z ∈ x ∧ z ∈ y)) := fun _ _ _ => by
    simp [or_iff_not_imp_left]
  obtain ⟨X, S, hX, hVX, hkX, he⟩ := hE {q | q ∈ Vk k ∧ ∃ a, ∃ y ⊆ o a, pair (o a) y ∈ T ∧ q = insert (o a) y}
    fun _ h => h.1
  have h3 := (he (.all (fI fO (fE (.ball 1 (fE (.and (.pred 0) (.all (fQ (.mem 0 1)
      (fI (.neg (.eq 0 2)) (.and (.mem 0 3) (.mem 0 2))))))))))) (fun _ => ∅) fun _ => by simpa [Vk] using hk.bot_lt).1
    fun a ha hn => hn.2 fun hne => by
      obtain ⟨c, rfl⟩ := isOrdinal_iff_mem_range_toZFSet.1 ((sat_fO vk_trans ha).1 hn.1)
      have hc : c < k := by simpa [Vk] using ha
      obtain ⟨x, hx, h1⟩ := hT.1 c hc
      refine hne x (vk_mono hx ha) fun b _ hb h4 => ?_
      obtain ⟨d, hd, rfl⟩ := mem_toZFSet_iff.1 hb
      have hq := hV d (hd.trans hc) x
      exact h4 _ hq ⟨⟨hq, d, _, inter_r, hT.2 c hc d hd x hx h1, rfl⟩, fun _ _ => sat_fQ.2 (hm _ _ _)⟩
  by_contra hn
  refine h3 (o k) hkX ⟨(sat_fO hX hkX).2 (isOrdinal_toZFSet k),
    fun hne => hne fun x _ h5 => hn ⟨x ∩ o k, trivial, inter_r, fun a ha => ?_⟩⟩
  have haV := hV a ha x
  rw [show x ∩ o k ∩ o a = x ∩ o a by ext; simp; exact fun h _ => toZFSet_monotone ha.le h]
  by_contra hn2
  refine h5 (o a) (hVX ((rank_toZFSet a).trans_lt ha)) (toZFSet_mem_toZFSet_iff.2 ha) fun q hq h6 => hn2 ?_
  obtain rfl := ext_mem hX hq (hVX haV) fun z hz => (sat_fQ.1 (h6.2 z hz)).trans (hm _ _ _).symm
  obtain ⟨-, b, y, hy, hT', e⟩ := (he (.pred 0) (fun _ => _) fun _ => haV).2 h6.1
  dsimp at e
  obtain rfl : a = b := Order.succ_injective (by rw [← r a _ inter_r, ← r b y hy, e])
  have t : ∀ y ⊆ o a, insert (o a) y ∩ o a = y := fun y hy => ZFSet.ext fun w => by
    rw [mem_inter, mem_insert_iff]
    exact ⟨fun h => h.1.resolve_left fun e => mem_irrefl _ (e ▸ h.2), fun h => ⟨.inr h, hy h⟩⟩
  obtain rfl : y = x ∩ o a := by rw [← t y hy, ← e, t _ inter_r]
  exact hT'

theorem OMA.solution : type_of% @OMA.S_mo_487284.main := by
  intro c _ hr hs
  have hk := isSuccLimit_ord hr.aleph0_le
  refine ⟨fun M _ => ⟨fun n hn F _ hF => ⟨⨆ x : Set.Iio n, F x + 1, lift_iSup_add_one_lt_of_lt_cof
      (by simpa [hr.lift.cof_ord, ← lift_card] using lt_ord.1 hn) (fun x => hF _ x.2),
      fun x hx => lt_iSup_add_one (fun x : Set.Iio n => F x) ⟨x, hx⟩⟩, ?_⟩,
    fun hE => ⟨branch hk hE, fun M hM hs1 => ⟨fun _ => no_fresh hE hs1, fun T hTM hT => ?_⟩⟩⟩
  · rintro n hn ⟨f, _, h1, h2⟩
    choose x _ hx1 hx2 using fun b : Set.Iio c.ord => h2 b.1 b.2
    refine (hs _ (lt_ord.1 hn)).not_ge (lift_le.1 ?_)
    simpa [cardinalMk_coe_sort, -mem_powerset] using
      mk_le_of_injective (f := fun b => (⟨x b, mem_powerset.2 (hx1 b)⟩ : powerset (o n))) fun b b' h =>
        Subtype.ext (toZFSet_injective (h1 (x b') _ _ (Subtype.mk.inj h ▸ hx2 b) (hx2 b')))
  · obtain ⟨B, -, hB, h1⟩ := branch hk hE T trivial hT
    exact ⟨B, no_fresh hE hs1 hB fun a ha => hM _ (hM _ (hM _ hTM _ (h1 a ha)) {o a, B ∩ o a} (by simp [pair])) _ (by simp),
      hB, h1⟩

end
