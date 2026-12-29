import OMAStatements.S_mo_453264

section
open OMA.S_mo_453264 Ordinal

def Term.sb (s : ℕ → Term) : Term → Term
  | .var n => s n
  | .zero => .zero
  | .one => .one
  | .add t u => .add (Term.sb s t) (Term.sb s u)
  | .mul t u => .mul (Term.sb s t) (Term.sb s u)

def liftS (s : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | n + 1 => Term.sb (fun m => .var (m + 1)) (s n)

def Form.map (m : Term → Form) : (ℕ → Term) → Form → Form
  | s, .eq t u => .eq (Term.sb s t) (Term.sb s u)
  | s, .lt t u => .lt (Term.sb s t) (Term.sb s u)
  | s, .mem t => m (Term.sb s t)
  | s, .neg p => .neg (Form.map m s p)
  | s, .conj p q => .conj (Form.map m s p) (Form.map m s q)
  | s, .ex p => .ex (Form.map m (liftS s) p)

lemma val_sb (s : ℕ → Term) (e : ℕ → ℝ) (t : Term) :
    (Term.sb s t).val e = t.val (fun n => (s n).val e) := by
  induction t <;> simp [Term.sb, Term.val, *]

lemma val_lift (s : ℕ → Term) (e : ℕ → ℝ) (x : ℝ) :
    (fun n => (liftS s n).val (cons x e)) = cons x (fun n => (s n).val e) := by
  funext n
  cases n <;> simp [liftS, val_sb, Term.val, cons]

lemma sat_map {A B : Set ℝ} {m : Term → Form} (h : ∀ t e, Sat A (m t) e ↔ t.val e ∈ B) (p : Form) :
    ∀ s e, Sat A (Form.map m s p) e ↔ Sat B p (fun n => (s n).val e) := by
  induction p <;> intros <;> simp only [Form.map, Sat, val_sb, val_lift, *]

def R (x y : ℝ) : Prop := 0 < y ∧ y < 1 ∧ x * y + 1 = x * y * y + y + y

lemma R_lt {x x' y y' : ℝ} (h : R x y) (h' : R x' y') : x < x' ↔ y < y' := by
  obtain ⟨y0, y1, e⟩ := h
  obtain ⟨y0', y1', e'⟩ := h'
  have := sub_pos.2 y1
  have := sub_pos.2 y1'
  rw [← sub_pos, ← mul_pos_iff_of_pos_right (show 0 < y * (1 - y) * (y' * (1 - y')) by positivity),
    show (x' - x) * (y * (1 - y) * (y' * (1 - y'))) = (y' - y) * (y * y' + (1 - y) * (1 - y')) by
      linear_combination (y * (1 - y)) * e' - (y' * (1 - y')) * e,
    mul_pos_iff_of_pos_right (show 0 < y * y' + (1 - y) * (1 - y') by positivity), sub_pos]

noncomputable def g (x : ℝ) : ℝ := 2 / (2 - x + √(x ^ 2 + 4))

lemma g_spec (x : ℝ) : R x (g x) := by
  have := Real.lt_sqrt_of_sq_lt (show x ^ 2 < x ^ 2 + 4 by linarith)
  have d : 0 < 2 - x + √(x ^ 2 + 4) := by linarith
  refine ⟨div_pos two_pos d, (div_lt_one d).2 (by linarith), ?_⟩
  unfold g
  field_simp
  linear_combination Real.sq_sqrt (show 0 ≤ x ^ 2 + 4 by positivity)

lemma g_mono : StrictMono g := fun _ _ h => (R_lt (g_spec _) (g_spec _)).1 h

def v (n : ℕ) : Term := .var n
def disj (p q : Form) : Form := .neg (.conj (.neg p) (.neg q))
lemma sat_disj {A p q e} : Sat A (disj p q) e ↔ Sat A p e ∨ Sat A q e := or_iff_not_and_not.symm
def at_ (i : ℕ) (p : Form) : Form := Form.map .mem (fun _ => v i) p
lemma sat_at (A : Set ℝ) (i : ℕ) (p : Form) (e : ℕ → ℝ) : Sat A (at_ i p) e ↔ e i ∈ defines p A :=
  sat_map (fun _ _ => .rfl) p _ e

/- var 1 = g (var 0) -/
def G : Form := .conj (.lt .zero (v 1)) (.conj (.lt (v 1) .one)
  (.eq (.add (.mul (v 0) (v 1)) .one) (.add (.add (.mul (.mul (v 0) (v 1)) (v 1)) (v 1)) (v 1))))
lemma sat_G (A : Set ℝ) (e : ℕ → ℝ) : Sat A G e ↔ e 1 = g (e 0) := by
  show R (e 0) (e 1) ↔ _
  exact ⟨fun h => le_antisymm (not_lt.1 fun k => ((R_lt (g_spec _) h).2 k).false)
    (not_lt.1 fun k => ((R_lt h (g_spec _)).2 k).false), fun h => h ▸ g_spec _⟩

def compF (p : Form) : Form := .ex (.conj (at_ 0 p) G)
lemma sat_comp {A p e} : Sat A (compF p) e ↔ e 0 ∈ g '' defines p A := by
  simp [compF, Sat, sat_at, sat_G, cons, eq_comm]

lemma of_hasType {S : Set ℝ} {a : Ordinal.{0}} : HasType S a → ∃ _ : WellFoundedLT S, typeLT S = a
  | ⟨f⟩ => by
    have := f.symm.strictMono.wellFoundedLT
    exact ⟨this, f.toRelIsoLT.ordinalType_congr.symm.trans (type_toType a)⟩

lemma hasType_of_strictMono {X : Type} [LinearOrder X] [WellFoundedLT X] {a : Ordinal.{0}}
    (ha : typeLT X = a) {S : Set ℝ} (f : X → ℝ) (hf : StrictMono f) (hS : Set.range f = S) :
    HasType S a := by
  subst ha hS
  obtain ⟨e⟩ := type_eq.1 (type_toType (typeLT X))
  exact ⟨(OrderIso.ofRelIsoLT e).trans (hf.orderIso f)⟩

lemma ord_id : Ordinator (fun a => a) := ⟨.mem (v 0), fun _ _ h => h⟩

lemma ord_comp {F H} : Ordinator F → Ordinator H → Ordinator (fun a => F (H a))
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨Form.map (fun t => Form.map .mem (fun _ => t) q) .var p, fun a A h => by
    have e : defines (Form.map (fun t => Form.map .mem (fun _ => t) q) .var p) A = defines p (defines q A) :=
      Set.ext fun _ => sat_map (fun _ e => sat_map (fun _ _ => .rfl) q _ e) p _ _
    rw [e]
    exact hp _ _ (hq _ _ h)⟩

lemma ord_add {F H} (hF : Ordinator F) (hH : Ordinator H) : Ordinator (fun a => F a + H a) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hH
  refine ⟨disj (compF p) (.ex (.conj (compF q) (.eq (v 1) (.add (v 0) .one)))), fun a A h => ?_⟩
  obtain ⟨_, t1⟩ := of_hasType (hp a A h)
  obtain ⟨_, t2⟩ := of_hasType (hq a A h)
  have : WellFoundedLT (defines p A ⊕ₗ defines q A) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  refine hasType_of_strictMono (X := defines p A ⊕ₗ defines q A)
    ((type_sum_lex _ _).trans (by rw [t1, t2]))
    (fun z => Sum.elim (fun b : defines p A => g b) (fun c : defines q A => g c + 1) (ofLex z)) ?_ ?_
  · rintro x y (h | h | ⟨b, c⟩)
    exacts [g_mono h, add_lt_add_left (g_mono h) 1,
      show g b < g c + 1 by linarith [(g_spec b).2.1, (g_spec c).1]]
  · ext z
    refine Iff.trans ?_ sat_disj.symm
    simp [Sat, sat_comp, cons, v, Term.val, Lex.exists, Sum.exists, eq_comm]

lemma ord_const (m : ℕ) : Ordinator (fun _ => (m : Ordinal.{0})) := by
  induction m with
  | zero =>
    refine ⟨.lt .zero .zero, fun _ A _ => ?_⟩
    have : IsEmpty (defines (.lt .zero .zero) A) := ⟨fun x => lt_irrefl (0 : ℝ) x.2⟩
    rw [Nat.cast_zero]
    exact ⟨.ofIsEmpty _ _⟩
  | succ m ih =>
    simp only [Nat.cast_succ]
    refine ord_add (H := fun _ => 1) ih ⟨.eq (v 0) .zero, fun _ A _ => ?_⟩
    have : Unique (defines (.eq (v 0) .zero) A) := Set.uniqueSingleton 0
    exact ⟨.ofUnique _ _⟩

def sent (p : Form) : Form := disj (compF p) (.eq (v 0) .one)

/- variables inside the three quantifiers: 0 is d, 1 is b', 2 is b, 3 and above is the point z -/
def mulF (p q : Form) : Form :=
  .ex (.ex (.ex
    (.conj (at_ 2 (compF p))
    (.conj (at_ 1 (sent p))
    (.conj (.lt (v 2) (v 1))
    (.conj (.neg (.ex (.conj (at_ 0 (sent p)) (.conj (.lt (v 3) (v 0)) (.lt (v 0) (v 2))))))
    (.conj (compF q)
      (.eq (.add (v 3) (.mul (v 2) (v 0))) (.add (v 2) (.mul (v 1) (v 0))))
    )))))))

lemma ord_mul {F H} (hF : Ordinator F) (hH : Ordinator H) : Ordinator (fun a => F a * H a) := by
  obtain ⟨q, hq⟩ := hF
  obtain ⟨p, hp⟩ := hH
  refine ⟨mulF p q, fun a A h => ?_⟩
  obtain ⟨_, t1⟩ := of_hasType (hp a A h)
  obtain ⟨_, t2⟩ := of_hasType (hq a A h)
  let k : WithTop (defines p A) → ℝ := WithTop.recTopCoe 1 fun b => g b
  have hk : StrictMono k :=
    WithTop.strictMono_iff.2 ⟨g_mono.comp (Subtype.strictMono_coe _), fun _ => (g_spec _).2.1⟩
  let := SuccOrder.ofLinearWellFoundedLT (WithTop (defines p A))
  have cov (b : defines p A) : (b : WithTop (defines p A)) ⋖ Order.succ ↑b :=
    Order.covBy_succ_of_not_isMax (not_isMax_iff.2 ⟨⊤, WithTop.coe_lt_top _⟩)
  have d0 (b : defines p A) : 0 < k (Order.succ ↑b) - g b := sub_pos.2 (hk (cov b).lt)
  refine hasType_of_strictMono (X := defines p A ×ₗ defines q A)
    ((type_prod_lex _ _).trans (by rw [t1, t2]))
    (fun x => g (ofLex x).1 + (k (Order.succ ↑(ofLex x).1) - g (ofLex x).1) * g (ofLex x).2) ?_ ?_
  · intro x y hxy
    rcases Prod.Lex.lt_iff.1 hxy with h | ⟨h, h'⟩
    · have : k (Order.succ ↑(ofLex x).1) ≤ g (ofLex y).1 :=
        hk.monotone (Order.succ_le_of_lt (WithTop.coe_lt_coe.2 h))
      have := mul_lt_of_lt_one_right (d0 (ofLex x).1) (g_spec (ofLex x).2).2.1
      have := mul_pos (d0 (ofLex y).1) (g_spec (ofLex y).2).1
      linarith
    · have := mul_lt_mul_of_pos_left (g_mono h') (d0 (ofLex y).1)
      simp only [h]
      linarith
  · have S : defines (sent p) A = Set.range k := Set.ext fun z => sat_disj.trans (by
      simp [Sat, sat_comp, v, Term.val, WithTop.exists, k, eq_comm, or_comm])
    ext z
    show _ ↔ Sat A (mulF p q) (fun _ => z)
    simp only [mulF, Sat, sat_at, sat_comp, cons, v, Term.val, show defines (compF p) A = g '' defines p A from Set.ext fun _ => sat_comp, S]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, _, _, ⟨_, (ofLex x).1.2, rfl⟩, ⟨Order.succ ↑(ofLex x).1, rfl⟩, hk (cov _).lt,
        fun ⟨_, ⟨d, rfl⟩, h1, h2⟩ => (cov (ofLex x).1).2 (hk.lt_iff_lt.1 h1) (hk.lt_iff_lt.1 h2),
        ⟨_, (ofLex x).2.2, rfl⟩, by ring⟩
    · rintro ⟨_, _, _, ⟨x, hx, rfl⟩, ⟨d, rfl⟩, h1, h2, ⟨y, hy, rfl⟩, he⟩
      have : ((⟨x, hx⟩ : defines p A) : WithTop (defines p A)) ⋖ d :=
        ⟨hk.lt_iff_lt.1 h1, fun c h3 h4 => h2 ⟨_, ⟨c, rfl⟩, hk h3, hk h4⟩⟩
      obtain rfl := (cov _).unique_right this
      refine ⟨toLex (⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
      simp only [ofLex_toLex]
      linear_combination -he

lemma ord_pow (n : ℕ) : Ordinator (fun a => a ^ n) := by
  induction n with
  | zero => simpa using ord_const 1
  | succ n ih => simpa only [pow_succ] using ord_mul ih ord_id

noncomputable def P (o a : Ordinal.{0}) : Ordinal.{0} :=
  (CNF omega0 o).foldr (fun x r => a ^ x.1 * x.2 + r) 0

lemma P_ne {o : Ordinal.{0}} (h : o ≠ 0) (a) : P o a =
    a ^ log omega0 o * (o / omega0 ^ log omega0 o) + P (o % omega0 ^ log omega0 o) a := by
  simp [P, CNF.ne_zero h]

lemma P_main (o : Ordinal.{0}) : o < omega0 ^ (omega0 : Ordinal.{0}) → Ordinator (P o) ∧
    ∀ a, omega0 ≤ a → (∀ e : Ordinal, o < omega0 ^ e → P o a < a ^ e) ∧ ∀ o' < o, P o' a < P o a := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro ho
    rcases eq_or_ne o 0 with rfl | h0
    · have : P 0 = fun _ => ((0 : ℕ) : Ordinal) := by
        funext a
        simp [P]
      refine ⟨this ▸ ord_const 0, fun a ha => ⟨fun _ _ => ?_, fun _ h => absurd h not_lt_zero⟩⟩
      simpa [this] using opow_pos _ (omega0_pos.trans_le ha)
    · have hr := mod_opow_log_lt_self omega0 h0
      have IH := ih _ hr (hr.trans ho)
      have om (x : Ordinal.{0}) : x % omega0 ^ log omega0 o < omega0 ^ log omega0 o :=
        mod_lt _ (opow_ne_zero _ omega0_ne_zero)
      obtain ⟨n, hn⟩ := lt_omega0.1 ((lt_opow_iff_log_lt one_lt_omega0 h0).1 ho)
      obtain ⟨k, hk⟩ := lt_omega0.1 (div_opow_log_lt o one_lt_omega0)
      refine ⟨?_, fun a ha => ⟨fun e he => ?_, fun o' h => ?_⟩⟩
      · have : P o = fun a => a ^ n * (k : Ordinal) + P (o % omega0 ^ log omega0 o) a := by
          funext a
          rw [P_ne h0, hk, hn, opow_natCast]
        rw [this]
        exact ord_add (ord_mul (ord_pow n) (ord_const k)) IH.1
      · refine lt_of_lt_of_le (b := a ^ log omega0 o * (o / omega0 ^ log omega0 o + 1)) ?_
          (le_trans ?_ (opow_le_opow_right (omega0_pos.trans_le ha)
            (Order.succ_le_of_lt ((lt_opow_iff_log_lt one_lt_omega0 h0).1 he))))
        · rw [P_ne h0, mul_add_one]
          exact add_lt_add_right ((IH.2 a ha).1 _ (om o)) _
        · rw [opow_succ]
          exact mul_le_mul_right ((Order.add_one_le_of_lt (div_opow_log_lt o one_lt_omega0)).trans ha) _
      · rw [P_ne h0 a]
        rcases lt_or_ge o' (omega0 ^ log omega0 o) with h' | h'
        · exact (((ih _ h (h.trans ho)).2 a ha).1 _ h').trans_le
            ((le_mul_left _ (div_opow_log_pos _ h0)).trans le_self_add)
        · have L : log omega0 o' = log omega0 o :=
            le_antisymm (log_mono_right _ h.le) (le_log_of_opow_le one_lt_omega0 h')
          have r : o' % omega0 ^ log omega0 o < o := (mod_le _ _).trans_lt h
          have q : o' / omega0 ^ log omega0 o ≤ o / omega0 ^ log omega0 o :=
            (mul_le_iff_le_div (opow_ne_zero _ omega0_ne_zero)).1 ((mul_div_le _ _).trans h.le)
          rw [P_ne (ne_of_gt ((opow_pos _ omega0_pos).trans_le h')), L]
          rcases q.lt_or_eq with q | q
          · refine lt_of_lt_of_le (add_lt_add_right (((ih _ r (r.trans ho)).2 a ha).1 _ (om o')) _) ?_
            rw [← mul_add_one]
            exact (mul_le_mul_right (Order.add_one_le_of_lt q) _).trans le_self_add
          · rw [q]
            refine add_lt_add_right ((IH.2 a ha).2 _ ?_) _
            have := (div_add_mod o' (omega0 ^ log omega0 o)).trans_lt
              (h.trans_eq (div_add_mod o (omega0 ^ log omega0 o)).symm)
            rw [q] at this
            exact (add_lt_add_iff_left _).1 this

theorem OMA.solution : type_of% @OMA.S_mo_453264.main := by
  refine ⟨fun a ha => ?_, ord_id, ord_const, fun F G => ord_add, fun F G => ord_mul, fun F G => ord_comp,
    ord_pow, P, fun o ho => (P_main o ho).1, fun o o' h h' a ha => ((P_main o' h').2 a ha).2 o h⟩
  have : Countable a.ToType := by
    rwa [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, ← Cardinal.lt_aleph_one_iff,
      ← Cardinal.lt_omega_iff_card_lt]
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense a.ToType ℝ
  exact ⟨_, ⟨f.strictMono.orderIso f⟩⟩

end
