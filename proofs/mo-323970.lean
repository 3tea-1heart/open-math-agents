import OMAStatements.S_mo_323970

open OMA.S_mo_323970 Order

namespace OMA.P323970

/-! ### Module A: definability tools and the basic theory of the levels -/

def ren : {m n : ℕ} → (Fin m → Fin n) → Fml m → Fml n
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .neg φ => .neg (ren f φ)
  | _, _, f, .and φ ψ => .and (ren f φ) (ren f ψ)
  | _, _, f, .ball j φ => .ball (f j) (ren (Fin.cons 0 (fun i => (f i).succ)) φ)
  | _, _, f, .ex φ => .ex (ren (Fin.cons 0 (fun i => (f i).succ)) φ)

theorem cons_comp_lift {m n : ℕ} (f : Fin m → Fin n) (x : ZFSet.{0}) (v : Fin n → ZFSet.{0}) :
    (Fin.cons x v : Fin (n + 1) → ZFSet.{0}) ∘
      (Fin.cons 0 (fun i => (f i).succ) : Fin (m + 1) → Fin (n + 1)) =
      (Fin.cons x (v ∘ f) : Fin (m + 1) → ZFSet.{0}) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem sat_ren (X : Set ZFSet.{0}) {m : ℕ} (φ : Fml m) :
    ∀ {n : ℕ} (f : Fin m → Fin n) (v : Fin n → ZFSet.{0}),
      Sat X (ren f φ) v ↔ Sat X φ (v ∘ f) := by
  induction φ with
  | mem i j => intro n f v; simp [ren, Sat]
  | eq i j => intro n f v; simp [ren, Sat]
  | neg φ ih => intro n f v; simp [ren, Sat, ih]
  | and φ ψ ih1 ih2 => intro n f v; simp [ren, Sat, ih1, ih2]
  | ball j φ ih => intro n f v; simp only [ren, Sat, ih, cons_comp_lift, Function.comp_apply]
  | ex φ ih => intro n f v; simp only [ren, Sat, ih, cons_comp_lift]

theorem delta0_ren {m : ℕ} (φ : Fml m) :
    ∀ {n : ℕ} (f : Fin m → Fin n), IsDelta0 φ → IsDelta0 (ren f φ) := by
  induction φ with
  | mem i j => intro n f h; trivial
  | eq i j => intro n f h; trivial
  | neg φ ih => intro n f h; exact ih f h
  | and φ ψ ih1 ih2 => intro n f h; exact ⟨ih1 f h.1, ih2 f h.2⟩
  | ball j φ ih => intro n f h; exact ih _ h
  | ex φ ih => intro n f h; exact h.elim

/-- transitive classes -/
def Trn (X : Set ZFSet.{0}) : Prop := ∀ x ∈ X, ∀ y ∈ x, y ∈ X

/-- absolutely Delta0-definable relations with variables indexed by any type -/
def D0 {ι : Type} (R : (ι → ZFSet.{0}) → Prop) : Prop :=
  ∃ (n : ℕ) (g : Fin n → ι) (φ : Fml n), IsDelta0 φ ∧
    ∀ X : Set ZFSet.{0}, Trn X → ∀ v : ι → ZFSet.{0}, (∀ i, v i ∈ X) → (Sat X φ (v ∘ g) ↔ R v)

namespace D0
variable {ι κ : Type}

theorem congr {R S : (ι → ZFSet.{0}) → Prop} (h : D0 R) (e : ∀ v, S v ↔ R v) : D0 S := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  exact ⟨n, g, φ, h1, fun X hX v hv => (h2 X hX v hv).trans (e v).symm⟩

theorem mem (i j : ι) : D0 (fun v : ι → ZFSet.{0} => v i ∈ v j) :=
  ⟨2, ![i, j], .mem 0 1, trivial, fun X _ v _ => by simp [Sat]⟩

theorem eq (i j : ι) : D0 (fun v : ι → ZFSet.{0} => v i = v j) :=
  ⟨2, ![i, j], .eq 0 1, trivial, fun X _ v _ => by simp [Sat]⟩

theorem not {R : (ι → ZFSet.{0}) → Prop} (h : D0 R) : D0 (fun v => ¬ R v) := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  exact ⟨n, g, .neg φ, h1, fun X hX v hv => not_congr (h2 X hX v hv)⟩

theorem and {R S : (ι → ZFSet.{0}) → Prop} (h : D0 R) (h' : D0 S) : D0 (fun v => R v ∧ S v) := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  obtain ⟨n', g', φ', h1', h2'⟩ := h'
  refine ⟨n + n', Fin.append g g', .and (ren (Fin.castAdd n') φ) (ren (Fin.natAdd n) φ'),
    ⟨delta0_ren _ _ h1, delta0_ren _ _ h1'⟩, fun X hX v hv => ?_⟩
  simp only [Sat, sat_ren]
  rw [← h2 X hX v hv, ← h2' X hX v hv]
  refine and_congr (iff_of_eq ?_) (iff_of_eq ?_)
  · congr 1; funext i; simp
  · congr 1; funext i; simp

theorem or {R S : (ι → ZFSet.{0}) → Prop} (h : D0 R) (h' : D0 S) : D0 (fun v => R v ∨ S v) :=
  (h.not.and h'.not).not.congr (fun v => by tauto)

theorem imp {R S : (ι → ZFSet.{0}) → Prop} (h : D0 R) (h' : D0 S) : D0 (fun v => R v → S v) :=
  (h.and h'.not).not.congr (fun v => by tauto)

theorem iff {R S : (ι → ZFSet.{0}) → Prop} (h : D0 R) (h' : D0 S) : D0 (fun v => R v ↔ S v) :=
  ((h.imp h').and (h'.imp h)).congr (fun v => by tauto)

theorem comap {R : (ι → ZFSet.{0}) → Prop} (h : D0 R) (f : ι → κ) :
    D0 (fun v : κ → ZFSet.{0} => R (fun i => v (f i))) := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  exact ⟨n, f ∘ g, φ, h1, fun X hX v hv => h2 X hX (fun i => v (f i)) (fun i => hv _)⟩

/-- extend an assignment -/
def ext (x : ZFSet.{0}) (v : ι → ZFSet.{0}) : Option ι → ZFSet.{0} := fun o => o.elim x v

@[simp] theorem ext_none (x : ZFSet.{0}) (v : ι → ZFSet.{0}) : ext x v none = x := rfl
@[simp] theorem ext_some (x : ZFSet.{0}) (v : ι → ZFSet.{0}) (i : ι) : ext x v (some i) = v i := rfl

theorem ball (j : ι) {R : ZFSet.{0} → (ι → ZFSet.{0}) → Prop}
    (h : D0 (fun w : Option ι → ZFSet.{0} => R (w none) (fun i => w (some i)))) :
    D0 (fun v => ∀ x ∈ v j, R x v) := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  refine ⟨n + 1, Fin.cons j (fun a => (g a).getD j),
    .ball 0 (ren (fun a => if g a = none then 0 else a.succ.succ) φ), delta0_ren _ _ h1, ?_⟩
  intro X hX v hv
  simp only [Sat, sat_ren, Function.comp_apply, Fin.cons_zero]
  have key : ∀ x ∈ X, (Sat X φ ((Fin.cons x (v ∘ Fin.cons j (fun a => (g a).getD j)) :
      Fin (n + 2) → ZFSet.{0}) ∘ fun a => if g a = none then 0 else a.succ.succ) ↔ R x v) := by
    intro x hx
    refine Iff.trans (iff_of_eq ?_) (h2 X hX (ext x v) (fun i => by cases i <;> simp [hx, hv]))
    congr 1
    funext a
    rcases hga : g a with _ | i
    · simp [hga]
    · simp [hga, Fin.cons_succ]
  constructor
  · intro H x hx
    exact (key x (hX _ (hv j) _ hx)).1 (H x (hX _ (hv j) _ hx) hx)
  · intro H x hx hx'
    exact (key x hx).2 (H x hx')

theorem bex (j : ι) {R : ZFSet.{0} → (ι → ZFSet.{0}) → Prop}
    (h : D0 (fun w : Option ι → ZFSet.{0} => R (w none) (fun i => w (some i)))) :
    D0 (fun v => ∃ x ∈ v j, R x v) :=
  (ball j (R := fun x v => ¬ R x v) h.not).not.congr (fun v => by push Not; rfl)

theorem true (i : ι) : D0 (fun _ : ι → ZFSet.{0} => True) :=
  (eq i i).congr (fun v => by simp)

theorem fin_all {α : Type} (s : Finset α) (i : ι) {R : α → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∀ a ∈ s, R a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (true i).congr (fun v => by simp)
  | insert a s ha ih => exact ((h a).and ih).congr (fun v => by simp)

theorem fin_ex {α : Type} (s : Finset α) (i : ι) {R : α → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∃ a ∈ s, R a v) :=
  (fin_all s i (fun a => (h a).not)).not.congr (fun v => by push Not; rfl)

theorem const (i : ι) (p : Prop) : D0 (fun _ : ι → ZFSet.{0} => p) := by
  by_cases h : p
  · exact (true i).congr (fun v => by simp [h])
  · exact (true i).not.congr (fun v => by simp [h])

end D0

/-! levels -/

theorem mem_L {α : Ordinal.{0}} {y : ZFSet.{0}} :
    y ∈ L α ↔ ∃ β < α, IsDefinable (L β) {z | z ∈ y} := by
  rw [L]; simp

theorem L_mono {α β : Ordinal.{0}} (h : α ≤ β) : L α ⊆ L β := by
  intro y hy
  obtain ⟨γ, hγ, h'⟩ := mem_L.1 hy
  exact mem_L.2 ⟨γ, hγ.trans_le h, h'⟩

theorem L_sub {α : Ordinal.{0}} {y z : ZFSet.{0}} (hy : y ∈ L α) (hz : z ∈ y) :
    ∃ β < α, z ∈ L β := by
  obtain ⟨γ, hγ, n, φ, p, hp, h⟩ := mem_L.1 hy
  have : z ∈ {z | z ∈ y} := hz
  rw [h] at this
  exact ⟨γ, hγ, this.1⟩

theorem L_trn (α : Ordinal.{0}) : Trn (L α) := by
  intro x hx y hy
  obtain ⟨β, hβ, h⟩ := L_sub hx hy
  exact L_mono hβ.le h

theorem L_rank {α : Ordinal.{0}} : ∀ {y : ZFSet.{0}}, y ∈ L α → y.rank < α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro y hy
    obtain ⟨γ, hγ, n, φ, p, hp, h⟩ := mem_L.1 hy
    refine lt_of_le_of_lt ?_ hγ
    rw [ZFSet.rank_le_iff]
    intro z hz
    have : z ∈ {z | z ∈ y} := hz
    rw [h] at this
    exact ih γ hγ this.1

/-- the level as a set -/
noncomputable def lset (α : Ordinal.{0}) : ZFSet.{0} := (ZFSet.vonNeumann α).sep (· ∈ L α)

theorem mem_lset {α : Ordinal.{0}} {y : ZFSet.{0}} : y ∈ lset α ↔ y ∈ L α := by
  simp only [lset, ZFSet.mem_sep, ZFSet.mem_vonNeumann, and_iff_right_iff_imp]
  exact fun h => L_rank h

theorem L_zero : L 0 = ∅ := by
  ext y; simp [mem_L]

theorem empty_mem_L {α : Ordinal.{0}} (h : 0 < α) : (∅ : ZFSet.{0}) ∈ L α := by
  refine mem_L.2 ⟨0, h, 0, .neg (.eq 0 0), Fin.elim0, fun i => i.elim0, ?_⟩
  ext z; simp [L_zero]

/-- definable subsets of a level belong to the next one -/
theorem sep_mem_L {ι : Type} {R : ZFSet.{0} → (ι → ZFSet.{0}) → Prop} {δ : Ordinal.{0}}
    (h : D0 (fun w : Option ι → ZFSet.{0} => R (w none) (fun i => w (some i)))) (hδ : 0 < δ)
    (v : ι → ZFSet.{0}) (hv : ∀ i, v i ∈ L δ) :
    (lset δ).sep (fun z => R z v) ∈ L (δ + 1) := by
  obtain ⟨n, g, φ, h1, h2⟩ := h
  refine mem_L.2 ⟨δ, lt_add_one δ, n, ren (fun a => if g a = none then 0 else a.succ) φ,
    fun a => (g a).elim ∅ v, ?_, ?_⟩
  · intro a
    change (g a).elim ∅ v ∈ L δ
    rcases g a with _ | i
    · exact empty_mem_L hδ
    · exact hv i
  · ext z
    simp only [ZFSet.mem_sep, mem_lset, Set.mem_ofPred_eq, sat_ren]
    refine and_congr_right (fun hz => ?_)
    refine Iff.trans (h2 (L δ) (L_trn δ) (D0.ext z v) (fun i => by cases i <;> simp [hz, hv])).symm
      (iff_of_eq ?_)
    congr 1
    funext a
    rcases hga : g a with _ | i
    · simp [hga]
    · simp [hga]

theorem lset_mem_L {α β : Ordinal.{0}} (h : α < β) : lset α ∈ L β := by
  rcases eq_or_ne α 0 with rfl | h0
  · have : lset 0 = ∅ := by ext z; simp [mem_lset, L_zero]
    rw [this]; exact empty_mem_L h
  · have := sep_mem_L (ι := Unit) (R := fun z v => z = z) (δ := α) (D0.eq none none)
      (pos_iff_ne_zero.2 h0) (fun _ => ∅) (fun _ => empty_mem_L (pos_iff_ne_zero.2 h0))
    have e : (lset α).sep (fun z => z = z) = lset α := by ext z; simp
    rw [e] at this
    exact L_mono (Order.add_one_le_of_lt h) this

/-- a D0 class contained in some element of a limit level is an element of it -/
theorem D0.set_mem {ι : Type} [Finite ι] {R : ZFSet.{0} → (ι → ZFSet.{0}) → Prop} {l : Ordinal.{0}}
    (h : D0 (fun w : Option ι → ZFSet.{0} => R (w none) (fun i => w (some i))))
    (hl : IsSuccLimit l) (v : ι → ZFSet.{0}) (hv : ∀ i, v i ∈ L l) (y : ZFSet.{0})
    (hy : ∃ δ < l, ∀ z ∈ y, z ∈ L δ) (hyR : ∀ z, (∃ δ < l, z ∈ L δ) → (z ∈ y ↔ R z v)) : y ∈ L l := by
  obtain ⟨δ₀, hδ₀, hy⟩ := hy
  have h1 : ∀ i, ∃ δ < l, v i ∈ L δ := by
    intro i
    obtain ⟨γ, hγ, h'⟩ := mem_L.1 (hv i)
    exact ⟨γ + 1, hl.succ_lt hγ, mem_L.2 ⟨γ, lt_add_one γ, h'⟩⟩
  choose d hd hd' using h1
  obtain ⟨δ₁, hδ₁, h2⟩ : ∃ δ₁ < l, ∀ i, d i ≤ δ₁ := by
    haveI := Fintype.ofFinite ι
    refine ⟨Finset.univ.sup d, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
    rw [Finset.sup_lt_iff (by exact hl.bot_lt)]
    exact fun i _ => hd i
  set δ := max (max δ₀ δ₁) 1 with hδ
  have hδl : δ < l := max_lt (max_lt hδ₀ hδ₁) (by simpa using hl.succ_lt hl.bot_lt)
  have := sep_mem_L (δ := δ) h (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) v
    (fun i => L_mono ((h2 i).trans ((le_max_right _ _).trans (le_max_left _ _))) (hd' i))
  have e : (lset δ).sep (fun z => R z v) = y := by
    ext z
    simp only [ZFSet.mem_sep, mem_lset]
    constructor
    · rintro ⟨h3, h4⟩; exact (hyR z ⟨δ, hδl, h3⟩).2 h4
    · intro h3
      have h4 := L_mono ((le_max_left δ₀ δ₁).trans (le_max_left _ 1)) (hy z h3)
      exact ⟨h4, (hyR z ⟨δ, hδl, h4⟩).1 h3⟩
  rw [e] at this
  exact L_mono (hl.succ_lt hδl).le this

end OMA.P323970

namespace OMA.P323970

theorem D0.trans' {ι : Type} (i : ι) : D0 (fun v : ι → ZFSet.{0} => (v i).IsTransitive) := by
  refine (D0.ball i (R := fun y v => ∀ z ∈ y, z ∈ v i) ?_).congr (fun v => ?_)
  · exact D0.ball none (R := fun z (v : Option ι → ZFSet.{0}) => z ∈ v (some i))
      (D0.mem none (some (some i)))
  · rfl

theorem D0.ord {ι : Type} (i : ι) : D0 (fun v : ι → ZFSet.{0} => (v i).IsOrdinal) := by
  refine ((D0.trans' i).and (D0.ball i (R := fun y _ => y.IsTransitive) (D0.trans' none))).congr
    (fun v => ?_)
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]

theorem ord_mem_L_succ (α : Ordinal.{0}) : α.toZFSet ∈ L (α + 1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_ne α 0 with rfl | h0
    · rw [Ordinal.toZFSet_zero]; exact empty_mem_L (by simp)
    · have := sep_mem_L (ι := Unit) (R := fun z v => z.IsOrdinal) (δ := α) (D0.ord none)
        (pos_iff_ne_zero.2 h0) (fun _ => ∅) (fun _ => empty_mem_L (pos_iff_ne_zero.2 h0))
      have e : (lset α).sep (fun z => z.IsOrdinal) = α.toZFSet := by
        ext z
        rw [ZFSet.mem_sep, mem_lset, Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨z.rank, L_rank h1, h2.toZFSet_rank_eq⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨L_mono (Order.add_one_le_of_lt ha) (ih a ha), ZFSet.isOrdinal_toZFSet a⟩
      rwa [e] at this

theorem ord_mem_L {α β : Ordinal.{0}} : α.toZFSet ∈ L β ↔ α < β :=
  ⟨fun h => by simpa using L_rank h, fun h => L_mono (Order.add_one_le_of_lt h) (ord_mem_L_succ α)⟩

theorem ord_of_mem {β : Ordinal.{0}} {x : ZFSet.{0}} (hx : x.IsOrdinal) (h : x ∈ L β) :
    ∃ α < β, x = α.toZFSet := ⟨x.rank, L_rank h, hx.toZFSet_rank_eq.symm⟩

theorem delta0_abs {X Y : Set ZFSet.{0}} (hX : Trn X) (hXY : X ⊆ Y) {n : ℕ} (φ : Fml n) :
    IsDelta0 φ → ∀ v : Fin n → ZFSet.{0}, (∀ i, v i ∈ X) → (Sat X φ v ↔ Sat Y φ v) := by
  induction φ with
  | mem i j => intro _ v _; rfl
  | eq i j => intro _ v _; rfl
  | neg φ ih => intro h v hv; exact not_congr (ih h v hv)
  | and φ ψ ih1 ih2 => intro h v hv; exact and_congr (ih1 h.1 v hv) (ih2 h.2 v hv)
  | ball j φ ih =>
    intro h v hv
    have key : ∀ x ∈ X, (Sat X φ (Fin.cons x v) ↔ Sat Y φ (Fin.cons x v)) := fun x hx =>
      ih h _ (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [hx, hv])
    constructor
    · intro H x _ hx'
      have hx := hX _ (hv j) _ hx'
      exact (key x hx).1 (H x hx hx')
    · intro H x hx hx'
      exact (key x hx).2 (H x (hXY hx) hx')
  | ex φ ih => intro h; exact h.elim

/-- the constructible universe -/
def LL : Set ZFSet.{0} := {x | ∃ α, x ∈ L α}

theorem LL_trn : Trn LL := fun x ⟨α, hx⟩ y hy => ⟨α, L_trn α x hx y hy⟩
theorem L_LL (α : Ordinal.{0}) : L α ⊆ LL := fun _ h => ⟨α, h⟩

theorem exists_closed (F : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) :
    ∃ γ, β < γ ∧ IsSuccLimit γ ∧ ∀ δ < γ, F δ < γ := by
  let G : Ordinal.{0} → Ordinal.{0} := fun γ => max γ (⨆ δ : Set.Iio γ, (F δ + 1)) + 1
  let s : ℕ → Ordinal.{0} := fun i => Nat.rec (β + 1) (fun _ γ => G γ) i
  have hs : ∀ i, s i < s (i + 1) := fun i => lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hsm : StrictMono s := strictMono_nat_of_lt_succ hs
  have hb : BddAbove (Set.range s) := Ordinal.bddAbove_of_small
  have hlt : ∀ i, s i < ⨆ i, s i := fun i => (hs i).trans_le (le_ciSup hb (i + 1))
  have hlt' : ∀ δ < ⨆ i, s i, ∃ i, δ < s i := fun δ h => exists_lt_of_lt_ciSup h
  refine ⟨⨆ i, s i, (lt_add_one β).trans (hlt 0), ?_, ?_⟩
  · rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
    refine ⟨?_, ?_⟩
    · intro h
      have h' := (lt_add_one β).trans (hlt 0)
      rw [h.eq_bot] at h'
      exact not_lt_bot h'
    · intro δ hδ
      obtain ⟨i, hi⟩ := hlt' δ hδ
      exact (Order.succ_le_of_lt hi).trans_lt (hlt i)
  · intro δ hδ
    obtain ⟨i, hi⟩ := hlt' δ hδ
    refine lt_of_lt_of_le ?_ (hlt (i + 1)).le
    have hbd : BddAbove (Set.range (fun δ : Set.Iio (s i) => F δ + 1)) := by
      generalize s i = o
      have h0 : Small.{0} (Set.Iio o) := Ordinal.small_Iio o
      have h1 : Small.{0} (Set.range (fun δ : Set.Iio o => F δ + 1)) :=
        @small_range (Set.Iio o) Ordinal.{0} (fun δ : Set.Iio o => F δ + 1) h0
      exact Ordinal.bddAbove_of_small
    have h1 : F δ + 1 ≤ ⨆ δ : Set.Iio (s i), (F δ + 1) :=
      le_ciSup (f := fun δ : Set.Iio (s i) => F δ + 1) hbd ⟨δ, hi⟩
    exact (lt_add_one _).trans_le (h1.trans ((le_max_right _ _).trans (le_self_add)))

theorem fin_level {ι : Type} [Finite ι] {l : Ordinal.{0}} (hl : IsSuccLimit l) (v : ι → ZFSet.{0})
    (hv : ∀ i, v i ∈ L l) : ∃ δ < l, ∀ i, v i ∈ L δ := by
  have h1 : ∀ i, ∃ δ < l, v i ∈ L δ := by
    intro i
    obtain ⟨γ, hγ, h'⟩ := mem_L.1 (hv i)
    exact ⟨γ + 1, hl.succ_lt hγ, mem_L.2 ⟨γ, lt_add_one γ, h'⟩⟩
  choose d hd hd' using h1
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup d, ?_, fun i => L_mono (Finset.le_sup (Finset.mem_univ i)) (hd' i)⟩
  rw [Finset.sup_lt_iff (by exact hl.bot_lt)]
  exact fun i _ => hd i

instance small_L (δ : Ordinal.{0}) : Small.{0} (L δ) := by
  have : L δ = {z | z ∈ lset δ} := by ext z; exact mem_lset.symm
  rw [this]
  exact inferInstanceAs (Small.{0} {z // z ∈ lset δ})

theorem exists_admissible_gt (β : Ordinal.{0}) : ∃ γ, β < γ ∧ Admissible γ := by
  let w : ∀ n : ℕ, Fml (n + 2) → (Fin n → ZFSet.{0}) → ZFSet.{0} → Ordinal.{0} := fun n φ p x =>
    sInf {δ | ∃ y ∈ L δ, Sat LL φ (Fin.cons y (Fin.cons x p))}
  let G : Ordinal.{0} → Ordinal.{0} := fun δ =>
    ⨆ t : (Σ n : ℕ, Fml (n + 2) × (Fin n → L δ) × L δ),
      w t.1 t.2.1 (fun i => (t.2.2.1 i : ZFSet.{0})) t.2.2.2
  obtain ⟨γ, h1, h2, h3⟩ := exists_closed G β
  refine ⟨γ, h1, h2, ?_⟩
  intro n φ hφ p hp a ha H
  obtain ⟨δ, hδ, hv⟩ := fin_level h2 (Fin.cons a p : Fin (n + 1) → ZFSet.{0})
    (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [ha, hp])
  have ha' : a ∈ L δ := by simpa using hv 0
  have hp' : ∀ i, p i ∈ L δ := fun i => by simpa using hv i.succ
  have hG := h3 δ hδ
  refine ⟨lset (G δ), lset_mem_L hG, fun x hx hxa => ?_⟩
  obtain ⟨y, hy, hS⟩ := H x hx hxa
  have hS' : Sat LL φ (Fin.cons y (Fin.cons x p)) := by
    refine (delta0_abs (L_trn γ) (L_LL γ) φ hφ _ ?_).1 hS
    intro i; refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [hy, hx, hp]
  have hne : {δ | ∃ y ∈ L δ, Sat LL φ (Fin.cons y (Fin.cons x p))}.Nonempty := ⟨γ, y, hy, hS'⟩
  obtain ⟨y', hy', hS2⟩ := csInf_mem hne
  have hw : w n φ p x ≤ G δ :=
    le_ciSup (f := fun t : (Σ n : ℕ, Fml (n + 2) × (Fin n → L δ) × L δ) =>
      w t.1 t.2.1 (fun i => (t.2.2.1 i : ZFSet.{0})) t.2.2.2) Ordinal.bddAbove_of_small
      ⟨n, φ, fun i => ⟨p i, hp' i⟩, ⟨x, L_trn δ a ha' x hxa⟩⟩
  have hy2 : y' ∈ L (G δ) := L_mono hw hy'
  refine ⟨y', L_mono hG.le hy2, mem_lset.2 hy2, ?_⟩
  refine (delta0_abs (L_trn γ) (L_LL γ) φ hφ _ ?_).2 hS2
  intro i; refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    simp [L_mono hG.le hy2, hx, hp]

theorem nextAdm_spec (β : Ordinal.{0}) :
    Admissible (nextAdmissible β) ∧ β < nextAdmissible β := by
  obtain ⟨γ, h1, h2⟩ := exists_admissible_gt β
  exact csInf_mem (s := {γ | Admissible γ ∧ β < γ}) ⟨γ, h2, h1⟩

theorem nextAdm_le {β γ : Ordinal.{0}} (h : Admissible γ) (h' : β < γ) : nextAdmissible β ≤ γ :=
  csInf_le' ⟨h, h'⟩

theorem nextAdm_mono {β γ : Ordinal.{0}} (h : β ≤ γ) : nextAdmissible β ≤ nextAdmissible γ :=
  nextAdm_le (nextAdm_spec γ).1 (h.trans_lt (nextAdm_spec γ).2)

end OMA.P323970

namespace OMA.P323970

namespace D0
variable {ι κ : Type}

theorem all_fin {J : Type} [Finite J] (i : ι) {R : J → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∀ a, R a v) := by
  have := Fintype.ofFinite J
  exact (D0.fin_all Finset.univ i h).congr (fun v => by simp)

theorem ex_fin {J : Type} [Finite J] (i : ι) {R : J → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∃ a, R a v) := by
  have := Fintype.ofFinite J
  exact (D0.fin_ex Finset.univ i h).congr (fun v => by simp)

theorem bex_block {J : Type} [Finite J] : ∀ {ι : Type} (j : ι)
    {R : (J → ZFSet.{0}) → (ι → ZFSet.{0}) → Prop},
    D0 (fun w : J ⊕ ι → ZFSet.{0} => R (fun a => w (.inl a)) (fun i => w (.inr i))) →
    D0 (fun v => ∃ F : J → ZFSet.{0}, (∀ a, F a ∈ v j) ∧ R F v) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro ι j R h
    have h1 := h.comap (Sum.map e.symm id)
    refine (ih j (R := fun F v => R (fun b => F (e.symm b)) v) h1).congr (fun v => ?_)
    constructor
    · rintro ⟨F, hF, hR⟩
      exact ⟨fun a => F (e a), fun a => hF _, by simpa using hR⟩
    · rintro ⟨F, hF, hR⟩
      exact ⟨fun b => F (e.symm b), fun a => hF _, hR⟩
  | h_empty =>
    intro ι j R h
    have h1 := h.comap (fun a : PEmpty ⊕ ι => a.elim (fun x => x.elim) (fun i => i))
    refine h1.congr (fun v => ?_)
    constructor
    · rintro ⟨F, hF, hR⟩
      have : F = fun a => v (PEmpty.elim a) := by funext a; exact a.elim
      simpa [this] using hR
    · intro hR
      exact ⟨_, fun a => a.elim, hR⟩
  | h_option ih =>
    rename_i α _
    intro ι j R h
    have h1 : D0 (fun w : α ⊕ Option ι → ZFSet.{0} =>
        R (fun a => a.elim (w (.inr none)) (fun b => w (.inl b))) (fun i => w (.inr (some i)))) := by
      refine (h.comap (fun a : Option α ⊕ ι => a.elim (fun b => b.elim (.inr none) .inl)
        (fun i => .inr (some i)))).congr (fun w => ?_)
      have : (fun a : Option α => a.elim (w (.inr none)) (fun b => w (.inl b))) =
        (fun a : Option α => w (a.elim (.inr none) .inl)) := by
        funext a; cases a <;> rfl
      simp only [this, Sum.elim_inl, Sum.elim_inr]
    have h2 := ih (some j) (R := fun F v => R (fun a => a.elim (v none) F) (fun i => v (some i))) h1
    refine (D0.bex j (R := fun x v => ∃ F : α → ZFSet.{0}, (∀ a, F a ∈ v j) ∧
      R (fun a => a.elim x F) v) h2).congr (fun v => ?_)
    constructor
    · rintro ⟨F, hF, hR⟩
      refine ⟨F none, hF _, fun b => F (some b), fun a => hF _, ?_⟩
      have : (fun a : Option α => a.elim (F none) (fun b => F (some b))) = F := by
        funext a; cases a <;> rfl
      simpa [this] using hR
    · rintro ⟨x, hx, F, hF, hR⟩
      exact ⟨_, fun a => by cases a; exacts [hx, hF _], hR⟩

end D0

theorem sig1_close : ∀ (n : ℕ) (φ : Fml n), IsSigma1 φ → ∃ ψ : Fml 0, IsSigma1 ψ ∧
    ∀ X : Set ZFSet.{0}, (Sat X ψ Fin.elim0 ↔ ∃ v : Fin n → ZFSet.{0}, (∀ i, v i ∈ X) ∧ Sat X φ v)
  | 0, φ, h => ⟨φ, h, fun X => ⟨fun h => ⟨_, fun i => i.elim0, h⟩, fun ⟨v, _, h⟩ => by
      rwa [Subsingleton.elim Fin.elim0 v]⟩⟩
  | n + 1, φ, h => by
    obtain ⟨ψ, h1, h2⟩ := sig1_close n (.ex φ) (.ex h)
    refine ⟨ψ, h1, fun X => (h2 X).trans ?_⟩
    constructor
    · rintro ⟨v, hv, x, hx, h⟩
      exact ⟨_, fun i => by refine Fin.cases ?_ ?_ i <;> simp [hx, hv], h⟩
    · rintro ⟨v, hv, h⟩
      refine ⟨Fin.tail v, fun i => hv _, v 0, hv _, ?_⟩
      rwa [Fin.cons_self_tail]

theorem sig1_block {J : Type} [Finite J] {R : (J → ZFSet.{0}) → Prop} (h : D0 R) :
    ∃ ψ : Fml 0, IsSigma1 ψ ∧ ∀ X : Set ZFSet.{0}, Trn X →
      (Sat X ψ Fin.elim0 ↔ ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ X) ∧ R F) := by
  obtain ⟨n, g, φ, hφ, hs⟩ := h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨ψ, h1, h2⟩ := sig1_close m (ren (e ∘ g) φ) (.delta0 (delta0_ren φ _ hφ))
  refine ⟨ψ, h1, fun X hX => (h2 X).trans ?_⟩
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v ∘ e, fun j => hv _, (hs X hX _ (fun j => hv _)).1 ?_⟩
    rw [sat_ren] at h
    exact h
  · rintro ⟨F, hF, h⟩
    refine ⟨F ∘ e.symm, fun j => hF _, ?_⟩
    rw [sat_ren]
    have := (hs X hX _ hF).2 h
    convert this using 1
    funext i
    simp

theorem coll {ι : Type} [Finite ι] {γ : Ordinal.{0}} (hγ : Admissible γ)
    {R : ZFSet.{0} → ZFSet.{0} → (ι → ZFSet.{0}) → Prop}
    (h : D0 (fun w : Option (Option ι) → ZFSet.{0} =>
      R (w none) (w (some none)) (fun i => w (some (some i)))))
    (v : ι → ZFSet.{0}) (hv : ∀ i, v i ∈ L γ) (a : ZFSet.{0}) (ha : a ∈ L γ)
    (H : ∀ x ∈ a, ∃ y ∈ L γ, R y x v) : ∃ δ < γ, ∀ x ∈ a, ∃ y ∈ L δ, R y x v := by
  obtain ⟨n, g, φ, hφ, hs⟩ := h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : Option (Option ι) → Fin (m + 2) :=
    fun o => o.elim 0 (fun o => o.elim 1 (fun i => (e i).succ.succ))
  have key : ∀ y ∈ L γ, ∀ x ∈ L γ, (Sat (L γ) (ren (f ∘ g) φ)
      (Fin.cons y (Fin.cons x (v ∘ e.symm))) ↔ R y x v) := by
    intro y hy x hx
    rw [sat_ren]
    have := hs (L γ) (L_trn γ) (D0.ext y (D0.ext x v)) (fun i => by
      rcases i with _ | _ | i
      · exact hy
      · exact hx
      · exact hv i)
    refine Iff.trans ?_ this
    have e2 : ((Fin.cons y (Fin.cons x (v ∘ e.symm) : Fin (m + 1) → ZFSet.{0}) :
        Fin (m + 2) → ZFSet.{0}) ∘ f ∘ g) = (D0.ext y (D0.ext x v)) ∘ g := by
      funext i
      simp only [Function.comp]
      rcases g i with _ | _ | j
      · rfl
      · rfl
      · simp [f, D0.ext]
    rw [e2]
  obtain ⟨b, hb, hb'⟩ := hγ.2 m (ren (f ∘ g) φ) (delta0_ren φ _ hφ) (v ∘ e.symm)
    (fun i => hv _) a ha (fun x hx hxa => by
      obtain ⟨y, hy, hR⟩ := H x hxa
      exact ⟨y, hy, (key y hy x hx).2 hR⟩)
  obtain ⟨δ, hδ, hbδ⟩ := fin_level hγ.1 (fun _ : Unit => b) (fun _ => hb)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hxL := L_trn γ a ha x hx
  obtain ⟨y, hy, hyb, hs⟩ := hb' x hxL hx
  exact ⟨y, L_trn δ b (hbδ ()) y hyb, (key y hy x hxL).1 hs⟩

theorem collM {J ι : Type} [Finite J] [Finite ι] {γ : Ordinal.{0}} (hγ : Admissible γ)
    {R : (J → ZFSet.{0}) → ZFSet.{0} → (ι → ZFSet.{0}) → Prop}
    (h : D0 (fun w : J ⊕ Option ι → ZFSet.{0} =>
      R (fun j => w (.inl j)) (w (.inr none)) (fun i => w (.inr (some i)))))
    (v : ι → ZFSet.{0}) (hv : ∀ i, v i ∈ L γ) (a : ZFSet.{0}) (ha : a ∈ L γ)
    (H : ∀ x ∈ a, ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ L γ) ∧ R F x v) :
    ∃ δ < γ, ∀ x ∈ a, ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ L δ) ∧ R F x v := by
  have h1 : D0 (fun w : Option (Option ι) → ZFSet.{0} =>
      ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ w none) ∧ R F (w (some none)) (fun i => w (some (some i)))) :=
    D0.bex_block (none : Option (Option ι))
      (R := fun F w => R F (w (some none)) (fun i => w (some (some i))))
      (h.comap (Sum.map id some))
  obtain ⟨δ, hδ, H'⟩ := coll hγ (R := fun y x v => ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ y) ∧ R F x v)
    h1 v hv a ha (fun x hx => by
      obtain ⟨F, hF, hR⟩ := H x hx
      obtain ⟨δ, hδ, hF'⟩ := fin_level hγ.1 F hF
      exact ⟨lset δ, lset_mem_L hδ, F, fun j => mem_lset.2 (hF' j), hR⟩)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨y, hy, F, hF, hR⟩ := H' x hx
  exact ⟨F, fun j => L_trn δ y hy _ (hF j), hR⟩

end OMA.P323970

namespace OMA.P323970

/-- z is the unordered pair of x and y -/
def IsPr (z x y : ZFSet.{0}) : Prop := x ∈ z ∧ y ∈ z ∧ ∀ w ∈ z, w = x ∨ w = y

theorem isPr_iff {z x y : ZFSet.{0}} : IsPr z x y ↔ z = {x, y} := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext w
    rw [ZFSet.mem_pair]
    exact ⟨h3 w, by rintro (rfl | rfl) <;> assumption⟩
  · rintro rfl
    simp [IsPr]

def Has (F x y : ZFSet.{0}) : Prop := ∃ z ∈ F, IsPr z x y

theorem D0.isPr {ι : Type} (i j k : ι) :
    D0 (fun v : ι → ZFSet.{0} => IsPr (v i) (v j) (v k)) := by
  unfold IsPr
  exact (D0.mem _ _).and ((D0.mem _ _).and (D0.ball i ((D0.eq _ _).or (D0.eq _ _))))

theorem D0.has {ι : Type} (i j k : ι) : D0 (fun v : ι → ZFSet.{0} => Has (v i) (v j) (v k)) := by
  unfold Has
  exact D0.bex i (D0.isPr none (some j) (some k))

theorem pair_mem_L {x y : ZFSet.{0}} {δ : Ordinal.{0}} (hx : x ∈ L δ) (hy : y ∈ L δ) :
    ({x, y} : ZFSet.{0}) ∈ L (δ + 1) := by
  have hδ : 0 < δ := by
    rcases eq_or_ne δ 0 with rfl | h
    · rw [L_zero] at hx; exact hx.elim
    · exact pos_iff_ne_zero.2 h
  have := sep_mem_L (ι := Bool) (R := fun z v => z = v true ∨ z = v false)
    ((D0.eq none (some true)).or (D0.eq none (some false))) hδ (fun b => if b then x else y)
    (fun b => by cases b <;> simp [hx, hy])
  convert this using 1
  ext z
  rw [ZFSet.mem_pair, ZFSet.mem_sep, mem_lset]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hx, .inl rfl⟩
    · exact ⟨hy, .inr rfl⟩
  · rintro ⟨_, h | h⟩
    · exact .inl h
    · exact .inr h

theorem ord_pair_inj {a b c d : Ordinal.{0}} (h1 : a ≤ b) (h2 : c ≤ d) {z : ZFSet.{0}}
    (h : IsPr z a.toZFSet b.toZFSet) (h' : IsPr z c.toZFSet d.toZFSet) : a = c ∧ b = d := by
  obtain ⟨ha, hb, hz⟩ := h
  obtain ⟨hc, hd, hz'⟩ := h'
  have inj := @Ordinal.toZFSet_injective
  have e1 := (hz' _ ha).imp (@inj _ _) (@inj _ _)
  have e2 := (hz' _ hb).imp (@inj _ _) (@inj _ _)
  have e3 := (hz _ hc).imp (@inj _ _) (@inj _ _)
  have e4 := (hz _ hd).imp (@inj _ _) (@inj _ _)
  constructor <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    rcases e3 with e3 | e3 <;> rcases e4 with e4 | e4 <;> order

section GRL
variable {J ι : Type}

/-- F codes the relation C at the stages below t -/
def Agr (C : J → Ordinal.{0} → Ordinal.{0} → Prop) (F : J → ZFSet.{0}) (t : Ordinal.{0}) : Prop :=
  ∀ s < t, ∀ j, ∀ ξ ≤ s, (Has (F j) ξ.toZFSet s.toZFSet ↔ C j s ξ)

def RunRel (Φ : J → (J → ZFSet.{0}) → ZFSet.{0} → ZFSet.{0} → (ι → ZFSet.{0}) → Prop)
    (F : J → ZFSet.{0}) (t : ZFSet.{0}) (p : ι → ZFSet.{0}) : Prop :=
  ∀ s ∈ t, ∀ j, ((∀ ξ ∈ s, (Has (F j) ξ s ↔ Φ j F s ξ p)) ∧ (Has (F j) s s ↔ Φ j F s s p))

def RuleD0 (Φ : J → (J → ZFSet.{0}) → ZFSet.{0} → ZFSet.{0} → (ι → ZFSet.{0}) → Prop) : Prop :=
  ∀ j, D0 (fun w : J ⊕ Option (Option ι) → ZFSet.{0} => Φ j (fun a => w (.inl a)) (w (.inr none))
    (w (.inr (some none))) (fun i => w (.inr (some (some i)))))

variable {Φ : J → (J → ZFSet.{0}) → ZFSet.{0} → ZFSet.{0} → (ι → ZFSet.{0}) → Prop}

theorem RuleD0.at (h : RuleD0 Φ) (j : J) {κ : Type} (f : J → κ) (s ξ : κ) (p : ι → κ) :
    D0 (fun w : κ → ZFSet.{0} => Φ j (fun a => w (f a)) (w s) (w ξ) (fun i => w (p i))) :=
  (h j).comap (Sum.elim f (fun o : Option (Option ι) => o.elim s (fun o => o.elim ξ p)))

theorem RunRel.d0 [Finite J] (h : RuleD0 Φ) {κ : Type} (f : J → κ) (t : κ) (p : ι → κ) :
    D0 (fun w : κ → ZFSet.{0} => RunRel Φ (fun a => w (f a)) (w t) (fun i => w (p i))) := by
  unfold RunRel
  refine D0.ball t (D0.all_fin none fun j => D0.and (D0.ball none ?_) ?_)
  · exact (D0.has _ _ _).iff (h.at j (fun a => some (some (f a))) (some none) none
      (fun i => some (some (p i))))
  · exact (D0.has _ _ _).iff (h.at j (fun a => some (f a)) none none (fun i => some (p i)))

variable {C : J → Ordinal.{0} → Ordinal.{0} → Prop} {p : ι → ZFSet.{0}} {γ : Ordinal.{0}}

theorem Agr.mono {F : J → ZFSet.{0}} {t t' : Ordinal.{0}} (h : Agr C F t) (h' : t' ≤ t) :
    Agr C F t' := fun s hs => h s (hs.trans_le h')

theorem runRel_iff (hC : ∀ s < γ, ∀ F, Agr C F s → ∀ j, ∀ ξ ≤ s,
    (Φ j F s.toZFSet ξ.toZFSet p ↔ C j s ξ)) {F : J → ZFSet.{0}} {t : Ordinal.{0}} (ht : t ≤ γ) :
    RunRel Φ F t.toZFSet p ↔ Agr C F t := by
  constructor
  · intro h s
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro hs j ξ hξ
      have hA : Agr C F s := fun s' hs' => ih s' hs' (hs'.trans hs)
      rw [← hC s (hs.trans_le ht) F hA j ξ hξ]
      have h1 := h s.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.2 hs) j
      rcases hξ.lt_or_eq with hlt | rfl
      · exact h1.1 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt)
      · exact h1.2
  · intro h s hs j
    obtain ⟨s', hs', rfl⟩ := Ordinal.mem_toZFSet_iff.1 hs
    have hA := h.mono hs'.le
    refine ⟨fun ξ hξ => ?_, ?_⟩
    · obtain ⟨ξ', hξ', rfl⟩ := Ordinal.mem_toZFSet_iff.1 hξ
      rw [hC s' (hs'.trans_le ht) F hA j ξ' hξ'.le, h s' hs' j ξ' hξ'.le]
    · rw [hC s' (hs'.trans_le ht) F hA j s' le_rfl, h s' hs' j s' le_rfl]

theorem run_exists [Finite J] [Finite ι] (hγ : Admissible γ) (hΦ : RuleD0 Φ)
    (hp : ∀ i, p i ∈ L γ)
    (hC : ∀ s < γ, ∀ F, Agr C F s → ∀ j, ∀ ξ ≤ s, (Φ j F s.toZFSet ξ.toZFSet p ↔ C j s ξ)) :
    ∀ t < γ, ∃ F : J → ZFSet.{0}, (∀ j, F j ∈ L γ) ∧ Agr C F t := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro ht
    obtain ⟨δ, hδ, H⟩ := collM hγ (R := fun F x v => RunRel Φ F x v)
      (RunRel.d0 hΦ (fun a => Sum.inl a) (Sum.inr none) (fun i => Sum.inr (some i))) p hp t.toZFSet
      (ord_mem_L.2 ht) (fun x hx => by
        obtain ⟨s, hs, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
        obtain ⟨F, hF, hA⟩ := ih s hs (hs.trans ht)
        exact ⟨F, hF, (runRel_iff hC (hs.trans ht).le).2 hA⟩)
    let S : J → ZFSet.{0} → (Option (Option ι) → ZFSet.{0}) → Prop := fun j z v =>
      ∃ s ∈ v none, ∃ F : J → ZFSet.{0}, (∀ a, F a ∈ v (some none)) ∧
        (RunRel Φ F s (fun i => v (some (some i))) ∧
          ((∃ ξ ∈ s, IsPr z ξ s ∧ Φ j F s ξ (fun i => v (some (some i)))) ∨
            (IsPr z s s ∧ Φ j F s s (fun i => v (some (some i))))))
    have hS : ∀ j, D0 (fun w : Option (Option (Option ι)) → ZFSet.{0} =>
        S j (w none) (fun i => w (some i))) := by
      intro j
      refine D0.bex (some none) (R := fun s w => ∃ F : J → ZFSet.{0},
        (∀ a, F a ∈ w (some (some none))) ∧ (RunRel Φ F s (fun i => w (some (some (some i)))) ∧
          ((∃ ξ ∈ s, IsPr (w none) ξ s ∧ Φ j F s ξ (fun i => w (some (some (some i))))) ∨
            (IsPr (w none) s s ∧ Φ j F s s (fun i => w (some (some (some i)))))))) ?_
      refine D0.bex_block (some (some (some none))) (R := fun F w =>
          (RunRel Φ F (w none) (fun i => w (some (some (some (some i))))) ∧
          ((∃ ξ ∈ w none, IsPr (w (some none)) ξ (w none) ∧
            Φ j F (w none) ξ (fun i => w (some (some (some (some i)))))) ∨
            (IsPr (w (some none)) (w none) (w none) ∧ Φ j F (w none) (w none)
              (fun i => w (some (some (some (some i))))))))) ?_
      refine D0.and (RunRel.d0 hΦ (fun a => Sum.inl a) (Sum.inr none)
        (fun i => Sum.inr (some (some (some (some i)))))) (D0.or ?_ ?_)
      · refine D0.bex (Sum.inr none) (R := fun ξ w => IsPr (w (Sum.inr (some none))) ξ (w (Sum.inr none)) ∧
            Φ j (fun a => w (Sum.inl a)) (w (Sum.inr none)) ξ
              (fun i => w (Sum.inr (some (some (some (some i))))))) ?_
        exact (D0.isPr _ _ _).and (hΦ.at j (fun a => some (Sum.inl a)) (some (Sum.inr none)) none
          (fun i => some (Sum.inr (some (some (some (some i)))))))
      · exact (D0.isPr _ _ _).and (hΦ.at j (fun a => Sum.inl a) (Sum.inr none) (Sum.inr none)
          (fun i => Sum.inr (some (some (some (some i))))))
    let V : Option (Option ι) → ZFSet.{0} := D0.ext t.toZFSet (D0.ext (lset δ) p)
    have hV : ∀ i, V i ∈ L γ := by
      rintro (_ | _ | i)
      · exact ord_mem_L.2 ht
      · exact lset_mem_L hδ
      · exact hp i
    let G : J → ZFSet.{0} := fun j => (lset γ).sep (fun z => S j z V)
    have hSV : ∀ j z, S j z V ↔ ∃ s < t, ∃ ξ ≤ s, IsPr z ξ.toZFSet s.toZFSet ∧ C j s ξ := by
      intro j z
      constructor
      · rintro ⟨s, hs, F, hF, hR, h⟩
        obtain ⟨s', hs', rfl⟩ := Ordinal.mem_toZFSet_iff.1 hs
        have hA := (runRel_iff hC (hs'.trans ht).le).1 hR
        rcases h with ⟨ξ, hξ, h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨ξ', hξ', rfl⟩ := Ordinal.mem_toZFSet_iff.1 hξ
          exact ⟨s', hs', ξ', hξ'.le, h1, (hC s' (hs'.trans ht) F hA j ξ' hξ'.le).1 h2⟩
        · exact ⟨s', hs', s', le_rfl, h1, (hC s' (hs'.trans ht) F hA j s' le_rfl).1 h2⟩
      · rintro ⟨s, hs, ξ, hξ, h1, h2⟩
        have hs' := Ordinal.toZFSet_mem_toZFSet_iff.2 hs
        obtain ⟨F, hF, hR⟩ := H s.toZFSet hs'
        have hA := (runRel_iff hC (hs.trans ht).le).1 hR
        refine ⟨s.toZFSet, hs', F, fun a => mem_lset.2 (hF a), hR, ?_⟩
        rcases hξ.lt_or_eq with hlt | rfl
        · exact .inl ⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hlt, h1,
            (hC s (hs.trans ht) F hA j ξ hlt.le).2 h2⟩
        · exact .inr ⟨h1, (hC ξ (hs.trans ht) F hA j ξ le_rfl).2 h2⟩
    have hpr : ∀ z, ∀ s < t, ∀ ξ ≤ s, IsPr z ξ.toZFSet s.toZFSet → z ∈ L (t + 1) := by
      intro z s hs ξ hξ hz
      rw [isPr_iff.1 hz]
      exact pair_mem_L (ord_mem_L.2 (hξ.trans_lt hs)) (ord_mem_L.2 hs)
    have ht1 : t + 1 < γ := by
      have := hγ.1.succ_lt ht
      rwa [Order.succ_eq_add_one] at this
    refine ⟨G, fun j => ?_, ?_⟩
    · refine D0.set_mem (hS j) hγ.1 V hV _ ⟨t + 1, ht1, fun z hz => ?_⟩ (fun z hz => ?_)
      · obtain ⟨s, hs, ξ, hξ, h, _⟩ := (hSV j z).1 (ZFSet.mem_sep.1 hz).2
        exact hpr z s hs ξ hξ h
      · obtain ⟨δ', hδ', hz'⟩ := hz
        rw [ZFSet.mem_sep, mem_lset]
        exact and_iff_right (L_mono hδ'.le hz')
    · intro s hs j ξ hξ
      constructor
      · rintro ⟨z, hz, hpz⟩
        obtain ⟨s', hs', ξ', hξ', h, hc⟩ := (hSV j z).1 (ZFSet.mem_sep.1 hz).2
        obtain ⟨rfl, rfl⟩ := ord_pair_inj hξ hξ' hpz h
        exact hc
      · intro hc
        have hz : IsPr {ξ.toZFSet, s.toZFSet} ξ.toZFSet s.toZFSet := isPr_iff.2 rfl
        refine ⟨_, ZFSet.mem_sep.2 ⟨mem_lset.2 (L_mono ht1.le (hpr _ s hs ξ hξ hz)),
          (hSV j _).2 ⟨s, hs, ξ, hξ, hz, hc⟩⟩, hz⟩

end GRL

end OMA.P323970

namespace OMA.P323970

theorem ord_cases (o : Ordinal.{0}) : o = 0 ∨ (∃ a, o = a + 1) ∨ IsSuccLimit o := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit o with h | ⟨a, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨a, by rw [← h, Order.succ_eq_add_one]⟩)
  · exact .inr (.inr h)

theorem lim_succ {l a : Ordinal.{0}} (hl : IsSuccLimit l) (h : a < l) : a + 1 < l := by
  have := hl.succ_lt h
  rwa [Order.succ_eq_add_one] at this

theorem lim_pos {l : Ordinal.{0}} (hl : IsSuccLimit l) : 0 < l :=
  pos_iff_ne_zero.2 (fun h => Ordinal.not_isSuccLimit_zero (h ▸ hl))

theorem not_lim_succ {a : Ordinal.{0}} : ¬ IsSuccLimit (a + 1) := fun h =>
  absurd (lim_succ h (lt_add_one a)) (lt_irrefl _)

theorem liminf_nat {l : Ordinal.{0}} (hl : IsSuccLimit l) {f : ∀ s < l, ℕ} {M : ℕ}
    (hM : ∀ s hs, f s hs < M) :
    (∃ r < l, ∀ s hs, r ≤ s → liminfBelow l (fun _ _ => True) f ≤ f s hs) ∧
    (∀ r < l, ∃ s hs, r ≤ s ∧ f s hs = liminfBelow l (fun _ _ => True) f) := by
  let A : Ordinal.{0} → Set ℕ := fun r => {y | ∃ (s : Ordinal.{0}) (hs : s < l), r ≤ s ∧ True ∧ y = f s hs}
  have hA : ∀ r < l, (A r).Nonempty := fun r hr => ⟨f r hr, r, hr, le_rfl, trivial, rfl⟩
  have hmem : ∀ r < l, sInf (A r) ∈ A r := fun r hr => Nat.sInf_mem (hA r hr)
  let S : Set ℕ := {x | ∃ r < l, x = sInf (A r)}
  have hb : BddAbove S := ⟨M, by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨s, hs, _, _, h⟩ := hmem r hr
    rw [h]
    exact (hM s hs).le⟩
  have hS : sSup S ∈ S := Nat.sSup_mem ⟨_, 0, lim_pos hl, rfl⟩ hb
  obtain ⟨r0, hr0, h0⟩ := hS
  change (∃ r < l, ∀ s hs, r ≤ s → sSup S ≤ f s hs) ∧ (∀ r < l, ∃ s hs, r ≤ s ∧ f s hs = sSup S)
  constructor
  · refine ⟨r0, hr0, fun s hs hrs => ?_⟩
    rw [h0]
    exact Nat.sInf_le ⟨s, hs, hrs, trivial, rfl⟩
  · intro r hr
    have hr' : max r r0 < l := max_lt hr hr0
    obtain ⟨s, hs, hrs, _, h⟩ := hmem _ hr'
    refine ⟨s, hs, (le_max_left _ _).trans hrs, ?_⟩
    rw [← h]
    refine le_antisymm (le_csSup hb ⟨_, hr', rfl⟩) ?_
    rw [h0]
    exact csInf_le_csInf (OrderBot.bddBelow _) (hA _ hr') (fun y ⟨s, hs, h1, h2⟩ =>
      ⟨s, hs, (le_max_right _ _).trans h1, h2⟩)

theorem lt_liminf_ord {l : Ordinal.{0}} {good : ∀ s < l, Prop} {f : ∀ s < l, Ordinal.{0}}
    (hl : 0 < l) (hg : ∀ r < l, ∃ s, ∃ hs : s < l, r ≤ s ∧ good s hs) {ξ : Ordinal.{0}} :
    ξ < liminfBelow l good f ↔ ∃ r < l, ∀ s (hs : s < l), r ≤ s → good s hs → ξ < f s hs := by
  let A : Ordinal.{0} → Set Ordinal.{0} := fun r =>
    {y | ∃ (s : Ordinal.{0}) (hs : s < l), r ≤ s ∧ good s hs ∧ y = f s hs}
  let S : Set Ordinal.{0} := {x | ∃ r < l, x = sInf (A r)}
  have hS : S = (fun r => sInf (A r)) '' Set.Iio l := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  have hb : BddAbove S := by
    rw [hS]
    have := Ordinal.small_Iio l
    exact Ordinal.bddAbove_of_small
  change ξ < sSup S ↔ _
  rw [lt_csSup_iff hb ⟨_, 0, hl, rfl⟩]
  have key : ∀ r < l, (ξ < sInf (A r) ↔ ∀ s (hs : s < l), r ≤ s → good s hs → ξ < f s hs) := by
    intro r hr
    constructor
    · intro h s hs h1 h2
      exact h.trans_le (csInf_le (OrderBot.bddBelow _) ⟨s, hs, h1, h2, rfl⟩)
    · intro h
      obtain ⟨s, hs, h1, h2⟩ := hg r hr
      obtain ⟨s', hs', h1', h2', e⟩ := csInf_mem (s := A r) ⟨_, s, hs, h1, h2, rfl⟩
      rw [e]
      exact h s' hs' h1' h2'
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
    exact ⟨r, hr, (key r hr).1 h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨_, ⟨r, hr, rfl⟩, (key r hr).2 h⟩

theorem moveLeft_zero : moveLeft 0 = 0 := by
  unfold moveLeft
  rw [if_neg]
  rintro ⟨a, h⟩
  exact absurd h (add_pos_of_right one_pos a).ne'

theorem moveLeft_succ (a : Ordinal.{0}) : moveLeft (a + 1) = a := by
  unfold moveLeft
  rw [if_pos ⟨a, rfl⟩, Ordinal.pred_add_one]

theorem moveLeft_lim {l : Ordinal.{0}} (h : IsSuccLimit l) : moveLeft l = 0 := by
  unfold moveLeft
  rw [if_neg]
  rintro ⟨a, rfl⟩
  exact not_lim_succ h

theorem moveLeft_le (h : Ordinal.{0}) : moveLeft h ≤ h := by
  rcases ord_cases h with rfl | ⟨a, rfl⟩ | hl
  · rw [moveLeft_zero]
  · rw [moveLeft_succ]; exact (lt_add_one a).le
  · rw [moveLeft_lim hl]; exact (lim_pos hl).le

theorem moveLeft_lt {h : Ordinal.{0}} (h0 : h ≠ 0) : moveLeft h < h := by
  rcases ord_cases h with rfl | ⟨a, rfl⟩ | hl
  · exact absurd rfl h0
  · rw [moveLeft_succ]; exact lt_add_one a
  · rw [moveLeft_lim hl]; exact lim_pos hl

variable (P : Program)

theorem config_zero : P.config 0 = ⟨0, fun _ => 0, fun _ _ => false⟩ := by
  unfold Program.config; rw [Ordinal.limitRecOn_zero]

theorem config_succ (t : Ordinal.{0}) : P.config (t + 1) = P.step (P.config t) := by
  unfold Program.config; rw [Ordinal.limitRecOn_add_one]

theorem config_limit {l : Ordinal.{0}} (h : IsSuccLimit l) :
    P.config l = limitConfig l (fun s _ => P.config s) := by
  unfold Program.config; rw [Ordinal.limitRecOn_limit _ _ _ _ h]

theorem state_bdd : ∃ M, 0 < M ∧ ∀ t, (P.config t).state < M := by
  let M := (Finset.range P.numStates).sup (fun q => Finset.univ.sup (fun r => P.next q r)) + 1
  refine ⟨M, Nat.succ_pos _, fun t => ?_⟩
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases ord_cases t with rfl | ⟨a, rfl⟩ | hl
    · rw [config_zero]; exact Nat.succ_pos _
    · rw [config_succ]
      unfold Program.step
      split_ifs with h
      · refine Nat.lt_succ_of_le ?_
        exact (Finset.le_sup (f := fun r => P.next (P.config a).state r) (Finset.mem_univ _)).trans
          (Finset.le_sup (f := fun q => Finset.univ.sup (fun r => P.next q r)) (Finset.mem_range.2 h))
      · exact ih a (lt_add_one a)
    · rw [config_limit P hl]
      obtain ⟨s, hs, _, h⟩ := (liminf_nat hl (f := fun s _ => (P.config s).state) ih).2 0 (lim_pos hl)
      change liminfBelow t (fun _ _ => True) (fun s _ => (P.config s).state) < M
      rw [← h]
      exact ih s hs

variable {P}

theorem limit_state {l : Ordinal.{0}} (hl : IsSuccLimit l) :
    (∃ r < l, ∀ s < l, r ≤ s → (P.config l).state ≤ (P.config s).state) ∧
    (∀ r < l, ∃ s < l, r ≤ s ∧ (P.config s).state = (P.config l).state) := by
  obtain ⟨M, _, hM⟩ := state_bdd P
  obtain ⟨h1, h2⟩ := liminf_nat hl (f := fun s _ => (P.config s).state) (fun s _ => hM s)
  rw [config_limit P hl]
  refine ⟨h1, fun r hr => ?_⟩
  obtain ⟨s, hs, h⟩ := h2 r hr
  exact ⟨s, hs, h⟩

theorem limit_head {l : Ordinal.{0}} (hl : IsSuccLimit l) (i : Fin P.k) (ξ : Ordinal.{0}) :
    ξ < (P.config l).head i ↔ ∃ r < l, ∀ s < l, r ≤ s →
      (P.config s).state = (P.config l).state → ξ < (P.config s).head i := by
  have h2 := (limit_state (P := P) hl).2
  rw [config_limit P hl] at h2 ⊢
  exact lt_liminf_ord (lim_pos hl) (fun r hr => by
    obtain ⟨s, hs, h⟩ := h2 r hr
    exact ⟨s, hs, h⟩)

theorem limit_tape {l : Ordinal.{0}} (hl : IsSuccLimit l) (i : Fin P.k) (ξ : Ordinal.{0}) :
    (P.config l).tape i ξ = true ↔ ∃ r < l, ∀ s < l, r ≤ s → (P.config s).tape i ξ = true := by
  rw [config_limit P hl]
  simp [limitConfig]

theorem head_le (t : Ordinal.{0}) (i : Fin P.k) : (P.config t).head i ≤ t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases ord_cases t with rfl | ⟨a, rfl⟩ | hl
    · rw [config_zero]
    · have h := ih a (lt_add_one a)
      rw [config_succ]
      unfold Program.step
      split_ifs with h1
      · dsimp only
        split_ifs
        · gcongr
        · exact (moveLeft_le _).trans (h.trans (lt_add_one a).le)
      · exact h.trans (lt_add_one a).le
    · by_contra hc
      push Not at hc
      obtain ⟨r, hr, h⟩ := (limit_head hl i t).1 hc
      obtain ⟨s, hs, hrs, h'⟩ := (limit_state (P := P) hl).2 r hr
      exact absurd ((h s hs hrs h').trans_le (ih s hs)) (not_lt.2 hs.le)

theorem tape_lt (t : Ordinal.{0}) (i : Fin P.k) (ξ : Ordinal.{0}) :
    (P.config t).tape i ξ = true → ξ < t := by
  induction t using WellFoundedLT.induction generalizing ξ with
  | ind t ih =>
    rcases ord_cases t with rfl | ⟨a, rfl⟩ | hl
    · rw [config_zero]; intro h; exact absurd h (by simp)
    · have h := ih a (lt_add_one a) ξ
      rw [config_succ]
      unfold Program.step
      split_ifs with h1
      · dsimp only
        rcases eq_or_ne ξ ((P.config a).head i) with e | e
        · intro _
          rw [e]
          exact lt_of_le_of_lt (head_le a i) (lt_add_one a)
        · rw [Function.update_of_ne e]
          exact fun h2 => (h h2).trans (lt_add_one a)
      · exact fun h2 => (h h2).trans (lt_add_one a)
    · intro h
      obtain ⟨r, hr, h⟩ := (limit_tape hl i ξ).1 h
      exact (ih r hr ξ (h r hr le_rfl)).trans hr

theorem stopped {t : Ordinal.{0}} (h : P.numStates ≤ (P.config t).state) (u : Ordinal.{0})
    (hu : t ≤ u) : (P.config u).state = (P.config t).state := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rcases hu.eq_or_lt with rfl | hlt
    · rfl
    rcases ord_cases u with rfl | ⟨a, rfl⟩ | hl
    · exact absurd hlt not_lt_zero
    · have h1 := ih a (lt_add_one a) (Order.lt_add_one_iff.1 hlt)
      rw [config_succ]
      unfold Program.step
      rw [if_neg (by rw [h1]; exact not_lt.2 h)]
      exact h1
    · obtain ⟨s, hs, hrs, h'⟩ := (limit_state (P := P) hl).2 t hlt
      rw [← h', ih s hs hrs]

end OMA.P323970

namespace OMA.P323970

theorem D0.const' {ι : Type} [Nonempty ι] (p : Prop) : D0 (fun _ : ι → ZFSet.{0} => p) :=
  D0.const (Classical.arbitrary ι) p

theorem D0.all_fin' {ι J : Type} [Nonempty ι] [Finite J] {R : J → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∀ a, R a v) := D0.all_fin (Classical.arbitrary ι) h

theorem D0.ex_fin' {ι J : Type} [Nonempty ι] [Finite J] {R : J → (ι → ZFSet.{0}) → Prop}
    (h : ∀ a, D0 (R a)) : D0 (fun v => ∃ a, R a v) := D0.ex_fin (Classical.arbitrary ι) h

theorem mem_ord {a b : Ordinal.{0}} : a.toZFSet ∈ b.toZFSet ↔ a < b :=
  Ordinal.toZFSet_mem_toZFSet_iff

theorem eq_ord {a b : Ordinal.{0}} : a.toZFSet = b.toZFSet ↔ a = b :=
  Ordinal.toZFSet_injective.eq_iff

theorem bex_ord {R : ZFSet.{0} → Prop} {s : Ordinal.{0}} :
    (∃ x ∈ s.toZFSet, R x) ↔ ∃ a < s, R a.toZFSet := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, mem_ord.2 ha, h⟩

theorem ball_ord {R : ZFSet.{0} → Prop} {s : Ordinal.{0}} :
    (∀ x ∈ s.toZFSet, R x) ↔ ∀ a < s, R a.toZFSet := by
  constructor
  · exact fun h a ha => h _ (mem_ord.2 ha)
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact h a ha

/-- s = a + 1 -/
def IsSuc (s a : ZFSet.{0}) : Prop := a ∈ s ∧ ∀ y ∈ s, y ∈ a ∨ y = a

def IsEmp (s : ZFSet.{0}) : Prop := ∀ y ∈ s, ¬ y ∈ s

def IsLimS (s : ZFSet.{0}) : Prop := (∃ y ∈ s, y ∈ s) ∧ ∀ a ∈ s, ¬ IsSuc s a

theorem isSuc_ord {s a : Ordinal.{0}} : IsSuc s.toZFSet a.toZFSet ↔ s = a + 1 := by
  simp only [IsSuc, ball_ord, mem_ord, eq_ord]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (Order.add_one_le_iff.2 h1)
    by_contra h
    push Not at h
    rcases h2 _ h with h3 | h3
    · exact absurd h3 (not_lt.2 (lt_add_one a).le)
    · exact absurd h3 (lt_add_one a).ne'
  · rintro rfl
    exact ⟨lt_add_one a, fun y hy => (Order.lt_add_one_iff.1 hy).lt_or_eq⟩

theorem isEmp_ord {s : Ordinal.{0}} : IsEmp s.toZFSet ↔ s = 0 := by
  simp only [IsEmp, ball_ord, mem_ord]
  constructor
  · intro h
    by_contra h0
    exact h 0 (pos_iff_ne_zero.2 h0) (pos_iff_ne_zero.2 h0)
  · rintro rfl a ha
    exact absurd ha not_lt_zero

theorem isLim_ord {s : Ordinal.{0}} : IsLimS s.toZFSet ↔ IsSuccLimit s := by
  simp only [IsLimS, bex_ord, ball_ord, mem_ord, isSuc_ord]
  constructor
  · rintro ⟨⟨y, hy, _⟩, h⟩
    rcases ord_cases s with rfl | ⟨a, rfl⟩ | hl
    · exact absurd hy not_lt_zero
    · exact absurd rfl (h a (lt_add_one a))
    · exact hl
  · intro hl
    refine ⟨⟨0, lim_pos hl, lim_pos hl⟩, fun a _ e => ?_⟩
    rw [e] at hl
    exact not_lim_succ hl

section Rule
variable (P : Program) (M : ℕ)

abbrev JJ : Type := Fin M ⊕ (Fin P.k ⊕ Fin P.k)

variable {P M}

def rSt (F : JJ P M → ZFSet.{0}) (q : Fin M) (a : ZFSet.{0}) : Prop := Has (F (.inl q)) a a
def rHd (F : JJ P M → ZFSet.{0}) (i : Fin P.k) (a h : ZFSet.{0}) : Prop :=
  (h ∈ a ∨ h = a) ∧ Has (F (.inr (.inl i))) h a
def rTp (F : JJ P M → ZFSet.{0}) (i : Fin P.k) (a ξ : ZFSet.{0}) : Prop :=
  ξ ∈ a ∧ Has (F (.inr (.inr i))) ξ a

def SucCase (F : JJ P M → ZFSet.{0}) (s : ZFSet.{0})
    (X : ZFSet.{0} → Fin M → (Fin P.k → Bool) → Prop) : Prop :=
  ∃ a ∈ s, IsSuc s a ∧ ∃ q : Fin M, ∃ r : Fin P.k → Bool, (rSt F q a ∧
    ∀ i, (r i = true ↔ ∃ h ∈ a, rHd F i a h ∧ rTp F i a h)) ∧ X a q r

def LimSt (F : JJ P M → ZFSet.{0}) (q : Fin M) (s : ZFSet.{0}) : Prop :=
  (∃ r ∈ s, ∀ a ∈ s, ¬ a ∈ r → ∃ q' : Fin M, q ≤ q' ∧ rSt F q' a) ∧
    ∀ r ∈ s, ∃ a ∈ s, ¬ a ∈ r ∧ rSt F q a

def IsLeft (h ξ : ZFSet.{0}) : Prop := IsSuc h ξ ∨ ((∀ y ∈ h, ¬ IsSuc h y) ∧ IsEmp ξ)

def LimHd (F : JJ P M → ZFSet.{0}) (q : Fin M) (i : Fin P.k) (s ξ : ZFSet.{0}) : Prop :=
  (∀ η ∈ ξ, ∃ r ∈ s, ∀ a ∈ s, ¬ a ∈ r → rSt F q a → ∃ h ∈ s, rHd F i a h ∧ η ∈ h) ∧
    ¬ ∃ r ∈ s, ∀ a ∈ s, ¬ a ∈ r → rSt F q a → ∃ h ∈ s, rHd F i a h ∧ ξ ∈ h

open Classical in
def Rul (P : Program) (M : ℕ) : JJ P M → (JJ P M → ZFSet.{0}) → ZFSet.{0} → ZFSet.{0} →
    (Empty → ZFSet.{0}) → Prop
  | .inl q, F, s, _, _ => (IsEmp s ∧ q.val = 0) ∨ (SucCase F s (fun _ q' r =>
      (if q'.val < P.numStates then P.next q' r else q'.val) = q.val)) ∨ (IsLimS s ∧ LimSt F q s)
  | .inr (.inl i), F, s, ξ, _ => (IsEmp s ∧ IsEmp ξ) ∨ (SucCase F s (fun a q' r =>
      ∃ h ∈ s, rHd F i a h ∧ (if q'.val < P.numStates then (if P.right q' r i then IsSuc ξ h
        else IsLeft h ξ) else ξ = h))) ∨ (IsLimS s ∧ ∃ q, LimSt F q s ∧ LimHd F q i s ξ)
  | .inr (.inr i), F, s, ξ, _ => (SucCase F s (fun a q' r =>
      if q'.val < P.numStates then ((rHd F i a ξ ∧ P.write q' r i = true) ∨
        (¬ rHd F i a ξ ∧ rTp F i a ξ)) else rTp F i a ξ)) ∨
      (IsLimS s ∧ ∃ r ∈ s, ∀ a ∈ s, ¬ a ∈ r → rTp F i a ξ)

theorem rul_d0 : RuleD0 (Rul P M) := by
  rintro (q | i | i)
  · simp only [Rul, IsEmp, SucCase, IsLimS, LimSt, IsSuc, rSt, rHd, rTp]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs
  · simp only [Rul, IsEmp, SucCase, IsLimS, LimSt, IsSuc, rSt, rHd, rTp, LimHd, IsLeft]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs
  · simp only [Rul, IsEmp, SucCase, IsLimS, LimSt, IsSuc, rSt, rHd, rTp]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs

end Rule

end OMA.P323970

namespace OMA.P323970

section Corr
variable {P : Program} {M : ℕ}

/-- the run of the machine as a family of relations -/
def CC (P : Program) (M : ℕ) : JJ P M → Ordinal.{0} → Ordinal.{0} → Prop
  | .inl q, s, _ => (P.config s).state = q.val
  | .inr (.inl i), s, ξ => (P.config s).head i = ξ
  | .inr (.inr i), s, ξ => (P.config s).tape i ξ = true

structure Rd (P : Program) (M : ℕ) (F : JJ P M → ZFSet.{0}) (s : Ordinal.{0}) : Prop where
  st : ∀ a < s, ∀ q, rSt F q a.toZFSet ↔ (P.config a).state = q.val
  hd : ∀ a < s, ∀ i h, rHd F i a.toZFSet (Ordinal.toZFSet h) ↔ (P.config a).head i = h
  tp : ∀ a < s, ∀ i ξ, rTp F i a.toZFSet (Ordinal.toZFSet ξ) ↔ (P.config a).tape i ξ = true

theorem Agr.rd {F : JJ P M → ZFSet.{0}} {s : Ordinal.{0}} (h : Agr (CC P M) F s) : Rd P M F s where
  st a ha q := h a ha (.inl q) a le_rfl
  hd a ha i x := by
    simp only [rHd, mem_ord, eq_ord]
    constructor
    · rintro ⟨h1, h2⟩
      exact (h a ha (.inr (.inl i)) x (h1.elim le_of_lt le_of_eq)).1 h2
    · rintro rfl
      have := head_le (P := P) a i
      exact ⟨this.lt_or_eq, (h a ha (.inr (.inl i)) _ this).2 rfl⟩
  tp a ha i x := by
    simp only [rTp, mem_ord]
    constructor
    · rintro ⟨h1, h2⟩
      exact (h a ha (.inr (.inr i)) x h1.le).1 h2
    · intro h1
      have := tape_lt a i x h1
      exact ⟨this, (h a ha (.inr (.inr i)) _ this.le).2 h1⟩

variable {F : JJ P M → ZFSet.{0}} (hM : ∀ t, (P.config t).state < M)

theorem Rd.sym {a s : Ordinal.{0}} (h : Rd P M F s) (ha : a < s) (r : Fin P.k → Bool) :
    (∀ i, (r i = true ↔ ∃ h ∈ a.toZFSet, rHd F i a.toZFSet h ∧ rTp F i a.toZFSet h)) ↔
      r = fun i => (P.config a).tape i ((P.config a).head i) := by
  simp only [bex_ord, h.hd a ha, h.tp a ha]
  constructor
  · intro h1
    funext i
    rw [Bool.eq_iff_iff, h1 i]
    constructor
    · rintro ⟨x, _, rfl, h2⟩; exact h2
    · intro h2; exact ⟨_, tape_lt _ _ _ h2, rfl, h2⟩
  · rintro rfl i
    constructor
    · intro h2; exact ⟨_, tape_lt _ _ _ h2, rfl, h2⟩
    · rintro ⟨x, _, rfl, h2⟩; exact h2

include hM in
theorem Rd.suc {a : Ordinal.{0}} (h : Rd P M F (a + 1))
    (X : ZFSet.{0} → Fin M → (Fin P.k → Bool) → Prop) :
    SucCase F (a + 1).toZFSet X ↔ X a.toZFSet ⟨(P.config a).state, hM a⟩
      (fun i => (P.config a).tape i ((P.config a).head i)) := by
  have ha := lt_add_one a
  rw [SucCase, bex_ord]
  simp only [isSuc_ord]
  constructor
  · rintro ⟨b, hb, h1, q, r, ⟨h2, h3⟩, h4⟩
    obtain rfl : a = b := by simpa using h1
    have h3 := (h.sym ha r).1 h3
    have h2 := (h.st a ha q).1 h2
    rw [← h3]
    have : (⟨(P.config a).state, hM a⟩ : Fin M) = q := Fin.ext h2
    rw [this]
    exact h4
  · intro h1
    exact ⟨a, ha, rfl, _, _, ⟨(h.st a ha _).2 rfl, (h.sym ha _).2 rfl⟩, h1⟩

theorem sucCase_not {s : Ordinal.{0}} (hs : ∀ a, s ≠ a + 1)
    (X : ZFSet.{0} → Fin M → (Fin P.k → Bool) → Prop) : ¬ SucCase F s.toZFSet X := by
  unfold SucCase
  simp only [bex_ord, isSuc_ord]
  rintro ⟨b, hb, h1, _⟩
  exact hs b h1

include hM in
theorem Rd.limSt {l : Ordinal.{0}} (hl : IsSuccLimit l) (h : Rd P M F l) (q : Fin M) :
    LimSt F q l.toZFSet ↔ (P.config l).state = q.val := by
  unfold LimSt
  simp only [bex_ord, ball_ord, mem_ord, not_lt]
  obtain ⟨⟨r, hr, h1⟩, h2⟩ := limit_state (P := P) hl
  constructor
  · rintro ⟨⟨r', hr', h1'⟩, h2'⟩
    apply le_antisymm
    · obtain ⟨s, hs, h3, h4⟩ := h2' r hr
      rw [← (h.st s hs q).1 h4]
      exact h1 s hs h3
    · obtain ⟨s, hs, h3, h4⟩ := h2 r' hr'
      obtain ⟨q', hq, h5⟩ := h1' s hs h3
      rw [← h4, (h.st s hs q').1 h5]
      exact hq
  · intro h3
    refine ⟨⟨r, hr, fun a ha hra => ⟨⟨_, hM a⟩, ?_, (h.st a ha _).2 rfl⟩⟩, fun r' hr' => ?_⟩
    · have := h1 a ha hra
      rw [h3] at this
      exact this
    · obtain ⟨s, hs, h4, h5⟩ := h2 r' hr'
      exact ⟨s, hs, h4, (h.st s hs q).2 (h5.trans h3)⟩

theorem Rd.limHd {l : Ordinal.{0}} (hl : IsSuccLimit l) (h : Rd P M F l) (q : Fin M)
    (hq : (P.config l).state = q.val) (i : Fin P.k) (ξ : Ordinal.{0}) :
    LimHd F q i l.toZFSet ξ.toZFSet ↔ (P.config l).head i = ξ := by
  have key : ∀ η : Ordinal.{0}, (∃ r ∈ l.toZFSet, ∀ a ∈ l.toZFSet, ¬ a ∈ r → rSt F q a →
      ∃ h ∈ l.toZFSet, rHd F i a h ∧ η.toZFSet ∈ h) ↔ η < (P.config l).head i := by
    intro η
    rw [limit_head hl i η]
    simp only [bex_ord, ball_ord, mem_ord, not_lt]
    constructor
    · rintro ⟨r, hr, h1⟩
      refine ⟨r, hr, fun s hs hrs h2 => ?_⟩
      obtain ⟨x, hx, h3, h4⟩ := h1 s hs hrs ((h.st s hs q).2 (h2.trans hq))
      rw [(h.hd s hs i x).1 h3]
      exact h4
    · rintro ⟨r, hr, h1⟩
      refine ⟨r, hr, fun s hs hrs h2 => ?_⟩
      have h3 := h1 s hs hrs (((h.st s hs q).1 h2).trans hq.symm)
      exact ⟨_, (head_le s i).trans_lt hs, (h.hd s hs i _).2 rfl, h3⟩
  unfold LimHd
  rw [key ξ, ball_ord]
  simp only [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (not_lt.1 h2) ?_
    by_contra h3
    exact absurd (h1 _ (not_le.1 h3)) (lt_irrefl _)
  · rintro rfl
    exact ⟨fun _ h => h, lt_irrefl _⟩

theorem isLeft_ord {h ξ : Ordinal.{0}} : IsLeft h.toZFSet ξ.toZFSet ↔ ξ = moveLeft h := by
  simp only [IsLeft, isSuc_ord, ball_ord, isEmp_ord]
  rcases ord_cases h with rfl | ⟨a, rfl⟩ | hl
  · rw [moveLeft_zero]
    constructor
    · rintro (h | h)
      · exact absurd h (add_pos_of_right one_pos ξ).ne
      · exact h.2
    · rintro rfl
      exact .inr ⟨fun y hy => absurd hy not_lt_zero, rfl⟩
  · rw [moveLeft_succ]
    constructor
    · rintro (h | h)
      · simpa using h.symm
      · exact absurd rfl (h.1 a (lt_add_one a))
    · rintro rfl; exact .inl rfl
  · rw [moveLeft_lim hl]
    constructor
    · rintro (h | h)
      · exact absurd (h ▸ hl) not_lim_succ
      · exact h.2
    · rintro rfl
      exact .inr ⟨fun y _ e => absurd (e ▸ hl) not_lim_succ, rfl⟩

include hM in
theorem rul_corr {s : Ordinal.{0}} (h : Rd P M F s) (j : JJ P M) (ξ : Ordinal.{0})
    (p : Empty → ZFSet.{0}) : Rul P M j F s.toZFSet ξ.toZFSet p ↔ CC P M j s ξ := by
  rcases ord_cases s with rfl | ⟨a, rfl⟩ | hl
  · have hs : ∀ X, ¬ SucCase F (0 : Ordinal.{0}).toZFSet X :=
      sucCase_not (fun a => (add_pos_of_right one_pos a).ne)
    have hli : ¬ IsLimS (0 : Ordinal.{0}).toZFSet := by
      rw [isLim_ord]; exact Ordinal.not_isSuccLimit_zero
    have he : IsEmp (0 : Ordinal.{0}).toZFSet := isEmp_ord.2 rfl
    rcases j with q | i | i
    · simp only [Rul, hs, hli, he, CC, config_zero, true_and, false_or, false_and, or_false]
      exact eq_comm
    · simp only [Rul, hs, hli, he, CC, config_zero, true_and, false_or, false_and, or_false]
      rw [isEmp_ord]
      exact eq_comm
    · simp only [Rul, hs, hli, CC, config_zero, false_and, or_false]
      simp
  · have hs := h.suc hM
    have hli : ¬ IsLimS (a + 1).toZFSet := by rw [isLim_ord]; exact not_lim_succ
    have he : ¬ IsEmp (a + 1).toZFSet := by
      rw [isEmp_ord]; exact (add_pos_of_right one_pos a).ne'
    have ha := lt_add_one a
    have hex : ∀ i (R : ZFSet.{0} → Prop), (∃ h ∈ (a + 1).toZFSet, rHd F i a.toZFSet h ∧ R h) ↔
        R ((P.config a).head i).toZFSet := by
      intro i R
      simp only [bex_ord, h.hd a ha]
      constructor
      · rintro ⟨_, _, rfl, h⟩; exact h
      · intro h
        exact ⟨_, (head_le a i).trans_lt ha, rfl, h⟩
    rcases j with q | i | i
    · simp only [Rul, hs, hli, he, CC, config_succ, false_or, false_and, or_false, Program.step]
      split_ifs <;> rfl
    · simp only [Rul, hs, hli, he, CC, config_succ, false_or, false_and, or_false, Program.step, hex]
      split_ifs with h1 h2
      · simp only [isSuc_ord, h2, if_true]; exact eq_comm
      · simp only [isLeft_ord, h2]; exact eq_comm
      · simp only [eq_ord]; exact eq_comm
    · simp only [Rul, hs, hli, CC, config_succ, false_and, or_false, Program.step, h.hd a ha,
        h.tp a ha]
      split_ifs with h1
      · dsimp only
        rcases eq_or_ne ξ ((P.config a).head i) with e | e
        · subst e
          rw [Function.update_self]
          simp
        · rw [Function.update_of_ne e]
          simp [e.symm]
      · rfl
  · have hs : ∀ X, ¬ SucCase F s.toZFSet X :=
      sucCase_not (fun a e => not_lim_succ (e ▸ hl))
    have hli : IsLimS s.toZFSet := isLim_ord.2 hl
    have he : ¬ IsEmp s.toZFSet := by
      rw [isEmp_ord]; exact (lim_pos hl).ne'
    rcases j with q | i | i
    · simp only [Rul, hs, hli, he, CC, false_or, false_and, true_and]
      exact h.limSt hM hl q
    · simp only [Rul, hs, hli, he, CC, false_or, false_and, true_and]
      constructor
      · rintro ⟨q, h1, h2⟩
        exact (h.limHd hl q ((h.limSt hM hl q).1 h1) i ξ).1 h2
      · intro h1
        exact ⟨⟨_, hM s⟩, (h.limSt hM hl _).2 rfl, (h.limHd hl _ rfl i ξ).2 h1⟩
    · simp only [Rul, hs, hli, CC, false_or, true_and]
      rw [limit_tape hl]
      simp only [bex_ord, ball_ord, mem_ord, not_lt]
      constructor
      · rintro ⟨r, hr, h1⟩
        exact ⟨r, hr, fun a ha hra => (h.tp a ha i ξ).1 (h1 a ha hra)⟩
      · rintro ⟨r, hr, h1⟩
        exact ⟨r, hr, fun a ha hra => (h.tp a ha i ξ).2 (h1 a ha hra)⟩

include hM in
/-- the codes of the runs belong to the admissible levels -/
theorem run_mem {γ : Ordinal.{0}} (hγ : Admissible γ) : ∀ t < γ, ∃ F : JJ P M → ZFSet.{0},
    (∀ j, F j ∈ L γ) ∧ RunRel (Rul P M) F t.toZFSet Empty.elim ∧ Agr (CC P M) F t := by
  have hC : ∀ s < γ, ∀ F, Agr (CC P M) F s → ∀ j, ∀ ξ ≤ s,
      (Rul P M j F s.toZFSet ξ.toZFSet Empty.elim ↔ CC P M j s ξ) :=
    fun s _ F hF j ξ _ => rul_corr hM hF.rd j ξ _
  intro t ht
  obtain ⟨F, h1, h2⟩ := run_exists hγ rul_d0 (fun i => i.elim) hC t ht
  exact ⟨F, h1, (runRel_iff hC ht.le).2 h2, h2⟩

include hM in
theorem run_agr {t : Ordinal.{0}} (h : RunRel (Rul P M) F t.toZFSet Empty.elim) :
    Agr (CC P M) F t :=
  (runRel_iff (γ := t) (fun _ _ _ hF j ξ _ => rul_corr hM hF.rd j ξ _) le_rfl).1 h

end Corr

end OMA.P323970

namespace OMA.P323970

/-- the sentence saying that the machine stops -/
def StopR (P : Program) (M : ℕ) (G : JJ P M ⊕ Unit → ZFSet.{0}) : Prop :=
  (G (.inr ())).IsOrdinal ∧ RunRel (Rul P M) (fun j => G (.inl j)) (G (.inr ())) Empty.elim ∧
    ∃ s ∈ G (.inr ()), ∃ q : Fin M, P.numStates ≤ q.val ∧ rSt (fun j => G (.inl j)) q s

theorem stopR_d0 (P : Program) (M : ℕ) : D0 (StopR P M) := by
  unfold StopR
  refine D0.and (D0.ord _) (D0.and ?_ ?_)
  · have := RunRel.d0 (rul_d0 (P := P) (M := M)) (fun j => (Sum.inl j : JJ P M ⊕ Unit)) (.inr ())
      Empty.elim
    refine this.congr (fun v => ?_)
    have : (Empty.elim : Empty → ZFSet.{0}) = fun i => v (Empty.elim i) := by funext i; exact i.elim
    rw [this]
  · unfold rSt
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs

theorem stop_sent (P : Program) : ∃ ψ : Fml 0, IsSigma1 ψ ∧
    (∀ β, Sat (L β) ψ Fin.elim0 → ∃ t < β, P.numStates ≤ (P.config t).state) ∧
    (∀ γ, Admissible γ → ∀ t < γ, P.numStates ≤ (P.config t).state → Sat (L γ) ψ Fin.elim0) := by
  obtain ⟨M, _, hM⟩ := state_bdd P
  obtain ⟨ψ, h1, h2⟩ := sig1_block (stopR_d0 P M)
  refine ⟨ψ, h1, fun β h => ?_, fun γ hγ t ht hs => ?_⟩
  · obtain ⟨G, hG, ho, hr, s, hs, q, hq, hst⟩ := (h2 (L β) (L_trn β)).1 h
    obtain ⟨τ, hτ, e⟩ := ord_of_mem ho (hG _)
    rw [e] at hr hs
    obtain ⟨σ, hσ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hs
    have hA := (run_agr hM hr).rd
    exact ⟨σ, hσ.trans hτ, by rw [(hA.st σ hσ q).1 hst]; exact hq⟩
  · have ht1 := lim_succ hγ.1 ht
    obtain ⟨F, hF, hr, hA⟩ := run_mem hM hγ (t + 1) ht1
    refine (h2 (L γ) (L_trn γ)).2 ⟨fun j => j.elim F (fun _ => (t + 1).toZFSet), ?_, ?_, hr, ?_⟩
    · rintro (j | j)
      · exact hF j
      · exact ord_mem_L.2 ht1
    · exact ZFSet.isOrdinal_toZFSet _
    · exact ⟨t.toZFSet, mem_ord.2 (lt_add_one t), ⟨_, hM t⟩, hs,
        (hA.rd.st t (lt_add_one t) _).2 rfl⟩

/-- the only place where stability is used: nothing is clockable between beta and beta++ -/
theorem no_clockable {β : Ordinal.{0}}
    (h : Sigma1Elementary β (nextAdmissible (nextAdmissible β))) (c : Ordinal.{0}) (h1 : β ≤ c)
    (h2 : c < nextAdmissible (nextAdmissible β)) : ¬ Clockable c := by
  rintro ⟨P, h3, h4⟩
  obtain ⟨ψ, h5, h6, h7⟩ := stop_sent P
  have hγ := (nextAdm_spec (nextAdmissible β)).1
  have h8 := h7 _ hγ (c + 1) (lim_succ hγ.1 h2) h4
  obtain ⟨t, ht, h9⟩ := h6 β ((h.2 0 ψ h5 Fin.elim0 (fun i => i.elim0)).2 h8)
  have := stopped h9 c (ht.le.trans h1)
  omega

def BdR (P : Program) (M : ℕ) (j : Fin P.k) (G : JJ P M ⊕ Bool → ZFSet.{0}) (x : ZFSet.{0})
    (v : Unit → ZFSet.{0}) : Prop :=
  (G (.inr true)).IsOrdinal ∧ G (.inr false) ∈ G (.inr true) ∧ (¬ G (.inr false) ∈ v ()) ∧
    RunRel (Rul P M) (fun j => G (.inl j)) (G (.inr true)) Empty.elim ∧
    ∀ ξ ∈ x, rTp (fun j => G (.inl j)) j (G (.inr false)) ξ

theorem run_bound {P : Program} {γ : Ordinal.{0}} (hγ : Admissible γ) (j : Fin P.k)
    {t0 ν : Ordinal.{0}} (ht0 : t0 < γ) (hν : ν < γ)
    (H : ∀ ν' < ν, ∃ t < γ, t0 ≤ t ∧ ∀ ξ < ν', (P.config t).tape j ξ = true) :
    ∃ b < γ, ∀ ν' < ν, ∃ t < b, t0 ≤ t ∧ ∀ ξ < ν', (P.config t).tape j ξ = true := by
  obtain ⟨M, _, hM⟩ := state_bdd P
  obtain ⟨δ, hδ, h⟩ := collM hγ (R := BdR P M j) (by
    unfold BdR
    refine D0.and (D0.ord _) (D0.and (D0.mem _ _) (D0.and (D0.mem _ _).not (D0.and ?_ ?_)))
    · have := RunRel.d0 (rul_d0 (P := P) (M := M))
        (fun j => (Sum.inl (Sum.inl j) : (JJ P M ⊕ Bool) ⊕ Option Unit)) (.inl (.inr true)) Empty.elim
      refine this.congr (fun v => ?_)
      have : (Empty.elim : Empty → ZFSet.{0}) = fun i => v (Empty.elim i) := by
        funext i; exact i.elim
      rw [this]
    · unfold rTp
      repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs) (fun _ => t0.toZFSet) (fun _ => ord_mem_L.2 ht0) ν.toZFSet (ord_mem_L.2 hν) (by
    rw [ball_ord]
    intro ν' hν'
    obtain ⟨t, ht, h1, h2⟩ := H ν' hν'
    have ht1 := lim_succ hγ.1 ht
    obtain ⟨F, hF, hr, hA⟩ := run_mem hM hγ (t + 1) ht1
    refine ⟨Sum.elim F (fun b => cond b (t + 1).toZFSet t.toZFSet), ?_, ?_, ?_, ?_, hr, ?_⟩
    · rintro (j | _ | _)
      · exact hF j
      · exact ord_mem_L.2 ht
      · exact ord_mem_L.2 ht1
    · exact ZFSet.isOrdinal_toZFSet _
    · exact mem_ord.2 (lt_add_one t)
    · exact fun h => absurd (mem_ord.1 h) (not_lt.2 h1)
    · rw [ball_ord]
      exact fun ξ hξ => (hA.rd.tp t (lt_add_one t) j ξ).2 (h2 ξ hξ))
  refine ⟨δ, hδ, fun ν' hν' => ?_⟩
  obtain ⟨G, hG, h1, h2, h3, h4, h5⟩ := h _ (mem_ord.2 hν')
  obtain ⟨T, hT, e⟩ := ord_of_mem h1 (hG _)
  rw [e] at h2 h4
  obtain ⟨t, ht, e2⟩ := Ordinal.mem_toZFSet_iff.1 h2
  rw [← e2] at h3 h5
  have hA := (run_agr hM h4).rd
  rw [ball_ord] at h5
  exact ⟨t, ht.trans hT, not_lt.1 (fun h => h3 (mem_ord.2 h)),
    fun ξ hξ => (hA.tp t ht j ξ).1 (h5 ξ hξ)⟩

end OMA.P323970

namespace OMA.P323970

theorem dm_div {θ x y : Ordinal.{0}} (h : y < θ) : (θ * x + y) / θ = x := by
  have h0 : θ ≠ 0 := (pos_of_gt h).ne'
  rw [Ordinal.mul_add_div _ h0, Ordinal.div_eq_zero_of_lt h, add_zero]

theorem dm_mod {θ x y : Ordinal.{0}} (h : y < θ) : (θ * x + y) % θ = y := by
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt h]

theorem dm_lt {θ x y x' y' : Ordinal.{0}} (h : y < θ) (h' : x < x') : θ * x + y < θ * x' + y' := by
  calc θ * x + y < θ * x + θ := by gcongr
    _ = θ * (x + 1) := by rw [mul_add, mul_one]
    _ ≤ θ * x' := by gcongr; exact Order.add_one_le_iff.2 h'
    _ ≤ _ := le_self_add

def rg {J : Type} (F : J → ZFSet.{0}) (j : J) (x s : ZFSet.{0}) : Prop :=
  (x ∈ s ∨ x = s) ∧ Has (F j) x s

theorem Agr.rg {J : Type} {C : J → Ordinal.{0} → Ordinal.{0} → Prop} {F : J → ZFSet.{0}}
    {s : Ordinal.{0}} (h : Agr C F s) (hle : ∀ j s x, C j s x → x ≤ s) {s' : Ordinal.{0}}
    (hs : s' < s) (j : J) (x : Ordinal.{0}) :
    P323970.rg F j x.toZFSet s'.toZFSet ↔ C j s' x := by
  simp only [P323970.rg, mem_ord, eq_ord]
  constructor
  · rintro ⟨h1, h2⟩
    exact (h s' hs j x (h1.elim le_of_lt le_of_eq)).1 h2
  · intro h1
    have := hle j s' x h1
    exact ⟨this.lt_or_eq, (h s' hs j x this).2 h1⟩

abbrev J3 := Bool ⊕ Unit

def Cdm (θ : Ordinal.{0}) : J3 → Ordinal.{0} → Ordinal.{0} → Prop
  | .inl true, s, x => s / θ = x
  | .inl false, s, y => s % θ = y
  | .inr _, s, x => ∃ n : ℕ, x = n ∧ s = θ ^ n

def QQ (F : J3 → ZFSet.{0}) (s x y θ : ZFSet.{0}) : Prop :=
  y ∈ θ ∧ (∀ s' ∈ s, ∃ x' ∈ s, ∃ y' ∈ s, rg F (.inl true) x' s' ∧ rg F (.inl false) y' s' ∧
      (x' ∈ x ∨ (x' = x ∧ y' ∈ y))) ∧
    (∀ x' ∈ x, ∀ y' ∈ θ, ∃ s' ∈ s, rg F (.inl true) x' s' ∧ rg F (.inl false) y' s') ∧
    (∀ y' ∈ y, ∃ s' ∈ s, rg F (.inl true) x s' ∧ rg F (.inl false) y' s')

def Rdm : J3 → (J3 → ZFSet.{0}) → ZFSet.{0} → ZFSet.{0} → (Unit → ZFSet.{0}) → Prop
  | .inl true, F, s, x, p => ∃ y ∈ p (), QQ F s x y (p ())
  | .inl false, F, s, y, p => (∃ x ∈ s, QQ F s x y (p ())) ∨ QQ F s s y (p ())
  | .inr _, F, s, x, p => (IsEmp x ∧ (∃ y ∈ s, y ∈ s) ∧ ∀ y ∈ s, IsEmp y) ∨
      ∃ x' ∈ x, IsSuc x x' ∧ ∃ t ∈ s, rg F (.inr ()) x' t ∧ ∃ y ∈ p (), IsEmp y ∧ QQ F s t y (p ())

theorem rdm_d0 : RuleD0 Rdm := by
  rintro ((_ | _) | i)
  · simp only [Rdm, QQ, rg]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs
  · simp only [Rdm, QQ, rg]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs
  · simp only [Rdm, QQ, rg, IsEmp, IsSuc]
    repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs

theorem nat_le_pow {θ : Ordinal.{0}} (hθ : 1 < θ) (n : ℕ) : (n : Ordinal.{0}) ≤ θ ^ n ∧ 0 < θ ^ n := by
  have h0 : 0 < θ := zero_lt_one.trans hθ
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : θ ^ n < θ ^ (n + 1) := by
      rw [pow_succ]
      calc θ ^ n = θ ^ n * 1 := (mul_one _).symm
        _ < θ ^ n * θ := mul_lt_mul_of_pos_left hθ ih.2
    refine ⟨?_, ih.2.trans h1⟩
    push_cast
    exact Order.add_one_le_iff.2 (ih.1.trans_lt h1)

theorem cdm_le {θ : Ordinal.{0}} (hθ : 1 < θ) : ∀ j s x, Cdm θ j s x → x ≤ s := by
  have h0 : 0 < θ := zero_lt_one.trans hθ
  rintro ((_ | _) | _) s x
  · rintro rfl
    conv_rhs => rw [← Ordinal.div_add_mod s θ]
    exact le_add_self
  · rintro rfl
    conv_rhs => rw [← Ordinal.div_add_mod s θ]
    exact (Ordinal.le_mul_right _ h0).trans le_self_add
  · rintro ⟨n, rfl, rfl⟩
    exact (nat_le_pow hθ n).1

theorem qq_iff {θ : Ordinal.{0}} (hθ : 1 < θ) {F : J3 → ZFSet.{0}} {s : Ordinal.{0}}
    (h : Agr (Cdm θ) F s) (x y : Ordinal.{0}) :
    QQ F s.toZFSet x.toZFSet y.toZFSet θ.toZFSet ↔ y < θ ∧ s = θ * x + y := by
  have h0 : 0 < θ := zero_lt_one.trans hθ
  have hr := fun s' (hs : s' < s) => h.rg (cdm_le hθ) hs
  have e1 : QQ F s.toZFSet x.toZFSet y.toZFSet θ.toZFSet ↔ y < θ ∧
      (∀ s' < s, s' / θ < x ∨ (s' / θ = x ∧ s' % θ < y)) ∧
      (∀ x' < x, ∀ y' < θ, ∃ s' < s, s' / θ = x' ∧ s' % θ = y') ∧
      (∀ y' < y, ∃ s' < s, s' / θ = x ∧ s' % θ = y') := by
    unfold QQ
    simp only [bex_ord, ball_ord, mem_ord, eq_ord]
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
    · refine forall₂_congr fun s' hs => ?_
      simp only [hr s' hs, Cdm]
      constructor
      · rintro ⟨_, _, _, _, rfl, rfl, h⟩; exact h
      · intro h
        exact ⟨_, (cdm_le hθ (.inl true) s' _ rfl).trans_lt hs, _,
          (cdm_le hθ (.inl false) s' _ rfl).trans_lt hs, rfl, rfl, h⟩
    · refine forall₂_congr fun x' _ => forall₂_congr fun y' _ => exists_congr fun s' => ?_
      refine and_congr_right fun hs => ?_
      simp only [hr s' hs, Cdm]
    · refine forall₂_congr fun y' _ => exists_congr fun s' => ?_
      refine and_congr_right fun hs => ?_
      simp only [hr s' hs, Cdm]
  rw [e1]
  refine and_congr_right fun hy => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    apply le_antisymm
    · by_contra hc
      have := h1 _ (not_le.1 hc)
      rw [dm_div hy, dm_mod hy] at this
      simp at this
    · by_contra hc
      have hc := not_le.1 hc
      have key : ∃ s' < s, s' / θ = s / θ ∧ s' % θ = s % θ := by
        have hm := Ordinal.mod_lt s h0.ne'
        have hd := Ordinal.div_add_mod s θ
        rcases lt_trichotomy (s / θ) x with h4 | h4 | h4
        · exact h2 _ h4 _ hm
        · rw [h4]
          refine h3 _ ?_
          rw [← hd, h4] at hc
          exact lt_of_add_lt_add_left hc
        · have := dm_lt (y' := s % θ) hy h4
          rw [hd] at this
          exact absurd this (not_lt.2 hc.le)
      obtain ⟨s', hs, h4, h5⟩ := key
      have : s' = s := by rw [← Ordinal.div_add_mod s' θ, h4, h5, Ordinal.div_add_mod]
      exact absurd hs (this ▸ lt_irrefl _)
  · rintro rfl
    refine ⟨fun s' hs => ?_, fun x' hx y' hy' => ?_, fun y' hy' => ?_⟩
    · have hm := Ordinal.mod_lt s' h0.ne'
      have hd := Ordinal.div_add_mod s' θ
      rcases lt_trichotomy (s' / θ) x with h4 | h4 | h4
      · exact .inl h4
      · refine .inr ⟨h4, ?_⟩
        rw [← hd, h4] at hs
        exact lt_of_add_lt_add_left hs
      · have := dm_lt (y' := s' % θ) hy h4
        rw [hd] at this
        exact absurd this (not_lt.2 hs.le)
    · exact ⟨_, dm_lt hy' hx, dm_div hy', dm_mod hy'⟩
    · exact ⟨_, by gcongr, dm_div (hy'.trans hy), dm_mod (hy'.trans hy)⟩

theorem rdm_corr {θ : Ordinal.{0}} (hθ : 1 < θ) {F : J3 → ZFSet.{0}} {s : Ordinal.{0}}
    (h : Agr (Cdm θ) F s) (j : J3) (x : Ordinal.{0}) (hx : x ≤ s) :
    Rdm j F s.toZFSet x.toZFSet (fun _ => θ.toZFSet) ↔ Cdm θ j s x := by
  have h0 : 0 < θ := zero_lt_one.trans hθ
  have hm := Ordinal.mod_lt s h0.ne'
  have hd := Ordinal.div_add_mod s θ
  rcases j with (_ | _) | _
  · simp only [Rdm, bex_ord, qq_iff hθ h, Cdm]
    constructor
    · rintro (⟨a, _, h1, rfl⟩ | ⟨h1, h2⟩)
      · exact dm_mod h1
      · conv_lhs => rw [h2]
        exact dm_mod h1
    · rintro rfl
      rcases (cdm_le hθ (.inl true) s _ rfl).lt_or_eq with h1 | h1
      · exact .inl ⟨_, h1, hm, hd.symm⟩
      · refine .inr ⟨hm, ?_⟩
        conv_lhs => rw [← hd, h1]
  · simp only [Rdm, bex_ord, qq_iff hθ h, Cdm]
    constructor
    · rintro ⟨y, _, h1, rfl⟩; exact dm_div h1
    · rintro rfl; exact ⟨_, hm, hm, hd.symm⟩
  · simp only [Rdm, bex_ord, ball_ord, mem_ord, isEmp_ord, isSuc_ord, qq_iff hθ h, Cdm]
    constructor
    · rintro (⟨rfl, ⟨y, hy, _⟩, h2⟩ | ⟨x', hx', rfl, t, ht, h3, y, _, rfl, _, h5⟩)
      · refine ⟨0, by simp, ?_⟩
        rw [pow_zero]
        apply le_antisymm
        · by_contra h4
          exact absurd (h2 1 (not_le.1 h4)) one_ne_zero
        · exact Order.one_le_iff_pos.2 (pos_of_gt hy)
      · obtain ⟨n, rfl, rfl⟩ := (h.rg (cdm_le hθ) ht (.inr ()) x').1 h3
        exact ⟨n + 1, by push_cast; rfl, by rw [h5, add_zero, pow_succ']⟩
    · rintro ⟨n, rfl, rfl⟩
      rcases n with _ | n
      · left
        simp only [Nat.cast_zero, pow_zero, true_and]
        exact ⟨⟨0, one_pos, one_pos⟩, fun a ha => Order.lt_one_iff.1 ha⟩
      · right
        have h1 : θ ^ n < θ ^ (n + 1) := by
          rw [pow_succ]
          calc θ ^ n = θ ^ n * 1 := (mul_one _).symm
            _ < θ ^ n * θ := mul_lt_mul_of_pos_left hθ (nat_le_pow hθ n).2
        refine ⟨n, by push_cast; exact lt_add_one _, by push_cast; rfl, θ ^ n, h1, ?_, 0, h0, rfl, h0,
          by rw [add_zero, pow_succ']⟩
        exact (h.rg (cdm_le hθ) h1 (.inr ()) n).2 ⟨n, rfl, rfl⟩

end OMA.P323970

namespace OMA.P323970

def BdC (j : J3) (G : J3 ⊕ Bool → ZFSet.{0}) (x : ZFSet.{0}) (v : Bool → ZFSet.{0}) : Prop :=
  (G (.inr true)).IsOrdinal ∧ G (.inr false) ∈ G (.inr true) ∧ (¬ G (.inr false) ∈ v false) ∧
    RunRel Rdm (fun j => G (.inl j)) (G (.inr true)) (fun _ => v true) ∧
    rg (fun j => G (.inl j)) j x (G (.inr false))

theorem dm_bound {γ θ z0 ν : Ordinal.{0}} (hγ : Admissible γ) (hθ : 1 < θ) (hθγ : θ < γ)
    (hz : z0 < γ) (hν : ν < γ) (j : J3) (H : ∀ ξ < ν, ∃ s < γ, z0 ≤ s ∧ Cdm θ j s ξ) :
    ∃ b < γ, ∀ ξ < ν, ∃ s < b, z0 ≤ s ∧ Cdm θ j s ξ := by
  have hC : ∀ s < γ, ∀ F, Agr (Cdm θ) F s → ∀ j, ∀ ξ ≤ s,
      (Rdm j F s.toZFSet ξ.toZFSet (fun _ => θ.toZFSet) ↔ Cdm θ j s ξ) :=
    fun s _ F hA j x hx => rdm_corr hθ hA j x hx
  obtain ⟨δ, hδ, h⟩ := collM hγ (R := BdC j) (by
    unfold BdC
    refine D0.and (D0.ord _) (D0.and (D0.mem _ _) (D0.and (D0.mem _ _).not (D0.and ?_ ?_)))
    · exact RunRel.d0 rdm_d0 (fun j => (Sum.inl (Sum.inl j) : (J3 ⊕ Bool) ⊕ Option Bool))
        (.inl (.inr true)) (fun _ => .inr (some true))
    · unfold rg
      repeat' first | exact D0.mem _ _ | exact D0.eq _ _ | exact D0.has _ _ _ | exact D0.const' _ | apply D0.and | apply D0.or | apply D0.not | apply D0.ball | apply D0.bex | apply D0.iff | apply D0.imp | (apply D0.all_fin'; intro _) | (apply D0.ex_fin'; intro _) | split_ifs) (fun b => cond b θ.toZFSet z0.toZFSet)
      (by rintro (_ | _); exacts [ord_mem_L.2 hz, ord_mem_L.2 hθγ]) ν.toZFSet (ord_mem_L.2 hν) (by
    rw [ball_ord]
    intro ξ hξ
    obtain ⟨s, hs, h1, h2⟩ := H ξ hξ
    have hs1 := lim_succ hγ.1 hs
    obtain ⟨F, hF, hA⟩ := run_exists hγ rdm_d0 (p := fun _ => θ.toZFSet)
      (fun _ => ord_mem_L.2 hθγ) hC (s + 1) hs1
    refine ⟨Sum.elim F (fun b => cond b (s + 1).toZFSet s.toZFSet), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (j | _ | _)
      · exact hF j
      · exact ord_mem_L.2 hs
      · exact ord_mem_L.2 hs1
    · exact ZFSet.isOrdinal_toZFSet _
    · exact mem_ord.2 (lt_add_one s)
    · exact fun h => absurd (mem_ord.1 h) (not_lt.2 h1)
    · exact (runRel_iff hC hs1.le).2 hA
    · exact (hA.rg (cdm_le hθ) (lt_add_one s) j ξ).2 h2)
  refine ⟨δ, hδ, fun ξ hξ => ?_⟩
  obtain ⟨G, hG, h1, h2, h3, h4, h5⟩ := h _ (mem_ord.2 hξ)
  obtain ⟨T, hT, e⟩ := ord_of_mem h1 (hG _)
  rw [e] at h2 h4
  obtain ⟨t, ht, e2⟩ := Ordinal.mem_toZFSet_iff.1 h2
  rw [← e2] at h3 h5
  have hA := (runRel_iff hC (hT.trans hδ).le).1 h4
  exact ⟨t, ht.trans hT, not_lt.1 (fun h => h3 (mem_ord.2 h)), (hA.rg (cdm_le hθ) ht j ξ).1 h5⟩

theorem adm_madd {γ θ x : Ordinal.{0}} (hγ : Admissible γ) (hθ : 1 < θ) (hθγ : θ < γ)
    (hx : θ * x < γ) (y : Ordinal.{0}) (hy : y ≤ θ) : θ * x + y < γ := by
  induction y using Ordinal.induction with
  | _ y ih =>
    rcases ord_cases y with rfl | ⟨a, rfl⟩ | hl
    · simpa using hx
    · rw [← add_assoc]
      have ha : a < a + 1 := lt_add_one a
      exact lim_succ hγ.1 (ih a ha (ha.le.trans hy))
    · obtain ⟨b, hb, h⟩ := dm_bound hγ hθ hθγ hx (hy.trans_lt hθγ) (.inl false) (fun ξ hξ =>
        ⟨θ * x + ξ, ih ξ hξ (hξ.le.trans hy), le_self_add, dm_mod (hξ.trans_le hy)⟩)
      refine lt_of_le_of_lt ?_ hb
      rw [Ordinal.add_le_iff_of_isSuccLimit hl]
      intro ξ hξ
      obtain ⟨s, hs, h1, h2⟩ := h ξ hξ
      refine le_trans ?_ hs.le
      have h3 : s % θ = ξ := h2
      rw [← h3, ← Ordinal.div_add_mod s θ]
      have h0 : θ ≠ 0 := (zero_lt_one.trans hθ).ne'
      have h4 : x ≤ s / θ := (Ordinal.le_div h0).2 h1
      rw [Ordinal.mul_add_mod_self, Ordinal.mod_mod]
      gcongr

theorem adm_mul {γ θ x : Ordinal.{0}} (hγ : Admissible γ) (hθγ : θ < γ) (hx : x < γ) :
    θ * x < γ := by
  have hγ0 : 0 < γ := lim_pos hγ.1
  rcases le_or_gt θ 1 with h1 | hθ
  · rcases Order.le_one_iff.1 h1 with rfl | rfl
    · simpa using hγ0
    · simpa using hx
  induction x using Ordinal.induction with
  | _ x ih =>
    rcases ord_cases x with rfl | ⟨a, rfl⟩ | hl
    · simpa using hγ0
    · rw [mul_add, mul_one]
      have ha : a < a + 1 := lt_add_one a
      exact adm_madd hγ hθ hθγ (ih a ha (ha.trans hx)) θ le_rfl
    · obtain ⟨b, hb, h⟩ := dm_bound hγ hθ hθγ hγ0 hx (.inl true) (fun ξ hξ =>
        ⟨θ * ξ, ih ξ hξ (hξ.trans hx), bot_le, by
          have := dm_div (x := ξ) (zero_lt_one.trans hθ)
          rwa [add_zero] at this⟩)
      refine lt_of_le_of_lt ?_ hb
      rw [Ordinal.mul_le_iff_of_isSuccLimit hl]
      intro ξ hξ
      obtain ⟨s, hs, _, h2⟩ := h ξ hξ
      refine le_trans ?_ hs.le
      have h3 : s / θ = ξ := h2
      rw [← h3]
      exact Ordinal.mul_div_le s θ

theorem adm_add {γ a b : Ordinal.{0}} (hγ : Admissible γ) (ha : a < γ) (hb : b < γ) :
    a + b < γ := by
  have h2 : (max a b + 2 : Ordinal.{0}) < γ := by
    have := lim_succ hγ.1 (lim_succ hγ.1 (max_lt ha hb))
    rwa [add_assoc, one_add_one_eq_two] at this
  have h3 : (2 : Ordinal.{0}) < γ := lt_of_le_of_lt le_add_self h2
  refine lt_of_le_of_lt ?_ (adm_mul hγ (max_lt ha hb) h3)
  rw [← one_add_one_eq_two, mul_add, mul_one]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem adm_pow {γ θ : Ordinal.{0}} (hγ : Admissible γ) (hω : Ordinal.omega0 < γ) (hθ : 1 < θ)
    (hθγ : θ < γ) : ∃ b < γ, ∀ n : ℕ, θ ^ n < b := by
  have h1 : ∀ n : ℕ, θ ^ n < γ := by
    intro n
    induction n with
    | zero => simpa using hθ.trans hθγ
    | succ n ih => rw [pow_succ]; exact adm_mul hγ ih hθγ
  obtain ⟨b, hb, h⟩ := dm_bound hγ hθ hθγ (lim_pos hγ.1) hω (.inr ()) (fun ξ hξ => by
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hξ
    exact ⟨θ ^ n, h1 n, bot_le, n, rfl, rfl⟩)
  refine ⟨b, hb, fun n => ?_⟩
  obtain ⟨s, hs, _, m, h3, rfl⟩ := h n (Ordinal.nat_lt_omega0 n)
  rw [Nat.cast_inj.1 h3]
  exact hs

end OMA.P323970

namespace OMA.P323970

/-- one scan instruction: scan to the right while both cells of tracks a, b are filled (clearing
track a on the way if cl), then act at the first other cell and return to 0 -/
structure Ins where
  a : ℕ
  b : ℕ
  cl : Bool
  st : Option ℕ
  nx : Bool → Bool → Bool → ℕ

abbrev Tp := ℕ → Set Ordinal.{0}

def bt {k : ℕ} (r : Fin (k + 1) → Bool) (i : ℕ) : Bool :=
  if h : i < k then r ⟨i + 1, Nat.succ_lt_succ h⟩ else false

abbrev mk (R : List Ins) (k N : ℕ) : Program where
  k := k + 1
  numStates := 2 * N + 3
  write q r j :=
    if q = 0 then (if j.val = 0 then true else r j)
    else if q % 2 = 1 then r j
    else match R[(q - 2) / 2]? with
      | none => r j
      | some I =>
        if (bt r I.a && bt r I.b) = true then
          (if I.cl = true ∧ j.val = I.a + 1 then false else r j)
        else (if j.val ≠ 0 ∧ I.st = some (j.val - 1) then true else r j)
  right q r _ :=
    if q = 0 then false
    else if q % 2 = 1 then false
    else match R[(q - 2) / 2]? with
      | none => false
      | some I => bt r I.a && bt r I.b
  next q r :=
    if q = 0 then 1
    else if q % 2 = 1 then (if r 0 = true then q + 1 else q)
    else match R[(q - 2) / 2]? with
      | none => 2 * N + 3
      | some I => if (bt r I.a && bt r I.b) = true then q
          else 2 * I.nx (bt r I.a) (bt r I.b) (bt r 0) + 1

noncomputable def Ins.pos (I : Ins) (A : Tp) : Ordinal.{0} := sInf {ξ | ¬ (ξ ∈ A I.a ∧ ξ ∈ A I.b)}

def cut (I : Ins) (A : Tp) (ζ : Ordinal.{0}) : Tp := fun i =>
  {ξ | ξ ∈ A i ∧ ¬ (I.cl = true ∧ i = I.a ∧ ξ < ζ)}

def Ins.tp (I : Ins) (A : Tp) : Tp := fun i =>
  {ξ | (ξ ∈ A i ∧ ¬ (I.cl = true ∧ i = I.a ∧ ξ < I.pos A)) ∨ (I.st = some i ∧ ξ = I.pos A)}

open Classical in
noncomputable def Ins.nq (I : Ins) (A : Tp) : ℕ :=
  I.nx (decide (I.pos A ∈ A I.a)) (decide (I.pos A ∈ A I.b)) (decide (I.pos A ∈ A 0))

def TpIs {k : ℕ} (A : Tp) (c : Config (k + 1)) : Prop :=
  (∀ ξ, c.tape 0 ξ = true ↔ ξ = 0) ∧
  ∀ i (hi : i < k) ξ, c.tape ⟨i + 1, Nat.succ_lt_succ hi⟩ ξ = true ↔ ξ ∈ A i

def En {k : ℕ} (q : ℕ) (h : Ordinal.{0}) (A : Tp) (c : Config (k + 1)) : Prop :=
  c.state = q ∧ (∀ j, c.head j = h) ∧ TpIs A c

section step
variable {P : Program} {c : Config P.k}

theorem step_state (hc : c.state < P.numStates) :
    (P.step c).state = P.next c.state (fun i => c.tape i (c.head i)) := by
  unfold Program.step; rw [if_pos hc]

theorem step_head (hc : c.state < P.numStates) (i : Fin P.k) :
    (P.step c).head i = if P.right c.state (fun i => c.tape i (c.head i)) i then c.head i + 1
      else moveLeft (c.head i) := by
  unfold Program.step; rw [if_pos hc]

theorem step_tape (hc : c.state < P.numStates) (i : Fin P.k) :
    (P.step c).tape i = Function.update (c.tape i) (c.head i)
      (P.write c.state (fun i => c.tape i (c.head i)) i) := by
  unfold Program.step; rw [if_pos hc]

end step

section mk
variable {R : List Ins} {k N : ℕ} {c : Config (k + 1)} {q : ℕ} {h : Ordinal.{0}} {A : Tp}

theorem en_rew0 (hq : q ≤ N) (H : En (2 * q + 1) 0 A c) :
    En (2 * q + 2) 0 A ((mk R k N).step c) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hc : c.state < (mk R k N).numStates := by rw [h1]; change 2 * q + 1 < 2 * N + 3; omega
  have e1 : (2 * q + 1) % 2 = 1 := by omega
  have ht : ∀ i, ((mk R k N).step c).tape i = c.tape i := by
    intro i
    rw [step_tape hc, h1]
    simp [e1]
  refine ⟨?_, fun i => ?_, fun ξ => ?_, fun i hi ξ => ?_⟩
  · rw [step_state hc, h1]
    simp [e1, h2, h3]
  · rw [step_head hc, h1]
    simp [e1, h2, moveLeft_zero]
  · rw [ht]; exact h3 ξ
  · rw [ht]; exact h4 i hi ξ

theorem en_rew1 (hq : q ≤ N) (hh : h ≠ 0) (H : En (2 * q + 1) h A c) :
    En (2 * q + 1) (moveLeft h) A ((mk R k N).step c) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hc : c.state < (mk R k N).numStates := by rw [h1]; change 2 * q + 1 < 2 * N + 3; omega
  have e1 : (2 * q + 1) % 2 = 1 := by omega
  have ht : ∀ i, ((mk R k N).step c).tape i = c.tape i := by
    intro i
    rw [step_tape hc, h1]
    simp [e1]
  refine ⟨?_, fun i => ?_, fun ξ => ?_, fun i hi ξ => ?_⟩
  · rw [step_state hc, h1]
    simp [e1, h2, h3, hh]
  · rw [step_head hc, h1]
    simp [e1, h2]
  · rw [ht]; exact h3 ξ
  · rw [ht]; exact h4 i hi ξ

theorem bt_eq {I : ℕ} (hI : I < k) (h4 : TpIs A c) :
    bt (fun i => c.tape i h) I = true ↔ h ∈ A I := by
  unfold bt
  rw [dif_pos hI]
  exact h4.2 I hI h

variable {I : Ins}

theorem en_scan (hI : R[q]? = some I) (hq : q ≤ N) (ha : I.a < k) (hb : I.b < k)
    (H : En (2 * q + 2) h (cut I A h) c) (h5 : h ∈ A I.a) (h6 : h ∈ A I.b) :
    En (2 * q + 2) (h + 1) (cut I A (h + 1)) ((mk R k N).step c) := by
  obtain ⟨h1, h2, h3⟩ := H
  have hc : c.state < (mk R k N).numStates := by rw [h1]; change 2 * q + 2 < 2 * N + 3; omega
  have e1 : ¬ (2 * q + 2) % 2 = 1 := by omega
  have e2 : (2 * q + 2 - 2) / 2 = q := by omega
  have hh : (fun i => c.tape i (c.head i)) = (fun i => c.tape i h) := by funext i; rw [h2]
  have b1 := (bt_eq (h := h) ha h3).2 ⟨h5, fun hh => lt_irrefl _ hh.2.2⟩
  have b2 := (bt_eq (h := h) hb h3).2 ⟨h6, fun hh => lt_irrefl _ hh.2.2⟩
  refine ⟨?_, fun i => ?_, fun ξ => ?_, fun i hi ξ => ?_⟩
  · rw [step_state hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI, b1, b2,
      Bool.and_true, if_true]
  · rw [step_head hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI, b1, b2,
      Bool.and_true, if_true, h2]
  · rw [step_tape hc, h1, hh, ← h3.1 ξ]
    simp [e1, hI, b1, b2, h2]
  · rw [step_tape hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI, b1, b2,
      Bool.and_true, if_true, h2, Nat.add_right_cancel_iff]
    have h7 := h3.2 i hi ξ
    by_cases hx : ξ = h
    · subst hx
      rw [Function.update_self]
      split_ifs with h8
      · simp [cut, h8]
      · rw [h7]
        simp only [cut, Set.mem_ofPred_eq, lt_irrefl, and_false, not_false_eq_true, and_true]
        refine ⟨fun h9 => ⟨h9, fun h10 => h8 ⟨h10.1, h10.2.1⟩⟩, fun h9 => h9.1⟩
    · rw [Function.update_of_ne hx, h7]
      simp only [cut, Set.mem_ofPred_eq, Order.lt_add_one_iff, le_iff_lt_or_eq, hx, or_false]

open Classical in
theorem en_stop (hI : R[q]? = some I) (hq : q ≤ N) (ha : I.a < k) (hb : I.b < k) (h0 : 0 < k)
    (H : En (2 * q + 2) (I.pos A) (cut I A (I.pos A)) c)
    (h5 : ¬ (I.pos A ∈ A I.a ∧ I.pos A ∈ A I.b)) :
    En (2 * I.nq A + 1) (moveLeft (I.pos A)) (I.tp A) ((mk R k N).step c) := by
  obtain ⟨h1, h2, h3⟩ := H
  have hc : c.state < (mk R k N).numStates := by rw [h1]; change 2 * q + 2 < 2 * N + 3; omega
  have e1 : ¬ (2 * q + 2) % 2 = 1 := by omega
  have e2 : (2 * q + 2 - 2) / 2 = q := by omega
  have hcut : ∀ i, I.pos A ∈ cut I A (I.pos A) i ↔ I.pos A ∈ A i := fun i =>
    ⟨fun h => h.1, fun h => ⟨h, fun hh => lt_irrefl _ hh.2.2⟩⟩
  have hh : (fun i => c.tape i (c.head i)) = (fun i => c.tape i (I.pos A)) := by funext i; rw [h2]
  have hb' : ∀ i, i < k → bt (fun i => c.tape i (I.pos A)) i = decide (I.pos A ∈ A i) := by
    intro i hi
    rw [Bool.eq_iff_iff, bt_eq hi h3, hcut, decide_eq_true_iff]
  have b3 : (decide (I.pos A ∈ A I.a) && decide (I.pos A ∈ A I.b)) = false := by
    simpa using h5
  refine ⟨?_, fun i => ?_, fun ξ => ?_, fun i hi ξ => ?_⟩
  · rw [step_state hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI,
      hb' _ ha, hb' _ hb, hb' _ h0, b3, Bool.false_eq_true]
    rfl
  · rw [step_head hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI,
      hb' _ ha, hb' _ hb, hb' _ h0, b3, Bool.false_eq_true, h2]
  · rw [step_tape hc, h1, hh, ← h3.1 ξ]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI,
      hb' _ ha, hb' _ hb, hb' _ h0, b3, Bool.false_eq_true, h2]
    simp
  · rw [step_tape hc, h1, hh]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false, e1, e2, hI,
      hb' _ ha, hb' _ hb, hb' _ h0, b3, Bool.false_eq_true, h2]
    have h7 := h3.2 i hi ξ
    by_cases hx : ξ = I.pos A
    · subst hx
      rw [Function.update_self]
      simp only [Ins.tp, Set.mem_ofPred_eq, lt_irrefl, and_false, not_false_eq_true, and_true]
      split_ifs with h8
      · simp at h8
        simp [h8]
      · simp at h8
        rw [h7, hcut]
        simp [h8]
    · rw [Function.update_of_ne hx, h7]
      simp [cut, Ins.tp, hx]

end mk

end OMA.P323970

namespace OMA.P323970

theorem limit_state_eq {P : Program} {l : Ordinal.{0}} (hl : IsSuccLimit l) {q : ℕ}
    (h1 : ∃ r < l, ∀ s < l, r ≤ s → q ≤ (P.config s).state)
    (h2 : ∀ r < l, ∃ s < l, r ≤ s ∧ (P.config s).state = q) : (P.config l).state = q := by
  obtain ⟨⟨r, hr, h3⟩, h4⟩ := limit_state (P := P) hl
  obtain ⟨r', hr', h5⟩ := h1
  obtain ⟨s, hs, h6, h7⟩ := h2 r hr
  obtain ⟨s', hs', h8, h9⟩ := h4 r' hr'
  exact le_antisymm (h7 ▸ h3 s hs h6) (h9 ▸ h5 s' hs' h8)

theorem cut_zero (I : Ins) (A : Tp) : cut I A 0 = A := by
  funext i; ext ξ; simp [cut]

variable {R : List Ins} {k N : ℕ} {q : ℕ} {A : Tp} {I : Ins}

theorem scan_run (hI : R[q]? = some I) (hq : q ≤ N) (ha : I.a < k) (hb : I.b < k)
    {u : Ordinal.{0}} (H : En (2 * q + 2) 0 A ((mk R k N).config u)) (ξ : Ordinal.{0}) :
    ξ ≤ I.pos A → En (2 * q + 2) ξ (cut I A ξ) ((mk R k N).config (u + ξ)) := by
  induction ξ using Ordinal.induction with
  | _ ξ ih =>
    intro hξ
    rcases ord_cases ξ with rfl | ⟨a, rfl⟩ | hl
    · rw [cut_zero, add_zero]; exact H
    · have ha' : a < a + 1 := lt_add_one a
      have h1 := ih a ha' (ha'.le.trans hξ)
      have h2 : a ∈ A I.a ∧ a ∈ A I.b := by
        by_contra h
        exact absurd (csInf_le' h : I.pos A ≤ a) (not_le.2 (ha'.trans_le hξ))
      rw [← add_assoc, config_succ]
      exact en_scan hI hq ha hb h1 h2.1 h2.2
    · have hL : IsSuccLimit (u + ξ) := Ordinal.isSuccLimit_add u hl
      have hu : u < u + ξ := lt_add_of_pos_right u (lim_pos hl)
      have key : ∀ s < u + ξ, u ≤ s → ∃ η < ξ, s = u + η ∧
          En (2 * q + 2) η (cut I A η) ((mk R k N).config s) := by
        intro s hs hus
        obtain ⟨η, rfl⟩ := exists_add_of_le hus
        have hη := lt_of_add_lt_add_left hs
        exact ⟨η, hη, rfl, ih η hη (hη.le.trans hξ)⟩
      have hst : ((mk R k N).config (u + ξ)).state = 2 * q + 2 := by
        refine limit_state_eq hL ⟨u, hu, fun s hs hus => ?_⟩ (fun r hr => ?_)
        · obtain ⟨η, _, _, h⟩ := key s hs hus; exact h.1.ge
        · obtain ⟨η, _, _, h⟩ := key (max r u) (max_lt hr hu) (le_max_right _ _)
          exact ⟨_, max_lt hr hu, le_max_left _ _, h.1⟩
      refine ⟨hst, fun j => eq_of_forall_lt_iff fun ζ => ?_, fun ζ => ?_, fun i hi ζ => ?_⟩
      · rw [limit_head hL]
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨η, h1, _, h2⟩ := key (max r u) (max_lt hr hu) (le_max_right _ _)
          have := h _ (max_lt hr hu) (le_max_left _ _) (h2.1.trans hst.symm)
          rw [h2.2.1] at this
          exact this.trans h1
        · intro hζ
          have h3 : u + (ζ + 1) < u + ξ := by gcongr; exact lim_succ hl hζ
          refine ⟨_, h3, fun s hs h1 _ => ?_⟩
          obtain ⟨η, h4, rfl, h2⟩ := key s hs (le_self_add.trans h1)
          rw [h2.2.1]
          exact Order.add_one_le_iff.1 (le_of_add_le_add_left h1)
      · rw [limit_tape hL]
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨η, h1, _, h2⟩ := key (max r u) (max_lt hr hu) (le_max_right _ _)
          exact (h2.2.2.1 ζ).1 (h _ (max_lt hr hu) (le_max_left _ _))
        · rintro rfl
          refine ⟨u, hu, fun s hs h1 => ?_⟩
          obtain ⟨η, h4, rfl, h2⟩ := key s hs h1
          exact (h2.2.2.1 0).2 rfl
      · rw [limit_tape hL]
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨η, h1, _, h2⟩ := key (max r u) (max_lt hr hu) (le_max_right _ _)
          have h5 := (h2.2.2.2 i hi ζ).1 (h _ (max_lt hr hu) (le_max_left _ _))
          refine ⟨h5.1, fun h6 => ?_⟩
          have h3 : u + (ζ + 1) < u + ξ := by gcongr; exact lim_succ hl h6.2.2
          have h7 : u ≤ max r (u + (ζ + 1)) := le_self_add.trans (le_max_right _ _)
          obtain ⟨η, h1, h8, h2⟩ := key _ (max_lt hr h3) h7
          have h9 := (h2.2.2.2 i hi ζ).1 (h _ (max_lt hr h3) (le_max_left _ _))
          refine h9.2 ⟨h6.1, h6.2.1, ?_⟩
          have h10 : u + (ζ + 1) ≤ u + η := h8 ▸ le_max_right _ _
          exact Order.add_one_le_iff.1 (le_of_add_le_add_left h10)
        · rintro ⟨h5, h6⟩
          refine ⟨u, hu, fun s hs h1 => ?_⟩
          obtain ⟨η, h4, rfl, h2⟩ := key s hs h1
          exact (h2.2.2.2 i hi ζ).2 ⟨h5, fun h7 => h6 ⟨h7.1, h7.2.1, h7.2.2.trans h4⟩⟩

theorem rewind_run (hq : q ≤ N) (h : Ordinal.{0}) : ∀ u : Ordinal.{0},
    En (2 * q + 1) h A ((mk R k N).config u) → ∃ n : ℕ,
      En (2 * q + 1) 0 A ((mk R k N).config (u + n)) ∧
      ∀ m : ℕ, m ≤ n → ∃ h', En (2 * q + 1) h' A ((mk R k N).config (u + m)) := by
  induction h using Ordinal.induction with
  | _ h ih =>
    intro u H
    by_cases h0 : h = 0
    · subst h0
      refine ⟨0, by simpa using H, fun m hm => ⟨0, ?_⟩⟩
      obtain rfl : m = 0 := by omega
      simpa using H
    · have h1 := en_rew1 (R := R) hq h0 H
      rw [← config_succ] at h1
      obtain ⟨n, h2, h3⟩ := ih _ (moveLeft_lt h0) _ h1
      have e : ∀ m : ℕ, u + 1 + (m : Ordinal.{0}) = u + ((m + 1 : ℕ) : Ordinal.{0}) := by
        intro m
        rw [add_assoc]; congr 1; exact_mod_cast Nat.add_comm 1 m
      refine ⟨n + 1, by rw [← e]; exact h2, fun m hm => ?_⟩
      rcases m with _ | m
      · exact ⟨h, by simpa using H⟩
      · rw [← e]; exact h3 m (by omega)

def Wn {k : ℕ} (lo : ℕ) (W : Tp) (c : Config (k + 1)) : Prop :=
  2 * lo + 1 ≤ c.state ∧ c.tape 0 0 = true ∧
    ∀ i (hi : i < k) ξ, ξ ∈ W i → c.tape ⟨i + 1, Nat.succ_lt_succ hi⟩ ξ = true

theorem Wn.mono {k : ℕ} {lo lo' : ℕ} {W W' : Tp} {c : Config (k + 1)} (h : Wn lo W c)
    (h1 : lo' ≤ lo) (h2 : ∀ i, W' i ⊆ W i) : Wn lo' W' c :=
  ⟨by have := h.1; omega, h.2.1, fun i hi ξ hξ => h.2.2 i hi ξ (h2 i hξ)⟩

theorem En.wn {k : ℕ} {lo q : ℕ} {W A : Tp} {h : Ordinal.{0}} {c : Config (k + 1)}
    (H : En q h A c) (h1 : 2 * lo + 1 ≤ q) (h2 : ∀ i, W i ⊆ A i) : Wn lo W c :=
  ⟨by rw [H.1]; exact h1, (H.2.2.1 0).2 rfl, fun i hi ξ hξ => (H.2.2.2 i hi ξ).2 (h2 i hξ)⟩

def Go (R : List Ins) (k N : ℕ) (lo : ℕ) (W : Tp) (D : Ordinal.{0}) (x y : ℕ × Tp) : Prop :=
  ∀ t, En (2 * x.1 + 1) 0 x.2 ((mk R k N).config t) → ∃ t', t < t' ∧ t' ≤ t + D ∧
    En (2 * y.1 + 1) 0 y.2 ((mk R k N).config t') ∧
    ∀ s, t ≤ s → s < t' → Wn lo W ((mk R k N).config s)

theorem Go.mono {lo lo' : ℕ} {W W' : Tp} {D D' : Ordinal.{0}} {x y : ℕ × Tp}
    (h : Go R k N lo W D x y) (h1 : lo' ≤ lo) (h2 : ∀ i, W' i ⊆ W i) (h3 : D ≤ D') :
    Go R k N lo' W' D' x y := by
  intro t ht
  obtain ⟨t', h4, h5, h6, h7⟩ := h t ht
  exact ⟨t', h4, h5.trans (by gcongr), h6, fun s h8 h9 => (h7 s h8 h9).mono h1 h2⟩

theorem Go.trans {lo : ℕ} {W : Tp} {D D' : Ordinal.{0}} {x y z : ℕ × Tp}
    (h : Go R k N lo W D x y) (h' : Go R k N lo W D' y z) : Go R k N lo W (D + D') x z := by
  intro t ht
  obtain ⟨t', h4, h5, h6, h7⟩ := h t ht
  obtain ⟨t'', h8, h9, h10, h11⟩ := h' t' h6
  refine ⟨t'', h4.trans h8, h9.trans ?_, h10, fun s h12 h13 => ?_⟩
  · rw [← add_assoc]; gcongr
  · rcases lt_or_ge s t' with h | h
    · exact h7 s h12 h
    · exact h11 s h h13

def Ok (R : List Ins) (k N : ℕ) : Prop :=
  R.length ≤ N ∧ 0 < k ∧ ∀ I ∈ R, I.a < k ∧ I.b < k ∧ ∀ x y z, I.nx x y z ≤ N

theorem Go.step (hO : Ok R k N) (hI : R[q]? = some I) {lo : ℕ} (h1 : lo ≤ q)
    (h2 : lo ≤ I.nq A) (hp : ¬ (I.pos A ∈ A I.a ∧ I.pos A ∈ A I.b)) {W : Tp}
    (h3 : ∀ i, W i ⊆ A i) (h4 : ∀ i, W i ⊆ I.tp A i) {D : Ordinal.{0}}
    (hD : 1 + I.pos A + Ordinal.omega0 ≤ D) : Go R k N lo W D (q, A) (I.nq A, I.tp A) := by
  intro t ht
  have hq : q < R.length := (List.getElem?_eq_some_iff.1 hI).1
  have hqN : q ≤ N := hq.le.trans hO.1
  obtain ⟨ha, hb, hn⟩ := hO.2.2 I (List.mem_of_getElem? hI)
  have s1 := en_rew0 (R := R) hqN ht
  rw [← config_succ] at s1
  have s2 := scan_run hI hqN ha hb s1
  have s3 := en_stop hI hqN ha hb hO.2.1 (s2 _ le_rfl) hp
  rw [← config_succ] at s3
  have hnN : I.nq A ≤ N := hn _ _ _
  obtain ⟨n, s4, s5⟩ := rewind_run hnN _ _ s3
  have e0 : t < t + 1 := lt_add_one t
  have e1 : t < t + 1 + I.pos A + 1 := e0.trans_le (le_self_add.trans le_self_add)
  refine ⟨_, e1.trans_le le_self_add, ?_, s4, fun s h5 h6 => ?_⟩
  · refine le_trans ?_ (add_le_add_right hD t)
    simp only [add_assoc]
    gcongr
    have : (1 + n : Ordinal.{0}) = ((1 + n : ℕ) : Ordinal.{0}) := by push_cast; rfl
    rw [this]
    exact (Ordinal.nat_lt_omega0 _).le
  · rcases h5.eq_or_lt with rfl | h5
    · exact ht.wn (by change _ ≤ 2 * q + 1; omega) h3
    · obtain ⟨ξ, rfl⟩ := exists_add_of_le (Order.add_one_le_iff.2 h5)
      rcases le_or_gt ξ (I.pos A) with h7 | h7
      · refine (s2 ξ h7).wn (by omega) (fun i ζ hζ => ⟨h3 i hζ, fun h8 => ?_⟩)
        have h9 := h8.2.2.trans_le h7
        rcases h4 i hζ with h10 | h10
        · exact h10.2 ⟨h8.1, h8.2.1, h9⟩
        · exact absurd h10.2 h9.ne
      · obtain ⟨m, rfl⟩ := exists_add_of_le (Order.add_one_le_iff.2 h7)
        rw [← add_assoc, ← add_assoc] at h6 ⊢
        have h8 := lt_of_add_lt_add_left h6
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (h8.trans (Ordinal.nat_lt_omega0 n))
        obtain ⟨h', h9⟩ := s5 m (by exact_mod_cast h8.le)
        exact h9.wn (by omega) h4

end OMA.P323970

namespace OMA.P323970

section loop
variable {R : List Ins} {k N : ℕ}

/-- one turn of the loop -/
def Tn (R : List Ins) (k N : ℕ) (B : Ordinal.{0} → Tp) (L : ℕ) (D : Ordinal.{0})
    (ν u u' : Ordinal.{0}) : Prop :=
  u < u' ∧ u' ≤ u + D ∧ En (2 * L + 1) 0 (B (ν + 1)) ((mk R k N).config u') ∧
    ∀ s, u ≤ s → s < u' → Wn L (B ν) ((mk R k N).config s)

open Classical in
noncomputable def tms (S : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop) (t ν : Ordinal.{0}) :
    Ordinal.{0} :=
  Ordinal.limitRecOn ν t (fun μ u => if h : ∃ u', S μ u u' then h.choose else u)
    (fun l _ C => ⨆ x : Set.Iio l, C x.1 x.2)

theorem tms_zero (S t) : tms S t 0 = t := by unfold tms; rw [Ordinal.limitRecOn_zero]

theorem tms_succ {S : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop} {t ν : Ordinal.{0}}
    (h : ∃ u', S ν (tms S t ν) u') : S ν (tms S t ν) (tms S t (ν + 1)) := by
  have e : tms S t (ν + 1) = h.choose := by
    conv_lhs => unfold tms
    rw [Ordinal.limitRecOn_add_one]
    exact dif_pos h
  rw [e]; exact h.choose_spec

theorem tms_lim {S : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop} {t ν : Ordinal.{0}}
    (h : IsSuccLimit ν) : tms S t ν = ⨆ x : Set.Iio ν, tms S t x.1 := by
  conv_lhs => unfold tms
  rw [Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

theorem loop_run {B : Ordinal.{0} → Tp} {L : ℕ} {D N0 : Ordinal.{0}}
    (hstep : ∀ ν < N0, Go R k N L (B ν) D (L, B ν) (L, B (ν + 1)))
    (hlim : ∀ l ≤ N0, IsSuccLimit l → ∀ i ξ, ξ ∈ B l i ↔ ∃ μ < l, ξ ∈ B μ i)
    (hmono : ∀ μ ν, μ ≤ ν → ν ≤ N0 → ∀ i, B μ i ⊆ B ν i) {t : Ordinal.{0}}
    (h0 : En (2 * L + 1) 0 (B 0) ((mk R k N).config t)) (ν : Ordinal.{0}) :
    ν ≤ N0 → En (2 * L + 1) 0 (B ν) ((mk R k N).config (tms (Tn R k N B L D) t ν)) ∧
      tms (Tn R k N B L D) t ν ≤ t + D * ν ∧
      (∀ μ < ν, tms (Tn R k N B L D) t μ < tms (Tn R k N B L D) t ν) ∧
      (∀ μ < ν, ∀ s, tms (Tn R k N B L D) t μ ≤ s → s < tms (Tn R k N B L D) t ν →
        Wn L (B μ) ((mk R k N).config s)) := by
  generalize hf : tms (Tn R k N B L D) t = f
  induction ν using Ordinal.induction with
  | _ ν ih =>
    intro hν
    rcases ord_cases ν with rfl | ⟨a, rfl⟩ | hl
    · have e : f 0 = t := by rw [← hf, tms_zero]
      rw [e]
      refine ⟨h0, by simp, fun μ hμ => absurd hμ not_lt_bot, fun μ hμ => absurd hμ not_lt_bot⟩
    · have ha : a < a + 1 := lt_add_one a
      obtain ⟨h1, h2, h3, h4⟩ := ih a ha (ha.le.trans hν)
      have haN := ha.trans_le hν
      have hex : ∃ u', Tn R k N B L D a (tms (Tn R k N B L D) t a) u' := by
        rw [hf]
        obtain ⟨u', h5, h6, h7, h8⟩ := hstep a haN _ h1
        exact ⟨u', h5, h6, h7, h8⟩
      have := tms_succ hex
      rw [hf] at this
      obtain ⟨h5, h6, h7, h8⟩ := this
      refine ⟨h7, ?_, fun μ hμ => ?_, fun μ hμ s hs1 hs2 => ?_⟩
      · rw [mul_add, mul_one, ← add_assoc]
        exact h6.trans (by gcongr)
      · rcases (Order.lt_add_one_iff.1 hμ).lt_or_eq with h | rfl
        · exact (h3 μ h).trans h5
        · exact h5
      · rcases lt_or_ge s (f a) with h | h
        · have hμa : μ < a := by
            rcases (Order.lt_add_one_iff.1 hμ).lt_or_eq with h' | rfl
            · exact h'
            · exact absurd h (not_lt.2 hs1)
          exact h4 μ hμa s hs1 h
        · exact (h8 s h hs2).mono le_rfl (hmono μ a (Order.lt_add_one_iff.1 hμ) haN.le)
    · have e : f ν = ⨆ x : Set.Iio ν, f x.1 := by rw [← hf]; exact tms_lim hl
      have hbd : BddAbove (Set.range fun x : Set.Iio ν => f x.1) := Ordinal.bddAbove_of_small
      have h1 : ∀ μ < ν, f μ < f ν := fun μ hμ => by
        have h2 := lim_succ hl hμ
        have h3 := (ih _ h2 (h2.le.trans hν)).2.2.1 μ (lt_add_one μ)
        refine h3.trans_le ?_
        rw [e]
        exact le_ciSup hbd (⟨μ + 1, h2⟩ : Set.Iio ν)
      have h2 : ∀ s < f ν, ∃ μ < ν, s < f μ := fun s hs => by
        rw [e] at hs
        obtain ⟨x, hx⟩ := (Ordinal.lt_iSup_iff).1 hs
        exact ⟨x.1, x.2, hx⟩
      have h3 : ∀ μ < ν, ∀ s, f μ ≤ s → s < f ν → Wn L (B μ) ((mk R k N).config s) := by
        intro μ hμ s hs1 hs2
        obtain ⟨μ', hμ', h4⟩ := h2 s hs2
        have h5 : μ < μ' := by
          by_contra h6
          rcases (not_lt.1 h6).lt_or_eq with h7 | rfl
          · exact absurd ((ih μ hμ (hμ.le.trans hν)).2.2.1 μ' h7) (not_lt.2 (hs1.trans h4.le))
          · exact absurd h4 (not_lt.2 hs1)
        exact (ih μ' hμ' (hμ'.le.trans hν)).2.2.2 μ h5 s hs1 h4
      have hE : ∀ μ < ν, En (2 * L + 1) 0 (B μ) ((mk R k N).config (f μ)) := fun μ hμ =>
        (ih μ hμ (hμ.le.trans hν)).1
      have hL : IsSuccLimit (f ν) := by
        rcases ord_cases (f ν) with h | ⟨b, h⟩ | h
        · exact absurd (h1 0 (lim_pos hl)) (by rw [h]; exact not_lt_bot)
        · obtain ⟨μ, hμ, h4⟩ := h2 b (by rw [h]; exact lt_add_one b)
          have h5 := h1 μ hμ
          rw [h] at h5
          exact absurd (h4.trans_le (Order.lt_add_one_iff.1 h5)) (lt_irrefl _)
        · exact h
      have h00 := lim_pos hl
      have hst : ((mk R k N).config (f ν)).state = 2 * L + 1 := by
        refine limit_state_eq hL ⟨f 0, h1 0 h00, fun s hs hus => (h3 0 h00 s hus hs).1⟩
          (fun r hr => ?_)
        obtain ⟨μ, hμ, h4⟩ := h2 r hr
        exact ⟨f μ, h1 μ hμ, h4.le, (hE μ hμ).1⟩
      refine ⟨⟨hst, fun j => ?_, fun ζ => ?_, fun i hi ζ => ?_⟩, ?_, h1, h3⟩
      · by_contra h
        obtain ⟨r, hr, h4⟩ := (limit_head (P := mk R k N) hL j 0).1 (pos_iff_ne_zero.2 h)
        obtain ⟨μ, hμ, h5⟩ := h2 r hr
        have := h4 _ (h1 μ hμ) h5.le ((hE μ hμ).1.trans hst.symm)
        rw [(hE μ hμ).2.1] at this
        exact lt_irrefl _ this
      · rw [limit_tape hL]
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨μ, hμ, h5⟩ := h2 r hr
          exact ((hE μ hμ).2.2.1 ζ).1 (h _ (h1 μ hμ) h5.le)
        · rintro rfl
          exact ⟨f 0, h1 0 h00, fun s hs hus => (h3 0 h00 s hus hs).2.1⟩
      · rw [limit_tape hL, hlim ν hν hl]
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨μ, hμ, h5⟩ := h2 r hr
          exact ⟨μ, hμ, ((hE μ hμ).2.2.2 i hi ζ).1 (h _ (h1 μ hμ) h5.le)⟩
        · rintro ⟨μ, hμ, h⟩
          exact ⟨f μ, h1 μ hμ, fun s hs hus => (h3 μ hμ s hus hs).2.2 i hi ζ h⟩
      · rw [e]
        refine Ordinal.iSup_le fun x => ?_
        have hx : x.1 < ν := x.2
        exact (ih x.1 hx (hx.le.trans hν)).2.1.trans (by gcongr)

theorem loop_reach {B : Ordinal.{0} → Tp} {L : ℕ} {D N0 : Ordinal.{0}}
    (hstep : ∀ ν < N0, Go R k N L (B ν) D (L, B ν) (L, B (ν + 1)))
    (hlim : ∀ l ≤ N0, IsSuccLimit l → ∀ i ξ, ξ ∈ B l i ↔ ∃ μ < l, ξ ∈ B μ i)
    (hmono : ∀ μ ν, μ ≤ ν → ν ≤ N0 → ∀ i, B μ i ⊆ B ν i) {t : Ordinal.{0}}
    (h0 : En (2 * L + 1) 0 (B 0) ((mk R k N).config t)) :
    ∃ t', t ≤ t' ∧ t' ≤ t + D * N0 ∧ En (2 * L + 1) 0 (B N0) ((mk R k N).config t') ∧
      ∀ s, t ≤ s → s < t' → Wn L (B 0) ((mk R k N).config s) := by
  obtain ⟨h1, h2, h3, h4⟩ := loop_run hstep hlim hmono h0 N0 le_rfl
  have e : tms (Tn R k N B L D) t 0 = t := tms_zero _ _
  rcases eq_or_ne N0 0 with rfl | hN
  · refine ⟨t, le_rfl, le_self_add, h0, fun s h5 h6 => absurd h5 (not_le.2 h6)⟩
  · have h5 := pos_iff_ne_zero.2 hN
    refine ⟨_, ?_, h2, h1, fun s h6 h7 => ?_⟩
    · have := h3 0 h5
      rw [e] at this
      exact this.le
    · have := h4 0 h5 s
      rw [e] at this
      exact this h6 h7

theorem Go.loop {B : Ordinal.{0} → Tp} {L : ℕ} {D N0 : Ordinal.{0}}
    (hstep : ∀ ν < N0, Go R k N L (B ν) D (L, B ν) (L, B (ν + 1)))
    (hlim : ∀ l ≤ N0, IsSuccLimit l → ∀ i ξ, ξ ∈ B l i ↔ ∃ μ < l, ξ ∈ B μ i)
    (hmono : ∀ μ ν, μ ≤ ν → ν ≤ N0 → ∀ i, B μ i ⊆ B ν i) {lo : ℕ} {W : Tp} {E : Ordinal.{0}}
    {y : ℕ × Tp} (hE : Go R k N lo W E (L, B N0) y) (hlo : lo ≤ L) (hW : ∀ i, W i ⊆ B 0 i) :
    Go R k N lo W (D * N0 + E) (L, B 0) y := by
  intro t ht
  obtain ⟨t', h1, h2, h3, h4⟩ := loop_reach hstep hlim hmono ht
  obtain ⟨t'', h5, h6, h7, h8⟩ := hE t' h3
  refine ⟨t'', h1.trans_lt h5, h6.trans ?_, h7, fun s h9 h10 => ?_⟩
  · rw [← add_assoc]; gcongr
  · rcases lt_or_ge s t' with h | h
    · exact (h4 s h9 h).mono hlo hW
    · exact h8 s h h10

end loop

end OMA.P323970

namespace OMA.P323970

/-- first-order formulas over (c; <, division with remainder, T); ex binds the last variable -/
inductive FO : ℕ → Type
  | lt {d : ℕ} (i j : Fin d) : FO d
  | tab {d : ℕ} (i : Fin d) : FO d
  | dm {d : ℕ} (z θ x y : Fin d) : FO d
  | neg {d : ℕ} (φ : FO d) : FO d
  | and {d : ℕ} (φ ψ : FO d) : FO d
  | ex {d : ℕ} (φ : FO (d + 1)) : FO d

def FSat (T : Set Ordinal.{0}) (c : Ordinal.{0}) : {d : ℕ} → FO d → (Fin d → Ordinal.{0}) → Prop
  | _, .lt i j, v => v i < v j
  | _, .tab i, v => v i ∈ T
  | _, .dm z θ x y, v => v y < v θ ∧ v z = v θ * v x + v y
  | _, .neg φ, v => ¬ FSat T c φ v
  | _, .and φ ψ, v => FSat T c φ v ∧ FSat T c ψ v
  | _, .ex φ, v => ∃ y < c, FSat T c φ (Fin.snoc v y)

def incI (a q : ℕ) : Ins := ⟨a, a, false, some a, fun _ _ _ => q⟩
def clrI (a q : ℕ) : Ins := ⟨a, a, true, none, fun _ _ _ => q⟩
def cmpI (a b : ℕ) (f : Bool → Bool → ℕ) : Ins := ⟨a, b, false, none, fun x y _ => f x y⟩
def tstI (a qy qn : ℕ) : Ins := ⟨a, a, false, none, fun _ _ t => if t = true then qy else qn⟩
def wrI (a q : ℕ) : Ins := ⟨a, a, false, some 0, fun _ _ _ => q⟩

theorem pos_Iio {I : Ins} {A : Tp} {x y : Ordinal.{0}} (ha : A I.a = Set.Iio x)
    (hb : A I.b = Set.Iio y) : I.pos A = min x y := by
  unfold Ins.pos
  rw [ha, hb]
  have h : min x y ∈ {ξ : Ordinal.{0} | ¬ (ξ ∈ Set.Iio x ∧ ξ ∈ Set.Iio y)} := by
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, lt_min_iff.symm, lt_irrefl, not_false_eq_true]
  refine le_antisymm (csInf_le' h) (le_csInf ⟨_, h⟩ fun ξ hξ => ?_)
  by_contra h1
  exact hξ (lt_min_iff.1 (not_le.1 h1))

section prim
variable {R : List Ins} {k N : ℕ} {q lo : ℕ} {A W : Tp} {D x y : Ordinal.{0}}

theorem Go.inc (hO : Ok R k N) {a q' : ℕ} (hI : R[q]? = some (incI a q')) (h1 : lo ≤ q)
    (h2 : lo ≤ q') (hA : A a = Set.Iio x) (hW : ∀ i, W i ⊆ A i)
    (hD : 1 + x + Ordinal.omega0 ≤ D) :
    Go R k N lo W D (q, A) (q', Function.update A a (Set.Iio (x + 1))) := by
  have hp : (incI a q').pos A = x := by rw [pos_Iio (I := incI a q') hA hA, min_self]
  have e : (incI a q').tp A = Function.update A a (Set.Iio (x + 1)) := by
    funext i; ext ξ
    simp only [Ins.tp, hp]
    by_cases h : i = a
    · subst h
      simp [incI, hA, le_iff_lt_or_eq]
    · simp [incI, h, Ne.symm h]
  have h4 : ∀ i, A i ⊆ Function.update A a (Set.Iio (x + 1)) i := by
    intro i
    by_cases h : i = a
    · subst h
      rw [Function.update_self, hA]
      exact Set.Iio_subset_Iio le_self_add
    · rw [Function.update_of_ne h]
  have := Go.step (D := D) hO hI h1 (A := A) (by exact h2) (by
    rw [hp]; change ¬ (x ∈ A a ∧ _); rw [hA]; simp) (W := W) hW
    (by rw [e]; exact fun i => (hW i).trans (h4 i)) (by rw [hp]; exact hD)
  rw [e] at this
  exact this

theorem Go.clr (hO : Ok R k N) {a q' : ℕ} (hI : R[q]? = some (clrI a q')) (h1 : lo ≤ q)
    (h2 : lo ≤ q') (hA : A a = Set.Iio x) (hW : ∀ i, W i ⊆ A i) (hWa : W a = ∅)
    (hD : 1 + x + Ordinal.omega0 ≤ D) :
    Go R k N lo W D (q, A) (q', Function.update A a (Set.Iio 0)) := by
  have hp : (clrI a q').pos A = x := by rw [pos_Iio (I := clrI a q') hA hA, min_self]
  have e : (clrI a q').tp A = Function.update A a (Set.Iio 0) := by
    funext i; ext ξ
    simp only [Ins.tp, hp]
    by_cases h : i = a
    · subst h
      simp [clrI, hA]
    · simp [clrI, h]
  have h4 : ∀ i, W i ⊆ Function.update A a (Set.Iio 0) i := by
    intro i
    by_cases h : i = a
    · subst h
      rw [hWa]; exact Set.empty_subset _
    · rw [Function.update_of_ne h]; exact hW i
  have := Go.step (D := D) hO hI h1 (A := A) (by exact h2) (by
    rw [hp]; change ¬ (x ∈ A a ∧ _); rw [hA]; simp) (W := W) hW
    (by rw [e]; exact h4) (by rw [hp]; exact hD)
  rw [e] at this
  exact this

theorem tp_none {I : Ins} (h1 : I.cl = false) (h2 : I.st = none) : I.tp A = A := by
  funext i; ext ξ
  simp [Ins.tp, h1, h2]

open Classical in
theorem Go.cmp (hO : Ok R k N) {a b : ℕ} {f : Bool → Bool → ℕ}
    (hI : R[q]? = some (cmpI a b f)) (h1 : lo ≤ q) (hA : A a = Set.Iio x) (hB : A b = Set.Iio y)
    (h2 : lo ≤ f (decide (y < x)) (decide (x < y))) (hW : ∀ i, W i ⊆ A i)
    (hD : 1 + x + Ordinal.omega0 ≤ D) :
    Go R k N lo W D (q, A) (f (decide (y < x)) (decide (x < y)), A) := by
  have hp : (cmpI a b f).pos A = min x y := pos_Iio (I := cmpI a b f) hA hB
  have e : (cmpI a b f).tp A = A := tp_none rfl rfl
  have e2 : (cmpI a b f).nq A = f (decide (y < x)) (decide (x < y)) := by
    unfold Ins.nq
    rw [hp]
    change f (decide (min x y ∈ A a)) (decide (min x y ∈ A b)) = _
    rw [hA, hB]
    simp
  have := Go.step (D := D) hO hI h1 (A := A) (by rw [e2]; exact h2) (by
    rw [hp]; change ¬ (min x y ∈ A a ∧ min x y ∈ A b); rw [hA, hB]
    simp only [Set.mem_Iio, lt_min_iff.symm, lt_irrefl, not_false_eq_true]) (W := W) hW
    (by rw [e]; exact hW) (by
      rw [hp]; refine le_trans ?_ hD; gcongr; exact min_le_left _ _)
  rw [e, e2] at this
  exact this

open Classical in
theorem Go.tst (hO : Ok R k N) {a qy qn : ℕ} (hI : R[q]? = some (tstI a qy qn)) (h1 : lo ≤ q)
    (hA : A a = Set.Iio x) (h2 : lo ≤ qy) (h3 : lo ≤ qn) (hW : ∀ i, W i ⊆ A i)
    (hD : 1 + x + Ordinal.omega0 ≤ D) :
    Go R k N lo W D (q, A) (if x ∈ A 0 then qy else qn, A) := by
  have hp : (tstI a qy qn).pos A = x := by rw [pos_Iio (I := tstI a qy qn) hA hA, min_self]
  have e : (tstI a qy qn).tp A = A := tp_none rfl rfl
  have e2 : (tstI a qy qn).nq A = if x ∈ A 0 then qy else qn := by
    unfold Ins.nq
    rw [hp]
    simp [tstI]
  have := Go.step (D := D) hO hI h1 (A := A) (by rw [e2]; split_ifs <;> assumption) (by
    rw [hp]; change ¬ (x ∈ A a ∧ _); rw [hA]; simp) (W := W) hW
    (by rw [e]; exact hW) (by rw [hp]; exact hD)
  rw [e, e2] at this
  exact this

theorem Go.wr (hO : Ok R k N) {a q' : ℕ} (hI : R[q]? = some (wrI a q')) (h1 : lo ≤ q)
    (h2 : lo ≤ q') (hA : A a = Set.Iio x) (hW : ∀ i, W i ⊆ A i)
    (hD : 1 + x + Ordinal.omega0 ≤ D) :
    Go R k N lo W D (q, A) (q', Function.update A 0 (A 0 ∪ {x})) := by
  have hp : (wrI a q').pos A = x := by rw [pos_Iio (I := wrI a q') hA hA, min_self]
  have e : (wrI a q').tp A = Function.update A 0 (A 0 ∪ {x}) := by
    funext i; ext ξ
    simp only [Ins.tp, hp]
    by_cases h : i = 0
    · subst h
      simp [wrI, or_comm]
    · simp [wrI, h, Ne.symm h]
  have h4 : ∀ i, A i ⊆ Function.update A 0 (A 0 ∪ {x}) i := by
    intro i
    by_cases h : i = 0
    · subst h
      rw [Function.update_self]
      exact Set.subset_union_left
    · rw [Function.update_of_ne h]
  have := Go.step (D := D) hO hI h1 (A := A) (by exact h2) (by
    rw [hp]; change ¬ (x ∈ A a ∧ _); rw [hA]; simp) (W := W) hW
    (by rw [e]; exact fun i => (hW i).trans (h4 i)) (by rw [hp]; exact hD)
  rw [e] at this
  exact this

end prim

/-- tape contents given by registers -/
def reg (T : Set Ordinal.{0}) (c : Ordinal.{0}) (ρ : ℕ → Ordinal.{0}) : Tp
  | 0 => T
  | 1 => Set.Iio c
  | j + 2 => Set.Iio (ρ j)

theorem reg_upd {T : Set Ordinal.{0}} {c : Ordinal.{0}} {ρ : ℕ → Ordinal.{0}} (j : ℕ)
    (y : Ordinal.{0}) :
    Function.update (reg T c ρ) (j + 2) (Set.Iio y) = reg T c (Function.update ρ j y) := by
  funext i
  rcases i with _ | _ | i
  · rw [Function.update_of_ne (by omega)]; rfl
  · rw [Function.update_of_ne (by omega)]; rfl
  · by_cases h : i = j
    · subst h
      simp [reg]
    · rw [Function.update_of_ne (by omega)]
      simp [reg, h]

theorem reg_mono {T : Set Ordinal.{0}} {c : Ordinal.{0}} {ρ ρ' : ℕ → Ordinal.{0}}
    (h : ∀ j, ρ j ≤ ρ' j) (i : ℕ) : reg T c ρ i ⊆ reg T c ρ' i := by
  rcases i with _ | _ | i
  · exact subset_rfl
  · exact subset_rfl
  · exact Set.Iio_subset_Iio (h i)

/-- monotone and continuous -/
def Cts (f : Ordinal.{0} → Ordinal.{0}) : Prop :=
  Monotone f ∧ ∀ l, IsSuccLimit l → ∀ ξ < f l, ∃ μ < l, ξ < f μ

theorem Cts.const (a : Ordinal.{0}) : Cts (fun _ => a) :=
  ⟨monotone_const, fun _ hl _ h => ⟨0, lim_pos hl, h⟩⟩

theorem Cts.id : Cts (fun x => x) :=
  ⟨monotone_id, fun _ hl ξ h => ⟨ξ + 1, lim_succ hl h, lt_add_one ξ⟩⟩

theorem Cts.add (a : Ordinal.{0}) : Cts (fun x => a + x) :=
  ⟨fun _ _ h => by dsimp only; gcongr, fun _ hl _ h => (Ordinal.lt_add_iff_of_isSuccLimit hl).1 h⟩

theorem Cts.mul (a : Ordinal.{0}) : Cts (fun x => a * x) :=
  ⟨fun _ _ h => by dsimp only; gcongr, fun _ hl _ h => (Ordinal.lt_mul_iff_of_isSuccLimit hl).1 h⟩

theorem Go.rloop {R : List Ins} {k N : ℕ} {T : Set Ordinal.{0}} {c : Ordinal.{0}}
    {ρ : Ordinal.{0} → ℕ → Ordinal.{0}} (hρ : ∀ j, Cts (fun ν => ρ ν j)) {L : ℕ}
    {D N0 : Ordinal.{0}} (hstep : ∀ ν < N0, Go R k N L (reg T c (ρ ν)) D (L, reg T c (ρ ν))
      (L, reg T c (ρ (ν + 1)))) {lo : ℕ} {W : Tp} {E : Ordinal.{0}}
    {y : ℕ × Tp} (hE : Go R k N lo W E (L, reg T c (ρ N0)) y) (hlo : lo ≤ L)
    (hW : ∀ i, W i ⊆ reg T c (ρ 0) i) :
    Go R k N lo W (D * N0 + E) (L, reg T c (ρ 0)) y := by
  refine Go.loop (B := fun ν => reg T c (ρ ν)) hstep (fun l _ hl i ξ => ?_)
    (fun μ ν h _ i => reg_mono (fun j => (hρ j).1 h) i) hE hlo hW
  rcases i with _ | _ | i
  · exact ⟨fun h => ⟨0, lim_pos hl, h⟩, fun ⟨_, _, h⟩ => h⟩
  · exact ⟨fun h => ⟨0, lim_pos hl, h⟩, fun ⟨_, _, h⟩ => h⟩
  · exact ⟨fun h => (hρ i).2 l hl ξ h, fun ⟨μ, h1, h2⟩ => lt_of_lt_of_le h2 ((hρ i).1 h1.le)⟩

end OMA.P323970

namespace OMA.P323970

/-- registers of a finite assignment -/
def xt {d : ℕ} (v : Fin d → Ordinal.{0}) : ℕ → Ordinal.{0} :=
  fun j => if h : j < d then v ⟨j, h⟩ else 0

theorem xt_val {d : ℕ} (v : Fin d → Ordinal.{0}) (i : Fin d) : xt v i = v i := by
  simp [xt]

theorem xt_out {d : ℕ} (v : Fin d → Ordinal.{0}) {j : ℕ} (h : d ≤ j) : xt v j = 0 := by
  simp [xt, not_lt.2 h]

theorem xt_snoc {d : ℕ} (v : Fin d → Ordinal.{0}) (y : Ordinal.{0}) :
    xt (Fin.snoc v y : Fin (d + 1) → Ordinal.{0}) = Function.update (xt v) d y := by
  funext j
  by_cases h : j = d
  · subst h
    simp [xt, Fin.snoc]
  · rw [Function.update_of_ne h]
    by_cases h1 : j < d
    · simp [xt, Fin.snoc, h1, Nat.lt_succ_of_lt h1]
    · have h2 : ¬ j < d + 1 := by omega
      simp [xt, h1, h2]

theorem xt_le {d : ℕ} {v : Fin d → Ordinal.{0}} {c : Ordinal.{0}} (h : ∀ i, v i ≤ c) (j : ℕ) :
    xt v j ≤ c := by
  unfold xt
  split_ifs
  · exact h _
  · exact bot_le

def At (R : List Ins) (q : ℕ) (l : List Ins) : Prop :=
  ∀ (i : ℕ) (I : Ins), l[i]? = some I → R[q + i]? = some I

theorem At.left {R l1 l2 : List Ins} {q : ℕ} (h : At R q (l1 ++ l2)) : At R q l1 := by
  intro i I hi
  refine h i I ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
  exact hi

theorem At.right {R l1 l2 : List Ins} {q : ℕ} (h : At R q (l1 ++ l2)) :
    At R (q + l1.length) l2 := by
  intro i I hi
  have := h (l1.length + i) I (by
    rw [List.getElem?_append_right (by omega)]; simpa using hi)
  rwa [← add_assoc] at this

theorem At.hd {R l : List Ins} {I : Ins} {q : ℕ} (h : At R q (I :: l)) : R[q]? = some I :=
  h 0 I rfl

theorem At.tl {R l : List Ins} {I : Ins} {q : ℕ} (h : At R q (I :: l)) : At R (q + 1) l := by
  intro i J hi
  have := h (i + 1) J (by simpa using hi)
  rwa [show q + (i + 1) = q + 1 + i by omega] at this

section rr
variable {R : List Ins} {k N : ℕ} {q lo : ℕ} {T : Set Ordinal.{0}} {c : Ordinal.{0}}
  {ρ ρ' ρ1 : ℕ → Ordinal.{0}} {D : Ordinal.{0}}

theorem rinc (hO : Ok R k N) {j q' : ℕ} (hI : R[q]? = some (incI (j + 2) q')) (h1 : lo ≤ q)
    (h2 : lo ≤ q') (hW : ∀ j, ρ' j ≤ ρ j) (hD : 1 + ρ j + Ordinal.omega0 ≤ D)
    (e : Function.update ρ j (ρ j + 1) = ρ1) :
    Go R k N lo (reg T c ρ') D (q, reg T c ρ) (q', reg T c ρ1) := by
  have := Go.inc (D := D) (W := reg T c ρ') hO hI h1 h2 (A := reg T c ρ) (x := ρ j) rfl
    (reg_mono hW) hD
  rwa [reg_upd, e] at this

theorem rclr (hO : Ok R k N) {j q' : ℕ} (hI : R[q]? = some (clrI (j + 2) q')) (h1 : lo ≤ q)
    (h2 : lo ≤ q') (hW : ∀ j, ρ' j ≤ ρ j) (hW0 : ρ' j = 0) (hD : 1 + ρ j + Ordinal.omega0 ≤ D)
    (e : Function.update ρ j 0 = ρ1) :
    Go R k N lo (reg T c ρ') D (q, reg T c ρ) (q', reg T c ρ1) := by
  have := Go.clr (D := D) (W := reg T c ρ') hO hI h1 h2 (A := reg T c ρ) (x := ρ j) rfl
    (reg_mono hW) (by simp [reg, hW0]) hD
  rwa [reg_upd, e] at this

open Classical in
theorem rcmp (hO : Ok R k N) {i j q' : ℕ} {f : Bool → Bool → ℕ}
    (hI : R[q]? = some (cmpI (i + 2) (j + 2) f)) (h1 : lo ≤ q)
    (e : f (decide (ρ j < ρ i)) (decide (ρ i < ρ j)) = q')
    (h2 : lo ≤ q') (hW : ∀ j, ρ' j ≤ ρ j) (hD : 1 + ρ i + Ordinal.omega0 ≤ D) :
    Go R k N lo (reg T c ρ') D (q, reg T c ρ) (q', reg T c ρ) := by
  subst e
  exact Go.cmp (D := D) (W := reg T c ρ') hO hI h1 (A := reg T c ρ) (x := ρ i) (y := ρ j) rfl rfl
    h2 (reg_mono hW) hD

open Classical in
theorem rcmc (hO : Ok R k N) {i q' : ℕ} {f : Bool → Bool → ℕ}
    (hI : R[q]? = some (cmpI (i + 2) 1 f)) (h1 : lo ≤ q)
    (e : f (decide (c < ρ i)) (decide (ρ i < c)) = q')
    (h2 : lo ≤ q') (hW : ∀ j, ρ' j ≤ ρ j) (hD : 1 + ρ i + Ordinal.omega0 ≤ D) :
    Go R k N lo (reg T c ρ') D (q, reg T c ρ) (q', reg T c ρ) := by
  subst e
  exact Go.cmp (D := D) (W := reg T c ρ') hO hI h1 (A := reg T c ρ) (x := ρ i) (y := c) rfl rfl
    h2 (reg_mono hW) hD

end rr

/-- three scratch registers -/
def r3 (ρ : ℕ → Ordinal.{0}) (d : ℕ) (a b e : Ordinal.{0}) : ℕ → Ordinal.{0} :=
  fun j => if j = d then a else if j = d + 1 then b else if j = d + 2 then e else ρ j

section r3
variable {ρ : ℕ → Ordinal.{0}} {d : ℕ} {a b e a' b' e' : Ordinal.{0}}

theorem r3_a : Function.update (r3 ρ d a b e) d a' = r3 ρ d a' b e := by
  funext j
  by_cases h : j = d
  · subst h; simp [r3]
  · rw [Function.update_of_ne h]; simp [r3, h]

theorem r3_b : Function.update (r3 ρ d a b e) (d + 1) b' = r3 ρ d a b' e := by
  funext j
  by_cases h : j = d + 1
  · subst h; simp [r3]
  · rw [Function.update_of_ne h]; simp [r3, h]

theorem r3_e : Function.update (r3 ρ d a b e) (d + 2) e' = r3 ρ d a b e' := by
  funext j
  by_cases h : j = d + 2
  · subst h; simp [r3]
  · rw [Function.update_of_ne h]; simp [r3, h]

theorem r3_0 (h0 : ρ d = 0) (h1 : ρ (d + 1) = 0) (h2 : ρ (d + 2) = 0) : r3 ρ d 0 0 0 = ρ := by
  funext j
  unfold r3
  split_ifs with h h' h'' <;> simp_all

theorem r3_le (h : a ≤ a') (h' : b ≤ b') (h'' : e ≤ e') (j : ℕ) :
    r3 ρ d a b e j ≤ r3 ρ d a' b' e' j := by
  unfold r3
  split_ifs <;> first | assumption | exact le_rfl

theorem r3_x {j : ℕ} (h : j < d) : r3 ρ d a b e j = ρ j := by
  unfold r3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem r3_va : r3 ρ d a b e d = a := by simp [r3]
theorem r3_vb : r3 ρ d a b e (d + 1) = b := by simp [r3]
theorem r3_ve : r3 ρ d a b e (d + 2) = e := by simp [r3]

theorem r3_cts {f g h : Ordinal.{0} → Ordinal.{0}} (h1 : Cts f) (h2 : Cts g) (h3 : Cts h) (j : ℕ) :
    Cts (fun ν => r3 ρ d (f ν) (g ν) (h ν) j) := by
  unfold r3
  split_ifs <;> first | assumption | exact Cts.const _
end r3

def dmc (d z θ x y q qy qn : ℕ) : List Ins :=
  [cmpI (y + 2) (θ + 2) (fun _ b => if b = true then q + 1 else qn),
   cmpI (d + 1 + 2) (x + 2) (fun _ b => if b = true then q + 2 else q + 7),
   cmpI (d + 2 + 2) (θ + 2) (fun _ b => if b = true then q + 3 else q + 5),
   incI (d + 2 + 2) (q + 4),
   incI (d + 2) (q + 2),
   clrI (d + 2 + 2) (q + 6),
   incI (d + 1 + 2) (q + 1),
   cmpI (d + 2 + 2) (y + 2) (fun _ b => if b = true then q + 8 else q + 10),
   incI (d + 2 + 2) (q + 9),
   incI (d + 2) (q + 7),
   clrI (d + 2 + 2) (q + 11),
   clrI (d + 1 + 2) (q + 12),
   cmpI (d + 2) (z + 2) (fun a b => if (a = true ∨ b = true) then q + 14 else q + 13),
   clrI (d + 2) qy,
   clrI (d + 2) qn]

def D1 (c0 : Ordinal.{0}) : Ordinal.{0} := 1 + (c0 * c0 + c0) + Ordinal.omega0
def D2 (c0 : Ordinal.{0}) : Ordinal.{0} := D1 c0 + (D1 c0 + D1 c0)
def D3 (c0 : Ordinal.{0}) : Ordinal.{0} := D1 c0 + (D2 c0 * c0 + D2 c0)
def D4 (c0 : Ordinal.{0}) : Ordinal.{0} :=
  D1 c0 + (D3 c0 * c0 + (D1 c0 + (D2 c0 * c0 + (D1 c0 + (D1 c0 + (D1 c0 + (D1 c0 + D1 c0)))))))

theorem dm_ok {R : List Ins} {k N : ℕ} (hO : Ok R k N) {d z θ x y q qy qn lo : ℕ}
    (hA : At R q (dmc d z θ x y q qy qn)) (h1 : lo ≤ q) (h2 : lo ≤ qy) (h3 : lo ≤ qn)
    {T : Set Ordinal.{0}} {c c0 : Ordinal.{0}}
    {ρ : ℕ → Ordinal.{0}} (hρ0 : ρ d = 0) (hρ1 : ρ (d + 1) = 0) (hρ2 : ρ (d + 2) = 0)
    (hz : z < d) (hθ : θ < d) (hx : x < d) (hy : y < d) (hc : ∀ j, ρ j ≤ c0) :
    (ρ y < ρ θ ∧ ρ z = ρ θ * ρ x + ρ y →
      Go R k N lo (reg T c ρ) (D4 c0) (q, reg T c ρ) (qy, reg T c ρ)) ∧
    (¬ (ρ y < ρ θ ∧ ρ z = ρ θ * ρ x + ρ y) →
      Go R k N lo (reg T c ρ) (D4 c0) (q, reg T c ρ) (qn, reg T c ρ)) := by
  have i0 := hA.hd
  have i1 := hA.tl.hd
  have i2 := hA.tl.tl.hd
  have i3 := hA.tl.tl.tl.hd
  have i4 := hA.tl.tl.tl.tl.hd
  have i5 := hA.tl.tl.tl.tl.tl.hd
  have i6 := hA.tl.tl.tl.tl.tl.tl.hd
  have i7 := hA.tl.tl.tl.tl.tl.tl.tl.hd
  have i8 := hA.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i9 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i10 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i11 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i12 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i13 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  have i14 := hA.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl.hd
  simp only [add_assoc, Nat.reduceAdd] at i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14
  have hb : ∀ x : Ordinal.{0}, x ≤ c0 * c0 + c0 → 1 + x + Ordinal.omega0 ≤ D1 c0 := by
    intro x hx; unfold D1; gcongr
  have hb0 : ∀ x : Ordinal.{0}, x ≤ c0 → 1 + x + Ordinal.omega0 ≤ D1 c0 :=
    fun x hx => hb x (hx.trans le_add_self)
  have hS0 : r3 ρ d 0 0 0 = ρ := r3_0 hρ0 hρ1 hρ2
  have hcn : ∀ a b, a ≤ c0 → b ≤ c0 → ρ θ * a + b ≤ c0 * c0 + c0 := by
    intro a b ha hb; gcongr; exact hc θ
  -- the final part
  have fin : ∀ (qr : ℕ) (qq : ℕ), lo ≤ qr → lo ≤ qq →
      R[qq]? = some (clrI (d + 2) qr) →
      ((if (ρ z < ρ θ * ρ x + ρ y ∨ ρ θ * ρ x + ρ y < ρ z) then q + 14 else q + 13) = qq) →
      Go R k N lo (reg T c ρ) (D3 c0 * c0 + (D1 c0 + (D2 c0 * c0 + (D1 c0 + (D1 c0 +
        (D1 c0 + (D1 c0 + D1 c0)))))))
        (q + 1, reg T c ρ) (qr, reg T c ρ) := by
    intro qr qq hqr hqq hqI hqe
    have E2 : Go R k N lo (reg T c ρ) (D2 c0 * ρ y + (D1 c0 + (D1 c0 + (D1 c0 + (D1 c0 + D1 c0)))))
        (q + 7, reg T c (r3 ρ d (ρ θ * ρ x + 0) (ρ x) 0)) (qr, reg T c ρ) := by
      refine Go.rloop (ρ := fun μ => r3 ρ d (ρ θ * ρ x + μ) (ρ x) μ)
        (r3_cts (Cts.add _) (Cts.const _) Cts.id) ?_ ?_ (by omega) ?_
      · intro μ hμ
        have hμ' : μ + 1 ≤ ρ y := Order.add_one_le_of_lt hμ
        refine Go.trans (y := (q + 8, reg T c (r3 ρ d (ρ θ * ρ x + μ) (ρ x) μ)))
          (rcmp hO i7 le_rfl ?_ (by omega) (fun _ => le_rfl) ?_)
          (Go.trans (y := (q + 9, reg T c (r3 ρ d (ρ θ * ρ x + μ) (ρ x) (μ + 1))))
            (rinc hO i8 (by omega) (by omega) (fun _ => le_rfl) ?_ ?_)
            (rinc hO i9 (by omega) (by omega) (r3_le le_rfl le_rfl le_self_add) ?_ ?_))
        · rw [r3_ve, r3_x hy]; simp [hμ]
        · rw [r3_ve]; exact hb0 _ (hμ.le.trans (hc y))
        · rw [r3_ve]; exact hb0 _ (hμ.le.trans (hc y))
        · rw [r3_ve, r3_e]
        · rw [r3_va]; exact hb _ (hcn _ _ (hc x) (hμ.le.trans (hc y)))
        · rw [r3_va, r3_a, add_assoc]
      · refine Go.trans (y := (q + 10, reg T c (r3 ρ d (ρ θ * ρ x + ρ y) (ρ x) (ρ y))))
          (rcmp hO i7 (by omega) ?_ (by omega) ?_ ?_)
          (Go.trans (y := (q + 11, reg T c (r3 ρ d (ρ θ * ρ x + ρ y) (ρ x) 0)))
            (rclr hO i10 (by omega) (by omega) ?_ hρ2 ?_ ?_)
            (Go.trans (y := (q + 12, reg T c (r3 ρ d (ρ θ * ρ x + ρ y) 0 0)))
              (rclr hO i11 (by omega) (by omega) ?_ hρ1 ?_ ?_)
              (Go.trans (y := (qq, reg T c (r3 ρ d (ρ θ * ρ x + ρ y) 0 0)))
                (rcmp hO i12 (by omega) ?_ hqq ?_ ?_)
                (rclr hO hqI hqq hqr ?_ hρ0 ?_ ?_))))
        · rw [r3_ve, r3_x hy]; simp
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_ve]; exact hb0 _ (hc y)
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_ve]; exact hb0 _ (hc y)
        · rw [r3_e]
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_vb]; exact hb0 _ (hc x)
        · rw [r3_b]
        · rw [r3_va, r3_x hz]; simpa using hqe
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_va]; exact hb _ (hcn _ _ (hc x) (hc y))
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_va]; exact hb _ (hcn _ _ (hc x) (hc y))
        · rw [r3_a, hS0]
      · refine reg_mono ?_
        nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
    have E1 : Go R k N lo (reg T c ρ) (D3 c0 * ρ x + (D1 c0 + (D2 c0 * ρ y + (D1 c0 + (D1 c0 +
        (D1 c0 + (D1 c0 + D1 c0)))))))
        (q + 1, reg T c (r3 ρ d (ρ θ * 0) 0 0)) (qr, reg T c ρ) := by
      refine Go.rloop (ρ := fun ν => r3 ρ d (ρ θ * ν) ν 0)
        (r3_cts (Cts.mul _) Cts.id (Cts.const _)) ?_ ?_ (by omega) ?_
      · intro ν hν
        have F1 : Go R k N (q + 1) (reg T c (r3 ρ d (ρ θ * ν) ν 0))
            (D2 c0 * ρ θ + (D1 c0 + (D1 c0 + D1 c0)))
            (q + 2, reg T c (r3 ρ d (ρ θ * ν + 0) ν 0))
            (q + 1, reg T c (r3 ρ d (ρ θ * (ν + 1)) (ν + 1) 0)) := by
          refine Go.rloop (ρ := fun μ => r3 ρ d (ρ θ * ν + μ) ν μ)
            (r3_cts (Cts.add _) (Cts.const _) Cts.id) ?_ ?_ (by omega) ?_
          · intro μ hμ
            refine Go.trans (y := (q + 3, reg T c (r3 ρ d (ρ θ * ν + μ) ν μ)))
              (rcmp hO i2 le_rfl ?_ (by omega) (fun _ => le_rfl) ?_)
              (Go.trans (y := (q + 4, reg T c (r3 ρ d (ρ θ * ν + μ) ν (μ + 1))))
                (rinc hO i3 (by omega) (by omega) (fun _ => le_rfl) ?_ ?_)
                (rinc hO i4 (by omega) (by omega) (r3_le le_rfl le_rfl le_self_add) ?_ ?_))
            · rw [r3_ve, r3_x hθ]; simp [hμ]
            · rw [r3_ve]; exact hb0 _ (hμ.le.trans (hc θ))
            · rw [r3_ve]; exact hb0 _ (hμ.le.trans (hc θ))
            · rw [r3_ve, r3_e]
            · rw [r3_va]; exact hb _ (hcn _ _ (hν.le.trans (hc x)) (hμ.le.trans (hc θ)))
            · rw [r3_va, r3_a, add_assoc]
          · refine Go.trans (y := (q + 5, reg T c (r3 ρ d (ρ θ * ν + ρ θ) ν (ρ θ))))
              (rcmp hO i2 (by omega) ?_ (by omega) ?_ ?_)
              (Go.trans (y := (q + 6, reg T c (r3 ρ d (ρ θ * ν + ρ θ) ν 0)))
                (rclr hO i5 (by omega) (by omega) ?_ r3_ve ?_ ?_)
                (rinc hO i6 (by omega) (by omega) ?_ ?_ ?_))
            · rw [r3_ve, r3_x hθ]; simp
            · exact r3_le le_self_add le_rfl bot_le
            · rw [r3_ve]; exact hb0 _ (hc θ)
            · exact r3_le le_self_add le_rfl bot_le
            · rw [r3_ve]; exact hb0 _ (hc θ)
            · rw [r3_e]
            · exact r3_le le_self_add le_rfl bot_le
            · rw [r3_vb]; exact hb0 _ (hν.le.trans (hc x))
            · rw [r3_vb, r3_b, mul_add_one]
          · exact reg_mono (r3_le le_self_add le_rfl le_rfl)
        rw [add_zero] at F1
        refine Go.mono (Go.trans (y := (q + 2, reg T c (r3 ρ d (ρ θ * ν) ν 0)))
          (rcmp (D := D1 c0) hO i1 le_rfl ?_ (by omega) (fun _ => le_rfl) ?_) F1) le_rfl
          (fun _ => subset_rfl) ?_
        · rw [r3_vb, r3_x hx]; simp [hν]
        · rw [r3_vb]; exact hb0 _ (hν.le.trans (hc x))
        · unfold D3
          gcongr
          · exact hc θ
          · exact le_rfl
      · rw [add_zero] at E2
        refine Go.trans (y := (q + 7, reg T c (r3 ρ d (ρ θ * ρ x) (ρ x) 0)))
          (rcmp hO i1 (by omega) ?_ (by omega) ?_ ?_) E2
        · rw [r3_vb, r3_x hx]; simp
        · nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
        · rw [r3_vb]; exact hb0 _ (hc x)
      · refine reg_mono ?_
        nth_rw 1 [← hS0]; exact r3_le bot_le bot_le bot_le
    rw [mul_zero, hS0] at E1
    refine Go.mono E1 le_rfl (fun _ => subset_rfl) ?_
    gcongr
    · exact hc x
    · exact hc y
  by_cases hyθ : ρ y < ρ θ
  · have st : Go R k N lo (reg T c ρ) (D1 c0) (q, reg T c ρ) (q + 1, reg T c ρ) := by
      refine rcmp hO i0 h1 ?_ (by omega) (fun _ => le_rfl) (hb0 _ (hc y))
      simp [hyθ]
    constructor
    · rintro ⟨_, h⟩
      refine Go.trans st (fin qy (q + 13) h2 (by omega) i13 ?_)
      rw [if_neg]
      rw [h]; simp
    · intro h
      refine Go.trans st (fin qn (q + 14) h3 (by omega) i14 ?_)
      rw [if_pos]
      by_contra h'
      push Not at h'
      exact h ⟨hyθ, le_antisymm h'.2 h'.1⟩
  · refine ⟨fun h => absurd h.1 hyθ, fun _ => ?_⟩
    refine Go.mono (rcmp (D := D1 c0) (q' := qn) hO i0 h1 ?_ h3 (fun _ => le_rfl) (hb0 _ (hc y)))
      le_rfl (fun _ => subset_rfl) ?_
    · simp [hyθ]
    · unfold D4; exact le_self_add

end OMA.P323970

namespace OMA.P323970

def flen : {d : ℕ} → FO d → ℕ
  | _, .lt _ _ => 1
  | _, .tab _ => 1
  | _, .dm _ _ _ _ => 15
  | _, .neg φ => flen φ
  | _, .and φ ψ => flen φ + flen ψ
  | _, .ex φ => 1 + (flen φ + 3)

def comp : {d : ℕ} → FO d → ℕ → ℕ → ℕ → List Ins
  | _, .lt i j, _, qy, qn => [cmpI (i + 2) (j + 2) (fun _ b => if b = true then qy else qn)]
  | _, .tab i, _, qy, qn => [tstI (i + 2) qy qn]
  | d, .dm z θ x y, q, qy, qn => dmc d z θ x y q qy qn
  | _, .neg φ, q, qy, qn => comp φ q qn qy
  | _, .and φ ψ, q, qy, qn => comp φ q (q + flen φ) qn ++ comp ψ (q + flen φ) qy qn
  | d, .ex φ, q, qy, qn =>
      cmpI (d + 2) 1 (fun _ b => if b = true then q + 1 else q + 1 + flen φ + 2) ::
        (comp φ (q + 1) (q + 1 + flen φ + 1) (q + 1 + flen φ) ++
          [incI (d + 2) q, clrI (d + 2) qy, clrI (d + 2) qn])

theorem comp_len {d : ℕ} (φ : FO d) : ∀ q qy qn, (comp φ q qy qn).length = flen φ := by
  induction φ with
  | lt i j => intros; rfl
  | tab i => intros; rfl
  | dm z θ x y => intros; rfl
  | neg φ ih => intro q qy qn; exact ih _ _ _
  | and φ ψ ih1 ih2 => intro q qy qn; simp [comp, flen, ih1, ih2]
  | ex φ ih => intro q qy qn; simp only [comp, flen, List.length_cons, List.length_append, ih,
      List.length_nil]; omega

/-- small bound -/
def Sm (c0 D : Ordinal.{0}) : Prop := ∀ γ, Admissible γ → Ordinal.omega0 < γ → c0 < γ → D < γ

theorem Sm.add {c0 D D' : Ordinal.{0}} (h : Sm c0 D) (h' : Sm c0 D') : Sm c0 (D + D') :=
  fun γ hγ h1 h2 => adm_add hγ (h γ hγ h1 h2) (h' γ hγ h1 h2)

theorem Sm.mul {c0 D D' : Ordinal.{0}} (h : Sm c0 D) (h' : Sm c0 D') : Sm c0 (D * D') :=
  fun γ hγ h1 h2 => adm_mul hγ (h γ hγ h1 h2) (h' γ hγ h1 h2)

theorem Sm.om {c0 : Ordinal.{0}} : Sm c0 Ordinal.omega0 := fun _ _ h _ => h
theorem Sm.self {c0 : Ordinal.{0}} : Sm c0 c0 := fun _ _ _ h => h
theorem Sm.one {c0 : Ordinal.{0}} : Sm c0 1 := fun _ _ h _ => Ordinal.one_lt_omega0.trans h

theorem sm_D1 {c0 : Ordinal.{0}} : Sm c0 (D1 c0) :=
  (Sm.one.add ((Sm.self.mul Sm.self).add Sm.self)).add Sm.om
theorem sm_D2 {c0 : Ordinal.{0}} : Sm c0 (D2 c0) := sm_D1.add (sm_D1.add sm_D1)
theorem sm_D3 {c0 : Ordinal.{0}} : Sm c0 (D3 c0) := sm_D1.add ((sm_D2.mul Sm.self).add sm_D2)
theorem sm_D4 {c0 : Ordinal.{0}} : Sm c0 (D4 c0) :=
  sm_D1.add ((sm_D3.mul Sm.self).add (sm_D1.add ((sm_D2.mul Sm.self).add
    (sm_D1.add (sm_D1.add (sm_D1.add (sm_D1.add sm_D1)))))))

theorem hbD {c0 : Ordinal.{0}} : ∀ x : Ordinal.{0}, x ≤ c0 → 1 + x + Ordinal.omega0 ≤ D1 c0 := by
  intro x hx; unfold D1; gcongr; exact hx.trans le_add_self

theorem comp_ok (c0 : Ordinal.{0}) {d : ℕ} (φ : FO d) : ∃ D, Sm c0 D ∧
    ∀ (R : List Ins) (k N : ℕ), Ok R k N → ∀ q qy qn lo, At R q (comp φ q qy qn) →
      lo ≤ q → lo ≤ qy → lo ≤ qn → ∀ (T : Set Ordinal.{0}) (c : Ordinal.{0}), c ≤ c0 →
      ∀ (v : Fin d → Ordinal.{0}), (∀ i, v i ≤ c) →
      (FSat T c φ v → Go R k N lo (reg T c (xt v)) D (q, reg T c (xt v)) (qy, reg T c (xt v))) ∧
      (¬ FSat T c φ v →
        Go R k N lo (reg T c (xt v)) D (q, reg T c (xt v)) (qn, reg T c (xt v))) := by
  induction φ with
  | lt i j =>
    refine ⟨D1 c0, sm_D1, fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have hD := hbD _ ((xt_le hv i).trans hc)
    constructor
    · intro h
      refine rcmp hO hA.hd h1 ?_ h2 (fun _ => le_rfl) hD
      rw [xt_val, xt_val]
      simp only [FSat] at h
      simp [h]
    · intro h
      refine rcmp hO hA.hd h1 ?_ h3 (fun _ => le_rfl) hD
      rw [xt_val, xt_val]
      simp only [FSat] at h
      simp [h]
  | tab i =>
    refine ⟨D1 c0, sm_D1, fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have hD := hbD _ ((xt_le hv i).trans hc)
    have := Go.tst (W := reg T c (xt v)) hO hA.hd h1 (A := reg T c (xt v)) (x := xt v i) rfl
      h2 h3 (fun _ => subset_rfl) hD
    constructor
    · intro h
      rwa [if_pos] at this
      rw [xt_val]; exact h
    · intro h
      rwa [if_neg] at this
      rw [xt_val]; exact h
  | @dm d z θ x y =>
    refine ⟨D4 c0, sm_D4, fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have := dm_ok hO hA h1 h2 h3 (T := T) (c := c) (c0 := c0) (ρ := xt v) (xt_out v le_rfl)
      (xt_out v (by omega)) (xt_out v (by omega)) z.2 θ.2 x.2 y.2 (fun j => (xt_le hv j).trans hc)
    rw [xt_val, xt_val, xt_val, xt_val] at this
    exact this
  | neg φ ih =>
    obtain ⟨D, hD, H⟩ := ih
    refine ⟨D, hD, fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have := H R k N hO q qn qy lo hA h1 h3 h2 T c hc v hv
    exact ⟨fun h => this.2 h, fun h => this.1 (not_not.1 h)⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨D, hD, H⟩ := ih1
    obtain ⟨D', hD', H'⟩ := ih2
    refine ⟨D + D', hD.add hD', fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have a1 := At.left hA
    have a2 := At.right hA
    rw [comp_len] at a2
    have b1 := H R k N hO q (q + flen φ) qn lo a1 h1 (by omega) h3 T c hc v hv
    have b2 := H' R k N hO (q + flen φ) qy qn lo a2 (by omega) h2 h3 T c hc v hv
    constructor
    · intro h
      exact (b1.1 h.1).trans (b2.1 h.2)
    · intro h
      by_cases h' : FSat T c φ v
      · exact (b1.1 h').trans (b2.2 fun h'' => h ⟨h', h''⟩)
      · exact (b1.2 h').mono le_rfl (fun _ => subset_rfl) le_self_add
  | @ex d φ ih =>
    obtain ⟨D, hD, H⟩ := ih
    refine ⟨(D1 c0 + (D + D1 c0)) * c0 + (D1 c0 + (D + D1 c0)),
      ((sm_D1.add (hD.add sm_D1)).mul Sm.self).add (sm_D1.add (hD.add sm_D1)),
      fun R k N hO q qy qn lo hA h1 h2 h3 T c hc v hv => ?_⟩
    have i0 := At.hd hA
    have a1 := At.left (At.tl hA)
    have a2 := At.right (At.tl hA)
    rw [comp_len] at a2
    have i1 := a2.hd
    have i2 := a2.tl.hd
    have i3 := a2.tl.tl.hd
    have hv' : ∀ ν ≤ c, ∀ i, (Fin.snoc v ν : Fin (d + 1) → Ordinal.{0}) i ≤ c := by
      intro ν hν i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hν
      · rw [Fin.snoc_castSucc]; exact hv i
    have e0 : Function.update (xt v) d 0 = xt v := by
      rw [Function.update_eq_self_iff]
      exact (xt_out v le_rfl).symm
    have hle : ∀ ν, ∀ j, xt v j ≤ Function.update (xt v) d ν j := by
      intro ν j
      by_cases h : j = d
      · subst h; rw [xt_out v le_rfl]; exact bot_le
      · rw [Function.update_of_ne h]
    have H1 : ∀ lo' ≤ q + 1, ∀ ν ≤ c, FSat T c φ (Fin.snoc v ν) →
        Go R k N lo' (reg T c (Function.update (xt v) d ν)) D
          (q + 1, reg T c (Function.update (xt v) d ν))
          (q + 1 + flen φ + 1, reg T c (Function.update (xt v) d ν)) := by
      intro lo' hlo ν hν h
      have := (H R k N hO _ _ _ lo' a1 hlo (by omega) (by omega) T c hc _ (hv' ν hν)).1 h
      rwa [xt_snoc] at this
    have H2 : ∀ lo' ≤ q + 1, ∀ ν ≤ c, ¬ FSat T c φ (Fin.snoc v ν) →
        Go R k N lo' (reg T c (Function.update (xt v) d ν)) D
          (q + 1, reg T c (Function.update (xt v) d ν))
          (q + 1 + flen φ, reg T c (Function.update (xt v) d ν)) := by
      intro lo' hlo ν hν h
      have := (H R k N hO _ _ _ lo' a1 hlo (by omega) (by omega) T c hc _ (hv' ν hν)).2 h
      rwa [xt_snoc] at this
    have hctsu : ∀ j, Cts (fun ν => Function.update (xt v) d ν j) := by
      intro j
      by_cases h : j = d
      · subst h; simp only [Function.update_self]; exact Cts.id
      · simp only [Function.update_of_ne h]; exact Cts.const _
    have hstep : ∀ ν < c, ¬ FSat T c φ (Fin.snoc v ν) →
        Go R k N q (reg T c (Function.update (xt v) d ν)) (D1 c0 + (D + D1 c0))
          (q, reg T c (Function.update (xt v) d ν))
          (q, reg T c (Function.update (xt v) d (ν + 1))) := by
      intro ν hν h
      refine Go.trans (y := (q + 1, reg T c (Function.update (xt v) d ν)))
        (rcmc hO i0 le_rfl ?_ (by omega) (fun _ => le_rfl) ?_)
        (Go.trans (H2 q (by omega) ν hν.le h) (rinc hO i1 (by omega) le_rfl (fun _ => le_rfl) ?_ ?_))
      · rw [Function.update_self]; simp [hν]
      · rw [Function.update_self]; exact hbD _ (hν.le.trans hc)
      · rw [Function.update_self]; exact hbD _ (hν.le.trans hc)
      · rw [Function.update_self, Function.update_idem]
    constructor
    · intro h
      have hne : {y : Ordinal.{0} | y < c ∧ FSat T c φ (Fin.snoc v y)}.Nonempty := h
      have hN := csInf_mem hne
      set N0 := sInf {y : Ordinal.{0} | y < c ∧ FSat T c φ (Fin.snoc v y)} with hN0
      have := Go.rloop (R := R) (k := k) (N := N) (T := T) (c := c) (lo := lo)
        (ρ := fun ν => Function.update (xt v) d ν) (N0 := N0) (L := q)
        (D := D1 c0 + (D + D1 c0)) (W := reg T c (xt v)) (E := D1 c0 + (D + D1 c0))
        (y := (qy, reg T c (xt v))) hctsu (fun ν hν => hstep ν (hν.trans hN.1) fun h' =>
          absurd (csInf_le' (s := {y : Ordinal.{0} | y < c ∧ FSat T c φ (Fin.snoc v y)})
            ⟨hν.trans hN.1, h'⟩) (not_le.2 hν)) ?_ h1 (reg_mono (hle 0))
      · rw [e0] at this
        refine this.mono le_rfl (fun _ => subset_rfl) ?_
        gcongr
        exact hN.1.le.trans hc
      · refine Go.trans (y := (q + 1, reg T c (Function.update (xt v) d N0)))
          (rcmc hO i0 h1 ?_ (by omega) (hle _) ?_)
          (Go.trans ((H1 lo (by omega) N0 hN.1.le hN.2).mono le_rfl (reg_mono (hle N0)) le_rfl)
            (rclr hO i2 (by omega) h2 (hle _) (xt_out v le_rfl) ?_ ?_))
        · rw [Function.update_self]; simp [hN.1]
        · rw [Function.update_self]; exact hbD _ (hN.1.le.trans hc)
        · rw [Function.update_self]; exact hbD _ (hN.1.le.trans hc)
        · rw [Function.update_idem, e0]
    · intro h
      have h' : ∀ ν < c, ¬ FSat T c φ (Fin.snoc v ν) := fun ν hν h' => h ⟨ν, hν, h'⟩
      have := Go.rloop (R := R) (k := k) (N := N) (T := T) (c := c) (lo := lo)
        (ρ := fun ν => Function.update (xt v) d ν) (N0 := c) (L := q)
        (D := D1 c0 + (D + D1 c0)) (W := reg T c (xt v)) (E := D1 c0 + D1 c0)
        (y := (qn, reg T c (xt v))) hctsu (fun ν hν => hstep ν hν (h' ν hν)) ?_ h1
        (reg_mono (hle 0))
      · rw [e0] at this
        refine this.mono le_rfl (fun _ => subset_rfl) ?_
        gcongr
        exact le_add_self
      · refine Go.trans (y := (q + 1 + flen φ + 2, reg T c (Function.update (xt v) d c)))
          (rcmc hO i0 h1 ?_ (by omega) (hle _) ?_)
          (rclr hO i3 (by omega) h3 (hle _) (xt_out v le_rfl) ?_ ?_)
        · rw [Function.update_self]; simp
        · rw [Function.update_self]; exact hbD _ hc
        · rw [Function.update_self]; exact hbD _ hc
        · rw [Function.update_idem, e0]

/-- every code list has suitable parameters -/
theorem ok_exists (R : List Ins) : ∃ k N, Ok R k N := by
  suffices h : ∃ k N, 0 < k ∧ ∀ I ∈ R, I.a < k ∧ I.b < k ∧ ∀ x y z, I.nx x y z ≤ N by
    obtain ⟨k, N, h0, h⟩ := h
    exact ⟨k, max N R.length, le_max_right _ _, h0, fun I hI =>
      ⟨(h I hI).1, (h I hI).2.1, fun x y z => ((h I hI).2.2 x y z).trans (le_max_left _ _)⟩⟩
  induction R with
  | nil => exact ⟨1, 0, one_pos, by simp⟩
  | cons I R ih =>
    obtain ⟨k, N, h0, h⟩ := ih
    refine ⟨max k (max I.a I.b + 1), max N (∑ x : Bool, ∑ y : Bool, ∑ z : Bool, I.nx x y z),
      by omega, fun J hJ => ?_⟩
    rcases List.mem_cons.1 hJ with rfl | hJ
    · refine ⟨by omega, by omega, fun x y z => le_max_of_le_right ?_⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun x : Bool => ∑ y : Bool, ∑ z : Bool,
        J.nx x y z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      refine le_trans ?_ (Finset.single_le_sum (f := fun y : Bool => ∑ z : Bool,
        J.nx x y z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      exact Finset.single_le_sum (f := fun z : Bool => J.nx x y z) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ z)
    · obtain ⟨h1, h2, h3⟩ := h J hJ
      exact ⟨by omega, by omega, fun x y z => (h3 x y z).trans (le_max_left _ _)⟩

end OMA.P323970

namespace OMA.P323970

theorem fsat_cut (T : Set Ordinal.{0}) (c : Ordinal.{0}) {d : ℕ} (φ : FO d) :
    ∀ v : Fin d → Ordinal.{0}, (∀ i, v i < c) →
      (FSat (T ∩ Set.Iio c) c φ v ↔ FSat T c φ v) := by
  induction φ with
  | lt i j => intro v _; rfl
  | tab i => intro v hv; exact ⟨fun h => h.1, fun h => ⟨h, hv i⟩⟩
  | dm z θ x y => intro v _; rfl
  | neg φ ih => intro v hv; exact not_congr (ih v hv)
  | and φ ψ ih1 ih2 => intro v hv; exact and_congr (ih1 v hv) (ih2 v hv)
  | ex φ ih =>
    intro v hv
    refine exists_congr fun y => and_congr_right fun hy => ih _ fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact hy
    · rw [Fin.snoc_castSucc]; exact hv i

/-- the truth table computed by recursion on ordinals -/
def tt (Φ : FO 0) (c : Ordinal.{0}) : Prop :=
  FSat {x | ∃ _ : x < c, tt Φ x} c Φ Fin.elim0
termination_by c

def TT (Φ : FO 0) : Set Ordinal.{0} := {c | tt Φ c}

theorem mem_TT {Φ : FO 0} {c : Ordinal.{0}} : c ∈ TT Φ ↔ FSat (TT Φ) c Φ Fin.elim0 := by
  rw [← fsat_cut _ _ _ _ (fun i => i.elim0)]
  change tt Φ c ↔ _
  rw [tt]
  have : {x | ∃ _ : x < c, tt Φ x} = TT Φ ∩ Set.Iio c := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [this]

def mainR (Φ ψ : FO 0) : List Ins :=
  comp ψ 0 (flen ψ + flen Φ + 2) (flen ψ) ++
    (comp Φ (flen ψ) (flen ψ + flen Φ) (flen ψ + flen Φ + 1) ++
      [wrI 1 (flen ψ + flen Φ + 1), incI 1 0])

theorem mainR_len (Φ ψ : FO 0) : (mainR Φ ψ).length = flen ψ + flen Φ + 2 := by
  simp [mainR, comp_len, add_assoc]

theorem en_init (R : List Ins) (k N : ℕ) : En 1 0 (fun _ => ∅) ((mk R k N).config 1) := by
  have e : (mk R k N).config 1 = (mk R k N).step ((mk R k N).config 0) := by
    rw [← config_succ, zero_add]
  have hs : ((mk R k N).config 0).state = 0 := by rw [config_zero]
  have hh : ∀ i, ((mk R k N).config 0).head i = 0 := by rw [config_zero]; exact fun _ => rfl
  have ht : ∀ i ξ, ((mk R k N).config 0).tape i ξ = false := by
    rw [config_zero]; exact fun _ _ => rfl
  have hc : ((mk R k N).config 0).state < (mk R k N).numStates := by
    rw [hs]; change 0 < 2 * N + 3; omega
  rw [e]
  refine ⟨?_, fun i => ?_, fun ξ => ?_, fun i hi ξ => ?_⟩
  · rw [step_state hc, hs]; simp
  · rw [step_head hc, hs, hh]; simp [moveLeft_zero]
  · rw [step_tape hc, hs, hh]
    by_cases h : ξ = 0
    · subst h; simp
    · rw [Function.update_of_ne h, ht]; simp [h]
  · rw [step_tape hc, hs, hh]
    by_cases h : ξ = 0
    · subst h; simp [ht]
    · rw [Function.update_of_ne h, ht]; simp

/-- the main machine: it finds the least c with FSat (TT Φ) c ψ and stops after c steps -/
theorem MT (Φ ψ : FO 0) {c0 : Ordinal.{0}} (h : FSat (TT Φ) c0 ψ Fin.elim0)
    (hmin : ∀ c < c0, ¬ FSat (TT Φ) c ψ Fin.elim0) :
    ∃ t, Clockable t ∧ c0 ≤ t ∧
      ∀ γ, Admissible γ → Ordinal.omega0 < γ → c0 < γ → t < γ := by
  obtain ⟨Dp, hDp, Hp⟩ := comp_ok c0 ψ
  obtain ⟨DP, hDP, HP⟩ := comp_ok c0 Φ
  obtain ⟨k, N, hO⟩ := ok_exists (mainR Φ ψ)
  have hA : At (mainR Φ ψ) 0 (mainR Φ ψ) := fun i I hi => by rwa [zero_add]
  have hA1 := At.left hA
  have hA2 := At.right hA
  rw [comp_len, zero_add] at hA2
  have hA3 := At.left hA2
  have hA4 := At.right hA2
  rw [comp_len] at hA4
  have i1 := hA4.hd
  have i2 := hA4.tl.hd
  have hk : 1 < k := (hO.2.2 _ (List.mem_of_getElem? i1)).1
  set B : Ordinal.{0} → Tp := fun c => reg (TT Φ ∩ Set.Iio c) c (xt (Fin.elim0 : Fin 0 → _))
    with hB
  have hx0 : ∀ j, xt (Fin.elim0 : Fin 0 → Ordinal.{0}) j = 0 := fun j => xt_out _ (Nat.zero_le j)
  have hBm : ∀ μ ν, μ ≤ ν → ∀ i, B μ i ⊆ B ν i := by
    intro μ ν hμ i
    rcases i with _ | _ | i
    · exact Set.inter_subset_inter subset_rfl (Set.Iio_subset_Iio hμ)
    · exact Set.Iio_subset_Iio hμ
    · exact subset_rfl
  have hBin : ∀ c, Function.update (B c) 1 (Set.Iio (c + 1)) =
      reg (TT Φ ∩ Set.Iio c) (c + 1) (xt (Fin.elim0 : Fin 0 → _)) := by
    intro c; funext i
    rcases i with _ | _ | i
    · rw [Function.update_of_ne (by omega)]; rfl
    · simp [reg]
    · rw [Function.update_of_ne (by omega)]; rfl
  have hstep : ∀ c < c0, Go (mainR Φ ψ) k N 0 (B c) (Dp + (DP + (D1 c0 + D1 c0))) (0, B c)
      (0, B (c + 1)) := by
    intro c hc
    have g1 := (Hp _ k N hO 0 _ _ 0 hA1 le_rfl (Nat.zero_le _) (Nat.zero_le _)
      (TT Φ ∩ Set.Iio c) c hc.le Fin.elim0 (fun i => i.elim0)).2 (by
        rw [fsat_cut _ _ _ _ (fun i => i.elim0)]; exact hmin c hc)
    have g2 := HP _ k N hO _ _ _ 0 hA3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (TT Φ ∩ Set.Iio c) c hc.le Fin.elim0 (fun i => i.elim0)
    rw [fsat_cut _ _ _ _ (fun i => i.elim0), ← mem_TT] at g2
    refine Go.trans g1 ?_
    by_cases hcT : c ∈ TT Φ
    · refine Go.trans (g2.1 hcT) ?_
      refine Go.trans (y := (flen ψ + flen Φ + 1, Function.update (B c) 0 (B c 0 ∪ {c})))
        (Go.wr hO i1 (Nat.zero_le _) (Nat.zero_le _) (x := c) rfl (fun _ => subset_rfl)
          (hbD _ hc.le)) ?_
      have g3 := Go.inc (W := B c) (D := D1 c0) (lo := 0) hO i2 (Nat.zero_le _) (Nat.zero_le _)
        (A := Function.update (B c) 0 (B c 0 ∪ {c})) (x := c)
        (by rw [Function.update_of_ne (by omega)]; rfl) (fun i => by
          by_cases hi : i = 0
          · subst hi; rw [Function.update_self]; exact Set.subset_union_left
          · rw [Function.update_of_ne hi]) (hbD _ hc.le)
      have e : Function.update (Function.update (B c) 0 (B c 0 ∪ {c})) 1 (Set.Iio (c + 1)) =
          B (c + 1) := by
        funext i
        rcases i with _ | _ | i
        · rw [Function.update_of_ne (by omega), Function.update_self]
          ext ξ
          change (ξ ∈ TT Φ ∧ ξ < c) ∨ ξ = c ↔ ξ ∈ TT Φ ∧ ξ < c + 1
          rw [Order.lt_add_one_iff, le_iff_lt_or_eq]
          constructor
          · rintro (h | rfl)
            · exact ⟨h.1, Or.inl h.2⟩
            · exact ⟨hcT, Or.inr rfl⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h2
        · simp [hB, reg]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; rfl
      rw [e] at g3
      exact g3
    · refine Go.trans (g2.2 hcT) ?_
      have g3 := Go.inc (W := B c) (D := D1 c0) (lo := 0) hO i2 (Nat.zero_le _) (Nat.zero_le _)
        (A := B c) (x := c) rfl (fun i => subset_rfl) (hbD _ hc.le)
      have e : Function.update (B c) 1 (Set.Iio (c + 1)) = B (c + 1) := by
        rw [hBin]
        have : TT Φ ∩ Set.Iio c = TT Φ ∩ Set.Iio (c + 1) := by
          ext ξ
          change ξ ∈ TT Φ ∧ ξ < c ↔ ξ ∈ TT Φ ∧ ξ < c + 1
          rw [Order.lt_add_one_iff, le_iff_lt_or_eq]
          constructor
          · exact fun h => ⟨h.1, Or.inl h.2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd (h2 ▸ h1) hcT
        rw [this]
      rw [e] at g3
      exact g3.mono le_rfl (fun _ => subset_rfl) le_self_add
  have hB0 : (fun _ => ∅ : Tp) = B 0 := by
    funext i
    rcases i with _ | _ | i
    · simp [hB, reg]
    · simp [hB, reg]
    · simp [hB, reg, hx0]
  have hin := en_init (mainR Φ ψ) k N
  rw [hB0] at hin
  obtain ⟨t1, _, h2, h3, _⟩ := loop_reach (B := B) (L := 0) (N0 := c0) hstep (by
    intro l _ hl i ξ
    rcases i with _ | _ | i
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨ξ + 1, lim_succ hl h2, h1, lt_add_one ξ⟩
      · rintro ⟨μ, h1, h2, h3⟩; exact ⟨h2, lt_trans h3 h1⟩
    · constructor
      · intro h2; exact ⟨ξ + 1, lim_succ hl h2, lt_add_one ξ⟩
      · rintro ⟨μ, h1, h3⟩; exact lt_trans h3 h1
    · constructor
      · intro h; exact ⟨0, lim_pos hl, h⟩
      · rintro ⟨_, _, h⟩; exact h) (fun μ ν hμ _ => hBm μ ν hμ) hin
  have g1 := (Hp _ k N hO 0 _ _ 0 hA1 le_rfl (Nat.zero_le _) (Nat.zero_le _)
      (TT Φ ∩ Set.Iio c0) c0 le_rfl Fin.elim0 (fun i => i.elim0)).1 (by
        rw [fsat_cut _ _ _ _ (fun i => i.elim0)]; exact h)
  obtain ⟨t2, _, h5, h6, _⟩ := g1 t1 h3
  have hN : flen ψ + flen Φ + 2 ≤ N := by have := hO.1; rwa [mainR_len] at this
  have h7 := en_rew0 (R := mainR Φ ψ) hN h6
  rw [← config_succ] at h7
  have hc0 : c0 ≤ t2 := by
    by_contra hlt
    have := (h6.2.2.2 1 hk t2).2 (not_le.1 hlt)
    exact lt_irrefl _ (tape_lt _ _ _ this)
  refine ⟨t2 + 1, ⟨mk (mainR Φ ψ) k N, ?_, ?_⟩, hc0.trans le_self_add, fun γ hγ h1 h2' => ?_⟩
  · rw [h7.1]; change _ < 2 * N + 3; omega
  · have hc : ((mk (mainR Φ ψ) k N).config (t2 + 1)).state < (mk (mainR Φ ψ) k N).numStates := by
      rw [h7.1]; change _ < 2 * N + 3; omega
    rw [config_succ, step_state hc, h7.1]
    have e1 : ¬ (2 * (flen ψ + flen Φ + 2) + 2) % 2 = 1 := by omega
    have e2 : (2 * (flen ψ + flen Φ + 2) + 2 - 2) / 2 = flen ψ + flen Φ + 2 := by omega
    have e3 : (mainR Φ ψ)[flen ψ + flen Φ + 2]? = none := by
      rw [List.getElem?_eq_none_iff, mainR_len]
    simp only [e1, e2, e3, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false]
    exact le_rfl
  · have s1 : Sm c0 (1 + (Dp + (DP + (D1 c0 + D1 c0))) * c0 + Dp) :=
      (Sm.one.add ((hDp.add (hDP.add (sm_D1.add sm_D1))).mul Sm.self)).add hDp
    refine lim_succ hγ.1 (lt_of_le_of_lt (h5.trans ?_) (s1 γ hγ h1 h2'))
    gcongr

end OMA.P323970

namespace OMA.P323970

/-! ### levels -/

noncomputable def kk (ν : Ordinal.{0}) : Ordinal.{0} := Ordinal.omega0 ^ (Ordinal.omega0 ^ ν)

theorem kk_normal : IsNormal kk :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)

theorem kk_lt {μ ν : Ordinal.{0}} : kk μ < kk ν ↔ μ < ν := kk_normal.strictMono.lt_iff_lt
theorem kk_le {μ ν : Ordinal.{0}} : kk μ ≤ kk ν ↔ μ ≤ ν := kk_normal.strictMono.le_iff_le
theorem kk_zero : kk 0 = Ordinal.omega0 := by simp [kk]
theorem om_le_kk (ν : Ordinal.{0}) : Ordinal.omega0 ≤ kk ν := by
  rw [← kk_zero]; exact kk_le.2 bot_le

theorem kk_mul {ν x y : Ordinal.{0}} (hx : x < kk ν) (hy : y < kk ν) : x * y < kk ν :=
  Ordinal.isPrincipal_mul_iff_le_two_or_omega0_opow_opow.2 (Or.inr ⟨ν, rfl⟩) hx hy

theorem kk_lim (ν : Ordinal.{0}) : IsSuccLimit (kk ν) :=
  Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'

theorem kk_succ {ν x : Ordinal.{0}} (hx : x < kk ν) : x + 1 < kk ν := lim_succ (kk_lim ν) hx

theorem kk_nat (ν : Ordinal.{0}) (n : ℕ) : (n : Ordinal.{0}) < kk ν :=
  lt_of_lt_of_le (Ordinal.nat_lt_omega0 n) (om_le_kk ν)

theorem kk_pos (ν : Ordinal.{0}) : 0 < kk ν := lim_pos (kk_lim ν)

theorem kk_add {ν x y : Ordinal.{0}} (hx : x < kk ν) (hy : y < kk ν) : x + y < kk ν := by
  have h2 : (2 : Ordinal.{0}) < kk ν := by exact_mod_cast kk_nat ν 2
  have h : x + y ≤ max x y * 2 := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, mul_add, mul_one]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact lt_of_le_of_lt h (kk_mul (max_lt hx hy) h2)

theorem kk_char {k : Ordinal.{0}} : (∃ ν, k = kk ν) ↔
    IsSuccLimit k ∧ ∀ x < k, ∀ y < k, x * y < k := by
  constructor
  · rintro ⟨ν, rfl⟩
    exact ⟨kk_lim ν, fun x hx y hy => kk_mul hx hy⟩
  · rintro ⟨h1, h2⟩
    have h3 : Ordinal.IsPrincipal (· * ·) k := fun a b ha hb => h2 a ha b hb
    rcases Ordinal.isPrincipal_mul_iff_le_two_or_omega0_opow_opow.1 h3 with h | ⟨a, h⟩
    · have h4 : (0 : Ordinal.{0}) + 1 < k := lim_succ h1 (lim_pos h1)
      have h5 := lim_succ h1 h4
      rw [zero_add, one_add_one_eq_two] at h5
      exact absurd h (not_le.2 h5)
    · exact ⟨a, h.symm⟩

theorem lev_exists {x : Ordinal.{0}} (hx : Ordinal.omega0 ≤ x) : ∃ ν, kk ν ≤ x ∧ x < kk (ν + 1) := by
  have hne : {μ | x < kk μ}.Nonempty :=
    ⟨x + 1, lt_of_lt_of_le (lt_add_one x) kk_normal.strictMono.le_apply⟩
  have h1 : x < kk (sInf {μ | x < kk μ}) := csInf_mem hne
  have h2 : ∀ μ < sInf {μ | x < kk μ}, kk μ ≤ x := fun μ hμ =>
    not_lt.1 fun h => absurd (csInf_le' (s := {μ | x < kk μ}) h) (not_le.2 hμ)
  rcases ord_cases (sInf {μ | x < kk μ}) with h | ⟨ν, h⟩ | h
  · rw [h, kk_zero] at h1
    exact absurd hx (not_le.2 h1)
  · refine ⟨ν, h2 ν ?_, ?_⟩
    · rw [h]; exact lt_add_one ν
    · rwa [h] at h1
  · obtain ⟨μ, h3, h4⟩ := (kk_normal.lt_iff_exists_lt h).1 h1
    exact absurd (h2 μ h3) (not_le.2 h4)

theorem kk_sq {ν x : Ordinal.{0}} (h1 : kk ν ≤ x) (h2 : x < kk ν * kk ν) : x < kk (ν + 1) :=
  h2.trans (kk_mul (kk_lt.2 (lt_add_one ν)) (kk_lt.2 (lt_add_one ν)))

/-! ### pairs -/

noncomputable def pr (x y : Ordinal.{0}) : Ordinal.{0} :=
  (max x y + 1) * ((max x y + 1) * (max x y + 1) + x) + y

theorem le_mul_self1 {a b : Ordinal.{0}} (h : 0 < b) : a ≤ a * b := by
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * b := by gcongr; exact Order.one_le_iff_pos.2 h

theorem mx_pos (x : Ordinal.{0}) : 0 < x + 1 := lt_of_le_of_lt bot_le (lt_add_one x)

theorem mx_le_pr (x y : Ordinal.{0}) : max x y + 1 ≤ pr x y := by
  unfold pr
  refine le_trans (le_mul_self1 ?_) le_self_add
  exact lt_of_lt_of_le (mul_pos (mx_pos _) (mx_pos _)) le_self_add

theorem lt_pr_left (x y : Ordinal.{0}) : x < pr x y :=
  lt_of_lt_of_le (Order.lt_add_one_iff.2 (le_max_left x y)) (mx_le_pr x y)

theorem lt_pr_right (x y : Ordinal.{0}) : y < pr x y :=
  lt_of_lt_of_le (Order.lt_add_one_iff.2 (le_max_right x y)) (mx_le_pr x y)

theorem pr_pos (x y : Ordinal.{0}) : 0 < pr x y := lt_of_le_of_lt bot_le (lt_pr_left x y)

theorem pr_lt_of_max {x y x' y' : Ordinal.{0}} (h : max x y < max x' y') : pr x y < pr x' y' := by
  have h1 : max x y + 1 ≤ max x' y' := Order.add_one_le_of_lt h
  have hx : x < max x y + 1 := Order.lt_add_one_iff.2 (le_max_left x y)
  have hy : y < max x y + 1 := Order.lt_add_one_iff.2 (le_max_right x y)
  unfold pr
  calc (max x y + 1) * ((max x y + 1) * (max x y + 1) + x) + y
      < (max x y + 1) * ((max x y + 1) * (max x y + 1) + x) + (max x y + 1) := by gcongr
    _ = (max x y + 1) * ((max x y + 1) * (max x y + 1) + x + 1) := (mul_add_one _ _).symm
    _ ≤ (max x y + 1) * ((max x y + 1) * (max x y + 1) + (max x y + 1)) := by
        rw [add_assoc ((max x y + 1) * (max x y + 1)) x 1]; gcongr; exact le_max_left _ _
    _ = (max x y + 1) * ((max x y + 1) * (max x y + 1 + 1)) := by rw [← mul_add_one]
    _ ≤ (max x' y' + 1) * ((max x' y' + 1) * (max x' y' + 1)) := by
        gcongr
    _ ≤ (max x' y' + 1) * ((max x' y' + 1) * (max x' y' + 1) + x') + y' := by
        refine le_trans ?_ le_self_add
        gcongr; exact le_self_add

theorem pr_inj {x y x' y' : Ordinal.{0}} : pr x y = pr x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hm : max x y = max x' y' := by
      rcases lt_trichotomy (max x y) (max x' y') with h1 | h1 | h1
      · exact absurd h (pr_lt_of_max h1).ne
      · exact h1
      · exact absurd h (pr_lt_of_max h1).ne'
    have hy : y < max x' y' + 1 := by rw [← hm]; exact Order.lt_add_one_iff.2 (le_max_right x y)
    have hy' : y' < max x' y' + 1 := Order.lt_add_one_iff.2 (le_max_right x' y')
    unfold pr at h
    rw [hm] at h
    have h1 := congrArg (· / (max x' y' + 1)) h
    have h2 := congrArg (· % (max x' y' + 1)) h
    simp only [dm_div hy, dm_div hy', dm_mod hy, dm_mod hy'] at h1 h2
    exact ⟨(add_right_inj _).1 h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pr_kk {ν x y : Ordinal.{0}} (hx : x < kk ν) (hy : y < kk ν) : pr x y < kk ν := by
  have hM : max x y + 1 < kk ν := kk_succ (max_lt hx hy)
  exact kk_add (kk_mul hM (kk_add (kk_mul hM hM) hx)) hy

theorem pr_lt_pr {x y x' y' : Ordinal.{0}} (h1 : x < x') (h2 : y < y') : pr x y < pr x' y' :=
  pr_lt_of_max (max_lt_max h1 h2)

open Classical in
noncomputable def hd (v : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ x y, v = pr x y then h.choose else 0

open Classical in
noncomputable def tl (v : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ x y, v = pr x y then h.choose_spec.choose else 0

theorem hd_tl {v : Ordinal.{0}} (h : ∃ x y, v = pr x y) : v = pr (hd v) (tl v) := by
  unfold hd tl
  rw [dif_pos h, dif_pos h]
  exact h.choose_spec.choose_spec

theorem hd_pr (x y : Ordinal.{0}) : hd (pr x y) = x :=
  (pr_inj.1 (hd_tl ⟨x, y, rfl⟩)).1.symm

theorem tl_pr (x y : Ordinal.{0}) : tl (pr x y) = y :=
  (pr_inj.1 (hd_tl ⟨x, y, rfl⟩)).2.symm

theorem hd_np {v : Ordinal.{0}} (h : ¬ ∃ x y, v = pr x y) : hd v = 0 := by
  unfold hd; rw [dif_neg h]

theorem tl_np {v : Ordinal.{0}} (h : ¬ ∃ x y, v = pr x y) : tl v = 0 := by
  unfold tl; rw [dif_neg h]

theorem hd_le (v : Ordinal.{0}) : hd v ≤ v := by
  by_cases h : ∃ x y, v = pr x y
  · obtain ⟨x, y, rfl⟩ := h
    rw [hd_pr]; exact (lt_pr_left x y).le
  · rw [hd_np h]; exact bot_le

theorem tl_le (v : Ordinal.{0}) : tl v ≤ v := by
  by_cases h : ∃ x y, v = pr x y
  · obtain ⟨x, y, rfl⟩ := h
    rw [tl_pr]; exact (lt_pr_right x y).le
  · rw [tl_np h]; exact bot_le

theorem lt_of_hd {v a : Ordinal.{0}} {b : Ordinal.{0}} (h1 : a < hd v) (h2 : b < hd (tl v)) :
    pr a (pr b 0) < v := by
  have e1 : ∃ x y, v = pr x y := by
    by_contra h; rw [hd_np h] at h1; exact not_lt_bot h1
  have e2 : ∃ x y, tl v = pr x y := by
    by_contra h; rw [hd_np h] at h2; exact not_lt_bot h2
  rw [hd_tl e1]
  refine pr_lt_pr h1 ?_
  rw [hd_tl e2]
  refine pr_lt_of_max ?_
  rw [max_eq_left (show (0 : Ordinal.{0}) ≤ b from bot_le)]
  exact lt_of_lt_of_le h2 (le_max_left _ _)

/-- the i-th entry of a stack -/
noncomputable def nth (v : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => hd v
  | i + 1 => nth (tl v) i

theorem nth_le (i : ℕ) : ∀ v, nth v i ≤ v := by
  induction i with
  | zero => exact hd_le
  | succ i ih => exact fun v => (ih (tl v)).trans (tl_le v)

theorem stack_exists (ν : Ordinal.{0}) (n : ℕ) : ∀ p : Fin n → Ordinal.{0}, (∀ i, p i < kk ν) →
    ∃ v < kk ν, ∀ i : Fin n, nth v i = p i := by
  induction n with
  | zero => exact fun _ _ => ⟨0, kk_pos ν, fun i => i.elim0⟩
  | succ n ih =>
    intro p hp
    obtain ⟨v, hv, h⟩ := ih (fun i => p i.succ) (fun i => hp _)
    refine ⟨pr (p 0) v, pr_kk (hp 0) hv, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hd_pr _ _
    · change nth (tl (pr (p 0) v)) i = _
      rw [tl_pr]; exact h i

end OMA.P323970

namespace OMA.P323970

/-- relations definable by one formula, uniformly in the table T and the bound c -/
def BD {ι : Type} (R : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop) : Prop :=
  ∀ (d : ℕ) (g : ι → Fin d), ∃ φ : FO d, ∀ (T : Set Ordinal.{0}) (c : Ordinal.{0})
    (v : Fin d → Ordinal.{0}), (∀ i, v (g i) < c) → (FSat T c φ v ↔ R T c (fun i => v (g i)))

/-- u is below k and s is the address of (k, n, u) -/
def AD (s k n u : Ordinal.{0}) : Prop := u < k ∧ s = k * (n + 1) + u

def Tc (T : Set Ordinal.{0}) (c k n u : Ordinal.{0}) : Prop :=
  u < k ∧ k * (n + 1) + u + 1 < c ∧ k * (n + 1) + u + 1 ∈ T

def IsLev (κ x : Ordinal.{0}) : Prop := ∃ ν, κ = kk ν ∧ kk ν ≤ x ∧ x < kk (ν + 1)

def Memb (T : Set Ordinal.{0}) (c a x : Ordinal.{0}) : Prop :=
  ∃ κ < c, IsLev κ x ∧ ∃ m < κ, ∃ w < κ, AD x κ m w ∧ a < κ ∧ Tc T c κ m (pr a w)

namespace BD
variable {ι : Type}

theorem congr {R S : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R)
    (e : ∀ T c v, (∀ i, v i < c) → (S T c v ↔ R T c v)) : BD S := by
  intro d g
  obtain ⟨φ, hφ⟩ := h d g
  exact ⟨φ, fun T c v hv => (hφ T c v hv).trans (e T c _ hv).symm⟩

theorem lt (i j : ι) : BD (fun _ _ v => v i < v j) :=
  fun _ g => ⟨.lt (g i) (g j), fun _ _ _ _ => Iff.rfl⟩

theorem tab (i : ι) : BD (fun T _ v => v i ∈ T) :=
  fun _ g => ⟨.tab (g i), fun _ _ _ _ => Iff.rfl⟩

theorem dm (z θ x y : ι) : BD (fun _ _ v => v y < v θ ∧ v z = v θ * v x + v y) :=
  fun _ g => ⟨.dm (g z) (g θ) (g x) (g y), fun _ _ _ _ => Iff.rfl⟩

theorem not {R : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R) :
    BD (fun T c v => ¬ R T c v) := by
  intro d g
  obtain ⟨φ, hφ⟩ := h d g
  exact ⟨.neg φ, fun T c v hv => not_congr (hφ T c v hv)⟩

theorem and {R S : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R)
    (h' : BD S) : BD (fun T c v => R T c v ∧ S T c v) := by
  intro d g
  obtain ⟨φ, hφ⟩ := h d g
  obtain ⟨ψ, hψ⟩ := h' d g
  exact ⟨.and φ ψ, fun T c v hv => and_congr (hφ T c v hv) (hψ T c v hv)⟩

theorem or {R S : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R)
    (h' : BD S) : BD (fun T c v => R T c v ∨ S T c v) :=
  (h.not.and h'.not).not.congr fun T c v _ => by tauto

theorem imp {R S : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R)
    (h' : BD S) : BD (fun T c v => R T c v → S T c v) :=
  (h.and h'.not).not.congr fun T c v _ => by tauto

theorem iff {R S : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop} (h : BD R)
    (h' : BD S) : BD (fun T c v => (R T c v ↔ S T c v)) :=
  ((h.imp h').and (h'.imp h)).congr fun T c v _ => by tauto

theorem ex {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (h : BD (fun T c (w : Option ι → Ordinal.{0}) => R T c (w none) (fun i => w (some i)))) :
    BD (fun T c v => ∃ y < c, R T c y v) := by
  intro d g
  obtain ⟨φ, hφ⟩ := h (d + 1) (fun o => o.elim (Fin.last d) (fun i => (g i).castSucc))
  refine ⟨.ex φ, fun T c v hv => exists_congr fun y => and_congr_right fun hy => ?_⟩
  rw [hφ T c _ ?_]
  · simp only [Option.elim_none, Option.elim_some, Fin.snoc_last, Fin.snoc_castSucc]
  · intro o
    rcases o with _ | i
    · simpa using hy
    · simpa using hv i

theorem all {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (h : BD (fun T c (w : Option ι → Ordinal.{0}) => R T c (w none) (fun i => w (some i)))) :
    BD (fun T c v => ∀ y < c, R T c y v) :=
  (BD.ex (R := fun T c y v => ¬ R T c y v) h.not).not.congr fun T c v _ => by push Not; rfl

theorem bex (j : ι) {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (h : BD (fun T c (w : Option ι → Ordinal.{0}) => R T c (w none) (fun i => w (some i)))) :
    BD (fun T c v => ∃ y < v j, R T c y v) :=
  (BD.ex (R := fun T c y v => y < v j ∧ R T c y v) ((BD.lt none (some j)).and h)).congr
    fun _ _ v hv => ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1.trans (hv j), h1, h2⟩, fun ⟨y, _, h1, h2⟩ => ⟨y, h1, h2⟩⟩

theorem ball (j : ι) {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (h : BD (fun T c (w : Option ι → Ordinal.{0}) => R T c (w none) (fun i => w (some i)))) :
    BD (fun T c v => ∀ y < v j, R T c y v) :=
  (BD.bex j (R := fun T c y v => ¬ R T c y v) h.not).not.congr fun T c v _ => by push Not; rfl

theorem const (p : Prop) : BD (fun _ _ (_ : ι → Ordinal.{0}) => p) := by
  have h : BD (fun _ _ (_ : ι → Ordinal.{0}) => True) :=
    (BD.all (R := fun _ _ y _ => ¬ y < y) (BD.lt none none).not).congr fun T c v _ => by simp
  by_cases hp : p
  · exact h.congr fun _ _ _ _ => by simp [hp]
  · exact h.not.congr fun _ _ _ _ => by simp [hp]

theorem eq (i j : ι) : BD (fun _ _ v => v i = v j) :=
  ((BD.lt i j).not.and (BD.lt j i).not).congr fun T c v _ => by
    rw [not_lt, not_lt]; exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

theorem zero (i : ι) : BD (fun _ _ v => v i = 0) :=
  (BD.ball i (R := fun _ _ _ _ => False) (BD.const _)).congr fun T c v _ => by
    constructor
    · intro h y hy; rw [h] at hy; exact not_lt_bot hy
    · intro h
      by_contra h0
      exact h 0 (lt_of_le_of_ne bot_le (Ne.symm h0))

theorem suc (i j : ι) : BD (fun _ _ v => v i = v j + 1) :=
  ((BD.lt j i).and (BD.ball i (R := fun _ _ y v => ¬ v j < y) (BD.lt _ _).not)).congr
    fun T c v _ => by
      constructor
      · intro h
        rw [h]
        exact ⟨lt_add_one _, fun y hy => not_lt.2 (Order.lt_add_one_iff.1 hy)⟩
      · rintro ⟨h1, h2⟩
        refine le_antisymm (not_lt.1 fun h => ?_) (Order.add_one_le_of_lt h1)
        exact h2 _ h (lt_add_one _)

theorem nat (n : ℕ) : ∀ {ι : Type} (i : ι), BD (fun _ _ v => v i = (n : Ordinal.{0})) := by
  induction n with
  | zero => intro ι i; exact (BD.zero i).congr fun _ _ _ _ => by simp
  | succ n ih =>
    intro ι i
    refine (BD.bex i (R := fun _ _ y v => v i = y + 1 ∧ y = (n : Ordinal.{0}))
      ((BD.suc _ _).and (ih _))).congr fun T c v _ => ?_
    constructor
    · intro h
      refine ⟨n, ?_, ?_, rfl⟩
      · rw [h]; push_cast; exact lt_add_one _
      · rw [h]; push_cast; rfl
    · rintro ⟨y, _, h1, rfl⟩
      rw [h1]; push_cast; rfl

theorem sub {f : (ι → Ordinal.{0}) → Ordinal.{0}}
    {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (hf : BD (fun _ _ (w : Option ι → Ordinal.{0}) => w none = f (fun i => w (some i))))
    (hR : BD (fun T c (w : Option ι → Ordinal.{0}) => R T c (w none) (fun i => w (some i))))
    (hb : ∀ T c v, (∀ i, v i < c) → R T c (f v) v → f v < c) :
    BD (fun T c v => R T c (f v) v) :=
  (BD.ex (R := fun T c y v => y = f v ∧ R T c y v) (hf.and hR)).congr fun T c v hv =>
    ⟨fun h => ⟨f v, hb T c v hv h, rfl, h⟩, fun ⟨y, _, h1, h2⟩ => h1 ▸ h2⟩

theorem mulr (z x y : ι) : BD (fun _ _ v => v z = v x * v y) := by
  refine (((BD.zero x).and (BD.zero z)).or (BD.ex (R := fun _ _ o v => o = 0 ∧
    (o < v x ∧ v z = v x * v y + o)) ((BD.zero _).and (BD.dm (some z) (some x) (some y) none)))).congr
    fun T c v hv => ?_
  constructor
  · intro h
    by_cases h0 : v x = 0
    · left; exact ⟨h0, by rw [h, h0, zero_mul]⟩
    · right
      have h1 : 0 < v x := lt_of_le_of_ne bot_le (Ne.symm h0)
      exact ⟨0, h1.trans (hv x), rfl, h1, by rw [h, add_zero]⟩
  · rintro (⟨h1, h2⟩ | ⟨o, _, rfl, _, h⟩)
    · rw [h1, h2, zero_mul]
    · rw [h, add_zero]

theorem mxr (m x y : ι) : BD (fun _ _ v => v m = max (v x) (v y) + 1) := by
  refine ((BD.lt x m).and ((BD.lt y m).and (BD.ball m (R := fun _ _ u v => ¬ (v x < u ∧ v y < u))
    ((BD.lt _ _).and (BD.lt _ _)).not))).congr fun T c v _ => ?_
  constructor
  · intro h
    rw [h]
    refine ⟨Order.lt_add_one_iff.2 (le_max_left _ _), Order.lt_add_one_iff.2 (le_max_right _ _),
      fun u hu h' => ?_⟩
    exact absurd (Order.lt_add_one_iff.1 hu) (not_le.2 (max_lt h'.1 h'.2))
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm (not_lt.1 fun h => h3 _ h ⟨?_, ?_⟩) (Order.add_one_le_of_lt (max_lt h1 h2))
    · exact Order.lt_add_one_iff.2 (le_max_left _ _)
    · exact Order.lt_add_one_iff.2 (le_max_right _ _)

theorem prr (p x y : ι) : BD (fun _ _ v => v p = pr (v x) (v y)) := by
  refine (BD.ex (R := fun _ _ m v => m = max (v x) (v y) + 1 ∧ ∃ w < _, (v x < m ∧ w = m * m + v x) ∧
    (v y < m ∧ v p = m * w + v y)) ((BD.mxr _ _ _).and (BD.ex (R := fun _ _ w u =>
      (u (some x) < u none ∧ w = u none * u none + u (some x)) ∧
      (u (some y) < u none ∧ u (some p) = u none * w + u (some y)))
      ((BD.dm none (some none) (some none) (some (some x))).and
        (BD.dm (some (some p)) (some none) none (some (some y))))))).congr fun T c v hv => ?_
  constructor
  · intro h
    have h1 := mx_le_pr (v x) (v y)
    refine ⟨max (v x) (v y) + 1, ?_, rfl, (max (v x) (v y) + 1) * (max (v x) (v y) + 1) + v x, ?_,
      ⟨Order.lt_add_one_iff.2 (le_max_left _ _), rfl⟩, Order.lt_add_one_iff.2 (le_max_right _ _), h⟩
    · rw [← h] at h1; exact lt_of_le_of_lt h1 (hv p)
    · refine lt_of_le_of_lt ?_ (hv p)
      rw [h]; unfold pr
      refine le_trans ?_ le_self_add
      calc _ = 1 * ((max (v x) (v y) + 1) * (max (v x) (v y) + 1) + v x) := (one_mul _).symm
        _ ≤ _ := by gcongr; exact le_add_self
  · rintro ⟨m, _, rfl, w, _, ⟨_, rfl⟩, _, h⟩
    exact h

theorem hdr (h u : ι) : BD (fun _ _ v => v h = hd (v u)) := by
  refine ((BD.ex (R := fun _ _ y v => v u = pr (v h) y) (BD.prr _ _ _)).or ((BD.zero h).and
    (BD.ex (R := fun _ c x v => ∃ y < c, v u = pr x y) (BD.ex (R := fun _ _ y w =>
      w (some u) = pr (w none) y) (BD.prr _ _ _))).not)).congr fun T c v hv => ?_
  constructor
  · intro e
    by_cases hp : ∃ x y, v u = pr x y
    · left
      refine ⟨tl (v u), lt_of_le_of_lt (tl_le _) (hv u), ?_⟩
      rw [e]; exact hd_tl hp
    · right
      exact ⟨by rw [e, hd_np hp], fun ⟨x, _, y, _, h⟩ => hp ⟨x, y, h⟩⟩
  · rintro (⟨y, _, e⟩ | ⟨e, hn⟩)
    · rw [e, hd_pr]
    · rw [e, hd_np]
      rintro ⟨x, y, hp⟩
      exact hn ⟨x, (by have := lt_pr_left x y; rw [← hp] at this; exact this.trans (hv u)), y,
        (by have := lt_pr_right x y; rw [← hp] at this; exact this.trans (hv u)), hp⟩

theorem tlr (h u : ι) : BD (fun _ _ v => v h = tl (v u)) := by
  refine ((BD.ex (R := fun _ _ x v => v u = pr x (v h)) (BD.prr _ _ _)).or ((BD.zero h).and
    (BD.ex (R := fun _ c x v => ∃ y < c, v u = pr x y) (BD.ex (R := fun _ _ y w =>
      w (some u) = pr (w none) y) (BD.prr _ _ _))).not)).congr fun T c v hv => ?_
  constructor
  · intro e
    by_cases hp : ∃ x y, v u = pr x y
    · left
      refine ⟨hd (v u), lt_of_le_of_lt (hd_le _) (hv u), ?_⟩
      rw [e]; exact hd_tl hp
    · right
      exact ⟨by rw [e, tl_np hp], fun ⟨x, _, y, _, h⟩ => hp ⟨x, y, h⟩⟩
  · rintro (⟨y, _, e⟩ | ⟨e, hn⟩)
    · rw [e, tl_pr]
    · rw [e, tl_np]
      rintro ⟨x, y, hp⟩
      exact hn ⟨x, (by have := lt_pr_left x y; rw [← hp] at this; exact this.trans (hv u)), y,
        (by have := lt_pr_right x y; rw [← hp] at this; exact this.trans (hv u)), hp⟩

theorem lvl (k : ι) : BD (fun _ _ v => ∃ ν, v k = kk ν) := by
  refine ((BD.zero k).not.and ((BD.ball k (R := fun _ _ x v => ∃ y < v k, x < y)
    (BD.bex _ (R := fun _ _ y w => w none < y) (BD.lt _ _))).and (BD.ball k
    (R := fun _ _ x v => ∀ y < v k, ∃ z < v k, z = x * y) (BD.ball _
      (R := fun _ _ y w => ∃ z < w (some k), z = w none * y) (BD.bex _
        (R := fun _ _ z w => z = w (some none) * w none) (BD.mulr _ _ _)))))).congr
    fun T c v _ => ?_
  rw [kk_char]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(lim_pos h1).ne', fun x hx => ⟨x + 1, lim_succ h1 hx, lt_add_one x⟩,
      fun x hx y hy => ⟨_, h2 x hx y hy, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun x hx y hy => by obtain ⟨z, h4, rfl⟩ := h3 x hx y hy; exact h4⟩
    rcases ord_cases (v k) with h | ⟨a, h⟩ | h
    · exact absurd h h1
    · obtain ⟨y, h4, h5⟩ := h2 a (by rw [h]; exact lt_add_one a)
      rw [h] at h4
      exact absurd (Order.lt_add_one_iff.1 h4) (not_le.2 h5)
    · exact h

theorem islev (k x : ι) : BD (fun _ _ v => IsLev (v k) (v x)) := by
  refine ((BD.lvl k).and ((BD.lt x k).not.and (BD.ex (R := fun _ _ j v => (∃ ν, j = kk ν) ∧
    ¬ v x < j ∧ v k < j) ((BD.lvl _).and ((BD.lt _ _).not.and (BD.lt _ _)))).not)).congr
    fun T c v hv => ?_
  constructor
  · rintro ⟨ν, h1, h2, h3⟩
    refine ⟨⟨ν, h1⟩, by rw [h1]; exact not_lt.2 h2, ?_⟩
    rintro ⟨j, _, ⟨μ, rfl⟩, h4, h5⟩
    rw [h1, kk_lt] at h5
    have := lt_of_le_of_lt (not_lt.1 h4) h3
    rw [kk_lt] at this
    exact absurd (Order.lt_add_one_iff.1 this) (not_le.2 h5)
  · rintro ⟨⟨ν, h1⟩, h2, h3⟩
    refine ⟨ν, h1, by rw [← h1]; exact not_lt.1 h2, ?_⟩
    by_contra h4
    exact h3 ⟨kk (ν + 1), lt_of_le_of_lt (not_lt.1 h4) (hv x), ⟨_, rfl⟩, h4, by
      rw [h1, kk_lt]; exact lt_add_one ν⟩

theorem addr (s k n u : ι) : BD (fun _ _ v => AD (v s) (v k) (v n) (v u)) := by
  refine (BD.ex (R := fun _ _ m v => m = v n + 1 ∧ (v u < v k ∧ v s = v k * m + v u))
    ((BD.suc _ _).and (BD.dm (some s) (some k) none (some u)))).congr fun T c v hv => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨v n + 1, lt_of_le_of_lt ?_ (hv s), rfl, h1, h2⟩
    rw [h2]
    refine le_trans ?_ le_self_add
    calc v n + 1 = 1 * (v n + 1) := (one_mul _).symm
      _ ≤ v k * (v n + 1) := by gcongr; exact Order.one_le_iff_pos.2 (lt_of_le_of_lt bot_le h1)
  · rintro ⟨m, _, rfl, h⟩
    exact h

theorem tc (k n u : ι) : BD (fun T c v => Tc T c (v k) (v n) (v u)) := by
  refine (BD.ex (R := fun T c s v => AD s (v k) (v n) (v u) ∧ ∃ r < c, r = s + 1 ∧ r ∈ T)
    ((BD.addr _ _ _ _).and (BD.ex (R := fun T _ r w => r = w none + 1 ∧ r ∈ T)
      ((BD.suc _ _).and (BD.tab _))))).congr fun T c v hv => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, (lt_add_one _).trans h2, ⟨h1, rfl⟩, _, h2, rfl, h3⟩
  · rintro ⟨s, _, ⟨h1, rfl⟩, r, h2, rfl, h3⟩
    exact ⟨h1, h2, h3⟩

theorem _root_.OMA.P323970.Tc.lt {T : Set Ordinal.{0}} {c k n u : Ordinal.{0}} (h : Tc T c k n u) :
    u < c :=
  lt_of_le_of_lt (le_add_self.trans le_self_add) h.2.1

theorem tcp (k n x y : ι) : BD (fun T c v => Tc T c (v k) (v n) (pr (v x) (v y))) :=
  BD.sub (f := fun v => pr (v x) (v y)) (R := fun T c u v => Tc T c (v k) (v n) u)
    (BD.prr _ _ _) (BD.tc _ _ _) (fun _ _ _ _ h => h.lt)

theorem tcpp (k x y : ι) : BD (fun T c v => Tc T c (v k) 0 (pr (v x) (pr (v y) 0))) := by
  refine (BD.ex (R := fun T c o v => o = 0 ∧ ∃ w < c, w = pr (v y) o ∧
    Tc T c (v k) o (pr (v x) w)) ((BD.zero _).and (BD.ex (R := fun T c w v =>
      w = pr (v (some y)) (v none) ∧ Tc T c (v (some k)) (v none) (pr (v (some x)) w))
      ((BD.prr _ _ _).and (BD.tcp _ _ _ _))))).congr fun T c v hv => ?_
  constructor
  · intro h
    exact ⟨0, lt_of_le_of_lt bot_le (hv k), rfl, _, (lt_pr_right _ _).trans h.lt, rfl, h⟩
  · rintro ⟨o, _, rfl, w, _, rfl, h⟩
    exact h

theorem memb (a x : ι) : BD (fun T c v => Memb T c (v a) (v x)) := by
  unfold Memb
  refine BD.ex (R := fun T c κ v => IsLev κ (v x) ∧ ∃ m < κ, ∃ w < κ, AD (v x) κ m w ∧ v a < κ ∧
    Tc T c κ m (pr (v a) w)) ((BD.islev _ _).and (BD.bex none (R := fun T c m v =>
      ∃ w < v none, AD (v (some x)) (v none) m w ∧ v (some a) < v none ∧
        Tc T c (v none) m (pr (v (some a)) w)) (BD.bex (some none) (R := fun T c w v =>
          AD (v (some (some x))) (v (some none)) (v none) w ∧ v (some (some a)) < v (some none) ∧
            Tc T c (v (some none)) (v none) (pr (v (some (some a))) w))
          ((BD.addr _ _ _ _).and ((BD.lt _ _).and (BD.tcp _ _ _ _))))))

end BD

end OMA.P323970

namespace OMA.P323970

def cn (n : ℕ) : Ordinal.{0} := (n : Ordinal.{0})

theorem cn_inj {m n : ℕ} : cn m = cn n ↔ m = n := Nat.cast_inj
theorem cn_lt_kk (n : ℕ) (ν : Ordinal.{0}) : cn n < kk ν := kk_nat ν n

theorem BD.cnr {ι : Type} (n : ℕ) (i : ι) : BD (fun _ _ v => v i = cn n) := BD.nat n i

def EqB (T : Set Ordinal.{0}) (c k x y : Ordinal.{0}) : Prop :=
  (∀ a < c, Memb T c a x → ∃ b < c, Memb T c b y ∧ Tc T c k 0 (pr a (pr b 0))) ∧
  (∀ b < c, Memb T c b y → ∃ a < c, Memb T c a x ∧ Tc T c k 0 (pr a (pr b 0)))

def Bd0 (T : Set Ordinal.{0}) (c k t p q m u x s y : Ordinal.{0}) : Prop :=
  (t = cn 1 ∧ ¬ (Tc T c k p u ∧ Tc T c k q u)) ∨
  (t = cn 2 ∧ ∃ z < k, Tc T c k m (pr z u)) ∨
  (t = cn 3 ∧ Tc T c k m (pr x s)) ∨
  (t = cn 4 ∧ ∃ b < c, Memb T c b y ∧ Tc T c k 0 (pr x (pr b 0))) ∨
  ((¬ t = cn 1 ∧ ¬ t = cn 2 ∧ ¬ t = cn 3 ∧ ¬ t = cn 4) ∧ EqB T c k x y)

theorem BD.eqb {ι : Type} (k x y : ι) : BD (fun T c v => EqB T c (v k) (v x) (v y)) := by
  unfold EqB
  refine BD.and (BD.all (R := fun T c a v => Memb T c a (v x) → ∃ b < c, Memb T c b (v y) ∧
      Tc T c (v k) 0 (pr a (pr b 0))) (BD.imp (BD.memb _ _)
      (BD.ex (R := fun T c b v => Memb T c b (v (some y)) ∧
        Tc T c (v (some k)) 0 (pr (v none) (pr b 0))) (BD.and (BD.memb _ _) (BD.tcpp _ _ _)))))
    (BD.all (R := fun T c b v => Memb T c b (v y) → ∃ a < c, Memb T c a (v x) ∧
      Tc T c (v k) 0 (pr a (pr b 0))) (BD.imp (BD.memb _ _)
      (BD.ex (R := fun T c a v => Memb T c a (v (some x)) ∧
        Tc T c (v (some k)) 0 (pr a (pr (v none) 0))) (BD.and (BD.memb _ _) (BD.tcpp _ _ _)))))

theorem BD.bd0 {ι : Type} (k t p q m u x s y : ι) :
    BD (fun T c v => Bd0 T c (v k) (v t) (v p) (v q) (v m) (v u) (v x) (v s) (v y)) := by
  unfold Bd0
  refine BD.or (BD.and (BD.cnr _ _) (BD.and (BD.tc _ _ _) (BD.tc _ _ _)).not)
    (BD.or (BD.and (BD.cnr _ _) (BD.bex _ (R := fun T c z v => Tc T c (v k) (v m) (pr z (v u)))
      (BD.tcp _ _ _ _)))
    (BD.or (BD.and (BD.cnr _ _) (BD.tcp _ _ _ _))
    (BD.or (BD.and (BD.cnr _ _) (BD.ex (R := fun T c b v => Memb T c b (v y) ∧
      Tc T c (v k) 0 (pr (v x) (pr b 0))) (BD.and (BD.memb _ _) (BD.tcpp _ _ _))))
    (BD.and (BD.and (BD.cnr _ _).not (BD.and (BD.cnr _ _).not (BD.and (BD.cnr _ _).not
      (BD.cnr _ _).not))) (BD.eqb _ _ _)))))

def BodyR (T : Set Ordinal.{0}) (c k n u : Ordinal.{0}) : Prop :=
  ∃ t < c, t = hd n ∧ ∃ m < c, m = tl n ∧ ∃ p < c, p = hd m ∧ ∃ q < c, q = tl m ∧
    ∃ x < c, x = hd u ∧ ∃ r < c, r = tl u ∧ ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
      Bd0 T c k t p q m u x s y

theorem ex_eq_iff {a c : Ordinal.{0}} {P : Ordinal.{0} → Prop} (h : a < c) :
    (∃ t < c, t = a ∧ P t) ↔ P a :=
  ⟨fun ⟨_, _, h1, h2⟩ => h1 ▸ h2, fun h1 => ⟨a, h, rfl, h1⟩⟩

theorem bodyR_iff {T : Set Ordinal.{0}} {c k n u : Ordinal.{0}} (hn : n < c) (hu : u < c) :
    BodyR T c k n u ↔ Bd0 T c k (hd n) (hd (tl n)) (tl (tl n)) (tl n) u (hd u) (tl (tl u))
      (hd (tl u)) := by
  have h1 := lt_of_le_of_lt (tl_le n) hn
  have h2 := lt_of_le_of_lt (tl_le u) hu
  unfold BodyR
  rw [ex_eq_iff (lt_of_le_of_lt (hd_le n) hn), ex_eq_iff h1,
    ex_eq_iff (lt_of_le_of_lt (hd_le _) h1), ex_eq_iff (lt_of_le_of_lt (tl_le _) h1),
    ex_eq_iff (lt_of_le_of_lt (hd_le _) hu), ex_eq_iff h2,
    ex_eq_iff (lt_of_le_of_lt (tl_le _) h2), ex_eq_iff (lt_of_le_of_lt (hd_le _) h2)]

theorem BD.bodyr {ι : Type} (k n u : ι) : BD (fun T c v => BodyR T c (v k) (v n) (v u)) := by
  unfold BodyR
  refine BD.ex (R := fun T c t v => t = hd (v n) ∧ ∃ m < c, m = tl (v n) ∧ ∃ p < c, p = hd m ∧
    ∃ q < c, q = tl m ∧ ∃ x < c, x = hd (v u) ∧ ∃ r < c, r = tl (v u) ∧ ∃ s < c, s = tl r ∧
    ∃ y < c, y = hd r ∧ Bd0 T c (v k) t p q m (v u) x s y) (BD.and (BD.hdr _ _) ?_)
  refine BD.ex (R := fun T c m v => m = tl (v (some n)) ∧ ∃ p < c, p = hd m ∧
    ∃ q < c, q = tl m ∧ ∃ x < c, x = hd (v (some u)) ∧ ∃ r < c, r = tl (v (some u)) ∧
    ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
    Bd0 T c (v (some k)) (v none) p q m (v (some u)) x s y) (BD.and (BD.tlr _ _) ?_)
  refine BD.ex (R := fun T c p v => p = hd (v none) ∧
    ∃ q < c, q = tl (v none) ∧ ∃ x < c, x = hd (v (some (some u))) ∧
    ∃ r < c, r = tl (v (some (some u))) ∧
    ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
    Bd0 T c (v (some (some k))) (v (some none)) p q (v none) (v (some (some u))) x s y)
    (BD.and (BD.hdr _ _) ?_)
  refine BD.ex (R := fun T c q v => q = tl (v (some none)) ∧ ∃ x < c, x = hd (v (some (some (some u)))) ∧
    ∃ r < c, r = tl (v (some (some (some u)))) ∧
    ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
    Bd0 T c (v (some (some (some k)))) (v (some (some none))) (v none) q (v (some none))
      (v (some (some (some u)))) x s y)
    (BD.and (BD.tlr _ _) ?_)
  refine BD.ex (R := fun T c x v => x = hd (v (some (some (some (some u))))) ∧
    ∃ r < c, r = tl (v (some (some (some (some u))))) ∧
    ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
    Bd0 T c (v (some (some (some (some k))))) (v (some (some (some none)))) (v (some none))
      (v none) (v (some (some none)))
      (v (some (some (some (some u))))) x s y)
    (BD.and (BD.hdr _ _) ?_)
  refine BD.ex (R := fun T c r v => r = tl (v (some (some (some (some (some u)))))) ∧
    ∃ s < c, s = tl r ∧ ∃ y < c, y = hd r ∧
    Bd0 T c (v (some (some (some (some (some k)))))) (v (some (some (some (some none)))))
      (v (some (some none)))
      (v (some none)) (v (some (some (some none))))
      (v (some (some (some (some (some u)))))) (v none) s y)
    (BD.and (BD.tlr _ _) ?_)
  refine BD.ex (R := fun T c s v => s = tl (v none) ∧ ∃ y < c, y = hd (v none) ∧
    Bd0 T c (v (some (some (some (some (some (some k)))))))
      (v (some (some (some (some (some none))))))
      (v (some (some (some none))))
      (v (some (some none))) (v (some (some (some (some none)))))
      (v (some (some (some (some (some (some u))))))) (v (some none)) s y)
    (BD.and (BD.tlr _ _) ?_)
  refine BD.ex (R := fun T c y v => y = hd (v (some none)) ∧
    Bd0 T c (v (some (some (some (some (some (some (some k))))))))
      (v (some (some (some (some (some (some none)))))))
      (v (some (some (some (some none)))))
      (v (some (some (some none)))) (v (some (some (some (some (some none))))))
      (v (some (some (some (some (some (some (some u)))))))) (v (some (some none))) (v none) y)
    (BD.and (BD.hdr _ _) (BD.bd0 _ _ _ _ _ _ _ _ _))

def PhiR (T : Set Ordinal.{0}) (c : Ordinal.{0}) : Prop :=
  ∃ z < c, (∀ y < c, ¬ z < y) ∧ ∃ k < c, IsLev k z ∧ ∃ n < k, ∃ u < k, AD z k n u ∧ BodyR T c k n u

theorem BD.phiR : BD (fun T c (_ : Empty → Ordinal.{0}) => PhiR T c) := by
  unfold PhiR
  refine BD.ex (R := fun T c z _ => (∀ y < c, ¬ z < y) ∧ ∃ k < c, IsLev k z ∧ ∃ n < k, ∃ u < k,
    AD z k n u ∧ BodyR T c k n u) (BD.and (BD.all (R := fun _ _ y v => ¬ v none < y)
      (BD.lt _ _).not) (BD.ex (R := fun T c k v => IsLev k (v none) ∧ ∃ n < k, ∃ u < k,
        AD (v none) k n u ∧ BodyR T c k n u) (BD.and (BD.islev _ _) (BD.bex none (R := fun T c n v =>
          ∃ u < v none, AD (v (some none)) (v none) n u ∧ BodyR T c (v none) n u)
          (BD.bex (some none) (R := fun T c u v => AD (v (some (some none))) (v (some none))
            (v none) u ∧ BodyR T c (v (some none)) (v none) u)
            (BD.and (BD.addr _ _ _ _) (BD.bodyr _ _ _)))))))

noncomputable def Phi : FO 0 := (BD.phiR 0 Empty.elim).choose

theorem phi_sat (T : Set Ordinal.{0}) (c : Ordinal.{0}) (v : Fin 0 → Ordinal.{0}) :
    FSat T c Phi v ↔ PhiR T c := (BD.phiR 0 Empty.elim).choose_spec T c v (fun i => i.elim)

/-- the truth table of L -/
noncomputable def TL : Set Ordinal.{0} := TT Phi

theorem mem_TL {c : Ordinal.{0}} : c ∈ TL ↔ PhiR TL c := mem_TT.trans (phi_sat _ _ _)

/-- truth value of the formula n at the stack u over the level kk ν -/
def Tv (ν n u : Ordinal.{0}) : Prop := kk ν * (n + 1) + u + 1 ∈ TL

theorem ad_uniq {ν μ n u n' u' : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν)
    (h1 : IsLev (kk μ) (kk ν * (n + 1) + u)) (hu' : u' < kk μ)
    (h : kk ν * (n + 1) + u = kk μ * (n' + 1) + u') : μ = ν ∧ n' = n ∧ u' = u := by
  obtain ⟨μ', e, h2, h3⟩ := h1
  have e' : μ = μ' := kk_normal.strictMono.injective e
  subst e'
  have h4 : kk ν * (n + 1) + u < kk (ν + 1) := by
    have h5 := kk_lt.2 (lt_add_one ν)
    exact kk_add (kk_mul h5 (kk_succ (hn.trans h5))) (hu.trans h5)
  have h5 : kk ν ≤ kk ν * (n + 1) + u := le_trans (le_mul_self1 (mx_pos n)) le_self_add
  have h6 := lt_of_le_of_lt h2 h4
  have h7 := lt_of_le_of_lt h5 h3
  rw [kk_lt] at h6 h7
  have e2 : μ = ν := le_antisymm (Order.lt_add_one_iff.1 h6) (Order.lt_add_one_iff.1 h7)
  subst e2
  have h8 := congrArg (· / kk μ) h
  have h9 := congrArg (· % kk μ) h
  simp only [dm_div hu, dm_div hu', dm_mod hu, dm_mod hu'] at h8 h9
  exact ⟨rfl, (Order.add_one_inj.1 h8).symm, h9.symm⟩

theorem isLev_ad {ν n u : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν) :
    IsLev (kk ν) (kk ν * (n + 1) + u) := by
  have h5 := kk_lt.2 (lt_add_one ν)
  exact ⟨ν, rfl, le_trans (le_mul_self1 (mx_pos n)) le_self_add,
    kk_add (kk_mul h5 (kk_succ (hn.trans h5))) (hu.trans h5)⟩

theorem tv_iff {ν n u : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν) :
    Tv ν n u ↔ Bd0 TL (kk ν * (n + 1) + u + 1) (kk ν) (hd n) (hd (tl n)) (tl (tl n)) (tl n) u (hd u)
      (tl (tl u)) (hd (tl u)) := by
  have hL := isLev_ad hn hu
  have hk : kk ν < kk ν * (n + 1) + u + 1 :=
    lt_of_le_of_lt (le_trans (le_mul_self1 (mx_pos n)) le_self_add) (lt_add_one _)
  rw [← bodyR_iff (hn.trans hk) (hu.trans hk)]
  unfold Tv
  rw [mem_TL]
  constructor
  · rintro ⟨z, hz, h1, k, hk', h2, n', hn', u', hu', h3, h4⟩
    have e : z = kk ν * (n + 1) + u :=
      le_antisymm (Order.lt_add_one_iff.1 hz) (not_lt.1 (h1 _ (lt_add_one _)))
    subst e
    obtain ⟨μ, rfl, h5⟩ := h2
    obtain ⟨rfl, rfl, rfl⟩ := ad_uniq hn hu ⟨μ, rfl, h5⟩ hu' h3.2
    exact h4
  · intro h
    exact ⟨_, lt_add_one _, fun y hy => not_lt.2 (Order.lt_add_one_iff.1 hy), kk ν, hk, hL,
      n, hn, u, hu, ⟨hu, rfl⟩, h⟩

end OMA.P323970

namespace OMA.P323970

/-- a names an element of the set named by x -/
def mb (a x : Ordinal.{0}) : Prop :=
  ∃ ν m w, m < kk ν ∧ w < kk ν ∧ a < kk ν ∧ x = kk ν * (m + 1) + w ∧ Tv ν m (pr a w)

theorem ad_lt {ν μ n u : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν) (h : kk ν < kk μ) :
    kk ν * (n + 1) + u + 1 < kk μ :=
  kk_succ (kk_add (kk_mul h (kk_succ (hn.trans h))) (hu.trans h))

theorem tc_iff {ν n u c : Ordinal.{0}} (hu : u < kk ν) (h : kk ν * (n + 1) + u + 1 < c) :
    Tc TL c (kk ν) n u ↔ Tv ν n u := ⟨fun h => h.2.2, fun h' => ⟨hu, h, h'⟩⟩

theorem mb_lt {a x : Ordinal.{0}} (h : mb a x) : a < x := by
  obtain ⟨ν, m, w, _, _, ha, rfl, _⟩ := h
  exact lt_of_lt_of_le ha (le_trans (le_mul_self1 (mx_pos m)) le_self_add)

theorem memb_iff {ν a x c : Ordinal.{0}} (hx : x < kk ν) (hc : kk ν ≤ c) :
    Memb TL c a x ↔ mb a x := by
  constructor
  · rintro ⟨κ, _, ⟨μ, rfl, _⟩, m, hm, w, hw, h3, ha, h4⟩
    exact ⟨μ, m, w, hm, hw, ha, h3.2, h4.2.2⟩
  · rintro ⟨μ, m, w, hm, hw, ha, rfl, h4⟩
    have h1 : kk μ < kk ν :=
      lt_of_le_of_lt (le_trans (le_mul_self1 (mx_pos m)) le_self_add) hx
    exact ⟨kk μ, h1.trans_le hc, isLev_ad hm hw, m, hm, w, hw, ⟨hw, rfl⟩, ha,
      pr_kk ha hw, (ad_lt hm (pr_kk ha hw) h1).trans_le hc, h4⟩

theorem mb_iff {ν m w a : Ordinal.{0}} (hm : m < kk ν) (hw : w < kk ν) :
    mb a (kk ν * (m + 1) + w) ↔ a < kk ν ∧ Tv ν m (pr a w) := by
  constructor
  · rintro ⟨μ, m', w', hm', hw', ha, h, h4⟩
    obtain ⟨rfl, rfl, rfl⟩ := ad_uniq hm hw (by rw [h]; exact isLev_ad hm' hw') hw' h
    exact ⟨ha, h4⟩
  · rintro ⟨ha, h⟩
    exact ⟨ν, m, w, hm, hw, ha, rfl, h⟩

theorem tl_lt {n : Ordinal.{0}} (h : hd n ≠ 0) : tl n < n := by
  by_cases h1 : ∃ x y, n = pr x y
  · obtain ⟨x, y, rfl⟩ := h1
    rw [tl_pr]; exact lt_pr_right x y
  · exact absurd (hd_np h1) h

theorem cn_ne {n : Ordinal.{0}} {i : ℕ} (h : hd n = cn (i + 1)) : hd n ≠ 0 := by
  rw [h]; unfold cn; exact_mod_cast Nat.succ_ne_zero i

theorem a1_lt {a b : Ordinal.{0}} : a + 1 < b + 1 ↔ a < b :=
  ⟨fun h => Order.add_one_le_iff.1 (Order.lt_add_one_iff.1 h),
    fun h => Order.lt_add_one_iff.2 (Order.add_one_le_of_lt h)⟩

section eqs
variable {ν n u : Ordinal.{0}}

theorem lt_ad {n' u' : Ordinal.{0}} (hu' : u' < kk ν) (h : n' < n) :
    kk ν * (n' + 1) + u' + 1 < kk ν * (n + 1) + u + 1 := by
  rw [a1_lt]
  exact dm_lt hu' (a1_lt.2 h)

theorem kk_le_ad : kk ν ≤ kk ν * (n + 1) + u + 1 :=
  (le_trans (le_mul_self1 (mx_pos n)) le_self_add).trans le_self_add

theorem tv1 (hn : n < kk ν) (hu : u < kk ν) (h : hd n = cn 1) :
    Tv ν n u ↔ ¬ (Tv ν (hd (tl n)) u ∧ Tv ν (tl (tl n)) u) := by
  have h1 := tl_lt (cn_ne h)
  rw [tv_iff hn hu]
  unfold Bd0
  simp only [h, cn_inj, true_and, OfNat.one_ne_ofNat, false_and, false_or, not_true_eq_false,
    or_false]
  rw [tc_iff hu (lt_ad hu (lt_of_le_of_lt (hd_le _) h1)),
    tc_iff hu (lt_ad hu (lt_of_le_of_lt (tl_le _) h1))]

theorem tv2 (hn : n < kk ν) (hu : u < kk ν) (h : hd n = cn 2) :
    Tv ν n u ↔ ∃ y < kk ν, Tv ν (tl n) (pr y u) := by
  have h1 := tl_lt (cn_ne h)
  rw [tv_iff hn hu]
  unfold Bd0
  simp only [h, cn_inj, true_and, OfNat.ofNat_ne_one, false_and, false_or, not_true_eq_false,
    or_false, Nat.reduceEqDiff, and_false]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [tc_iff (pr_kk hy hu) (lt_ad (pr_kk hy hu) h1)]

theorem tv3 (hn : n < kk ν) (hu : u < kk ν) (h : hd n = cn 3) :
    Tv ν n u ↔ Tv ν (tl n) (pr (hd u) (tl (tl u))) := by
  have h1 := tl_lt (cn_ne h)
  have h2 : pr (hd u) (tl (tl u)) < kk ν := pr_kk (lt_of_le_of_lt (hd_le _) hu)
    (lt_of_le_of_lt ((tl_le _).trans (tl_le _)) hu)
  rw [tv_iff hn hu]
  unfold Bd0
  simp only [h, cn_inj, true_and, OfNat.ofNat_ne_one, false_and, false_or, not_true_eq_false,
    or_false, Nat.reduceEqDiff, and_false]
  rw [tc_iff h2 (lt_ad h2 h1)]

theorem hdu (hu : u < kk ν) : hd u < kk ν := lt_of_le_of_lt (hd_le _) hu
theorem hdtu (hu : u < kk ν) : hd (tl u) < kk ν :=
  lt_of_le_of_lt ((hd_le _).trans (tl_le _)) hu

theorem tv4 (hn : n < kk ν) (hu : u < kk ν) (h : hd n = cn 4) :
    Tv ν n u ↔ ∃ b, mb b (hd (tl u)) ∧ Tv ν 0 (pr (hd u) (pr b 0)) := by
  have h1 : 0 < n := lt_of_lt_of_le (lt_of_le_of_ne bot_le (cn_ne h).symm) (hd_le n)
  rw [tv_iff hn hu]
  unfold Bd0
  simp only [h, cn_inj, true_and, OfNat.ofNat_ne_one, false_and, false_or, not_true_eq_false,
    or_false, Nat.reduceEqDiff, and_false]
  constructor
  · rintro ⟨b, _, h2, h3⟩
    rw [memb_iff (hdtu hu) kk_le_ad] at h2
    exact ⟨b, h2, h3.2.2⟩
  · rintro ⟨b, h2, h3⟩
    have hb := (mb_lt h2).trans (hdtu hu)
    have h4 := pr_kk (hdu hu) (pr_kk hb (kk_pos ν))
    refine ⟨b, hb.trans_le kk_le_ad, ?_, ?_⟩
    · rw [memb_iff (hdtu hu) kk_le_ad]; exact h2
    · rw [tc_iff h4 (lt_ad h4 h1)]; exact h3

theorem tv5 (hn : n < kk ν) (hu : u < kk ν)
    (h : hd n ≠ cn 1 ∧ hd n ≠ cn 2 ∧ hd n ≠ cn 3 ∧ hd n ≠ cn 4) :
    Tv ν n u ↔ (∀ a, mb a (hd u) → ∃ b, mb b (hd (tl u)) ∧ Tv ν 0 (pr a (pr b 0))) ∧
      (∀ b, mb b (hd (tl u)) → ∃ a, mb a (hd u) ∧ Tv ν 0 (pr a (pr b 0))) := by
  rw [tv_iff hn hu]
  unfold Bd0 EqB
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, false_and, false_or, not_false_eq_true, and_self,
    true_and]
  have key : ∀ a b, mb a (hd u) → mb b (hd (tl u)) →
      (Tc TL (kk ν * (n + 1) + u + 1) (kk ν) 0 (pr a (pr b 0)) ↔ Tv ν 0 (pr a (pr b 0))) := by
    intro a b ha hb
    have h4 := pr_kk ((mb_lt ha).trans (hdu hu)) (pr_kk ((mb_lt hb).trans (hdtu hu)) (kk_pos ν))
    refine tc_iff h4 ?_
    rcases eq_or_ne n 0 with rfl | h0
    · rw [a1_lt]
      gcongr
      exact lt_of_hd (mb_lt ha) (mb_lt hb)
    · exact lt_ad h4 (lt_of_le_of_ne bot_le h0.symm)
  have m1 : ∀ a, Memb TL (kk ν * (n + 1) + u + 1) a (hd u) ↔ mb a (hd u) := fun a =>
    memb_iff (hdu hu) kk_le_ad
  have m2 : ∀ a, Memb TL (kk ν * (n + 1) + u + 1) a (hd (tl u)) ↔ mb a (hd (tl u)) := fun a =>
    memb_iff (hdtu hu) kk_le_ad
  have b1 : ∀ a, mb a (hd u) → a < kk ν * (n + 1) + u + 1 := fun a ha =>
    ((mb_lt ha).trans (hdu hu)).trans_le kk_le_ad
  have b2 : ∀ a, mb a (hd (tl u)) → a < kk ν * (n + 1) + u + 1 := fun a ha =>
    ((mb_lt ha).trans (hdtu hu)).trans_le kk_le_ad
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro a ha
      obtain ⟨b, _, h3, h4⟩ := h1 a (b1 a ha) ((m1 a).2 ha)
      exact ⟨b, (m2 b).1 h3, h4.2.2⟩
    · intro b hb
      obtain ⟨a, _, h3, h4⟩ := h2 b (b2 b hb) ((m2 b).2 hb)
      exact ⟨a, (m1 a).1 h3, h4.2.2⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro a _ ha
      have ha' := (m1 a).1 ha
      obtain ⟨b, h3, h4⟩ := h1 a ha'
      exact ⟨b, b2 b h3, (m2 b).2 h3, (key a b ha' h3).2 h4⟩
    · intro b _ hb
      have hb' := (m2 b).1 hb
      obtain ⟨a, h3, h4⟩ := h2 b hb'
      exact ⟨a, b1 a h3, (m1 a).2 h3, (key a b h3 hb').2 h4⟩

end eqs

instance small_lt_and (x : Ordinal.{0}) (p : Ordinal.{0} → Prop) :
    Small.{0} {a : Ordinal.{0} // a < x ∧ p a} :=
  small_of_injective (β := Set.Iio x) (f := fun a => ⟨a.1, a.2.1⟩) fun a b h =>
    Subtype.ext (congrArg (fun z : Set.Iio x => z.1) h)

/-- the set named by an ordinal -/
noncomputable def val (x : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.range (fun a : {a : Ordinal.{0} // a < x ∧ mb a x} => val a.1)
termination_by x
decreasing_by exact a.2.1

theorem mem_val {x : Ordinal.{0}} {z : ZFSet.{0}} : z ∈ val x ↔ ∃ a, mb a x ∧ val a = z := by
  rw [val, ZFSet.mem_range]
  constructor
  · rintro ⟨a, h⟩; exact ⟨a.1, a.2.2, h⟩
  · rintro ⟨a, h, h'⟩; exact ⟨⟨a, mb_lt h, h⟩, h'⟩

theorem val_eq {x y : Ordinal.{0}} : val x = val y ↔
    (∀ a, mb a x → ∃ b, mb b y ∧ val a = val b) ∧ (∀ b, mb b y → ∃ a, mb a x ∧ val a = val b) := by
  constructor
  · intro h
    constructor
    · intro a ha
      have : val a ∈ val y := by rw [← h]; exact mem_val.2 ⟨a, ha, rfl⟩
      obtain ⟨b, hb, e⟩ := mem_val.1 this
      exact ⟨b, hb, e.symm⟩
    · intro b hb
      have : val b ∈ val x := by rw [h]; exact mem_val.2 ⟨b, hb, rfl⟩
      obtain ⟨a, ha, e⟩ := mem_val.1 this
      exact ⟨a, ha, e⟩
  · rintro ⟨h1, h2⟩
    ext z
    rw [mem_val, mem_val]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, e⟩ := h1 a ha
      exact ⟨b, hb, e.symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, e⟩ := h2 b hb
      exact ⟨a, ha, e⟩

theorem oth0 : hd 0 ≠ cn 1 ∧ hd 0 ≠ cn 2 ∧ hd 0 ≠ cn 3 ∧ hd 0 ≠ cn 4 := by
  have h : hd 0 = 0 := le_antisymm (hd_le 0) bot_le
  rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold cn; norm_num)

theorem tv_eq0 {ν : Ordinal.{0}} (u : Ordinal.{0}) (hu : u < kk ν) :
    Tv ν 0 u ↔ val (hd u) = val (hd (tl u)) := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rw [tv5 (kk_pos ν) hu oth0, val_eq]
    have key : ∀ a b, mb a (hd u) → mb b (hd (tl u)) →
        (Tv ν 0 (pr a (pr b 0)) ↔ val a = val b) := by
      intro a b ha hb
      have h1 := lt_of_hd (mb_lt ha) (mb_lt hb)
      rw [ih _ h1 (h1.trans hu), hd_pr, tl_pr, hd_pr]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · intro a ha
        obtain ⟨b, hb, h⟩ := h1 a ha
        exact ⟨b, hb, (key a b ha hb).1 h⟩
      · intro b hb
        obtain ⟨a, ha, h⟩ := h2 b hb
        exact ⟨a, ha, (key a b ha hb).1 h⟩
    · rintro ⟨h1, h2⟩
      constructor
      · intro a ha
        obtain ⟨b, hb, h⟩ := h1 a ha
        exact ⟨b, hb, (key a b ha hb).2 h⟩
      · intro b hb
        obtain ⟨a, ha, h⟩ := h2 b hb
        exact ⟨a, ha, (key a b ha hb).2 h⟩

theorem tv_eqs {ν n u : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν)
    (h : hd n ≠ cn 1 ∧ hd n ≠ cn 2 ∧ hd n ≠ cn 3 ∧ hd n ≠ cn 4) :
    Tv ν n u ↔ val (hd u) = val (hd (tl u)) := by
  rw [tv5 hn hu h, ← tv5 (kk_pos ν) hu oth0, tv_eq0 u hu]

theorem tv_mem {ν n u : Ordinal.{0}} (hn : n < kk ν) (hu : u < kk ν) (h : hd n = cn 4) :
    Tv ν n u ↔ val (hd u) ∈ val (hd (tl u)) := by
  rw [tv4 hn hu h, mem_val]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  have h4 := pr_kk (hdu hu) (pr_kk ((mb_lt hb).trans (hdtu hu)) (kk_pos ν))
  rw [tv_eq0 _ h4, hd_pr, tl_pr, hd_pr]
  exact eq_comm

end OMA.P323970

namespace OMA.P323970

/-- the code n represents the property P over every level -/
def Rep (n : Ordinal.{0}) (P : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∀ ν, n < kk ν → ∀ u < kk ν, (Tv ν n u ↔ P (val '' Set.Iio (kk ν)) (fun i => val (nth u i)))

def cs (x : ZFSet.{0}) (e : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | i + 1 => e i

theorem val_nth_pr (y u : Ordinal.{0}) :
    (fun i => val (nth (pr y u) i)) = cs (val y) (fun i => val (nth u i)) := by
  funext i
  rcases i with _ | i
  · change val (hd (pr y u)) = _; rw [hd_pr]; rfl
  · change val (nth (tl (pr y u)) i) = _; rw [tl_pr]; rfl

section rep
variable {n m a b : Ordinal.{0}} {P Q : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop}

theorem Rep.nand (h : hd n = cn 1) (ha : Rep (hd (tl n)) P) (hb : Rep (tl (tl n)) Q) :
    Rep n (fun X e => ¬ (P X e ∧ Q X e)) := by
  intro ν hn u hu
  have h1 := (tl_lt (cn_ne h)).trans hn
  rw [tv1 hn hu h, ha ν (lt_of_le_of_lt (hd_le _) h1) u hu,
    hb ν (lt_of_le_of_lt (tl_le _) h1) u hu]

theorem Rep.ex (h : hd n = cn 2) (hm : Rep (tl n) P) :
    Rep n (fun X e => ∃ x ∈ X, P X (cs x e)) := by
  intro ν hn u hu
  have h1 := (tl_lt (cn_ne h)).trans hn
  rw [tv2 hn hu h]
  constructor
  · rintro ⟨y, hy, h2⟩
    rw [hm ν h1 _ (pr_kk hy hu), val_nth_pr] at h2
    exact ⟨val y, ⟨y, hy, rfl⟩, h2⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, h2⟩
    refine ⟨y, hy, ?_⟩
    rw [hm ν h1 _ (pr_kk hy hu), val_nth_pr]
    exact h2

theorem Rep.drop (h : hd n = cn 3) (hm : Rep (tl n) P) :
    Rep n (fun X e => P X (cs (e 0) (fun i => e (i + 2)))) := by
  intro ν hn u hu
  have h1 := (tl_lt (cn_ne h)).trans hn
  rw [tv3 hn hu h, hm ν h1 _ (pr_kk (hdu hu) (lt_of_le_of_lt ((tl_le _).trans (tl_le _)) hu)),
    val_nth_pr]
  rfl

theorem Rep.mem01 (h : hd n = cn 4) : Rep n (fun _ e => e 0 ∈ e 1) :=
  fun _ hn _ hu => tv_mem hn hu h

theorem Rep.eq01 (h : hd n ≠ cn 1 ∧ hd n ≠ cn 2 ∧ hd n ≠ cn 3 ∧ hd n ≠ cn 4) :
    Rep n (fun _ e => e 0 = e 1) :=
  fun _ hn _ hu => tv_eqs hn hu h

theorem Rep.congr (h : Rep n P) (e : ∀ X e, P X e ↔ Q X e) : Rep n Q :=
  fun ν hn u hu => (h ν hn u hu).trans (e _ _)
end rep

theorem sat_cs {N : ℕ} (X : Set ZFSet.{0}) (φ : Fml (N + 1)) (x : ZFSet.{0}) (e : ℕ → ZFSet.{0}) :
    Sat X φ (fun i : Fin (N + 1) => cs x e i) ↔ Sat X φ (Fin.cons x (fun i : Fin N => e i)) := by
  have : (fun i : Fin (N + 1) => cs x e i) = Fin.cons x (fun i : Fin N => e i) := by
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  rw [this]

/-- every ordinal codes a formula -/
theorem rep_dec (n : Ordinal.{0}) : ∃ (N : ℕ) (φ : Fml N), Rep n (fun X e => Sat X φ (fun i => e i)) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases h1 : hd n = cn 1
    · have h := tl_lt (cn_ne h1)
      obtain ⟨Na, φa, ha⟩ := ih _ (lt_of_le_of_lt (hd_le (tl n)) h)
      obtain ⟨Nb, φb, hb⟩ := ih _ (lt_of_le_of_lt (tl_le (tl n)) h)
      refine ⟨max Na Nb, .neg (.and (ren (Fin.castLE (le_max_left _ _)) φa)
        (ren (Fin.castLE (le_max_right _ _)) φb)), (Rep.nand h1 ha hb).congr fun X e => ?_⟩
      simp only [Sat, sat_ren]
      rfl
    by_cases h2 : hd n = cn 2
    · have h := tl_lt (cn_ne h2)
      obtain ⟨N, φ, hφ⟩ := ih _ h
      refine ⟨N, .ex (ren (Fin.castLE (Nat.le_succ N)) φ), (Rep.ex h2 hφ).congr fun X e => ?_⟩
      simp only [Sat]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [← sat_cs, sat_ren]
      rfl
    by_cases h3 : hd n = cn 3
    · have h := tl_lt (cn_ne h3)
      obtain ⟨N, φ, hφ⟩ := ih _ h
      refine ⟨N + 2, ren (fun i : Fin N => ⟨if i.val = 0 then 0 else i.val + 1, by
        split_ifs <;> omega⟩) φ, (Rep.drop h3 hφ).congr fun X e => ?_⟩
      rw [sat_ren]
      have : (fun i : Fin N => cs (e 0) (fun i => e (i + 2)) i) =
          (fun i : Fin (N + 2) => e i) ∘ (fun i : Fin N => ⟨if i.val = 0 then 0 else i.val + 1, by
            split_ifs <;> omega⟩) := by
        funext i
        rcases i with ⟨_ | i, hi⟩
        · rfl
        · rfl
      rw [this]
    by_cases h4 : hd n = cn 4
    · exact ⟨2, .mem 0 1, (Rep.mem01 h4).congr fun X e => Iff.rfl⟩
    · exact ⟨2, .eq 0 1, (Rep.eq01 ⟨h1, h2, h3, h4⟩).congr fun X e => Iff.rfl⟩

theorem om_pr {x y : Ordinal.{0}} (hx : x < Ordinal.omega0) (hy : y < Ordinal.omega0) :
    pr x y < Ordinal.omega0 := by
  rw [← kk_zero] at *; exact pr_kk hx hy

theorem om_cn (n : ℕ) : cn n < Ordinal.omega0 := by rw [← kk_zero]; exact cn_lt_kk n 0

theorem rep_eq0 (m : ℕ) : ∃ n < Ordinal.omega0, Rep n (fun _ e => e 0 = e (m + 1)) := by
  induction m with
  | zero => exact ⟨0, Ordinal.omega0_pos, Rep.eq01 oth0⟩
  | succ m ih =>
    obtain ⟨n, hn, h⟩ := ih
    refine ⟨pr (cn 3) n, om_pr (om_cn 3) hn, ?_⟩
    have := Rep.drop (n := pr (cn 3) n) (hd_pr _ _) (P := fun _ e => e 0 = e (m + 1))
      (by rw [tl_pr]; exact h)
    exact this.congr fun X e => Iff.rfl

theorem rep_nand {n m : Ordinal.{0}} {P Q : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop}
    (hn : n < Ordinal.omega0) (hm : m < Ordinal.omega0) (h : Rep n P) (h' : Rep m Q) :
    ∃ l < Ordinal.omega0, Rep l (fun X e => ¬ (P X e ∧ Q X e)) :=
  ⟨pr (cn 1) (pr n m), om_pr (om_cn 1) (om_pr hn hm), Rep.nand (hd_pr _ _)
    (by rw [tl_pr, hd_pr]; exact h) (by rw [tl_pr, tl_pr]; exact h')⟩

theorem rep_and {n m : Ordinal.{0}} {P Q : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop}
    (hn : n < Ordinal.omega0) (hm : m < Ordinal.omega0) (h : Rep n P) (h' : Rep m Q) :
    ∃ l < Ordinal.omega0, Rep l (fun X e => (P X e ∧ Q X e)) := by
  obtain ⟨l, hl, h1⟩ := rep_nand hn hm h h'
  obtain ⟨l', hl', h2⟩ := rep_nand hl hl h1 h1
  exact ⟨l', hl', h2.congr fun X e => by tauto⟩

theorem rep_ex {n : Ordinal.{0}} {P : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop}
    (hn : n < Ordinal.omega0) (h : Rep n P) :
    ∃ l < Ordinal.omega0, Rep l (fun X e => ∃ x ∈ X, P X (cs x e)) :=
  ⟨pr (cn 2) n, om_pr (om_cn 2) hn, Rep.ex (hd_pr _ _) (by rw [tl_pr]; exact h)⟩

theorem rep_mem (i j : ℕ) : ∃ n < Ordinal.omega0, Rep n (fun X e => e i ∈ X ∧ e j ∈ X ∧ e i ∈ e j) := by
  obtain ⟨a, ha, h1⟩ := rep_eq0 (i + 1)
  obtain ⟨b, hb, h2⟩ := rep_eq0 j
  obtain ⟨c, hc, h3⟩ := rep_and ha (om_pr (om_cn 4) (Ordinal.omega0_pos)) h1
    (Rep.mem01 (hd_pr (cn 4) 0))
  obtain ⟨d, hd, h4⟩ := rep_ex hc h3
  obtain ⟨f, hf, h5⟩ := rep_and hb hd h2 h4
  obtain ⟨g, hg, h6⟩ := rep_ex hf h5
  refine ⟨g, hg, h6.congr fun X e => ?_⟩
  constructor
  · rintro ⟨y, hy, e1, x, hx, e2, h⟩
    change y = e j at e1
    change x = e i at e2
    subst e1 e2
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨e j, hy, rfl, e i, hx, rfl, h⟩

theorem rep_eqq (i j : ℕ) : ∃ n < Ordinal.omega0, Rep n (fun X e => e i ∈ X ∧ e i = e j) := by
  obtain ⟨a, ha, h1⟩ := rep_eq0 i
  obtain ⟨b, hb, h2⟩ := rep_eq0 j
  obtain ⟨c, hc, h3⟩ := rep_and ha hb h1 h2
  obtain ⟨g, hg, h6⟩ := rep_ex hc h3
  refine ⟨g, hg, h6.congr fun X e => ?_⟩
  constructor
  · rintro ⟨y, hy, e1, e2⟩
    change y = e i at e1
    change y = e j at e2
    subst e1
    exact ⟨hy, e2⟩
  · rintro ⟨hx, h⟩
    exact ⟨e i, hx, rfl, h⟩

end OMA.P323970

namespace OMA.P323970

theorem Rep.congr' {n : Ordinal.{0}} {P Q : Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : Rep n P)
    (e : ∀ X e, (∀ i, e i ∈ X) → (P X e ↔ Q X e)) : Rep n Q :=
  fun ν hn u hu => (h ν hn u hu).trans (e _ _ fun i => ⟨_, lt_of_le_of_lt (nth_le i u) hu, rfl⟩)

/-- every formula has a finite code -/
theorem rep_enc {N : ℕ} (φ : Fml N) :
    ∃ n < Ordinal.omega0, Rep n (fun X e => Sat X φ (fun i => e i)) := by
  induction φ with
  | mem i j =>
    obtain ⟨n, hn, h⟩ := rep_mem i j
    exact ⟨n, hn, h.congr' fun X e he => ⟨fun h => h.2.2, fun h => ⟨he _, he _, h⟩⟩⟩
  | eq i j =>
    obtain ⟨n, hn, h⟩ := rep_eqq i j
    exact ⟨n, hn, h.congr' fun X e he => ⟨fun h => h.2, fun h => ⟨he _, h⟩⟩⟩
  | neg φ ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, h'⟩ := rep_nand hn hn h h
    exact ⟨m, hm, h'.congr fun X e => by simp only [and_self, Sat]⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨n, hn, h⟩ := ih1
    obtain ⟨m, hm, h'⟩ := ih2
    obtain ⟨l, hl, h''⟩ := rep_and hn hm h h'
    exact ⟨l, hl, h''.congr fun X e => Iff.rfl⟩
  | ball j φ ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, h1⟩ := rep_nand hn hn h h
    obtain ⟨a, ha, h2⟩ := rep_mem 0 (j + 1)
    obtain ⟨b, hb, h3⟩ := rep_and ha hm h2 h1
    obtain ⟨c, hc, h4⟩ := rep_ex hb h3
    obtain ⟨d, hd, h5⟩ := rep_nand hc hc h4 h4
    refine ⟨d, hd, h5.congr' fun X e he => ?_⟩
    simp only [and_self, Sat, sat_cs]
    constructor
    · intro h x hx hxj
      by_contra h6
      exact h ⟨x, hx, ⟨hx, he _, hxj⟩, h6⟩
    · rintro h ⟨x, hx, ⟨_, _, h7⟩, h6⟩
      exact h6 (h x hx h7)
  | ex φ ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, h'⟩ := rep_ex hn h
    exact ⟨m, hm, h'.congr fun X e => by simp only [Sat, sat_cs]⟩

theorem val_small {x : Ordinal.{0}} (h : ∀ a, ¬ mb a x) : val x = ∅ := by
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨a, ha, _⟩; exact absurd ha (h a)
  · intro h; exact absurd h (ZFSet.notMem_empty z)

theorem val_zero : val 0 = ∅ := val_small fun a h => not_lt_bot (mb_lt h)

/-- the ordinals below kk ν name exactly the elements of L (1 + ν) -/
theorem val_image (ν : Ordinal.{0}) : val '' Set.Iio (kk ν) = L (1 + ν) := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    have h1ν : (0 : Ordinal.{0}) < 1 + ν := lt_of_lt_of_le one_pos le_self_add
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : ∃ a, mb a x
      · obtain ⟨_, μ, m, w, hm, hw, _, rfl, _⟩ := h
        have h1 : kk μ < kk ν :=
          lt_of_le_of_lt (le_trans (le_mul_self1 (mx_pos m)) le_self_add) hx
        have hμ := kk_lt.1 h1
        obtain ⟨N, φ, hφ⟩ := rep_dec m
        refine mem_L.2 ⟨1 + μ, by gcongr, N, ren (Fin.castLE (Nat.le_succ N)) φ,
          fun i => val (nth w i), fun i => ?_, ?_⟩
        · rw [← ih μ hμ]
          exact ⟨_, lt_of_le_of_lt (nth_le i w) hw, rfl⟩
        · ext z
          have key : ∀ a < kk μ, (Tv μ m (pr a w) ↔ Sat (L (1 + μ))
              (ren (Fin.castLE (Nat.le_succ N)) φ)
              (Fin.cons (val a) (fun i : Fin N => val (nth w i)))) := by
            intro a ha
            rw [hφ μ hm _ (pr_kk ha hw), val_nth_pr, ih μ hμ, sat_ren,
              ← show (fun i : Fin (N + 1) => cs (val a) (fun i => val (nth w i)) i) =
                Fin.cons (val a) (fun i : Fin N => val (nth w i)) from by
                  funext i; refine Fin.cases rfl (fun i => rfl) i]
            rfl
          simp only [Set.mem_ofPred_eq, mem_val, mb_iff hm hw]
          constructor
          · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
            refine ⟨?_, (key a ha).1 h2⟩
            rw [← ih μ hμ]; exact ⟨a, ha, rfl⟩
          · rintro ⟨h2, h3⟩
            rw [← ih μ hμ] at h2
            obtain ⟨a, ha, rfl⟩ := h2
            exact ⟨a, ⟨ha, (key a ha).2 h3⟩, rfl⟩
      · rw [val_small (not_exists.1 h)]
        exact empty_mem_L h1ν
    · intro y hy
      obtain ⟨β, hβ, n, φ, p, hp, he⟩ := mem_L.1 hy
      rcases eq_or_ne β 0 with rfl | h0
      · refine ⟨0, kk_pos ν, ?_⟩
        rw [val_zero]
        ext z
        constructor
        · intro h; exact absurd h (ZFSet.notMem_empty z)
        · intro h
          have : z ∈ {z | z ∈ y} := h
          rw [he] at this
          have h2 := this.1
          rw [L_zero] at h2
          exact absurd h2 (Set.notMem_empty z)
      · obtain ⟨μ, rfl⟩ : ∃ μ, β = 1 + μ :=
          ⟨β - 1, (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2
            (lt_of_le_of_ne bot_le h0.symm))).symm⟩
        have hμ : μ < ν := (add_lt_add_iff_left 1).1 hβ
        have h1 := kk_lt.2 hμ
        have hp' : ∀ i, ∃ a < kk μ, val a = p i := by
          intro i
          have := hp i
          rw [← ih μ hμ] at this
          obtain ⟨a, ha, h⟩ := this
          exact ⟨a, ha, h⟩
        choose q hq hqp using hp'
        obtain ⟨w, hw, hnw⟩ := stack_exists μ n q hq
        obtain ⟨m, hm, hφ⟩ := rep_enc φ
        have hm' := hm.trans_le (om_le_kk μ)
        refine ⟨kk μ * (m + 1) + w,
          kk_add (kk_mul h1 (kk_succ (hm'.trans h1))) (hw.trans h1), ?_⟩
        have key : ∀ a < kk μ, (Tv μ m (pr a w) ↔ Sat (L (1 + μ)) φ (Fin.cons (val a) p)) := by
          intro a ha
          rw [hφ μ hm' _ (pr_kk ha hw), val_nth_pr, ih μ hμ]
          refine (sat_cs (L (1 + μ)) φ (val a) (fun i => val (nth w i))).trans ?_
          have : (fun i : Fin n => val (nth w i)) = p := by funext i; rw [hnw, hqp]
          rw [this]
        ext z
        have hz : z ∈ y ↔ z ∈ {z | z ∈ y} := Iff.rfl
        rw [hz, he]
        simp only [Set.mem_ofPred_eq, mem_val, mb_iff hm' hw]
        constructor
        · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
          refine ⟨?_, (key a ha).1 h2⟩
          rw [← ih μ hμ]; exact ⟨a, ha, rfl⟩
        · rintro ⟨h2, h3⟩
          rw [← ih μ hμ] at h2
          obtain ⟨a, ha, rfl⟩ := h2
          exact ⟨a, ⟨ha, (key a ha).2 h3⟩, rfl⟩

/-- truth of formulas over L (1 + ν) through the table -/
theorem tv_sat {N : ℕ} (φ : Fml N) : ∃ n < Ordinal.omega0, ∀ ν, ∀ u < kk ν,
    (Tv ν n u ↔ Sat (L (1 + ν)) φ (fun i => val (nth u i))) := by
  obtain ⟨n, hn, h⟩ := rep_enc φ
  refine ⟨n, hn, fun ν u hu => ?_⟩
  rw [h ν (hn.trans_le (om_le_kk ν)) u hu, val_image]

end OMA.P323970

namespace OMA.P323970

theorem BD.sent {R : Set Ordinal.{0} → Ordinal.{0} → Prop}
    (h : BD (fun T c (_ : Empty → Ordinal.{0}) => R T c)) :
    ∃ φ : FO 0, ∀ T c, FSat T c φ Fin.elim0 ↔ R T c := by
  obtain ⟨φ, hφ⟩ := h 0 Empty.elim
  exact ⟨φ, fun T c => hφ T c Fin.elim0 (fun i => i.elim)⟩

def SameR (T : Set Ordinal.{0}) (c k k' : Ordinal.{0}) : Prop :=
  ∀ n < k', ∀ u < k', (Tc T c k' n u ↔ Tc T c k n u)

theorem BD.sameR {ι : Type} (k k' : ι) : BD (fun T c v => SameR T c (v k) (v k')) := by
  unfold SameR
  exact BD.ball _ (R := fun T c n v => ∀ u < v k', (Tc T c (v k') n u ↔ Tc T c (v k) n u))
    (BD.ball _ (R := fun T c u v => (Tc T c (v (some k')) (v none) u ↔
      Tc T c (v (some k)) (v none) u)) (BD.iff (BD.tc _ _ _) (BD.tc _ _ _)))

def IsK (k : Ordinal.{0}) : Prop := ∃ ν, k = kk ν

theorem BD.isK {ι : Type} (k : ι) : BD (fun _ _ v => IsK (v k)) := BD.lvl k

def Q1R (T : Set Ordinal.{0}) (c : Ordinal.{0}) : Prop :=
  ∃ m < c, IsK m ∧ ∃ k < m, IsK k ∧ ∃ k2 < k, (IsK k2 ∧ SameR T c k k2) ∧
    ∃ k1 < k2, (IsK k1 ∧ SameR T c k k1) ∧ ∃ k0 < k1, IsK k0 ∧ SameR T c k k0

theorem BD.q1R : BD (fun T c (_ : Empty → Ordinal.{0}) => Q1R T c) := by
  unfold Q1R
  refine BD.ex (R := fun T c m _ => IsK m ∧ ∃ k < m, IsK k ∧ ∃ k2 < k, (IsK k2 ∧ SameR T c k k2) ∧
    ∃ k1 < k2, (IsK k1 ∧ SameR T c k k1) ∧ ∃ k0 < k1, IsK k0 ∧ SameR T c k k0)
    (BD.and (BD.isK _) ?_)
  refine BD.bex none (R := fun T c k _ => IsK k ∧ ∃ k2 < k, (IsK k2 ∧ SameR T c k k2) ∧
    ∃ k1 < k2, (IsK k1 ∧ SameR T c k k1) ∧ ∃ k0 < k1, IsK k0 ∧ SameR T c k k0)
    (BD.and (BD.isK _) ?_)
  refine BD.bex none (R := fun T c k2 v => (IsK k2 ∧ SameR T c (v none) k2) ∧
    ∃ k1 < k2, (IsK k1 ∧ SameR T c (v none) k1) ∧ ∃ k0 < k1, IsK k0 ∧ SameR T c (v none) k0)
    (BD.and (BD.and (BD.isK _) (BD.sameR _ _)) ?_)
  refine BD.bex none (R := fun T c k1 v => (IsK k1 ∧ SameR T c (v (some none)) k1) ∧
    ∃ k0 < k1, IsK k0 ∧ SameR T c (v (some none)) k0)
    (BD.and (BD.and (BD.isK _) (BD.sameR _ _)) ?_)
  exact BD.bex none (R := fun T c k0 v => IsK k0 ∧ SameR T c (v (some (some none))) k0)
    (BD.and (BD.isK _) (BD.sameR _ _))

/-- full elementarity -/
def Elem (β δ : Ordinal.{0}) : Prop :=
  ∀ (N : ℕ) (φ : Fml N) (p : Fin N → ZFSet.{0}), (∀ i, p i ∈ L β) →
    (Sat (L β) φ p ↔ Sat (L δ) φ p)

theorem names {ν : Ordinal.{0}} {N : ℕ} (p : Fin N → ZFSet.{0}) (hp : ∀ i, p i ∈ L (1 + ν)) :
    ∃ u < kk ν, (fun i : Fin N => val (nth u i)) = p := by
  have hp' : ∀ i, ∃ a < kk ν, val a = p i := by
    intro i
    have := hp i
    rw [← val_image ν] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, ha, h⟩
  choose q hq hqp using hp'
  obtain ⟨w, hw, hnw⟩ := stack_exists ν N q hq
  exact ⟨w, hw, by funext i; rw [hnw, hqp]⟩

theorem same_elem {c ν μ ρ : Ordinal.{0}} (h1 : μ < ν) (h2 : ν < ρ) (h3 : kk ρ < c)
    (h : SameR TL c (kk ν) (kk μ)) : Elem (1 + μ) (1 + ν) := by
  intro N φ p hp
  obtain ⟨u, hu, rfl⟩ := names p hp
  obtain ⟨n, hn, h4⟩ := tv_sat φ
  have hn' := hn.trans_le (om_le_kk μ)
  have hμν := kk_lt.2 h1
  have h5 := h n hn' u hu
  rw [tc_iff hu ((ad_lt hn' hu (kk_lt.2 (h1.trans h2))).trans h3),
    tc_iff (hu.trans hμν) ((ad_lt (hn'.trans hμν) (hu.trans hμν) (kk_lt.2 h2)).trans h3)] at h5
  rw [← h4 μ u hu, ← h4 ν u (hu.trans hμν), h5]

theorem elem_same {c ν μ ρ : Ordinal.{0}} (h1 : μ < ν) (h2 : ν < ρ) (h3 : kk ρ < c)
    (h : Elem (1 + μ) (1 + ν)) : SameR TL c (kk ν) (kk μ) := by
  intro n hn u hu
  have hμν := kk_lt.2 h1
  rw [tc_iff hu ((ad_lt hn hu (kk_lt.2 (h1.trans h2))).trans h3),
    tc_iff (hu.trans hμν) ((ad_lt (hn.trans hμν) (hu.trans hμν) (kk_lt.2 h2)).trans h3)]
  obtain ⟨N, φ, h4⟩ := rep_dec n
  rw [h4 μ hn u hu, h4 ν (hn.trans hμν) u (hu.trans hμν), val_image, val_image]
  refine h N φ _ fun i => ?_
  rw [← val_image]
  exact ⟨_, lt_of_le_of_lt (nth_le i u) hu, rfl⟩

theorem elem_adm {β δ : Ordinal.{0}} (h : Elem β δ) (hβ : β < δ) (h0 : 0 < β) : Admissible β := by
  constructor
  · rcases ord_cases β with rfl | ⟨η, rfl⟩ | hl
    · exact absurd h0 (lt_irrefl _)
    · exfalso
      have h1 : η.toZFSet ∈ L (η + 1) := ord_mem_L.2 (Order.lt_add_one_iff.2 le_rfl)
      have h2 := h 1 (.ex (.mem 1 0)) (fun _ => η.toZFSet) (fun _ => h1)
      have h3 : Sat (L δ) (.ex (.mem 1 0)) (fun _ : Fin 1 => η.toZFSet) :=
        ⟨lset (η + 1), lset_mem_L hβ, mem_lset.2 h1⟩
      obtain ⟨y, hy, h4⟩ := h2.2 h3
      obtain ⟨β', hβ', h5⟩ := L_sub hy (show η.toZFSet ∈ y from h4)
      have h6 := ord_mem_L.1 h5
      exact absurd (Order.lt_add_one_iff.1 hβ') (not_le.2 h6)
    · exact hl
  · intro n φ _ p hp a ha H
    let f : Fin (n + 2) → Fin (n + 4) :=
      Fin.cons 0 (Fin.cons 1 (fun i : Fin n => i.succ.succ.succ.succ))
    have hf : ∀ (y x b : ZFSet.{0}), (Fin.cons y (Fin.cons x (Fin.cons b (Fin.cons a p : Fin (n+1) → ZFSet.{0}) : Fin (n+2) → ZFSet.{0}) : Fin (n+3) → ZFSet.{0}) : Fin (n+4) → ZFSet.{0}) ∘ f
        = Fin.cons y (Fin.cons x p) := by
      intro y x b
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      refine Fin.cases rfl (fun i => rfl) i
    let ψ : Fml (n + 1) := .ex (.ball 1 (.neg (.ball 1 (.neg (ren f φ)))))
    have hp' : ∀ i, (Fin.cons a p : Fin (n + 1) → ZFSet.{0}) i ∈ L β := by
      intro i
      refine Fin.cases ha (fun i => hp i) i
    have key : ∀ ζ, Sat (L ζ) ψ (Fin.cons a p) ↔ ∃ b ∈ L ζ, ∀ x ∈ L ζ, x ∈ a → ∃ y ∈ L ζ, y ∈ b ∧
        Sat (L ζ) φ (Fin.cons y (Fin.cons x p)) := by
      intro ζ
      simp only [ψ, Sat, sat_ren, hf]
      constructor
      · rintro ⟨b, hb, h1⟩
        refine ⟨b, hb, fun x hx hxa => ?_⟩
        by_contra h2
        exact h1 x hx hxa fun y hy hyb h3 => h2 ⟨y, hy, hyb, h3⟩
      · rintro ⟨b, hb, h1⟩
        refine ⟨b, hb, fun x hx hxa h2 => ?_⟩
        obtain ⟨y, hy, hyb, h3⟩ := h1 x hx hxa
        exact h2 y hy hyb h3
    refine (key β).1 ((h _ ψ _ hp').2 ((key δ).2 ⟨lset β, lset_mem_L hβ, fun x _ hxa => ?_⟩))
    have hx := L_trn β a ha x hxa
    obtain ⟨y, hy, h1⟩ := H x hx hxa
    refine ⟨y, L_mono hβ.le hy, mem_lset.2 hy, (h _ φ _ fun i => ?_).1 h1⟩
    refine Fin.cases hy (fun i => ?_) i
    exact Fin.cases hx (fun i => hp i) i

theorem sig1_up {X Y : Set ZFSet.{0}} (hX : Trn X) (hXY : X ⊆ Y) {N : ℕ} {φ : Fml N}
    (h : IsSigma1 φ) : ∀ v, (∀ i, v i ∈ X) → Sat X φ v → Sat Y φ v := by
  induction h with
  | delta0 h => exact fun v hv h1 => (delta0_abs hX hXY _ h v hv).1 h1
  | ex h ih =>
    rintro v hv ⟨x, hx, h1⟩
    exact ⟨x, hXY hx, ih _ (fun i => Fin.cases hx (fun i => hv i) i) h1⟩

end OMA.P323970

namespace OMA.P323970

theorem small_fml (N : ℕ) : Small.{0} (Fml N) := inferInstance

/-- bound for the levels of witnesses -/
theorem wit_bound (δ : Ordinal.{0}) : ∃ ζ, ∀ (N : ℕ) (φ : Fml (N + 1)) (v : Fin N → ZFSet.{0}),
    (∀ i, v i ∈ L δ) → (∃ x ∈ LL, Sat LL φ (Fin.cons x v)) → ∃ x ∈ L ζ, Sat LL φ (Fin.cons x v) := by
  classical
  let I : Type 1 := Σ N : ℕ, Fml (N + 1) × (Fin N → L δ)
  have hs : Small.{0} I := by
    have : ∀ N : ℕ, Small.{0} (Fml (N + 1) × (Fin N → L δ)) := fun N => inferInstance
    exact small_sigma _
  have h1 : ∀ i : I, ∃ ζ : Ordinal.{0}, (∃ x ∈ LL, Sat LL i.2.1 (Fin.cons x fun j => (i.2.2 j).1)) →
      ∃ x ∈ L ζ, Sat LL i.2.1 (Fin.cons x fun j => (i.2.2 j).1) := by
    intro i
    by_cases h : ∃ x ∈ LL, Sat LL i.2.1 (Fin.cons x fun j => (i.2.2 j).1)
    · obtain ⟨x, ⟨ζ, hx⟩, h2⟩ := h
      exact ⟨ζ, fun _ => ⟨x, hx, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using h1
  have hb : BddAbove (Set.range G) := Ordinal.bddAbove_of_small
  obtain ⟨ζ, hζ⟩ := hb
  refine ⟨ζ, fun N φ v hv h => ?_⟩
  obtain ⟨x, hx, h2⟩ := hG ⟨N, φ, fun j => ⟨v j, hv j⟩⟩ h
  exact ⟨x, L_mono (hζ ⟨_, rfl⟩) hx, h2⟩

theorem exists_reflect (β : Ordinal.{0}) : ∃ γ, β < γ ∧ IsSuccLimit γ ∧
    ∀ (N : ℕ) (φ : Fml N) (p : Fin N → ZFSet.{0}), (∀ i, p i ∈ L γ) →
      (Sat (L γ) φ p ↔ Sat LL φ p) := by
  choose F hF using wit_bound
  obtain ⟨γ, hγ, hl, hc⟩ := exists_closed F β
  refine ⟨γ, hγ, hl, fun N φ => ?_⟩
  induction φ with
  | mem i j => exact fun p _ => Iff.rfl
  | eq i j => exact fun p _ => Iff.rfl
  | neg φ ih => exact fun p hp => not_congr (ih p hp)
  | and φ ψ ih1 ih2 => exact fun p hp => and_congr (ih1 p hp) (ih2 p hp)
  | ball j φ ih =>
    intro p hp
    constructor
    · intro h x hx hxj
      have hx' := L_trn γ _ (hp j) x hxj
      exact (ih _ (fun i => Fin.cases hx' (fun i => hp i) i)).1 (h x hx' hxj)
    · intro h x hx hxj
      exact (ih _ (fun i => Fin.cases hx (fun i => hp i) i)).2 (h x (L_LL γ hx) hxj)
  | ex φ ih =>
    intro p hp
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, L_LL γ hx, (ih _ (fun i => Fin.cases hx (fun i => hp i) i)).1 h⟩
    · intro h
      obtain ⟨δ, hδ, h1⟩ := fin_level hl p hp
      obtain ⟨x, hx, h2⟩ := hF δ _ φ p h1 h
      have hx' := L_mono (hc δ hδ).le hx
      exact ⟨x, hx', (ih _ (fun i => Fin.cases hx' (fun i => hp i) i)).2 h2⟩

theorem one_add_lim {γ : Ordinal.{0}} (h : IsSuccLimit γ) : 1 + γ = γ :=
  Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit h)

theorem q1_exists : ∃ c, Q1R TL c := by
  obtain ⟨γ0, _, l0, e0⟩ := exists_reflect 0
  obtain ⟨γ1, h1, l1, e1⟩ := exists_reflect γ0
  obtain ⟨γ2, h2, l2, e2⟩ := exists_reflect γ1
  obtain ⟨γ3, h3, l3, e3⟩ := exists_reflect γ2
  have E : ∀ {γ}, γ < γ3 → IsSuccLimit γ → (∀ (N : ℕ) (φ : Fml N) (p : Fin N → ZFSet.{0}),
      (∀ i, p i ∈ L γ) → (Sat (L γ) φ p ↔ Sat LL φ p)) → Elem (1 + γ) (1 + γ3) := by
    intro γ hγ hl he N φ p hp
    rw [one_add_lim hl] at hp ⊢
    rw [one_add_lim l3]
    exact (he N φ p hp).trans (e3 N φ p fun i => L_mono hγ.le (hp i)).symm
  have h4 : γ3 < γ3 + 1 := Order.lt_add_one_iff.2 le_rfl
  have h5 : kk (γ3 + 1) < kk (γ3 + 1) + 1 := Order.lt_add_one_iff.2 le_rfl
  refine ⟨kk (γ3 + 1) + 1, kk (γ3 + 1), h5, ⟨_, rfl⟩, kk γ3, kk_lt.2 h4, ⟨_, rfl⟩,
    kk γ2, kk_lt.2 h3, ⟨⟨_, rfl⟩, elem_same h3 h4 h5 (E h3 l2 e2)⟩,
    kk γ1, kk_lt.2 h2, ⟨⟨_, rfl⟩, elem_same (h2.trans h3) h4 h5 (E (h2.trans h3) l1 e1)⟩,
    kk γ0, kk_lt.2 h1, ⟨_, rfl⟩, elem_same (h1.trans (h2.trans h3)) h4 h5
      (E (h1.trans (h2.trans h3)) l0 e0)⟩

/-- the least beta exists and there is a clockable ordinal above it -/
theorem beta_exists : ∃ β, Sigma1Elementary β (nextAdmissible (nextAdmissible β)) ∧
    ∃ t, Clockable t ∧ β ≤ t := by
  obtain ⟨ψ, hψ⟩ := BD.sent BD.q1R
  have hne : {c | Q1R TL c}.Nonempty := q1_exists
  have hc := csInf_mem hne
  have hm : ∀ c < sInf {c | Q1R TL c}, ¬ Q1R TL c := fun c h1 h2 => notMem_of_lt_csInf' h1 h2
  set c0 := sInf {c | Q1R TL c} with hc0
  obtain ⟨t, ht, hct, _⟩ := MT Phi ψ ((hψ _ _).2 hc) (fun c h1 h2 => hm c h1 ((hψ _ _).1 h2))
  obtain ⟨_, h1, ⟨ρ, rfl⟩, _, h2, ⟨ν, rfl⟩, _, h3, ⟨⟨ν2, rfl⟩, s2⟩, _, h4, ⟨⟨ν1, rfl⟩, s1⟩, _, h5,
    ⟨ν0, rfl⟩, s0⟩ := hc
  rw [kk_lt] at h2 h3 h4 h5
  have E2 := same_elem h3 h2 h1 s2
  have E1 := same_elem (h4.trans h3) h2 h1 s1
  have E0 := same_elem (h5.trans (h4.trans h3)) h2 h1 s0
  have pos : ∀ x : Ordinal.{0}, 0 < 1 + x := fun x => lt_of_lt_of_le one_pos le_self_add
  have lt1 : ∀ {x y : Ordinal.{0}}, x < y → 1 + x < 1 + y := fun h => by gcongr
  have A1 := elem_adm E1 (lt1 (h4.trans h3)) (pos _)
  have A2 := elem_adm E2 (lt1 h3) (pos _)
  have n1 : nextAdmissible (1 + ν0) ≤ 1 + ν1 := nextAdm_le A1 (lt1 h5)
  have n2 : nextAdmissible (nextAdmissible (1 + ν0)) ≤ 1 + ν2 :=
    nextAdm_le A2 (lt_of_le_of_lt n1 (lt1 h4))
  have n3 : 1 + ν0 < nextAdmissible (nextAdmissible (1 + ν0)) :=
    (nextAdm_spec _).2.trans (nextAdm_spec _).2
  have n4 : nextAdmissible (nextAdmissible (1 + ν0)) ≤ 1 + ν := n2.trans (lt1 h3).le
  refine ⟨1 + ν0, ⟨L_mono n3.le, fun N φ hφ p hp => ⟨sig1_up (L_trn _) (L_mono n3.le) hφ p hp,
    fun h => (E0 N φ p hp).2 (sig1_up (L_trn _) (L_mono n4) hφ p
      (fun i => L_mono n3.le (hp i)) h)⟩⟩, t, ht, ?_⟩
  have h6 : 1 + ν0 ≤ kk ν0 := by
    rw [← Ordinal.one_add_of_omega0_le (om_le_kk ν0)]
    gcongr
    exact kk_normal.strictMono.le_apply
  exact h6.trans (((kk_lt.2 (h5.trans (h4.trans (h3.trans h2)))).trans h1).le.trans hct)

end OMA.P323970

namespace OMA.P323970

/-- compiled code erases only the work registers -/
theorem comp_cl {d : ℕ} (φ : FO d) : ∀ q qy qn, ∀ I ∈ comp φ q qy qn, I.cl = true →
    d + 2 ≤ I.a := by
  induction φ with
  | lt i j =>
    intro q qy qn I hI h
    simp only [comp, List.mem_singleton] at hI
    subst hI; simp [cmpI] at h
  | tab i =>
    intro q qy qn I hI h
    simp only [comp, List.mem_singleton] at hI
    subst hI; simp [tstI] at h
  | dm z θ x y =>
    intro q qy qn I hI h
    simp only [comp, dmc, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp [cmpI, incI, clrI] at h ⊢ <;> omega
  | neg φ ih => exact fun q qy qn I hI h => ih _ _ _ I hI h
  | and φ ψ ih1 ih2 =>
    intro q qy qn I hI h
    simp only [comp, List.mem_append] at hI
    rcases hI with hI | hI
    · exact ih1 _ _ _ I hI h
    · exact ih2 _ _ _ I hI h
  | ex φ ih =>
    intro q qy qn I hI h
    simp only [comp, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | hI | rfl | rfl | rfl
    · simp [cmpI] at h
    · exact le_trans (by omega) (ih _ _ _ I hI h)
    · simp [incI] at h
    · simp [clrI]
    · simp [clrI]

/-- a tape which is never erased is monotone in time -/
theorem mk_mono {R : List Ins} {k N i : ℕ} (hi : i < k) (h : ∀ I ∈ R, I.cl = true → I.a ≠ i) :
    ∀ t s, s ≤ t → ∀ ξ, ((mk R k N).config s).tape ⟨i + 1, Nat.succ_lt_succ hi⟩ ξ = true →
      ((mk R k N).config t).tape ⟨i + 1, Nat.succ_lt_succ hi⟩ ξ = true := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro s hs ξ h1
    rcases eq_or_lt_of_le hs with rfl | hs
    · exact h1
    rcases ord_cases t with rfl | ⟨a, rfl⟩ | hl
    · exact absurd hs not_lt_bot
    · have h2 := ih a (Order.lt_add_one_iff.2 le_rfl) s (Order.lt_add_one_iff.1 hs) ξ h1
      rw [config_succ]
      by_cases hc : ((mk R k N).config a).state < (mk R k N).numStates
      · rw [step_tape hc]
        by_cases hξ : ξ = ((mk R k N).config a).head ⟨i + 1, Nat.succ_lt_succ hi⟩
        · rw [hξ] at h2 ⊢
          rw [Function.update_self]
          simp only
          split_ifs with g1 g2 g3
          · rfl
          · exact h2
          · exact h2
          · split
            · exact h2
            · rename_i I hI
              split_ifs with g4 g5 g6
              · exact absurd (Nat.succ_injective g5.2).symm (h I (List.mem_of_getElem? hI) g5.1)
              · exact h2
              · rfl
              · exact h2
        · rw [Function.update_of_ne hξ]; exact h2
      · have : (mk R k N).step ((mk R k N).config a) = (mk R k N).config a := by
          unfold Program.step; rw [if_neg hc]
        rw [this]; exact h2
    · rw [limit_tape hl]
      exact ⟨s, hs, fun s' h3 h4 => ih s' h3 s h4 ξ h1⟩

/-- the counter: number of levels below c -/
noncomputable def lc (c : Ordinal.{0}) : Ordinal.{0} := sInf {μ | c ≤ kk μ}

theorem lc_le {c μ : Ordinal.{0}} : lc c ≤ μ ↔ c ≤ kk μ := by
  have h : c ≤ kk (lc c) := csInf_mem (s := {μ | c ≤ kk μ}) ⟨c, kk_normal.strictMono.le_apply⟩
  exact ⟨fun h1 => h.trans (kk_le.2 h1), fun h1 => csInf_le' h1⟩

theorem lc_kk (ν : Ordinal.{0}) : lc (kk ν) = ν :=
  eq_of_forall_ge_iff fun μ => by rw [lc_le, kk_le]

theorem lc_self (c : Ordinal.{0}) : lc c ≤ c := lc_le.2 kk_normal.strictMono.le_apply

theorem lc_mono {c d : Ordinal.{0}} (h : c ≤ d) : lc c ≤ lc d :=
  lc_le.2 (h.trans (lc_le.1 le_rfl))

theorem lc_succ1 (ν : Ordinal.{0}) : lc (kk ν + 1) = lc (kk ν) + 1 :=
  eq_of_forall_ge_iff fun μ => by
    rw [lc_le, lc_kk, Order.add_one_le_iff, kk_lt, Order.add_one_le_iff]

theorem lc_succ2 {c : Ordinal.{0}} (h : ¬ ∃ ν, c = kk ν) : lc (c + 1) = lc c :=
  eq_of_forall_ge_iff fun μ => by
    rw [lc_le, lc_le, Order.add_one_le_iff]
    exact ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 fun h2 => h ⟨μ, h2⟩⟩

theorem lc_lim {l ξ : Ordinal.{0}} (hl : IsSuccLimit l) : ξ < lc l ↔ ∃ c < l, ξ < lc c := by
  constructor
  · intro h
    by_contra h1
    push Not at h1
    refine absurd h (not_lt.2 (lc_le.2 (not_lt.1 fun h2 => ?_)))
    have := lc_le.1 (h1 _ (lim_succ hl h2))
    exact absurd (Order.lt_add_one_iff.2 le_rfl) (not_lt.2 this)
  · rintro ⟨c, hc, h⟩
    exact h.trans_le (lc_mono hc.le)

def LevR (c : Ordinal.{0}) : Prop :=
  (∃ x < c, ¬ x < x) ∧ (∀ x < c, ∃ y < c, x < y) ∧ ∀ x < c, ∀ y < c, ∃ z < c, z = x * y

theorem levR_iff {c : Ordinal.{0}} : LevR c ↔ ∃ ν, c = kk ν := by
  rw [kk_char]
  constructor
  · rintro ⟨⟨x, hx, _⟩, h2, h3⟩
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rcases ord_cases c with rfl | ⟨a, rfl⟩ | hl
      · exact absurd hx not_lt_bot
      · obtain ⟨y, hy, h⟩ := h2 a (Order.lt_add_one_iff.2 le_rfl)
        exact absurd h (not_lt.2 (Order.lt_add_one_iff.1 hy))
      · exact hl
    · obtain ⟨z, hz, rfl⟩ := h3 x hx y hy
      exact hz
  · rintro ⟨h1, h2⟩
    exact ⟨⟨0, lim_pos h1, lt_irrefl _⟩,
      fun x hx => ⟨x + 1, lim_succ h1 hx, Order.lt_add_one_iff.2 le_rfl⟩,
      fun x hx y hy => ⟨x * y, h2 x hx y hy, rfl⟩⟩

theorem BD.levR : BD (fun _ c (_ : Empty → Ordinal.{0}) => LevR c) := by
  unfold LevR
  refine BD.and (BD.ex (R := fun _ _ x _ => ¬ x < x) (BD.lt _ _).not)
    (BD.and (BD.all (R := fun _ c x _ => ∃ y < c, x < y)
      (BD.ex (R := fun _ _ y v => v none < y) (BD.lt _ _)))
    (BD.all (R := fun _ c x _ => ∀ y < c, ∃ z < c, z = x * y)
      (BD.all (R := fun _ c y v => ∃ z < c, z = v none * y)
        (BD.ex (R := fun _ _ z v => z = v (some none) * v none) (BD.mulr _ _ _)))))

theorem chi_exists : ∃ χ : FO 1, ∀ T c v, FSat T c χ v ↔ ∃ ν, c = kk ν := by
  obtain ⟨φ, hφ⟩ := BD.levR 1 Empty.elim
  exact ⟨φ, fun T c v => (hφ T c v (fun i => i.elim)).trans levR_iff⟩

def cntR (χ : FO 1) : List Ins :=
  comp χ 0 (flen χ) (flen χ + 1) ++ [incI 2 (flen χ + 1), incI 1 0]

noncomputable def cntB (c : Ordinal.{0}) : Tp := reg ∅ c (xt (fun _ : Fin 1 => lc c))

theorem xt1_upd (x y : Ordinal.{0}) :
    Function.update (xt (fun _ : Fin 1 => x)) 0 y = xt (fun _ : Fin 1 => y) := by
  funext j
  rcases j with _ | j
  · simp [xt]
  · rw [Function.update_of_ne (by omega), xt_out _ (by omega), xt_out _ (by omega)]

theorem xt1_zero (x : Ordinal.{0}) : xt (fun _ : Fin 1 => x) 0 = x := by simp [xt]

theorem cnt_step {χ : FO 1} (hχ : ∀ T c v, FSat T c χ v ↔ ∃ ν, c = kk ν) (c0 : Ordinal.{0}) :
    ∃ D, Sm c0 D ∧ ∀ k N, Ok (cntR χ) k N → ∀ c ≤ c0,
      Go (cntR χ) k N 0 (cntB c) D (0, cntB c) (0, cntB (c + 1)) := by
  obtain ⟨D, hD, H⟩ := comp_ok c0 χ
  refine ⟨D + (D1 c0 + D1 c0), hD.add (sm_D1.add sm_D1), fun k N hO c hc => ?_⟩
  have hA : At (cntR χ) 0 (cntR χ) := fun i I hi => by rwa [zero_add]
  have hA1 := At.left hA
  have hA2 := At.right hA
  rw [comp_len, zero_add] at hA2
  have i1 := hA2.hd
  have i2 := hA2.tl.hd
  have g := H _ k N hO 0 _ _ 0 hA1 le_rfl (Nat.zero_le _) (Nat.zero_le _) ∅ c hc
    (fun _ => lc c) (fun _ => lc_self c)
  rw [hχ] at g
  have last : ∀ x, lc c ≤ x → lc (c + 1) = x →
      Go (cntR χ) k N 0 (cntB c) (D1 c0) (flen χ + 1, reg ∅ c (xt (fun _ : Fin 1 => x)))
        (0, cntB (c + 1)) := by
    intro x hx e
    have g3 := Go.inc (W := cntB c) (D := D1 c0) (lo := 0) hO i2 (Nat.zero_le _) (Nat.zero_le _)
        (A := reg ∅ c (xt (fun _ : Fin 1 => x))) (x := c) rfl (reg_mono (fun j => by
          rcases j with _ | j
          · rw [xt1_zero, xt1_zero]; exact hx
          · rw [xt_out _ (by omega), xt_out _ (by omega)])) (hbD _ hc)
    have e2 : Function.update (reg ∅ c (xt (fun _ : Fin 1 => x))) 1 (Set.Iio (c + 1)) =
        cntB (c + 1) := by
      unfold cntB
      rw [e]
      funext i
      rcases i with _ | _ | i
      · rw [Function.update_of_ne (by omega)]; rfl
      · simp [reg]
      · rw [Function.update_of_ne (by omega)]; rfl
    rw [e2] at g3
    exact g3
  by_cases h : ∃ ν, c = kk ν
  · refine (Go.trans (g.1 h) (Go.trans (rinc (D := D1 c0) (j := 0) hO i1 (Nat.zero_le _)
      (Nat.zero_le _) (fun _ => le_rfl) (hbD _ ?_) (xt1_upd _ _)) (last _ ?_ ?_)))
    · rw [xt1_zero]; exact (lc_self c).trans hc
    · rw [xt1_zero]; exact le_self_add
    · obtain ⟨ν, rfl⟩ := h
      rw [xt1_zero]; exact lc_succ1 ν
  · exact (Go.trans (g.2 h) (last _ le_rfl (lc_succ2 h))).mono le_rfl (fun _ => subset_rfl)
      (by gcongr; exact le_self_add)

theorem cnt_reach {χ : FO 1} (hχ : ∀ T c v, FSat T c χ v ↔ ∃ ν, c = kk ν) {k N : ℕ}
    (hO : Ok (cntR χ) k N) (c0 : Ordinal.{0}) :
    ∃ t, (∀ γ, Admissible γ → Ordinal.omega0 < γ → c0 < γ → t < γ) ∧
      En 1 0 (cntB c0) ((mk (cntR χ) k N).config t) := by
  obtain ⟨D, hD, H⟩ := cnt_step hχ c0
  have hB0 : (fun _ => ∅ : Tp) = cntB 0 := by
    funext i
    rcases i with _ | _ | i
    · rfl
    · simp [cntB, reg]
    · have h0 : lc 0 = 0 := le_antisymm (lc_self 0) bot_le
      rcases i with _ | i
      · simp [cntB, reg, xt1_zero, h0]
      · simp [cntB, reg, xt_out]
  have hin := en_init (cntR χ) k N
  rw [hB0] at hin
  obtain ⟨t, _, h2, h3, _⟩ := loop_reach (B := cntB) (L := 0) (N0 := c0)
    (fun c hc => H k N hO c hc.le) (by
      intro l _ hl i ξ
      rcases i with _ | _ | _ | i
      · constructor
        · intro h; exact absurd h (Set.notMem_empty ξ)
        · rintro ⟨_, _, h⟩; exact absurd h (Set.notMem_empty ξ)
      · constructor
        · intro h2; exact ⟨ξ + 1, lim_succ hl h2, lt_add_one ξ⟩
        · rintro ⟨μ, h1, h3⟩; exact lt_trans h3 h1
      · simp only [cntB, reg, Nat.zero_add, Nat.add_eq, xt1_zero, Set.mem_Iio]
        exact lc_lim hl
      · simp only [cntB, reg, Set.mem_Iio]
        rw [xt_out _ (by omega)]
        constructor
        · intro h; exact absurd h not_lt_bot
        · rintro ⟨_, _, h⟩
          rw [xt_out _ (by omega)] at h
          exact absurd h not_lt_bot) (by
      intro μ ν h1 _ i
      rcases i with _ | _ | _ | i
      · exact subset_rfl
      · exact Set.Iio_subset_Iio h1
      · refine Set.Iio_subset_Iio ?_
        rw [xt1_zero, xt1_zero]; exact lc_mono h1
      · refine Set.Iio_subset_Iio ?_
        rw [xt_out _ (by omega)]; exact bot_le) hin
  refine ⟨t, fun γ hγ h1 h4 => lt_of_le_of_lt h2 ?_, h3⟩
  exact (Sm.one.add (hD.mul Sm.self)) γ hγ h1 h4

theorem kk_succ_pow (μ : Ordinal.{0}) {b : Ordinal.{0}} (h : ∀ n : ℕ, kk μ ^ n < b) :
    kk (μ + 1) ≤ b := by
  have e : kk (μ + 1) = kk μ ^ Ordinal.omega0 := by
    unfold kk
    rw [← Ordinal.opow_mul, ← Ordinal.opow_succ]; rfl
  rw [e, Ordinal.opow_le_of_isSuccLimit (kk_pos μ).ne' Ordinal.isSuccLimit_omega0]
  intro x hx
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
  rw [Ordinal.opow_natCast]
  exact (h n).le

theorem adm_kk {γ ν : Ordinal.{0}} (hγ : Admissible γ) (hω : Ordinal.omega0 < γ) (hν : ν < γ) :
    kk ν < γ := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    have ih' : ∀ μ < ν, kk μ < γ := fun μ h => ih μ h (h.trans hν)
    rcases ord_cases ν with rfl | ⟨μ, rfl⟩ | hl
    · rw [kk_zero]; exact hω
    · obtain ⟨b, hb, h2⟩ := adm_pow hγ hω
        (Ordinal.one_lt_omega0.trans_le (om_le_kk μ)) (ih' μ (Order.lt_add_one_iff.2 le_rfl))
      exact lt_of_le_of_lt (kk_succ_pow μ h2) hb
    · by_contra hge
      obtain ⟨χ, hχ⟩ := chi_exists
      obtain ⟨k, N, hO⟩ := ok_exists (cntR χ)
      have hm1 : incI 2 (flen χ + 1) ∈ cntR χ := by simp [cntR]
      have hk : 2 < k := (hO.2.2 _ hm1).1
      have hcl : ∀ I ∈ cntR χ, I.cl = true → I.a ≠ 2 := by
        intro I hI h
        simp only [cntR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hI
        rcases hI with hI | rfl | rfl
        · have := comp_cl χ _ _ _ I hI h; omega
        · simp [incI] at h
        · simp [incI] at h
      have hmono := mk_mono (R := cntR χ) (N := N) hk hcl
      obtain ⟨b, hb, h1⟩ := run_bound (P := mk (cntR χ) k N) hγ ⟨3, Nat.succ_lt_succ hk⟩
        (t0 := 0) (lt_of_le_of_lt bot_le hω) hν (by
          intro ν' hν'
          obtain ⟨t, ht, h2⟩ := cnt_reach hχ hO (kk ν')
          refine ⟨t, ht γ hγ hω (ih' ν' hν'), bot_le, fun ξ hξ => ?_⟩
          refine (h2.2.2.2 2 hk ξ).2 ?_
          simp only [cntB, reg, xt1_zero, lc_kk, Set.mem_Iio]
          exact hξ)
      obtain ⟨ξ0, h3, h4⟩ := (kk_normal.lt_iff_exists_lt hl).1 (hb.trans_le (not_lt.1 hge))
      obtain ⟨t, ht, _, h5⟩ := h1 (ξ0 + 1) (lim_succ hl h3)
      obtain ⟨t', _, h6⟩ := cnt_reach hχ hO (kk ξ0)
      have h7 : kk ξ0 ≤ t' := by
        by_contra hlt
        have := (h6.2.2.2 1 (by omega) t').2 (not_le.1 hlt)
        exact lt_irrefl _ (tape_lt _ _ _ this)
      have h8 := hmono t' t (ht.trans (h4.trans_le h7)).le ξ0 (h5 ξ0 (Order.lt_add_one_iff.2 le_rfl))
      have h9 := (h6.2.2.2 2 hk ξ0).1 h8
      simp only [cntB, reg, xt1_zero, lc_kk, Set.mem_Iio] at h9
      exact lt_irrefl _ h9

end OMA.P323970

namespace OMA.P323970

theorem BD.comap' {ι κ : Type} {R : Set Ordinal.{0} → Ordinal.{0} → (ι → Ordinal.{0}) → Prop}
    (h : BD R) (f : ι → κ) : BD (fun T c (v : κ → Ordinal.{0}) => R T c (fun i => v (f i))) := by
  intro d g
  obtain ⟨φ, hφ⟩ := h d (fun i => g (f i))
  exact ⟨φ, fun T c v hv => hφ T c v (fun i => hv (f i))⟩

theorem snoc_comp {ι : Type} {d : ℕ} (g : Fin d → ι) (v : Option ι → Ordinal.{0}) :
    (Fin.snoc (fun i => v (some (g i))) (v none) : Fin (d + 1) → Ordinal.{0}) =
      fun i => v ((Fin.snoc (fun i => some (g i)) none : Fin (d + 1) → Option ι) i) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

/-- truth in an initial segment is definable -/
theorem BD.relz {d : ℕ} (φ : FO d) : ∀ {ι : Type} (z : ι) (g : Fin d → ι),
    BD (fun T _ (v : ι → Ordinal.{0}) => FSat T (v z) φ (fun i => v (g i))) := by
  induction φ with
  | lt i j => intro ι z g; exact BD.lt (g i) (g j)
  | tab i => intro ι z g; exact BD.tab (g i)
  | dm a b c d => intro ι z g; exact BD.dm _ _ _ _
  | neg φ ih => intro ι z g; exact (ih z g).not
  | and φ ψ ih1 ih2 => intro ι z g; exact (ih1 z g).and (ih2 z g)
  | ex φ ih =>
    intro ι z g
    refine BD.bex z (R := fun T c y v => FSat T (v z) φ (Fin.snoc (fun i => v (g i)) y)) ?_
    refine (ih (some z) (Fin.snoc (fun i => some (g i)) none)).congr fun T c v _ => ?_
    rw [snoc_comp g v]

theorem BD.self {d : ℕ} (φ : FO d) : ∀ {ι : Type} (g : Fin d → ι),
    BD (fun T c (v : ι → Ordinal.{0}) => FSat T c φ (fun i => v (g i))) := by
  induction φ with
  | lt i j => intro ι g; exact BD.lt (g i) (g j)
  | tab i => intro ι g; exact BD.tab (g i)
  | dm a b c d => intro ι g; exact BD.dm _ _ _ _
  | neg φ ih => intro ι g; exact (ih g).not
  | and φ ψ ih1 ih2 => intro ι g; exact (ih1 g).and (ih2 g)
  | ex φ ih =>
    intro ι g
    refine BD.ex (R := fun T c y v => FSat T c φ (Fin.snoc (fun i => v (g i)) y)) ?_
    refine (ih (Fin.snoc (fun i => some (g i)) none)).congr fun T c v _ => ?_
    rw [snoc_comp g v]

/-- parameter-free definable elements of M_c -/
def Df (c y : Ordinal.{0}) : Prop :=
  y < c ∧ ∃ δ : FO 1, ∀ y' < c, (FSat TL c δ (fun _ => y') ↔ y' = y)

theorem elim_params {c : Ordinal.{0}} : ∀ (n : ℕ)
    (R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (Fin n → Ordinal.{0}) → Prop)
    (_ : BD (fun T c (w : Option (Fin n) → Ordinal.{0}) => R T c (w none) (fun i => w (some i))))
    (p : Fin n → Ordinal.{0}) (_ : ∀ i, Df c (p i)),
    ∃ δ : FO 1, ∀ y' < c, (FSat TL c δ (fun _ => y') ↔ R TL c y' p) := by
  intro n
  induction n with
  | zero =>
    intro R hR p hp
    obtain ⟨φ, hφ⟩ := hR 1 (fun _ => 0)
    refine ⟨φ, fun y hy => ?_⟩
    rw [hφ TL c (fun _ => y) (fun _ => hy)]
    have : p = fun _ => y := by funext i; exact i.elim0
    rw [this]
  | succ n ih =>
    intro R hR p hp
    obtain ⟨h0, δ0, hδ⟩ := hp 0
    have hR' : BD (fun T c (w : Option (Fin n) → Ordinal.{0}) => ∃ z < c, FSat T c δ0 (fun _ => z) ∧
        R T c (w none) (Fin.cons z (fun i => w (some i)))) := by
      refine BD.ex (R := fun T c z w => FSat T c δ0 (fun _ => z) ∧
        R T c (w none) (Fin.cons z (fun i => w (some i)))) ?_
      refine BD.and (BD.self δ0 (fun _ => none)) ?_
      refine (hR.comap' (fun o : Option (Fin (n + 1)) => match o with
        | none => some none
        | some i => (Fin.cons none (fun i => some (some i)) : Fin (n + 1) →
            Option (Option (Fin n))) i)).congr fun T c v _ => ?_
      have : (Fin.cons (v none) (fun i => v (some (some i))) : Fin (n + 1) → Ordinal.{0}) =
          fun i => v ((Fin.cons none (fun i => some (some i)) : Fin (n + 1) →
            Option (Option (Fin n))) i) := by
        funext i
        exact Fin.cases rfl (fun i => rfl) i
      rw [this]
    obtain ⟨δ, h1⟩ := ih (fun T c y q => ∃ z < c, FSat T c δ0 (fun _ => z) ∧
        R T c y (Fin.cons z q)) hR' (fun i => p i.succ) (fun i => hp i.succ)
    refine ⟨δ, fun y hy => (h1 y hy).trans ?_⟩
    have e : (Fin.cons (p 0) (fun i => p i.succ) : Fin (n + 1) → Ordinal.{0}) = p := by
      funext i
      exact Fin.cases rfl (fun i => rfl) i
    constructor
    · rintro ⟨z, hz, h2, h3⟩
      rw [(hδ z hz).1 h2, e] at h3
      exact h3
    · intro h
      exact ⟨p 0, h0, (hδ _ h0).2 rfl, by rw [e]; exact h⟩

theorem df_uniq {c : Ordinal.{0}} {n : ℕ}
    (R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (Fin n → Ordinal.{0}) → Prop)
    (hR : BD (fun T c (w : Option (Fin n) → Ordinal.{0}) => R T c (w none) (fun i => w (some i))))
    (p : Fin n → Ordinal.{0}) (hp : ∀ i, Df c (p i)) {y : Ordinal.{0}} (hy : y < c)
    (h : ∀ y' < c, (R TL c y' p ↔ y' = y)) : Df c y := by
  obtain ⟨δ, h1⟩ := elim_params n R hR p hp
  exact ⟨hy, δ, fun y' hy' => (h1 y' hy').trans (h y' hy')⟩

theorem df_least {c : Ordinal.{0}} {n : ℕ}
    (R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → (Fin n → Ordinal.{0}) → Prop)
    (hR : BD (fun T c (w : Option (Fin n) → Ordinal.{0}) => R T c (w none) (fun i => w (some i))))
    (p : Fin n → Ordinal.{0}) (hp : ∀ i, Df c (p i)) (h : ∃ y < c, R TL c y p) :
    ∃ y, Df c y ∧ R TL c y p := by
  have hne : {y | y < c ∧ R TL c y p}.Nonempty := h
  have h1 := csInf_mem hne
  set y := sInf {y | y < c ∧ R TL c y p} with hy
  refine ⟨y, df_uniq (fun T c y p => R T c y p ∧ ∀ z < y, ¬ R T c z p) ?_ p hp h1.1
    fun y' hy' => ?_, h1.2⟩
  · refine hR.and (BD.ball none (R := fun T c z w => ¬ R T c z (fun i => w (some i))) ?_)
    exact (hR.comap' (fun o : Option (Fin n) => match o with
        | none => none
        | some i => some (some i))).not
  · constructor
    · rintro ⟨h2, h3⟩
      rcases lt_trichotomy y' y with h4 | h4 | h4
      · exact absurd (csInf_le' (s := {y | y < c ∧ R TL c y p}) ⟨hy', h2⟩) (not_le.2 h4)
      · exact h4
      · exact absurd h1.2 (h3 y h4)
    · rintro rfl
      exact ⟨h1.2, fun z hz h2 => absurd
        (csInf_le' (s := {y | y < c ∧ R TL c y p}) ⟨hz.trans h1.1, h2⟩) (not_le.2 hz)⟩

end OMA.P323970

namespace OMA.P323970

theorem dm_uniq {θ x y x' y' : Ordinal.{0}} (h1 : y < θ) (h2 : y' < θ)
    (h : θ * x + y = θ * x' + y') : x = x' ∧ y = y' := by
  have a := dm_div (x := x) h1
  have b := dm_mod (x := x) h1
  rw [h, dm_div h2] at a
  rw [h, dm_mod h2] at b
  exact ⟨a.symm, b.symm⟩

/-- collapse of the definable elements -/
structure Col (c b : Ordinal.{0}) (e : Ordinal.{0} → Ordinal.{0}) : Prop where
  mono : StrictMono e
  top : e b = c
  mem : ∀ z < b, Df c (e z)
  surj : ∀ y, Df c y → ∃ z < b, e z = y

theorem col_exists (c : Ordinal.{0}) : ∃ b e, Col c b e := by
  let S : Set Ordinal.{0} := {y | Df c y ∨ c ≤ y}
  have hS : ¬ BddAbove S := by
    rintro ⟨b, hb⟩
    have h1 : max b c + 1 ∈ S := Or.inr ((le_max_right b c).trans le_self_add)
    have h2 := (hb h1).trans (le_max_left b c)
    exact absurd (Order.lt_add_one_iff.2 le_rfl) (not_lt.2 h2)
  have hm := Ordinal.enumOrd_strictMono hS
  obtain ⟨b, hb⟩ := Ordinal.enumOrd_surjective hS (show c ∈ S from Or.inr le_rfl)
  refine ⟨b, Ordinal.enumOrd S, hm, hb, fun z hz => ?_, fun y hy => ?_⟩
  · have h1 : Ordinal.enumOrd S z ∈ S := Ordinal.enumOrd_mem hS z
    have h2 := hm hz
    rw [hb] at h2
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h2 (not_lt.2 h1)
  · obtain ⟨z, hz⟩ := Ordinal.enumOrd_surjective hS (show y ∈ S from Or.inl hy)
    refine ⟨z, ?_, hz⟩
    have := hy.1
    rw [← hz, ← hb] at this
    exact hm.lt_iff_lt.1 this

theorem df_quot {c z θ x y : Ordinal.{0}} (hz : Df c z) (hθ : Df c θ) (h : y < θ)
    (e : z = θ * x + y) (hx : x < c) (hy : y < c) : Df c x ∧ Df c y := by
  have hp : ∀ i, Df c ((![z, θ] : Fin 2 → Ordinal.{0}) i) := by
    intro i; fin_cases i
    · exact hz
    · exact hθ
  constructor
  · refine df_uniq (fun _ c x p => ∃ y < c, y < p 1 ∧ p 0 = p 1 * x + y)
      (BD.ex (R := fun _ _ y w => y < w (some 1) ∧ w (some 0) = w (some 1) * w none + y)
        (BD.dm _ _ _ _)) ![z, θ] hp hx fun x' hx' => ?_
    constructor
    · rintro ⟨y', _, h1, h2⟩
      change y' < θ at h1
      change z = θ * x' + y' at h2
      exact (dm_uniq h1 h (h2.symm.trans e)).1
    · rintro rfl
      exact ⟨y, hy, h, e⟩
  · refine df_uniq (fun _ c y p => ∃ x < c, y < p 1 ∧ p 0 = p 1 * x + y)
      (BD.ex (R := fun _ _ x w => w none < w (some 1) ∧ w (some 0) = w (some 1) * x + w none)
        (BD.dm _ _ _ _)) ![z, θ] hp hy fun y' hy' => ?_
    constructor
    · rintro ⟨x', _, h1, h2⟩
      change y' < θ at h1
      change z = θ * x' + y' at h2
      exact (dm_uniq h1 h (h2.symm.trans e)).2
    · rintro rfl
      exact ⟨x, hx, h, e⟩

theorem df_comb {c θ x y : Ordinal.{0}} (hθ : Df c θ) (hx : Df c x) (hy : Df c y) (h : y < θ)
    (hc : θ * x + y < c) : Df c (θ * x + y) := by
  have hp : ∀ i, Df c ((![θ, x, y] : Fin 3 → Ordinal.{0}) i) := by
    intro i; fin_cases i
    · exact hθ
    · exact hx
    · exact hy
  refine df_uniq (fun _ _ z p => p 2 < p 0 ∧ z = p 0 * p 1 + p 2) (BD.dm _ _ _ _) ![θ, x, y] hp hc
    fun z _ => ?_
  change (y < θ ∧ z = θ * x + y) ↔ _
  exact ⟨fun h => h.2, fun h1 => ⟨h, h1⟩⟩

section col
variable {c b : Ordinal.{0}} {e : Ordinal.{0} → Ordinal.{0}}

theorem col_lt (H : Col c b e) {z : Ordinal.{0}} (h : z < b) : e z < c := by
  rw [← H.top]; exact H.mono h

theorem col_g (H : Col c b e) {θ : Ordinal.{0}} (hθ : θ < b) (h0 : 0 < θ) (z : Ordinal.{0}) :
    z < b → ∃ x < b, ∃ y < θ, e z = e θ * e x + e y ∧ z = θ * x + y := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hz
    have hθ' : 0 < e θ := lt_of_le_of_lt bot_le (H.mono h0)
    have hzc := col_lt H hz
    have h1 : e z = e θ * (e z / e θ) + e z % e θ := (Ordinal.div_add_mod _ _).symm
    have h2 : e z % e θ < e θ := Ordinal.mod_lt _ hθ'.ne'
    have h3 : e z / e θ ≤ e z := by
      calc e z / e θ ≤ e θ * (e z / e θ) := by
            simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hθ') (e z / e θ)
        _ ≤ e θ * (e z / e θ) + e z % e θ := le_self_add
        _ = e z := h1.symm
    obtain ⟨dx, dy⟩ := df_quot (H.mem z hz) (H.mem θ hθ) h2 h1 (lt_of_le_of_lt h3 hzc)
      (h2.trans (col_lt H hθ))
    obtain ⟨x, hx, ex⟩ := H.surj _ dx
    obtain ⟨y, hy, ey⟩ := H.surj _ dy
    rw [← ex, ← ey] at h1
    rw [← ey] at h2
    have hyθ := H.mono.lt_iff_lt.1 h2
    refine ⟨x, hx, y, hyθ, h1, ?_⟩
    rcases lt_trichotomy z (θ * x + y) with h4 | h4 | h4
    · exfalso
      have h5 : z = θ * (z / θ) + z % θ := (Ordinal.div_add_mod _ _).symm
      have h6 : z % θ < θ := Ordinal.mod_lt _ h0.ne'
      set x2 := z / θ
      set y2 := z % θ
      have h7 : x2 ≤ x ∧ e θ * e x2 + e y2 < e θ * e x + e y := by
        rcases lt_trichotomy x2 x with h8 | h8 | h8
        · exact ⟨h8.le, dm_lt (H.mono h6) (H.mono h8)⟩
        · refine ⟨h8.le, ?_⟩
          rw [h8]
          rw [h5, h8] at h4
          have := (add_lt_add_iff_left _).1 h4
          exact (add_lt_add_iff_left _).2 (H.mono this)
        · exact absurd (dm_lt (y' := y2) hyθ h8) (by rw [← h5]; exact not_lt.2 h4.le)
      have hx2 := lt_of_le_of_lt h7.1 hx
      have hy2 := h6.trans hθ
      have hW : e θ * e x2 + e y2 < c := by
        refine h7.2.trans ?_
        rw [← h1]; exact hzc
      obtain ⟨w, hw, ew⟩ := H.surj _ (df_comb (H.mem θ hθ) (H.mem _ hx2) (H.mem _ hy2)
        (H.mono h6) hW)
      have hwz : w < z := by
        refine H.mono.lt_iff_lt.1 ?_
        rw [ew, h1]; exact h7.2
      obtain ⟨x3, hx3, y3, hy3, h8, h9⟩ := ih w hwz hw
      obtain ⟨h10, h11⟩ := dm_uniq (H.mono h6) (H.mono hy3) (ew.symm.trans h8)
      have h12 := H.mono.injective h10
      have h13 := H.mono.injective h11
      rw [← h12, ← h13, ← h5] at h9
      exact absurd h9 hwz.ne
    · exact h4
    · exfalso
      obtain ⟨x3, hx3, y3, hy3, h8, h9⟩ := ih _ h4 (h4.trans hz)
      obtain ⟨h10, h11⟩ := dm_uniq hyθ hy3 h9
      rw [← h10, ← h11, ← h1] at h8
      exact absurd (H.mono.injective h8) h4.ne

theorem col_dm (H : Col c b e) {z θ x y : Ordinal.{0}} (hz : z < b) (hθ : θ < b) :
    (y < θ ∧ z = θ * x + y) ↔ (e y < e θ ∧ e z = e θ * e x + e y) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x1, _, y1, hy1, h3, h4⟩ := col_g H hθ (lt_of_le_of_lt bot_le h1) z hz
    obtain ⟨rfl, rfl⟩ := dm_uniq h1 hy1 (h2.symm.trans h4)
    exact ⟨H.mono h1, h3⟩
  · rintro ⟨h1, h2⟩
    have h1' := H.mono.lt_iff_lt.1 h1
    obtain ⟨x1, _, y1, hy1, h3, h4⟩ := col_g H hθ (lt_of_le_of_lt bot_le h1') z hz
    obtain ⟨h5, h6⟩ := dm_uniq h1 (H.mono hy1) (h2.symm.trans h3)
    rw [H.mono.injective h5, H.mono.injective h6]
    exact ⟨hy1, h4⟩

theorem col_sat (H : Col c b e) {d : ℕ} (φ : FO d) : ∀ v : Fin d → Ordinal.{0}, (∀ i, v i < b) →
    (FSat (e ⁻¹' TL) b φ v ↔ FSat TL c φ (fun i => e (v i))) := by
  induction φ with
  | lt i j => intro v hv; exact H.mono.lt_iff_lt.symm
  | tab i => intro v hv; exact Iff.rfl
  | dm z θ x y => intro v hv; exact col_dm H (hv z) (hv θ)
  | neg φ ih => intro v hv; exact not_congr (ih v hv)
  | and φ ψ ih1 ih2 => intro v hv; exact and_congr (ih1 v hv) (ih2 v hv)
  | @ex d φ ih =>
    intro v hv
    have hs : ∀ y, (fun i => e ((Fin.snoc v y : Fin (d + 1) → Ordinal.{0}) i)) =
        (Fin.snoc (fun i => e (v i)) (e y) : Fin (d + 1) → Ordinal.{0}) := by
      intro y; funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp
    have hv' : ∀ y < b, ∀ i, (Fin.snoc v y : Fin (d + 1) → Ordinal.{0}) i < b := by
      intro y hy i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hy
      · simpa using hv i
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨e y, col_lt H hy, ?_⟩
      rw [← hs]
      exact (ih _ (hv' y hy)).1 h
    · intro h
      obtain ⟨y, hy, h1⟩ := df_least (n := d) (fun T c y p => FSat T c φ (Fin.snoc p y)) (by
        refine (BD.self φ (Fin.snoc (fun i => some i) none : Fin (d + 1) → Option (Fin d))).congr
          fun T c w _ => ?_
        rw [snoc_comp (fun i => i) w]) (fun i => e (v i)) (fun i => H.mem _ (hv i)) h
      obtain ⟨z, hz, rfl⟩ := H.surj y hy
      rw [← hs] at h1
      exact ⟨z, hz, (ih _ (hv' z hz)).2 h1⟩

theorem col_tl (H : Col c b e) (z : Ordinal.{0}) : z < b → (z ∈ TL ↔ e z ∈ TL) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hz
    obtain ⟨φ, hφ⟩ := BD.relz Phi (ι := Fin 1) 0 Fin.elim0 1 (fun i => i)
    have e0 : ∀ a : Ordinal.{0}, (fun _ : Fin 0 => a) = Fin.elim0 := by
      intro a; funext i; exact i.elim0
    have e1 : TL ∩ Set.Iio z = (e ⁻¹' TL) ∩ Set.Iio z := by
      ext w
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(ih w h2 (lt_trans h2 hz)).1 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(ih w h2 (lt_trans h2 hz)).2 h1, h2⟩
    have h1 := hφ (e ⁻¹' TL) b (fun _ => z) (fun _ => hz)
    have h2 := hφ TL c (fun _ => e z) (fun _ => col_lt H hz)
    have h3 := col_sat H φ (fun _ => z) (fun _ => hz)
    rw [h1, h2] at h3
    simp only [e0] at h3
    have h4 : z ∈ TL ↔ FSat TL z Phi Fin.elim0 := mem_TT (Φ := Phi)
    have h5 : e z ∈ TL ↔ FSat TL (e z) Phi Fin.elim0 := mem_TT (Φ := Phi)
    rw [h4, h5, ← h3, ← fsat_cut TL z Phi _ (fun i => i.elim0), e1,
      fsat_cut (e ⁻¹' TL) z Phi _ (fun i => i.elim0)]

theorem col_sat' (H : Col c b e) {d : ℕ} (φ : FO d) (v : Fin d → Ordinal.{0}) (hv : ∀ i, v i < b) :
    FSat TL b φ v ↔ FSat TL c φ (fun i => e (v i)) := by
  rw [← col_sat H φ v hv, ← fsat_cut TL b φ v hv, ← fsat_cut (e ⁻¹' TL) b φ v hv]
  have : TL ∩ Set.Iio b = (e ⁻¹' TL) ∩ Set.Iio b := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(col_tl H w h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(col_tl H w h2).2 h1, h2⟩
  rw [this]

end col

/-- every ordinal below the least c with M_c ⊨ Q is definable in M_c -/
theorem PD {c : Ordinal.{0}} {Q : FO 0} (hQ : FSat TL c Q Fin.elim0)
    (hmin : ∀ c' < c, ¬ FSat TL c' Q Fin.elim0) : ∀ y < c, Df c y := by
  obtain ⟨b, e, H⟩ := col_exists c
  have h1 : FSat TL b Q Fin.elim0 := by
    rw [col_sat' H Q _ (fun i => i.elim0)]
    have : (fun i : Fin 0 => e (Fin.elim0 i)) = Fin.elim0 := by funext i; exact i.elim0
    rw [this]; exact hQ
  have h2 : b ≤ c := by rw [← H.top]; exact H.mono.le_apply
  have h3 : b = c := le_antisymm h2 (not_lt.1 fun h => hmin b h h1)
  subst h3
  intro y hy
  have h4 := H.mem y hy
  obtain ⟨h5, δ, hδ⟩ := h4
  have h6 := (hδ _ h5).2 rfl
  have h7 := (col_sat' H δ (fun _ => y) (fun _ => hy)).2 h6
  have h8 := (hδ y hy).1 h7
  rw [h8]
  exact ⟨h5, δ, hδ⟩

end OMA.P323970

namespace OMA.P323970

theorem one_add_le_kk (μ : Ordinal.{0}) : 1 + μ ≤ kk μ := by
  rw [← Ordinal.one_add_of_omega0_le (om_le_kk μ)]
  gcongr
  exact kk_normal.strictMono.le_apply

theorem BD.relz0 {ι : Type} (Q : FO 0) (z : ι) :
    BD (fun T _ (v : ι → Ordinal.{0}) => FSat T (v z) Q Fin.elim0) :=
  (BD.relz Q z Fin.elim0).congr fun T c v _ => by
    rw [show (fun i : Fin 0 => v (Fin.elim0 i)) = Fin.elim0 from funext fun i => i.elim0]

def LvR (m : ℕ) (T : Set Ordinal.{0}) (c u : Ordinal.{0}) : Prop :=
  ∃ k < c, IsK k ∧ ∃ n < c, n = cn m ∧ Tc T c k n u

theorem BD.lvR {ι : Type} (m : ℕ) (u : ι) : BD (fun T c v => LvR m T c (v u)) := by
  unfold LvR
  exact BD.ex (R := fun T c k v => IsK k ∧ ∃ n < c, n = cn m ∧ Tc T c k n (v u))
    (BD.and (BD.isK _) (BD.ex (R := fun T c n v => n = cn m ∧ Tc T c (v none) n (v (some u)))
      (BD.and (BD.cnr _ _) (BD.tc _ _ _))))

theorem lv_of {m : ℕ} {c u : Ordinal.{0}} (h : LvR m TL c u) :
    ∃ μ, kk μ < c ∧ u < kk μ ∧ Tv μ (cn m) u := by
  obtain ⟨_, h1, ⟨μ, rfl⟩, _, _, rfl, h2, _, h3⟩ := h
  exact ⟨μ, h1, h2, h3⟩

theorem lv_mk {m : ℕ} {μ u : Ordinal.{0}} (hu : u < kk μ) (h : Tv μ (cn m) u) :
    LvR m TL (kk (μ + 1)) u := by
  have h1 : kk μ < kk (μ + 1) := kk_lt.2 (Order.lt_add_one_iff.2 le_rfl)
  exact ⟨_, h1, ⟨μ, rfl⟩, _, cn_lt_kk _ _, rfl, hu, ad_lt (cn_lt_kk _ _) hu h1, h⟩

section gap
variable {a : Ordinal.{0}}

theorem app_spec (a : Ordinal.{0}) : Admissible (nextAdmissible (nextAdmissible a)) ∧
    a < nextAdmissible a ∧ nextAdmissible a < nextAdmissible (nextAdmissible a) ∧
    Ordinal.omega0 < nextAdmissible (nextAdmissible a) := by
  have h1 := nextAdm_spec a
  have h2 := nextAdm_spec (nextAdmissible a)
  exact ⟨h2.1, h1.2, h2.2, lt_of_le_of_lt (Ordinal.omega0_le_of_isSuccLimit h1.1.1) h2.2⟩

/-- truth below a++ reflects below a -/
theorem gHD (hNC : ∀ x, a ≤ x → x < nextAdmissible (nextAdmissible a) → ¬ Clockable x)
    (Q : FO 0) {c : Ordinal.{0}} (hc : c < nextAdmissible (nextAdmissible a))
    (h : FSat TL c Q Fin.elim0) :
    ∃ c0 < a, c0 ≤ c ∧ FSat TL c0 Q Fin.elim0 ∧ ∀ c' < c0, ¬ FSat TL c' Q Fin.elim0 := by
  have hne : {c | FSat TL c Q Fin.elim0}.Nonempty := ⟨c, h⟩
  have h1 := csInf_mem hne
  have h2 : ∀ c' < sInf {c | FSat TL c Q Fin.elim0}, ¬ FSat TL c' Q Fin.elim0 :=
    fun c' h1 h2 => notMem_of_lt_csInf' h1 h2
  have h3 : sInf {c | FSat TL c Q Fin.elim0} ≤ c := csInf_le' h
  obtain ⟨t, ht, h4, h5⟩ := MT Phi Q h1 h2
  obtain ⟨g1, _, _, g4⟩ := app_spec a
  have h6 := h5 _ g1 g4 (lt_of_le_of_lt h3 hc)
  refine ⟨_, ?_, h3, h1, h2⟩
  by_contra h7
  exact hNC t ((not_lt.1 h7).trans h4) h6 ht

theorem gHC (hNC : ∀ x, a ≤ x → x < nextAdmissible (nextAdmissible a) → ¬ Clockable x)
    (hST : ∀ x < a, ∃ y, x ≤ y ∧ y < a ∧ Clockable y) {x : Ordinal.{0}} (hx : x < a) :
    ∃ μ c1, ∃ Q : FO 0, x < 1 + μ ∧ kk μ < c1 ∧ c1 < a ∧ FSat TL c1 Q Fin.elim0 ∧
      ∀ c' < c1, ¬ FSat TL c' Q Fin.elim0 := by
  obtain ⟨y, hxy, hya, P, hP1, hP2⟩ := hST x hx
  obtain ⟨ψ, _, h1, h2⟩ := stop_sent P
  obtain ⟨n, hn, h3⟩ := tv_sat ψ
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hn
  obtain ⟨g1, g2, g3, g4⟩ := app_spec a
  have ha := (nextAdm_spec a).1
  have e0 : ∀ u : Ordinal.{0}, (fun i : Fin 0 => val (nth u i)) = Fin.elim0 :=
    fun u => funext fun i => i.elim0
  have h4 : Tv (nextAdmissible a) (cn m) 0 := by
    refine (h3 _ 0 (kk_pos _)).2 ?_
    rw [e0, one_add_lim ha.1]
    exact h2 _ ha (y + 1) (lim_succ ha.1 (hya.trans g2)) hP2
  obtain ⟨Q, hQ⟩ := BD.sent (R := fun T c => ∃ u < c, u = 0 ∧ LvR m T c u)
    (BD.ex (R := fun T c u _ => u = 0 ∧ LvR m T c u) (BD.and (BD.zero _) (BD.lvR _ _)))
  have h5 : FSat TL (kk (nextAdmissible a + 1)) Q Fin.elim0 :=
    (hQ _ _).2 ⟨0, kk_pos _, rfl, lv_mk (kk_pos _) h4⟩
  obtain ⟨c1, h6, _, h7, h8⟩ := gHD hNC Q (adm_kk g1 g4 (lim_succ g1.1 g3)) h5
  obtain ⟨u, _, rfl, h9⟩ := (hQ _ _).1 h7
  obtain ⟨μ, h10, h11, h12⟩ := lv_of h9
  have h13 := (h3 μ 0 h11).1 h12
  rw [e0] at h13
  obtain ⟨t, ht, h14⟩ := h1 _ h13
  refine ⟨μ, c1, Q, lt_of_le_of_lt hxy (lt_trans ?_ ht), h10, h6, h7, h8⟩
  by_contra h15
  have := stopped h14 y (not_lt.1 h15)
  rw [this] at hP1
  exact absurd hP1 (not_lt.2 h14)

/-- transfer of a relation with one parameter -/
theorem gTr (hNC : ∀ x, a ≤ x → x < nextAdmissible (nextAdmissible a) → ¬ Clockable x)
    (hST : ∀ x < a, ∃ y, x ≤ y ∧ y < a ∧ Clockable y)
    {R : Set Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop}
    (hR : BD (fun T c (v : Unit → Ordinal.{0}) => R T c (v ()))) {w : Ordinal.{0}} (hw : w < a)
    {c : Ordinal.{0}} (hc : c < nextAdmissible (nextAdmissible a)) (h : R TL c w) :
    ∃ c' < a, R TL c' w := by
  obtain ⟨μ, c1, Q, h1, h2, h3, h4, h5⟩ := gHC hNC hST hw
  have h6 : w < c1 := (h1.trans_le (one_add_le_kk μ)).trans h2
  obtain ⟨_, δ, hδ⟩ := PD h4 h5 w h6
  by_cases hca : c < a
  · exact ⟨c, hca, h⟩
  obtain ⟨Q', hQ'⟩ := BD.sent (R := fun T c => ∃ z < c, (FSat T z Q Fin.elim0 ∧
      ∀ z' < z, ¬ FSat T z' Q Fin.elim0) ∧ ∃ y < z, FSat T z δ (fun _ => y) ∧ R T c y)
    (BD.ex (R := fun T c z _ => (FSat T z Q Fin.elim0 ∧ ∀ z' < z, ¬ FSat T z' Q Fin.elim0) ∧
      ∃ y < z, FSat T z δ (fun _ => y) ∧ R T c y)
      (BD.and (BD.and (BD.relz0 _ _) (BD.ball none (R := fun T c z' _ => ¬ FSat T z' Q Fin.elim0)
        (BD.relz0 _ _).not))
        (BD.bex none (R := fun T c y v => FSat T (v none) δ (fun _ => y) ∧ R T c y)
          (BD.and (BD.relz δ (some none) (fun _ => none)) (hR.comap' (fun _ => none))))))
  have h7 : FSat TL c Q' Fin.elim0 := (hQ' _ _).2 ⟨c1, h3.trans_le (not_lt.1 hca), ⟨h4, h5⟩, w, h6,
    (hδ w h6).2 rfl, h⟩
  obtain ⟨c0, h8, _, h9, _⟩ := gHD hNC Q' hc h7
  obtain ⟨z, h10, ⟨h11, h12⟩, y, h13, h14, h15⟩ := (hQ' _ _).1 h9
  have h16 : z = c1 := by
    rcases lt_trichotomy z c1 with h | h | h
    · exact absurd h11 (h5 z h)
    · exact h
    · exact absurd h4 (h12 c1 h)
  subst h16
  rw [(hδ y h13).1 h14] at h15
  exact ⟨c0, h8, h15⟩

/-- the start of a gap of length at least a++ is admissible -/
theorem gap_adm (hNC : ∀ x, a ≤ x → x < nextAdmissible (nextAdmissible a) → ¬ Clockable x)
    (hST : ∀ x < a, ∃ y, x ≤ y ∧ y < a ∧ Clockable y) : Admissible a := by
  obtain ⟨g1, g2, g3, g4⟩ := app_spec a
  have ha0 : 0 < a := by
    obtain ⟨c0, h1, _⟩ := gHD hNC (.neg (.ex (.lt 0 0))) (c := 0) (lt_trans Ordinal.omega0_pos g4)
      (by rintro ⟨y, hy, _⟩; exact absurd hy not_lt_bot)
    exact lt_of_le_of_lt bot_le h1
  have HC : ∀ x < a, ∃ μ, x < 1 + μ ∧ kk μ < a := by
    intro x hx
    obtain ⟨μ, c1, _, h1, h2, h3, _⟩ := gHC hNC hST hx
    exact ⟨μ, h1, h2.trans h3⟩
  have hlim : IsSuccLimit a := by
    rcases ord_cases a with rfl | ⟨b, rfl⟩ | hl
    · exact absurd ha0 (lt_irrefl _)
    · obtain ⟨μ, h1, h2⟩ := HC b (Order.lt_add_one_iff.2 le_rfl)
      have h3 := h1.trans_le (one_add_le_kk μ)
      exact absurd (Order.lt_add_one_iff.1 h2) (not_le.2 h3)
    · exact hl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, a = kk ρ := by
    rw [kk_char]
    refine ⟨hlim, fun x hx y hy => ?_⟩
    obtain ⟨μ1, h1, h2⟩ := HC x hx
    obtain ⟨μ2, h3, h4⟩ := HC y hy
    have h5 : x < kk (max μ1 μ2) :=
      (h1.trans_le (one_add_le_kk μ1)).trans_le (kk_le.2 (le_max_left _ _))
    have h6 : y < kk (max μ1 μ2) :=
      (h3.trans_le (one_add_le_kk μ2)).trans_le (kk_le.2 (le_max_right _ _))
    refine (kk_mul h5 h6).trans ?_
    rcases le_total μ1 μ2 with h | h
    · rw [max_eq_right h]; exact h4
    · rw [max_eq_left h]; exact h2
  have hρa : 1 + ρ = a := by
    apply le_antisymm
    · rw [hρ]; exact one_add_le_kk ρ
    · by_contra h
      obtain ⟨μ, h1, h2⟩ := HC _ (not_le.1 h)
      rw [hρ, kk_lt] at h2
      exact absurd h1 (not_lt.2 (by gcongr))
  have hρg : ρ < nextAdmissible (nextAdmissible a) :=
    lt_of_le_of_lt (le_trans le_add_self hρa.le) (g2.trans g3)
  refine ⟨hlim, fun n φ hφ p hp A hA H => ?_⟩
  let f : Fin (n + 2) → Fin (n + 3) := Fin.cons 0 (Fin.cons 1 (fun i : Fin n => i.succ.succ.succ))
  have hf : ∀ (y x : ZFSet.{0}), (Fin.cons y (Fin.cons x (Fin.cons A p : Fin (n+1) → ZFSet.{0}) :
      Fin (n+2) → ZFSet.{0}) : Fin (n+3) → ZFSet.{0}) ∘ f = Fin.cons y (Fin.cons x p) := by
    intro y x
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => rfl) i
  let θ : Fml (n + 1) := .ball 0 (.ex (ren f φ))
  have key : ∀ ζ, Sat (L ζ) θ (Fin.cons A p) ↔ ∀ x ∈ L ζ, x ∈ A → ∃ y ∈ L ζ,
      Sat (L ζ) φ (Fin.cons y (Fin.cons x p)) := by
    intro ζ
    simp only [θ, Sat, sat_ren, hf, Fin.cons_zero]
  have hp' : ∀ i, (Fin.cons A p : Fin (n + 1) → ZFSet.{0}) i ∈ L (1 + ρ) := by
    intro i
    rw [hρa]
    exact Fin.cases hA (fun i => hp i) i
  obtain ⟨u, hu, hup⟩ := names _ hp'
  obtain ⟨m', hm, h1⟩ := tv_sat θ
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hm
  have h2 : Tv ρ (cn m) u := by
    refine (h1 ρ u hu).2 ?_
    rw [hup, hρa]
    exact (key a).2 H
  have h3 := lv_mk hu h2
  obtain ⟨c, hc, h4⟩ := gTr hNC hST (R := LvR m) (BD.lvR m ()) (by rw [hρ]; exact hu)
    (adm_kk g1 g4 (lim_succ g1.1 hρg)) h3
  obtain ⟨μ, h5, h6, h7⟩ := lv_of h4
  have h8 := (h1 μ u h6).1 h7
  rw [hup, key] at h8
  have hμ : 1 + μ < a := by
    rw [← hρa]
    have : μ < ρ := by rw [← kk_lt, ← hρ]; exact h5.trans hc
    gcongr
  have hin : ∀ i, (Fin.cons A p : Fin (n + 1) → ZFSet.{0}) i ∈ L (1 + μ) := by
    intro i
    rw [← hup, ← val_image]
    exact ⟨_, lt_of_le_of_lt (nth_le i u) h6, rfl⟩
  refine ⟨lset (1 + μ), lset_mem_L hμ, fun x _ hxA => ?_⟩
  have hx := L_trn (1 + μ) A (hin 0) x hxA
  obtain ⟨y, hy, h9⟩ := h8 x hx hxA
  refine ⟨y, L_mono hμ.le hy, mem_lset.2 hy, (delta0_abs (L_trn _) (L_mono hμ.le) φ hφ _ ?_).1 h9⟩
  intro i
  refine Fin.cases hy (fun i => ?_) i
  exact Fin.cases hx (fun i => hin i.succ) i

end gap

end OMA.P323970

namespace OMA.P323970

theorem adm_unbdd : ¬ BddAbove {γ : Ordinal.{0} | Admissible γ} := by
  rintro ⟨b, hb⟩
  obtain ⟨γ, h1, h2⟩ := exists_admissible_gt b
  exact absurd (hb h2) (not_le.2 h1)

theorem main_proof : ∃ β, IsLeast {β | Sigma1Elementary β (nextAdmissible (nextAdmissible β))} β ∧
    ∃ α ≤ β, ∃ a b, IsFirstGapAfter (omegaCK α) a b ∧ omegaCK (α + 1) < b - a := by
  obtain ⟨β1, hβ1, t, ht, hβt⟩ := beta_exists
  have hne : {β | Sigma1Elementary β (nextAdmissible (nextAdmissible β))}.Nonempty := ⟨β1, hβ1⟩
  have hb0 := csInf_mem hne
  set b0 := sInf {β | Sigma1Elementary β (nextAdmissible (nextAdmissible β))} with hb0'
  refine ⟨b0, ⟨hb0, fun x hx => csInf_le' hx⟩, ?_⟩
  let NC : Set Ordinal.{0} := {a | ∀ x, a ≤ x → x < nextAdmissible (nextAdmissible a) →
    ¬ Clockable x}
  have hNC0 : b0 ∈ NC := no_clockable hb0
  have hNC : sInf NC ∈ NC := csInf_mem ⟨b0, hNC0⟩
  have hab0 : sInf NC ≤ b0 := csInf_le' hNC0
  have hmin : ∀ x < sInf NC, x ∉ NC := fun x hx => notMem_of_lt_csInf' hx
  set a := sInf NC
  have hneC : {c | a ≤ c ∧ Clockable c}.Nonempty :=
    ⟨t, (hab0.trans (csInf_le' hβ1)).trans hβt, ht⟩
  have hb := csInf_mem hneC
  have hbmin : ∀ c < sInf {c | a ≤ c ∧ Clockable c}, a ≤ c → ¬ Clockable c :=
    fun c hc h1 h2 => notMem_of_lt_csInf' hc ⟨h1, h2⟩
  set b := sInf {c | a ≤ c ∧ Clockable c}
  obtain ⟨g1, g2, g3, g4⟩ := app_spec a
  have hbig : nextAdmissible (nextAdmissible a) ≤ b := by
    by_contra h
    exact hNC b hb.1 (not_le.1 h) hb.2
  have hST : ∀ x < a, ∃ y, x ≤ y ∧ y < a ∧ Clockable y := by
    intro x hx
    have h1 : ¬ ∀ c, x ≤ c → c < nextAdmissible (nextAdmissible x) → ¬ Clockable c := hmin x hx
    push Not at h1
    obtain ⟨c, h2, h3, h4⟩ := h1
    refine ⟨c, h2, ?_, h4⟩
    by_contra h5
    exact hNC c (not_lt.1 h5) (h3.trans_le (nextAdm_mono (nextAdm_mono hx.le))) h4
  have hadm : Admissible a := gap_adm hNC hST
  have hgap : IsGap a b := ⟨(g2.trans g3).trans_le hbig, fun x h1 h2 => hbmin x h2 h1, hb.2, hST⟩
  obtain ⟨α, hα⟩ := Ordinal.enumOrd_surjective adm_unbdd (show a ∈ {γ | Admissible γ} from hadm)
  have hα' : omegaCK α = a := hα
  have hαa : α ≤ a := by
    rw [← hα]
    exact (Ordinal.enumOrd_strictMono adm_unbdd).le_apply
  refine ⟨α, hαa.trans hab0, a, b, ⟨hgap, hα'.le, fun a' b' _ h => hα' ▸ h⟩, ?_⟩
  have h1 : omegaCK (α + 1) ≤ nextAdmissible a := by
    refine Ordinal.enumOrd_succ_le adm_unbdd (nextAdm_spec a).1 ?_
    rw [hα]; exact g2
  refine lt_of_le_of_lt h1 ?_
  rw [Ordinal.lt_sub]
  exact (adm_add g1 (g2.trans g3) g3).trans_le hbig

end OMA.P323970

theorem OMA.solution : type_of% @OMA.S_mo_323970.main := OMA.P323970.main_proof
