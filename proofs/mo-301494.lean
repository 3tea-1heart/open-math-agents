import OMAStatements.S_mo_301494
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDense

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_301494

abbrev Cantor := ℕ → Bool
def pref (n : ℕ) (t : Cantor) : Fin n → Bool := fun k => t k
lemma pref_mono {m n : ℕ} (hmn : m ≤ n) {s t : Cantor} (h : pref n s = pref n t) :
    pref m s = pref m t := funext fun k => congrFun h (Fin.castLE hmn k)

def space : Submodule ℝ (Cantor → ℝ) where
  carrier := {f | (range f).Finite ∧ ∀ t, ∃ n a, ∀ s, pref n s = pref n t → s ≠ t → f s = a}
  zero_mem' := ⟨finite_range_const, fun _ => ⟨0, 0, fun _ _ _ => rfl⟩⟩
  add_mem' := fun ⟨hf, hfp⟩ ⟨hg, hgp⟩ =>
    ⟨((hf.prod hg).image fun p : ℝ × ℝ => p.1 + p.2).subset fun _ ⟨t, ht⟩ =>
        ⟨(_, _), ⟨mem_range_self t, mem_range_self t⟩, ht⟩,
     fun t => let ⟨m, a, ha⟩ := hfp t; let ⟨n, b, hb⟩ := hgp t
       ⟨max m n, a + b, fun s hs hst => congrArg₂ (· + ·)
         (ha s (pref_mono (le_max_left _ _) hs) hst) (hb s (pref_mono (le_max_right _ _) hs) hst)⟩⟩
  smul_mem' := fun c _ ⟨hf, hfp⟩ =>
    ⟨(hf.image (c * ·)).subset fun _ ⟨t, ht⟩ => ⟨_, mem_range_self t, ht⟩,
     fun t => let ⟨n, a, ha⟩ := hfp t
       ⟨n, c * a, fun s hs hst => congrArg (c * ·) (ha s hs hst)⟩⟩

abbrev X := ↥space
local instance : CoeFun X (fun _ => Cantor → ℝ) := ⟨Subtype.val⟩
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

lemma continuous_eval (t : Cantor) : Continuous fun f : X => f t :=
  (continuous_apply t).comp continuous_subtype_val

def extend (n : ℕ) (a : (Fin n → Bool) → ℝ) : X :=
  ⟨fun t => a (pref n t), (finite_range a).subset (range_comp_subset_range _ _),
    fun t => ⟨n, a (pref n t), fun _ hs _ => congrArg a hs⟩⟩

def rep (n : ℕ) (p : Fin n → Bool) : Cantor :=
  fun k => if h : k < n then p ⟨k, h⟩ else decide (k = n)

lemma pref_rep (n : ℕ) (p : Fin n → Bool) : pref n (rep n p) = p :=
  funext fun k => by simp [pref, rep, k.isLt]

def cell (n : ℕ) (p : Fin n → Bool) (f : X) : Set ℝ := (f : Cantor → ℝ) '' {t | pref n t = p}

lemma measurable_sup (n : ℕ) (p : Fin n → Bool) : Measurable fun f : X => sSup (cell n p f) :=
  measurable_of_Ioi fun a =>
    (show (fun f : X => sSup (cell n p f)) ⁻¹' Ioi a =
        ⋃ t : {t | pref n t = p}, (fun f : X => f t) ⁻¹' Ioi a by
      ext f
      have hne : (cell n p f).Nonempty := ⟨f (rep n p), rep n p, pref_rep n p, rfl⟩
      change a < sSup (cell n p f) ↔ _
      rw [lt_csSup_iff (s := cell n p f) (f.property.1.subset (image_subset_range _ _)).bddAbove hne]
      simp [cell]).symm ▸
      (isOpen_iUnion fun t : {t | pref n t = p} => isOpen_Ioi.preimage (continuous_eval t)).measurableSet

noncomputable def recover (n : ℕ) (p : Fin n → Bool) (f : X) : ℝ :=
  sSup (cell n p f) - sSup (cell n p (-f)) - f (rep n p)

lemma eventually_recover (f : X) (t : Cantor) : ∀ᶠ n in atTop, recover n (pref n t) f = f t := by
  have hrep : ∀ᶠ n in atTop, rep n (pref n t) ≠ t := by
    by_cases h : ∃ m, rep m (pref m t) = t
    · obtain ⟨m, hm⟩ := h
      filter_upwards [eventually_gt_atTop m] with n hn he
      have := congrFun (he.trans hm.symm) n
      simp [rep, Nat.not_lt_of_ge hn.le, hn.ne'] at this
    · exact Eventually.of_forall fun n he => h ⟨n, he⟩
  obtain ⟨m, a, ha⟩ := f.property.2 t
  filter_upwards [eventually_ge_atTop m, hrep] with n hn hrep
  have hval : f (rep n (pref n t)) = a := ha _ (pref_mono hn (pref_rep n _)) hrep
  have hcell (g : X) (hg : ∀ s, pref n s = pref n t → s ≠ t → g s = g (rep n (pref n t))) :
      cell n (pref n t) g = {g t, g (rep n (pref n t))} := by
    ext y; simp only [cell, mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨s, hs, hy⟩ => by
        subst hy; by_cases hs' : s = t
        · exact Or.inl (congrArg g hs')
        · exact Or.inr (hg s hs hs'),
      fun hy => hy.elim (fun h => ⟨t, rfl, h.symm⟩) (fun h => ⟨rep n (pref n t), pref_rep n _, h.symm⟩)⟩
  have h1 := hcell f fun s hs hst => (ha s (pref_mono hn hs) hst).trans hval.symm
  have h2 := hcell (-f) fun s hs hst =>
    congrArg Neg.neg ((ha s (pref_mono hn hs) hst).trans hval.symm)
  rw [recover, h1, h2, csSup_pair, csSup_pair]
  change (f t ⊔ f (rep n (pref n t))) - ((-f t) ⊔ (-f (rep n (pref n t)))) - f (rep n (pref n t)) = f t
  rcases le_total (f t) (f (rep n (pref n t))) with h | h <;> simp [h, neg_le_neg_iff]

noncomputable def quant (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

noncomputable def approx (n : ℕ) (f : X) : X :=
  extend n fun p => quant n (recover n p f)

lemma finite_approx (n : ℕ) : (range (approx n)).Finite := by
  let : Finite (range (quant n : ℝ → ℝ)) := (quant n).finite_range.to_subtype
  exact (finite_range fun a : (Fin n → Bool) → range (quant n : ℝ → ℝ) =>
    extend n fun p => a p).subset fun _ ⟨f, hf⟩ =>
      ⟨fun p => ⟨quant n (recover n p f), mem_range_self _⟩, hf⟩

lemma measurable_approx (n : ℕ) : Measurable (approx n) :=
  ((continuous_pi fun t => continuous_apply (pref n t)).subtype_mk _).measurable.comp
    (measurable_pi_lambda _ fun p => (quant n).measurable.comp
      (((measurable_sup n p).sub ((measurable_sup n p).comp continuous_neg.measurable)).sub
        (continuous_eval (rep n p)).measurable))

lemma tendsto_approx (f : X) : Tendsto (fun n => approx n f) atTop (𝓝 f) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun t =>
    (SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0 : ℝ)) (x := f t) (by simp)).congr'
      (by filter_upwards [eventually_recover f t] with n hn
          change quant n (f t) = quant n (recover n (pref n t) f); rw [hn]))

noncomputable def spike (t : Cantor) : X := by
  open Classical in
  refine ⟨fun s => if s = t then 1 else 0,
    ((finite_singleton (0 : ℝ)).insert 1).subset fun _ ⟨s, hs⟩ => by
      subst hs; by_cases h : s = t <;> simp [h],
    fun s => ?_⟩
  by_cases h : s = t
  · subst s; exact ⟨0, 0, fun _ _ hr => if_neg hr⟩
  · obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by by_contra! he; exact h (funext he)
    exact ⟨k + 1, 0, fun r hr _ => if_neg fun hrt => by
      subst r; exact hk (congrFun hr ⟨k, Nat.lt_succ_self k⟩).symm⟩

lemma not_lindelof_spikes : ¬ IsLindelof (range spike) := by
  open Classical in
  have hpos (s t : Cantor) : 0 < spike t s ↔ s = t := by by_cases h : s = t <;> simp [spike, h]
  have hinj : Function.Injective spike := fun t s h => (hpos t s).mp (h ▸ (hpos t t).mpr rfl)
  have hdisc : IsDiscrete (range spike) :=
    isDiscrete_iff_forall_mem_exists_isOpen.mpr fun _ ⟨t, ht⟩ =>
      ⟨(fun f : X => f t) ⁻¹' Ioi 0, isOpen_Ioi.preimage (continuous_eval t), by
        subst ht; ext f; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_range, mem_singleton_iff]
        exact ⟨fun ⟨hf, s, hs⟩ => hs ▸ congrArg spike ((hpos t s).mp (hs ▸ hf)).symm,
          fun hf => hf ▸ ⟨(hpos t t).mpr rfl, t, rfl⟩⟩⟩
  intro h
  have : Countable Cantor :=
    countable_univ_iff.mp (by simpa using (h.countable_of_isDiscrete hdisc).preimage hinj)
  obtain ⟨f, hf⟩ := exists_surjective_nat Cantor
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have := congrFun hn n; cases hv : f n n <;> simp [hv] at this

universe u v

scoped instance : IsTopologicalDivisionRing (ULift.{u} ℝ) where
  toIsTopologicalRing := inferInstance
  continuousAt_inv₀ _x hx := continuous_uliftUp.continuousAt.comp
    ((continuousAt_inv₀ fun he => hx (ULift.ext _ _ he)).comp continuous_uliftDown.continuousAt)

scoped instance : IsTopologicalAddGroup (ULift.{v} X) where
  continuous_add := continuous_uliftUp.comp
    ((continuous_uliftDown.comp continuous_fst).add (continuous_uliftDown.comp continuous_snd))
  continuous_neg := continuous_uliftUp.comp continuous_uliftDown.neg

scoped instance : ContinuousSMul (ULift.{u} ℝ) (ULift.{v} X) where
  continuous_smul := continuous_uliftUp.comp
    ((continuous_smul (M := ℝ) (X := X)).comp₂
      (continuous_uliftDown.comp continuous_fst) (continuous_uliftDown.comp continuous_snd))

local instance : MeasurableSpace (ULift.{v} X) := borel _
local instance : BorelSpace (ULift.{v} X) := ⟨rfl⟩

lemma measurable_lifted (n : ℕ) :
    @Measurable (ULift.{v} X) (ULift.{v} X) (borel _) (borel _)
      (fun x => ULift.up (approx n x.down)) :=
  continuous_uliftUp.measurable.comp ((measurable_approx n).comp continuous_uliftDown.measurable)

end OMA.S_mo_301494

open OMA.S_mo_301494 in
open scoped OMA.S_mo_301494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301494.main) := by
  intro h
  have hl := h (ULift ℝ) (ULift X)
    ⟨fun n x => ULift.up (approx n x.down),
      fun n => ((finite_approx n).image ULift.up).subset fun _ ⟨x, hx⟩ => ⟨approx n x.down, mem_range_self _, hx⟩,
      measurable_lifted,
      fun x => continuous_uliftUp.continuousAt.tendsto.comp (tendsto_approx x.down)⟩
    (ULift.down ⁻¹' range spike)
  apply not_lindelof_spikes
  simpa only [image_preimage_eq _ ULift.down_surjective] using hl.image continuous_uliftDown
