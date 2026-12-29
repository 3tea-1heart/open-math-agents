import OMAReductions.R_lambda_74_bits_R1
import Mathlib

namespace OMA.P_lambda_74_bits_R1_H1

open OMA.S_lambda_74_bits

/-! ### Part 0: De Bruijn shifting and substitution lemmas -/

private lemma lift_zero (c : ℕ) (t : Term) : lift 0 c t = t := by
  induction t generalizing c with
  | var k => simp [lift]
  | lam t ih => simp [lift, ih]
  | app f a ihf iha => simp [lift, ihf, iha]

private lemma lift_lift_add (d₁ d₂ p m : ℕ) (t : Term) (h1 : p ≤ m) (h2 : m ≤ p + d₂) :
    lift d₁ m (lift d₂ p t) = lift (d₁ + d₂) p t := by
  induction t generalizing p m with
  | var k =>
    simp only [lift]
    by_cases hk : k < p
    · have hkm : k < m := by omega
      simp [lift, hk, hkm]
    · have hkm : ¬ k + d₂ < m := by omega
      simp only [hk, ↓reduceIte, lift, hkm]
      congr 1; omega
  | lam t ih =>
    simp only [lift]
    congr 1
    exact ih (p + 1) (m + 1) (by omega) (by omega)
  | app f a ihf iha =>
    simp only [lift]
    rw [ihf p m h1 h2, iha p m h1 h2]

private lemma lift_lift_comm (d₁ d₂ c₁ c₂ : ℕ) (t : Term) (h : c₁ ≤ c₂) :
    lift d₁ (c₂ + d₂) (lift d₂ c₁ t) = lift d₂ c₁ (lift d₁ c₂ t) := by
  induction t generalizing c₁ c₂ with
  | var k =>
    simp only [lift]
    by_cases h1 : k < c₁
    · have h2 : k < c₂ := by omega
      have h3 : k < c₂ + d₂ := by omega
      simp [lift, h1, h2, h3]
    · by_cases h2 : k < c₂
      · have h3 : k + d₂ < c₂ + d₂ := by omega
        simp [lift, h1, h2, h3]
      · have h3 : ¬ k + d₂ < c₂ + d₂ := by omega
        have h4 : ¬ k + d₁ < c₁ := by omega
        simp only [h1, h2, ↓reduceIte, lift, h3, h4]
        congr 1; omega
  | lam t ih =>
    simp only [lift]
    congr 1
    have hstep := ih (c₁ + 1) (c₂ + 1) (by omega)
    have heq : c₂ + 1 + d₂ = c₂ + d₂ + 1 := by omega
    rw [heq] at hstep
    exact hstep
  | app f a ihf iha =>
    simp only [lift]
    rw [ihf c₁ c₂ h, iha c₁ c₂ h]

private lemma lift_inst_le (d m c : ℕ) (u t : Term) (h : m ≤ c) :
    lift d m (inst u c t) = inst u (c + d) (lift d m t) := by
  induction t generalizing m c with
  | var k =>
    simp only [lift, inst]
    by_cases h1 : k < m
    · have h2 : k < c := by omega
      have h3 : k < c + d := by omega
      simp [lift, inst, h1, h2, h3]
    · by_cases h2 : k < c
      · have h3 : k + d < c + d := by omega
        simp [lift, inst, h1, h2, h3]
      · by_cases h3 : k = c
        · subst h3
          have h4 : ¬ k + d < k + d := by omega
          simp only [h1, h2, ↓reduceIte, inst, h4]
          rw [lift_lift_add d k 0 m u (by omega) (by omega), Nat.add_comm]
        · have h4 : ¬ k - 1 < m := by omega
          have h5 : ¬ k + d < c + d := by omega
          have h6 : k + d ≠ c + d := by omega
          simp only [h1, h2, h3, ↓reduceIte, lift, inst, h4, h5, h6]
          congr 1; omega
  | lam t ih =>
    simp only [lift, inst]
    congr 1
    have hstep := ih (m + 1) (c + 1) (by omega)
    have heq : c + 1 + d = c + d + 1 := by omega
    rw [heq] at hstep
    exact hstep
  | app f a ihf iha =>
    simp only [lift, inst]
    rw [ihf m c h, iha m c h]

private lemma lift_inst_ge (d n c : ℕ) (u t : Term) (h : n ≤ c) :
    lift d c (inst u n t) = inst (lift d (c - n) u) n (lift d (c + 1) t) := by
  induction t generalizing n c with
  | var k =>
    simp only [lift, inst]
    by_cases h1 : k < n
    · have h2 : k < c := by omega
      have h3 : k < c + 1 := by omega
      simp [lift, inst, h1, h2, h3]
    · by_cases h2 : k = n
      · subst h2
        have h3 : k < c + 1 := by omega
        simp only [h1, ↓reduceIte, h3, inst]
        have hcomm := lift_lift_comm d k 0 (c - k) u (by omega)
        have heq : c - k + k = c := by omega
        rw [heq] at hcomm
        exact hcomm
      · by_cases h3 : k < c + 1
        · have h4 : k - 1 < c := by omega
          simp [lift, inst, h1, h2, h3, h4]
        · have h4 : ¬ k - 1 < c := by omega
          have h5 : ¬ k + d < n := by omega
          have h6 : k + d ≠ n := by omega
          simp only [h1, h2, h3, ↓reduceIte, lift, inst, h4, h5, h6]
          congr 1; omega
  | lam t ih =>
    simp only [lift, inst]
    congr 1
    have hstep := ih (n + 1) (c + 1) (by omega)
    have heq : c + 1 - (n + 1) = c - n := by omega
    rw [heq] at hstep
    exact hstep
  | app f a ihf iha =>
    simp only [lift, inst]
    rw [ihf n c h, iha n c h]

private lemma inst_lift_cancel (u t : Term) (p n c : ℕ) (h1 : p ≤ n) (h2 : n ≤ p + c) :
    inst u n (lift (c + 1) p t) = lift c p t := by
  induction t generalizing p n with
  | var k =>
    simp only [lift]
    by_cases hk : k < p
    · have hkn : k < n := by omega
      simp [inst, hk, hkn]
    · have hkn : ¬ k + (c + 1) < n := by omega
      have hne : k + (c + 1) ≠ n := by omega
      simp only [hk, ↓reduceIte, inst, hkn, hne]
      rfl
  | lam t ih =>
    simp only [lift, inst]
    congr 1
    exact ih (p + 1) (n + 1) (by omega) (by omega)
  | app f a ihf iha =>
    simp only [lift, inst]
    rw [ihf p n h1 h2, iha p n h1 h2]

private lemma inst_inst (u v t : Term) (n c : ℕ) (h : n ≤ c) :
    inst u c (inst v n t) = inst (inst u (c - n) v) n (inst u (c + 1) t) := by
  induction t generalizing n c with
  | var k =>
    simp only [inst]
    by_cases h1 : k < n
    · have h2 : k < c := by omega
      have h3 : k < c + 1 := by omega
      simp [inst, h1, h2, h3]
    · by_cases h2 : k = n
      · subst h2
        have h3 : k < c + 1 := by omega
        simp only [h1, ↓reduceIte, h3, inst]
        have hle := lift_inst_le k 0 (c - k) u v (by omega)
        have heq : c - k + k = c := by omega
        rw [heq] at hle
        exact hle.symm
      · by_cases h3 : k < c + 1
        · have h4 : k - 1 < c := by omega
          simp [inst, h1, h2, h3, h4]
        · by_cases h4 : k = c + 1
          · subst h4
            have h6 : c + 1 - 1 = c := by omega
            simp only [h1, h2, h3, ↓reduceIte, inst, h6, lt_irrefl]
            exact (inst_lift_cancel _ u 0 n c (by omega) (by omega)).symm
          · have h5 : ¬ k - 1 < c := by omega
            have h6 : k - 1 ≠ c := by omega
            have h7 : ¬ k - 1 < n := by omega
            have h8 : k - 1 ≠ n := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, inst, h5, h6, h7, h8]
  | lam t ih =>
    simp only [inst]
    congr 1
    have hstep := ih (n + 1) (c + 1) (by omega)
    have heq : c + 1 - (n + 1) = c - n := by omega
    rw [heq] at hstep
    exact hstep
  | app f a ihf iha =>
    simp only [inst]
    rw [ihf n c h, iha n c h]

/-! ### Part 1: Parallel reduction, complete development, and Church-Rosser -/

private inductive Par : Term → Term → Prop
  | var (k : ℕ) : Par (.var k) (.var k)
  | lam {t t' : Term} : Par t t' → Par (.lam t) (.lam t')
  | app {f f' a a' : Term} : Par f f' → Par a a' → Par (.app f a) (.app f' a')
  | beta {t t' u u' : Term} : Par t t' → Par u u' → Par (.app (.lam t) u) (inst u' 0 t')

private lemma par_refl (t : Term) : Par t t := by
  induction t with
  | var k => exact Par.var k
  | lam t ih => exact Par.lam ih
  | app f a ihf iha => exact Par.app ihf iha

private lemma step_to_par {t u : Term} (h : Step t u) : Par t u := by
  induction h with
  | beta t u => exact Par.beta (par_refl t) (par_refl u)
  | appL a _ ih => exact Par.app ih (par_refl a)
  | appR f _ ih => exact Par.app (par_refl f) ih
  | lam _ ih => exact Par.lam ih

private lemma steps_lam {t t' : Term} (h : Relation.ReflTransGen Step t t') :
    Relation.ReflTransGen Step (.lam t) (.lam t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Step.lam hstep)

private lemma steps_appL {f f' : Term} (a : Term) (h : Relation.ReflTransGen Step f f') :
    Relation.ReflTransGen Step (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Step.appL a hstep)

private lemma steps_appR (f : Term) {a a' : Term} (h : Relation.ReflTransGen Step a a') :
    Relation.ReflTransGen Step (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Step.appR f hstep)

private lemma par_to_steps {t u : Term} (h : Par t u) : Relation.ReflTransGen Step t u := by
  induction h with
  | var k => exact .refl
  | lam _ ih => exact steps_lam ih
  | app _ _ ihf iha => exact (steps_appL _ ihf).trans (steps_appR _ iha)
  | beta _ _ iht ihu =>
    exact ((steps_appL _ (steps_lam iht)).trans (steps_appR _ ihu)).tail (Step.beta _ _)

private lemma par_lift {t t' : Term} (d c : ℕ) (h : Par t t') :
    Par (lift d c t) (lift d c t') := by
  induction h generalizing c with
  | var k => exact par_refl _
  | lam _ ih => exact Par.lam (ih (c + 1))
  | app _ _ ihf iha => exact Par.app (ihf c) (iha c)
  | beta _ _ iht ihu =>
    simp only [lift]
    rw [lift_inst_ge d 0 c _ _ (by omega), Nat.sub_zero]
    exact Par.beta (iht (c + 1)) (ihu c)

private lemma par_inst {t t' u u' : Term} (c : ℕ) (ht : Par t t') (hu : Par u u') :
    Par (inst u c t) (inst u' c t') := by
  induction ht generalizing c with
  | var k =>
    simp only [inst]
    split_ifs
    · exact Par.var k
    · exact par_lift c 0 hu
    · exact Par.var (k - 1)
  | lam _ ih => exact Par.lam (ih (c + 1))
  | app _ _ ihf iha => exact Par.app (ihf c) (iha c)
  | beta _ _ iht ihv =>
    simp only [inst]
    rw [inst_inst _ _ _ 0 c (by omega), Nat.sub_zero]
    exact Par.beta (iht (c + 1)) (ihv c)

private def cd : Term → Term
  | .var k => .var k
  | .lam t => .lam (cd t)
  | .app (.lam t) u => inst (cd u) 0 (cd t)
  | .app f a => .app (cd f) (cd a)

private lemma par_cd {t u : Term} (h : Par t u) : Par u (cd t) := by
  induction h with
  | var k => exact Par.var k
  | lam _ ih => exact Par.lam ih
  | beta _ _ iht ihu => exact par_inst 0 iht ihu
  | @app f f' a a' hf ha ihf iha =>
    cases f with
    | var k => exact Par.app ihf iha
    | app g b => exact Par.app ihf iha
    | lam body =>
      cases hf with
      | lam hbody =>
        cases ihf with
        | lam hbody' =>
          exact Par.beta hbody' iha

private lemma par_diamond {t u₁ u₂ : Term} (h1 : Par t u₁) (h2 : Par t u₂) :
    ∃ w, Par u₁ w ∧ Par u₂ w :=
  ⟨cd t, par_cd h1, par_cd h2⟩

private lemma par_strip {t u₁ u₂ : Term} (h1 : Par t u₁) (h2 : Relation.ReflTransGen Par t u₂) :
    ∃ w, Relation.ReflTransGen Par u₁ w ∧ Par u₂ w := by
  induction h2 generalizing u₁ with
  | refl => exact ⟨u₁, .refl, h1⟩
  | tail _ hstep ih =>
    rcases ih h1 with ⟨v, hv1, hv2⟩
    rcases par_diamond hv2 hstep with ⟨w, hw1, hw2⟩
    exact ⟨w, hv1.tail hw1, hw2⟩

private lemma par_confluent {t u₁ u₂ : Term}
    (h1 : Relation.ReflTransGen Par t u₁) (h2 : Relation.ReflTransGen Par t u₂) :
    ∃ w, Relation.ReflTransGen Par u₁ w ∧ Relation.ReflTransGen Par u₂ w := by
  induction h1 generalizing u₂ with
  | refl => exact ⟨u₂, h2, .refl⟩
  | tail _ hstep ih =>
    rcases ih h2 with ⟨v, hv1, hv2⟩
    rcases par_strip hstep hv1 with ⟨w, hw1, hw2⟩
    exact ⟨w, hw1, hv2.tail hw2⟩

private lemma steps_iff_pars (t u : Term) :
    Relation.ReflTransGen Step t u ↔ Relation.ReflTransGen Par t u := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (step_to_par hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hpar ih => exact ih.trans (par_to_steps hpar)

private lemma steps_confluent {t u₁ u₂ : Term}
    (h1 : Relation.ReflTransGen Step t u₁) (h2 : Relation.ReflTransGen Step t u₂) :
    ∃ w, Relation.ReflTransGen Step u₁ w ∧ Relation.ReflTransGen Step u₂ w := by
  rcases par_confluent ((steps_iff_pars _ _).mp h1) ((steps_iff_pars _ _).mp h2) with ⟨w, hw1, hw2⟩
  exact ⟨w, (steps_iff_pars _ _).mpr hw1, (steps_iff_pars _ _).mpr hw2⟩

private lemma normal_no_step {t u : Term} (hn : t.IsNormal) (hs : Step t u) : False := by
  induction hs with
  | beta t u => exact hn
  | @appL f f' a hf ih =>
    cases f with
    | lam _ => exact hn
    | var _ => exact ih hn.1
    | app _ _ => exact ih hn.1
  | @appR f a a' ha ih =>
    cases f with
    | lam _ => exact hn
    | var _ => exact ih hn.2
    | app _ _ => exact ih hn.2
  | lam _ ih => exact ih hn

private lemma normal_steps_eq {t u : Term} (hn : t.IsNormal)
    (h : Relation.ReflTransGen Step t u) : u = t := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact False.elim (normal_no_step hn hstep)

private lemma preserves_hasNormalForm (t u : Term)
    (h : Relation.ReflTransGen Step t u) (hnf : HasNormalForm t) : HasNormalForm u := by
  rcases hnf with ⟨n, htn, hn⟩
  rcases steps_confluent h htn with ⟨w, huw, hnw⟩
  rw [normal_steps_eq hn hnw] at huw
  exact ⟨n, huw, hn⟩

/-! ### Part 2: Weak-head reduction, internal parallel reduction, and head normalization -/

private inductive Head : Term → Term → Prop
  | beta (body arg : Term) : Head (.app (.lam body) arg) (inst arg 0 body)
  | appL {f f' : Term} (a : Term) : Head f f' → Head (.app f a) (.app f' a)

private lemma head_to_step {t u : Term} (h : Head t u) : Step t u := by
  induction h with
  | beta body arg => exact Step.beta body arg
  | appL a _ ih => exact Step.appL a ih

private lemma head_det {t u₁ u₂ : Term} (h1 : Head t u₁) (h2 : Head t u₂) : u₁ = u₂ := by
  induction h1 generalizing u₂ with
  | beta body arg =>
    cases h2 with
    | beta => rfl
    | appL _ hlam => nomatch hlam
  | appL a hf ih =>
    cases h2 with
    | beta => nomatch hf
    | appL _ hf2 => exact congrArg (fun x => Term.app x a) (ih hf2)

private lemma head_foldl_beta (body arg : Term) (args : List Term) :
    Head (args.foldl Term.app (.app (.lam body) arg))
         (args.foldl Term.app (inst arg 0 body)) := by
  induction args using List.reverseRecOn with
  | nil => exact Head.beta body arg
  | append_singleton args a ih =>
    simp only [List.foldl_concat]
    exact Head.appL a ih

private lemma heads_appL {f f' : Term} (a : Term) (h : Relation.ReflTransGen Head f f') :
    Relation.ReflTransGen Head (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Head.appL a hstep)

private lemma head_lift {t t' : Term} (d c : ℕ) (h : Head t t') :
    Head (lift d c t) (lift d c t') := by
  induction h generalizing c with
  | beta body arg =>
    simp only [lift]
    rw [lift_inst_ge d 0 c _ _ (by omega), Nat.sub_zero]
    exact Head.beta _ _
  | appL a _ ih =>
    simp only [lift]
    exact Head.appL _ (ih c)

private lemma heads_lift {t t' : Term} (d c : ℕ) (h : Relation.ReflTransGen Head t t') :
    Relation.ReflTransGen Head (lift d c t) (lift d c t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (head_lift d c hstep)

private lemma head_inst {t t' : Term} (u : Term) (c : ℕ) (h : Head t t') :
    Head (inst u c t) (inst u c t') := by
  induction h generalizing c with
  | beta body arg =>
    simp only [inst]
    rw [inst_inst _ _ _ 0 c (by omega), Nat.sub_zero]
    exact Head.beta _ _
  | appL a _ ih =>
    simp only [inst]
    exact Head.appL _ (ih c)

private lemma heads_inst {t t' : Term} (u : Term) (c : ℕ) (h : Relation.ReflTransGen Head t t') :
    Relation.ReflTransGen Head (inst u c t) (inst u c t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (head_inst u c hstep)

private inductive IPar : Term → Term → Prop
  | var (k : ℕ) : IPar (.var k) (.var k)
  | lam {t t' : Term} : Par t t' → IPar (.lam t) (.lam t')
  | app {f f' a a' : Term} : IPar f f' → Par a a' → IPar (.app f a) (.app f' a')

private lemma ipar_lift {t t' : Term} (d c : ℕ) (h : IPar t t') :
    IPar (lift d c t) (lift d c t') := by
  induction h generalizing c with
  | var k =>
    simp only [lift]
    split_ifs <;> exact IPar.var _
  | lam hp => exact IPar.lam (par_lift d (c + 1) hp)
  | app _ ha ihf => exact IPar.app (ihf c) (par_lift d c ha)

private lemma ipar_inst_split {v₁ t' u₀ u' v₂ : Term} (c : ℕ)
    (hi : IPar v₁ t') (hu : Par u₀ u')
    (hsplit : Relation.ReflTransGen Head u₀ v₂ ∧ IPar v₂ u') :
    ∃ w, Relation.ReflTransGen Head (inst u₀ c v₁) w ∧ IPar w (inst u' c t') := by
  induction hi generalizing c with
  | var k =>
    simp only [inst]
    split_ifs
    · exact ⟨.var k, .refl, IPar.var k⟩
    · exact ⟨lift c 0 v₂, heads_lift c 0 hsplit.1, ipar_lift c 0 hsplit.2⟩
    · exact ⟨.var (k - 1), .refl, IPar.var (k - 1)⟩
  | lam hp =>
    simp only [inst]
    exact ⟨.lam (inst u₀ (c + 1) _), .refl, IPar.lam (par_inst (c + 1) hp hu)⟩
  | app _ ha ihf =>
    simp only [inst]
    rcases ihf c with ⟨w₁, hhead1, hipar1⟩
    exact ⟨.app w₁ (inst u₀ c _), heads_appL _ hhead1, IPar.app hipar1 (par_inst c ha hu)⟩

private lemma par_decomp {t u : Term} (h : Par t u) :
    ∃ v, Relation.ReflTransGen Head t v ∧ IPar v u := by
  induction h with
  | var k => exact ⟨.var k, .refl, IPar.var k⟩
  | lam hp => exact ⟨.lam _, .refl, IPar.lam hp⟩
  | app _ ha ihf =>
    rcases ihf with ⟨v₁, hhead1, hipar1⟩
    exact ⟨.app v₁ _, heads_appL _ hhead1, IPar.app hipar1 ha⟩
  | @beta t₀ t' u₀ u' ht hu iht ihu =>
    rcases iht with ⟨v₁, hhead1, hipar1⟩
    rcases ihu with ⟨v₂, hhead2, hipar2⟩
    have hstep0 : Relation.ReflTransGen Head (.app (.lam t₀) u₀) (inst u₀ 0 v₁) :=
      Relation.ReflTransGen.head (Head.beta t₀ u₀) (heads_inst u₀ 0 hhead1)
    rcases ipar_inst_split 0 hipar1 hu ⟨hhead2, hipar2⟩ with ⟨w, hheadw, hiparw⟩
    exact ⟨w, hstep0.trans hheadw, hiparw⟩

private lemma ipar_head_swap {t u w : Term} (hi : IPar t u) (hh : Head u w) :
    ∃ v, Relation.ReflTransGen Head t v ∧ IPar v w := by
  induction hi generalizing w with
  | var _ => nomatch hh
  | lam _ => nomatch hh
  | @app f f' a a' hIf hPa ihf =>
    cases hh with
    | @beta body' _ =>
      cases hIf with
      | lam hbody =>
        exact par_decomp (Par.beta hbody hPa)
    | appL _ hf' =>
      rcases ihf hf' with ⟨v₁, hhead1, hipar1⟩
      exact ⟨.app v₁ a, heads_appL a hhead1, IPar.app hipar1 hPa⟩

private lemma ipar_heads_swap {t u w : Term} (hi : IPar t u)
    (hh : Relation.ReflTransGen Head u w) :
    ∃ v, Relation.ReflTransGen Head t v ∧ IPar v w := by
  induction hh using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl => exact ⟨t, .refl, hi⟩
  | head hstep _ ih =>
    rcases ipar_head_swap hi hstep with ⟨v₁, hhead1, hipar1⟩
    rcases ih hipar1 with ⟨v, hhead2, hipar2⟩
    exact ⟨v, hhead1.trans hhead2, hipar2⟩

private def IsWHNF (t : Term) : Prop :=
  ∀ u, ¬ Head t u

private def HasWHNF (t : Term) : Prop :=
  ∃ v, Relation.ReflTransGen Head t v ∧ IsWHNF v

private lemma ipar_reflects_whnf {t u : Term} (hi : IPar t u) (hwh : IsWHNF u) : IsWHNF t := by
  induction hi with
  | var _ => intro w hw; nomatch hw
  | lam _ => intro w hw; nomatch hw
  | @app f f' a a' hIf _ ihf =>
    intro w hw
    cases hw with
    | beta body _ =>
      cases hIf with
      | lam _ => exact hwh _ (Head.beta _ _)
    | appL _ hf =>
      have hwhf' : IsWHNF f' := fun x hx => hwh _ (Head.appL a' hx)
      exact ihf hwhf' _ hf

private lemma par_reflects_hasWHNF {t u : Term} (hp : Par t u) (hwh : HasWHNF u) : HasWHNF t := by
  rcases par_decomp hp with ⟨v₁, hhead1, hipar1⟩
  rcases hwh with ⟨w, hheadu, hwhw⟩
  rcases ipar_heads_swap hipar1 hheadu with ⟨v, hhead2, hipar2⟩
  exact ⟨v, hhead1.trans hhead2, ipar_reflects_whnf hipar2 hwhw⟩

private lemma steps_reflects_hasWHNF {t u : Term}
    (hs : Relation.ReflTransGen Step t u) (hwh : HasWHNF u) : HasWHNF t := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact hwh
  | head hstep _ ih => exact par_reflects_hasWHNF (step_to_par hstep) ih

private lemma hasNormalForm_hasWHNF {t : Term} (hnf : HasNormalForm t) : HasWHNF t := by
  rcases hnf with ⟨n, htn, hn⟩
  have hwhn : IsWHNF n := fun u hu => normal_no_step hn (head_to_step hu)
  exact steps_reflects_hasWHNF htn ⟨n, .refl, hwhn⟩

private lemma heads_on_seq {f : ℕ → Term} (hf : ∀ r, Head (f r) (f (r + 1)))
    {k : ℕ} {v : Term} (h : Relation.ReflTransGen Head (f k) v) :
    ∃ m : ℕ, v = f m := by
  induction h with
  | refl => exact ⟨k, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨m, rfl⟩
    exact ⟨m + 1, (head_det (hf m) hstep).symm⟩

private lemma no_hasNormalForm_of_inf_head (t : Term)
    (hinf : ∃ f : ℕ → Term, f 0 = t ∧ ∀ r : ℕ,
      ∃ (body arg : Term) (args : List Term),
        f r = args.foldl Term.app (Term.app (Term.lam body) arg) ∧
        f (r + 1) = args.foldl Term.app (inst arg 0 body)) :
    ¬ HasNormalForm t := by
  intro hnf
  rcases hinf with ⟨f, hf0, hfstep⟩
  have hhead : ∀ r : ℕ, Head (f r) (f (r + 1)) := by
    intro r
    rcases hfstep r with ⟨body, arg, args, hr, hr1⟩
    rw [hr, hr1]
    exact head_foldl_beta body arg args
  rcases hasNormalForm_hasWHNF hnf with ⟨v, htv, hwhv⟩
  rw [← hf0] at htv
  rcases heads_on_seq hhead htv with ⟨m, rfl⟩
  exact hwhv (f (m + 1)) (hhead m)

end OMA.P_lambda_74_bits_R1_H1

theorem OMA.solution : OMA.R_lambda_74_bits_R1.H1 :=
  ⟨OMA.P_lambda_74_bits_R1_H1.preserves_hasNormalForm,
   OMA.P_lambda_74_bits_R1_H1.no_hasNormalForm_of_inf_head⟩
