import OMAReductions.R_arxiv_2003_09162_R1_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_arxiv_2003_09162_R1_H2_R1_H1

open Finset OMA.S_arxiv_2003_09162

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (x : E → ZMod 3)

private def Valid (f : E → ℤ) : Prop :=
  (∀ e, 0 < |f e| ∧ |f e| < 3) ∧ ∀ e, (f e : ZMod 3) = x e

private def imb (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ univ.filter (fun e => h e = v), f e) -
  (∑ e ∈ univ.filter (fun e => t e = v), f e)

private def defect (f : E → ℤ) : ℕ :=
  ∑ v : V, (imb t h f v).natAbs

omit [Fintype V] [DecidableEq E] in
private lemma sum_imb_eq_cut (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, imb t h f v =
      ∑ e : E, ((if h e ∈ S then f e else 0) - (if t e ∈ S then f e else 0)) := by
  simp only [imb, sum_sub_distrib]
  congr 1
  · trans (∑ v ∈ S, ∑ e : E, if h e = v then f e else 0)
    · refine sum_congr rfl fun v _ => ?_
      rw [sum_filter]
    · rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : h e ∈ S
      · rw [if_pos he, sum_eq_single (h e)]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hnot; exact absurd he hnot
      · rw [if_neg he]
        refine sum_eq_zero fun v hv => ?_
        have hne : h e ≠ v := fun heq => he (heq ▸ hv)
        simp [hne]
  · trans (∑ v ∈ S, ∑ e : E, if t e = v then f e else 0)
    · refine sum_congr rfl fun v _ => ?_
      rw [sum_filter]
    · rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : t e ∈ S
      · rw [if_pos he, sum_eq_single (t e)]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hnot; exact absurd he hnot
      · rw [if_neg he]
        refine sum_eq_zero fun v hv => ?_
        have hne : t e ≠ v := fun heq => he (heq ▸ hv)
        simp [hne]

omit [DecidableEq E] in
private lemma sum_imb_univ (f : E → ℤ) : ∑ v : V, imb t h f v = 0 := by
  rw [sum_imb_eq_cut]
  simp

omit [Fintype V] [DecidableEq E] in
private lemma imb_dvd_three (f : E → ℤ) (hf : ∀ e, (f e : ZMod 3) = x e)
    (hcons : ∀ v, (∑ e ∈ univ.filter (fun e => h e = v), x e) =
      ∑ e ∈ univ.filter (fun e => t e = v), x e) (v : V) :
    (3 : ℤ) ∣ imb t h f v := by
  change ((3 : ℕ) : ℤ) ∣ imb t h f v
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [imb, Int.cast_sub, Int.cast_sum, hf]
  rw [hcons v, sub_self]

private def ResStep (f : E → ℤ) (u w : V) : Prop :=
  ∃ e : E, (t e = u ∧ h e = w ∧ f e < 0) ∨ (t e = w ∧ h e = u ∧ 0 < f e)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma reach_to_path (f : E → ℤ) {v₀ w : V}
    (hreach : Relation.ReflTransGen (ResStep t h f) v₀ w) :
    ∃ (m : ℕ) (p : Fin (m + 1) → V),
      p 0 = v₀ ∧ p (Fin.last m) = w ∧
      ∀ i : Fin m, ResStep t h f (p i.castSucc) (p i.succ) := by
  induction hreach with
  | refl =>
    exact ⟨0, fun _ => v₀, rfl, rfl, fun i => Fin.elim0 i⟩
  | @tail b c _ hstep ih =>
    obtain ⟨m, p, hp0, hpm, hpstep⟩ := ih
    let q : Fin (m + 2) → V := fun j => if hj : j.val < m + 1 then p ⟨j.val, hj⟩ else c
    refine ⟨m + 1, q, ?_, ?_, ?_⟩
    · simp [q, hp0]
    · simp [q]
    · intro i
      by_cases hi : i.val < m
      · have h1 : i.castSucc.val < m + 1 := by simp; omega
        have h2 : i.succ.val < m + 1 := by simp; omega
        simp only [q, h1, h2, ↓reduceDIte]
        exact hpstep ⟨i.val, hi⟩
      · have him : i.val = m := by omega
        have h1 : i.castSucc.val < m + 1 := by simp; omega
        have h2 : ¬ (i.succ.val < m + 1) := by simp; omega
        simp only [q, h1, h2, ↓reduceDIte]
        have hlast : (⟨i.castSucc.val, h1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [him])
        rw [hlast, hpm]
        exact hstep

omit [Fintype E] [DecidableEq E] in
private lemma exists_inj_path (f : E → ℤ) {v₀ w : V}
    (hreach : Relation.ReflTransGen (ResStep t h f) v₀ w) :
    ∃ (m : ℕ) (p : Fin (m + 1) → V),
      p 0 = v₀ ∧ p (Fin.last m) = w ∧
      Function.Injective p ∧
      ∀ i : Fin m, ResStep t h f (p i.castSucc) (p i.succ) := by
  classical
  have hex : ∃ m : ℕ, ∃ p : Fin (m + 1) → V,
      p 0 = v₀ ∧ p (Fin.last m) = w ∧
      ∀ i : Fin m, ResStep t h f (p i.castSucc) (p i.succ) := reach_to_path t h f hreach
  let m := Nat.find hex
  obtain ⟨p, hp0, hpm, hpstep⟩ := Nat.find_spec hex
  refine ⟨m, p, hp0, hpm, ?_, hpstep⟩
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let d := b.val - a.val
  have hd_pos : 0 < d := by omega
  have hm' : m - d < m := by omega
  have hle : d ≤ m := by omega
  let q : Fin (m - d + 1) → V := fun i =>
    if h1 : i.val ≤ a.val then p ⟨i.val, by omega⟩
    else p ⟨i.val + d, by omega⟩
  have hq0 : q 0 = v₀ := by
    simp only [q, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hp0
  have hqlast : q (Fin.last (m - d)) = w := by
    by_cases ha : m - d ≤ a.val
    · have hbm : b.val = m := by omega
      have hbd : m - d = a.val := by omega
      simp only [q, Fin.val_last, ha, ↓reduceDIte]
      have : (⟨m - d, by omega⟩ : Fin (m + 1)) = a := Fin.ext hbd
      rw [this, hab]
      have : b = Fin.last m := Fin.ext hbm
      rw [this, hpm]
    · simp only [q, Fin.val_last, ha, ↓reduceDIte]
      have : (⟨m - d + d, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
      rw [this, hpm]
  have hqstep : ∀ i : Fin (m - d), ResStep t h f (q i.castSucc) (q i.succ) := by
    intro i
    by_cases h1 : i.val + 1 ≤ a.val
    · have h0 : i.val ≤ a.val := by omega
      simp only [q, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      exact hpstep ⟨i.val, by omega⟩
    · by_cases h0 : i.val ≤ a.val
      · have hia : i.val = a.val := by omega
        simp only [q, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        have heq1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext hia
        have heq2 : (⟨i.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨b.val, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, hab, heq2]
        exact hpstep ⟨b.val, by omega⟩
      · simp only [q, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        have heq1 : (⟨i.val + d, by omega⟩ : Fin (m + 1)) = (⟨i.val + d, by omega⟩ : Fin m).castSucc :=
          Fin.ext rfl
        have heq2 : (⟨i.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨i.val + d, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]
        exact hpstep ⟨i.val + d, by omega⟩
  exact Nat.find_min hex hm' ⟨q, hq0, hqlast, hqstep⟩

omit [Fintype V] in
private lemma imb_update_add (f : E → ℤ) (e₀ : E) (δ : ℤ) (v : V) :
    imb t h (Function.update f e₀ (f e₀ + δ)) v =
      imb t h f v + (if h e₀ = v then δ else 0) - (if t e₀ = v then δ else 0) := by
  simp only [imb, sum_filter]
  have h1 : (∑ e : E, if h e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
      (∑ e : E, if h e = v then f e else 0) + (if h e₀ = v then δ else 0) := by
    rw [← add_sum_erase _ _ (mem_univ e₀), ← add_sum_erase _ _ (mem_univ e₀)]
    have hrest : ∑ e ∈ univ.erase e₀, (if h e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
        ∑ e ∈ univ.erase e₀, (if h e = v then f e else 0) := by
      refine sum_congr rfl fun e he => ?_
      rw [Function.update_of_ne (mem_erase.mp he).1]
    rw [hrest, Function.update_self]
    split_ifs <;> ring
  have h2 : (∑ e : E, if t e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
      (∑ e : E, if t e = v then f e else 0) + (if t e₀ = v then δ else 0) := by
    rw [← add_sum_erase _ _ (mem_univ e₀), ← add_sum_erase _ _ (mem_univ e₀)]
    have hrest : ∑ e ∈ univ.erase e₀, (if t e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
        ∑ e ∈ univ.erase e₀, (if t e = v then f e else 0) := by
      refine sum_congr rfl fun e he => ?_
      rw [Function.update_of_ne (mem_erase.mp he).1]
    rw [hrest, Function.update_self]
    split_ifs <;> ring
  rw [h1, h2]
  ring

omit [Fintype V] in
private lemma augment_chain (f : E → ℤ) (hf : Valid x f) :
    ∀ (m : ℕ) (p : Fin (m + 1) → V) (e : Fin m → E),
      Function.Injective e →
      (∀ i : Fin m, (t (e i) = p i.castSucc ∧ h (e i) = p i.succ ∧ f (e i) < 0) ∨
                    (t (e i) = p i.succ ∧ h (e i) = p i.castSucc ∧ 0 < f (e i))) →
      ∃ g : E → ℤ, Valid x g ∧
        (∀ e₀, (∀ i : Fin m, e i ≠ e₀) → g e₀ = f e₀) ∧
        ∀ v : V, imb t h g v = imb t h f v +
          (if p (Fin.last m) = v then 3 else 0) - (if p 0 = v then 3 else 0)
  | 0, p, _, _, _ => by
    refine ⟨f, hf, fun _ _ => rfl, fun v => ?_⟩
    have : Fin.last 0 = (0 : Fin 1) := rfl
    rw [this]; ring
  | m + 1, p, e, he_inj, hstep => by
    let p' : Fin (m + 1) → V := fun i => p i.castSucc
    let e' : Fin m → E := fun i => e i.castSucc
    have he'_inj : Function.Injective e' := fun a b hab => Fin.castSucc_injective _ (he_inj hab)
    have hstep' : ∀ i : Fin m, (t (e' i) = p' i.castSucc ∧ h (e' i) = p' i.succ ∧ f (e' i) < 0) ∨
        (t (e' i) = p' i.succ ∧ h (e' i) = p' i.castSucc ∧ 0 < f (e' i)) := by
      intro i
      simpa [p', e'] using hstep i.castSucc
    obtain ⟨g0, hg0_val, hg0_eq, hg0_imb⟩ := augment_chain f hf m p' e' he'_inj hstep'
    let eLast : E := e (Fin.last m)
    have hg0_last : g0 eLast = f eLast := by
      apply hg0_eq
      intro i heq
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      exact hne (he_inj heq)
    let δ : ℤ := if f eLast < 0 then 3 else -3
    let g : E → ℤ := Function.update g0 eLast (g0 eLast + δ)
    have hg_val : Valid x g := by
      refine ⟨fun e₀ => ?_, fun e₀ => ?_⟩
      · by_cases he : e₀ = eLast
        · subst he
          simp only [g, Function.update_self, hg0_last, δ]
          have hb := hf.1 eLast
          rw [lt_abs, abs_lt] at hb
          split_ifs with hlt
          · rw [abs_of_pos (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega
        · simp only [g, Function.update_of_ne he]
          exact hg0_val.1 e₀
      · by_cases he : e₀ = eLast
        · subst he
          simp only [g, Function.update_self, hg0_last, δ, Int.cast_add]
          rw [hf.2 eLast]
          split_ifs <;> simp [show (3 : ZMod 3) = 0 from rfl]
        · simp only [g, Function.update_of_ne he]
          exact hg0_val.2 e₀
    have hg_eq : ∀ e₀, (∀ i : Fin (m + 1), e i ≠ e₀) → g e₀ = f e₀ := by
      intro e₀ hne
      have hneL : e₀ ≠ eLast := Ne.symm (hne (Fin.last m))
      simp only [g, Function.update_of_ne hneL]
      exact hg0_eq e₀ fun i => hne i.castSucc
    refine ⟨g, hg_val, hg_eq, fun v => ?_⟩
    have himb := imb_update_add t h g0 eLast δ v
    change imb t h g v = _ at himb
    rw [himb, hg0_imb v]
    have hlast_step := hstep (Fin.last m)
    have hcs : p' (Fin.last m) = p (Fin.last m).castSucc := rfl
    have h0 : p' 0 = p 0 := rfl
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hcs, h0]
    rcases hlast_step with ⟨htl, hhl, hneg⟩ | ⟨htl, hhl, hpos⟩
    · have hδ : δ = 3 := if_pos hneg
      rw [hδ, htl, hhl, hsucc]
      ring
    · have hδ : δ = -3 := if_neg (not_lt.mpr hpos.le)
      rw [hδ, htl, hhl, hsucc]
      split_ifs <;> ring

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma edges_inj_of_path_inj (f : E → ℤ) {m : ℕ} (p : Fin (m + 1) → V) (e : Fin m → E)
    (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, (t (e i) = p i.castSucc ∧ h (e i) = p i.succ ∧ f (e i) < 0) ∨
                          (t (e i) = p i.succ ∧ h (e i) = p i.castSucc ∧ 0 < f (e i))) :
    Function.Injective e := by
  intro i j hij
  have h1 := hstep i
  have h2 := hstep j
  rw [hij] at h1
  rcases h1 with ⟨ht1, hh1, _⟩ | ⟨ht1, hh1, _⟩ <;>
  rcases h2 with ⟨ht2, hh2, _⟩ | ⟨ht2, hh2, _⟩
  · exact Fin.castSucc_injective _ (hp_inj (ht1.symm.trans ht2))
  · have hA : i.castSucc = j.succ := hp_inj (ht1.symm.trans ht2)
    have hB : i.succ = j.castSucc := hp_inj (hh1.symm.trans hh2)
    have hAv := congrArg Fin.val hA
    have hBv := congrArg Fin.val hB
    simp only [Fin.val_castSucc, Fin.val_succ] at hAv hBv
    omega
  · have hA : i.succ = j.castSucc := hp_inj (ht1.symm.trans ht2)
    have hB : i.castSucc = j.succ := hp_inj (hh1.symm.trans hh2)
    have hAv := congrArg Fin.val hA
    have hBv := congrArg Fin.val hB
    simp only [Fin.val_castSucc, Fin.val_succ] at hAv hBv
    omega
  · exact Fin.succ_injective _ (hp_inj (ht1.symm.trans ht2))

private lemma exists_lifting (hx0 : ∀ e, x e ≠ 0)
    (hcons : ∀ v, (∑ e ∈ univ.filter (fun e => h e = v), x e) =
      ∑ e ∈ univ.filter (fun e => t e = v), x e) :
    ∃ f, IsNowhereZeroFlow t h 3 f := by
  classical
  let f₀ : E → ℤ := fun e => ((x e).val : ℤ)
  have hf₀ : Valid x f₀ := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have hlt : (x e).val < 3 := ZMod.val_lt (x e)
      have hne : (x e).val ≠ 0 := by
        intro hz
        exact hx0 e ((ZMod.val_eq_zero (x e)).mp hz)
      simp only [f₀, abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    · simp [f₀]
  have hex_k : ∃ k : ℕ, ∃ f : E → ℤ, Valid x f ∧ defect t h f = k :=
    ⟨defect t h f₀, f₀, hf₀, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨f, hf_val, hf_def⟩ := Nat.find_spec hex_k
  have hmin : ∀ g : E → ℤ, Valid x g → k₀ ≤ defect t h g := by
    intro g hg
    exact Nat.find_min' hex_k ⟨g, hg, rfl⟩
  by_cases hk0 : k₀ = 0
  · refine ⟨f, hf_val.1, fun v => ?_⟩
    have hsum0 : ∑ u : V, (imb t h f u).natAbs = 0 := hk0 ▸ hf_def
    have hv0 : (imb t h f v).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) v (mem_univ v)
    have himb0 : imb t h f v = 0 := Int.natAbs_eq_zero.mp hv0
    unfold imb at himb0
    omega
  · exfalso
    have hex_pos : ∃ v₀ : V, 0 < imb t h f v₀ := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ v : V, imb t h f v = 0 := by
        have hsum0 := sum_imb_univ t h f
        intro v
        by_contra hne
        have hlt : imb t h f v < 0 := lt_of_le_of_ne (hno v) hne
        have hsum_neg : ∑ u : V, imb t h f u < 0 := by
          have hlt' := Finset.sum_lt_sum (s := univ) (f := fun u => imb t h f u) (g := fun _ => (0 : ℤ))
            (fun u _ => hno u) ⟨v, mem_univ v, hlt⟩
          simpa using hlt'
        omega
      have : defect t h f = 0 := by
        simp [defect, hall0]
      omega
    obtain ⟨v₀, hv₀_pos⟩ := hex_pos
    have hv₀_ge3 : 3 ≤ imb t h f v₀ := by
      obtain ⟨c, hc⟩ := imb_dvd_three t h x f hf_val.2 hcons v₀
      omega
    have hreach_nonneg : ∀ w : V, Relation.ReflTransGen (ResStep t h f) v₀ w →
        0 ≤ imb t h f w := by
      intro w hreach
      by_contra hneg
      push Not at hneg
      have hw_le : imb t h f w ≤ -3 := by
        obtain ⟨c, hc⟩ := imb_dvd_three t h x f hf_val.2 hcons w
        omega
      obtain ⟨m, p, hp0, hpm, hp_inj, hp_step⟩ := exists_inj_path t h f hreach
      choose e he_step using hp_step
      have he_inj : Function.Injective e := edges_inj_of_path_inj t h f p e hp_inj he_step
      obtain ⟨g, hg_val, _, hg_imb⟩ := augment_chain t h x f hf_val m p e he_inj he_step
      have hv₀_ne_w : v₀ ≠ w := by intro heq; rw [heq] at hv₀_pos; omega
      have hdrop : defect t h g + 6 = defect t h f := by
        simp only [defect]
        have hterm : ∀ v : V, (imb t h g v).natAbs +
            (if v = w then 3 else 0) + (if v = v₀ then 3 else 0) = (imb t h f v).natAbs := by
          intro v
          rw [hg_imb v, hp0, hpm]
          by_cases hvw : v = w
          · subst hvw
            have hne : v₀ ≠ v := hv₀_ne_w
            simp only [↓reduceIte, if_neg hne, if_neg (Ne.symm hne)]
            omega
          · by_cases hvv0 : v = v₀
            · subst hvv0
              have hne : w ≠ v := Ne.symm hv₀_ne_w
              simp only [↓reduceIte, if_neg hne, if_neg (Ne.symm hne)]
              omega
            · simp only [if_neg hvw, if_neg hvv0, if_neg (Ne.symm hvw), if_neg (Ne.symm hvv0)]
              omega
        have hsum := Finset.sum_congr rfl fun v (_ : v ∈ univ) => hterm v
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hsum
        omega
      have hge := hmin g hg_val
      omega
    let S : Finset V := univ.filter fun w => Relation.ReflTransGen (ResStep t h f) v₀ w
    have hv₀_mem : v₀ ∈ S := mem_filter.mpr ⟨mem_univ v₀, Relation.ReflTransGen.refl⟩
    have hsum_pos : 3 ≤ ∑ w ∈ S, imb t h f w := by
      have h1 : imb t h f v₀ ≤ ∑ w ∈ S, imb t h f w :=
        Finset.single_le_sum (fun w hw => hreach_nonneg w (mem_filter.mp hw).2) hv₀_mem
      omega
    have hsum_nonpos : ∑ w ∈ S, imb t h f w ≤ 0 := by
      rw [sum_imb_eq_cut]
      apply Finset.sum_nonpos
      intro e _
      by_cases hh : h e ∈ S <;> by_cases ht : t e ∈ S
      · simp [hh, ht]
      · simp only [hh, ht, ↓reduceIte, sub_zero]
        by_contra hpos
        push Not at hpos
        have hstep : ResStep t h f (h e) (t e) := ⟨e, Or.inr ⟨rfl, rfl, hpos⟩⟩
        have hreach : Relation.ReflTransGen (ResStep t h f) v₀ (t e) :=
          Relation.ReflTransGen.tail (mem_filter.mp hh).2 hstep
        exact ht (mem_filter.mpr ⟨mem_univ (t e), hreach⟩)
      · simp only [hh, ht, ↓reduceIte, zero_sub]
        by_contra hpos
        push Not at hpos
        have hneg : f e < 0 := by omega
        have hstep : ResStep t h f (t e) (h e) := ⟨e, Or.inl ⟨rfl, rfl, hneg⟩⟩
        have hreach : Relation.ReflTransGen (ResStep t h f) v₀ (h e) :=
          Relation.ReflTransGen.tail (mem_filter.mp ht).2 hstep
        exact hh (mem_filter.mpr ⟨mem_univ (h e), hreach⟩)
      · simp [hh, ht]
    omega

end

end OMA.P_arxiv_2003_09162_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2003_09162_R1_H2_R1.H1 := by
  intro V E _ _ _ t h x hx0 hcons
  classical
  exact OMA.P_arxiv_2003_09162_R1_H2_R1_H1.exists_lifting t h x hx0 hcons
