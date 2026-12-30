import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1_H2_R1

/-
Proof of opg-3-flow-conjecture.R1.H1.R1.H2.R1.H1:
Every 5-edge-connected multigraph on |V| <= 10 vertices admits a nowhere-zero 3-flow.

Proof outline:
1. Tutte lifting: any nowhere-zero ZMod 3 flow lifts to an integer nowhere-zero 3-flow.
2. Z3-connected subgraph contraction: contracting C_2 (parallel edges), W_4 (5-vertex wheel),
   or K_{3,3}+2e (6 vertices, 11 edges) preserves cut bounds and lifts ZMod 3 flows.
3. Elementary simple-graph combinatorics (double counting cherries and a local W_4 max-degree-1
   lemma) proves there are no simple W_4-free, (K_{3,3}+2e)-free graphs on 3 <= n <= 8 with
   at most one vertex of degree < 5, nor on n = 9 with a vertex w of degree >= 6 non-adjacent
   to the special vertex.
4. For n = 10: a simple W_4-free graph with delta >= 5 is either triangle-free (hence K_{5,5},
   which has an explicit ZMod 3 flow) or contains a triangle a-b-c, where triangle lifting
   reduces to n = 9 with a special vertex a and w = {b, c} of degree >= 6 non-adjacent to a.
-/

namespace OMA.P_opg_3_flow_conjecture_R1_H1_R1_H2_R1_H1

open OMA.S_opg_3_flow_conjecture
open scoped Classical

/- ========================================================================== -/
/- Section 1: Net flows, ZMod 3 flows, and Tutte lifting                       -/
/- ========================================================================== -/

private def netFlow {V E G : Type*} [Fintype E] [DecidableEq V] [AddCommGroup G]
    (tail head : E → V) (f : E → G) (v : V) : G :=
  (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
  (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e)

private def IsZ3Flow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 3) : Prop :=
  (∀ e, g e ≠ 0) ∧ ∀ v, netFlow tail head g v = 0

private def HasZ3Flow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  ∃ g : E → ZMod 3, IsZ3Flow tail head g

private lemma sum_filter_eq_sum_ite {E G : Type*} [Fintype E] [AddCommMonoid G]
    (p : E → Prop) [DecidablePred p] (f : E → G) :
    ∑ e ∈ Finset.univ.filter p, f e = ∑ e : E, if p e then f e else 0 := by
  rw [Finset.sum_filter]

private lemma sum_netFlow_subset {V E G : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup G] (tail head : E → V) (f : E → G) (S : Finset V) :
    ∑ v ∈ S, netFlow tail head f v =
      (∑ e ∈ Finset.univ.filter (fun e => head e ∈ S ∧ tail e ∉ S), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => tail e ∈ S ∧ head e ∉ S), f e) := by
  have h1 : ∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => head e = v), f e =
      ∑ e ∈ Finset.univ.filter (fun e => head e ∈ S), f e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : head e ∈ S
    · rw [if_pos he, Finset.sum_ite_eq S (head e), if_pos he]
    · rw [if_neg he, Finset.sum_ite_eq S (head e), if_neg he]
  have h2 : ∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e =
      ∑ e ∈ Finset.univ.filter (fun e => tail e ∈ S), f e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : tail e ∈ S
    · rw [if_pos he, Finset.sum_ite_eq S (tail e), if_pos he]
    · rw [if_neg he, Finset.sum_ite_eq S (tail e), if_neg he]
  unfold netFlow
  rw [Finset.sum_sub_distrib, h1, h2]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e ∈ S <;> by_cases ht : tail e ∈ S <;> simp [hh, ht]

private lemma sum_netFlow_univ {V E G : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup G] (tail head : E → V) (f : E → G) :
    ∑ v : V, netFlow tail head f v = 0 := by
  have h := sum_netFlow_subset tail head f Finset.univ
  simp at h
  exact h

private lemma netFlow_cast_zmod3 {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) :
    ((netFlow tail head f v : ℤ) : ZMod 3) =
      netFlow tail head (fun e => (f e : ZMod 3)) v := by
  unfold netFlow
  push_cast
  rfl

private lemma netFlow_update {V E G : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [AddCommGroup G] (tail head : E → V) (f : E → G) (e₀ : E) (δ : G) (v : V) :
    netFlow tail head (Function.update f e₀ (f e₀ + δ)) v =
      netFlow tail head f v +
        (if head e₀ = v then δ else 0) -
        (if tail e₀ = v then δ else 0) := by
  unfold netFlow
  have hA : ∑ e ∈ Finset.univ.filter (fun e => head e = v),
        Function.update f e₀ (f e₀ + δ) e =
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) +
        (if head e₀ = v then δ else 0) := by
    simp only [Finset.sum_filter]
    have hsplit : ∀ e : E,
        (if head e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
        (if head e = v then f e else 0) +
          (if e = e₀ then (if head e₀ = v then δ else 0) else 0) := by
      intro e
      by_cases he : e = e₀
      · subst he; by_cases hv : head e = v <;> simp [hv]
      · simp [he]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hB : ∑ e ∈ Finset.univ.filter (fun e => tail e = v),
        Function.update f e₀ (f e₀ + δ) e =
      (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) +
        (if tail e₀ = v then δ else 0) := by
    simp only [Finset.sum_filter]
    have hsplit : ∀ e : E,
        (if tail e = v then Function.update f e₀ (f e₀ + δ) e else 0) =
        (if tail e = v then f e else 0) +
          (if e = e₀ then (if tail e₀ = v then δ else 0) else 0) := by
      intro e
      by_cases he : e = e₀
      · subst he; by_cases hv : tail e = v <;> simp [hv]
      · simp [he]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hA, hB]
  abel

private lemma exists_nodup_path {V : Type*} {R : V → V → Prop} {s t : V}
    (h : Relation.ReflTransGen R s t) :
    ∃ L : List V, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
      L.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[s], List.nodup_singleton s, rfl, rfl, List.isChain_singleton s⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hnd, hhd, hlast, hch⟩
    by_cases hc : c ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hc
      refine ⟨L₁ ++ [c], ?_, ?_, ?_, ?_⟩
      · have hnd1 : (L₁ ++ c :: L₂).Nodup := hnd
        have hsub : List.Sublist (L₁ ++ [c]) (L₁ ++ c :: L₂) :=
          List.Sublist.append (List.Sublist.refl L₁) (List.cons_sublist_cons.mpr (List.nil_sublist L₂))
        exact hnd1.sublist hsub
      · cases L₁ with
        | nil => simpa using hhd
        | cons x xs => simpa using hhd
      · simp
      · have hch' : (L₁ ++ c :: L₂).IsChain R := hch
        rw [List.isChain_append] at hch' ⊢
        refine ⟨hch'.1, List.isChain_singleton c, ?_⟩
        intro a ha b hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        exact hch'.2.2 a ha c (by simp)
    · refine ⟨L ++ [c], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton c, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => hc (h ▸ hx)⟩
      · cases L with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton c, ?_⟩
        intro a ha d hd
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        subst hd
        have hab : a = b := by
          rw [Option.mem_def] at ha
          rw [hlast] at ha
          exact (Option.some.inj ha).symm
        subst hab
        exact hbc

private lemma int3flow_of_z3flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hg : HasZ3Flow tail head) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  rcases hg with ⟨g, hgnz, hgbal⟩
  let Valid (f : E → ℤ) : Prop := (∀ e, (f e : ZMod 3) = g e) ∧ ∀ e, |f e| < 3
  let Phi (f : E → ℤ) : ℕ := ∑ v : V, (netFlow tail head f v).natAbs
  have hvalid0 : Valid (fun e => if g e = 1 then (1 : ℤ) else -1) := by
    constructor
    · intro e
      have hge := hgnz e
      by_cases h1 : g e = 1
      · simp [h1]
      · simp only [if_neg h1, Int.cast_neg, Int.cast_one]
        have hcases : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → -1 = x := by decide
        exact hcases (g e) hge h1
    · intro e
      by_cases h1 : g e = 1 <;> simp [h1]
  suffices hmain : ∀ k : ℕ, ∀ f : E → ℤ, Valid f → Phi f = k →
      ∃ f' : E → ℤ, IsNowhereZeroFlow tail head 3 f' by
    exact hmain (Phi _) _ hvalid0 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hvf hphi
    have hfnz : ∀ e, f e ≠ 0 := by
      intro e h0
      have := hvf.1 e
      rw [h0, Int.cast_zero] at this
      exact hgnz e this.symm
    have hdiv3 : ∀ v, (3 : ℤ) ∣ netFlow tail head f v := by
      intro v
      have h0 : ((netFlow tail head f v : ℤ) : ZMod 3) = 0 := by
        rw [netFlow_cast_zmod3]
        have hfeq : (fun e => (f e : ZMod 3)) = g := funext hvf.1
        rw [hfeq]
        exact hgbal v
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    by_cases hk0 : k = 0
    · refine ⟨f, fun e => ⟨abs_pos.mpr (hfnz e), hvf.2 e⟩, fun v => ?_⟩
      have hsum0 : ∑ u : V, (netFlow tail head f u).natAbs = 0 := hphi.trans hk0
      have hv0 : (netFlow tail head f v).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
      have hnf0 : netFlow tail head f v = 0 := Int.natAbs_eq_zero.mp hv0
      unfold netFlow at hnf0
      omega
    · have hex_pos : ∃ s : V, 0 < netFlow tail head f s := by
        by_contra hnopos
        push Not at hnopos
        have hall0 : ∀ v : V, netFlow tail head f v = 0 := by
          have hsum := sum_netFlow_univ tail head f
          intro v
          by_contra hvne
          have hvneg : netFlow tail head f v < 0 := lt_of_le_of_ne (hnopos v) hvne
          have hlt : ∑ u : V, netFlow tail head f u < 0 := by
            have h1 : ∑ u ∈ Finset.univ.erase v, netFlow tail head f u ≤ 0 :=
              Finset.sum_nonpos (fun u _ => hnopos u)
            have h2 := Finset.add_sum_erase Finset.univ (netFlow tail head f) (Finset.mem_univ v)
            omega
          omega
        have hk0' : k = 0 := by
          rw [← hphi]
          exact Finset.sum_eq_zero (fun v _ => by simp [hall0 v])
        exact hk0 hk0'
      rcases hex_pos with ⟨s, hspos⟩
      have hs3 : 3 ≤ netFlow tail head f s := by
        rcases hdiv3 s with ⟨q, hq⟩
        omega
      let Step (u w : V) : Prop :=
        ∃ e : E, (tail e = u ∧ head e = w ∧ f e < 0) ∨ (head e = u ∧ tail e = w ∧ 0 < f e)
      let S : Finset V := Finset.univ.filter (Relation.ReflTransGen Step s)
      have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
      by_cases ht_ex : ∃ t ∈ S, netFlow tail head f t < 0
      · rcases ht_ex with ⟨t, htS, htneg⟩
        have ht3 : netFlow tail head f t ≤ -3 := by
          rcases hdiv3 t with ⟨q, hq⟩
          omega
        have hst : s ≠ t := by intro h; subst h; omega
        have hreach : Relation.ReflTransGen Step s t := (Finset.mem_filter.mp htS).2
        obtain ⟨L, hnd, hhd, hlast, hch⟩ := exists_nodup_path hreach
        -- Clean induction tracking that only edges with both endpoints in P are modified:
        have hpath_update' :
            ∀ (P : List V), P.Nodup → P.IsChain Step →
              ∀ (u w : V), P.head? = some u → P.getLast? = some w →
              ∃ f' : E → ℤ, Valid f' ∧
                (∀ e : E, (tail e ∉ P ∨ head e ∉ P) → f' e = f e) ∧
                (∀ v : V, netFlow tail head f' v =
                  netFlow tail head f v +
                    (if v = w then 3 else 0) -
                    (if v = u then 3 else 0)) := by
          intro P
          induction P with
          | nil =>
            intro _ _ u _ hhd'; simp at hhd'
          | cons x xs ihP =>
            cases xs with
            | nil =>
              intro _ _ u w hhd' hlast'
              simp only [List.head?_cons, Option.some.injEq] at hhd'
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
              subst hhd'; subst hlast'
              exact ⟨f, hvf, fun _ _ => rfl, fun v => by simp⟩
            | cons y ys =>
              intro hnd' hch' u w hhd' hlast'
              simp only [List.head?_cons, Option.some.injEq] at hhd'
              subst hhd'
              have hnd_tail : (y :: ys).Nodup := (List.nodup_cons.mp hnd').2
              have hx_notin : x ∉ y :: ys := (List.nodup_cons.mp hnd').1
              have hch_xy : Step x y := (List.isChain_cons_cons.mp hch').1
              have hch_tail : (y :: ys).IsChain Step := (List.isChain_cons_cons.mp hch').2
              have hlast_tail : (y :: ys).getLast? = some w := by
                simpa using hlast'
              obtain ⟨f1, hvf1, hsame1, hnf1⟩ := ihP hnd_tail hch_tail y w rfl hlast_tail
              rcases hch_xy with ⟨e₀, ⟨ht₀, hh₀, hf₀⟩ | ⟨hh₀, ht₀, hf₀⟩⟩
              · have he₀_same : f1 e₀ = f e₀ := hsame1 e₀ (Or.inl (by rw [ht₀]; exact hx_notin))
                let f2 := Function.update f1 e₀ (f1 e₀ + 3)
                refine ⟨f2, ⟨?_, ?_⟩, ?_, ?_⟩
                · intro e
                  by_cases he : e = e₀
                  · subst he
                    simp only [f2, Function.update_self, Int.cast_add, Int.cast_ofNat]
                    have h3 : (3 : ZMod 3) = 0 := rfl
                    rw [h3, add_zero]; exact hvf1.1 e
                  · simp [f2, Function.update_of_ne he, hvf1.1 e]
                · intro e
                  by_cases he : e = e₀
                  · subst he
                    have hlt := hvf.2 e
                    simp only [f2, Function.update_self, he₀_same]
                    rw [abs_lt] at hlt ⊢; omega
                  · simp [f2, Function.update_of_ne he, hvf1.2 e]
                · intro e henot
                  have hne : e ≠ e₀ := by
                    intro heq; subst heq
                    rcases henot with h | h
                    · exact h (by rw [ht₀]; exact List.mem_cons_self)
                    · exact h (by rw [hh₀]; exact List.mem_cons_of_mem x List.mem_cons_self)
                  rw [show f2 e = f1 e from Function.update_of_ne hne _ _]
                  apply hsame1 e
                  rcases henot with h | h
                  · exact Or.inl (fun hm => h (List.mem_cons_of_mem x hm))
                  · exact Or.inr (fun hm => h (List.mem_cons_of_mem x hm))
                · intro v
                  rw [netFlow_update, hnf1, hh₀, ht₀]
                  have hxy : x ≠ y := fun h => hx_notin (h ▸ List.mem_cons_self)
                  by_cases hvy : v = y
                  · subst hvy; simp [hxy, hxy.symm]
                  · by_cases hvx : v = x
                    · subst hvx; simp [hxy, hxy.symm]
                    · simp [hvy, hvx, Ne.symm hvy, Ne.symm hvx]
              · have he₀_same : f1 e₀ = f e₀ := hsame1 e₀ (Or.inr (by rw [hh₀]; exact hx_notin))
                let f2 := Function.update f1 e₀ (f1 e₀ + (-3))
                refine ⟨f2, ⟨?_, ?_⟩, ?_, ?_⟩
                · intro e
                  by_cases he : e = e₀
                  · subst he
                    simp only [f2, Function.update_self, Int.cast_add, Int.cast_neg, Int.cast_ofNat]
                    have h3 : (3 : ZMod 3) = 0 := rfl
                    rw [h3, neg_zero, add_zero]; exact hvf1.1 e
                  · simp [f2, Function.update_of_ne he, hvf1.1 e]
                · intro e
                  by_cases he : e = e₀
                  · subst he
                    have hlt := hvf.2 e
                    simp only [f2, Function.update_self, he₀_same]
                    rw [abs_lt] at hlt ⊢; omega
                  · simp [f2, Function.update_of_ne he, hvf1.2 e]
                · intro e henot
                  have hne : e ≠ e₀ := by
                    intro heq; subst heq
                    rcases henot with h | h
                    · exact h (by rw [ht₀]; exact List.mem_cons_of_mem x List.mem_cons_self)
                    · exact h (by rw [hh₀]; exact List.mem_cons_self)
                  rw [show f2 e = f1 e from Function.update_of_ne hne _ _]
                  apply hsame1 e
                  rcases henot with h | h
                  · exact Or.inl (fun hm => h (List.mem_cons_of_mem x hm))
                  · exact Or.inr (fun hm => h (List.mem_cons_of_mem x hm))
                · intro v
                  rw [netFlow_update, hnf1, hh₀, ht₀]
                  have hxy : x ≠ y := fun h => hx_notin (h ▸ List.mem_cons_self)
                  by_cases hvy : v = y
                  · subst hvy; simp [hxy, hxy.symm]
                  · by_cases hvx : v = x
                    · subst hvx; simp [hxy, hxy.symm]; omega
                    · simp [hvy, hvx, Ne.symm hvy, Ne.symm hvx]
        obtain ⟨f', hvf', _, hnf'⟩ := hpath_update' L hnd hch s t hhd hlast
        have hphilt : Phi f' < k := by
          rw [← hphi]
          unfold Phi
          have h1 : ∀ v : V, v ≠ s → v ≠ t →
              (netFlow tail head f' v).natAbs = (netFlow tail head f v).natAbs := by
            intro v hvs hvt
            rw [hnf' v, if_neg hvt, if_neg hvs]; simp
          have hs_dec : (netFlow tail head f' s).natAbs + 3 = (netFlow tail head f s).natAbs := by
            rw [hnf' s, if_neg hst, if_pos rfl]; omega
          have ht_dec : (netFlow tail head f' t).natAbs + 3 = (netFlow tail head f t).natAbs := by
            rw [hnf' t, if_pos rfl, if_neg hst.symm]; omega
          have hsum1 := Finset.add_sum_erase Finset.univ (fun v => (netFlow tail head f' v).natAbs) (Finset.mem_univ s)
          have hsum2 := Finset.add_sum_erase Finset.univ (fun v => (netFlow tail head f v).natAbs) (Finset.mem_univ s)
          have ht_er : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
          have hsum3 := Finset.add_sum_erase (Finset.univ.erase s) (fun v => (netFlow tail head f' v).natAbs) ht_er
          have hsum4 := Finset.add_sum_erase (Finset.univ.erase s) (fun v => (netFlow tail head f v).natAbs) ht_er
          have hrest : ∑ v ∈ (Finset.univ.erase s).erase t, (netFlow tail head f' v).natAbs =
              ∑ v ∈ (Finset.univ.erase s).erase t, (netFlow tail head f v).natAbs := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvt : v ≠ t := (Finset.mem_erase.mp hv).1
            have hvs : v ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            exact h1 v hvs hvt
          omega
        exact ih (Phi f') hphilt f' hvf' rfl
      · push Not at ht_ex
        have hge3 : 3 ≤ ∑ v ∈ S, netFlow tail head f v := by
          have h1 := Finset.add_sum_erase S (netFlow tail head f) hsS
          have h2 : 0 ≤ ∑ v ∈ S.erase s, netFlow tail head f v :=
            Finset.sum_nonneg (fun v hv => ht_ex v (Finset.mem_of_mem_erase hv))
          omega
        rw [sum_netFlow_subset] at hge3
        have hA : ∑ e ∈ Finset.univ.filter (fun e => head e ∈ S ∧ tail e ∉ S), f e ≤ 0 := by
          refine Finset.sum_nonpos fun e he => ?_
          obtain ⟨hhS, htS⟩ := (Finset.mem_filter.mp he).2
          by_contra hpos
          push Not at hpos
          have hreach_h : Relation.ReflTransGen Step s (head e) := (Finset.mem_filter.mp hhS).2
          have hstep : Step (head e) (tail e) := ⟨e, Or.inr ⟨rfl, rfl, hpos⟩⟩
          exact htS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_h.tail hstep⟩)
        have hB : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => tail e ∈ S ∧ head e ∉ S), f e := by
          refine Finset.sum_nonneg fun e he => ?_
          obtain ⟨htS, hhS⟩ := (Finset.mem_filter.mp he).2
          by_contra hneg
          push Not at hneg
          have hreach_t : Relation.ReflTransGen Step s (tail e) := (Finset.mem_filter.mp htS).2
          have hstep : Step (tail e) (head e) := ⟨e, Or.inl ⟨rfl, rfl, hneg⟩⟩
          exact hhS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_t.tail hstep⟩)
        omega

/- ========================================================================== -/
/- Section 2: Cuts, GoodCut, loop deletion, and Z3-connected contraction       -/
/- ========================================================================== -/

private def cutEdges {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S))

private def cutSize {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : ℕ :=
  (cutEdges tail head S).card

private lemma cutEdges_compl {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    cutEdges tail head Sᶜ = cutEdges tail head S := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  tauto

private lemma cutSize_compl {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    cutSize tail head Sᶜ = cutSize tail head S := by
  unfold cutSize
  rw [cutEdges_compl]

private lemma cutSize_ge_of_edgeConnected {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {k : ℕ} (hk : EdgeConnected tail head k)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    k ≤ cutSize tail head S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, huS⟩ := hne
  obtain ⟨w, hwS⟩ : ∃ w : V, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hnu (Finset.eq_univ_of_forall hall)
  have hreach := hk (cutEdges tail head S) hlt u w
  have hstay : ∀ x : V, Relation.ReflTransGen (AdjAvoiding tail head (cutEdges tail head S)) u x →
      x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact huS
    | @tail a b _ hab ih =>
      rcases hab with ⟨e, henot, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · by_contra hb
        exact henot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht ▸ ih, hh ▸ hb⟩⟩)
      · by_contra hb
        exact henot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hh ▸ ih, ht ▸ hb⟩⟩)
  exact hwS (hstay w hreach)

private def GoodCut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (a : V) : Prop :=
  (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → S ≠ {a} → S ≠ {a}ᶜ → 5 ≤ cutSize tail head S) ∧
  (2 ≤ Fintype.card V → 2 ≤ cutSize tail head {a})

private lemma goodCut_of_edgeConnected5 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (h5 : EdgeConnected tail head 5) (a : V) :
    GoodCut tail head a := by
  refine ⟨fun S hne hnu _ _ => cutSize_ge_of_edgeConnected h5 hne hnu, fun h2 => ?_⟩
  have hnu : ({a} : Finset V) ≠ Finset.univ := by
    intro heq
    have := congrArg Finset.card heq
    simp only [Finset.card_singleton, Finset.card_univ] at this
    omega
  have := cutSize_ge_of_edgeConnected h5 (Finset.singleton_nonempty a) hnu
  omega

private lemma deleteLoops_cutSize {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    cutSize (fun e : {e : E // tail e ≠ head e} => tail e.1)
            (fun e : {e : E // tail e ≠ head e} => head e.1) S =
      cutSize tail head S := by
  unfold cutSize cutEdges
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : tail e ≠ head e := by
      intro h; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (h ▸ h1); exact h2 (h.symm ▸ h1)]
    exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

private lemma deleteLoops_z3flow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (h : HasZ3Flow (fun e : {e : E // tail e ≠ head e} => tail e.1)
                   (fun e : {e : E // tail e ≠ head e} => head e.1)) :
    HasZ3Flow tail head := by
  rcases h with ⟨g, hgnz, hgbal⟩
  refine ⟨fun e => if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1, ?_, ?_⟩
  · intro e
    by_cases hne : tail e ≠ head e
    · simp [hne, hgnz ⟨e, hne⟩]
    · simp [hne]
  · intro v
    have hsub : ∀ v' : V,
        netFlow tail head (fun e => if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1) v' =
        netFlow (fun e : {e : E // tail e ≠ head e} => tail e.1)
                (fun e : {e : E // tail e ≠ head e} => head e.1) g v' := by
      intro v'
      unfold netFlow
      simp only [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hsplit : ∑ e : E, ((if head e = v' then if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1 else 0) -
          (if tail e = v' then if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1 else 0)) =
          ∑ e ∈ Finset.univ.filter (fun e : E => tail e ≠ head e),
            ((if head e = v' then if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1 else 0) -
             (if tail e = v' then if hne : tail e ≠ head e then g ⟨e, hne⟩ else 1 else 0)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e _ henot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at henot
        simp only [henot, sub_self]
      rw [hsplit]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
      · intro e he
        have hne : tail e ≠ head e := (Finset.mem_filter.mp he).2
        simp [hne]
    rw [hsub v, hgbal v]

private def IsZ3ConnSub {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) (EH : Finset E) : Prop :=
  (∀ e ∈ EH, tail e ∈ X ∧ head e ∈ X) ∧
  ∀ β : X → ZMod 3, (∑ x : X, β x = 0) →
    ∃ gH : E → ZMod 3, (∀ e ∈ EH, gH e ≠ 0) ∧ (∀ e ∉ EH, gH e = 0) ∧
      ∀ x : X, netFlow tail head gH x.1 = β x

private abbrev contractV {V : Type*} (X : Finset V) : Type _ :=
  Option {v : V // v ∉ X}

private def contractMap {V : Type*} [DecidableEq V] (X : Finset V) (v : V) : contractV X :=
  if h : v ∈ X then none else some ⟨v, h⟩

private abbrev contractE {V E : Type*} [DecidableEq V] (tail head : E → V) (X : Finset V) : Type _ :=
  {e : E // ¬(tail e ∈ X ∧ head e ∈ X)}

private lemma card_contractV {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (_hX : X.Nonempty) :
    Fintype.card (contractV X) + X.card = Fintype.card V + 1 := by
  unfold contractV
  rw [Fintype.card_option]
  have h1 : Fintype.card {v : V // v ∉ X} = (Finset.univ.filter (fun v => v ∉ X)).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter (fun v => v ∉ X)) = Xᶜ := by
    ext v; simp
  rw [h1, h2]
  have h3 := Finset.card_add_card_compl X
  rw [Fintype.card_eq_nat_card] at *
  have h4 : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  omega

private lemma contract_cutSize {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) (S' : Finset (contractV X)) :
    cutSize (fun e : contractE tail head X => contractMap X (tail e.1))
            (fun e : contractE tail head X => contractMap X (head e.1)) S' =
      cutSize tail head (Finset.univ.filter (fun v => contractMap X v ∈ S')) := by
  let S := Finset.univ.filter (fun v => contractMap X v ∈ S')
  unfold cutSize cutEdges
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simpa [S] using he
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hnot : ¬(tail e ∈ X ∧ head e ∈ X) := by
      rintro ⟨htX, hhX⟩
      have ht_none : contractMap X (tail e) = none := dif_pos htX
      have hh_none : contractMap X (head e) = none := dif_pos hhX
      simp only [ht_none, hh_none] at he
      tauto
    refine ⟨⟨e, hnot⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [S] using he

private lemma contract_preimage_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (hX : X.Nonempty) {S' : Finset (contractV X)} (hne : S'.Nonempty) :
    (Finset.univ.filter (fun v => contractMap X v ∈ S')).Nonempty := by
  rcases hne with ⟨y, hy⟩
  cases y with
  | none =>
    rcases hX with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [contractMap, hx, hy]⟩⟩
  | some u =>
    exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, by simp [contractMap, u.2, hy]⟩⟩

private lemma contract_preimage_ne_univ {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset V) (hX : X.Nonempty) {S' : Finset (contractV X)} (hnu : S' ≠ Finset.univ) :
    Finset.univ.filter (fun v => contractMap X v ∈ S') ≠ Finset.univ := by
  intro heq
  apply hnu
  ext y
  simp only [Finset.mem_univ, iff_true]
  cases y with
  | none =>
    rcases hX with ⟨x, hx⟩
    have hxmem : x ∈ Finset.univ.filter (fun v => contractMap X v ∈ S') := by
      rw [heq]; exact Finset.mem_univ x
    have := (Finset.mem_filter.mp hxmem).2
    simpa [contractMap, hx] using this
  | some u =>
    have humem : u.1 ∈ Finset.univ.filter (fun v => contractMap X v ∈ S') := by
      rw [heq]; exact Finset.mem_univ u.1
    have := (Finset.mem_filter.mp humem).2
    simpa [contractMap, u.2] using this

private lemma contract_goodCut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {a : V} (hgc : GoodCut tail head a)
    {X : Finset V} (hX2 : 2 ≤ X.card) :
    ∃ a' : contractV X,
      GoodCut (fun e : contractE tail head X => contractMap X (tail e.1))
              (fun e : contractE tail head X => contractMap X (head e.1)) a' := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  let tail' : contractE tail head X → contractV X := fun e => contractMap X (tail e.1)
  let head' : contractE tail head X → contractV X := fun e => contractMap X (head e.1)
  refine ⟨contractMap X a, ?_, ?_⟩
  · intro S' hne hnu hna hnac
    rw [contract_cutSize]
    let S := Finset.univ.filter (fun v => contractMap X v ∈ S')
    have hSne : S.Nonempty := contract_preimage_nonempty X hXne hne
    have hSnu : S ≠ Finset.univ := contract_preimage_ne_univ X hXne hnu
    have hSna : S ≠ {a} := by
      intro heq
      by_cases haX : a ∈ X
      · have hXsub : X ⊆ S := by
          intro x hx
          have haS : a ∈ S := by rw [heq]; exact Finset.mem_singleton_self a
          have hnone : (none : contractV X) ∈ S' := by
            have := (Finset.mem_filter.mp haS).2
            simpa [contractMap, haX] using this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [contractMap, hx, hnone]⟩
        have := Finset.card_le_card hXsub
        rw [heq, Finset.card_singleton] at this
        omega
      · apply hna
        ext y
        simp only [Finset.mem_singleton]
        have ha_eq : contractMap X a = some ⟨a, haX⟩ := dif_neg haX
        constructor
        · intro hy
          cases y with
          | none =>
            rcases hXne with ⟨x, hx⟩
            have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [contractMap, hx, hy]⟩
            rw [heq, Finset.mem_singleton] at hxS
            exact (haX (hxS ▸ hx)).elim
          | some u =>
            have huS : u.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, by simp [contractMap, u.2, hy]⟩
            rw [heq, Finset.mem_singleton] at huS
            rw [ha_eq]
            exact congrArg some (Subtype.ext huS)
        · intro hy
          rw [hy]
          have haS : a ∈ S := by rw [heq]; exact Finset.mem_singleton_self a
          exact (Finset.mem_filter.mp haS).2
    have hSnac : S ≠ {a}ᶜ := by
      intro heq
      by_cases haX : a ∈ X
      · have haNot : a ∉ S := by rw [heq]; simp
        have hnoneNot : (none : contractV X) ∉ S' := by
          intro hnone
          exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [contractMap, haX, hnone]⟩)
        have hXdisj : Disjoint X S := by
          rw [Finset.disjoint_left]
          intro x hx hxS
          have := (Finset.mem_filter.mp hxS).2
          simp only [contractMap, dif_pos hx] at this
          exact hnoneNot this
        have hcard := Finset.card_le_card (Finset.subset_compl_iff_disjoint_right.mpr hXdisj)
        have hSc : Sᶜ = {a} := by rw [heq, compl_compl]
        rw [hSc, Finset.card_singleton] at hcard
        omega
      · apply hnac
        ext y
        simp only [Finset.mem_compl, Finset.mem_singleton]
        have ha_eq : contractMap X a = some ⟨a, haX⟩ := dif_neg haX
        constructor
        · intro hy hyEq
          rw [hyEq] at hy
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hy⟩
          rw [heq] at haS
          simp at haS
        · intro hyne
          cases y with
          | none =>
            rcases hXne with ⟨x, hx⟩
            have hxa : x ≠ a := fun h => haX (h ▸ hx)
            have hxS : x ∈ S := by rw [heq]; simp [hxa]
            have := (Finset.mem_filter.mp hxS).2
            simpa [contractMap, hx] using this
          | some u =>
            have hua : u.1 ≠ a := by
              intro h; apply hyne; rw [ha_eq]; exact congrArg some (Subtype.ext h)
            have huS : u.1 ∈ S := by rw [heq]; simp [hua]
            have := (Finset.mem_filter.mp huS).2
            simpa [contractMap, u.2] using this
    exact hgc.1 S hSne hSnu hSna hSnac
  · intro h2
    rw [contract_cutSize]
    let S := Finset.univ.filter (fun v => contractMap X v ∈ ({contractMap X a} : Finset (contractV X)))
    change 2 ≤ cutSize tail head S
    have hSne : S.Nonempty := contract_preimage_nonempty X hXne (Finset.singleton_nonempty _)
    have hSnu : S ≠ Finset.univ := by
      apply contract_preimage_ne_univ X hXne
      intro heq
      have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this
      omega
    by_cases haX : a ∈ X
    · have hSna : S ≠ {a} := by
        intro heq
        have hXsub : X ⊆ S := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [contractMap, hx, haX]⟩
        have := Finset.card_le_card hXsub
        rw [heq, Finset.card_singleton] at this
        omega
      have hSnac : S ≠ {a}ᶜ := by
        intro heq
        have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp⟩
        rw [heq] at haS; simp at haS
      have := hgc.1 S hSne hSnu hSna hSnac
      omega
    · have hSeq : S = {a} := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hvX : v ∈ X
        · simp [contractMap, hvX, haX]
          intro h; exact haX (h ▸ hvX)
        · simp [contractMap, hvX, haX]
      rw [hSeq]
      have hV2 : 2 ≤ Fintype.card V := by
        have := card_contractV X hXne
        omega
      exact hgc.2 hV2

private lemma contract_5ec {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V}
    (hcut5 : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize tail head S)
    {X : Finset V} (hXne : X.Nonempty) :
    ∀ S' : Finset (contractV X), S'.Nonempty → S' ≠ Finset.univ →
      5 ≤ cutSize (fun e : contractE tail head X => contractMap X (tail e.1))
                  (fun e : contractE tail head X => contractMap X (head e.1)) S' := by
  intro S' hne hnu
  rw [contract_cutSize]
  exact hcut5 _ (contract_preimage_nonempty X hXne hne) (contract_preimage_ne_univ X hXne hnu)

private lemma contract_z3conn_lift {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {X : Finset V} {EH : Finset E}
    (hconn : IsZ3ConnSub tail head X EH)
    (hflow' : HasZ3Flow (fun e : contractE tail head X => contractMap X (tail e.1))
                        (fun e : contractE tail head X => contractMap X (head e.1))) :
    HasZ3Flow tail head := by
  rcases hflow' with ⟨g', hg'nz, hg'bal⟩
  -- Define base flow g0 on E \ EH: g' on crossing/outside edges, 1 on internal edges outside EH, 0 on EH
  let g0 : E → ZMod 3 := fun e =>
    if hH : e ∈ EH then 0
    else if hX : tail e ∈ X ∧ head e ∈ X then 1
    else g' ⟨e, hX⟩
  let β : X → ZMod 3 := fun x => - netFlow tail head g0 x.1
  have hsumβ : ∑ x : X, β x = 0 := by
    simp only [β, Finset.sum_neg_distrib, neg_eq_zero]
    rw [Finset.sum_coe_sort X (netFlow tail head g0), sum_netFlow_subset]
    -- Compare with netFlow of g' at none!
    have hnone := hg'bal none
    unfold netFlow at hnone
    have hA : ∑ e ∈ Finset.univ.filter (fun e => head e ∈ X ∧ tail e ∉ X), g0 e =
        ∑ e ∈ Finset.univ.filter (fun e : contractE tail head X => contractMap X (head e.1) = none), g' e := by
      refine Finset.sum_bij (fun e he => ⟨e, fun ⟨htX, _⟩ => (Finset.mem_filter.mp he).2.2 htX⟩) ?_ ?_ ?_ ?_
      · intro e he
        have hhX := (Finset.mem_filter.mp he).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dif_pos hhX⟩
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro e he
        have hhX : head e.1 ∈ X := by
          have h := (Finset.mem_filter.mp he).2
          by_contra hn; simp [contractMap, hn] at h
        have htX : tail e.1 ∉ X := fun ht => e.2 ⟨ht, hhX⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhX, htX⟩, rfl⟩
      · intro e he
        have htX : tail e ∉ X := (Finset.mem_filter.mp he).2.2
        have hnotH : e ∉ EH := fun hH => htX (hconn.1 e hH).1
        have hnotX : ¬(tail e ∈ X ∧ head e ∈ X) := fun h => htX h.1
        simp [g0, hnotH, hnotX]
    have hB : ∑ e ∈ Finset.univ.filter (fun e => tail e ∈ X ∧ head e ∉ X), g0 e =
        ∑ e ∈ Finset.univ.filter (fun e : contractE tail head X => contractMap X (tail e.1) = none), g' e := by
      refine Finset.sum_bij (fun e he => ⟨e, fun ⟨_, hhX⟩ => (Finset.mem_filter.mp he).2.2 hhX⟩) ?_ ?_ ?_ ?_
      · intro e he
        have htX := (Finset.mem_filter.mp he).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dif_pos htX⟩
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro e he
        have htX : tail e.1 ∈ X := by
          have h := (Finset.mem_filter.mp he).2
          by_contra hn; simp [contractMap, hn] at h
        have hhX : head e.1 ∉ X := fun hh => e.2 ⟨htX, hh⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htX, hhX⟩, rfl⟩
      · intro e he
        have hhX : head e ∉ X := (Finset.mem_filter.mp he).2.2
        have hnotH : e ∉ EH := fun hH => hhX (hconn.1 e hH).2
        have hnotX : ¬(tail e ∈ X ∧ head e ∈ X) := fun h => hhX h.2
        simp [g0, hnotH, hnotX]
    rw [hA, hB]
    exact hnone
  obtain ⟨gH, hgHnz, hgHout, hgHbal⟩ := hconn.2 β hsumβ
  refine ⟨fun e => g0 e + gH e, ?_, ?_⟩
  · intro e
    by_cases hH : e ∈ EH
    · simp [g0, hH, hgHnz e hH]
    · dsimp only
      rw [hgHout e hH, add_zero]
      by_cases hX : tail e ∈ X ∧ head e ∈ X
      · simp [g0, hH, hX]
      · simp [g0, hH, hX, hg'nz ⟨e, hX⟩]
  · intro v
    have hadd : netFlow tail head (fun e => g0 e + gH e) v =
        netFlow tail head g0 v + netFlow tail head gH v := by
      unfold netFlow
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      abel
    rw [hadd]
    by_cases hvX : v ∈ X
    · rw [hgHbal ⟨v, hvX⟩]
      simp [β]
    · have hgH0 : netFlow tail head gH v = 0 := by
        unfold netFlow
        have h1 : ∑ e ∈ Finset.univ.filter (fun e => head e = v), gH e = 0 := by
          refine Finset.sum_eq_zero fun e he => hgHout e fun hH => ?_
          have hh := (Finset.mem_filter.mp he).2
          exact hvX (hh ▸ (hconn.1 e hH).2)
        have h2 : ∑ e ∈ Finset.univ.filter (fun e => tail e = v), gH e = 0 := by
          refine Finset.sum_eq_zero fun e he => hgHout e fun hH => ?_
          have ht := (Finset.mem_filter.mp he).2
          exact hvX (ht ▸ (hconn.1 e hH).1)
        rw [h1, h2, sub_self]
      rw [hgH0, add_zero]
      have hbalv := hg'bal (some ⟨v, hvX⟩)
      unfold netFlow at hbalv ⊢
      have hA : ∑ e ∈ Finset.univ.filter (fun e => head e = v), g0 e =
          ∑ e ∈ Finset.univ.filter (fun e : contractE tail head X => contractMap X (head e.1) = some ⟨v, hvX⟩), g' e := by
        refine Finset.sum_bij (fun e he => ⟨e, fun ⟨_, hhX⟩ => hvX ((Finset.mem_filter.mp he).2 ▸ hhX)⟩) ?_ ?_ ?_ ?_
        · intro e he
          have hh := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [contractMap, hh, hvX]⟩
        · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
        · intro e he
          have hh : head e.1 = v := by
            have h := (Finset.mem_filter.mp he).2
            by_cases hX : head e.1 ∈ X
            · simp [contractMap, hX] at h
            · simp only [contractMap, dif_neg hX, Option.some.injEq, Subtype.mk.injEq] at h
              exact h
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
        · intro e he
          have hh := (Finset.mem_filter.mp he).2
          have hnotH : e ∉ EH := fun hH => hvX (hh ▸ (hconn.1 e hH).2)
          have hnotX : ¬(tail e ∈ X ∧ head e ∈ X) := fun h => hvX (hh ▸ h.2)
          simp [g0, hnotH, hnotX]
      have hB : ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g0 e =
          ∑ e ∈ Finset.univ.filter (fun e : contractE tail head X => contractMap X (tail e.1) = some ⟨v, hvX⟩), g' e := by
        refine Finset.sum_bij (fun e he => ⟨e, fun ⟨htX, _⟩ => hvX ((Finset.mem_filter.mp he).2 ▸ htX)⟩) ?_ ?_ ?_ ?_
        · intro e he
          have ht := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [contractMap, ht, hvX]⟩
        · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
        · intro e he
          have ht : tail e.1 = v := by
            have h := (Finset.mem_filter.mp he).2
            by_cases hX : tail e.1 ∈ X
            · simp [contractMap, hX] at h
            · simp only [contractMap, dif_neg hX, Option.some.injEq, Subtype.mk.injEq] at h
              exact h
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
        · intro e he
          have ht := (Finset.mem_filter.mp he).2
          have hnotH : e ∉ EH := fun hH => hvX (ht ▸ (hconn.1 e hH).1)
          have hnotX : ¬(tail e ∈ X ∧ head e ∈ X) := fun h => hvX (ht ▸ h.1)
          simp [g0, hnotH, hnotX]
      rw [hA, hB]
      exact hbalv

/- ========================================================================== -/
/- Section 3: Generic Z3-connected gadget embedding + C_2, W_4, K_{3,3}+2e     -/
/- ========================================================================== -/

private def ModelZ3Conn {n₀ m₀ : ℕ} (t₀ h₀ : Fin m₀ → Fin n₀) : Prop :=
  ∀ β : Fin n₀ → ZMod 3, (∑ i : Fin n₀, β i = 0) →
    ∃ f : Fin m₀ → ZMod 3, (∀ j, f j ≠ 0) ∧ ∀ i, netFlow t₀ h₀ f i = β i

private lemma z3conn_of_embed {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {n₀ m₀ : ℕ} {t₀ h₀ : Fin m₀ → Fin n₀}
    (hmodel : ModelZ3Conn t₀ h₀)
    (φ : Fin n₀ → V) (hφ : Function.Injective φ)
    (ψ : Fin m₀ → E) (hψ : Function.Injective ψ)
    (heq : ∀ j : Fin m₀,
      (tail (ψ j) = φ (t₀ j) ∧ head (ψ j) = φ (h₀ j)) ∨
      (tail (ψ j) = φ (h₀ j) ∧ head (ψ j) = φ (t₀ j))) :
    IsZ3ConnSub tail head (Finset.univ.image φ) (Finset.univ.image ψ) := by
  let X := Finset.univ.image φ
  let EH := Finset.univ.image ψ
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    rcases heq j with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨ht ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _),
             hh ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
    · exact ⟨ht ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _),
             hh ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
  · intro β hsumβ
    let β₀ : Fin n₀ → ZMod 3 := fun i => β ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩
    have hsumβ₀ : ∑ i : Fin n₀, β₀ i = 0 := by
      have h1 : ∑ i : Fin n₀, β₀ i = ∑ x : X, β x := by
        refine Finset.sum_bij (fun i _ => ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact hφ (congrArg Subtype.val h)
        · intro x _
          rcases Finset.mem_image.mp x.2 with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_univ i, Subtype.ext hi⟩
        · intro _ _; rfl
      rw [h1, hsumβ]
    obtain ⟨f₀, hf₀nz, hf₀bal⟩ := hmodel β₀ hsumβ₀
    -- Orient each edge ψ j according to whether it matches (t₀ j, h₀ j) or is reversed
    let dir : Fin m₀ → ZMod 3 := fun j =>
      if tail (ψ j) = φ (t₀ j) ∧ head (ψ j) = φ (h₀ j) then 1 else -1
    let gH : E → ZMod 3 := fun e =>
      if h : ∃ j, ψ j = e then dir (Classical.choose h) * f₀ (Classical.choose h) else 0
    have hgH_at : ∀ j : Fin m₀, gH (ψ j) = dir j * f₀ j := by
      intro j
      have hex : ∃ j', ψ j' = ψ j := ⟨j, rfl⟩
      simp only [gH, dif_pos hex]
      have hjeq : Classical.choose hex = j := hψ (Classical.choose_spec hex)
      rw [hjeq]
    refine ⟨gH, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      rw [hgH_at j]
      have hdnz : dir j ≠ 0 := by
        unfold dir; split_ifs <;> decide
      exact mul_ne_zero hdnz (hf₀nz j)
    · intro e he
      have hno : ¬ ∃ j, ψ j = e := fun ⟨j, hj⟩ => he (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      simp [gH, hno]
    · intro x
      rcases Finset.mem_image.mp x.2 with ⟨i, _, hi⟩
      have hx : x = ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩ := Subtype.ext hi.symm
      rw [hx]
      change netFlow tail head gH (φ i) = β₀ i
      rw [← hf₀bal i]
      unfold netFlow
      simp only [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hsupp : ∑ e : E, ((if head e = φ i then gH e else 0) - (if tail e = φ i then gH e else 0)) =
          ∑ e ∈ EH, ((if head e = φ i then gH e else 0) - (if tail e = φ i then gH e else 0)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ EH)
        intro e _ henot
        have hno : ¬ ∃ j, ψ j = e := fun ⟨j, hj⟩ => henot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        simp [gH, hno]
      rw [hsupp, Finset.sum_image (fun j₁ _ j₂ _ h => hψ h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgH_at j]
      rcases heq j with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hdir : dir j = 1 := if_pos ⟨ht, hh⟩
        rw [hdir, one_mul, ht, hh]
        have h1 : (φ (h₀ j) = φ i) ↔ (h₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
        have h2 : (φ (t₀ j) = φ i) ↔ (t₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
        simp [h1, h2]
      · by_cases hboth : tail (ψ j) = φ (t₀ j) ∧ head (ψ j) = φ (h₀ j)
        · have hdir : dir j = 1 := if_pos hboth
          rw [hdir, one_mul, hboth.1, hboth.2]
          have h1 : (φ (h₀ j) = φ i) ↔ (h₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
          have h2 : (φ (t₀ j) = φ i) ↔ (t₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
          simp [h1, h2]
        · have hdir : dir j = -1 := if_neg hboth
          rw [hdir, neg_one_mul, ht, hh]
          have h1 : (φ (t₀ j) = φ i) ↔ (t₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
          have h2 : (φ (h₀ j) = φ i) ↔ (h₀ j = i) := ⟨fun h => hφ h, congrArg φ⟩
          simp only [h1, h2]
          by_cases ha : h₀ j = i <;> by_cases hb : t₀ j = i <;> simp [ha, hb]

-- Model 1: C_2 (two parallel edges)
private def c2Tail : Fin 2 → Fin 2 := fun _ => 0
private def c2Head : Fin 2 → Fin 2 := fun _ => 1

private lemma c2_z3conn : ModelZ3Conn c2Tail c2Head := by
  intro β hsum
  have h01 : β 0 + β 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
  have hex : ∀ b : ZMod 3, ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ x + y = b := by decide
  obtain ⟨x, y, hx, hy, hxy⟩ := hex (β 1)
  refine ⟨![x, y], fun j => by fin_cases j <;> assumption, fun i => ?_⟩
  fin_cases i
  · change (∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (1 : Fin 2) = 0), (![x, y] : Fin 2 → ZMod 3) e) -
      (∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (0 : Fin 2) = 0), (![x, y] : Fin 2 → ZMod 3) e) = β 0
    simp only [Finset.filter_true, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hxy]
    have : -β 1 = β 0 := neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h01)
    simpa using this
  · change (∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (1 : Fin 2) = 1), (![x, y] : Fin 2 → ZMod 3) e) -
      (∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (0 : Fin 2) = 1), (![x, y] : Fin 2 → ZMod 3) e) = β 1
    simp [Fin.sum_univ_two, hxy]

-- Model 2: W_4 (5-vertex wheel, 8 edges)
private def w4Tail : Fin 8 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4

private def w4Head : Fin 8 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 1

private def w4Mask : Nat → Nat
  | 0 => 90 | 1 => 82 | 2 => 173 | 3 => 44 | 4 => 36 | 5 => 91 | 6 => 37 | 7 => 164 | 8 => 45
  | 9 => 60 | 10 => 52 | 11 => 167 | 12 => 38 | 13 => 72 | 14 => 46 | 15 => 73 | 16 => 47 | 17 => 39
  | 18 => 54 | 19 => 88 | 20 => 62 | 21 => 74 | 22 => 63 | 23 => 55 | 24 => 67 | 25 => 191 | 26 => 75
  | 27 => 26 | 28 => 18 | 29 => 94 | 30 => 19 | 31 => 95 | 32 => 27 | 33 => 105 | 34 => 97 | 35 => 155
  | 36 => 137 | 37 => 120 | 38 => 112 | 39 => 76 | 40 => 8 | 41 => 0 | 42 => 9 | 43 => 1 | 44 => 77
  | 45 => 92 | 46 => 24 | 47 => 16 | 48 => 10 | 49 => 2 | 50 => 78 | 51 => 3 | 52 => 79 | 53 => 11
  | 54 => 22 | 55 => 161 | 56 => 30 | 57 => 108 | 58 => 31 | 59 => 23 | 60 => 41 | 61 => 33 | 62 => 109
  | 63 => 124 | 64 => 56 | 65 => 48 | 66 => 12 | 67 => 4 | 68 => 110 | 69 => 5 | 70 => 111 | 71 => 13
  | 72 => 28 | 73 => 20 | 74 => 126 | 75 => 6 | 76 => 127 | 77 => 14 | 78 => 134 | 79 => 15 | 80 => 7
  | _ => 0

private def maskVal (m : Nat) (j : Nat) : ZMod 3 :=
  if (m / 2 ^ j) % 2 = 1 then 2 else 1

private lemma maskVal_ne_zero (m j : Nat) : maskVal m j ≠ 0 := by
  unfold maskVal; split_ifs <;> decide

private lemma w4_check :
    ∀ b0 b1 b2 b3 : ZMod 3,
      let m := w4Mask (b0.val + 3 * b1.val + 9 * b2.val + 27 * b3.val)
      let f := fun j : Fin 8 => maskVal m j.val
      (0 - (f 0 + f 1 + f 2 + f 3) = b0) ∧
      ((f 0 + f 7) - f 4 = b1) ∧
      ((f 1 + f 4) - f 5 = b2) ∧
      ((f 2 + f 5) - f 6 = b3) := by
  decide

private lemma w4_z3conn : ModelZ3Conn w4Tail w4Head := by
  intro β hsum
  let m := w4Mask ((β 0).val + 3 * (β 1).val + 9 * (β 2).val + 27 * (β 3).val)
  let f : Fin 8 → ZMod 3 := fun j => maskVal m j.val
  have hchk := w4_check (β 0) (β 1) (β 2) (β 3)
  refine ⟨f, fun j => maskVal_ne_zero m j.val, fun i => ?_⟩
  have h0 : netFlow w4Tail w4Head f 0 = β 0 := by
    have hnf : netFlow w4Tail w4Head f 0 = 0 - (f 0 + f 1 + f 2 + f 3) := by
      unfold netFlow; simp only [Finset.sum_filter, Fin.sum_univ_eight]
      simp [w4Tail, w4Head]
    rw [hnf]; exact hchk.1
  have h1 : netFlow w4Tail w4Head f 1 = β 1 := by
    have hnf : netFlow w4Tail w4Head f 1 = (f 0 + f 7) - f 4 := by
      unfold netFlow; simp only [Finset.sum_filter, Fin.sum_univ_eight]
      simp [w4Tail, w4Head]
    rw [hnf]; exact hchk.2.1
  have h2 : netFlow w4Tail w4Head f 2 = β 2 := by
    have hnf : netFlow w4Tail w4Head f 2 = (f 1 + f 4) - f 5 := by
      unfold netFlow; simp only [Finset.sum_filter, Fin.sum_univ_eight]
      simp [w4Tail, w4Head]
    rw [hnf]; exact hchk.2.2.1
  have h3 : netFlow w4Tail w4Head f 3 = β 3 := by
    have hnf : netFlow w4Tail w4Head f 3 = (f 2 + f 5) - f 6 := by
      unfold netFlow; simp only [Finset.sum_filter, Fin.sum_univ_eight]
      simp [w4Tail, w4Head]
    rw [hnf]; exact hchk.2.2.2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · change netFlow w4Tail w4Head f 4 = β 4
    have htot := sum_netFlow_univ w4Tail w4Head f
    rw [Fin.sum_univ_five] at htot hsum
    change netFlow w4Tail w4Head f 0 + netFlow w4Tail w4Head f 1 + netFlow w4Tail w4Head f 2 +
      netFlow w4Tail w4Head f 3 + netFlow w4Tail w4Head f 4 = 0 at htot
    change β 0 + β 1 + β 2 + β 3 + β 4 = 0 at hsum
    rw [h0, h1, h2, h3] at htot
    exact eq_of_sub_eq_zero (by linear_combination htot - hsum)

-- Model 3: K_{3,3} + 2e (6 vertices: A={0,1,2}, B={3,4,5}; 9 cross edges + (0,1) + (3,4))
private def k33Tail : Fin 11 → Fin 6
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 3

private def k33Head : Fin 11 → Fin 6
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 1 | 10 => 4

private def k33Mask : Nat → Nat
  | 0 => 19 | 1 => 468 | 2 => 23 | 3 => 62 | 4 => 58 | 5 => 531 | 6 => 30 | 7 => 26 | 8 => 55
  | 9 => 230 | 10 => 212 | 11 => 208 | 12 => 198 | 13 => 194 | 14 => 391 | 15 => 374 | 16 => 244 | 17 => 240
  | 18 => 86 | 19 => 82 | 20 => 167 | 21 => 131 | 22 => 188 | 23 => 135 | 24 => 118 | 25 => 114 | 26 => 152
  | 27 => 462 | 28 => 458 | 29 => 487 | 30 => 59 | 31 => 508 | 32 => 63 | 33 => 27 | 34 => 476 | 35 => 31
  | 36 => 206 | 37 => 202 | 38 => 231 | 39 => 195 | 40 => 252 | 41 => 199 | 42 => 238 | 43 => 220 | 44 => 216
  | 45 => 83 | 46 => 631 | 47 => 87 | 48 => 126 | 49 => 122 | 50 => 319 | 51 => 94 | 52 => 90 | 53 => 119
  | 54 => 22 | 55 => 18 | 56 => 463 | 57 => 509 | 58 => 505 | 59 => 534 | 60 => 54 | 61 => 50 | 62 => 495
  | 63 => 203 | 64 => 404 | 65 => 207 | 66 => 253 | 67 => 249 | 68 => 383 | 69 => 221 | 70 => 217 | 71 => 239
  | 72 => 166 | 73 => 148 | 74 => 144 | 75 => 123 | 76 => 130 | 77 => 127 | 78 => 91 | 79 => 180 | 80 => 95
  | 81 => 37 | 82 => 12 | 83 => 8 | 84 => 5 | 85 => 1 | 86 => 549 | 87 => 502 | 88 => 44 | 89 => 40
  | 90 => 214 | 91 => 210 | 92 => 352 | 93 => 446 | 94 => 324 | 95 => 320 | 96 => 246 | 97 => 242 | 98 => 439
  | 99 => 147 | 100 => 100 | 101 => 96 | 102 => 190 | 103 => 68 | 104 => 64 | 105 => 158 | 106 => 154 | 107 => 183
  | 108 => 13 | 109 => 9 | 110 => 471 | 111 => 510 | 112 => 506 | 113 => 525 | 114 => 45 | 115 => 41 | 116 => 503
  | 117 => 211 | 118 => 332 | 119 => 215 | 120 => 254 | 121 => 250 | 122 => 447 | 123 => 222 | 124 => 218 | 125 => 247
  | 126 => 101 | 127 => 76 | 128 => 72 | 129 => 69 | 130 => 65 | 131 => 191 | 132 => 155 | 133 => 108 | 134 => 104
  | 135 => 1043 | 136 => 36 | 137 => 32 | 138 => 507 | 139 => 4 | 140 => 0 | 141 => 475 | 142 => 512 | 143 => 479
  | 144 => 333 | 145 => 329 | 146 => 731 | 147 => 251 | 148 => 1218 | 149 => 255 | 150 => 219 | 151 => 361 | 152 => 223
  | 153 => 77 | 154 => 73 | 155 => 288 | 156 => 585 | 157 => 260 | 158 => 256 | 159 => 109 | 160 => 105 | 161 => 1176
  | 162 => 14 | 163 => 10 | 164 => 39 | 165 => 3 | 166 => 60 | 167 => 7 | 168 => 46 | 169 => 28 | 170 => 24
  | 171 => 358 | 172 => 228 | 173 => 224 | 174 => 326 | 175 => 196 | 176 => 192 | 177 => 708 | 178 => 372 | 179 => 368
  | 180 => 102 | 181 => 84 | 182 => 80 | 183 => 70 | 184 => 66 | 185 => 263 | 186 => 302 | 187 => 116 | 188 => 112
  | 189 => 11 | 190 => 460 | 191 => 15 | 192 => 61 | 193 => 57 | 194 => 523 | 195 => 29 | 196 => 25 | 197 => 47
  | 198 => 229 | 199 => 204 | 200 => 200 | 201 => 197 | 202 => 193 | 203 => 327 | 204 => 366 | 205 => 236 | 206 => 232
  | 207 => 78 | 208 => 74 | 209 => 103 | 210 => 67 | 211 => 124 | 212 => 71 | 213 => 110 | 214 => 92 | 215 => 88
  | 216 => 38 | 217 => 20 | 218 => 16 | 219 => 6 | 220 => 2 | 221 => 550 | 222 => 493 | 223 => 52 | 224 => 48
  | 225 => 205 | 226 => 201 | 227 => 335 | 228 => 381 | 229 => 377 | 230 => 384 | 231 => 237 | 232 => 233 | 233 => 367
  | 234 => 75 | 235 => 164 | 236 => 79 | 237 => 125 | 238 => 121 | 239 => 128 | 240 => 93 | 241 => 89 | 242 => 111
  | _ => 0

private lemma k33_check :
    ∀ b0 b1 b2 b3 b4 : ZMod 3,
      let m := k33Mask (b0.val + 3 * b1.val + 9 * b2.val + 27 * b3.val + 81 * b4.val)
      let f := fun j : Fin 11 => maskVal m j.val
      (0 - (f 0 + f 1 + f 2 + f 9) = b0) ∧
      (f 9 - (f 3 + f 4 + f 5) = b1) ∧
      (0 - (f 6 + f 7 + f 8) = b2) ∧
      ((f 0 + f 3 + f 6) - f 10 = b3) ∧
      ((f 1 + f 4 + f 7 + f 10) - 0 = b4) := by
  decide

private lemma k33_z3conn : ModelZ3Conn k33Tail k33Head := by
  intro β hsum
  let m := k33Mask ((β 0).val + 3 * (β 1).val + 9 * (β 2).val + 27 * (β 3).val + 81 * (β 4).val)
  let f : Fin 11 → ZMod 3 := fun j => maskVal m j.val
  have hchk := k33_check (β 0) (β 1) (β 2) (β 3) (β 4)
  refine ⟨f, fun j => maskVal_ne_zero m j.val, fun i => ?_⟩
  have hsum11 : ∀ g : Fin 11 → ZMod 3,
      ∑ j : Fin 11, g j = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
    intro g; simp [Fin.sum_univ_succ]; ring
  have h0 : netFlow k33Tail k33Head f 0 = β 0 := by
    have hnf : netFlow k33Tail k33Head f 0 = 0 - (f 0 + f 1 + f 2 + f 9) := by
      unfold netFlow; simp only [Finset.sum_filter]; rw [hsum11, hsum11]
      simp [k33Tail, k33Head]
    rw [hnf]; exact hchk.1
  have h1 : netFlow k33Tail k33Head f 1 = β 1 := by
    have hnf : netFlow k33Tail k33Head f 1 = f 9 - (f 3 + f 4 + f 5) := by
      unfold netFlow; simp only [Finset.sum_filter]; rw [hsum11, hsum11]
      simp [k33Tail, k33Head]
    rw [hnf]; exact hchk.2.1
  have h2 : netFlow k33Tail k33Head f 2 = β 2 := by
    have hnf : netFlow k33Tail k33Head f 2 = 0 - (f 6 + f 7 + f 8) := by
      unfold netFlow; simp only [Finset.sum_filter]; rw [hsum11, hsum11]
      simp [k33Tail, k33Head]
    rw [hnf]; exact hchk.2.2.1
  have h3 : netFlow k33Tail k33Head f 3 = β 3 := by
    have hnf : netFlow k33Tail k33Head f 3 = (f 0 + f 3 + f 6) - f 10 := by
      unfold netFlow; simp only [Finset.sum_filter]; rw [hsum11, hsum11]
      simp [k33Tail, k33Head]
    rw [hnf]; exact hchk.2.2.2.1
  have h4 : netFlow k33Tail k33Head f 4 = β 4 := by
    have hnf : netFlow k33Tail k33Head f 4 = (f 1 + f 4 + f 7 + f 10) - 0 := by
      unfold netFlow; simp only [Finset.sum_filter]; rw [hsum11, hsum11]
      simp [k33Tail, k33Head]
    rw [hnf]; exact hchk.2.2.2.2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · change netFlow k33Tail k33Head f 5 = β 5
    have htot := sum_netFlow_univ k33Tail k33Head f
    rw [Fin.sum_univ_six] at htot hsum
    change netFlow k33Tail k33Head f 0 + netFlow k33Tail k33Head f 1 + netFlow k33Tail k33Head f 2 +
      netFlow k33Tail k33Head f 3 + netFlow k33Tail k33Head f 4 + netFlow k33Tail k33Head f 5 = 0 at htot
    change β 0 + β 1 + β 2 + β 3 + β 4 + β 5 = 0 at hsum
    rw [h0, h1, h2, h3, h4] at htot
    exact eq_of_sub_eq_zero (by linear_combination htot - hsum)

/- ========================================================================== -/
/- Section 4: Simple graph combinatorics (W_4 and K_{3,3}+2e)                  -/
/- ========================================================================== -/

private def HasC4 {V : Type*} (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∃ a b c d : V, a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ d ∈ H ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

private def HasW4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ w : V, HasC4 G (G.neighborFinset w)

private def HasK33E2 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a0 a1 a2 b0 b1 b2 : V,
    ([a0, a1, a2, b0, b1, b2] : List V).Nodup ∧
    G.Adj a0 b0 ∧ G.Adj a0 b1 ∧ G.Adj a0 b2 ∧
    G.Adj a1 b0 ∧ G.Adj a1 b1 ∧ G.Adj a1 b2 ∧
    G.Adj a2 b0 ∧ G.Adj a2 b1 ∧ G.Adj a2 b2 ∧
    G.Adj a0 a1 ∧ G.Adj b0 b1

private lemma hasC4_of_two_common {V : Type*} {G : SimpleGraph V} {H : Finset V}
    {x y u v : V} (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ H) (hv : v ∈ H)
    (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : G.Adj x u) (h2 : G.Adj u y) (h3 : G.Adj y v) (h4 : G.Adj v x) :
    HasC4 G H := by
  have hxu : x ≠ u := G.ne_of_adj h1
  have hxv : x ≠ v := G.ne_of_adj h4.symm
  have huy : u ≠ y := G.ne_of_adj h2
  have hyv : y ≠ v := G.ne_of_adj h3
  exact ⟨x, u, y, v, hx, hu, hy, hv, hxu, hxy, hxv, huy, huv, hyv, h1, h2, h3, h4⟩

private lemma cherry_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : Finset V) :
    ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) =
      ∑ p ∈ H.offDiag, (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
  -- Both sides count triples (u, x, y) in H with x ≠ y, u ~ x, u ~ y
  have hL : ∀ u ∈ H,
      (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) =
      ((H ∩ G.neighborFinset u).offDiag).card := by
    intro u _; rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [Finset.sum_congr rfl hL]
  -- Express both as cardinalities of filtered products over H ×ˢ H.offDiag
  have h1 : ∑ u ∈ H, ((H ∩ G.neighborFinset u).offDiag).card =
      ((H ×ˢ H.offDiag).filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.card_eq_sum_ones]
    have hsub : (H ∩ G.neighborFinset u).offDiag =
        H.offDiag.filter (fun p => G.Adj u p.1 ∧ G.Adj u p.2) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_filter]
      tauto
    rw [hsub, Finset.sum_filter]
  have h2 : ∑ p ∈ H.offDiag, (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
      ((H ×ˢ H.offDiag).filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.card_eq_sum_ones]
    have hsub : H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2 =
        H.filter (fun u => G.Adj u p.1 ∧ G.Adj u p.2) := by
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun ⟨⟨hu, h1⟩, h2⟩ => ⟨hu, h1.symm, h2.symm⟩,
             fun ⟨hu, h1, h2⟩ => ⟨⟨hu, h1.symm⟩, h2.symm⟩⟩
    rw [hsub, Finset.sum_filter]
  rw [h1, h2]

private lemma cherry_pair_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} (hnoC4 : ¬ HasC4 G H)
    {p : V × V} (hp : p ∈ H.offDiag) :
    (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu hv
  obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
  exact hnoC4 (hasC4_of_two_common hp1 hp2 hu.1.1 hv.1.1 hne huv
    hu.1.2 hu.2.symm hv.2 hv.1.2.symm)

private lemma cherry_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} (hnoC4 : ¬ HasC4 G H) :
    ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) ≤
      H.card * (H.card - 1) := by
  rw [cherry_sum_eq]
  calc ∑ p ∈ H.offDiag, (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
      ≤ ∑ _p ∈ H.offDiag, 1 := Finset.sum_le_sum fun p hp => cherry_pair_le_one hnoC4 hp
    _ = H.offDiag.card := by simp
    _ = H.card * (H.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

private lemma cherry_bound_with_deg1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : Finset V} (hnoC4 : ¬ HasC4 G H)
    {a b : V} (ha : a ∈ H) (hb : b ∈ H) (hab : G.Adj a b)
    (hdeg1 : (H ∩ G.neighborFinset a).card = 1) :
    ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) + 2 ≤
      H.card * (H.card - 1) := by
  have hne : a ≠ b := G.ne_of_adj hab
  have huniq : H ∩ G.neighborFinset a = {b} := by
    have hbmem : b ∈ H ∩ G.neighborFinset a := Finset.mem_inter.mpr ⟨hb, (G.mem_neighborFinset _ _).mpr hab⟩
    exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hbmem, fun x hx => by
      have hsub : {x, b} ⊆ H ∩ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      by_contra hxb
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxb, hdeg1] at this; omega⟩)
  have hzero1 : (H ∩ G.neighborFinset a ∩ G.neighborFinset b).card = 0 := by
    rw [huniq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hx
    exact G.loopless.irrefl b (hx.1 ▸ hx.2)
  have hzero2 : (H ∩ G.neighborFinset b ∩ G.neighborFinset a).card = 0 := by
    have : H ∩ G.neighborFinset b ∩ G.neighborFinset a = H ∩ G.neighborFinset a ∩ G.neighborFinset b := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [this, hzero1]
  rw [cherry_sum_eq]
  have hab_mem : (a, b) ∈ H.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩
  have hba_mem : (b, a) ∈ H.offDiag.erase (a, b) :=
    Finset.mem_erase.mpr ⟨by intro h; exact hne (Prod.mk.inj h).1.symm,
      Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩⟩
  have hsplit1 := Finset.add_sum_erase H.offDiag
    (fun p => (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) hab_mem
  have hsplit2 := Finset.add_sum_erase (H.offDiag.erase (a, b))
    (fun p => (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) hba_mem
  have hrest : ∑ p ∈ (H.offDiag.erase (a, b)).erase (b, a),
        (H ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≤
      ((H.offDiag.erase (a, b)).erase (b, a)).card := by
    calc _ ≤ ∑ _p ∈ (H.offDiag.erase (a, b)).erase (b, a), 1 :=
          Finset.sum_le_sum fun p hp =>
            cherry_pair_le_one hnoC4 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      _ = _ := by simp
  have hcard1 := Finset.card_erase_add_one hab_mem
  have hcard2 := Finset.card_erase_add_one hba_mem
  have hoff : H.offDiag.card = H.card * (H.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]
  dsimp only at hsplit1 hsplit2
  rw [hzero1] at hsplit1
  rw [hzero2] at hsplit2
  omega

private lemma deg_in_H_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w u : V) (huw : G.Adj w u) :
    (G.neighborFinset u).card ≤
      (G.neighborFinset w ∩ G.neighborFinset u).card + 1 +
      (Fintype.card V - 1 - (G.neighborFinset w).card) := by
  let H := G.neighborFinset w
  have hw_notH : w ∉ H := G.notMem_neighborFinset_self w
  have hw_nu : w ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr huw.symm
  have hsub : G.neighborFinset u ⊆ (H ∩ G.neighborFinset u) ∪ {w} ∪ (Finset.univ \ (insert w H)) := by
    intro x hx
    by_cases hxH : x ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxH, hx⟩))
    · by_cases hxw : x = w
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hxw))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxw, hxH]⟩)
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le ((H ∩ G.neighborFinset u) ∪ {w}) (Finset.univ \ (insert w H))
  have hu2 := Finset.card_union_le (H ∩ G.neighborFinset u) {w}
  have hsdiff : (Finset.univ \ (insert w H)).card = Fintype.card V - (H.card + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_insert_of_notMem hw_notH]
  simp only [Finset.card_singleton] at hu2
  dsimp only [H] at hcard hu1 hu2 hsdiff
  omega

private lemma key_w4_maxdeg1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoW4 : ¬ HasW4 G)
    {w y : V} (hwy : w ≠ y) (_hnadj : ¬ G.Adj w y)
    {u : V} (hu : u ∈ G.neighborFinset w ∩ G.neighborFinset y) :
    ((G.neighborFinset w ∩ G.neighborFinset y) ∩ G.neighborFinset u).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨z1, hz1, z2, hz2, hne⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu hz1 hz2
  have hw_mem : w ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hu.1.symm
  have hy_mem : y ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hu.2.symm
  have hz1_mem : z1 ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hz1.2
  have hz2_mem : z2 ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hz2.2
  exact hnoW4 ⟨u, hasC4_of_two_common hw_mem hy_mem hz1_mem hz2_mem hwy hne
    hz1.1.1 hz1.1.2.symm hz2.1.2 hz2.1.1.symm⟩

private lemma even_sum_deg_induced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    Even (∑ u ∈ U, (U ∩ G.neighborFinset u).card) := by
  let S := (U ×ˢ U).filter (fun p => G.Adj p.1 p.2)
  have hsum : ∑ u ∈ U, (U ∩ G.neighborFinset u).card = S.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.card_eq_sum_ones]
    have : U ∩ G.neighborFinset u = U.filter (fun v => G.Adj u v) := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [this, Finset.sum_filter]
  rw [hsum]
  let P : Finset (Sym2 V) := S.image (fun p => s(p.1, p.2))
  have h2 : S.card = 2 * P.card := by
    have hfib : ∀ e ∈ P, (S.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      have huv' := Finset.mem_filter.mp huv
      have hne : u ≠ v := G.ne_of_adj huv'.2
      have hpair : S.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff, S, Finset.mem_product]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · subst hx; subst hy; exact ⟨⟨Finset.mem_product.mp huv'.1, huv'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
          · subst hx; subst hy
            exact ⟨⟨⟨(Finset.mem_product.mp huv'.1).2, (Finset.mem_product.mp huv'.1).1⟩,
              huv'.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2)) (s := S) (t := P)
      (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [hpart]
    calc ∑ e ∈ P, (S.filter (fun p => s(p.1, p.2) = e)).card
        = ∑ _e ∈ P, 2 := Finset.sum_congr rfl hfib
      _ = 2 * P.card := by simp [mul_comm]
  exact ⟨P.card, by omega⟩

private lemma nodup6 {V : Type*} [DecidableEq V] {a0 a1 a2 b0 b1 b2 : V}
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2)
    (hab : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y) :
    ([a0, a1, a2, b0, b1, b2] : List V).Nodup := by
  have h00 : a0 ≠ b0 := hab a0 (by simp) b0 (by simp)
  have h01 : a0 ≠ b1 := hab a0 (by simp) b1 (by simp)
  have h02 : a0 ≠ b2 := hab a0 (by simp) b2 (by simp)
  have h10 : a1 ≠ b0 := hab a1 (by simp) b0 (by simp)
  have h11 : a1 ≠ b1 := hab a1 (by simp) b1 (by simp)
  have h12 : a1 ≠ b2 := hab a1 (by simp) b2 (by simp)
  have h20 : a2 ≠ b0 := hab a2 (by simp) b0 (by simp)
  have h21 : a2 ≠ b1 := hab a2 (by simp) b1 (by simp)
  have h22 : a2 ≠ b2 := hab a2 (by simp) b2 (by simp)
  simp [List.nodup_cons, ha01, ha02, ha12, hb01, hb02, hb12,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]

private lemma no_simple_le8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : V)
    (h3 : 3 ≤ Fintype.card V) (h8 : Fintype.card V ≤ 8)
    (hdeg : ∀ v : V, v ≠ a → 5 ≤ (G.neighborFinset v).card)
    (hnoW4 : ¬ HasW4 G) (hnoK33 : ¬ HasK33E2 G) : False := by
  have hex_w : ∃ w : V, w ≠ a := by
    have hcard : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hcard
    by_cases hxa : x = a
    · exact ⟨y, fun h => hxy (hxa.trans h.symm)⟩
    · exact ⟨x, hxa⟩
  -- Every vertex has degree <= |V| - 1
  have hdeg_le : ∀ v : V, (G.neighborFinset v).card ≤ Fintype.card V - 1 := by
    intro v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, Finset.mem_univ x⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at this
    exact this
  -- Case n <= 5
  by_cases h5 : Fintype.card V ≤ 5
  · obtain ⟨w, hwa⟩ := hex_w
    have := hdeg w hwa
    have := hdeg_le w
    omega
  -- Case n = 6
  by_cases h6 : Fintype.card V = 6
  · -- V \ {a} has 5 vertices, all of degree 5, so all pairwise adjacent -> W_4!
    have hA : (Finset.univ.erase a).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h6]
    have hall_adj : ∀ u v : V, u ≠ a → u ≠ v → G.Adj u v := by
      intro u v hua huv
      have hd : (G.neighborFinset u).card = 5 := by
        have := hdeg u hua; have := hdeg_le u; omega
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, Finset.mem_univ x⟩
      have heq : G.neighborFinset u = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h6, hd])
      have hvmem : v ∈ G.neighborFinset u := by rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      exact (G.mem_neighborFinset _ _).mp hvmem
    -- Pick 5 distinct vertices from V \ {a}
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a).card)
    have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
    have h4 : ((Finset.univ.erase a).erase w).card = 4 := by
      rw [Finset.card_erase_of_mem hw, hA]
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase a).erase w).card)
    obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1, h4]; omega :
      0 < (((Finset.univ.erase a).erase w).erase v1).card)
    obtain ⟨v3, hv3⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, h4]; omega :
      0 < ((((Finset.univ.erase a).erase w).erase v1).erase v2).card)
    obtain ⟨v4, hv4⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv3, Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, h4]; omega :
      0 < (((((Finset.univ.erase a).erase w).erase v1).erase v2).erase v3).card)
    have hne : ∀ {x y : V}, x ∈ (Finset.univ.erase a).erase w → True → True := fun _ _ => trivial
    have h1w : v1 ≠ w := (Finset.mem_erase.mp hv1).1
    have h1a : v1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).1
    have h21 : v2 ≠ v1 := (Finset.mem_erase.mp hv2).1
    have h2w : v2 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).1
    have h2a : v2 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).2).1
    have h32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3).1
    have h31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).1
    have h3w : v3 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).2).1
    have h3a : v3 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).2).2).1
    have h43 : v4 ≠ v3 := (Finset.mem_erase.mp hv4).1
    have h42 : v4 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).1
    have h41 : v4 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).1
    have h4w : v4 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).2).1
    have h4a : v4 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).2).2).1
    exact hnoW4 ⟨w, v1, v2, v3, v4,
      (G.mem_neighborFinset _ _).mpr (hall_adj w v1 hwa h1w.symm),
      (G.mem_neighborFinset _ _).mpr (hall_adj w v2 hwa h2w.symm),
      (G.mem_neighborFinset _ _).mpr (hall_adj w v3 hwa h3w.symm),
      (G.mem_neighborFinset _ _).mpr (hall_adj w v4 hwa h4w.symm),
      h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm,
      hall_adj v1 v2 h1a h21.symm, hall_adj v2 v3 h2a h32.symm,
      hall_adj v3 v4 h3a h43.symm, hall_adj v4 v1 h4a h41⟩
  -- Case n = 7
  by_cases h7 : Fintype.card V = 7
  · obtain ⟨w, hwa⟩ := hex_w
    let H := G.neighborFinset w
    have hnoC4 : ¬ HasC4 G H := fun hc => hnoW4 ⟨w, hc⟩
    have hdw5 : 5 ≤ H.card := hdeg w hwa
    have hdw6 : H.card ≤ 6 := by have := hdeg_le w; dsimp only [H]; omega
    have hcher := cherry_bound hnoC4
    have hHa : H.card - 1 ≤ (H.erase a).card := by
      by_cases haH : a ∈ H
      · rw [Finset.card_erase_of_mem haH]
      · rw [Finset.erase_eq_of_notMem haH]; omega
    by_cases hdw : H.card = 6
    · rw [hdw] at hcher hHa
      have hsum_ge : (H.erase a).card * 12 ≤
          ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
        calc (H.erase a).card * 12
            = ∑ _u ∈ H.erase a, 12 := by simp
          _ ≤ ∑ u ∈ H.erase a, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hua : u ≠ a := (Finset.mem_erase.mp hu).1
              have huH : u ∈ H := Finset.mem_of_mem_erase hu
              have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
              have hd5 := hdeg u hua
              dsimp only [H] at hdw ⊢
              have h4 : 4 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card := by omega
              have : 4 * (4 - 1) ≤ (G.neighborFinset w ∩ G.neighborFinset u).card * ((G.neighborFinset w ∩ G.neighborFinset u).card - 1) :=
                Nat.mul_le_mul h4 (Nat.sub_le_sub_right h4 1)
              omega
          _ ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset a H)
      omega
    · have hdw5' : H.card = 5 := by omega
      rw [hdw5'] at hcher hHa
      have hsum_ge : (H.erase a).card * 6 ≤
          ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
        calc (H.erase a).card * 6
            = ∑ _u ∈ H.erase a, 6 := by simp
          _ ≤ ∑ u ∈ H.erase a, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hua : u ≠ a := (Finset.mem_erase.mp hu).1
              have huH : u ∈ H := Finset.mem_of_mem_erase hu
              have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
              have hd5 := hdeg u hua
              dsimp only [H] at hdw5' ⊢
              have h3 : 3 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card := by omega
              have : 3 * (3 - 1) ≤ (G.neighborFinset w ∩ G.neighborFinset u).card * ((G.neighborFinset w ∩ G.neighborFinset u).card - 1) :=
                Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1)
              omega
          _ ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset a H)
      omega
  -- Case n = 8
  have h8' : Fintype.card V = 8 := by omega
  -- First show every w ≠ a has degree = 5
  have hdeg5 : ∀ w : V, w ≠ a → (G.neighborFinset w).card = 5 := by
    intro w hwa
    let H := G.neighborFinset w
    have hnoC4 : ¬ HasC4 G H := fun hc => hnoW4 ⟨w, hc⟩
    have hdw5 : 5 ≤ H.card := hdeg w hwa
    have hdw7 : H.card ≤ 7 := by have := hdeg_le w; dsimp only [H]; omega
    by_contra hne5
    by_cases hdw7' : H.card = 7
    · have hcher := cherry_bound hnoC4
      rw [hdw7'] at hcher
      have hHa : 6 ≤ (H.erase a).card := by
        by_cases haH : a ∈ H
        · rw [Finset.card_erase_of_mem haH]; omega
        · rw [Finset.erase_eq_of_notMem haH]; omega
      have hsum_ge : (H.erase a).card * 12 ≤
          ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
        calc (H.erase a).card * 12
            = ∑ _u ∈ H.erase a, 12 := by simp
          _ ≤ ∑ u ∈ H.erase a, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hua : u ≠ a := (Finset.mem_erase.mp hu).1
              have huH : u ∈ H := Finset.mem_of_mem_erase hu
              have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
              have hd5 := hdeg u hua
              dsimp only [H] at hdw7' ⊢
              have h4 : 4 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card := by omega
              have : 4 * (4 - 1) ≤ (G.neighborFinset w ∩ G.neighborFinset u).card * ((G.neighborFinset w ∩ G.neighborFinset u).card - 1) :=
                Nat.mul_le_mul h4 (Nat.sub_le_sub_right h4 1)
              omega
          _ ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset a H)
      omega
    · have hdw6 : H.card = 6 := by dsimp only [H] at hdw5 hdw7 hdw7' ⊢; omega
      have hu3 : ∀ u ∈ H, u ≠ a → 3 ≤ (H ∩ G.neighborFinset u).card := by
        intro u huH hua
        have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
        have hd5 := hdeg u hua
        dsimp only [H] at hdw6 ⊢
        omega
      by_cases haH : a ∈ H
      · have hHa5 : (H.erase a).card = 5 := by rw [Finset.card_erase_of_mem haH, hdw6]
        have hsum_er : 30 ≤
            ∑ u ∈ H.erase a, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
          calc 30 = (H.erase a).card * 6 := by rw [hHa5]
            _ = ∑ _u ∈ H.erase a, 6 := by simp
            _ ≤ ∑ u ∈ H.erase a, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have h3 := hu3 u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1
                have : 3 * (3 - 1) ≤ (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
                  Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1)
                omega
        have hsplit := Finset.add_sum_erase H
          (fun u => (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1)) haH
        by_cases hda0 : (H ∩ G.neighborFinset a).card = 0
        · -- Every u ∈ H.erase a has all its H-neighbors inside H.erase a!
          have hnoC4' : ¬ HasC4 G (H.erase a) := by
            rintro ⟨v1, v2, v3, v4, h1, h2, h3, h4, rest⟩
            exact hnoC4 ⟨v1, v2, v3, v4, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2,
              Finset.mem_of_mem_erase h3, Finset.mem_of_mem_erase h4, rest⟩
          have hcher' := cherry_bound hnoC4'
          have hge : 30 ≤ ∑ u ∈ H.erase a,
              ((H.erase a) ∩ G.neighborFinset u).card * (((H.erase a) ∩ G.neighborFinset u).card - 1) := by
            calc 30 ≤ ∑ u ∈ H.erase a,
                  (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := hsum_er
              _ = ∑ u ∈ H.erase a,
                  ((H.erase a) ∩ G.neighborFinset u).card * (((H.erase a) ∩ G.neighborFinset u).card - 1) := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  have hsub : H ∩ G.neighborFinset u = (H.erase a) ∩ G.neighborFinset u := by
                    ext x
                    simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                    constructor
                    · rintro ⟨hxH, hux⟩
                      refine ⟨⟨?_, hxH⟩, hux⟩
                      intro hxa; rw [hxa] at hux
                      have huin : u ∈ H ∩ G.neighborFinset a :=
                        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu, (G.mem_neighborFinset _ _).mpr hux.symm⟩
                      rw [Finset.card_eq_zero.mp hda0] at huin
                      exact Finset.notMem_empty u huin
                    · rintro ⟨⟨_, hxH⟩, hux⟩; exact ⟨hxH, hux⟩
                  rw [hsub]
          rw [hHa5] at hcher'
          omega
        · by_cases hda1 : (H ∩ G.neighborFinset a).card = 1
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (H ∩ G.neighborFinset a).card)
            obtain ⟨hbH, hab⟩ := Finset.mem_inter.mp hb
            have hcher1 := cherry_bound_with_deg1 hnoC4 haH hbH ((G.mem_neighborFinset _ _).mp hab) hda1
            rw [hdw6] at hcher1
            omega
          · have hda2 : 2 ≤ (H ∩ G.neighborFinset a).card := by omega
            have ha_term : 2 ≤ (H ∩ G.neighborFinset a).card * ((H ∩ G.neighborFinset a).card - 1) := by
              have : 2 * (2 - 1) ≤ (H ∩ G.neighborFinset a).card * ((H ∩ G.neighborFinset a).card - 1) :=
                Nat.mul_le_mul hda2 (Nat.sub_le_sub_right hda2 1)
              omega
            have hcher := cherry_bound hnoC4
            rw [hdw6] at hcher
            omega
      · have hcher := cherry_bound hnoC4
        rw [hdw6] at hcher
        have hsum_ge : 36 ≤
            ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
          calc 36 = H.card * 6 := by rw [hdw6]
            _ = ∑ _u ∈ H, 6 := by simp
            _ ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hua : u ≠ a := fun h => haH (h ▸ hu)
                have h3 := hu3 u hu hua
                have : 3 * (3 - 1) ≤ (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
                  Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1)
                omega
        omega
  -- Now every v ≠ a has degree exactly 5!
  obtain ⟨w, hwa⟩ := hex_w
  let H := G.neighborFinset w
  have hH5 : H.card = 5 := hdeg5 w hwa
  have hw_notH : w ∉ H := G.notMem_neighborFinset_self w
  let Out := Finset.univ \ (insert w H)
  have hOut2 : Out.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_insert_of_notMem hw_notH, hH5, h8']
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < Out.card)
  -- Pick y ∈ {p1, p2} with y ≠ a, and let x be the other
  obtain ⟨y, x, hyOut, hxOut, hya, hxy, hOut_eq⟩ :
      ∃ y x : V, y ∈ Out ∧ x ∈ Out ∧ y ≠ a ∧ x ≠ y ∧ Out = {y, x} := by
    have hpair : Out = {p1, p2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hp12, hOut2])).symm
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    by_cases h1a : p1 = a
    · exact ⟨p2, p1, hp2, hp1, fun h => hp12 (h1a.trans h.symm), hp12,
        by rw [hpair, Finset.pair_comm]⟩
    · exact ⟨p1, p2, hp1, hp2, h1a, hp12.symm, hpair⟩
  have hwy : w ≠ y := by
    intro h; subst h; simp [Out] at hyOut
  have hwx : w ≠ x := by
    intro h; subst h; simp [Out] at hxOut
  have hwy_nadj : ¬ G.Adj w y := by
    intro hadj
    have : y ∈ insert w H := Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj)
    exact (Finset.mem_sdiff.mp hyOut).2 this
  have hwx_nadj : ¬ G.Adj w x := by
    intro hadj
    have : x ∈ insert w H := Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj)
    exact (Finset.mem_sdiff.mp hxOut).2 this
  have hy_deg : (G.neighborFinset y).card = 5 := hdeg5 y hya
  let U := H ∩ G.neighborFinset y
  have hU_max1 : ∀ u ∈ U, (U ∩ G.neighborFinset u).card ≤ 1 :=
    fun u hu => key_w4_maxdeg1 hnoW4 hwy hwy_nadj hu
  -- Every neighbor of y is either in H or equals x!
  have hNy_sub : G.neighborFinset y ⊆ U ∪ {x} := by
    intro z hz
    by_cases hzH : z ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzH, hz⟩)
    · have hzw : z ≠ w := fun h => hwy_nadj (h ▸ ((G.mem_neighborFinset _ _).mp hz).symm)
      have hzy : z ≠ y := (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hz)).symm
      have hzOut : z ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzw, hzH]⟩
      rw [hOut_eq, Finset.mem_insert, Finset.mem_singleton] at hzOut
      rcases hzOut with rfl | rfl
      · exact (hzy rfl).elim
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
  by_cases hxy_adj : G.Adj x y
  · -- U has size 4 (since x ∉ H, y ∉ H, y has 5 neighbors, one is x)
    have hx_notH : x ∉ H := fun h => hwx_nadj ((G.mem_neighborFinset _ _).mp h)
    have hU4 : U.card = 4 := by
      have hxU : x ∉ U := fun h => hx_notH (Finset.mem_inter.mp h).1
      have hle1 : 5 ≤ U.card + 1 := by
        have := Finset.card_le_card hNy_sub
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hxU),
          Finset.card_singleton, hy_deg] at this
        exact this
      have hle2 : U.card ≤ 4 := by
        have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset _ _).mpr hxy_adj.symm
        have hsub : U ⊆ (G.neighborFinset y).erase x := by
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun h => hxU (h ▸ hz), (Finset.mem_inter.mp hz).2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxNy, hy_deg] at this
        exact this
      omega
    -- H \ U has size 1, say {z0}
    have hHU1 : (H \ U).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hH5, hU4]
    -- Every u ∈ U \ {a} has deg_H(u) ≤ 2, hence u ~ x AND u has 1 neighbor in U!
    have hUa_ge3 : 3 ≤ (U.erase a).card := by
      by_cases haU : a ∈ U
      · rw [Finset.card_erase_of_mem haU, hU4]
      · rw [Finset.erase_eq_of_notMem haU, hU4]; omega
    have hu_props : ∀ u ∈ U.erase a, G.Adj u x ∧ (U ∩ G.neighborFinset u).card = 1 := by
      intro u hu
      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
      have huU : u ∈ U := Finset.mem_of_mem_erase hu
      have huH : u ∈ H := (Finset.mem_inter.mp huU).1
      have huy : G.Adj y u := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huU).2
      have hdu5 : (G.neighborFinset u).card = 5 := hdeg5 u hua
      -- Partition N(u) into (U ∩ N(u)), ((H \ U) ∩ N(u)), {w}, {y}, and maybe {x}
      have hsub1 : H ∩ G.neighborFinset u ⊆ (U ∩ G.neighborFinset u) ∪ (H \ U) := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzU, (Finset.mem_inter.mp hz).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, hzU⟩)
      have hHnu_le : (H ∩ G.neighborFinset u).card ≤ (U ∩ G.neighborFinset u).card + 1 := by
        have := Finset.card_le_card hsub1
        have := Finset.card_union_le (U ∩ G.neighborFinset u) (H \ U)
        omega
      have hU1 : (U ∩ G.neighborFinset u).card ≤ 1 := hU_max1 u huU
      -- Also N(u) ⊆ (H ∩ N(u)) ∪ {w, y} ∪ (if Adj u x then {x} else ∅)
      have hsub2 : G.neighborFinset u ⊆ (H ∩ G.neighborFinset u) ∪ {w} ∪ {y} ∪
          (if G.Adj u x then {x} else ∅) := by
        intro z hz
        by_cases hzH : z ∈ H
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hzH, hz⟩)))
        · by_cases hzw : z = w
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_singleton.mpr hzw)))
          · have hzOut : z ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzw, hzH]⟩
            rw [hOut_eq, Finset.mem_insert, Finset.mem_singleton] at hzOut
            rcases hzOut with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self z))
            · have hux : G.Adj u z := (G.mem_neighborFinset _ _).mp hz
              exact Finset.mem_union_right _ (by simp [hux])
      have hcard2 := Finset.card_le_card hsub2
      have hle_u := Finset.card_union_le ((H ∩ G.neighborFinset u) ∪ {w} ∪ {y}) (if G.Adj u x then {x} else ∅)
      have hle_u2 := Finset.card_union_le ((H ∩ G.neighborFinset u) ∪ {w}) {y}
      have hle_u3 := Finset.card_union_le (H ∩ G.neighborFinset u) {w}
      simp only [Finset.card_singleton] at hle_u2 hle_u3
      by_cases hux : G.Adj u x
      · simp only [if_pos hux, Finset.card_singleton] at hcard2 hle_u
        exact ⟨hux, by omega⟩
      · simp only [if_neg hux, Finset.card_empty] at hcard2 hle_u
        omega
    -- Pick 3 distinct vertices u1, u2, u3 in U.erase a
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase a).card)
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1]; omega :
      0 < ((U.erase a).erase u1).card)
    obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hu2, Finset.card_erase_of_mem hu1]; omega :
      0 < (((U.erase a).erase u1).erase u2).card)
    have hu2_in : u2 ∈ U.erase a := Finset.mem_of_mem_erase hu2
    have hu3_in : u3 ∈ U.erase a := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu3)
    have h21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
    have h32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3).1
    have h31 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).1
    -- At least two of u1, u2, u3 must be adjacent (otherwise all 3 are adjacent to the unique 4th vertex of U, violating hU_max1!)
    have hex_edge : G.Adj u1 u2 ∨ G.Adj u1 u3 ∨ G.Adj u2 u3 := by
      by_contra hno
      push Not at hno
      obtain ⟨h12, h13, h23⟩ := hno
      obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by rw [(hu_props u1 hu1).2]; omega :
        0 < (U ∩ G.neighborFinset u1).card)
      obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by rw [(hu_props u2 hu2_in).2]; omega :
        0 < (U ∩ G.neighborFinset u2).card)
      obtain ⟨z3, hz3⟩ := Finset.card_pos.mp (by rw [(hu_props u3 hu3_in).2]; omega :
        0 < (U ∩ G.neighborFinset u3).card)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz1 hz2 hz3
      -- None of z1, z2, z3 is in {u1, u2, u3}, and |U \ {u1, u2, u3}| = 1, so z1 = z2 = z3!
      let B : Finset V := {u1, u2, u3}
      have hB3 : B.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm]), Finset.card_pair h32.symm]
      have hBsub : B ⊆ U := by
        intro z hz; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_of_mem_erase hu1
        · exact Finset.mem_of_mem_erase hu2_in
        · exact Finset.mem_of_mem_erase hu3_in
      have hUB1 : (U \ B).card = 1 := by rw [Finset.card_sdiff_of_subset hBsub, hU4, hB3]
      have hz1_in : z1 ∈ U \ B := Finset.mem_sdiff.mpr ⟨hz1.1, by
        simp only [B, Finset.mem_insert, Finset.mem_singleton]
        rintro (hz | hz | hz)
        · rw [hz] at hz1; exact G.loopless.irrefl u1 hz1.2
        · rw [hz] at hz1; exact h12 hz1.2
        · rw [hz] at hz1; exact h13 hz1.2⟩
      have hz2_in : z2 ∈ U \ B := Finset.mem_sdiff.mpr ⟨hz2.1, by
        simp only [B, Finset.mem_insert, Finset.mem_singleton]
        rintro (hz | hz | hz)
        · rw [hz] at hz2; exact h12 hz2.2.symm
        · rw [hz] at hz2; exact G.loopless.irrefl u2 hz2.2
        · rw [hz] at hz2; exact h23 hz2.2⟩
      have hz12 : z1 = z2 := by
        by_contra hne
        have hsub : {z1, z2} ⊆ U \ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hUB1] at this; omega
      -- Now z1 ∈ U is adjacent to both u1 and u2 (both in U)!
      have hsub : {u1, u2} ⊆ U ∩ G.neighborFinset z1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu1, (G.mem_neighborFinset _ _).mpr hz1.2.symm⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu2_in, (G.mem_neighborFinset _ _).mpr (hz12 ▸ hz2.2).symm⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h21.symm] at hle
      have := hU_max1 z1 hz1.1
      omega
    -- Permute (u1, u2, u3) to (b0, b1, b2) so that b0 ~ b1
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hb01, hb02, hb12, hbadj⟩ :
        ∃ b0 b1 b2 : V, b0 ∈ U.erase a ∧ b1 ∈ U.erase a ∧ b2 ∈ U.erase a ∧
          b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ G.Adj b0 b1 := by
      rcases hex_edge with h | h | h
      · exact ⟨u1, u2, u3, hu1, hu2_in, hu3_in, h21.symm, h31.symm, h32.symm, h⟩
      · exact ⟨u1, u3, u2, hu1, hu3_in, hu2_in, h31.symm, h21.symm, h32, h⟩
      · exact ⟨u2, u3, u1, hu2_in, hu3_in, hu1, h32.symm, h21, h31, h⟩
    -- Build K_{3,3}+2e with A = {x, y, w} (edge x ~ y) and B = {b0, b1, b2} (edge b0 ~ b1)
    have hdisj : ∀ p ∈ ({x, y, w} : Finset V), ∀ q ∈ ({b0, b1, b2} : Finset V), p ≠ q := by
      intro p hp q hq heq
      subst heq
      have hqH : p ∈ H := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb0)).1
        · exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb1)).1
        · exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb2)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_insert_of_mem hqH)
      · exact (Finset.mem_sdiff.mp hyOut).2 (Finset.mem_insert_of_mem hqH)
      · exact hw_notH hqH
    exact hnoK33 ⟨x, y, w, b0, b1, b2,
      nodup6 hxy hwx.symm hwy.symm hb01 hb02 hb12 hdisj,
      (hu_props b0 hb0).1.symm, (hu_props b1 hb1).1.symm, (hu_props b2 hb2).1.symm,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb0)).2,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb1)).2,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb2)).2,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb0)).1,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb1)).1,
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hb2)).1,
      hxy_adj, hbadj⟩
  · -- x ≁ y, so G.neighborFinset y ⊆ U, hence U = H (size 5), so Δ(H) ≤ 1!
    have hNy_subU : G.neighborFinset y ⊆ U := by
      intro z hz
      have h := hNy_sub hz
      rcases Finset.mem_union.mp h with hzU | hzx
      · exact hzU
      · rw [Finset.mem_singleton.mp hzx] at hz
        exact (hxy_adj ((G.mem_neighborFinset _ _).mp hz).symm).elim
    have hUH : U = H :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by have := Finset.card_le_card hNy_subU; omega)
    -- Pick u ∈ H.erase a (exists since |H| = 5): deg_H(u) ≥ 2 contradicts hU_max1!
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
      by_cases haH : a ∈ H
      · rw [Finset.card_erase_of_mem haH, hH5]; omega
      · rw [Finset.erase_eq_of_notMem haH, hH5]; omega : 0 < (H.erase a).card)
    have hua : u ≠ a := (Finset.mem_erase.mp hu).1
    have huH : u ∈ H := Finset.mem_of_mem_erase hu
    have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
    have hd5 : (G.neighborFinset u).card = 5 := hdeg5 u hua
    have hle1 := hU_max1 u (hUH.symm ▸ huH)
    rw [hUH] at hle1
    dsimp only [H] at hH5 hle1
    omega

private lemma no_simple_eq9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a w : V) (h9 : Fintype.card V = 9)
    (hwa : w ≠ a) (hnwa : ¬ G.Adj w a) (hdw6 : 6 ≤ (G.neighborFinset w).card)
    (hdeg : ∀ v : V, v ≠ a → 5 ≤ (G.neighborFinset v).card)
    (hnoW4 : ¬ HasW4 G) (hnoK33 : ¬ HasK33E2 G) : False := by
  let H := G.neighborFinset w
  have hnoC4 : ¬ HasC4 G H := fun hc => hnoW4 ⟨w, hc⟩
  have hw_notH : w ∉ H := G.notMem_neighborFinset_self w
  have ha_notH : a ∉ H := fun h => hnwa ((G.mem_neighborFinset _ _).mp h)
  have hdeg_le : ∀ v : V, (G.neighborFinset v).card ≤ 8 := by
    intro v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, Finset.mem_univ x⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h9] at this
    exact this
  have hH_le7 : H.card ≤ 7 := by
    have hsub : H ⊆ (Finset.univ.erase w).erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => ha_notH (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => hw_notH (h ▸ hx), Finset.mem_univ x⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa.symm, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, h9] at this
    exact this
  -- Case deg(w) = 7: every u ∈ H has deg_H(u) ≥ 3, sum even => at least one ≥ 4 => cherries ≥ 48 > 42!
  by_cases hH7 : H.card = 7
  · have hu3 : ∀ u ∈ H, 3 ≤ (H ∩ G.neighborFinset u).card := by
      intro u huH
      have hua : u ≠ a := fun h => ha_notH (h ▸ huH)
      have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
      have hd5 := hdeg u hua
      dsimp only [H] at hH7 ⊢
      omega
    have hex4 : ∃ u0 ∈ H, 4 ≤ (H ∩ G.neighborFinset u0).card := by
      by_contra hno4
      push Not at hno4
      have hall3 : ∀ u ∈ H, (H ∩ G.neighborFinset u).card = 3 := fun u hu => by
        have := hu3 u hu; have := hno4 u hu; omega
      have hev := even_sum_deg_induced G H
      have hsum21 : ∑ u ∈ H, (H ∩ G.neighborFinset u).card = 21 := by
        rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hH7]
      rw [hsum21] at hev
      rcases hev with ⟨r, hr⟩; omega
    obtain ⟨u0, hu0, h4⟩ := hex4
    have hsplit := Finset.add_sum_erase H
      (fun u => (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1)) hu0
    have hterm0 : 12 ≤ (H ∩ G.neighborFinset u0).card * ((H ∩ G.neighborFinset u0).card - 1) := by
      have : 4 * (4 - 1) ≤ (H ∩ G.neighborFinset u0).card * ((H ∩ G.neighborFinset u0).card - 1) :=
        Nat.mul_le_mul h4 (Nat.sub_le_sub_right h4 1)
      omega
    have hrest : 36 ≤ ∑ u ∈ H.erase u0,
        (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
      calc 36 = (H.erase u0).card * 6 := by rw [Finset.card_erase_of_mem hu0, hH7]
        _ = ∑ _u ∈ H.erase u0, 6 := by simp
        _ ≤ ∑ u ∈ H.erase u0, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have h3 := hu3 u (Finset.mem_of_mem_erase hu)
            have : 3 * (3 - 1) ≤ (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) :=
              Nat.mul_le_mul h3 (Nat.sub_le_sub_right h3 1)
            omega
    have hcher := cherry_bound hnoC4
    rw [hH7] at hcher
    omega
  -- Now H.card = 6! Outside insert w H are exactly 2 vertices {a, y}!
  have hH6 : H.card = 6 := by dsimp only [H] at hdw6 hH_le7 hH7 ⊢; omega
  let Out := Finset.univ \ (insert w H)
  have hOut2 : Out.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_insert_of_notMem hw_notH, hH6, h9]
  have haOut : a ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [hwa.symm, ha_notH]⟩
  have her1 : (Out.erase a).card = 1 := by rw [Finset.card_erase_of_mem haOut, hOut2]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Out.erase a).card)
  have hya : y ≠ a := (Finset.mem_erase.mp hy).1
  have hyOut : y ∈ Out := Finset.mem_of_mem_erase hy
  have hOut_eq : Out = {a, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hya.symm, hOut2])).symm
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hwy : w ≠ y := by intro h; subst h; simp [Out] at hyOut
  have hwy_nadj : ¬ G.Adj w y := fun hadj =>
    (Finset.mem_sdiff.mp hyOut).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj))
  have hy_notH : y ∉ H := fun h => hwy_nadj ((G.mem_neighborFinset _ _).mp h)
  -- Every u ∈ H has deg_H(u) ≥ 2
  have hu2 : ∀ u ∈ H, 2 ≤ (H ∩ G.neighborFinset u).card := by
    intro u huH
    have hua : u ≠ a := fun h => ha_notH (h ▸ huH)
    have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp huH)
    have hd5 := hdeg u hua
    dsimp only [H] at hH6 ⊢
    omega
  -- Key W_4 lemma on U = H ∩ N(y)
  let U := H ∩ G.neighborFinset y
  have hU_max1 : ∀ u ∈ U, (U ∩ G.neighborFinset u).card ≤ 1 :=
    fun u hu => key_w4_maxdeg1 hnoW4 hwy hwy_nadj hu
  -- Every neighbor of y is in U or equals a
  have hNy_sub : G.neighborFinset y ⊆ U ∪ {a} := by
    intro z hz
    by_cases hzH : z ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzH, hz⟩)
    · have hzw : z ≠ w := fun h => hwy_nadj (h ▸ ((G.mem_neighborFinset _ _).mp hz).symm)
      have hzy : z ≠ y := (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hz)).symm
      have hzOut : z ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzw, hzH]⟩
      rw [hOut_eq, Finset.mem_insert, Finset.mem_singleton] at hzOut
      rcases hzOut with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
      · exact (hzy rfl).elim
  -- Split on whether y ~ a!
  by_cases hya_adj : G.Adj y a
  · -- Subcase y ~ a: let T = {u ∈ H | 3 ≤ deg_H(u)}, S = {u ∈ H | deg_H(u) = 2}
    let T := H.filter (fun u => 3 ≤ (H ∩ G.neighborFinset u).card)
    let S := H.filter (fun u => (H ∩ G.neighborFinset u).card = 2)
    -- Any two distinct vertices in T are adjacent!
    have hT_clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      by_contra hnadj
      have huH := (Finset.mem_filter.mp hu).1
      have hvH := (Finset.mem_filter.mp hv).1
      have hdu := (Finset.mem_filter.mp hu).2
      have hdv := (Finset.mem_filter.mp hv).2
      have hsub1 : H ∩ G.neighborFinset u ⊆ (H.erase u).erase v := by
        intro z hz
        obtain ⟨hzH, huz⟩ := Finset.mem_inter.mp hz
        have hzu : z ≠ u := (G.ne_of_adj ((G.mem_neighborFinset _ _).mp huz)).symm
        have hzv : z ≠ v := fun h => hnadj (h ▸ (G.mem_neighborFinset _ _).mp huz)
        exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzH⟩⟩
      have hsub2 : H ∩ G.neighborFinset v ⊆ (H.erase u).erase v := by
        intro z hz
        obtain ⟨hzH, hvz⟩ := Finset.mem_inter.mp hz
        have hzv : z ≠ v := (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hvz)).symm
        have hzu : z ≠ u := fun h => hnadj (h ▸ ((G.mem_neighborFinset _ _).mp hvz).symm)
        exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzH⟩⟩
      have hcard4 : ((H.erase u).erase v).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvH⟩),
          Finset.card_erase_of_mem huH, hH6]
      have hun := Finset.card_union_add_card_inter (H ∩ G.neighborFinset u) (H ∩ G.neighborFinset v)
      have hle4 := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hge2 : 2 ≤ ((H ∩ G.neighborFinset u) ∩ (H ∩ G.neighborFinset v)).card := by omega
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp
        (by omega : 1 < ((H ∩ G.neighborFinset u) ∩ (H ∩ G.neighborFinset v)).card)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz1 hz2
      exact hnoC4 (hasC4_of_two_common huH hvH hz1.1.1 hz2.1.1 huv hz12
        hz1.1.2 hz1.2.2.symm hz2.2.2 hz2.1.2.symm)
    -- |T| ≤ 2!
    have hT_le2 : T.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht1]; omega :
        0 < (T.erase t1).card)
      obtain ⟨t3, ht3⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ht2, Finset.card_erase_of_mem ht1]; omega :
        0 < ((T.erase t1).erase t2).card)
      have ht2T : t2 ∈ T := Finset.mem_of_mem_erase ht2
      have ht3T : t3 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht3)
      have h21 : t2 ≠ t1 := (Finset.mem_erase.mp ht2).1
      have h32 : t3 ≠ t2 := (Finset.mem_erase.mp ht3).1
      have h31 : t3 ≠ t1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht3).2).1
      have ht1H : t1 ∈ H := (Finset.mem_filter.mp ht1).1
      have ht2H : t2 ∈ H := (Finset.mem_filter.mp ht2T).1
      have ht3H : t3 ∈ H := (Finset.mem_filter.mp ht3T).1
      have ha12 : G.Adj t1 t2 := hT_clique t1 ht1 t2 ht2T h21.symm
      have ha13 : G.Adj t1 t3 := hT_clique t1 ht1 t3 ht3T h31.symm
      have ha23 : G.Adj t2 t3 := hT_clique t2 ht2T t3 ht3T h32.symm
      let K : Finset V := {t1, t2, t3}
      -- Each ti has a neighbor xi ∈ H \ K
      have hex_out : ∀ ti ∈ T, ti ∈ K → ∃ xi ∈ H \ K, G.Adj ti xi := by
        intro ti hti htiK
        have h3 := (Finset.mem_filter.mp hti).2
        have hsub : (H ∩ G.neighborFinset ti) ∩ K ⊆ K.erase ti := by
          intro z hz
          obtain ⟨hz1, hzK⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz1).2)).symm, hzK⟩
        have hK3 : K.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm]), Finset.card_pair h32.symm]
        have hle2 : ((H ∩ G.neighborFinset ti) ∩ K).card ≤ 2 := by
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem htiK, hK3] at this; exact this
        have hpos : 0 < ((H ∩ G.neighborFinset ti) \ K).card := by
          have := Finset.card_sdiff_add_card_inter (H ∩ G.neighborFinset ti) K; omega
        obtain ⟨xi, hxi⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxi1, hxiK⟩ := Finset.mem_sdiff.mp hxi
        obtain ⟨hxiH, hxadj⟩ := Finset.mem_inter.mp hxi1
        exact ⟨xi, Finset.mem_sdiff.mpr ⟨hxiH, hxiK⟩, (G.mem_neighborFinset _ _).mp hxadj⟩
      obtain ⟨x1, hx1, h1x1⟩ := hex_out t1 ht1 (by simp [K])
      obtain ⟨x2, hx2, h2x2⟩ := hex_out t2 ht2T (by simp [K])
      obtain ⟨x3, hx3, h3x3⟩ := hex_out t3 ht3T (by simp [K])
      have hx1H : x1 ∈ H := (Finset.mem_sdiff.mp hx1).1
      have hx2H : x2 ∈ H := (Finset.mem_sdiff.mp hx2).1
      have hx3H : x3 ∈ H := (Finset.mem_sdiff.mp hx3).1
      -- No xi can be adjacent to two different tj's (gives C4 with the third tk!)
      have hno2 : ∀ {x : V}, x ∈ H → x ≠ t1 → x ≠ t2 → x ≠ t3 →
          ¬(G.Adj t1 x ∧ G.Adj t2 x) ∧ ¬(G.Adj t1 x ∧ G.Adj t3 x) ∧ ¬(G.Adj t2 x ∧ G.Adj t3 x) := by
        intro x hxH hxt1 hxt2 hxt3
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          exact hnoC4 (hasC4_of_two_common ht1H ht2H ht3H hxH h21.symm hxt3.symm ha13 ha23.symm h2 h1.symm)
        · rintro ⟨h1, h3⟩
          exact hnoC4 (hasC4_of_two_common ht1H ht3H ht2H hxH h31.symm hxt2.symm ha12 ha23 h3 h1.symm)
        · rintro ⟨h2, h3⟩
          exact hnoC4 (hasC4_of_two_common ht2H ht3H ht1H hxH h32.symm hxt1.symm ha12.symm ha13 h3 h2.symm)
      have hx1_neq : x1 ≠ t1 ∧ x1 ≠ t2 ∧ x1 ≠ t3 := by
        have h := (Finset.mem_sdiff.mp hx1).2; simp [K] at h; exact h
      have hx2_neq : x2 ≠ t1 ∧ x2 ≠ t2 ∧ x2 ≠ t3 := by
        have h := (Finset.mem_sdiff.mp hx2).2; simp [K] at h; exact h
      have hx3_neq : x3 ≠ t1 ∧ x3 ≠ t2 ∧ x3 ≠ t3 := by
        have h := (Finset.mem_sdiff.mp hx3).2; simp [K] at h; exact h
      have hx12 : x1 ≠ x2 := fun h => (hno2 hx1H hx1_neq.1 hx1_neq.2.1 hx1_neq.2.2).1 ⟨h1x1, h.symm ▸ h2x2⟩
      have hx13 : x1 ≠ x3 := fun h => (hno2 hx1H hx1_neq.1 hx1_neq.2.1 hx1_neq.2.2).2.1 ⟨h1x1, h.symm ▸ h3x3⟩
      have hx23 : x2 ≠ x3 := fun h => (hno2 hx2H hx2_neq.1 hx2_neq.2.1 hx2_neq.2.2).2.2 ⟨h2x2, h.symm ▸ h3x3⟩
      -- So H = {t1, t2, t3, x1, x2, x3}, and x1 has deg_H(x1) ≥ 2, with only t1 in K, so x1 ~ x2 or x1 ~ x3!
      have hH_eq : H = {t1, t2, t3, x1, x2, x3} := by
        have hsub : ({t1, t2, t3, x1, x2, x3} : Finset V) ⊆ H := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hcard6 : ({t1, t2, t3, x1, x2, x3} : Finset V).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, hx1_neq.1.symm, hx2_neq.1.symm, hx3_neq.1.symm]),
              Finset.card_insert_of_notMem (by simp [h32.symm, hx1_neq.2.1.symm, hx2_neq.2.1.symm, hx3_neq.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hx1_neq.2.2.symm, hx2_neq.2.2.symm, hx3_neq.2.2.symm]),
              Finset.card_insert_of_notMem (by simp [hx12, hx13]),
              Finset.card_pair hx23]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard6, hH6])).symm
      have hdx1 : 2 ≤ (H ∩ G.neighborFinset x1).card := hu2 x1 hx1H
      have ht1_in : t1 ∈ H ∩ G.neighborFinset x1 :=
        Finset.mem_inter.mpr ⟨ht1H, (G.mem_neighborFinset _ _).mpr h1x1.symm⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ht1_in]; omega : 0 < ((H ∩ G.neighborFinset x1).erase t1).card)
      have hzt1 : z ≠ t1 := (Finset.mem_erase.mp hz).1
      obtain ⟨hzH, hx1z⟩ := Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)
      have hx1z' : G.Adj x1 z := (G.mem_neighborFinset _ _).mp hx1z
      rw [hH_eq] at hzH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hz' | hz' | hz' | hz' | hz' | hz'
      · exact hzt1 hz'
      · rw [hz'] at hx1z'; exact (hno2 hx1H hx1_neq.1 hx1_neq.2.1 hx1_neq.2.2).1 ⟨h1x1, hx1z'.symm⟩
      · rw [hz'] at hx1z'; exact (hno2 hx1H hx1_neq.1 hx1_neq.2.1 hx1_neq.2.2).2.1 ⟨h1x1, hx1z'.symm⟩
      · rw [hz'] at hx1z'; exact G.loopless.irrefl x1 hx1z'
      · rw [hz'] at hx1z'
        exact hnoC4 ⟨t1, x1, x2, t2, ht1H, hx1H, hx2H, ht2H,
          hx1_neq.1.symm, hx2_neq.1.symm, h21.symm, hx12, hx1_neq.2.1, hx2_neq.2.1,
          h1x1, hx1z', h2x2.symm, ha12.symm⟩
      · rw [hz'] at hx1z'
        exact hnoC4 ⟨t1, x1, x3, t3, ht1H, hx1H, hx3H, ht3H,
          hx1_neq.1.symm, hx3_neq.1.symm, h31.symm, hx13, hx1_neq.2.2, hx3_neq.2.2,
          h1x1, hx1z', h3x3.symm, ha13.symm⟩
    -- Hence |S| ≥ 4!
    have hST : S ∪ T = H := by
      ext u
      simp only [S, T, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu; have := hu2 u hu; by_cases h3 : 3 ≤ (H ∩ G.neighborFinset u).card
        · exact Or.inr ⟨hu, h3⟩
        · exact Or.inl ⟨hu, by omega⟩
    have hS4 : 4 ≤ S.card := by
      have := Finset.card_union_le S T
      rw [hST, hH6] at this; omega
    -- Every u ∈ S is adjacent to BOTH a and y!
    have hS_adj_ay : ∀ u ∈ S, G.Adj u a ∧ G.Adj u y := by
      intro u hu
      have huH := (Finset.mem_filter.mp hu).1
      have hdu2 := (Finset.mem_filter.mp hu).2
      have hua : u ≠ a := fun h => ha_notH (h ▸ huH)
      have hdu5 := hdeg u hua
      -- N(u) ⊆ (H ∩ N(u)) ∪ {w} ∪ (if Adj u a then {a} else ∅) ∪ (if Adj u y then {y} else ∅)
      have hsub : G.neighborFinset u ⊆ (H ∩ G.neighborFinset u) ∪ {w} ∪
          (if G.Adj u a then {a} else ∅) ∪ (if G.Adj u y then {y} else ∅) := by
        intro z hz
        by_cases hzH : z ∈ H
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hzH, hz⟩)))
        · by_cases hzw : z = w
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_singleton.mpr hzw)))
          · have hzOut : z ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzw, hzH]⟩
            rw [hOut_eq, Finset.mem_insert, Finset.mem_singleton] at hzOut
            rcases hzOut with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [(G.mem_neighborFinset _ _).mp hz]))
            · exact Finset.mem_union_right _ (by simp [(G.mem_neighborFinset _ _).mp hz])
      have hle := Finset.card_le_card hsub
      have hc1 := Finset.card_union_le ((H ∩ G.neighborFinset u) ∪ {w} ∪ (if G.Adj u a then {a} else ∅))
        (if G.Adj u y then {y} else ∅)
      have hc2 := Finset.card_union_le ((H ∩ G.neighborFinset u) ∪ {w}) (if G.Adj u a then {a} else ∅)
      have hc3 := Finset.card_union_le (H ∩ G.neighborFinset u) {w}
      simp only [Finset.card_singleton] at hc3
      have hca : (if G.Adj u a then ({a} : Finset V) else ∅).card = if G.Adj u a then 1 else 0 := by
        by_cases h : G.Adj u a <;> simp [h]
      have hcy : (if G.Adj u y then ({y} : Finset V) else ∅).card = if G.Adj u y then 1 else 0 := by
        by_cases h : G.Adj u y <;> simp [h]
      rw [hca] at hc2
      rw [hcy] at hc1
      have htot : (G.neighborFinset u).card ≤ (H ∩ G.neighborFinset u).card + 1 +
          (if G.Adj u a then 1 else 0) + (if G.Adj u y then 1 else 0) := by omega
      by_cases h1 : G.Adj u a
      · by_cases h2 : G.Adj u y
        · exact ⟨h1, h2⟩
        · rw [if_pos h1, if_neg h2] at htot; omega
      · by_cases h2 : G.Adj u y
        · rw [if_neg h1, if_pos h2] at htot; omega
        · rw [if_neg h1, if_neg h2] at htot; omega
    -- Check if S has an edge!
    by_cases hS_edge : ∃ b0 ∈ S, ∃ b1 ∈ S, G.Adj b0 b1
    · rcases hS_edge with ⟨b0, hb0, b1, hb1, hb01_adj⟩
      have hb01 : b0 ≠ b1 := G.ne_of_adj hb01_adj
      obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb01.symm, hb1⟩),
          Finset.card_erase_of_mem hb0]; omega : 0 < ((S.erase b0).erase b1).card)
      have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
      have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).1
      have hb2S : b2 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2)
      have hdisj : ∀ p ∈ ({y, a, w} : Finset V), ∀ q ∈ ({b0, b1, b2} : Finset V), p ≠ q := by
        intro p hp q hq heq; subst heq
        have hqH : p ∈ H := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact (Finset.mem_filter.mp hb0).1
          · exact (Finset.mem_filter.mp hb1).1
          · exact (Finset.mem_filter.mp hb2S).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact hy_notH hqH
        · exact ha_notH hqH
        · exact hw_notH hqH
      exact hnoK33 ⟨y, a, w, b0, b1, b2,
        nodup6 hya hwy.symm hwa.symm hb01 hb20.symm hb21.symm hdisj,
        (hS_adj_ay b0 hb0).2.symm, (hS_adj_ay b1 hb1).2.symm, (hS_adj_ay b2 hb2S).2.symm,
        (hS_adj_ay b0 hb0).1.symm, (hS_adj_ay b1 hb1).1.symm, (hS_adj_ay b2 hb2S).1.symm,
        (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hb0).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hb1).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hb2S).1,
        hya_adj, hb01_adj⟩
    · -- S is an independent set! Every u ∈ S has both H-neighbors in H \ S (size ≤ 2) => C4 in H!
      push Not at hS_edge
      have hHS_le2 : (H \ S).card ≤ 2 := by
        rw [Finset.card_sdiff_of_subset (show S ⊆ H from Finset.filter_subset _ H), hH6]; omega
      obtain ⟨u1, hu1, u2, hu2S, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hsub1 : H ∩ G.neighborFinset u1 ⊆ H \ S := by
        intro z hz
        obtain ⟨hzH, huz⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_sdiff.mpr ⟨hzH, fun hzS => hS_edge u1 hu1 z hzS ((G.mem_neighborFinset _ _).mp huz)⟩
      have hsub2 : H ∩ G.neighborFinset u2 ⊆ H \ S := by
        intro z hz
        obtain ⟨hzH, huz⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_sdiff.mpr ⟨hzH, fun hzS => hS_edge u2 hu2S z hzS ((G.mem_neighborFinset _ _).mp huz)⟩
      have hd1 : (H ∩ G.neighborFinset u1).card = 2 := (Finset.mem_filter.mp hu1).2
      have hd2 : (H ∩ G.neighborFinset u2).card = 2 := (Finset.mem_filter.mp hu2S).2
      have heq1 : H ∩ G.neighborFinset u1 = H \ S :=
        Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have heq2 : H ∩ G.neighborFinset u2 = H \ S :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by rw [← heq1, hd1]; omega : 1 < (H \ S).card)
      have hz1_1 := Finset.mem_inter.mp (heq1.symm ▸ hz1)
      have hz2_1 := Finset.mem_inter.mp (heq1.symm ▸ hz2)
      have hz1_2 := Finset.mem_inter.mp (heq2.symm ▸ hz1)
      have hz2_2 := Finset.mem_inter.mp (heq2.symm ▸ hz2)
      exact hnoC4 (hasC4_of_two_common (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2S).1
        hz1_1.1 hz2_1.1 hu12 hz12
        ((G.mem_neighborFinset _ _).mp hz1_1.2) ((G.mem_neighborFinset _ _).mp hz1_2.2).symm
        ((G.mem_neighborFinset _ _).mp hz2_2.2) ((G.mem_neighborFinset _ _).mp hz2_1.2).symm)
  · -- Subcase y ≁ a: G.neighborFinset y ⊆ U, so |U| ≥ 5!
    have hNy_subU : G.neighborFinset y ⊆ U := by
      intro z hz
      rcases Finset.mem_union.mp (hNy_sub hz) with hzU | hza
      · exact hzU
      · rw [Finset.mem_singleton.mp hza] at hz
        exact (hya_adj ((G.mem_neighborFinset _ _).mp hz)).elim
    have hU5 : 5 ≤ U.card := (hdeg y hya).trans (Finset.card_le_card hNy_subU)
    have hU6 : U.card ≤ 6 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hH6)
    by_cases hU6' : U.card = 6
    · have hUH : U = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      have := hu2 u hu
      have := hU_max1 u (hUH.symm ▸ hu)
      rw [hUH] at this; omega
    · have hU5' : U.card = 5 := by omega
      have hHU1 : (H \ U).card = 1 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hH6, hU5']
      have hall1 : ∀ u ∈ U, (U ∩ G.neighborFinset u).card = 1 := by
        intro u huU
        have huH : u ∈ H := (Finset.mem_inter.mp huU).1
        have hsub : H ∩ G.neighborFinset u ⊆ (U ∩ G.neighborFinset u) ∪ (H \ U) := by
          intro z hz
          by_cases hzU : z ∈ U
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzU, (Finset.mem_inter.mp hz).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, hzU⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (U ∩ G.neighborFinset u) (H \ U)
        have h3 := hu2 u huH
        have h4 := hU_max1 u huU
        omega
      have hev := even_sum_deg_induced G U
      have hsum5 : ∑ u ∈ U, (U ∩ G.neighborFinset u).card = 5 := by
        rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, hU5']
      rw [hsum5] at hev
      rcases hev with ⟨r, hr⟩; omega

/- ========================================================================== -/
/- Section 5: Bridge multigraph -> simple graph, le8, eq9, K_{5,5}, eq10       -/
/- ========================================================================== -/

private def SimpleOfMulti {V E : Type*} (tail head : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma simpleOfMulti_adj {V E : Type*} {tail head : E → V} {u v : V} :
    (SimpleOfMulti tail head).Adj u v ↔
      u ≠ v ∧ ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := Iff.rfl

private def HasParallel {V E : Type*} (tail head : E → V) : Prop :=
  ∃ e1 e2 : E, e1 ≠ e2 ∧
    ((tail e1 = tail e2 ∧ head e1 = head e2) ∨ (tail e1 = head e2 ∧ head e1 = tail e2))

private lemma deg_eq_cutSize_of_simple {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloopless : ∀ e, tail e ≠ head e) (hnopar : ¬ HasParallel tail head)
    (v : V) :
    ((SimpleOfMulti tail head).neighborFinset v).card = cutSize tail head {v} := by
  unfold cutSize cutEdges
  refine Finset.card_bij
    (fun w hw => Classical.choose (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hw)).2) ?_ ?_ ?_
  · intro w hw
    have hspec := Classical.choose_spec (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hw)).2
    have hne : v ≠ w := (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hw)).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hspec with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact Or.inl ⟨ht, by rw [hh]; exact hne.symm⟩
    · exact Or.inr ⟨hh, by rw [ht]; exact hne.symm⟩
  · intro w1 hw1 w2 hw2 heq
    have hs1 := Classical.choose_spec (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hw1)).2
    have hs2 := Classical.choose_spec (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hw2)).2
    rw [heq] at hs1
    rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact hh1.symm.trans hh2
    · exact (hloopless _ (ht1.trans hh2.symm)).elim
    · exact (hloopless _ (ht2.trans hh1.symm)).elim
    · exact ht1.symm.trans ht2
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he
    rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hadj : (SimpleOfMulti tail head).Adj v (head e) :=
        simpleOfMulti_adj.mpr ⟨Ne.symm hh, e, Or.inl ⟨ht, rfl⟩⟩
      refine ⟨head e, ((SimpleOfMulti tail head).mem_neighborFinset _ _).mpr hadj, ?_⟩
      have hspec := Classical.choose_spec (simpleOfMulti_adj.mp hadj).2
      by_contra hne
      apply hnopar
      refine ⟨Classical.choose (simpleOfMulti_adj.mp hadj).2, e, hne, ?_⟩
      rcases hspec with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
      · exact Or.inl ⟨ht'.trans ht.symm, hh'⟩
      · exact Or.inr ⟨ht', hh'.trans ht.symm⟩
    · have hadj : (SimpleOfMulti tail head).Adj v (tail e) :=
        simpleOfMulti_adj.mpr ⟨Ne.symm ht, e, Or.inr ⟨rfl, hh⟩⟩
      refine ⟨tail e, ((SimpleOfMulti tail head).mem_neighborFinset _ _).mpr hadj, ?_⟩
      have hspec := Classical.choose_spec (simpleOfMulti_adj.mp hadj).2
      by_contra hne
      apply hnopar
      refine ⟨Classical.choose (simpleOfMulti_adj.mp hadj).2, e, hne, ?_⟩
      rcases hspec with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
      · exact Or.inr ⟨ht'.trans hh.symm, hh'⟩
      · exact Or.inl ⟨ht', hh'.trans hh.symm⟩

private lemma pickEdge_inj {V E : Type*} {tail head : E → V} {n₀ m₀ : ℕ}
    {t₀ h₀ : Fin m₀ → Fin n₀}
    (_htne : ∀ j : Fin m₀, t₀ j ≠ h₀ j)
    (hmod_simple : ∀ j1 j2 : Fin m₀, j1 ≠ j2 →
      ¬((t₀ j1 = t₀ j2 ∧ h₀ j1 = h₀ j2) ∨ (t₀ j1 = h₀ j2 ∧ h₀ j1 = t₀ j2)))
    (φ : Fin n₀ → V) (hφ : Function.Injective φ)
    (hadj : ∀ j : Fin m₀, (SimpleOfMulti tail head).Adj (φ (t₀ j)) (φ (h₀ j))) :
    ∃ ψ : Fin m₀ → E, Function.Injective ψ ∧
      ∀ j : Fin m₀,
        (tail (ψ j) = φ (t₀ j) ∧ head (ψ j) = φ (h₀ j)) ∨
        (tail (ψ j) = φ (h₀ j) ∧ head (ψ j) = φ (t₀ j)) := by
  let ψ : Fin m₀ → E := fun j => Classical.choose (simpleOfMulti_adj.mp (hadj j)).2
  have hspec : ∀ j, (tail (ψ j) = φ (t₀ j) ∧ head (ψ j) = φ (h₀ j)) ∨
      (tail (ψ j) = φ (h₀ j) ∧ head (ψ j) = φ (t₀ j)) :=
    fun j => Classical.choose_spec (simpleOfMulti_adj.mp (hadj j)).2
  refine ⟨ψ, ?_, hspec⟩
  intro j1 j2 heq
  by_contra hne
  have hs1 := hspec j1
  have hs2 := hspec j2
  rw [heq] at hs1
  rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
  · exact hmod_simple j1 j2 hne (Or.inl ⟨hφ (ht1.symm.trans ht2), hφ (hh1.symm.trans hh2)⟩)
  · exact hmod_simple j1 j2 hne (Or.inr ⟨hφ (ht1.symm.trans ht2), hφ (hh1.symm.trans hh2)⟩)
  · exact hmod_simple j1 j2 hne (Or.inr ⟨hφ (hh1.symm.trans hh2), hφ (ht1.symm.trans ht2)⟩)
  · exact hmod_simple j1 j2 hne (Or.inl ⟨hφ (hh1.symm.trans hh2), hφ (ht1.symm.trans ht2)⟩)

private lemma w4_embed_of_hasW4 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (h : HasW4 (SimpleOfMulti tail head)) :
    ∃ (X : Finset V) (EH : Finset E), X.card = 5 ∧ IsZ3ConnSub tail head X EH := by
  rcases h with ⟨w, a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda⟩
  have hwa : w ≠ a := (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp ha)).1
  have hwb : w ≠ b := (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hb)).1
  have hwc : w ≠ c := (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hc)).1
  have hwd : w ≠ d := (simpleOfMulti_adj.mp (((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hd)).1
  let φ : Fin 5 → V := ![w, a, b, c, d]
  have hφ : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [φ] at hij ⊢
    all_goals first | exact (hwa hij).elim | exact (hwb hij).elim | exact (hwc hij).elim |
      exact (hwd hij).elim | exact (hwa hij.symm).elim | exact (hwb hij.symm).elim |
      exact (hwc hij.symm).elim | exact (hwd hij.symm).elim | exact (hab hij).elim |
      exact (hac hij).elim | exact (had hij).elim | exact (hbc hij).elim | exact (hbd hij).elim |
      exact (hcd hij).elim | exact (hab hij.symm).elim | exact (hac hij.symm).elim |
      exact (had hij.symm).elim | exact (hbc hij.symm).elim | exact (hbd hij.symm).elim |
      exact (hcd hij.symm).elim
  have hadj : ∀ j : Fin 8, (SimpleOfMulti tail head).Adj (φ (w4Tail j)) (φ (w4Head j)) := by
    intro j
    fin_cases j
    · exact ((SimpleOfMulti tail head).mem_neighborFinset _ _).mp ha
    · exact ((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hb
    · exact ((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hc
    · exact ((SimpleOfMulti tail head).mem_neighborFinset _ _).mp hd
    · exact eab
    · exact ebc
    · exact ecd
    · exact eda
  have htne : ∀ j : Fin 8, w4Tail j ≠ w4Head j := by decide
  have hsimp : ∀ j1 j2 : Fin 8, j1 ≠ j2 →
      ¬((w4Tail j1 = w4Tail j2 ∧ w4Head j1 = w4Head j2) ∨
        (w4Tail j1 = w4Head j2 ∧ w4Head j1 = w4Tail j2)) := by decide
  obtain ⟨ψ, hψ, hspec⟩ := pickEdge_inj htne hsimp φ hφ hadj
  refine ⟨Finset.univ.image φ, Finset.univ.image ψ, ?_,
    z3conn_of_embed w4_z3conn φ hφ ψ hψ hspec⟩
  rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]

private lemma k33_embed_of_hasK33 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (h : HasK33E2 (SimpleOfMulti tail head)) :
    ∃ (X : Finset V) (EH : Finset E), X.card = 6 ∧ IsZ3ConnSub tail head X EH := by
  rcases h with ⟨a0, a1, a2, b0, b1, b2, hnd, e00, e01, e02, e10, e11, e12, e20, e21, e22, ea, eb⟩
  let φ : Fin 6 → V := ![a0, a1, a2, b0, b1, b2]
  have hφ : Function.Injective φ := by
    have hL : List.ofFn φ = [a0, a1, a2, b0, b1, b2] := rfl
    intro i j hij
    have hnd' : (List.ofFn φ).Nodup := hL ▸ hnd
    have hget : (List.ofFn φ)[i.val]'(by simp) = (List.ofFn φ)[j.val]'(by simp) := by
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact hij
    have hval : (⟨i.val, by simp⟩ : Fin (List.ofFn φ).length) = ⟨j.val, by simp⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd') hget
    exact Fin.ext (Fin.mk.inj hval)
  have hadj : ∀ j : Fin 11, (SimpleOfMulti tail head).Adj (φ (k33Tail j)) (φ (k33Head j)) := by
    intro j
    fin_cases j
    · exact e00
    · exact e01
    · exact e02
    · exact e10
    · exact e11
    · exact e12
    · exact e20
    · exact e21
    · exact e22
    · exact ea
    · exact eb
  have htne : ∀ j : Fin 11, k33Tail j ≠ k33Head j := by decide
  have hsimp : ∀ j1 j2 : Fin 11, j1 ≠ j2 →
      ¬((k33Tail j1 = k33Tail j2 ∧ k33Head j1 = k33Head j2) ∨
        (k33Tail j1 = k33Head j2 ∧ k33Head j1 = k33Tail j2)) := by decide
  obtain ⟨ψ, hψ, hspec⟩ := pickEdge_inj htne hsimp φ hφ hadj
  refine ⟨Finset.univ.image φ, Finset.univ.image ψ, ?_,
    z3conn_of_embed k33_z3conn φ hφ ψ hψ hspec⟩
  rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]

private lemma c2_embed_of_parallel {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloopless : ∀ e, tail e ≠ head e) (hpar : HasParallel tail head) :
    ∃ (X : Finset V) (EH : Finset E), X.card = 2 ∧ IsZ3ConnSub tail head X EH := by
  rcases hpar with ⟨e1, e2, hne, h12⟩
  let u := tail e1
  let v := head e1
  have huv : u ≠ v := hloopless e1
  let φ : Fin 2 → V := ![u, v]
  let ψ : Fin 2 → E := ![e1, e2]
  have hφ : Function.Injective φ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [φ] at hij ⊢
    · exact (huv hij).elim
    · exact (huv hij.symm).elim
  have hψ : Function.Injective ψ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [ψ] at hij ⊢
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
  have hspec : ∀ j : Fin 2,
      (tail (ψ j) = φ (c2Tail j) ∧ head (ψ j) = φ (c2Head j)) ∨
      (tail (ψ j) = φ (c2Head j) ∧ head (ψ j) = φ (c2Tail j)) := by
    intro j; fin_cases j
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases h12 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨ht.symm, hh.symm⟩
      · exact Or.inr ⟨hh.symm, ht.symm⟩
  refine ⟨Finset.univ.image φ, Finset.univ.image ψ, ?_,
    z3conn_of_embed c2_z3conn φ hφ ψ hψ hspec⟩
  rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]

private lemma has_z3flow_le8 :
    ∀ n : ℕ, n ≤ 8 →
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
        (tail head : E → V) (a : V),
        Fintype.card V = n → GoodCut tail head a → HasZ3Flow tail head := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn8 V E _ _ _ tail head a hcard hgc
    -- First delete all loops
    apply deleteLoops_z3flow
    let E1 := {e : E // tail e ≠ head e}
    let t1 : E1 → V := fun e => tail e.1
    let h1 : E1 → V := fun e => head e.1
    have hloopless : ∀ e : E1, t1 e ≠ h1 e := fun e => e.2
    have hgc1 : GoodCut t1 h1 a := by
      refine ⟨fun S hne hnu hna hnac => ?_, fun h2 => ?_⟩
      · rw [deleteLoops_cutSize]; exact hgc.1 S hne hnu hna hnac
      · rw [deleteLoops_cutSize]; exact hgc.2 h2
    -- Base case: n <= 1 -> no non-loop edges!
    by_cases hn1 : n ≤ 1
    · refine ⟨fun _ => 1, fun _ => one_ne_zero, fun v => ?_⟩
      have hempty : IsEmpty E1 := ⟨fun e => by
        have : t1 e = h1 e := by
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact hsub.elim _ _
        exact hloopless e this⟩
      unfold netFlow
      simp
    -- If parallel edges exist -> contract C_2!
    by_cases hpar : HasParallel t1 h1
    · obtain ⟨X, EH, hX2, hconn⟩ := c2_embed_of_parallel hloopless hpar
      apply contract_z3conn_lift hconn
      obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
      have hcard' : Fintype.card (contractV X) = n - 1 := by
        have := card_contractV X (Finset.card_pos.mp (by omega))
        omega
      exact ih (n - 1) (by omega) (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
    -- Base case: n = 2 -> since cutSize {a} ≥ 2 and no loops, MUST have parallel edges!
    by_cases hn2 : n = 2
    · exfalso
      have hc2 : 2 ≤ cutSize t1 h1 {a} := hgc1.2 (by omega)
      obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp
        (by dsimp only [cutSize] at hc2; omega : 1 < (cutEdges t1 h1 {a}).card)
      -- Since |V| = 2, there is a unique b ≠ a; both e1, e2 connect a and b!
      have hex_b : ∀ x : V, x ≠ a → ∀ y : V, y ≠ a → x = y := by
        intro x hx y hy
        by_contra hxy
        have hsub : ({a, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hx.symm, hy.symm]),
          Finset.card_pair hxy, Finset.card_univ, hcard, hn2] at h3
        omega
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he1 he2
      apply hpar
      refine ⟨e1, e2, hne, ?_⟩
      rcases he1 with ⟨ht1, hh1⟩ | ⟨hh1, ht1⟩ <;> rcases he2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
      · exact Or.inl ⟨ht1.trans ht2.symm, hex_b _ hh1 _ hh2⟩
      · exact Or.inr ⟨ht1.trans hh2.symm, hex_b _ hh1 _ ht2⟩
      · exact Or.inr ⟨hex_b _ ht1 _ hh2, hh1.trans ht2.symm⟩
      · exact Or.inl ⟨hex_b _ ht1 _ ht2, hh1.trans hh2.symm⟩
    -- Now 3 ≤ n ≤ 8 and loopless and no parallel edges!
    -- Check W_4
    by_cases hw4 : HasW4 (SimpleOfMulti t1 h1)
    · obtain ⟨X, EH, hX5, hconn⟩ := w4_embed_of_hasW4 hw4
      apply contract_z3conn_lift hconn
      obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
      have hcard' : Fintype.card (contractV X) = n - 4 := by
        have := card_contractV X (Finset.card_pos.mp (by omega))
        omega
      exact ih (n - 4) (by omega) (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
    -- Check K_{3,3}+2e
    by_cases hk33 : HasK33E2 (SimpleOfMulti t1 h1)
    · obtain ⟨X, EH, hX6, hconn⟩ := k33_embed_of_hasK33 hk33
      apply contract_z3conn_lift hconn
      obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
      have hcard' : Fintype.card (contractV X) = n - 5 := by
        have := card_contractV X (Finset.card_pos.mp (by omega))
        omega
      exact ih (n - 5) (by omega) (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
    -- Otherwise impossible by no_simple_le8!
    exfalso
    refine no_simple_le8 (SimpleOfMulti t1 h1) a (by omega) (by omega) ?_ hw4 hk33
    intro v hva
    rw [deg_eq_cutSize_of_simple hloopless hpar v]
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    have hna : ({v} : Finset V) ≠ {a} := by
      intro heq; exact hva (Finset.mem_singleton.mp (heq ▸ Finset.mem_singleton_self v))
    have hnac : ({v} : Finset V) ≠ {a}ᶜ := by
      intro heq; have := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_compl, Finset.card_singleton] at this; omega
    exact hgc1.1 {v} (Finset.singleton_nonempty v) hnu hna hnac

private lemma has_z3flow_eq9 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (a w : V)
    (hcard : Fintype.card V = 9) (hgc : GoodCut tail head a)
    (hwa : w ≠ a) (hnwa : ∀ e : E, ¬((tail e = w ∧ head e = a) ∨ (tail e = a ∧ head e = w)))
    (hdw6 : 6 ≤ cutSize tail head {w}) :
    HasZ3Flow tail head := by
  apply deleteLoops_z3flow
  let E1 := {e : E // tail e ≠ head e}
  let t1 : E1 → V := fun e => tail e.1
  let h1 : E1 → V := fun e => head e.1
  have hloopless : ∀ e : E1, t1 e ≠ h1 e := fun e => e.2
  have hgc1 : GoodCut t1 h1 a := by
    refine ⟨fun S hne hnu hna hnac => ?_, fun h2 => ?_⟩
    · rw [deleteLoops_cutSize]; exact hgc.1 S hne hnu hna hnac
    · rw [deleteLoops_cutSize]; exact hgc.2 h2
  by_cases hpar : HasParallel t1 h1
  · obtain ⟨X, EH, hX2, hconn⟩ := c2_embed_of_parallel hloopless hpar
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 8 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 8 le_rfl (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  by_cases hw4 : HasW4 (SimpleOfMulti t1 h1)
  · obtain ⟨X, EH, hX5, hconn⟩ := w4_embed_of_hasW4 hw4
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 5 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 5 (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  by_cases hk33 : HasK33E2 (SimpleOfMulti t1 h1)
  · obtain ⟨X, EH, hX6, hconn⟩ := k33_embed_of_hasK33 hk33
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 4 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 4 (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  exfalso
  refine no_simple_eq9 (SimpleOfMulti t1 h1) a w hcard hwa ?_ ?_ ?_ hw4 hk33
  · intro hadj; rcases (simpleOfMulti_adj.mp hadj).2 with ⟨e, he⟩; exact hnwa e.1 he
  · rw [deg_eq_cutSize_of_simple hloopless hpar w, deleteLoops_cutSize]; exact hdw6
  · intro v hva
    rw [deg_eq_cutSize_of_simple hloopless hpar v]
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    have hna : ({v} : Finset V) ≠ {a} := fun heq =>
      hva (Finset.mem_singleton.mp (heq ▸ Finset.mem_singleton_self v))
    have hnac : ({v} : Finset V) ≠ {a}ᶜ := by
      intro heq; have := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_compl, Finset.card_singleton] at this; omega
    exact hgc1.1 {v} (Finset.singleton_nonempty v) hnu hna hnac

private lemma has_z3flow_eq9_5ec {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard : Fintype.card V = 9)
    (hcut5 : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize tail head S) :
    HasZ3Flow tail head := by
  apply deleteLoops_z3flow
  let E1 := {e : E // tail e ≠ head e}
  let t1 : E1 → V := fun e => tail e.1
  let h1 : E1 → V := fun e => head e.1
  have hloopless : ∀ e : E1, t1 e ≠ h1 e := fun e => e.2
  have hcut5' : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize t1 h1 S := by
    intro S hne hnu; rw [deleteLoops_cutSize]; exact hcut5 S hne hnu
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hgc1 : GoodCut t1 h1 v0 := by
    refine ⟨fun S hne hnu _ _ => hcut5' S hne hnu, fun _ => ?_⟩
    have hnu : ({v0} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    have := hcut5' {v0} (Finset.singleton_nonempty v0) hnu; omega
  by_cases hpar : HasParallel t1 h1
  · obtain ⟨X, EH, hX2, hconn⟩ := c2_embed_of_parallel hloopless hpar
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 8 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 8 le_rfl (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  by_cases hw4 : HasW4 (SimpleOfMulti t1 h1)
  · obtain ⟨X, EH, hX5, hconn⟩ := w4_embed_of_hasW4 hw4
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 5 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 5 (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  by_cases hk33 : HasK33E2 (SimpleOfMulti t1 h1)
  · obtain ⟨X, EH, hX6, hconn⟩ := k33_embed_of_hasK33 hk33
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 4 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 4 (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  -- Simple graph on 9 vertices with all deg ≥ 5: parity forces ∃ w, deg(w) ≥ 6!
  -- And since deg(w) ≤ 8: if deg(w) = 8, cherry bound on 8 vertices gives 8*12=96 > 56;
  -- if deg(w) ≤ 7, pick a non-neighbor a of w (exists since 1 + deg(w) ≤ 8 < 9) and apply no_simple_eq9!
  exfalso
  let G := SimpleOfMulti t1 h1
  have hdeg5 : ∀ v : V, 5 ≤ (G.neighborFinset v).card := by
    intro v
    rw [deg_eq_cutSize_of_simple hloopless hpar v]
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    exact hcut5' {v} (Finset.singleton_nonempty v) hnu
  have hex6 : ∃ w : V, 6 ≤ (G.neighborFinset w).card := by
    by_contra hno6
    push Not at hno6
    have hall5 : ∀ v : V, (G.neighborFinset v).card = 5 := fun v => by
      have := hdeg5 v; have := hno6 v; omega
    have hev := even_sum_deg_induced G Finset.univ
    have hsum45 : ∑ v : V, (Finset.univ ∩ G.neighborFinset v).card = 45 := by
      simp only [Finset.univ_inter]
      rw [Finset.sum_congr rfl (fun v _ => hall5 v), Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]
    rw [hsum45] at hev
    rcases hev with ⟨r, hr⟩; omega
  obtain ⟨w, hdw6⟩ := hex6
  by_cases hdw8 : (G.neighborFinset w).card = 8
  · let H := G.neighborFinset w
    have hnoC4 : ¬ HasC4 G H := fun hc => hw4 ⟨w, hc⟩
    have hcher := cherry_bound hnoC4
    have hsum_ge : 96 ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
      calc 96 = H.card * 12 := by rw [hdw8]
        _ = ∑ _u ∈ H, 12 := by simp
        _ ≤ ∑ u ∈ H, (H ∩ G.neighborFinset u).card * ((H ∩ G.neighborFinset u).card - 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hdu := deg_in_H_lower G w u ((G.mem_neighborFinset _ _).mp hu)
            have hd5 := hdeg5 u
            dsimp only [H] at hdw8 ⊢
            have h4 : 4 ≤ (G.neighborFinset w ∩ G.neighborFinset u).card := by omega
            have : 4 * (4 - 1) ≤ (G.neighborFinset w ∩ G.neighborFinset u).card * ((G.neighborFinset w ∩ G.neighborFinset u).card - 1) :=
              Nat.mul_le_mul h4 (Nat.sub_le_sub_right h4 1)
            omega
    rw [show H.card = 8 from hdw8] at hcher
    omega
  · have hdw_le7 : (G.neighborFinset w).card ≤ 7 := by
      have hsub : G.neighborFinset w ⊆ Finset.univ.erase w := fun x hx =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, Finset.mem_univ x⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard] at this
      omega
    have hOutpos : 0 < (Finset.univ \ insert w (G.neighborFinset w)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self w), hcard]
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hOutpos
    have hanot := (Finset.mem_sdiff.mp ha).2
    have hwa : w ≠ a := fun h => hanot (h ▸ Finset.mem_insert_self w _)
    have hnwa : ¬ G.Adj w a := fun hadj => hanot (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj))
    exact no_simple_eq9 G a w hcard hwa hnwa hdw6 (fun v _ => hdeg5 v) hw4 hk33

-- K_{5,5} explicit ZMod 3 flow when simple, |V| = 10, delta >= 5, triangle-free!
private lemma k55_has_z3flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard : Fintype.card V = 10)
    (hloopless : ∀ e, tail e ≠ head e) (hnopar : ¬ HasParallel tail head)
    (hdeg5 : ∀ v : V, 5 ≤ ((SimpleOfMulti tail head).neighborFinset v).card)
    (htrifree : ∀ u v w : V, (SimpleOfMulti tail head).Adj u v →
      (SimpleOfMulti tail head).Adj v w → ¬ (SimpleOfMulti tail head).Adj u w) :
    HasZ3Flow tail head := by
  let G := SimpleOfMulti tail head
  obtain ⟨u0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by have := hdeg5 u0; dsimp only [G]; omega : 0 < (G.neighborFinset u0).card)
  have hu0v0 : G.Adj u0 v0 := (G.mem_neighborFinset _ _).mp hv0
  let A := G.neighborFinset v0
  let B := G.neighborFinset u0
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact htrifree u0 v0 x hu0v0 ((G.mem_neighborFinset _ _).mp hxA) ((G.mem_neighborFinset _ _).mp hxB)
  have hA5 : A.card = 5 ∧ B.card = 5 ∧ A ∪ B = Finset.univ := by
    have hle := Finset.card_le_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hcard] at hle
    have ha5 : 5 ≤ A.card := hdeg5 v0
    have hb5 : 5 ≤ B.card := hdeg5 u0
    have hAeq : A.card = 5 := by omega
    have hBeq : B.card = 5 := by omega
    have hUeq : A ∪ B = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hcard, hAeq, hBeq])
    exact ⟨hAeq, hBeq, hUeq⟩
  -- A and B are independent sets, and every a ∈ A is adjacent to every b ∈ B!
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hadj =>
    htrifree x v0 y ((G.mem_neighborFinset _ _).mp hx).symm ((G.mem_neighborFinset _ _).mp hy) hadj
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hadj =>
    htrifree x u0 y ((G.mem_neighborFinset _ _).mp hx).symm ((G.mem_neighborFinset _ _).mp hy) hadj
  have hAB_all : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hxA y hyB
    have hsub : G.neighborFinset x ⊆ B := by
      intro z hz
      have hU : z ∈ A ∪ B := hA5.2.2 ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hU with hzA | hzB
      · exact (hA_ind x hxA z hzA ((G.mem_neighborFinset _ _).mp hz)).elim
      · exact hzB
    have heq : G.neighborFinset x = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hA5.2.1]; exact hdeg5 x)
    exact (G.mem_neighborFinset _ _).mp (heq.symm ▸ hyB)
  -- Pick bijections eA : A ≃ Fin 5 and eB : B ≃ Fin 5
  have heA_card : Fintype.card A = Fintype.card (Fin 5) := by rw [Fintype.card_coe, hA5.1, Fintype.card_fin]
  have heB_card : Fintype.card B = Fintype.card (Fin 5) := by rw [Fintype.card_coe, hA5.2.1, Fintype.card_fin]
  obtain ⟨eA⟩ := Fintype.truncEquivOfCardEq heA_card
  obtain ⟨eB⟩ := Fintype.truncEquivOfCardEq heB_card
  -- Every edge connects A and B!
  have hedge_AB : ∀ e : E, (tail e ∈ A ∧ head e ∈ B) ∨ (tail e ∈ B ∧ head e ∈ A) := by
    intro e
    have hadj : G.Adj (tail e) (head e) := simpleOfMulti_adj.mpr ⟨hloopless e, e, Or.inl ⟨rfl, rfl⟩⟩
    have htU : tail e ∈ A ∪ B := hA5.2.2 ▸ Finset.mem_univ (tail e)
    have hhU : head e ∈ A ∪ B := hA5.2.2 ▸ Finset.mem_univ (head e)
    rcases Finset.mem_union.mp htU with htA | htB <;> rcases Finset.mem_union.mp hhU with hhA | hhB
    · exact (hA_ind _ htA _ hhA hadj).elim
    · exact Or.inl ⟨htA, hhB⟩
    · exact Or.inr ⟨htB, hhA⟩
    · exact (hB_ind _ htB _ hhB hadj).elim
  -- Define flow g : E → ZMod 3: for edge between a ∈ A and b ∈ B, orient A -> B with value (-1 if eA a = eB b else 1)
  let valAB : A → B → ZMod 3 := fun x y => if eA x = eB y then -1 else 1
  let g : E → ZMod 3 := fun e =>
    if h1 : tail e ∈ A ∧ head e ∈ B then valAB ⟨tail e, h1.1⟩ ⟨head e, h1.2⟩
    else if h2 : tail e ∈ B ∧ head e ∈ A then -valAB ⟨head e, h2.2⟩ ⟨tail e, h2.1⟩
    else 1
  refine ⟨g, ?_, ?_⟩
  · intro e
    rcases hedge_AB e with h1 | h2
    · simp only [g, dif_pos h1, valAB]; split_ifs <;> decide
    · have hn1 : ¬(tail e ∈ A ∧ head e ∈ B) := fun h1 => Finset.disjoint_left.mp hdisj h1.1 h2.1
      simp only [g, dif_neg hn1, dif_pos h2, valAB]; split_ifs <;> decide
  · -- Check balance at every v!
    -- For any pair (x ∈ A, y ∈ B), there is a UNIQUE edge connecting x and y!
    have huniq_e : ∀ (x : A) (y : B), ∃! e : E,
        (tail e = x.1 ∧ head e = y.1) ∨ (tail e = y.1 ∧ head e = x.1) := by
      intro x y
      obtain ⟨e, he⟩ := (simpleOfMulti_adj.mp (hAB_all x.1 x.2 y.1 y.2)).2
      refine ⟨e, he, fun e' he' => ?_⟩
      by_contra hne
      apply hnopar
      refine ⟨e', e, hne, ?_⟩
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he' with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
      · exact Or.inl ⟨ht'.trans ht.symm, hh'.trans hh.symm⟩
      · exact Or.inr ⟨ht'.trans hh.symm, hh'.trans ht.symm⟩
      · exact Or.inr ⟨ht'.trans hh.symm, hh'.trans ht.symm⟩
      · exact Or.inl ⟨ht'.trans ht.symm, hh'.trans hh.symm⟩
    have hsum_val : ∀ k : Fin 5, ∑ j : Fin 5, (if k = j then (-1 : ZMod 3) else 1) = 0 := by
      decide
    intro v
    have hvU : v ∈ A ∪ B := hA5.2.2 ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hvU with hvA | hvB
    · -- v ∈ A: netFlow g v = - ∑ y : B, valAB ⟨v, hvA⟩ y = 0
      have hterm : ∀ e : E,
          (if head e = v then g e else 0) - (if tail e = v then g e else 0) =
          if h1 : tail e = v ∧ head e ∈ B then -valAB ⟨v, hvA⟩ ⟨head e, h1.2⟩
          else if h2 : head e = v ∧ tail e ∈ B then -valAB ⟨v, hvA⟩ ⟨tail e, h2.2⟩
          else 0 := by
        intro e
        rcases hedge_AB e with hAB | hBA
        · have hhne : head e ≠ v := fun h => Finset.disjoint_left.mp hdisj hvA (h ▸ hAB.2)
          by_cases htv : tail e = v
          · have h1 : tail e = v ∧ head e ∈ B := ⟨htv, hAB.2⟩
            simp only [if_neg hhne, if_pos htv, zero_sub, dif_pos h1, g, dif_pos hAB]
            congr 2; exact Subtype.ext htv
          · have hn1 : ¬(tail e = v ∧ head e ∈ B) := fun h => htv h.1
            have hn2 : ¬(head e = v ∧ tail e ∈ B) := fun h => hhne h.1
            simp [hhne, htv]
        · have htne : tail e ≠ v := fun h => Finset.disjoint_left.mp hdisj hvA (h ▸ hBA.1)
          have hnAB : ¬(tail e ∈ A ∧ head e ∈ B) := fun h => Finset.disjoint_left.mp hdisj h.1 hBA.1
          by_cases hhv : head e = v
          · have hn1 : ¬(tail e = v ∧ head e ∈ B) := fun h => htne h.1
            have h2 : head e = v ∧ tail e ∈ B := ⟨hhv, hBA.1⟩
            simp only [if_pos hhv, if_neg htne, sub_zero, dif_neg hn1, dif_pos h2, g, dif_neg hnAB, dif_pos hBA]
            congr 2; exact Subtype.ext hhv
          · simp [hhv, htne]
      unfold netFlow
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      -- Sum over e incident to v equals ∑ y : B, -valAB ⟨v, hvA⟩ y!
      let inc := Finset.univ.filter (fun e : E => (tail e = v ∧ head e ∈ B) ∨ (head e = v ∧ tail e ∈ B))
      have hsupp : ∑ e : E, (if h1 : tail e = v ∧ head e ∈ B then -valAB ⟨v, hvA⟩ ⟨head e, h1.2⟩
          else if h2 : head e = v ∧ tail e ∈ B then -valAB ⟨v, hvA⟩ ⟨tail e, h2.2⟩ else 0) =
          ∑ e ∈ inc, (if h1 : tail e = v ∧ head e ∈ B then -valAB ⟨v, hvA⟩ ⟨head e, h1.2⟩
          else if h2 : head e = v ∧ tail e ∈ B then -valAB ⟨v, hvA⟩ ⟨tail e, h2.2⟩ else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ henot
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at henot
        simp [henot.1, henot.2]
      rw [hsupp]
      have hbij : ∑ e ∈ inc, (if h1 : tail e = v ∧ head e ∈ B then -valAB ⟨v, hvA⟩ ⟨head e, h1.2⟩
          else if h2 : head e = v ∧ tail e ∈ B then -valAB ⟨v, hvA⟩ ⟨tail e, h2.2⟩ else 0) =
          ∑ y : B, -valAB ⟨v, hvA⟩ y := by
        symm
        refine Finset.sum_bij (fun y _ => Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) ?_ ?_ ?_ ?_
        · intro y _
          have hs := Classical.choose_spec (huniq_e ⟨v, hvA⟩ y).exists
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨ht, hh.symm ▸ y.2⟩
          · exact Or.inr ⟨hh, ht.symm ▸ y.2⟩
        · intro y1 _ y2 _ heq
          have hs1 := Classical.choose_spec (huniq_e ⟨v, hvA⟩ y1).exists
          have hs2 := Classical.choose_spec (huniq_e ⟨v, hvA⟩ y2).exists
          rw [heq] at hs1
          apply Subtype.ext
          rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
          · exact hh1.symm.trans hh2
          · exfalso; have hvy : v = y2.1 := ht1.symm.trans ht2; rw [hvy] at hvA; exact Finset.disjoint_left.mp hdisj hvA y2.2
          · exfalso; have hvy : v = y2.1 := hh1.symm.trans hh2; rw [hvy] at hvA; exact Finset.disjoint_left.mp hdisj hvA y2.2
          · exact ht1.symm.trans ht2
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨ht, hhB⟩ | ⟨hh, htB⟩
          · refine ⟨⟨head e, hhB⟩, Finset.mem_univ _, ?_⟩
            exact (huniq_e ⟨v, hvA⟩ ⟨head e, hhB⟩).unique
              (Classical.choose_spec (huniq_e ⟨v, hvA⟩ ⟨head e, hhB⟩).exists) (Or.inl ⟨ht, rfl⟩)
          · refine ⟨⟨tail e, htB⟩, Finset.mem_univ _, ?_⟩
            exact (huniq_e ⟨v, hvA⟩ ⟨tail e, htB⟩).unique
              (Classical.choose_spec (huniq_e ⟨v, hvA⟩ ⟨tail e, htB⟩).exists) (Or.inr ⟨rfl, hh⟩)
        · intro y _
          have hs := Classical.choose_spec (huniq_e ⟨v, hvA⟩ y).exists
          rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : tail (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) = v ∧
                head (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) ∈ B := ⟨ht, hh.symm ▸ y.2⟩
            rw [dif_pos h1]; congr 2; exact Subtype.ext hh.symm
          · have hn1 : ¬(tail (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) = v ∧
                head (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) ∈ B) := fun h =>
              Finset.disjoint_left.mp hdisj hvA (h.1 ▸ (ht.symm ▸ y.2))
            have h2 : head (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) = v ∧
                tail (Classical.choose (huniq_e ⟨v, hvA⟩ y).exists) ∈ B := ⟨hh, ht.symm ▸ y.2⟩
            rw [dif_neg hn1, dif_pos h2]; congr 2; exact Subtype.ext ht.symm
      rw [hbij, Finset.sum_neg_distrib, neg_eq_zero]
      have hreidx : ∑ y : B, valAB ⟨v, hvA⟩ y = ∑ j : Fin 5, (if eA ⟨v, hvA⟩ = j then (-1 : ZMod 3) else 1) :=
        Fintype.sum_equiv eB _ _ (fun _ => rfl)
      rw [hreidx]
      exact hsum_val (eA ⟨v, hvA⟩)
    · -- v ∈ B: netFlow g v = ∑ x : A, valAB x ⟨v, hvB⟩ = 0
      have hterm : ∀ e : E,
          (if head e = v then g e else 0) - (if tail e = v then g e else 0) =
          if h1 : tail e ∈ A ∧ head e = v then valAB ⟨tail e, h1.1⟩ ⟨v, hvB⟩
          else if h2 : tail e = v ∧ head e ∈ A then valAB ⟨head e, h2.2⟩ ⟨v, hvB⟩
          else 0 := by
        intro e
        rcases hedge_AB e with hAB | hBA
        · have htne : tail e ≠ v := fun h => Finset.disjoint_left.mp hdisj (h ▸ hAB.1) hvB
          by_cases hhv : head e = v
          · have h1 : tail e ∈ A ∧ head e = v := ⟨hAB.1, hhv⟩
            simp only [if_pos hhv, if_neg htne, sub_zero, dif_pos h1, g, dif_pos hAB]
            congr 1; exact Subtype.ext hhv
          · have hn1 : ¬(tail e ∈ A ∧ head e = v) := fun h => hhv h.2
            have hn2 : ¬(tail e = v ∧ head e ∈ A) := fun h => htne h.1
            simp [hhv, htne]
        · have hhne : head e ≠ v := fun h => Finset.disjoint_left.mp hdisj (h ▸ hBA.2) hvB
          have hnAB : ¬(tail e ∈ A ∧ head e ∈ B) := fun h => Finset.disjoint_left.mp hdisj h.1 hBA.1
          by_cases htv : tail e = v
          · have hn1 : ¬(tail e ∈ A ∧ head e = v) := fun h => hhne h.2
            have h2 : tail e = v ∧ head e ∈ A := ⟨htv, hBA.2⟩
            simp only [if_neg hhne, if_pos htv, zero_sub, dif_neg hn1, dif_pos h2, g, dif_neg hnAB, dif_pos hBA, neg_neg]
            congr 1; exact Subtype.ext htv
          · simp [hhne, htv]
      unfold netFlow
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      let inc := Finset.univ.filter (fun e : E => (tail e ∈ A ∧ head e = v) ∨ (tail e = v ∧ head e ∈ A))
      have hsupp : ∑ e : E, (if h1 : tail e ∈ A ∧ head e = v then valAB ⟨tail e, h1.1⟩ ⟨v, hvB⟩
          else if h2 : tail e = v ∧ head e ∈ A then valAB ⟨head e, h2.2⟩ ⟨v, hvB⟩ else 0) =
          ∑ e ∈ inc, (if h1 : tail e ∈ A ∧ head e = v then valAB ⟨tail e, h1.1⟩ ⟨v, hvB⟩
          else if h2 : tail e = v ∧ head e ∈ A then valAB ⟨head e, h2.2⟩ ⟨v, hvB⟩ else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ henot
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at henot
        simp [henot.1, henot.2]
      rw [hsupp]
      have hbij : ∑ e ∈ inc, (if h1 : tail e ∈ A ∧ head e = v then valAB ⟨tail e, h1.1⟩ ⟨v, hvB⟩
          else if h2 : tail e = v ∧ head e ∈ A then valAB ⟨head e, h2.2⟩ ⟨v, hvB⟩ else 0) =
          ∑ x : A, valAB x ⟨v, hvB⟩ := by
        symm
        refine Finset.sum_bij (fun x _ => Classical.choose (huniq_e x ⟨v, hvB⟩).exists) ?_ ?_ ?_ ?_
        · intro x _
          have hs := Classical.choose_spec (huniq_e x ⟨v, hvB⟩).exists
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨ht.symm ▸ x.2, hh⟩
          · exact Or.inr ⟨ht, hh.symm ▸ x.2⟩
        · intro x1 _ x2 _ heq
          have hs1 := Classical.choose_spec (huniq_e x1 ⟨v, hvB⟩).exists
          have hs2 := Classical.choose_spec (huniq_e x2 ⟨v, hvB⟩).exists
          rw [heq] at hs1
          apply Subtype.ext
          rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
          · exact ht1.symm.trans ht2
          · exfalso; have hxv : x1.1 = v := ht1.symm.trans ht2; rw [← hxv] at hvB; exact Finset.disjoint_left.mp hdisj x1.2 hvB
          · exfalso; have hxv : x1.1 = v := hh1.symm.trans hh2; rw [← hxv] at hvB; exact Finset.disjoint_left.mp hdisj x1.2 hvB
          · exact hh1.symm.trans hh2
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨htA, hh⟩ | ⟨ht, hhA⟩
          · refine ⟨⟨tail e, htA⟩, Finset.mem_univ _, ?_⟩
            exact (huniq_e ⟨tail e, htA⟩ ⟨v, hvB⟩).unique
              (Classical.choose_spec (huniq_e ⟨tail e, htA⟩ ⟨v, hvB⟩).exists) (Or.inl ⟨rfl, hh⟩)
          · refine ⟨⟨head e, hhA⟩, Finset.mem_univ _, ?_⟩
            exact (huniq_e ⟨head e, hhA⟩ ⟨v, hvB⟩).unique
              (Classical.choose_spec (huniq_e ⟨head e, hhA⟩ ⟨v, hvB⟩).exists) (Or.inr ⟨ht, rfl⟩)
        · intro x _
          have hs := Classical.choose_spec (huniq_e x ⟨v, hvB⟩).exists
          rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : tail (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) ∈ A ∧
                head (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) = v := ⟨ht.symm ▸ x.2, hh⟩
            rw [dif_pos h1]; congr 1; exact Subtype.ext ht.symm
          · have hn1 : ¬(tail (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) ∈ A ∧
                head (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) = v) := fun h => by
              have hvA : v ∈ A := by
                have ht' : tail (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) = v := ht
                rw [← ht']; exact h.1
              exact Finset.disjoint_left.mp hdisj hvA hvB
            have h2 : tail (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) = v ∧
                head (Classical.choose (huniq_e x ⟨v, hvB⟩).exists) ∈ A := ⟨ht, hh.symm ▸ x.2⟩
            rw [dif_neg hn1, dif_pos h2]; congr 1; exact Subtype.ext hh.symm
      rw [hbij]
      have hreidx : ∑ x : A, valAB x ⟨v, hvB⟩ = ∑ i : Fin 5, (if eB ⟨v, hvB⟩ = i then (-1 : ZMod 3) else 1) :=
        Fintype.sum_equiv eA _ _ (fun x => by simp [valAB, eq_comm])
      rw [hreidx]
      exact hsum_val (eB ⟨v, hvB⟩)

-- Triangle Lifting Lemma:
-- Given distinct a, b, c and 3 edges eab (between a,b), eac (between a,c), ebc (between b,c),
-- deleting {eab, eac, ebc} and contracting X = {b, c} lifts any ZMod 3 flow back to G!
private lemma triangle_lift_z3flow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {tail head : E → V} {a b c : V} {eab eac ebc : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heab : (tail eab = a ∧ head eab = b) ∨ (tail eab = b ∧ head eab = a))
    (heac : (tail eac = a ∧ head eac = c) ∨ (tail eac = c ∧ head eac = a))
    (hebc : (tail ebc = b ∧ head ebc = c) ∨ (tail ebc = c ∧ head ebc = b))
    (hflow' : HasZ3Flow
      (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (tail e.1))
      (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (head e.1))) :
    HasZ3Flow tail head := by
  let X : Finset V := {b, c}
  have h12 : eab ≠ eac := by
    intro h; rw [h] at heab
    rcases heab with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases heac with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact hbc (hh1.symm.trans hh2)
    · exact hac (ht1.symm.trans ht2)
    · exact hab (ht1.symm.trans ht2).symm
    · exact hbc (ht1.symm.trans ht2)
  have h13 : eab ≠ ebc := by
    intro h; rw [h] at heab
    rcases heab with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact hab (ht1.symm.trans ht2)
    · exact hac (ht1.symm.trans ht2)
    · exact hac (hh1.symm.trans hh2)
    · exact hab (hh1.symm.trans hh2)
  have h23 : eac ≠ ebc := by
    intro h; rw [h] at heac
    rcases heac with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact hab (ht1.symm.trans ht2)
    · exact hac (ht1.symm.trans ht2)
    · exact hac (hh1.symm.trans hh2)
    · exact hab (hh1.symm.trans hh2)
  rcases hflow' with ⟨g', hg'nz, hg'bal⟩
  let g0 : E → ZMod 3 := fun e =>
    if h : e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc then g' ⟨e, h⟩ else 0
  -- Net flow of g0 at any v ∉ {b, c} is 0, and netFlow g0 b + netFlow g0 c = 0!
  have hg0_out : ∀ v : V, v ∉ X → netFlow tail head g0 v = 0 := by
    intro v hvX
    have hbal := hg'bal (some ⟨v, hvX⟩)
    unfold netFlow at hbal ⊢
    have hA : ∑ e ∈ Finset.univ.filter (fun e => head e = v), g0 e =
        ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} =>
          contractMap X (head e.1) = some ⟨v, hvX⟩), g' e := by
      simp only [Finset.sum_filter]
      have h1 : ∑ e : E, (if head e = v then g0 e else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : E => e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc),
            (if head e = v then g0 e else 0) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e _ henot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at henot
        simp [g0, henot]
      rw [h1]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e1 _ e2 _ h; exact congrArg Subtype.val h
      · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
      · intro e he
        have hok := (Finset.mem_filter.mp he).2
        have hiff : (head e = v) ↔ (contractMap X (head e) = some ⟨v, hvX⟩) := by
          constructor
          · intro hh; simp [contractMap, hh, hvX]
          · intro hcm
            by_cases hhX : head e ∈ X
            · simp [contractMap, hhX] at hcm
            · simp only [contractMap, dif_neg hhX, Option.some.injEq, Subtype.mk.injEq] at hcm
              exact hcm
        simp [g0, hok, hiff]
    have hB : ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g0 e =
        ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} =>
          contractMap X (tail e.1) = some ⟨v, hvX⟩), g' e := by
      simp only [Finset.sum_filter]
      have h1 : ∑ e : E, (if tail e = v then g0 e else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : E => e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc),
            (if tail e = v then g0 e else 0) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e _ henot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at henot
        simp [g0, henot]
      rw [h1]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e1 _ e2 _ h; exact congrArg Subtype.val h
      · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
      · intro e he
        have hok := (Finset.mem_filter.mp he).2
        have hiff : (tail e = v) ↔ (contractMap X (tail e) = some ⟨v, hvX⟩) := by
          constructor
          · intro ht; simp [contractMap, ht, hvX]
          · intro hcm
            by_cases htX : tail e ∈ X
            · simp [contractMap, htX] at hcm
            · simp only [contractMap, dif_neg htX, Option.some.injEq, Subtype.mk.injEq] at hcm
              exact hcm
        simp [g0, hok, hiff]
    rw [hA, hB]
    exact hbal
  have hg0_bc : netFlow tail head g0 b + netFlow tail head g0 c = 0 := by
    have htot := sum_netFlow_univ tail head g0
    have hsupp : ∑ v : V, netFlow tail head g0 v = ∑ v ∈ X, netFlow tail head g0 v := by
      symm; apply Finset.sum_subset (Finset.subset_univ X)
      intro v _ hvX; exact hg0_out v hvX
    rw [hsupp, Finset.sum_pair hbc] at htot
    exact htot
  -- Choose nonzero x, z ∈ ZMod 3 with x + z = -netFlow g0 b!
  have hex_xz : ∀ d : ZMod 3, ∃ x z : ZMod 3, x ≠ 0 ∧ z ≠ 0 ∧ x + z = d := by decide
  obtain ⟨x, z, hxnz, hznz, hxz⟩ := hex_xz (-netFlow tail head g0 b)
  -- Desired flows on the 3 edges (in canonical directions a→b: x, a→c: -x, c→b: z):
  let vab : ZMod 3 := if tail eab = a ∧ head eab = b then x else -x
  let vac : ZMod 3 := if tail eac = a ∧ head eac = c then -x else x
  let vbc : ZMod 3 := if tail ebc = c ∧ head ebc = b then z else -z
  let gT : E → ZMod 3 := fun e =>
    if e = eab then vab else if e = eac then vac else if e = ebc then vbc else 0
  refine ⟨fun e => g0 e + gT e, ?_, ?_⟩
  · intro e
    by_cases h1 : e = eab
    · rw [h1]
      simp only [g0, gT, show ¬(eab ≠ eab ∧ eab ≠ eac ∧ eab ≠ ebc) by simp,
        dif_neg, not_false_eq_true, if_pos rfl, zero_add, vab]
      by_cases hc : tail eab = a ∧ head eab = b
      · rw [if_pos hc]; exact hxnz
      · rw [if_neg hc]; exact neg_ne_zero.mpr hxnz
    · by_cases h2 : e = eac
      · rw [h2]
        simp only [g0, gT, show ¬(eac ≠ eab ∧ eac ≠ eac ∧ eac ≠ ebc) by simp,
          dif_neg, not_false_eq_true, if_neg h12.symm, if_pos rfl, zero_add, vac]
        by_cases hc : tail eac = a ∧ head eac = c
        · rw [if_pos hc]; exact neg_ne_zero.mpr hxnz
        · rw [if_neg hc]; exact hxnz
      · by_cases h3 : e = ebc
        · rw [h3]
          simp only [g0, gT, show ¬(ebc ≠ eab ∧ ebc ≠ eac ∧ ebc ≠ ebc) by simp,
            dif_neg, not_false_eq_true, if_neg h13.symm, if_neg h23.symm, if_pos rfl, zero_add, vbc]
          by_cases hc : tail ebc = c ∧ head ebc = b
          · rw [if_pos hc]; exact hznz
          · rw [if_neg hc]; exact neg_ne_zero.mpr hznz
        · have hok : e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc := ⟨h1, h2, h3⟩
          simp only [g0, gT, dif_pos hok, if_neg h1, if_neg h2, if_neg h3, add_zero]
          exact hg'nz ⟨e, hok⟩
  · intro v
    have hadd : netFlow tail head (fun e => g0 e + gT e) v =
        netFlow tail head g0 v + netFlow tail head gT v := by
      unfold netFlow; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; abel
    rw [hadd]
    -- Compute netFlow gT v by summing over {eab, eac, ebc}!
    have hT_eq : netFlow tail head gT v =
        ((if head eab = v then vab else 0) - (if tail eab = v then vab else 0)) +
        ((if head eac = v then vac else 0) - (if tail eac = v then vac else 0)) +
        ((if head ebc = v then vbc else 0) - (if tail ebc = v then vbc else 0)) := by
      unfold netFlow
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
      let T3 : Finset E := {eab, eac, ebc}
      have hsupp : ∑ e : E, ((if head e = v then gT e else 0) - (if tail e = v then gT e else 0)) =
          ∑ e ∈ T3, ((if head e = v then gT e else 0) - (if tail e = v then gT e else 0)) := by
        symm; apply Finset.sum_subset (Finset.subset_univ T3)
        intro e _ henot
        simp only [T3, Finset.mem_insert, Finset.mem_singleton, not_or] at henot
        simp [gT, henot.1, henot.2.1, henot.2.2]
      rw [hsupp]
      simp only [T3]
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      simp [gT, h12.symm, h13.symm, h23.symm, add_assoc]
    have hT_ab : (if head eab = v then vab else 0) - (if tail eab = v then vab else 0) =
        (if b = v then x else 0) - (if a = v then x else 0) := by
      rcases heab with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hcond : tail eab = a ∧ head eab = b := ⟨ht, hh⟩
        simp [vab, hcond, ht, hh]
      · have hcond : ¬(tail eab = a ∧ head eab = b) := fun h => hab (h.1.symm.trans ht)
        simp only [vab, if_neg hcond, ht, hh]
        by_cases hva : a = v <;> by_cases hvb : b = v <;> simp [hva, hvb]
    have hT_ac : (if head eac = v then vac else 0) - (if tail eac = v then vac else 0) =
        (if c = v then -x else 0) - (if a = v then -x else 0) := by
      rcases heac with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hcond : tail eac = a ∧ head eac = c := ⟨ht, hh⟩
        simp [vac, hcond, ht, hh]
      · have hcond : ¬(tail eac = a ∧ head eac = c) := fun h => hac (h.1.symm.trans ht)
        simp only [vac, if_neg hcond, ht, hh]
        by_cases hva : a = v <;> by_cases hvc : c = v <;> simp [hva, hvc]
    have hT_bc : (if head ebc = v then vbc else 0) - (if tail ebc = v then vbc else 0) =
        (if b = v then z else 0) - (if c = v then z else 0) := by
      rcases hebc with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hcond : ¬(tail ebc = c ∧ head ebc = b) := fun h => hbc (ht.symm.trans h.1)
        simp only [vbc, if_neg hcond, ht, hh]
        by_cases hvb : b = v <;> by_cases hvc : c = v <;> simp [hvb, hvc]
      · have hcond : tail ebc = c ∧ head ebc = b := ⟨ht, hh⟩
        simp [vbc, hcond, ht, hh]
    rw [hT_eq, hT_ab, hT_ac, hT_bc]
    by_cases hvb : v = b
    · subst hvb
      simp [hab, hbc.symm]
      linear_combination hxz
    · by_cases hvc : v = c
      · subst hvc
        simp [hbc, hac]
        linear_combination hg0_bc - hxz
      · have hvX : v ∉ X := by simp [X, hvb, hvc]
        rw [hg0_out v hvX, zero_add]
        simp only [if_neg (Ne.symm hvb), if_neg (Ne.symm hvc)]
        by_cases hva : a = v <;> simp [hva]

-- Bound on cutSize in a simple W_4-free graph on 10 vertices with delta >= 5:
-- Every cut S with 2 <= |S| <= 8 has cutSize >= 7!
private lemma cutSize_ge7_of_simple_w4free10 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hcard : Fintype.card V = 10)
    (hloopless : ∀ e, tail e ≠ head e) (hnopar : ¬ HasParallel tail head)
    (hdeg5 : ∀ v : V, 5 ≤ ((SimpleOfMulti tail head).neighborFinset v).card)
    (hnoW4 : ¬ HasW4 (SimpleOfMulti tail head))
    {S : Finset V} (h2 : 2 ≤ S.card) (h8 : S.card ≤ 8) :
    7 ≤ cutSize tail head S := by
  let G := SimpleOfMulti tail head
  -- WLOG S.card <= 5 (else replace by Sᶜ using cutSize_compl)
  suffices hle5 : ∀ T : Finset V, 2 ≤ T.card → T.card ≤ 5 → 7 ≤ cutSize tail head T by
    by_cases h5 : S.card ≤ 5
    · exact hle5 S h2 h5
    · rw [← cutSize_compl]
      have hc := Finset.card_add_card_compl S
      rw [hcard] at hc
      exact hle5 Sᶜ (by omega) (by omega)
  intro T hT2 hT5
  -- Handshaking for T: ∑_{v ∈ T} deg(v) = cutSize T + ∑_{v ∈ T} deg_T(v)!
  have hhand : ∑ v ∈ T, (G.neighborFinset v).card =
      cutSize tail head T + ∑ v ∈ T, (T ∩ G.neighborFinset v).card := by
    have hsplit : ∀ v ∈ T, (G.neighborFinset v).card =
        (G.neighborFinset v \ T).card + (T ∩ G.neighborFinset v).card := by
      intro v _
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset v) T
      rw [Finset.inter_comm] at this
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    -- ∑_{v ∈ T} |N(v) \ T| = cutSize tail head T
    let P := (T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)
    have hL : ∑ v ∈ T, (G.neighborFinset v \ T).card = P.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.card_eq_sum_ones]
      have hset : G.neighborFinset v \ T = Tᶜ.filter (fun w => G.Adj v w) := by
        ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hset, Finset.sum_filter]
    rw [hL]
    unfold cutSize cutEdges
    refine Finset.card_bij
      (fun p hp => Classical.choose (simpleOfMulti_adj.mp (Finset.mem_filter.mp hp).2).2) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_compl.mp (Finset.mem_product.mp hp'.1).2
      have hs := Classical.choose_spec (simpleOfMulti_adj.mp hp'.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨ht.symm ▸ hp1, hh.symm ▸ hp2⟩
      · exact Or.inr ⟨hh.symm ▸ hp1, ht.symm ▸ hp2⟩
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_filter.mp hp1
      have h2 := Finset.mem_filter.mp hp2
      have hs1 := Classical.choose_spec (simpleOfMulti_adj.mp h1.2).2
      have hs2 := Classical.choose_spec (simpleOfMulti_adj.mp h2.2).2
      rw [heq] at hs1
      have hp1T := (Finset.mem_product.mp h1.1).1
      have hp1C := Finset.mem_compl.mp (Finset.mem_product.mp h1.1).2
      have hp2T := (Finset.mem_product.mp h2.1).1
      have hp2C := Finset.mem_compl.mp (Finset.mem_product.mp h2.1).2
      apply Prod.ext
      · rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact ht1.symm.trans ht2
        · exfalso; rw [ht1.symm.trans ht2] at hp1T; exact hp2C hp1T
        · exfalso; rw [← ht1.symm.trans ht2] at hp2T; exact hp1C hp2T
        · exact hh1.symm.trans hh2
      · rcases hs1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hs2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact hh1.symm.trans hh2
        · exfalso; rw [← hh1.symm.trans hh2] at hp2T; exact hp1C hp2T
        · exfalso; rw [hh1.symm.trans hh2] at hp1T; exact hp2C hp1T
        · exact ht1.symm.trans ht2
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨htT, hhT⟩ | ⟨hhT, htT⟩
      · have hadj : G.Adj (tail e) (head e) := simpleOfMulti_adj.mpr ⟨hloopless e, e, Or.inl ⟨rfl, rfl⟩⟩
        have hpmem : (tail e, head e) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htT, Finset.mem_compl.mpr hhT⟩, hadj⟩
        refine ⟨(tail e, head e), hpmem, ?_⟩
        have hs := Classical.choose_spec (simpleOfMulti_adj.mp hadj).2
        by_contra hne
        apply hnopar
        refine ⟨Classical.choose (simpleOfMulti_adj.mp hadj).2, e, hne, hs⟩
      · have hadj : G.Adj (head e) (tail e) := simpleOfMulti_adj.mpr ⟨(hloopless e).symm, e, Or.inr ⟨rfl, rfl⟩⟩
        have hpmem : (head e, tail e) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hhT, Finset.mem_compl.mpr htT⟩, hadj⟩
        refine ⟨(head e, tail e), hpmem, ?_⟩
        have hs := Classical.choose_spec (simpleOfMulti_adj.mp hadj).2
        by_contra hne
        apply hnopar
        refine ⟨Classical.choose (simpleOfMulti_adj.mp hadj).2, e, hne, ?_⟩
        rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact Or.inr ⟨ht, hh⟩
        · exact Or.inl ⟨ht, hh⟩
  have hsum_deg : 5 * T.card ≤ ∑ v ∈ T, (G.neighborFinset v).card := by
    calc 5 * T.card = ∑ _v ∈ T, 5 := by simp [mul_comm]
      _ ≤ ∑ v ∈ T, (G.neighborFinset v).card := Finset.sum_le_sum fun v _ => hdeg5 v
  have hdegT_le : ∀ v ∈ T, (T ∩ G.neighborFinset v).card ≤ T.card - 1 := by
    intro v hv
    have hsub : T ∩ G.neighborFinset v ⊆ T.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).2)).symm,
        (Finset.mem_inter.mp hx).1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at this
    exact this
  by_cases hT5' : T.card = 5
  · -- T cannot be K_5 (since K_5 contains W_4!), so ∑_{v ∈ T} deg_T(v) ≤ 18!
    have hex_nonadj : ∃ u ∈ T, (T ∩ G.neighborFinset u).card ≤ 3 := by
      by_contra hall4
      push Not at hall4
      -- Every u ∈ T has deg_T(u) = 4, so T is a K_5 -> W_4!
      have hall_adj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by
        intro u hu v hv huv
        have h4 : (T ∩ G.neighborFinset u).card = 4 := by
          have := hall4 u hu; have := hdegT_le u hu; omega
        have hsub : T ∩ G.neighborFinset u ⊆ T.erase u := fun x hx =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).2)).symm,
            (Finset.mem_inter.mp hx).1⟩
        have heq : T ∩ G.neighborFinset u = T.erase u :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hu, hT5', h4])
        have hvmem : v ∈ T ∩ G.neighborFinset u := heq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hvmem).2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hT5']; omega : 0 < (T.erase w).card)
      obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hw, hT5']; omega : 0 < ((T.erase w).erase v1).card)
      obtain ⟨v3, hv3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hw, hT5']; omega : 0 < (((T.erase w).erase v1).erase v2).card)
      obtain ⟨v4, hv4⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv3, Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hw, hT5']; omega : 0 < ((((T.erase w).erase v1).erase v2).erase v3).card)
      have h1w : v1 ≠ w := (Finset.mem_erase.mp hv1).1
      have h1T : v1 ∈ T := Finset.mem_of_mem_erase hv1
      have h21 : v2 ≠ v1 := (Finset.mem_erase.mp hv2).1
      have h2w : v2 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).1
      have h2T : v2 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv2)
      have h32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3).1
      have h31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).1
      have h3w : v3 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).2).1
      have h3T : v3 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv3))
      have h43 : v4 ≠ v3 := (Finset.mem_erase.mp hv4).1
      have h42 : v4 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).1
      have h41 : v4 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).1
      have h4w : v4 ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).2).1
      have h4T : v4 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv4)))
      exact hnoW4 ⟨w, v1, v2, v3, v4,
        (G.mem_neighborFinset _ _).mpr (hall_adj w hw v1 h1T h1w.symm),
        (G.mem_neighborFinset _ _).mpr (hall_adj w hw v2 h2T h2w.symm),
        (G.mem_neighborFinset _ _).mpr (hall_adj w hw v3 h3T h3w.symm),
        (G.mem_neighborFinset _ _).mpr (hall_adj w hw v4 h4T h4w.symm),
        h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm,
        hall_adj v1 h1T v2 h2T h21.symm, hall_adj v2 h2T v3 h3T h32.symm,
        hall_adj v3 h3T v4 h4T h43.symm, hall_adj v4 h4T v1 h1T h41⟩
    obtain ⟨u0, hu0, hdu0⟩ := hex_nonadj
    have hsum_le19 : ∑ v ∈ T, (T ∩ G.neighborFinset v).card ≤ 19 := by
      have hsp := Finset.add_sum_erase T (fun v => (T ∩ G.neighborFinset v).card) hu0
      have hrest : ∑ v ∈ T.erase u0, (T ∩ G.neighborFinset v).card ≤ 16 := by
        calc _ ≤ ∑ _v ∈ T.erase u0, 4 :=
              Finset.sum_le_sum fun v hv => by have := hdegT_le v (Finset.mem_of_mem_erase hv); omega
          _ = 16 := by simp [Finset.card_erase_of_mem hu0, hT5']
      omega
    have hev := even_sum_deg_induced G T
    rcases hev with ⟨r, hr⟩
    omega
  · -- 2 <= T.card <= 4: ∑ deg_T <= T.card * (T.card - 1)
    have hsum_le : ∑ v ∈ T, (T ∩ G.neighborFinset v).card ≤ T.card * (T.card - 1) := by
      calc _ ≤ ∑ _v ∈ T, (T.card - 1) := Finset.sum_le_sum hdegT_le
        _ = T.card * (T.card - 1) := by simp
    have hcase : T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
    rcases hcase with h | h | h <;> rw [h] at hsum_deg hsum_le <;> omega

private lemma triangle_cut_rel {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t1 h1 : E → V} {a b c : V} {eab eac ebc : E}
    (heab : (t1 eab = a ∧ h1 eab = b) ∨ (t1 eab = b ∧ h1 eab = a))
    (heac : (t1 eac = a ∧ h1 eac = c) ∨ (t1 eac = c ∧ h1 eac = a))
    (hebc : (t1 ebc = b ∧ h1 ebc = c) ∨ (t1 ebc = c ∧ h1 ebc = b))
    (S' : Finset (contractV ({b, c} : Finset V))) :
    cutSize t1 h1 (Finset.univ.filter (fun v => contractMap ({b, c} : Finset V) v ∈ S')) ≤
      cutSize (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (t1 e.1))
              (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (h1 e.1)) S' +
      (if (a ∈ Finset.univ.filter (fun v => contractMap ({b, c} : Finset V) v ∈ S') ∧
           b ∉ Finset.univ.filter (fun v => contractMap ({b, c} : Finset V) v ∈ S')) ∨
          (a ∉ Finset.univ.filter (fun v => contractMap ({b, c} : Finset V) v ∈ S') ∧
           b ∈ Finset.univ.filter (fun v => contractMap ({b, c} : Finset V) v ∈ S')) then 2 else 0) := by
  let X : Finset V := {b, c}
  let S := Finset.univ.filter (fun v => contractMap X v ∈ S')
  let E' := {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc}
  let t' : E' → contractV X := fun e => contractMap X (t1 e.1)
  let h' : E' → contractV X := fun e => contractMap X (h1 e.1)
  change cutSize t1 h1 S ≤ cutSize t' h' S' + (if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then 2 else 0)
  have hbX : b ∈ X := Finset.mem_insert_self b {c}
  have hcX : c ∈ X := Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  have hb_iff_c : b ∈ S ↔ c ∈ S := by
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, contractMap, dif_pos hbX, dif_pos hcX]
  have hebc_not : ebc ∉ cutEdges t1 h1 S := by
    intro hm
    have he' := (Finset.mem_filter.mp hm).2
    rcases hebc with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh] at he'
      rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact h2' (hb_iff_c.mp h1')
      · exact h2' (hb_iff_c.mpr h1')
    · rw [ht, hh] at he'
      rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact h2' (hb_iff_c.mpr h1')
      · exact h2' (hb_iff_c.mp h1')
  have hsub : cutEdges t1 h1 S ⊆
      (cutEdges t' h' S').image Subtype.val ∪
      (if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then {eab, eac} else ∅) := by
    intro e he
    by_cases h1e : e = eab ∨ e = eac
    · apply Finset.mem_union_right
      have hsep : (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) := by
        have he' := (Finset.mem_filter.mp he).2
        rcases h1e with rfl | rfl
        · rcases heab with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · rw [ht, hh] at he'; rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨h1', h2'⟩
            · exact Or.inr ⟨h2', h1'⟩
          · rw [ht, hh] at he'; rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inr ⟨h2', h1'⟩
            · exact Or.inl ⟨h1', h2'⟩
        · rcases heac with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · rw [ht, hh] at he'; rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨h1', fun hbS => h2' (hb_iff_c.mp hbS)⟩
            · exact Or.inr ⟨h2', hb_iff_c.mpr h1'⟩
          · rw [ht, hh] at he'; rcases he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inr ⟨h2', hb_iff_c.mpr h1'⟩
            · exact Or.inl ⟨h1', fun hbS => h2' (hb_iff_c.mp hbS)⟩
      rw [if_pos hsep]
      rcases h1e with rfl | rfl <;> simp
    · push Not at h1e
      have hnebc : e ≠ ebc := fun h => hebc_not (h ▸ he)
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨⟨e, h1e.1, h1e.2, hnebc⟩, ?_, rfl⟩
      have he' := (Finset.mem_filter.mp he).2
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, t', h']
      simpa [S] using he'
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_le ((cutEdges t' h' S').image Subtype.val)
    (if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then {eab, eac} else ∅)
  have him := Finset.card_image_le (f := Subtype.val) (s := cutEdges t' h' S')
  by_cases hsep : (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)
  · rw [if_pos hsep] at hle hu ⊢
    have h2 : ({eab, eac} : Finset E).card ≤ 2 := Finset.card_le_two
    unfold cutSize; omega
  · rw [if_neg hsep] at hle hu ⊢
    simp only [Finset.card_empty] at hu
    unfold cutSize; omega

private lemma triangle_goodCut_step {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t1 h1 : E → V} {a b c : V} {eab eac ebc : E}
    (hcard : Fintype.card V = 10)
    (hloopless : ∀ e, t1 e ≠ h1 e) (hnopar : ¬ HasParallel t1 h1)
    (hcut5' : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize t1 h1 S)
    (hdeg5 : ∀ v : V, 5 ≤ ((SimpleOfMulti t1 h1).neighborFinset v).card)
    (hw4 : ¬ HasW4 (SimpleOfMulti t1 h1))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haX : a ∉ ({b, c} : Finset V))
    (heab : (t1 eab = a ∧ h1 eab = b) ∨ (t1 eab = b ∧ h1 eab = a))
    (heac : (t1 eac = a ∧ h1 eac = c) ∨ (t1 eac = c ∧ h1 eac = a))
    (hebc : (t1 ebc = b ∧ h1 ebc = c) ∨ (t1 ebc = c ∧ h1 ebc = b)) :
    GoodCut
      (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (t1 e.1))
      (fun e : {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc} => contractMap ({b, c} : Finset V) (h1 e.1))
      (some ⟨a, haX⟩) := by
  let X : Finset V := {b, c}
  let E' := {e : E // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc}
  let t' : E' → contractV X := fun e => contractMap X (t1 e.1)
  let h' : E' → contractV X := fun e => contractMap X (h1 e.1)
  change GoodCut t' h' (some ⟨a, haX⟩)
  have hX2 : X.card = 2 := Finset.card_pair hbc
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨?_, ?_⟩
  · intro S' hne hnu hna hnac
    let S := Finset.univ.filter (fun v => contractMap X v ∈ S')
    have hrel : cutSize t1 h1 S ≤ cutSize t' h' S' +
        (if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then 2 else 0) :=
      triangle_cut_rel heab heac hebc S'
    have hSne : S.Nonempty := contract_preimage_nonempty X hXne hne
    have hSnu : S ≠ Finset.univ := contract_preimage_ne_univ X hXne hnu
    by_cases hsep : (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)
    · rw [if_pos hsep] at hrel
      have hbX : b ∈ X := Finset.mem_insert_self b {c}
      have hcX : c ∈ X := Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      have hb_iff_c : b ∈ S ↔ c ∈ S := by
        dsimp only [S]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, contractMap, dif_pos hbX, dif_pos hcX]
      have hSna : S ≠ {a} := by
        intro heq
        apply hna
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          cases y with
          | none =>
            have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [contractMap, X, hy]⟩
            rw [heq, Finset.mem_singleton] at hbS; exact (hab hbS.symm).elim
          | some u =>
            have huS : u.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, by simp [contractMap, u.2, hy]⟩
            rw [heq, Finset.mem_singleton] at huS
            exact congrArg some (Subtype.ext huS)
        · intro hy; rw [hy]
          have haS : a ∈ S := by rw [heq]; exact Finset.mem_singleton_self a
          have hmem := (Finset.mem_filter.mp haS).2
          have haX' : a ∉ X := haX
          simp only [contractMap, dif_neg haX'] at hmem
          exact hmem
      have hSnac : S ≠ {a}ᶜ := by
        intro heq
        apply hnac
        ext y
        simp only [Finset.mem_compl, Finset.mem_singleton]
        constructor
        · intro hy hyEq
          rw [hyEq] at hy
          have haX' : a ∉ X := haX
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp only [contractMap, dif_neg haX']; exact hy⟩
          rw [heq] at haS; simp at haS
        · intro hyne
          cases y with
          | none =>
            have hbS : b ∈ S := by rw [heq]; simp [hab.symm]
            have := (Finset.mem_filter.mp hbS).2
            simpa [contractMap, X] using this
          | some u =>
            have hua : u.1 ≠ a := fun h => hyne (congrArg some (Subtype.ext h))
            have huS : u.1 ∈ S := by rw [heq]; simp [hua]
            have := (Finset.mem_filter.mp huS).2
            simpa [contractMap, u.2] using this
      have hS2 : 2 ≤ S.card := by
        rcases hsep with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
        · by_contra hlt
          have h1' : S.card = 1 := by have := Finset.card_pos.mpr hSne; omega
          have heq : S = {a} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr haS) (by rw [Finset.card_singleton, h1'])).symm
          exact hSna heq
        · have hsub : X ⊆ S := by
            intro z hz; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hbS
            · exact hb_iff_c.mp hbS
          have := Finset.card_le_card hsub; omega
      have hS8 : S.card ≤ 8 := by
        rcases hsep with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
        · have hsub : X ⊆ Sᶜ := by
            intro z hz; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_compl]
            rcases hz with rfl | rfl
            · exact hbS
            · exact fun hcS => hbS (hb_iff_c.mpr hcS)
          have h1' := Finset.card_le_card hsub
          have h2' := Finset.card_add_card_compl S
          rw [hcard] at h2'
          omega
        · by_contra hgt
          have h9 : S.card = 9 := by
            have hlt : S.card < 10 := by
              have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSnu)
              rw [Finset.card_univ, hcard] at this; exact this
            omega
          have hc1 : Sᶜ.card = 1 := by
            have := Finset.card_add_card_compl S
            rw [hcard, h9] at this; omega
          have heq : Sᶜ = {a} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr haS))
            (by rw [Finset.card_singleton, hc1])).symm
          exact hSnac (by rw [← compl_compl S, heq])
      have h7 := cutSize_ge7_of_simple_w4free10 hcard hloopless hnopar hdeg5 hw4 hS2 hS8
      omega
    · rw [if_neg hsep] at hrel
      have h5 := hcut5' S hSne hSnu
      omega
  · intro _
    have hpre : Finset.univ.filter (fun v => contractMap X v ∈ ({some ⟨a, haX⟩} : Finset (contractV X))) = {a} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hvX : v ∈ X
      · simp [contractMap, hvX]; intro h; exact haX (h ▸ hvX)
      · simp [contractMap, hvX]
    have hrel : cutSize t1 h1 {a} ≤ cutSize t' h' {some ⟨a, haX⟩} +
        (if (a ∈ ({a} : Finset V) ∧ b ∉ ({a} : Finset V)) ∨
            (a ∉ ({a} : Finset V) ∧ b ∈ ({a} : Finset V)) then 2 else 0) := by
      have hr := triangle_cut_rel heab heac hebc {some ⟨a, haX⟩}
      change cutSize t1 h1 (Finset.univ.filter (fun v => contractMap X v ∈ ({some ⟨a, haX⟩} : Finset (contractV X)))) ≤ _ at hr
      rw [hpre] at hr
      exact hr
    have ha5 : 5 ≤ cutSize t1 h1 {a} := by
      rw [← deg_eq_cutSize_of_simple hloopless hnopar a]; exact hdeg5 a
    by_cases hsep : (a ∈ ({a} : Finset V) ∧ b ∉ ({a} : Finset V)) ∨
        (a ∉ ({a} : Finset V) ∧ b ∈ ({a} : Finset V))
    · rw [if_pos hsep] at hrel; omega
    · rw [if_neg hsep] at hrel; omega

private lemma has_z3flow_eq10_5ec {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard : Fintype.card V = 10)
    (hcut5 : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize tail head S) :
    HasZ3Flow tail head := by
  apply deleteLoops_z3flow
  let E1 := {e : E // tail e ≠ head e}
  let t1 : E1 → V := fun e => tail e.1
  let h1 : E1 → V := fun e => head e.1
  have hloopless : ∀ e : E1, t1 e ≠ h1 e := fun e => e.2
  have hcut5' : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 5 ≤ cutSize t1 h1 S := by
    intro S hne hnu; rw [deleteLoops_cutSize]; exact hcut5 S hne hnu
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hgc1 : GoodCut t1 h1 v0 := by
    refine ⟨fun S hne hnu _ _ => hcut5' S hne hnu, fun _ => ?_⟩
    have hnu : ({v0} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    have := hcut5' {v0} (Finset.singleton_nonempty v0) hnu; omega
  -- If parallel edges exist -> contract C_2 -> n = 9, 5-edge-connected!
  by_cases hpar : HasParallel t1 h1
  · obtain ⟨X, EH, hX2, hconn⟩ := c2_embed_of_parallel hloopless hpar
    apply contract_z3conn_lift hconn
    have hcard' : Fintype.card (contractV X) = 9 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_eq9_5ec _ _ hcard' (contract_5ec hcut5' (Finset.card_pos.mp (by omega)))
  -- If W_4 exists -> contract W_4 -> n = 6 <= 8!
  by_cases hw4 : HasW4 (SimpleOfMulti t1 h1)
  · obtain ⟨X, EH, hX5, hconn⟩ := w4_embed_of_hasW4 hw4
    apply contract_z3conn_lift hconn
    obtain ⟨a', hgc'⟩ := contract_goodCut hgc1 (by omega : 2 ≤ X.card)
    have hcard' : Fintype.card (contractV X) = 6 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    exact has_z3flow_le8 6 (by omega) (contractV X) (contractE t1 h1 X) _ _ a' hcard' hgc'
  -- Now simple, W_4-free, |V| = 10, delta >= 5!
  let G := SimpleOfMulti t1 h1
  have hdeg5 : ∀ v : V, 5 ≤ (G.neighborFinset v).card := by
    intro v
    rw [deg_eq_cutSize_of_simple hloopless hpar v]
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro heq; have := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ] at this; omega
    exact hcut5' {v} (Finset.singleton_nonempty v) hnu
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · -- Triangle Lifting!
    rcases htri with ⟨a, b, c, hab_adj, hac_adj, hbc_adj⟩
    have hab : a ≠ b := G.ne_of_adj hab_adj
    have hac : a ≠ c := G.ne_of_adj hac_adj
    have hbc : b ≠ c := G.ne_of_adj hbc_adj
    obtain ⟨eab, heab⟩ := (simpleOfMulti_adj.mp hab_adj).2
    obtain ⟨eac, heac⟩ := (simpleOfMulti_adj.mp hac_adj).2
    obtain ⟨ebc, hebc⟩ := (simpleOfMulti_adj.mp hbc_adj).2
    apply triangle_lift_z3flow hab hac hbc heab heac hebc
    let X : Finset V := {b, c}
    let E' := {e : E1 // e ≠ eab ∧ e ≠ eac ∧ e ≠ ebc}
    let t' : E' → contractV X := fun e => contractMap X (t1 e.1)
    let h' : E' → contractV X := fun e => contractMap X (h1 e.1)
    have haX : a ∉ X := by simp [X, hab, hac]
    have hX2 : X.card = 2 := Finset.card_pair hbc
    have hcard' : Fintype.card (contractV X) = 9 := by
      have := card_contractV X (Finset.card_pos.mp (by omega)); omega
    -- Also no edge in E' connects none and some ⟨a, haX⟩ (because G is simple, eab & eac were the ONLY edges!)
    have hnwa : ∀ e : E', ¬((t' e = none ∧ h' e = some ⟨a, haX⟩) ∨
        (t' e = some ⟨a, haX⟩ ∧ h' e = none)) := by
      intro e hconn
      have hcm_a : ∀ v, contractMap X v = some ⟨a, haX⟩ → v = a := by
        intro v hv
        by_cases hvX : v ∈ X
        · simp [contractMap, hvX] at hv
        · simp only [contractMap, dif_neg hvX, Option.some.injEq, Subtype.mk.injEq] at hv; exact hv
      have hcm_X : ∀ v, contractMap X v = none → v = b ∨ v = c := by
        intro v hv
        by_cases hvX : v ∈ X
        · simpa [X] using hvX
        · simp [contractMap, hvX] at hv
      have hpar_contra : ∀ (u : V) (e0 : E1), e.1 ≠ e0 →
          ((t1 e.1 = a ∧ h1 e.1 = u) ∨ (t1 e.1 = u ∧ h1 e.1 = a)) →
          ((t1 e0 = a ∧ h1 e0 = u) ∨ (t1 e0 = u ∧ h1 e0 = a)) → False := by
        intro u e0 hne hA hB
        apply hpar
        refine ⟨e.1, e0, hne, ?_⟩
        rcases hA with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hB with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩
        · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
        · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
        · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩
      rcases hconn with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hha := hcm_a _ hh
        rcases hcm_X _ ht with htb | htc
        · exact hpar_contra b eab e.2.1 (Or.inr ⟨htb, hha⟩) heab
        · exact hpar_contra c eac e.2.2.1 (Or.inr ⟨htc, hha⟩) heac
      · have hta := hcm_a _ ht
        rcases hcm_X _ hh with hhb | hhc
        · exact hpar_contra b eab e.2.1 (Or.inl ⟨hta, hhb⟩) heab
        · exact hpar_contra c eac e.2.2.1 (Or.inl ⟨hta, hhc⟩) heac
    -- Check cutSize t' h' {none} ≥ 6!
    have hdw6 : 6 ≤ cutSize t' h' {none} := by
      have hpre : Finset.univ.filter (fun v => contractMap X v ∈ ({none} : Finset (contractV X))) = X := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hvX : v ∈ X <;> simp [contractMap, hvX]
      have hrel : cutSize t1 h1 X ≤ cutSize t' h' {none} +
          (if (a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X) then 2 else 0) := by
        have hr := triangle_cut_rel heab heac hebc {none}
        change cutSize t1 h1 (Finset.univ.filter (fun v => contractMap X v ∈ ({none} : Finset (contractV X)))) ≤ _ at hr
        rw [hpre] at hr
        exact hr
      have hX8 : 8 ≤ cutSize t1 h1 X := by
        have hb5 := hdeg5 b
        have hc5 := hdeg5 c
        rw [deg_eq_cutSize_of_simple hloopless hpar b] at hb5
        rw [deg_eq_cutSize_of_simple hloopless hpar c] at hc5
        have hdisj_sub : (cutEdges t1 h1 {b}).erase ebc ∪ (cutEdges t1 h1 {c}).erase ebc ⊆ cutEdges t1 h1 X := by
          intro e he
          rcases Finset.mem_union.mp he with h | h
          · have hne : e ≠ ebc := (Finset.mem_erase.mp h).1
            have he' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
            simp only [Finset.mem_singleton] at he'
            rcases he' with ⟨ht, hh⟩ | ⟨hh, ht⟩
            · have hhc : h1 e ≠ c := by
                intro hhc'; apply hpar; refine ⟨e, ebc, hne, ?_⟩
                rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
                · exact Or.inl ⟨ht.trans ht2.symm, hhc'.trans hh2.symm⟩
                · exact Or.inr ⟨ht.trans hh2.symm, hhc'.trans ht2.symm⟩
              exact Or.inl ⟨by simp [X, ht], by simp [X, hh, hhc]⟩
            · have htc : t1 e ≠ c := by
                intro htc'; apply hpar; refine ⟨e, ebc, hne, ?_⟩
                rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
                · exact Or.inr ⟨htc'.trans hh2.symm, hh.trans ht2.symm⟩
                · exact Or.inl ⟨htc'.trans ht2.symm, hh.trans hh2.symm⟩
              exact Or.inr ⟨by simp [X, hh], by simp [X, ht, htc]⟩
          · have hne : e ≠ ebc := (Finset.mem_erase.mp h).1
            have he' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
            simp only [Finset.mem_singleton] at he'
            rcases he' with ⟨ht, hh⟩ | ⟨hh, ht⟩
            · have hhb : h1 e ≠ b := by
                intro hhb'; apply hpar; refine ⟨e, ebc, hne, ?_⟩
                rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
                · exact Or.inr ⟨ht.trans hh2.symm, hhb'.trans ht2.symm⟩
                · exact Or.inl ⟨ht.trans ht2.symm, hhb'.trans hh2.symm⟩
              exact Or.inl ⟨by simp [X, ht], by simp [X, hh, hhb]⟩
            · have htb : t1 e ≠ b := by
                intro htb'; apply hpar; refine ⟨e, ebc, hne, ?_⟩
                rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
                · exact Or.inl ⟨htb'.trans ht2.symm, hh.trans hh2.symm⟩
                · exact Or.inr ⟨htb'.trans hh2.symm, hh.trans ht2.symm⟩
              exact Or.inr ⟨by simp [X, hh], by simp [X, ht, htb]⟩
        have hdisj_bc : Disjoint ((cutEdges t1 h1 {b}).erase ebc) ((cutEdges t1 h1 {c}).erase ebc) := by
          rw [Finset.disjoint_left]
          intro e heb hec
          have hne : e ≠ ebc := (Finset.mem_erase.mp heb).1
          have hb' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase heb)).2
          have hc' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hec)).2
          simp only [Finset.mem_singleton] at hb' hc'
          apply hpar; refine ⟨e, ebc, hne, ?_⟩
          rcases hb' with ⟨htb, hhb⟩ | ⟨hhb, htb⟩ <;> rcases hc' with ⟨htc, hhc⟩ | ⟨hhc, htc⟩
          · exact (hbc (htb.symm.trans htc)).elim
          · rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
            · exact Or.inl ⟨htb.trans ht2.symm, hhc.trans hh2.symm⟩
            · exact Or.inr ⟨htb.trans hh2.symm, hhc.trans ht2.symm⟩
          · rcases hebc with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
            · exact Or.inr ⟨htc.trans hh2.symm, hhb.trans ht2.symm⟩
            · exact Or.inl ⟨htc.trans ht2.symm, hhb.trans hh2.symm⟩
          · exact (hbc (hhb.symm.trans hhc)).elim
        have hebc_b : ebc ∈ cutEdges t1 h1 {b} := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hebc with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨by simp [ht], by simp [hh, hbc.symm]⟩
          · exact Or.inr ⟨by simp [hh], by simp [ht, hbc.symm]⟩
        have hebc_c : ebc ∈ cutEdges t1 h1 {c} := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hebc with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inr ⟨by simp [hh], by simp [ht, hbc]⟩
          · exact Or.inl ⟨by simp [ht], by simp [hh, hbc]⟩
        have hle := Finset.card_le_card hdisj_sub
        rw [Finset.card_union_of_disjoint hdisj_bc, Finset.card_erase_of_mem hebc_b,
          Finset.card_erase_of_mem hebc_c] at hle
        unfold cutSize at hb5 hc5 ⊢
        omega
      by_cases hsep : (a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X)
      · rw [if_pos hsep] at hrel; omega
      · rw [if_neg hsep] at hrel; omega
    have hgc' : GoodCut t' h' (some ⟨a, haX⟩) :=
      triangle_goodCut_step hcard hloopless hpar hcut5' hdeg5 hw4 hab hac hbc haX heab heac hebc
    exact has_z3flow_eq9 t' h' (some ⟨a, haX⟩) none hcard' hgc' (by simp) hnwa hdw6
  · -- Triangle-free -> K_{5,5} explicit ZMod 3 flow!
    push Not at htri
    exact k55_has_z3flow t1 h1 hcard hloopless hpar hdeg5 (fun u v w huv hvw huw => htri u v w huv huw hvw)

private theorem has_nz3flow_of_5ec_le10
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard : Fintype.card V ≤ 10) (h5 : EdgeConnected tail head 5) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  apply int3flow_of_z3flow
  by_cases h0 : Fintype.card V = 0
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, fun v => ?_⟩
    exact (Fintype.card_eq_zero_iff.mp h0).elim v
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases h8 : Fintype.card V ≤ 8
  · exact has_z3flow_le8 (Fintype.card V) h8 V E tail head v0 rfl (goodCut_of_edgeConnected5 h5 v0)
  by_cases h9 : Fintype.card V = 9
  · exact has_z3flow_eq9_5ec tail head h9 (fun S hne hnu => cutSize_ge_of_edgeConnected h5 hne hnu)
  have h10 : Fintype.card V = 10 := by omega
  exact has_z3flow_eq10_5ec tail head h10 (fun S hne hnu => cutSize_ge_of_edgeConnected h5 hne hnu)

end OMA.P_opg_3_flow_conjecture_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro V E _ _ _ tail head hle10 _ h5 _ _ _
  exact OMA.P_opg_3_flow_conjecture_R1_H1_R1_H2_R1_H1.has_nz3flow_of_5ec_le10 tail head hle10 h5
