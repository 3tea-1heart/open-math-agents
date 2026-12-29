import OMAReductions.R_arxiv_2003_09162_R2_H1_R1_H1_R1

/-!
Proof of arxiv-2003.09162.R2.H1.R1.H1.R1.H1 via the 3n-7 edge bound for
Z3-reduced graphs (Theorem 14 and Theorem 25 of Jafari, arXiv:2610.07034).
-/

section Proof

open Finset Filter Topology Matrix

private lemma wheel4_zmod3_rim :
    ∀ b0 b1 b2 b3 : ZMod 3,
    ∃ (x0 x1 x2 x3 : Bool),
      let sg (b : Bool) : ZMod 3 := if b then 1 else -1
      b0 - sg x0 + sg x3 ≠ 0 ∧
      b1 - sg x1 + sg x0 ≠ 0 ∧
      b2 - sg x2 + sg x1 ≠ 0 ∧
      b3 - sg x3 + sg x2 ≠ 0 := by
  decide

private lemma zmod3_ne_zero_eq_pm (z : ZMod 3) (hz : z ≠ 0) :
    ∃ s : Bool, (if s then (1 : ZMod 3) else -1) = z := by
  fin_cases z
  · exact absurd rfl hz
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

open scoped Classical

private structure MGraph (n m : ℕ) where
  t : Fin m → Fin n
  h : Fin m → Fin n
  loopless : ∀ e, t e ≠ h e

private noncomputable def bdry {n m : ℕ} (G : MGraph n m) (f : Fin m → ℤ) (v : Fin n) : ℤ :=
  ∑ e : Fin m, ((if G.h e = v then f e else 0) - (if G.t e = v then f e else 0))

private noncomputable def bdryR {n m : ℕ} (G : MGraph n m) (f : Fin m → ℝ) (v : Fin n) : ℝ :=
  ∑ e : Fin m, ((if G.h e = v then f e else 0) - (if G.t e = v then f e else 0))

private noncomputable def orientBdry {n m : ℕ} (G : MGraph n m) (o : Fin m → Bool) : Fin n → ℤ :=
  bdry G (fun e => if o e then (1 : ℤ) else -1)

private noncomputable def deg {n m : ℕ} (G : MGraph n m) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v).card

private noncomputable def outdeg {n m : ℕ} (G : MGraph n m) (o : Fin m → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m =>
    (o e = true ∧ G.h e = v) ∨ (o e = false ∧ G.t e = v)).card

private noncomputable def cutEdges {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e : Fin m => (G.t e ∈ S) ≠ (G.h e ∈ S)

private noncomputable def innerEdges {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e : Fin m => G.t e ∈ S ∧ G.h e ∈ S

private def HasMod3Orient {n m : ℕ} (G : MGraph n m) (β : Fin n → ZMod 3) : Prop :=
  ∃ o : Fin m → Bool, ∀ v : Fin n, (orientBdry G o v : ZMod 3) = β v

private def Z3Connected {n m : ℕ} (G : MGraph n m) : Prop :=
  ∀ β : Fin n → ZMod 3, (∑ v : Fin n, β v) = 0 → HasMod3Orient G β

private def IsConnOn {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ A : Finset (Fin n), A.Nonempty → A ⊂ S →
    ∃ e : Fin m, (G.t e ∈ A ∧ G.h e ∈ S \ A) ∨ (G.h e ∈ A ∧ G.t e ∈ S \ A)

private def IsGraphConn {n m : ℕ} (G : MGraph n m) : Prop :=
  0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (cutEdges G S).Nonempty

private def IsBridgeless {n m : ℕ} (G : MGraph n m) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (cutEdges G S).card

private def IsBond {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ IsConnOn G S ∧ IsConnOn G Sᶜ

private def IsSimple {n m : ℕ} (G : MGraph n m) : Prop :=
  Function.Injective (fun e : Fin m => s(G.t e, G.h e))

private def IsSparse36 {n m : ℕ} (G : MGraph n m) : Prop :=
  ∀ Y : Finset (Fin n), 3 ≤ Y.card → (innerEdges G Y).card ≤ 3 * Y.card - 6

private def IsTight36 {n m : ℕ} (G : MGraph n m) : Prop :=
  IsSimple G ∧ IsSparse36 G ∧ m = 3 * n - 6

private lemma sum_bdry_subset {n m : ℕ} (G : MGraph n m) (f : Fin m → ℤ) (S : Finset (Fin n)) :
    (∑ v ∈ S, bdry G f v) =
      ∑ e : Fin m, ((if G.h e ∈ S then f e else 0) - (if G.t e ∈ S then f e else 0)) := by
  unfold bdry
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

private lemma sum_bdryR_subset {n m : ℕ} (G : MGraph n m) (f : Fin m → ℝ) (S : Finset (Fin n)) :
    (∑ v ∈ S, bdryR G f v) =
      ∑ e : Fin m, ((if G.h e ∈ S then f e else 0) - (if G.t e ∈ S then f e else 0)) := by
  unfold bdryR
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

private lemma sum_bdry_univ {n m : ℕ} (G : MGraph n m) (f : Fin m → ℤ) :
    (∑ v : Fin n, bdry G f v) = 0 := by
  rw [sum_bdry_subset]
  simp

private lemma abs_sum_bdryR_le_cut {n m : ℕ} (G : MGraph n m) (u : Fin m → ℝ) (S : Finset (Fin n)) :
    |∑ v ∈ S, bdryR G u v| ≤ ∑ e ∈ cutEdges G S, |u e| := by
  rw [sum_bdryR_subset]
  have hrew : (∑ e : Fin m, ((if G.h e ∈ S then u e else 0) - (if G.t e ∈ S then u e else 0))) =
      ∑ e ∈ cutEdges G S, ((if G.h e ∈ S then u e else 0) - (if G.t e ∈ S then u e else 0)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at he
    by_cases ht : G.t e ∈ S
    · have hh : G.h e ∈ S := he.mp ht
      simp [ht, hh]
    · have hh : G.h e ∉ S := fun h => ht (he.mpr h)
      simp [ht, hh]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e he
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  by_cases ht : G.t e ∈ S
  · have hh : G.h e ∉ S := fun h => he (by simp [ht, h])
    simp [ht, hh]
  · have hh : G.h e ∈ S := by
      by_contra h
      exact he (by simp [ht, h])
    simp [ht, hh]

private lemma sum_deg_subset {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) :
    (∑ v ∈ S, deg G v) = 2 * (innerEdges G S).card + (cutEdges G S).card := by
  have h1 : ∀ v : Fin n, deg G v =
      ∑ e : Fin m, ((if G.h e = v then (1 : ℕ) else 0) + (if G.t e = v then 1 else 0)) := by
    intro v
    unfold deg
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have hne := G.loopless e
    by_cases ht : G.t e = v <;> by_cases hh : G.h e = v
    · exact absurd (ht.trans hh.symm) hne
    · simp [ht, hh]
    · simp [ht, hh]
    · simp [ht, hh]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : (∑ e : Fin m, ∑ v ∈ S, ((if G.h e = v then (1 : ℕ) else 0) + (if G.t e = v then 1 else 0))) =
      ∑ e : Fin m, ((if G.h e ∈ S then (1 : ℕ) else 0) + (if G.t e ∈ S then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [h2]
  have h3 : 2 * (innerEdges G S).card + (cutEdges G S).card =
      ∑ e : Fin m, (2 * (if G.t e ∈ S ∧ G.h e ∈ S then (1 : ℕ) else 0) +
        (if (G.t e ∈ S) ≠ (G.h e ∈ S) then 1 else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, innerEdges, cutEdges,
      Finset.card_filter, Finset.card_filter]
  rw [h3]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S <;> simp [ht, hh]

private lemma orientBdry_eq_two_outdeg_sub_deg {n m : ℕ} (G : MGraph n m)
    (o : Fin m → Bool) (v : Fin n) :
    orientBdry G o v = 2 * (outdeg G o v : ℤ) - (deg G v : ℤ) := by
  unfold orientBdry bdry outdeg deg
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hne := G.loopless e
  cases ho : o e <;> by_cases ht : G.t e = v <;> by_cases hh : G.h e = v
  · exact absurd (ht.trans hh.symm) hne
  · simp [ht, hh]
  · simp [ht, hh]
  · simp [ht, hh]
  · exact absurd (ht.trans hh.symm) hne
  · simp [ht, hh]
  · simp [ht, hh]
  · simp [ht, hh]

private lemma sum_outdeg_univ {n m : ℕ} (G : MGraph n m) (o : Fin m → Bool) :
    (∑ v : Fin n, outdeg G o v) = m := by
  have h1 : ∀ v : Fin n, outdeg G o v =
      ∑ e : Fin m, if (if o e then G.h e else G.t e) = v then (1 : ℕ) else 0 := by
    intro v
    unfold outdeg
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    cases o e <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp

private lemma cutEdges_compl {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) :
    cutEdges G Sᶜ = cutEdges G S := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S <;> simp [ht, hh]

private lemma sum_compl_eq_neg {n : ℕ} {η : Fin n → ℤ} (hsum : (∑ v : Fin n, η v) = 0)
    (S : Finset (Fin n)) : (∑ v ∈ Sᶜ, η v) = -(∑ v ∈ S, η v) := by
  have h := Finset.sum_add_sum_compl S η
  linarith

private lemma hakimi_all_cuts {n m : ℕ} (G : MGraph n m) (η : Fin n → ℤ)
    (hsum : (∑ v : Fin n, η v) = 0)
    (hpar : ∀ v : Fin n, 2 ∣ ((deg G v : ℤ) + η v))
    (hcut : ∀ S : Finset (Fin n), |∑ v ∈ S, η v| ≤ (cutEdges G S).card) :
    ∃ o : Fin m → Bool, ∀ v : Fin n, orientBdry G o v = η v := by
  let b : Fin n → ℤ := fun v => ((deg G v : ℤ) + η v) / 2
  have hb2 : ∀ v, 2 * b v = (deg G v : ℤ) + η v := fun v => Int.mul_ediv_cancel' (hpar v)
  have hb_sum : (∑ v : Fin n, b v) = (m : ℤ) := by
    have h2 : 2 * ∑ v : Fin n, b v = ∑ v : Fin n, ((deg G v : ℤ) + η v) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; exact hb2 v
    rw [Finset.sum_add_distrib, hsum, add_zero] at h2
    have hdeg := sum_deg_subset G Finset.univ
    have hc0 : (cutEdges G Finset.univ).card = 0 := by simp [cutEdges]
    have hi : (innerEdges G Finset.univ).card = m := by simp [innerEdges]
    rw [hc0, hi, add_zero] at hdeg
    have hdegZ : (∑ v : Fin n, (deg G v : ℤ)) = 2 * (m : ℤ) := by exact_mod_cast hdeg
    linarith
  have hb_sub : ∀ S : Finset (Fin n), ((innerEdges G S).card : ℤ) ≤ ∑ v ∈ S, b v := by
    intro S
    have h2 : 2 * ∑ v ∈ S, b v = (∑ v ∈ S, (deg G v : ℤ)) + ∑ v ∈ S, η v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _; exact hb2 v
    have hdeg := sum_deg_subset G S
    have hdegZ : (∑ v ∈ S, (deg G v : ℤ)) = 2 * (innerEdges G S).card + (cutEdges G S).card := by
      exact_mod_cast hdeg
    have hc := (abs_le.mp (hcut S)).1
    linarith
  let Φ : (Fin m → Bool) → ℕ := fun o => ∑ v : Fin n, ((outdeg G o v : ℤ) - b v).toNat
  obtain ⟨o, _, hmin⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  -- Show outdeg G o v <= b v for all v
  have hle : ∀ v : Fin n, (outdeg G o v : ℤ) ≤ b v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    -- Directed step: e goes from +1-end u to -1-end v
    let dirEdge (e : Fin m) (u v : Fin n) : Prop :=
      (o e = true ∧ G.h e = u ∧ G.t e = v) ∨ (o e = false ∧ G.t e = u ∧ G.h e = v)
    let dirAdj (u v : Fin n) : Prop := ∃ e : Fin m, dirEdge e u v
    let R : Finset (Fin n) := Finset.univ.filter fun w => Relation.ReflTransGen dirAdj s w
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    -- Every edge whose +1-end is in R also has its -1-end in R
    have hclosed : ∀ e : Fin m, (if o e then G.h e else G.t e) ∈ R →
        (if o e then G.t e else G.h e) ∈ R := by
      intro e he
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      refine Relation.ReflTransGen.tail he ⟨e, ?_⟩
      cases ho : o e
      · right; simp [ho] at he ⊢
      · left; simp [ho] at he ⊢
    -- Hence ∑ v ∈ R, outdeg G o v <= (innerEdges G R).card
    have houtR : (∑ v ∈ R, outdeg G o v) ≤ (innerEdges G R).card := by
      have h1 : ∀ v : Fin n, outdeg G o v =
          ∑ e : Fin m, if (if o e then G.h e else G.t e) = v then (1 : ℕ) else 0 := by
        intro v; unfold outdeg; rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro e _; cases o e <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : (∑ e : Fin m, ∑ v ∈ R, if (if o e then G.h e else G.t e) = v then (1 : ℕ) else 0) =
          ∑ e : Fin m, if (if o e then G.h e else G.t e) ∈ R then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl; intro e _; simp
      rw [h2, innerEdges, Finset.card_filter]
      apply Finset.sum_le_sum
      intro e _
      by_cases h1e : (if o e then G.h e else G.t e) ∈ R
      · have h2e := hclosed e h1e
        cases ho : o e <;> simp [ho] at h1e h2e ⊢ <;> simp [h1e, h2e]
      · simp [h1e]
    -- Therefore some t ∈ R has outdeg G o t < b t
    have hex_t : ∃ t ∈ R, (outdeg G o t : ℤ) < b t := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ v ∈ R, b v < ∑ v ∈ R, (outdeg G o v : ℤ) :=
        Finset.sum_lt_sum (fun v hv => hall v hv) ⟨s, hsR, hs⟩
      have houtRZ : (∑ v ∈ R, (outdeg G o v : ℤ)) ≤ (innerEdges G R).card := by
        exact_mod_cast houtR
      linarith [hb_sub R]
    obtain ⟨t, htR, ht_lt⟩ := hex_t
    -- Take a minimal directed path from s to t (encoded as list of edges)
    let IsDirPath : Fin n → Fin n → List (Fin m) → Prop :=
      fun u w p => List.IsChain (fun e1 e2 =>
        (if o e1 then G.t e1 else G.h e1) = (if o e2 then G.h e2 else G.t e2)) p ∧
        match p with
        | [] => u = w
        | e :: es => (if o e then G.h e else G.t e) = u ∧
            (if o ((e :: es).getLast (List.cons_ne_nil e es)) then G.t ((e :: es).getLast (List.cons_ne_nil e es))
              else G.h ((e :: es).getLast (List.cons_ne_nil e es))) = w
    have hpath_all : ∀ w : Fin n, Relation.ReflTransGen dirAdj s w → ∃ p : List (Fin m), IsDirPath s w p := by
      intro w hreach
      induction hreach with
      | refl => exact ⟨[], List.IsChain.nil, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨p, hp_ch, hp_end⟩ := ih
        obtain ⟨e, he⟩ := hbc
        have he_u : (if o e then G.h e else G.t e) = b := by rcases he with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
        have he_v : (if o e then G.t e else G.h e) = c := by rcases he with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> simp [h1, h3]
        refine ⟨p ++ [e], ?_, ?_⟩
        · cases p with
          | nil => exact List.IsChain.singleton e
          | cons e0 es =>
            rw [List.isChain_append]
            refine ⟨hp_ch, List.IsChain.singleton e, ?_⟩
            intro x hx y hy
            simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil e0 es), Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy
            exact hp_end.2.trans he_u.symm
        · cases p with
          | nil =>
            dsimp only [List.nil_append, List.getLast_singleton]
            exact ⟨by rw [hp_end]; exact he_u, he_v⟩
          | cons e0 es =>
            exact ⟨hp_end.1, by simpa using he_v⟩
    have hpath_ex : ∃ p : List (Fin m), IsDirPath s t p :=
      hpath_all t (Finset.mem_filter.mp htR).2
    -- Minimal-length path has Nodup edges (in fact, even simpler: flip edges of a minimal-length path!)
    let P (k : ℕ) : Prop := ∃ p : List (Fin m), p.length = k ∧ IsDirPath s t p
    have hPex : ∃ k, P k := by obtain ⟨p, hp⟩ := hpath_ex; exact ⟨p.length, p, rfl, hp⟩
    obtain ⟨p, hp_len, hp_ch, hp_end⟩ := Nat.find_spec hPex
    have hp_min : ∀ q : List (Fin m), IsDirPath s t q → p.length ≤ q.length := by
      intro q hq; rw [hp_len]; exact Nat.find_min' hPex ⟨q, rfl, hq⟩
    have hst : s ≠ t := fun h => by subst h; linarith
    have hp_ne : p ≠ [] := by intro h; subst h; exact hst hp_end
    have hp_head : (if o (p.head hp_ne) then G.h (p.head hp_ne) else G.t (p.head hp_ne)) = s := by
      cases p with
      | nil => exact absurd rfl hp_ne
      | cons a as => exact hp_end.1
    have hp_last : (if o (p.getLast hp_ne) then G.t (p.getLast hp_ne) else G.h (p.getLast hp_ne)) = t := by
      cases p with
      | nil => exact absurd rfl hp_ne
      | cons a as => exact hp_end.2
    -- Prove p.Nodup (if e appears twice, shortcut strictly shortens p!)
    have hp_nodup : p.Nodup := by
      by_contra hdup
      rw [List.nodup_iff_injective_getElem] at hdup
      unfold Function.Injective at hdup
      push Not at hdup
      obtain ⟨i, j, hij_val, hij_ne⟩ := hdup
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij_val.symm hij_ne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hij_ne (Fin.ext h.symm)))
      -- Delete slice [i, j): q = p.take i ++ p.drop j has strictly smaller length and is a valid IsDirPath s t q!
      let q : List (Fin m) := p.take i.1 ++ p.drop j.1
      have hq_lt : q.length < p.length := by
        simp [q, List.length_append, List.length_take, List.length_drop]
        omega
      have hq_ok : IsDirPath s t q := by
        have hch_take : (p.take i.1).IsChain _ := hp_ch.take i.1
        have hch_drop : (p.drop j.1).IsChain _ := hp_ch.drop j.1
        have hdrop_ne : p.drop j.1 ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hdrop_head : (p.drop j.1).head hdrop_ne = p[j.1] := by
          rw [List.head_drop]
        have hq_ch : q.IsChain (fun e1 e2 =>
            (if o e1 then G.t e1 else G.h e1) = (if o e2 then G.h e2 else G.t e2)) := by
          rw [List.isChain_append]
          refine ⟨hch_take, hch_drop, ?_⟩
          intro x hx y hy
          cases hi0 : i.1 with
          | zero => simp [hi0] at hx
          | succ k =>
            have hk_lt : k < p.length := by omega
            have htake_ne : p.take (k + 1) ≠ [] := by simp [List.take_eq_nil_iff]; omega
            rw [hi0, List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
            rw [List.head?_eq_some_head hdrop_ne, Option.mem_def, Option.some.injEq] at hy
            have hx_eq : x = p[k] := by
              rw [← hx, List.getLast_eq_getElem]
              simp [List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ p.length)]
            have hy_eq : y = p[k + 1] := by
              rw [← hy, hdrop_head, ← hij_val]; congr 1
            rw [hx_eq, hy_eq]
            exact List.isChain_iff_getElem.mp hp_ch k (by omega)
        refine ⟨hq_ch, ?_⟩
        cases hq_eq : q with
        | nil =>
          have : q.length = 0 := by rw [hq_eq]; rfl
          simp [q, List.length_append, List.length_take, List.length_drop] at this
          omega
        | cons e0 es =>
          have hfirst : (if o e0 then G.h e0 else G.t e0) = s := by
            have he0 : e0 = q.head (by rw [hq_eq]; exact List.cons_ne_nil _ _) := by simp [hq_eq]
            rw [he0]
            cases hi0 : i.1 with
            | zero =>
              have hq1 : q = p.drop j.1 := by simp [q, hi0]
              have hhd : q.head (by rw [hq_eq]; exact List.cons_ne_nil _ _) = p[j.1] := by
                simpa [hq1] using hdrop_head
              rw [hhd, ← hij_val]
              have hp0 : p[i.1] = p.head hp_ne := by simp [hi0, List.head_eq_getElem]
              rw [hp0]; exact hp_head
            | succ k =>
              have htake_ne : p.take i.1 ≠ [] := by simp [List.take_eq_nil_iff, hi0]; omega
              have hhd : q.head (by rw [hq_eq]; exact List.cons_ne_nil _ _) = p.head hp_ne := by
                simp only [q, List.head_append_of_ne_nil htake_ne, List.head_take]
              rw [hhd]; exact hp_head
          have hlast : (if o ((e0 :: es).getLast (List.cons_ne_nil _ _)) then
              G.t ((e0 :: es).getLast (List.cons_ne_nil _ _))
              else G.h ((e0 :: es).getLast (List.cons_ne_nil _ _))) = t := by
            have hgl : (e0 :: es).getLast (List.cons_ne_nil _ _) = p.getLast hp_ne := by
              have h1 : (e0 :: es).getLast (List.cons_ne_nil _ _) =
                  q.getLast (by rw [hq_eq]; exact List.cons_ne_nil _ _) := by simp [hq_eq]
              rw [h1]
              simp only [q, List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop]
            rw [hgl]; exact hp_last
          exact ⟨hfirst, hlast⟩
      exact absurd (hp_min q hq_ok) (not_le_of_gt hq_lt)
    -- Flip orientation along p: o' e = if e ∈ p then !(o e) else o e
    let o' : Fin m → Bool := fun e => if e ∈ p then !(o e) else o e
    -- Compute outdeg G o' v - outdeg G o v via telescoping sum along p!
    have hdiff : ∀ v : Fin n, (outdeg G o' v : ℤ) - (outdeg G o v : ℤ) =
        (if t = v then (1 : ℤ) else 0) - (if s = v then 1 else 0) := by
      intro v
      have hout_eq : ∀ o1 : Fin m → Bool, (outdeg G o1 v : ℤ) =
          ∑ e : Fin m, if (if o1 e then G.h e else G.t e) = v then (1 : ℤ) else 0 := by
        intro o1; unfold outdeg; rw [Finset.card_filter]; push_cast
        apply Finset.sum_congr rfl; intro e _; cases o1 e <;> simp
      rw [hout_eq o', hout_eq o, ← Finset.sum_sub_distrib]
      have hsub_p : (∑ e : Fin m, ((if (if o' e then G.h e else G.t e) = v then (1 : ℤ) else 0) -
          (if (if o e then G.h e else G.t e) = v then 1 else 0))) =
          ∑ e ∈ p.toFinset, ((if (if o e then G.t e else G.h e) = v then (1 : ℤ) else 0) -
            (if (if o e then G.h e else G.t e) = v then 1 else 0)) := by
        rw [← Finset.sum_subset (Finset.subset_univ p.toFinset)]
        · apply Finset.sum_congr rfl
          intro e he
          have hep : e ∈ p := List.mem_toFinset.mp he
          simp only [o', if_pos hep]
          cases o e <;> simp
        · intro e _ he
          have hep : e ∉ p := fun h => he (List.mem_toFinset.mpr h)
          simp [o', hep]
      rw [hsub_p, List.sum_toFinset _ hp_nodup]
      -- Telescope along p!
      have htelesc : ∀ (u w : Fin n) (l : List (Fin m)), l ≠ [] → IsDirPath u w l →
          (l.map fun e => (if (if o e then G.t e else G.h e) = v then (1 : ℤ) else 0) -
            (if (if o e then G.h e else G.t e) = v then 1 else 0)).sum =
          (if w = v then (1 : ℤ) else 0) - (if u = v then 1 else 0) := by
        intro u w l hl hlp
        induction l generalizing u with
        | nil => exact absurd rfl hl
        | cons e es ih =>
          rcases hlp with ⟨hch, hu, hw⟩
          cases es with
          | nil =>
            change (if o e then G.t e else G.h e) = w at hw
            simp [hu, hw]
          | cons e2 es2 =>
            have hlink : (if o e then G.t e else G.h e) = (if o e2 then G.h e2 else G.t e2) :=
              (List.isChain_cons_cons.mp hch).1
            have hih := ih (if o e2 then G.h e2 else G.t e2) (List.cons_ne_nil _ _)
              ⟨(List.isChain_cons_cons.mp hch).2, rfl, by simpa using hw⟩
            have hstep : ((e :: e2 :: es2).map fun e => (if (if o e then G.t e else G.h e) = v then (1 : ℤ) else 0) -
                (if (if o e then G.h e else G.t e) = v then 1 else 0)).sum =
                ((if (if o e then G.t e else G.h e) = v then (1 : ℤ) else 0) -
                  (if (if o e then G.h e else G.t e) = v then 1 else 0)) +
                ((e2 :: es2).map fun e => (if (if o e then G.t e else G.h e) = v then (1 : ℤ) else 0) -
                  (if (if o e then G.h e else G.t e) = v then 1 else 0)).sum := rfl
            rw [hstep, hih, hu, hlink]
            ring
      exact htelesc s t p hp_ne ⟨hp_ch, hp_end⟩
    -- Therefore Φ o' < Φ o, contradicting hmin!
    have hPhi_lt : Φ o' < Φ o := by
      apply Finset.sum_lt_sum
      · intro v _
        have hd := hdiff v
        by_cases hvs : s = v
        · subst hvs
          have hts : t ≠ s := hst.symm
          simp [hts] at hd
          omega
        · by_cases hvt : t = v
          · subst hvt
            simp [hvs] at hd
            omega
          · simp [hvs, hvt] at hd
            omega
      · refine ⟨s, Finset.mem_univ s, ?_⟩
        have hd := hdiff s
        have hts : t ≠ s := hst.symm
        simp [hts] at hd
        omega
    exact absurd (hmin o' (Finset.mem_univ o')) (not_le_of_gt hPhi_lt)
  -- Since ∑ outdeg = m = ∑ b and outdeg <= b, equality holds everywhere!
  have heq_all : ∀ v : Fin n, (outdeg G o v : ℤ) = b v := by
    by_contra hne
    push Not at hne
    obtain ⟨v0, hv0⟩ := hne
    have hlt : ∑ v : Fin n, (outdeg G o v : ℤ) < ∑ v : Fin n, b v :=
      Finset.sum_lt_sum (fun v _ => hle v) ⟨v0, Finset.mem_univ v0, lt_of_le_of_ne (hle v0) hv0⟩
    have hout_sum : (∑ v : Fin n, (outdeg G o v : ℤ)) = (m : ℤ) := by exact_mod_cast sum_outdeg_univ G o
    linarith
  refine ⟨o, fun v => ?_⟩
  rw [orientBdry_eq_two_outdeg_sub_deg, heq_all v, hb2 v]
  ring

private lemma bond_reduction {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G)
    (η : Fin n → ℤ) (hsum : (∑ v : Fin n, η v) = 0)
    (hbond : ∀ S : Finset (Fin n), IsBond G S → |∑ v ∈ S, η v| ≤ (cutEdges G S).card) :
    ∀ S : Finset (Fin n), |∑ v ∈ S, η v| ≤ (cutEdges G S).card := by
  by_contra hnot
  push Not at hnot
  -- Helper: any violating set contains a connected violating set (take minimal-card violating set!)
  have hex_conn : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ IsConnOn G S ∧
      ((cutEdges G S).card : ℤ) < |∑ v ∈ S, η v| := by
    let bad := Finset.univ.filter fun S : Finset (Fin n) => ((cutEdges G S).card : ℤ) < |∑ v ∈ S, η v|
    have hbad_ne : bad.Nonempty := by obtain ⟨S, hS⟩ := hnot; exact ⟨S, by simp [bad, hS]⟩
    obtain ⟨S, hSbad, hSmin⟩ := Finset.exists_min_image bad Finset.card hbad_ne
    have hSlt : ((cutEdges G S).card : ℤ) < |∑ v ∈ S, η v| := (Finset.mem_filter.mp hSbad).2
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp [cutEdges] at hSlt
    have hSnu : S ≠ Finset.univ := by
      intro h; subst h; simp [cutEdges, hsum] at hSlt
    refine ⟨S, hSne, hSnu, ⟨hSne, ?_⟩, hSlt⟩
    intro A hAne hAss
    by_contra hno0
    have hno : ∀ e : Fin m, ¬(G.t e ∈ A ∧ G.h e ∈ S \ A) ∧ ¬(G.h e ∈ A ∧ G.t e ∈ S \ A) :=
      fun e => not_or.mp (not_exists.mp hno0 e)
    let B : Finset (Fin n) := S \ A
    have hBne : B.Nonempty := by
      obtain ⟨x, hxS, hxA⟩ := Finset.exists_of_ssubset hAss
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩
    have hdisj : Disjoint A B := disjoint_sdiff_self_right
    have hunion : A ∪ B = S := Finset.union_sdiff_of_subset hAss.subset
    have hAcard : A.card < S.card := Finset.card_lt_card hAss
    have hBcard : B.card < S.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hAss.subset
      have h2 : 0 < A.card := Finset.card_pos.mpr hAne
      change (S \ A).card < S.card; omega
    have hAnbad : |∑ v ∈ A, η v| ≤ (cutEdges G A).card := by
      by_contra h; push Not at h
      exact absurd (hSmin A (by simp [bad, h])) (not_le_of_gt hAcard)
    have hBnbad : |∑ v ∈ B, η v| ≤ (cutEdges G B).card := by
      by_contra h; push Not at h
      exact absurd (hSmin B (by simp [bad, h])) (not_le_of_gt hBcard)
    have hcut_disj : Disjoint (cutEdges G A) (cutEdges G B) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
      by_cases htA : G.t e ∈ A
      · have hhA : G.h e ∉ A := fun h => heA (by simp [htA, h])
        have htB : G.t e ∉ B := Finset.disjoint_left.mp hdisj htA
        have hhB : G.h e ∈ B := by by_contra h; exact heB (by simp [htB, h])
        exact (hno e).1 ⟨htA, hhB⟩
      · have hhA : G.h e ∈ A := by by_contra h; exact heA (by simp [htA, h])
        have hhB : G.h e ∉ B := Finset.disjoint_left.mp hdisj hhA
        have htB : G.t e ∈ B := by by_contra h; exact heB (by simp [hhB, h])
        exact (hno e).2 ⟨hhA, htB⟩
    have hcut_eq : cutEdges G S = cutEdges G A ∪ cutEdges G B := by
      ext e
      simp only [cutEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hunion,
        Finset.mem_union]
      constructor
      · intro he
        by_cases htA : G.t e ∈ A
        · have hhS : G.h e ∉ A ∧ G.h e ∉ B := by
            by_contra h; push Not at h
            rcases em (G.h e ∈ A) with h1 | h1
            · exact he (by simp [htA, h1])
            · exact he (by simp [htA, h h1])
          left; simp [htA, hhS.1]
        · by_cases htB : G.t e ∈ B
          · have hhS : G.h e ∉ A ∧ G.h e ∉ B := by
              by_contra h; push Not at h
              rcases em (G.h e ∈ A) with h1 | h1
              · exact he (by simp [htB, h1])
              · exact he (by simp [htB, h h1])
            right; simp [htB, hhS.2]
          · have hhS : G.h e ∈ A ∨ G.h e ∈ B := by
              by_contra h; push Not at h; exact he (by simp [htA, htB, h.1, h.2])
            rcases hhS with h1 | h1
            · left; simp [htA, h1]
            · right; simp [htB, h1]
      · rintro (heA | heB)
        · by_cases htA : G.t e ∈ A
          · have hhA : G.h e ∉ A := fun h => heA (by simp [htA, h])
            have hhB : G.h e ∉ B := fun h => (hno e).1 ⟨htA, h⟩
            simp [htA, hhA, hhB]
          · have hhA : G.h e ∈ A := by by_contra h; exact heA (by simp [htA, h])
            have htB : G.t e ∉ B := fun h => (hno e).2 ⟨hhA, h⟩
            simp [htA, htB, hhA]
        · by_cases htB : G.t e ∈ B
          · have hhB : G.h e ∉ B := fun h => heB (by simp [htB, h])
            have hhA : G.h e ∉ A := fun h => (hno e).2 ⟨h, htB⟩
            simp [htB, hhA, hhB]
          · have hhB : G.h e ∈ B := by by_contra h; exact heB (by simp [htB, h])
            have htA : G.t e ∉ A := fun h => (hno e).1 ⟨h, hhB⟩
            simp [htA, htB, hhB]
    have hsum_eq : (∑ v ∈ S, η v) = (∑ v ∈ A, η v) + (∑ v ∈ B, η v) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hcard_eq : (cutEdges G S).card = (cutEdges G A).card + (cutEdges G B).card := by
      rw [hcut_eq, Finset.card_union_of_disjoint hcut_disj]
    have htri := abs_add_le (∑ v ∈ A, η v) (∑ v ∈ B, η v)
    rw [hsum_eq] at hSlt
    linarith [show ((cutEdges G S).card : ℤ) = ((cutEdges G A).card : ℤ) + ((cutEdges G B).card : ℤ) by exact_mod_cast hcard_eq]
  -- Now let badC be subsets T ⊆ Sᶜ with NO edges between T and Sᶜ \ T and |η(T)| > |δ(T)|!
  obtain ⟨S, hSne, hSnu, hSconn, hSlt⟩ := hex_conn
  let noCross (T : Finset (Fin n)) : Prop :=
    ∀ e : Fin m, ¬ (G.t e ∈ T ∧ G.h e ∈ Sᶜ \ T) ∧ ¬ (G.h e ∈ T ∧ G.t e ∈ Sᶜ \ T)
  let badC := (Sᶜ.powerset).filter fun T => noCross T ∧ ((cutEdges G T).card : ℤ) < |∑ v ∈ T, η v|
  have hScompl_bad : Sᶜ ∈ badC := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, ?_, ?_⟩
    · intro e; simp
    · rw [cutEdges_compl, sum_compl_eq_neg hsum, abs_neg]; exact hSlt
  obtain ⟨C, hCbad, hCmin⟩ := Finset.exists_min_image badC Finset.card ⟨Sᶜ, hScompl_bad⟩
  have hCsub : C ⊆ Sᶜ := Finset.mem_powerset.mp (Finset.mem_filter.mp hCbad).1
  have hCnc : noCross C := (Finset.mem_filter.mp hCbad).2.1
  have hClt : ((cutEdges G C).card : ℤ) < |∑ v ∈ C, η v| := (Finset.mem_filter.mp hCbad).2.2
  have hCne : C.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp [cutEdges] at hClt
  have hCnu : C ≠ Finset.univ := by
    intro h; subst h; simp [cutEdges, hsum] at hClt
  have hCconn : IsConnOn G C := by
    refine ⟨hCne, fun A hAne hAss => ?_⟩
    by_contra hno0
    have hno : ∀ e : Fin m, ¬(G.t e ∈ A ∧ G.h e ∈ C \ A) ∧ ¬(G.h e ∈ A ∧ G.t e ∈ C \ A) :=
      fun e => not_or.mp (not_exists.mp hno0 e)
    let B : Finset (Fin n) := C \ A
    have hdisj : Disjoint A B := disjoint_sdiff_self_right
    have hunion : A ∪ B = C := Finset.union_sdiff_of_subset hAss.subset
    have hAcard : A.card < C.card := Finset.card_lt_card hAss
    have hBcard : B.card < C.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hAss.subset
      have h2 : 0 < A.card := Finset.card_pos.mpr hAne
      change (C \ A).card < C.card; omega
    have hAnc : noCross A := by
      intro e
      constructor
      · rintro ⟨htA, hh⟩
        have hhSc : G.h e ∈ Sᶜ := (Finset.mem_sdiff.mp hh).1
        have hhA : G.h e ∉ A := (Finset.mem_sdiff.mp hh).2
        by_cases hhC : G.h e ∈ C
        · exact (hno e).1 ⟨htA, Finset.mem_sdiff.mpr ⟨hhC, hhA⟩⟩
        · exact (hCnc e).1 ⟨hAss.subset htA, Finset.mem_sdiff.mpr ⟨hhSc, hhC⟩⟩
      · rintro ⟨hhA, ht⟩
        have htSc : G.t e ∈ Sᶜ := (Finset.mem_sdiff.mp ht).1
        have htA : G.t e ∉ A := (Finset.mem_sdiff.mp ht).2
        by_cases htC : G.t e ∈ C
        · exact (hno e).2 ⟨hhA, Finset.mem_sdiff.mpr ⟨htC, htA⟩⟩
        · exact (hCnc e).2 ⟨hAss.subset hhA, Finset.mem_sdiff.mpr ⟨htSc, htC⟩⟩
    have hBnc : noCross B := by
      intro e
      constructor
      · rintro ⟨htB, hh⟩
        have hhSc : G.h e ∈ Sᶜ := (Finset.mem_sdiff.mp hh).1
        have hhB : G.h e ∉ B := (Finset.mem_sdiff.mp hh).2
        by_cases hhC : G.h e ∈ C
        · have hhA : G.h e ∈ A := by by_contra h; exact hhB (Finset.mem_sdiff.mpr ⟨hhC, h⟩)
          exact (hno e).2 ⟨hhA, htB⟩
        · exact (hCnc e).1 ⟨Finset.sdiff_subset htB, Finset.mem_sdiff.mpr ⟨hhSc, hhC⟩⟩
      · rintro ⟨hhB, ht⟩
        have htSc : G.t e ∈ Sᶜ := (Finset.mem_sdiff.mp ht).1
        have htB : G.t e ∉ B := (Finset.mem_sdiff.mp ht).2
        by_cases htC : G.t e ∈ C
        · have htA : G.t e ∈ A := by by_contra h; exact htB (Finset.mem_sdiff.mpr ⟨htC, h⟩)
          exact (hno e).1 ⟨htA, hhB⟩
        · exact (hCnc e).2 ⟨Finset.sdiff_subset hhB, Finset.mem_sdiff.mpr ⟨htSc, htC⟩⟩
    have hAnbad : |∑ v ∈ A, η v| ≤ (cutEdges G A).card := by
      by_contra h; push Not at h
      have hAm : A ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hAss.subset.trans hCsub), hAnc, h⟩
      exact absurd (hCmin A hAm) (not_le_of_gt hAcard)
    have hBnbad : |∑ v ∈ B, η v| ≤ (cutEdges G B).card := by
      by_contra h; push Not at h
      have hBm : B ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hCsub), hBnc, h⟩
      exact absurd (hCmin B hBm) (not_le_of_gt hBcard)
    have hcut_disj : Disjoint (cutEdges G A) (cutEdges G B) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
      by_cases htA : G.t e ∈ A
      · have hhA : G.h e ∉ A := fun h => heA (by simp [htA, h])
        have htB : G.t e ∉ B := Finset.disjoint_left.mp hdisj htA
        have hhB : G.h e ∈ B := by by_contra h; exact heB (by simp [htB, h])
        exact (hno e).1 ⟨htA, hhB⟩
      · have hhA : G.h e ∈ A := by by_contra h; exact heA (by simp [htA, h])
        have hhB : G.h e ∉ B := Finset.disjoint_left.mp hdisj hhA
        have htB : G.t e ∈ B := by by_contra h; exact heB (by simp [hhB, h])
        exact (hno e).2 ⟨hhA, htB⟩
    have hcut_eq : cutEdges G C = cutEdges G A ∪ cutEdges G B := by
      ext e
      simp only [cutEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hunion,
        Finset.mem_union]
      constructor
      · intro he
        by_cases htA : G.t e ∈ A
        · have hhS : G.h e ∉ A ∧ G.h e ∉ B := by
            by_contra h; push Not at h
            rcases em (G.h e ∈ A) with h1 | h1
            · exact he (by simp [htA, h1])
            · exact he (by simp [htA, h h1])
          left; simp [htA, hhS.1]
        · by_cases htB : G.t e ∈ B
          · have hhS : G.h e ∉ A ∧ G.h e ∉ B := by
              by_contra h; push Not at h
              rcases em (G.h e ∈ A) with h1 | h1
              · exact he (by simp [htB, h1])
              · exact he (by simp [htB, h h1])
            right; simp [htB, hhS.2]
          · have hhS : G.h e ∈ A ∨ G.h e ∈ B := by
              by_contra h; push Not at h; exact he (by simp [htA, htB, h.1, h.2])
            rcases hhS with h1 | h1
            · left; simp [htA, h1]
            · right; simp [htB, h1]
      · rintro (heA | heB)
        · by_cases htA : G.t e ∈ A
          · have hhA : G.h e ∉ A := fun h => heA (by simp [htA, h])
            have hhB : G.h e ∉ B := fun h => (hno e).1 ⟨htA, h⟩
            simp [htA, hhA, hhB]
          · have hhA : G.h e ∈ A := by by_contra h; exact heA (by simp [htA, h])
            have htB : G.t e ∉ B := fun h => (hno e).2 ⟨hhA, h⟩
            simp [htA, htB, hhA]
        · by_cases htB : G.t e ∈ B
          · have hhB : G.h e ∉ B := fun h => heB (by simp [htB, h])
            have hhA : G.h e ∉ A := fun h => (hno e).2 ⟨h, htB⟩
            simp [htB, hhA, hhB]
          · have hhB : G.h e ∈ B := by by_contra h; exact heB (by simp [htB, h])
            have htA : G.t e ∉ A := fun h => (hno e).1 ⟨h, hhB⟩
            simp [htA, htB, hhB]
    have hsum_eq : (∑ v ∈ C, η v) = (∑ v ∈ A, η v) + (∑ v ∈ B, η v) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hcard_eq : (cutEdges G C).card = (cutEdges G A).card + (cutEdges G B).card := by
      rw [hcut_eq, Finset.card_union_of_disjoint hcut_disj]
    have htri := abs_add_le (∑ v ∈ A, η v) (∑ v ∈ B, η v)
    rw [hsum_eq] at hClt
    linarith [show ((cutEdges G C).card : ℤ) = ((cutEdges G A).card : ℤ) + ((cutEdges G B).card : ℤ) by exact_mod_cast hcard_eq]
  -- Now prove Cᶜ is connected!
  have hCc_ne : Cᶜ.Nonempty := by
    obtain ⟨s0, hs0⟩ := hSne
    exact ⟨s0, Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp (hCsub h)) hs0⟩
  have hSsubCc : S ⊆ Cᶜ := by
    intro v hv; exact Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp (hCsub h)) hv
  have hCc_conn : IsConnOn G Cᶜ := by
    refine ⟨hCc_ne, fun A hAne hAss => ?_⟩
    by_cases hAS : (A ∩ S).Nonempty
    · by_cases hSA : S ⊆ A
      · -- Case 2: S ⊆ A, so B = Cᶜ \ A ⊆ Sᶜ \ C is nonempty!
        let B : Finset (Fin n) := Cᶜ \ A
        have hBne : B.Nonempty := by
          obtain ⟨x, hxCc, hxA⟩ := Finset.exists_of_ssubset hAss
          exact ⟨x, Finset.mem_sdiff.mpr ⟨hxCc, hxA⟩⟩
        have hBnu : B ≠ Finset.univ := by
          intro h; obtain ⟨s0, hs0⟩ := hSne
          have : s0 ∈ B := h ▸ Finset.mem_univ s0
          exact (Finset.mem_sdiff.mp this).2 (hSA hs0)
        obtain ⟨e, he⟩ := hconn.2 B hBne hBnu
        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hBsub : B ⊆ Sᶜ \ C := by
          intro v hv
          have hvCc : v ∈ Cᶜ := (Finset.mem_sdiff.mp hv).1
          have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (fun h => hvA (hSA h)), Finset.mem_compl.mp hvCc⟩
        refine ⟨e, ?_⟩
        by_cases htB : G.t e ∈ B
        · have hhB : G.h e ∉ B := fun h => he (by simp [htB, h])
          have hhC : G.h e ∉ C := fun h => (hCnc e).2 ⟨h, hBsub htB⟩
          have hhA : G.h e ∈ A := by
            by_contra h; exact hhB (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hhC, h⟩)
          right; exact ⟨hhA, htB⟩
        · have hhB : G.h e ∈ B := by by_contra h; exact he (by simp [htB, h])
          have htC : G.t e ∉ C := fun h => (hCnc e).1 ⟨h, hBsub hhB⟩
          have htA : G.t e ∈ A := by
            by_contra h; exact htB (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htC, h⟩)
          left; exact ⟨htA, hhB⟩
      · -- Case 1: A ∩ S is a proper nonempty subset of S -> use connectivity of S!
        have hss : A ∩ S ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hSA (h ▸ Finset.inter_subset_left)⟩
        obtain ⟨e, he⟩ := hSconn.2 (A ∩ S) hAS hss
        refine ⟨e, ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hSsubCc (Finset.mem_sdiff.mp h2).1, ?_⟩⟩
          intro hA; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hA, (Finset.mem_sdiff.mp h2).1⟩)
        · right
          refine ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hSsubCc (Finset.mem_sdiff.mp h2).1, ?_⟩⟩
          intro hA; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hA, (Finset.mem_sdiff.mp h2).1⟩)
    · -- Case 3: A ∩ S = ∅, so A ⊆ Sᶜ \ C!
      rw [Finset.not_nonempty_iff_eq_empty] at hAS
      have hAsub : A ⊆ Sᶜ \ C := by
        intro v hv
        have hvCc : v ∈ Cᶜ := hAss.subset hv
        have hvS : v ∉ S := fun h => by
          have : v ∈ A ∩ S := Finset.mem_inter.mpr ⟨hv, h⟩
          rw [hAS] at this; exact Finset.notMem_empty v this
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvS, Finset.mem_compl.mp hvCc⟩
      have hAnu : A ≠ Finset.univ := by
        intro h; obtain ⟨s0, hs0⟩ := hSne
        have : s0 ∈ A := h ▸ Finset.mem_univ s0
        exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hAsub this)).1) hs0
      obtain ⟨e, he⟩ := hconn.2 A hAne hAnu
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨e, ?_⟩
      by_cases htA : G.t e ∈ A
      · have hhA : G.h e ∉ A := fun h => he (by simp [htA, h])
        have hhC : G.h e ∉ C := fun h => (hCnc e).2 ⟨h, hAsub htA⟩
        left; exact ⟨htA, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hhC, hhA⟩⟩
      · have hhA : G.h e ∈ A := by by_contra h; exact he (by simp [htA, h])
        have htC : G.t e ∉ C := fun h => (hCnc e).1 ⟨h, hAsub hhA⟩
        right; exact ⟨hhA, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htC, htA⟩⟩
  have hCbond : IsBond G C := ⟨hCne, hCnu, hCconn, hCc_conn⟩
  linarith [hbond C hCbond]

private lemma hakimi_bonds {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G)
    (η : Fin n → ℤ) (hsum : (∑ v : Fin n, η v) = 0)
    (hpar : ∀ v : Fin n, 2 ∣ ((deg G v : ℤ) + η v))
    (hbond : ∀ S : Finset (Fin n), IsBond G S → |∑ v ∈ S, η v| ≤ (cutEdges G S).card) :
    ∃ o : Fin m → Bool, ∀ v : Fin n, orientBdry G o v = η v :=
  hakimi_all_cuts G η hsum hpar (bond_reduction G hconn η hsum hbond)

private lemma lift_from_z3Connected_subgraph {n m : ℕ} (G : MGraph n m)
    (hdel : ∀ e : Fin m, ∃ o : Fin m → Bool, ∀ w : Fin n,
      (3 : ℤ) ∣ ∑ i : Fin m, ((if G.h i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0) -
        (if G.t i = w then (if e = i then 0 else if o i then (1 : ℤ) else -1) else 0)))
    {k r : ℕ} (Vsub : Fin k ↪ Fin n) (Esub : Fin r ↪ Fin m) (hr : 0 < r)
    (Q : MGraph k r)
    (ht : ∀ j : Fin r, G.t (Esub j) = Vsub (Q.t j))
    (hh : ∀ j : Fin r, G.h (Esub j) = Vsub (Q.h j))
    (hQ : Z3Connected Q) :
    ∃ o : Fin m → Bool, ∀ w : Fin n, (3 : ℤ) ∣ orientBdry G o w := by
  let e0 : Fin m := Esub ⟨0, hr⟩
  obtain ⟨o0, ho0⟩ := hdel e0
  let f0 : Fin m → ℤ := fun i => if e0 = i then 0 else if o0 i then 1 else -1
  let Eset : Finset (Fin m) := Finset.univ.image Esub
  let f_out : Fin m → ℤ := fun i => if i ∈ Eset then 0 else f0 i
  let f_in : Fin m → ℤ := fun i => if i ∈ Eset then f0 i else 0
  have hf_add : ∀ i, f0 i = f_in i + f_out i := fun i => by dsimp [f_in, f_out]; split_ifs <;> ring
  have hbdry_add : ∀ w, bdry G f0 w = bdry G f_in w + bdry G f_out w := by
    intro w; unfold bdry; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [hf_add i]; split_ifs <;> ring
  -- Residual boundary β on Fin k: β v = (bdry G f_in (Vsub v) : ZMod 3)
  let β : Fin k → ZMod 3 := fun v => (bdry G f_in (Vsub v) : ZMod 3)
  have hβ_sum : (∑ v : Fin k, β v) = 0 := by
    have hZ : (∑ v : Fin k, bdry G f_in (Vsub v)) = 0 := by
      have h1 : (∑ v : Fin k, bdry G f_in (Vsub v)) = ∑ w ∈ Finset.univ.image Vsub, bdry G f_in w := by
        rw [Finset.sum_image (fun a _ b _ h => Vsub.injective h)]
      rw [h1, sum_bdry_subset]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ Eset
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have h1' : G.h (Esub j) ∈ Finset.univ.image Vsub := by rw [hh j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2' : G.t (Esub j) ∈ Finset.univ.image Vsub := by rw [ht j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp [h1', h2']
      · simp [f_in, hi]
    have hcast : ((∑ v : Fin k, bdry G f_in (Vsub v) : ℤ) : ZMod 3) = (0 : ZMod 3) := by rw [hZ]; simp
    simpa [β] using hcast
  obtain ⟨oQ, hoQ⟩ := hQ β hβ_sum
  -- Glue oQ on Eset and o0 outside Eset
  let o' : Fin m → Bool := fun i =>
    if hi : i ∈ Eset then oQ (Classical.choose (Finset.mem_image.mp hi)) else o0 i
  have ho'_in : ∀ j : Fin r, o' (Esub j) = oQ j := by
    intro j
    have hj : Esub j ∈ Eset := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    dsimp only [o']
    rw [dif_pos hj]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hj)).2
    rw [Esub.injective hspec]
  have ho'_out : ∀ i : Fin m, i ∉ Eset → o' i = o0 i := fun i hi => dif_neg hi
  have he0_in : e0 ∈ Eset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨o', fun w => ?_⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsplit : orientBdry G o' w =
      (∑ i ∈ Eset, ((if G.h i = w then (if o' i then (1 : ℤ) else -1) else 0) -
        (if G.t i = w then (if o' i then (1 : ℤ) else -1) else 0))) + bdry G f_out w := by
    unfold orientBdry bdry
    rw [← Finset.sum_add_sum_compl Eset]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ Esetᶜ)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hni : i ∉ Eset := Finset.mem_compl.mp hi
      have hne0 : e0 ≠ i := fun h => hni (h ▸ he0_in)
      simp [f_out, f0, hni, hne0, ho'_out i hni]
    · intro i _ hi
      have hii : i ∈ Eset := by by_contra h; exact hi (Finset.mem_compl.mpr h)
      simp [f_out, hii]
  rw [hsplit]
  by_cases hw : w ∈ Finset.univ.image Vsub
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    have hQsum : (∑ i ∈ Eset, ((if G.h i = Vsub v then (if o' i then (1 : ℤ) else -1) else 0) -
        (if G.t i = Vsub v then (if o' i then (1 : ℤ) else -1) else 0))) = orientBdry Q oQ v := by
      rw [Finset.sum_image (fun a _ b _ h => Esub.injective h)]
      unfold orientBdry bdry
      apply Finset.sum_congr rfl
      intro j _
      simp only [hh j, ht j, ho'_in j, Vsub.injective.eq_iff]
    rw [hQsum]
    push_cast
    rw [hoQ v]
    dsimp [β]
    rw [← Int.cast_add, ← hbdry_add (Vsub v), ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ho0 (Vsub v)
  · have hQzero : (∑ i ∈ Eset, ((if G.h i = w then (if o' i then (1 : ℤ) else -1) else 0) -
        (if G.t i = w then (if o' i then (1 : ℤ) else -1) else 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have h1' : G.h (Esub j) ≠ w := fun h => hw (by rw [← h, hh j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h2' : G.t (Esub j) ≠ w := fun h => hw (by rw [← h, ht j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [h1', h2']
    have hInZero : bdry G f_in w = 0 := by
      unfold bdry
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ Eset
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have h1' : G.h (Esub j) ≠ w := fun h => hw (by rw [← h, hh j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h2' : G.t (Esub j) ≠ w := fun h => hw (by rw [← h, ht j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        simp [h1', h2']
      · simp [f_in, hi]
    rw [hQzero, zero_add]
    have heq : bdry G f_out w = bdry G f0 w := by linarith [hbdry_add w]
    rw [heq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ho0 w

-- ### Part 2A: Spanning Trees, Integer Routing, Fundamental Cycle Basis, and Min-Weight Tree Bound

private def ConnectsWith {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ A : Finset (Fin n), A.Nonempty → A ⊂ S →
    ∃ e ∈ T, (G.t e ∈ A ∧ G.h e ∈ S \ A) ∨ (G.h e ∈ A ∧ G.t e ∈ S \ A)

private def IsSpanTree {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m)) : Prop :=
  ConnectsWith G T Finset.univ ∧ T.card + 1 = n

private lemma exists_min_connecting {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n))
    (hS : IsConnOn G S) :
    ∃ T ⊆ innerEdges G S, ConnectsWith G T S ∧ T.card + 1 = S.card := by
  let ok : Finset (Finset (Fin m)) :=
    (innerEdges G S).powerset.filter fun T => ConnectsWith G T S
  have hok_ne : ok.Nonempty := by
    refine ⟨innerEdges G S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hS.1, ?_⟩⟩
    intro A hAne hAss
    obtain ⟨e, he⟩ := hS.2 A hAne hAss
    refine ⟨e, ?_, he⟩
    simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hAss.subset h1, (Finset.mem_sdiff.mp h2).1⟩
    · exact ⟨(Finset.mem_sdiff.mp h2).1, hAss.subset h1⟩
  obtain ⟨T, hTok, hTmin⟩ := Finset.exists_min_image ok Finset.card hok_ne
  have hTsub : T ⊆ innerEdges G S := Finset.mem_powerset.mp (Finset.mem_filter.mp hTok).1
  have hTconn : ConnectsWith G T S := (Finset.mem_filter.mp hTok).2
  -- Prove T.card + 1 = S.card by induction on F ⊆ T: adding edges to S one by one reduces component count!
  -- Actually: for any subset F ⊆ innerEdges G S, let comp(F) be the number of equivalence classes of S under reachability in F!
  -- Minimality of T means removing ANY e ∈ T disconnects S (so T has no cycles => T.card + 1 = S.card)!
  -- Even simpler: prove by strong induction on S.card that ANY minimal connecting T ⊆ innerEdges G S has T.card + 1 = S.card!
  suffices hcard : ∀ k : ℕ, ∀ (U : Finset (Fin n)) (F : Finset (Fin m)),
      U.card = k → F ⊆ innerEdges G U → ConnectsWith G F U →
      (∀ F' ⊂ F, ¬ ConnectsWith G F' U) → F.card + 1 = U.card by
    refine ⟨T, hTsub, hTconn, hcard S.card S T rfl hTsub hTconn ?_⟩
    intro F' hF'ss hF'c
    have hF'ok : F' ∈ ok := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hF'ss.subset.trans hTsub), hF'c⟩
    exact absurd (hTmin F' hF'ok) (not_le_of_gt (Finset.card_lt_card hF'ss))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U F hUk hFsub hFconn hFmin
    by_cases hk1 : k ≤ 1
    · have hU1 : U.card = 1 := by have := Finset.card_pos.mpr hFconn.1; omega
      have hF0 : F = ∅ := by
        by_contra hne
        obtain ⟨e, heF⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have heU := hFsub heF
        simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU1
        exact G.loopless e (by rw [Finset.mem_singleton.mp heU.1, Finset.mem_singleton.mp heU.2])
      simp [hF0, hU1]
    · push Not at hk1
      have hFne : F.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        obtain ⟨u, hu⟩ := hFconn.1
        have hss : ({u} : Finset (Fin n)) ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hu, fun h => by rw [← h] at hUk; simp at hUk; omega⟩
        obtain ⟨e, heF, _⟩ := hFconn.2 {u} (Finset.singleton_nonempty u) hss
        rw [hem] at heF; exact Finset.notMem_empty e heF
      obtain ⟨e, heF⟩ := hFne
      let F1 : Finset (Fin m) := F.erase e
      have hF1ss : F1 ⊂ F := Finset.erase_ssubset heF
      have hnot : ¬ ConnectsWith G F1 U := hFmin F1 hF1ss
      unfold ConnectsWith at hnot
      have hnot2 : ∃ A : Finset (Fin n), A.Nonempty ∧ A ⊂ U ∧ ∀ i ∈ F1, ¬(G.t i ∈ A ∧ G.h i ∈ U \ A) ∧ ¬(G.h i ∈ A ∧ G.t i ∈ U \ A) := by
        by_contra hall; apply hnot; refine ⟨hFconn.1, fun A hAne hAss => ?_⟩
        by_contra hnone; apply hall; exact ⟨A, hAne, hAss, fun i hi => not_or.mp (fun h => hnone ⟨i, hi, h⟩)⟩
      obtain ⟨A, hAne, hAss, hno⟩ := hnot2
      let B : Finset (Fin n) := U \ A
      have hBne : B.Nonempty := by
        obtain ⟨x, hxU, hxA⟩ := Finset.exists_of_ssubset hAss
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩⟩
      have hdisj : Disjoint A B := disjoint_sdiff_self_right
      have hunion : A ∪ B = U := Finset.union_sdiff_of_subset hAss.subset
      -- Every edge of F1 lies either in innerEdges G A or in innerEdges G B!
      let FA : Finset (Fin m) := F1.filter fun i => G.t i ∈ A ∧ G.h i ∈ A
      let FB : Finset (Fin m) := F1.filter fun i => G.t i ∈ B ∧ G.h i ∈ B
      have hFA_sub : FA ⊆ innerEdges G A := fun i hi => by
        have := (Finset.mem_filter.mp hi).2; simp [innerEdges, this]
      have hFB_sub : FB ⊆ innerEdges G B := fun i hi => by
        have := (Finset.mem_filter.mp hi).2; simp [innerEdges, this]
      have hFAB_disj : Disjoint FA FB := by
        rw [Finset.disjoint_left]; intro i hiA hiB
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hiA).2.1 (Finset.mem_filter.mp hiB).2.1
      have hFAB_eq : FA ∪ FB = F1 := by
        ext i
        simp only [FA, FB, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hiF1
          have hiU := hFsub (Finset.mem_of_mem_erase hiF1)
          simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
          by_cases htA : G.t i ∈ A
          · left; refine ⟨hiF1, htA, ?_⟩
            by_contra hhA
            exact (hno i hiF1).1 ⟨htA, Finset.mem_sdiff.mpr ⟨hiU.2, hhA⟩⟩
          · right; refine ⟨hiF1, Finset.mem_sdiff.mpr ⟨hiU.1, htA⟩, ?_⟩
            by_contra hhB
            have hhA : G.h i ∈ A := by by_contra h; exact hhB (Finset.mem_sdiff.mpr ⟨hiU.2, h⟩)
            exact (hno i hiF1).2 ⟨hhA, Finset.mem_sdiff.mpr ⟨hiU.1, htA⟩⟩
      -- Note e MUST cross between A and B (since F connects U and F1 has no edge between A and B)
      have he_cross : (G.t e ∈ A ∧ G.h e ∈ B) ∨ (G.h e ∈ A ∧ G.t e ∈ B) := by
        obtain ⟨e', he'F, he'c⟩ := hFconn.2 A hAne hAss
        by_cases h' : e' = e
        · subst h'; exact he'c
        · have he'1 : e' ∈ F1 := Finset.mem_erase.mpr ⟨h', he'F⟩
          rcases he'c with h1 | h2
          · exact absurd h1 (hno e' he'1).1
          · exact absurd h2 (hno e' he'1).2
      -- FA connects A (if X ⊂ A has no edge in FA to A \ X, then either X or A \ X avoids e's A-end, giving cut in F!)
      have hFA_conn : ConnectsWith G FA A := by
        refine ⟨hAne, fun X hXne hXss => ?_⟩
        by_contra hnoX0; have hnoX : ∀ i ∈ FA, ¬(G.t i ∈ X ∧ G.h i ∈ A \ X) ∧ ¬(G.h i ∈ X ∧ G.t i ∈ A \ X) := fun i hi => not_or.mp (fun h => hnoX0 ⟨i, hi, h⟩)
        let Y : Finset (Fin n) := A \ X
        have hYne : Y.Nonempty := by
          obtain ⟨y, hyA, hyX⟩ := Finset.exists_of_ssubset hXss
          exact ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyX⟩⟩
        -- One of X, Y does NOT contain the A-endpoint of e!
        have heA : (G.t e ∈ A ∧ G.h e ∉ A) ∨ (G.h e ∈ A ∧ G.t e ∉ A) := by
          rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1, (Finset.mem_sdiff.mp h2).2⟩
          · right; exact ⟨h1, (Finset.mem_sdiff.mp h2).2⟩
        have hcut_U : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ A →
            (∀ i ∈ FA, ¬(G.t i ∈ Z ∧ G.h i ∈ A \ Z) ∧ ¬(G.h i ∈ Z ∧ G.t i ∈ A \ Z)) →
            (G.t e ∉ Z ∧ G.h e ∉ Z) → False := by
          intro Z hZne hZss hnoZ heZ
          have hZssU : Z ⊂ U := hZss.trans hAss
          obtain ⟨i, hiF, hic⟩ := hFconn.2 Z hZne hZssU
          by_cases hie : i = e
          · subst hie
            rcases hic with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact heZ.1 h1
            · exact heZ.2 h1
          · have hiF1 : i ∈ F1 := Finset.mem_erase.mpr ⟨hie, hiF⟩
            have hiU := hFsub hiF
            simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hhA : G.h i ∈ A := by
                by_contra h; exact (hno i hiF1).1 ⟨hZss.subset h1, Finset.mem_sdiff.mpr ⟨hiU.2, h⟩⟩
              have hiFA : i ∈ FA := Finset.mem_filter.mpr ⟨hiF1, hZss.subset h1, hhA⟩
              exact (hnoZ i hiFA).1 ⟨h1, Finset.mem_sdiff.mpr ⟨hhA, (Finset.mem_sdiff.mp h2).2⟩⟩
            · have htA : G.t i ∈ A := by
                by_contra h; exact (hno i hiF1).2 ⟨hZss.subset h1, Finset.mem_sdiff.mpr ⟨hiU.1, h⟩⟩
              have hiFA : i ∈ FA := Finset.mem_filter.mpr ⟨hiF1, htA, hZss.subset h1⟩
              exact (hnoZ i hiFA).2 ⟨h1, Finset.mem_sdiff.mpr ⟨htA, (Finset.mem_sdiff.mp h2).2⟩⟩
        by_cases hteX : G.t e ∈ X ∨ G.h e ∈ X
        · -- Then e has NO endpoint in Y = A \ X!
          have heY : G.t e ∉ Y ∧ G.h e ∉ Y := by
            rcases heA with ⟨htA, hhA⟩ | ⟨hhA, htA⟩
            · rcases hteX with htX | hhX
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 htX, fun h => hhA (Finset.mem_sdiff.mp h).1⟩
              · exact absurd (hXss.subset hhX) hhA
            · rcases hteX with htX | hhX
              · exact absurd (hXss.subset htX) htA
              · exact ⟨fun h => htA (Finset.mem_sdiff.mp h).1, fun h => (Finset.mem_sdiff.mp h).2 hhX⟩
          have hYss : Y ⊂ A := Finset.sdiff_ssubset hXss.subset hXne
          refine hcut_U Y hYne hYss ?_ heY
          intro i hiFA
          have hAY : A \ Y = X := Finset.sdiff_sdiff_eq_self hXss.subset
          rw [hAY]
          exact ⟨fun ⟨h1, h2⟩ => (hnoX i hiFA).2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => (hnoX i hiFA).1 ⟨h2, h1⟩⟩
        · push Not at hteX
          exact hcut_U X hXne hXss hnoX hteX
      -- Symmetrically FB connects B!
      have hFB_conn : ConnectsWith G FB B := by
        refine ⟨hBne, fun X hXne hXss => ?_⟩
        by_contra hnoX0; have hnoX : ∀ i ∈ FB, ¬(G.t i ∈ X ∧ G.h i ∈ B \ X) ∧ ¬(G.h i ∈ X ∧ G.t i ∈ B \ X) := fun i hi => not_or.mp (fun h => hnoX0 ⟨i, hi, h⟩)
        let Y : Finset (Fin n) := B \ X
        have hYne : Y.Nonempty := by
          obtain ⟨y, hyB, hyX⟩ := Finset.exists_of_ssubset hXss
          exact ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyX⟩⟩
        have heB : (G.t e ∈ B ∧ G.h e ∉ B) ∨ (G.h e ∈ B ∧ G.t e ∉ B) := by
          rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨h2, Finset.disjoint_left.mp hdisj h1⟩
          · left; exact ⟨h2, Finset.disjoint_left.mp hdisj h1⟩
        have hBssU : B ⊂ U := Finset.sdiff_ssubset hAss.subset hAne
        have hcut_U : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ B →
            (∀ i ∈ FB, ¬(G.t i ∈ Z ∧ G.h i ∈ B \ Z) ∧ ¬(G.h i ∈ Z ∧ G.t i ∈ B \ Z)) →
            (G.t e ∉ Z ∧ G.h e ∉ Z) → False := by
          intro Z hZne hZss hnoZ heZ
          have hZssU : Z ⊂ U := hZss.trans hBssU
          obtain ⟨i, hiF, hic⟩ := hFconn.2 Z hZne hZssU
          by_cases hie : i = e
          · subst hie
            rcases hic with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact heZ.1 h1
            · exact heZ.2 h1
          · have hiF1 : i ∈ F1 := Finset.mem_erase.mpr ⟨hie, hiF⟩
            have hiU := hFsub hiF
            simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hhB : G.h i ∈ B := by
                by_contra h
                have hhA : G.h i ∈ A := by by_contra hA; exact h (Finset.mem_sdiff.mpr ⟨hiU.2, hA⟩)
                exact (hno i hiF1).2 ⟨hhA, hZss.subset h1⟩
              have hiFB : i ∈ FB := Finset.mem_filter.mpr ⟨hiF1, hZss.subset h1, hhB⟩
              exact (hnoZ i hiFB).1 ⟨h1, Finset.mem_sdiff.mpr ⟨hhB, (Finset.mem_sdiff.mp h2).2⟩⟩
            · have htB : G.t i ∈ B := by
                by_contra h
                have htA : G.t i ∈ A := by by_contra hA; exact h (Finset.mem_sdiff.mpr ⟨hiU.1, hA⟩)
                exact (hno i hiF1).1 ⟨htA, hZss.subset h1⟩
              have hiFB : i ∈ FB := Finset.mem_filter.mpr ⟨hiF1, htB, hZss.subset h1⟩
              exact (hnoZ i hiFB).2 ⟨h1, Finset.mem_sdiff.mpr ⟨htB, (Finset.mem_sdiff.mp h2).2⟩⟩
        by_cases hteX : G.t e ∈ X ∨ G.h e ∈ X
        · have heY : G.t e ∉ Y ∧ G.h e ∉ Y := by
            rcases heB with ⟨htB, hhB⟩ | ⟨hhB, htB⟩
            · rcases hteX with htX | hhX
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 htX, fun h => hhB (Finset.mem_sdiff.mp h).1⟩
              · exact absurd (hXss.subset hhX) hhB
            · rcases hteX with htX | hhX
              · exact absurd (hXss.subset htX) htB
              · exact ⟨fun h => htB (Finset.mem_sdiff.mp h).1, fun h => (Finset.mem_sdiff.mp h).2 hhX⟩
          have hYss : Y ⊂ B := Finset.sdiff_ssubset hXss.subset hXne
          refine hcut_U Y hYne hYss ?_ heY
          intro i hiFB
          have hBY : B \ Y = X := Finset.sdiff_sdiff_eq_self hXss.subset
          rw [hBY]
          exact ⟨fun ⟨h1, h2⟩ => (hnoX i hiFB).2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => (hnoX i hiFB).1 ⟨h2, h1⟩⟩
        · push Not at hteX
          exact hcut_U X hXne hXss hnoX hteX
      -- Minimality of FA on A and FB on B (if F' ⊂ FA connects A, then insert e (F' ∪ FB) ⊂ F connects U!)
      have hFA_min : ∀ F' ⊂ FA, ¬ ConnectsWith G F' A := by
        intro F' hF'ss hF'c
        let G' : Finset (Fin m) := insert e (F' ∪ FB)
        have hG'ss : G' ⊂ F := by
          have hsub : G' ⊆ F := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact heF
            · rcases Finset.mem_union.mp hi' with h1 | h2
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF'ss.subset h1)).1
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1
          obtain ⟨x, hxFA, hxF'⟩ := Finset.exists_of_ssubset hF'ss
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
          have hxG' : x ∈ G' := heq.symm ▸ Finset.mem_of_mem_erase (Finset.mem_filter.mp hxFA).1
          rcases Finset.mem_insert.mp hxG' with rfl | hx'
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hxFA).1).1 rfl
          · rcases Finset.mem_union.mp hx' with h1 | h2
            · exact hxF' h1
            · exact Finset.disjoint_left.mp hFAB_disj hxFA h2
        refine hFmin G' hG'ss ⟨hFconn.1, fun Z hZne hZss => ?_⟩
        by_cases hZA : (Z ∩ A).Nonempty ∧ ¬ A ⊆ Z
        · have hss1 : Z ∩ A ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZA.2 (h ▸ Finset.inter_subset_left)⟩
          obtain ⟨i, hiF', hic⟩ := hF'c.2 (Z ∩ A) hZA.1 hss1
          refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left _ hiF'), ?_⟩
          rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
        · by_cases hZB : (Z ∩ B).Nonempty ∧ ¬ B ⊆ Z
          · have hss1 : Z ∩ B ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZB.2 (h ▸ Finset.inter_subset_left)⟩
            obtain ⟨i, hiFB, hic⟩ := hFB_conn.2 (Z ∩ B) hZB.1 hss1
            refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hiFB), ?_⟩
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · -- Then Z must equal A or B, so e crosses!
            have hZeq : Z = A ∨ Z = B := by
              push Not at hZA hZB
              by_cases h1 : (Z ∩ A).Nonempty
              · left
                have hAZ := hZA h1
                have hZBe : ¬ (Z ∩ B).Nonempty := by
                  intro h2; have hBZ := hZB h2
                  have hUZ : U ⊆ Z := by rw [← hunion]; exact Finset.union_subset hAZ hBZ
                  exact hZss.ne (Finset.Subset.antisymm hZss.subset hUZ)
                rw [Finset.not_nonempty_iff_eq_empty] at hZBe
                exact Finset.Subset.antisymm (fun x hx => by
                  have hxU := hZss.subset hx
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exact hxA
                  · exfalso; have : x ∈ Z ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩; rw [hZBe] at this; exact Finset.notMem_empty x this) hAZ
              · right
                rw [Finset.not_nonempty_iff_eq_empty] at h1
                have h2 : (Z ∩ B).Nonempty := by
                  obtain ⟨x, hxZ⟩ := hZne
                  have hxU := hZss.subset hxZ
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hxZ, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                  · exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, hxB⟩⟩
                have hBZ := hZB h2
                exact Finset.Subset.antisymm (fun x hx => by
                  have hxU := hZss.subset hx
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                  · exact hxB) hBZ
            refine ⟨e, Finset.mem_insert_self e _, ?_⟩
            rcases hZeq with rfl | rfl
            · exact he_cross
            · have hUB : U \ B = A := Finset.sdiff_sdiff_eq_self hAss.subset
              rw [hUB]
              rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right; exact ⟨h2, h1⟩
              · left; exact ⟨h2, h1⟩
      have hFB_min : ∀ F' ⊂ FB, ¬ ConnectsWith G F' B := by
        intro F' hF'ss hF'c
        let G' : Finset (Fin m) := insert e (FA ∪ F')
        have hG'ss : G' ⊂ F := by
          have hsub : G' ⊆ F := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact heF
            · rcases Finset.mem_union.mp hi' with h1 | h2
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hF'ss.subset h2)).1
          obtain ⟨x, hxFB, hxF'⟩ := Finset.exists_of_ssubset hF'ss
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
          have hxG' : x ∈ G' := heq.symm ▸ Finset.mem_of_mem_erase (Finset.mem_filter.mp hxFB).1
          rcases Finset.mem_insert.mp hxG' with rfl | hx'
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hxFB).1).1 rfl
          · rcases Finset.mem_union.mp hx' with h1 | h2
            · exact Finset.disjoint_left.mp hFAB_disj h1 hxFB
            · exact hxF' h2
        refine hFmin G' hG'ss ⟨hFconn.1, fun Z hZne hZss => ?_⟩
        by_cases hZA : (Z ∩ A).Nonempty ∧ ¬ A ⊆ Z
        · have hss1 : Z ∩ A ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZA.2 (h ▸ Finset.inter_subset_left)⟩
          obtain ⟨i, hiFA, hic⟩ := hFA_conn.2 (Z ∩ A) hZA.1 hss1
          refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left _ hiFA), ?_⟩
          rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
        · by_cases hZB : (Z ∩ B).Nonempty ∧ ¬ B ⊆ Z
          · have hss1 : Z ∩ B ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZB.2 (h ▸ Finset.inter_subset_left)⟩
            obtain ⟨i, hiF', hic⟩ := hF'c.2 (Z ∩ B) hZB.1 hss1
            refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hiF'), ?_⟩
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · have hZeq : Z = A ∨ Z = B := by
              push Not at hZA hZB
              by_cases h1 : (Z ∩ A).Nonempty
              · left
                have hAZ := hZA h1
                have hZBe : ¬ (Z ∩ B).Nonempty := by
                  intro h2; have hBZ := hZB h2
                  have hUZ : U ⊆ Z := by rw [← hunion]; exact Finset.union_subset hAZ hBZ
                  exact hZss.ne (Finset.Subset.antisymm hZss.subset hUZ)
                rw [Finset.not_nonempty_iff_eq_empty] at hZBe
                exact Finset.Subset.antisymm (fun x hx => by
                  have hxU := hZss.subset hx
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exact hxA
                  · exfalso; have : x ∈ Z ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩; rw [hZBe] at this; exact Finset.notMem_empty x this) hAZ
              · right
                rw [Finset.not_nonempty_iff_eq_empty] at h1
                have h2 : (Z ∩ B).Nonempty := by
                  obtain ⟨x, hxZ⟩ := hZne
                  have hxU := hZss.subset hxZ
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hxZ, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                  · exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, hxB⟩⟩
                have hBZ := hZB h2
                exact Finset.Subset.antisymm (fun x hx => by
                  have hxU := hZss.subset hx
                  rw [← hunion, Finset.mem_union] at hxU
                  rcases hxU with hxA | hxB
                  · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                  · exact hxB) hBZ
            refine ⟨e, Finset.mem_insert_self e _, ?_⟩
            rcases hZeq with rfl | rfl
            · exact he_cross
            · have hUB : U \ B = A := Finset.sdiff_sdiff_eq_self hAss.subset
              rw [hUB]
              rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right; exact ⟨h2, h1⟩
              · left; exact ⟨h2, h1⟩
      have hA_lt : A.card < k := by rw [← hUk]; exact Finset.card_lt_card hAss
      have hB_lt : B.card < k := by
        have h1 := Finset.card_sdiff_add_card_eq_card hAss.subset
        have h2 := Finset.card_pos.mpr hAne
        change (U \ A).card < k; omega
      have hcA := ih A.card hA_lt A FA rfl hFA_sub hFA_conn hFA_min
      have hcB := ih B.card hB_lt B FB rfl hFB_sub hFB_conn hFB_min
      have hUcard : A.card + B.card = U.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hFcard : FA.card + FB.card + 1 = F.card := by
        rw [← Finset.card_union_of_disjoint hFAB_disj, hFAB_eq, Finset.card_erase_of_mem heF]
        have := Finset.card_pos.mpr ⟨e, heF⟩; omega
      omega

private lemma exists_spanTree {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G) :
    ∃ T : Finset (Fin m), IsSpanTree G T := by
  have hU : IsConnOn G Finset.univ := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hconn.1
    refine ⟨hne, fun A hAne hAss => ?_⟩
    obtain ⟨e, he⟩ := hconn.2 A hAne hAss.ne
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨e, ?_⟩
    by_cases htA : G.t e ∈ A
    · left; exact ⟨htA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => he (by simp [htA, h])⟩⟩
    · right; exact ⟨by by_contra h; exact he (by simp [htA, h]), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htA⟩⟩
  obtain ⟨T, _, hTc, hTcard⟩ := exists_min_connecting G Finset.univ hU
  exact ⟨T, hTc, by simpa using hTcard⟩

-- ### Part 2B: Leaf Peeling, Unique Tree Routing, Fundamental Cycle Basis, Min-Weight Tree Bound

private lemma connectsWith_card_ge {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (S : Finset (Fin n)) (hTsub : T ⊆ innerEdges G S) (hconn : ConnectsWith G T S) :
    S.card ≤ T.card + 1 := by
  let ok : Finset (Finset (Fin m)) := T.powerset.filter fun F => ConnectsWith G F S
  have hTmem : T ∈ ok := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hconn⟩
  obtain ⟨F, hFok, hFmin⟩ := Finset.exists_min_image ok Finset.card ⟨T, hTmem⟩
  have hFsubT : F ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hFok).1
  have hFc : ConnectsWith G F S := (Finset.mem_filter.mp hFok).2
  have hSconn : IsConnOn G S := ⟨hconn.1, fun A hAne hAss => by
    obtain ⟨e, _, he⟩ := hconn.2 A hAne hAss; exact ⟨e, he⟩⟩
  -- F is minimal connecting subset of innerEdges G S -> reuse same argument: wait, F is only minimal inside T,
  -- which STILL implies ∀ F' ⊂ F, ¬ ConnectsWith G F' S!
  -- Actually let's prove S.card <= F.card + 1 directly by peeling: or prove `min_connecting_card` directly!
  have hFmin' : ∀ F' ⊂ F, ¬ ConnectsWith G F' S := by
    intro F' hF'ss hF'c
    have hF'ok : F' ∈ ok := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hF'ss.subset.trans hFsubT), hF'c⟩
    exact absurd (hFmin F' hF'ok) (not_le_of_gt (Finset.card_lt_card hF'ss))
  -- Build a subgraph G' keeping only edges in F? Even simpler: induct on S.card using edge deletion!
  -- Wait: F.card + 1 = S.card follows from the EXACT same strong induction as in exists_min_connecting!
  suffices hcard : ∀ k : ℕ, ∀ (U : Finset (Fin n)) (K : Finset (Fin m)),
      U.card = k → K ⊆ innerEdges G U → ConnectsWith G K U →
      (∀ K' ⊂ K, ¬ ConnectsWith G K' U) → K.card + 1 = U.card by
    have hEq := hcard S.card S F rfl (hFsubT.trans hTsub) hFc hFmin'
    have hle := Finset.card_le_card hFsubT
    omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U K hUk hKsub hKconn hKmin
    by_cases hk1 : k ≤ 1
    · have hU1 : U.card = 1 := by have := Finset.card_pos.mpr hKconn.1; omega
      have hK0 : K = ∅ := by
        by_contra hne
        obtain ⟨e, heK⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have heU := hKsub heK
        simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU1
        exact G.loopless e (by rw [Finset.mem_singleton.mp heU.1, Finset.mem_singleton.mp heU.2])
      simp [hK0, hU1]
    · push Not at hk1
      have hKne : K.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        obtain ⟨u, hu⟩ := hKconn.1
        have hss : ({u} : Finset (Fin n)) ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hu, fun h => by rw [← h] at hUk; simp at hUk; omega⟩
        obtain ⟨e, heK, _⟩ := hKconn.2 {u} (Finset.singleton_nonempty u) hss
        rw [hem] at heK; exact Finset.notMem_empty e heK
      obtain ⟨e, heK⟩ := hKne
      let K1 := K.erase e
      have hnot := hKmin K1 (Finset.erase_ssubset heK)
      have hnot2 : ∃ A : Finset (Fin n), A.Nonempty ∧ A ⊂ U ∧ ∀ i ∈ K1, ¬(G.t i ∈ A ∧ G.h i ∈ U \ A) ∧ ¬(G.h i ∈ A ∧ G.t i ∈ U \ A) := by
        by_contra hall; apply hnot; refine ⟨hKconn.1, fun A hAne hAss => ?_⟩
        by_contra hnone; apply hall; exact ⟨A, hAne, hAss, fun i hi => not_or.mp (fun h => hnone ⟨i, hi, h⟩)⟩
      obtain ⟨A, hAne, hAss, hno⟩ := hnot2
      let B := U \ A
      have hBne : B.Nonempty := by
        obtain ⟨x, hxU, hxA⟩ := Finset.exists_of_ssubset hAss; exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩⟩
      have hdisj : Disjoint A B := disjoint_sdiff_self_right
      have hunion : A ∪ B = U := Finset.union_sdiff_of_subset hAss.subset
      let KA := K1.filter fun i => G.t i ∈ A ∧ G.h i ∈ A
      let KB := K1.filter fun i => G.t i ∈ B ∧ G.h i ∈ B
      have hKA_sub : KA ⊆ innerEdges G A := fun i hi => by simp [innerEdges, (Finset.mem_filter.mp hi).2]
      have hKB_sub : KB ⊆ innerEdges G B := fun i hi => by simp [innerEdges, (Finset.mem_filter.mp hi).2]
      have hKAB_disj : Disjoint KA KB := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hKAB_eq : KA ∪ KB = K1 := by
        ext i; simp only [KA, KB, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hi1
          have hiU := hKsub (Finset.mem_of_mem_erase hi1)
          simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
          by_cases htA : G.t i ∈ A
          · left; refine ⟨hi1, htA, by by_contra h; exact (hno i hi1).1 ⟨htA, Finset.mem_sdiff.mpr ⟨hiU.2, h⟩⟩⟩
          · right; refine ⟨hi1, Finset.mem_sdiff.mpr ⟨hiU.1, htA⟩, by
              by_contra h; have hhA : G.h i ∈ A := by by_contra hA; exact h (Finset.mem_sdiff.mpr ⟨hiU.2, hA⟩)
              exact (hno i hi1).2 ⟨hhA, Finset.mem_sdiff.mpr ⟨hiU.1, htA⟩⟩⟩
      have he_cross : (G.t e ∈ A ∧ G.h e ∈ B) ∨ (G.h e ∈ A ∧ G.t e ∈ B) := by
        obtain ⟨e', he'K, he'c⟩ := hKconn.2 A hAne hAss
        by_cases h' : e' = e
        · subst h'; exact he'c
        · have he'1 : e' ∈ K1 := Finset.mem_erase.mpr ⟨h', he'K⟩
          rcases he'c with h1 | h2
          · exact absurd h1 (hno e' he'1).1
          · exact absurd h2 (hno e' he'1).2
      have hKA_conn : ConnectsWith G KA A := by
        refine ⟨hAne, fun X hXne hXss => ?_⟩
        by_contra hnoX0; have hnoX : ∀ i ∈ KA, ¬(G.t i ∈ X ∧ G.h i ∈ A \ X) ∧ ¬(G.h i ∈ X ∧ G.t i ∈ A \ X) := fun i hi => not_or.mp (fun h => hnoX0 ⟨i, hi, h⟩)
        let Y := A \ X
        have hYne : Y.Nonempty := by obtain ⟨y, hyA, hyX⟩ := Finset.exists_of_ssubset hXss; exact ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyX⟩⟩
        have hcut : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ A →
            (∀ i ∈ KA, ¬(G.t i ∈ Z ∧ G.h i ∈ A \ Z) ∧ ¬(G.h i ∈ Z ∧ G.t i ∈ A \ Z)) →
            (G.t e ∉ Z ∧ G.h e ∉ Z) → False := by
          intro Z hZne hZss hnoZ heZ
          obtain ⟨i, hiK, hic⟩ := hKconn.2 Z hZne (hZss.trans hAss)
          by_cases hie : i = e
          · subst hie; rcases hic with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact heZ.1 h1; exact heZ.2 h1]
          · have hi1 : i ∈ K1 := Finset.mem_erase.mpr ⟨hie, hiK⟩
            have hiU := hKsub hiK; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hhA : G.h i ∈ A := by by_contra h; exact (hno i hi1).1 ⟨hZss.subset h1, Finset.mem_sdiff.mpr ⟨hiU.2, h⟩⟩
              exact (hnoZ i (Finset.mem_filter.mpr ⟨hi1, hZss.subset h1, hhA⟩)).1 ⟨h1, Finset.mem_sdiff.mpr ⟨hhA, (Finset.mem_sdiff.mp h2).2⟩⟩
            · have htA : G.t i ∈ A := by by_contra h; exact (hno i hi1).2 ⟨hZss.subset h1, Finset.mem_sdiff.mpr ⟨hiU.1, h⟩⟩
              exact (hnoZ i (Finset.mem_filter.mpr ⟨hi1, htA, hZss.subset h1⟩)).2 ⟨h1, Finset.mem_sdiff.mpr ⟨htA, (Finset.mem_sdiff.mp h2).2⟩⟩
        by_cases hteX : G.t e ∈ X ∨ G.h e ∈ X
        · have heY : G.t e ∉ Y ∧ G.h e ∉ Y := by
            rcases he_cross with ⟨htA, hhB⟩ | ⟨hhA, htB⟩
            · rcases hteX with htX | hhX
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 htX, fun h => (Finset.mem_sdiff.mp hhB).2 (Finset.mem_sdiff.mp h).1⟩
              · exact absurd (hXss.subset hhX) (Finset.mem_sdiff.mp hhB).2
            · rcases hteX with htX | hhX
              · exact absurd (hXss.subset htX) (Finset.mem_sdiff.mp htB).2
              · exact ⟨fun h => (Finset.mem_sdiff.mp htB).2 (Finset.mem_sdiff.mp h).1, fun h => (Finset.mem_sdiff.mp h).2 hhX⟩
          refine hcut Y hYne (Finset.sdiff_ssubset hXss.subset hXne) ?_ heY
          intro i hiKA; rw [Finset.sdiff_sdiff_eq_self hXss.subset]
          exact ⟨fun ⟨h1, h2⟩ => (hnoX i hiKA).2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => (hnoX i hiKA).1 ⟨h2, h1⟩⟩
        · push Not at hteX; exact hcut X hXne hXss hnoX hteX
      have hKB_conn : ConnectsWith G KB B := by
        refine ⟨hBne, fun X hXne hXss => ?_⟩
        by_contra hnoX0; have hnoX : ∀ i ∈ KB, ¬(G.t i ∈ X ∧ G.h i ∈ B \ X) ∧ ¬(G.h i ∈ X ∧ G.t i ∈ B \ X) := fun i hi => not_or.mp (fun h => hnoX0 ⟨i, hi, h⟩)
        let Y := B \ X
        have hYne : Y.Nonempty := by obtain ⟨y, hyB, hyX⟩ := Finset.exists_of_ssubset hXss; exact ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyX⟩⟩
        have hBssU : B ⊂ U := Finset.sdiff_ssubset hAss.subset hAne
        have hcut : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ B →
            (∀ i ∈ KB, ¬(G.t i ∈ Z ∧ G.h i ∈ B \ Z) ∧ ¬(G.h i ∈ Z ∧ G.t i ∈ B \ Z)) →
            (G.t e ∉ Z ∧ G.h e ∉ Z) → False := by
          intro Z hZne hZss hnoZ heZ
          obtain ⟨i, hiK, hic⟩ := hKconn.2 Z hZne (hZss.trans hBssU)
          by_cases hie : i = e
          · subst hie; rcases hic with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact heZ.1 h1; exact heZ.2 h1]
          · have hi1 : i ∈ K1 := Finset.mem_erase.mpr ⟨hie, hiK⟩
            have hiU := hKsub hiK; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hhB : G.h i ∈ B := by
                by_contra h; have hhA : G.h i ∈ A := by by_contra hA; exact h (Finset.mem_sdiff.mpr ⟨hiU.2, hA⟩)
                exact (hno i hi1).2 ⟨hhA, hZss.subset h1⟩
              exact (hnoZ i (Finset.mem_filter.mpr ⟨hi1, hZss.subset h1, hhB⟩)).1 ⟨h1, Finset.mem_sdiff.mpr ⟨hhB, (Finset.mem_sdiff.mp h2).2⟩⟩
            · have htB : G.t i ∈ B := by
                by_contra h; have htA : G.t i ∈ A := by by_contra hA; exact h (Finset.mem_sdiff.mpr ⟨hiU.1, hA⟩)
                exact (hno i hi1).1 ⟨htA, hZss.subset h1⟩
              exact (hnoZ i (Finset.mem_filter.mpr ⟨hi1, htB, hZss.subset h1⟩)).2 ⟨h1, Finset.mem_sdiff.mpr ⟨htB, (Finset.mem_sdiff.mp h2).2⟩⟩
        by_cases hteX : G.t e ∈ X ∨ G.h e ∈ X
        · have heY : G.t e ∉ Y ∧ G.h e ∉ Y := by
            rcases he_cross with ⟨htA, hhB⟩ | ⟨hhA, htB⟩
            · rcases hteX with htX | hhX
              · exact absurd (hXss.subset htX) (Finset.disjoint_left.mp hdisj htA)
              · exact ⟨fun h => (Finset.disjoint_left.mp hdisj htA) (Finset.mem_sdiff.mp h).1, fun h => (Finset.mem_sdiff.mp h).2 hhX⟩
            · rcases hteX with htX | hhX
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 htX, fun h => (Finset.disjoint_left.mp hdisj hhA) (Finset.mem_sdiff.mp h).1⟩
              · exact absurd (hXss.subset hhX) (Finset.disjoint_left.mp hdisj hhA)
          refine hcut Y hYne (Finset.sdiff_ssubset hXss.subset hXne) ?_ heY
          intro i hiKB; rw [Finset.sdiff_sdiff_eq_self hXss.subset]
          exact ⟨fun ⟨h1, h2⟩ => (hnoX i hiKB).2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => (hnoX i hiKB).1 ⟨h2, h1⟩⟩
        · push Not at hteX; exact hcut X hXne hXss hnoX hteX
      have hmin_side : ∀ (K' : Finset (Fin m)), (K' ⊂ KA → ¬ ConnectsWith G K' A) ∧ (K' ⊂ KB → ¬ ConnectsWith G K' B) := by
        intro K'
        constructor
        · intro hK'ss hK'c
          let G' := insert e (K' ∪ KB)
          have hG'ss : G' ⊂ K := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
            · rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact heK
              · rcases Finset.mem_union.mp hi' with h1 | h2
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hK'ss.subset h1)).1
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1
            · obtain ⟨x, hxKA, hxK'⟩ := Finset.exists_of_ssubset hK'ss
              have hxG' : x ∈ G' := heq.symm ▸ Finset.mem_of_mem_erase (Finset.mem_filter.mp hxKA).1
              rcases Finset.mem_insert.mp hxG' with rfl | hx'
              · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hxKA).1).1 rfl
              · rcases Finset.mem_union.mp hx' with h1 | h2
                · exact hxK' h1
                · exact Finset.disjoint_left.mp hKAB_disj hxKA h2
          refine hKmin G' hG'ss ⟨hKconn.1, fun Z hZne hZss => ?_⟩
          by_cases hZA : (Z ∩ A).Nonempty ∧ ¬ A ⊆ Z
          · obtain ⟨i, hi, hic⟩ := hK'c.2 (Z ∩ A) hZA.1 (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZA.2 (h ▸ Finset.inter_subset_left)⟩)
            refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left _ hi), ?_⟩
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · by_cases hZB : (Z ∩ B).Nonempty ∧ ¬ B ⊆ Z
            · obtain ⟨i, hi, hic⟩ := hKB_conn.2 (Z ∩ B) hZB.1 (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZB.2 (h ▸ Finset.inter_subset_left)⟩)
              refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hi), ?_⟩
              rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
              · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · push Not at hZA hZB
              have hZeq : Z = A ∨ Z = B := by
                by_cases h1 : (Z ∩ A).Nonempty
                · left
                  have hAZ := hZA h1
                  have hZBe : ¬ (Z ∩ B).Nonempty := fun h2 => hZss.ne (Finset.Subset.antisymm hZss.subset (by rw [← hunion]; exact Finset.union_subset hAZ (hZB h2)))
                  rw [Finset.not_nonempty_iff_eq_empty] at hZBe
                  exact Finset.Subset.antisymm (fun x hx => by
                    have hxU := hZss.subset hx; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB; · exact hxA
                    · exfalso; have : x ∈ Z ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩; rw [hZBe] at this; exact Finset.notMem_empty x this) hAZ
                · right
                  rw [Finset.not_nonempty_iff_eq_empty] at h1
                  have h2 : (Z ∩ B).Nonempty := by
                    obtain ⟨x, hxZ⟩ := hZne; have hxU := hZss.subset hxZ; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB
                    · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hxZ, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                    · exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, hxB⟩⟩
                  exact Finset.Subset.antisymm (fun x hx => by
                    have hxU := hZss.subset hx; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB
                    · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                    · exact hxB) (hZB h2)
              refine ⟨e, Finset.mem_insert_self e _, ?_⟩
              rcases hZeq with rfl | rfl
              · exact he_cross
              · rw [Finset.sdiff_sdiff_eq_self hAss.subset]; rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩
        · intro hK'ss hK'c
          let G' := insert e (KA ∪ K')
          have hG'ss : G' ⊂ K := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
            · rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact heK
              · rcases Finset.mem_union.mp hi' with h1 | h2
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hK'ss.subset h2)).1
            · obtain ⟨x, hxKB, hxK'⟩ := Finset.exists_of_ssubset hK'ss
              have hxG' : x ∈ G' := heq.symm ▸ Finset.mem_of_mem_erase (Finset.mem_filter.mp hxKB).1
              rcases Finset.mem_insert.mp hxG' with rfl | hx'
              · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hxKB).1).1 rfl
              · rcases Finset.mem_union.mp hx' with h1 | h2
                · exact Finset.disjoint_left.mp hKAB_disj h1 hxKB
                · exact hxK' h2
          refine hKmin G' hG'ss ⟨hKconn.1, fun Z hZne hZss => ?_⟩
          by_cases hZA : (Z ∩ A).Nonempty ∧ ¬ A ⊆ Z
          · obtain ⟨i, hi, hic⟩ := hKA_conn.2 (Z ∩ A) hZA.1 (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZA.2 (h ▸ Finset.inter_subset_left)⟩)
            refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left _ hi), ?_⟩
            rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨hAss.subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
          · by_cases hZB : (Z ∩ B).Nonempty ∧ ¬ B ⊆ Z
            · obtain ⟨i, hi, hic⟩ := hK'c.2 (Z ∩ B) hZB.1 (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h => hZB.2 (h ▸ Finset.inter_subset_left)⟩)
              refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hi), ?_⟩
              rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
              · right; exact ⟨(Finset.mem_inter.mp h1).1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset (Finset.mem_sdiff.mp h2).1, fun hZ => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mpr ⟨hZ, (Finset.mem_sdiff.mp h2).1⟩)⟩⟩
            · push Not at hZA hZB
              have hZeq : Z = A ∨ Z = B := by
                by_cases h1 : (Z ∩ A).Nonempty
                · left
                  have hAZ := hZA h1
                  have hZBe : ¬ (Z ∩ B).Nonempty := fun h2 => hZss.ne (Finset.Subset.antisymm hZss.subset (by rw [← hunion]; exact Finset.union_subset hAZ (hZB h2)))
                  rw [Finset.not_nonempty_iff_eq_empty] at hZBe
                  exact Finset.Subset.antisymm (fun x hx => by
                    have hxU := hZss.subset hx; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB; · exact hxA
                    · exfalso; have : x ∈ Z ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩; rw [hZBe] at this; exact Finset.notMem_empty x this) hAZ
                · right
                  rw [Finset.not_nonempty_iff_eq_empty] at h1
                  have h2 : (Z ∩ B).Nonempty := by
                    obtain ⟨x, hxZ⟩ := hZne; have hxU := hZss.subset hxZ; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB
                    · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hxZ, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                    · exact ⟨x, Finset.mem_inter.mpr ⟨hxZ, hxB⟩⟩
                  exact Finset.Subset.antisymm (fun x hx => by
                    have hxU := hZss.subset hx; rw [← hunion, Finset.mem_union] at hxU
                    rcases hxU with hxA | hxB
                    · exfalso; have : x ∈ Z ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩; rw [h1] at this; exact Finset.notMem_empty x this
                    · exact hxB) (hZB h2)
              refine ⟨e, Finset.mem_insert_self e _, ?_⟩
              rcases hZeq with rfl | rfl
              · exact he_cross
              · rw [Finset.sdiff_sdiff_eq_self hAss.subset]; rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩
      have hA_lt : A.card < k := by rw [← hUk]; exact Finset.card_lt_card hAss
      have hB_lt : B.card < k := by
        have h1 := Finset.card_sdiff_add_card_eq_card hAss.subset
        have h2 := Finset.card_pos.mpr hAne; change (U \ A).card < k; omega
      have hcA := ih A.card hA_lt A KA rfl hKA_sub hKA_conn (fun K' h => (hmin_side K').1 h)
      have hcB := ih B.card hB_lt B KB rfl hKB_sub hKB_conn (fun K' h => (hmin_side K').2 h)
      have hUcard : A.card + B.card = U.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hKcard : KA.card + KB.card + 1 = K.card := by
        rw [← Finset.card_union_of_disjoint hKAB_disj, hKAB_eq, Finset.card_erase_of_mem heK]
        have := Finset.card_pos.mpr ⟨e, heK⟩; omega
      omega

private lemma tree_route_unique {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n)) (T : Finset (Fin m))
    (hTsub : T ⊆ innerEdges G S) (hconn : ConnectsWith G T S) (hcard : T.card + 1 = S.card)
    (β : Fin n → ℤ) (hβ : (∑ v ∈ S, β v) = 0) :
    ∃! f : Fin m → ℤ, (∀ e, e ∉ T → f e = 0) ∧ (∀ v ∈ S, bdry G f v = β v) := by
  -- Induct on k = S.card by peeling a leaf of T!
  suffices h : ∀ k : ℕ, ∀ (U : Finset (Fin n)) (F : Finset (Fin m)),
      U.card = k → F ⊆ innerEdges G U → ConnectsWith G F U → F.card + 1 = U.card →
      ∀ (γ : Fin n → ℤ), (∑ v ∈ U, γ v) = 0 →
      ∃! f : Fin m → ℤ, (∀ e, e ∉ F → f e = 0) ∧ (∀ v ∈ U, bdry G f v = γ v) by
    exact h S.card S T rfl hTsub hconn hcard β hβ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U F hUk hFsub hFconn hFcard γ hγ
    by_cases hk1 : k ≤ 1
    · have hU1 : U.card = 1 := by have := Finset.card_pos.mpr hFconn.1; omega
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU1
      have hγu : γ u = 0 := by simpa using hγ
      refine ⟨fun _ => 0, ⟨fun _ _ => rfl, fun v hv => by
        rw [Finset.mem_singleton.mp hv, hγu]; simp [bdry]⟩, fun f ⟨hf0, _⟩ => ?_⟩
      ext e; exact hf0 e (by simp [hF0])
    · push Not at hk1
      -- Find a leaf v ∈ U of degree 1 in F
      let degF (v : Fin n) : ℕ := (F.filter fun e => G.t e = v ∨ G.h e = v).card
      have hsum_degF : (∑ v ∈ U, degF v) = 2 * F.card := by
        have h1 : ∀ v ∈ U, degF v = ∑ e ∈ F, ((if G.h e = v then (1 : ℕ) else 0) + (if G.t e = v then 1 else 0)) := by
          intro v _; unfold degF; rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro e _
          have hne := G.loopless e
          by_cases ht : G.t e = v <;> by_cases hh : G.h e = v
          · exact absurd (ht.trans hh.symm) hne
          · simp [ht, hh]
          · simp [ht, hh]
          · simp [ht, hh]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∀ e ∈ F, (∑ v ∈ U, ((if G.h e = v then (1 : ℕ) else 0) + (if G.t e = v then 1 else 0))) = 2 := by
          intro e heF
          have heU := hFsub heF; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU
          rw [Finset.sum_add_distrib]; simp [heU.1, heU.2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hdeg_pos : ∀ v ∈ U, 1 ≤ degF v := by
        intro v hv
        have hss : ({v} : Finset (Fin n)) ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hv, fun h => by rw [← h] at hUk; simp at hUk; omega⟩
        obtain ⟨e, heF, hec⟩ := hFconn.2 {v} (Finset.singleton_nonempty v) hss
        refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, ?_⟩⟩
        rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; exact Finset.mem_singleton.mp h1
        · right; exact Finset.mem_singleton.mp h1
      have hleaf : ∃ v ∈ U, degF v = 1 := by
        by_contra hno; push Not at hno
        have hge2 : ∀ v ∈ U, 2 ≤ degF v := fun v hv => by have := hdeg_pos v hv; have := hno v hv; omega
        have hsum_ge : 2 * U.card ≤ ∑ v ∈ U, degF v := by
          calc 2 * U.card = ∑ _v ∈ U, (2 : ℕ) := by simp [mul_comm]
            _ ≤ ∑ v ∈ U, degF v := Finset.sum_le_sum hge2
        omega
      obtain ⟨v0, hv0U, hv0deg⟩ := hleaf
      obtain ⟨e0, he0eq⟩ := Finset.card_eq_one.mp hv0deg
      have he0mem : e0 ∈ F.filter (fun e => G.t e = v0 ∨ G.h e = v0) := he0eq.symm ▸ Finset.mem_singleton_self e0
      have he0F : e0 ∈ F := (Finset.mem_filter.mp he0mem).1
      have he0inc : G.t e0 = v0 ∨ G.h e0 = v0 := (Finset.mem_filter.mp he0mem).2
      have he0uniq : ∀ e ∈ F, (G.t e = v0 ∨ G.h e = v0) ↔ e = e0 := fun e heF => by
        have h := Finset.ext_iff.mp he0eq e
        simp only [Finset.mem_filter, Finset.mem_singleton] at h
        exact ⟨fun hv => h.mp ⟨heF, hv⟩, fun h1 => (h.mpr h1).2⟩
      let U' := U.erase v0
      let F' := F.erase e0
      have hU'card : U'.card = k - 1 := by rw [Finset.card_erase_of_mem hv0U, hUk]
      have hF'card : F'.card + 1 = U'.card := by
        rw [Finset.card_erase_of_mem he0F, Finset.card_erase_of_mem hv0U]; omega
      have hF'sub : F' ⊆ innerEdges G U' := by
        intro e he
        have heF := Finset.mem_of_mem_erase he
        have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
        have heU := hFsub heF; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU
        have hnotv : ¬(G.t e = v0 ∨ G.h e = v0) := fun hv => hne ((he0uniq e heF).mp hv)
        push Not at hnotv
        simp [innerEdges, U', heU.1, heU.2, hnotv.1, hnotv.2]
      have hU'ne : U'.Nonempty := Finset.card_pos.mp (by omega)
      have hF'conn : ConnectsWith G F' U' := by
        refine ⟨hU'ne, fun A hAne hAss => ?_⟩
        -- A ⊂ U' ⊂ U and v0 ∉ A!
        have hv0nA : v0 ∉ A := fun h => (Finset.mem_erase.mp (hAss.subset h)).1 rfl
        -- Wait: either e0's other end is in A (then test U' \ A, which avoids BOTH ends of e0!) or not in A (then test A)!
        let B := U' \ A
        have hBne : B.Nonempty := by obtain ⟨x, hxU', hxA⟩ := Finset.exists_of_ssubset hAss; exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU', hxA⟩⟩
        have hv0nB : v0 ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hAssU : A ⊂ U := hAss.trans (Finset.erase_ssubset hv0U)
        have hBssU : B ⊂ U := (Finset.sdiff_ssubset hAss.subset hAne).trans (Finset.erase_ssubset hv0U)
        have htry : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ U' → (G.t e0 ∉ Z ∧ G.h e0 ∉ Z) →
            ∃ e ∈ F', (G.t e ∈ Z ∧ G.h e ∈ U' \ Z) ∨ (G.h e ∈ Z ∧ G.t e ∈ U' \ Z) := by
          intro Z hZne hZss he0Z
          obtain ⟨e, heF, hec⟩ := hFconn.2 Z hZne (hZss.trans (Finset.erase_ssubset hv0U))
          have hne : e ≠ e0 := by
            intro h; subst h; rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact he0Z.1 h1; exact he0Z.2 h1]
          have heF' : e ∈ F' := Finset.mem_erase.mpr ⟨hne, heF⟩
          have heU' := hF'sub heF'; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU'
          refine ⟨e, heF', ?_⟩
          rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1, Finset.mem_sdiff.mpr ⟨heU'.2, (Finset.mem_sdiff.mp h2).2⟩⟩
          · right; exact ⟨h1, Finset.mem_sdiff.mpr ⟨heU'.1, (Finset.mem_sdiff.mp h2).2⟩⟩
        by_cases hA0 : G.t e0 ∈ A ∨ G.h e0 ∈ A
        · have he0B : G.t e0 ∉ B ∧ G.h e0 ∉ B := by
            rcases he0inc with ht0 | hh0
            · rcases hA0 with h1 | h2
              · exact absurd (ht0 ▸ h1) hv0nA
              · exact ⟨fun h => hv0nB (ht0 ▸ h), fun h => (Finset.mem_sdiff.mp h).2 h2⟩
            · rcases hA0 with h1 | h2
              · exact ⟨fun h => (Finset.mem_sdiff.mp h).2 h1, fun h => hv0nB (hh0 ▸ h)⟩
              · exact absurd (hh0 ▸ h2) hv0nA
          obtain ⟨e, heF', hec⟩ := htry B hBne (Finset.sdiff_ssubset hAss.subset hAne) he0B
          rw [Finset.sdiff_sdiff_eq_self hAss.subset] at hec
          exact ⟨e, heF', by rcases hec with h | h <;> [right; left] <;> exact ⟨h.2, h.1⟩⟩
        · push Not at hA0
          exact htry A hAne hAss hA0
      -- Exact required value of f e0 so that bdry G f v0 = γ v0:
      let val0 : ℤ := if G.h e0 = v0 then γ v0 else -γ v0
      -- Other endpoint of e0:
      let w0 : Fin n := if G.h e0 = v0 then G.t e0 else G.h e0
      have hw0U' : w0 ∈ U' := by
        have heU := hFsub he0F; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU
        have hne := G.loopless e0
        dsimp only [w0]; split_ifs with hh
        · exact Finset.mem_erase.mpr ⟨fun h => hne (h.trans hh.symm), heU.1⟩
        · rcases he0inc with ht | hh'
          · exact Finset.mem_erase.mpr ⟨fun h => hne (ht.trans h.symm), heU.2⟩
          · exact absurd hh' hh
      let γ' : Fin n → ℤ := fun v => if v = w0 then γ v + γ v0 else γ v
      have hγ'sum : (∑ v ∈ U', γ' v) = 0 := by
        have h1 : (∑ v ∈ U', γ' v) = (∑ v ∈ U', γ v) + γ v0 := by
          dsimp only [γ']
          -- simpler: rewrite γ' v = γ v + if v = w0 then γ v0 else 0
          have heq : (∑ v ∈ U', if v = w0 then γ v + γ v0 else γ v) =
              ∑ v ∈ U', (γ v + if v = w0 then γ v0 else 0) := by
            apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
          rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hw0U']
        have h2 := Finset.add_sum_erase U γ hv0U
        linarith
      obtain ⟨f', ⟨hf'0, hf'b⟩, hf'uniq⟩ := ih (k - 1) (by omega) U' F' hU'card hF'sub hF'conn hF'card γ' hγ'sum
      let f : Fin m → ℤ := fun e => if e = e0 then val0 else f' e
      have hfe0_not : f' e0 = 0 := hf'0 e0 (Finset.notMem_erase e0 F)
      have hbdry_f : ∀ v ∈ U, bdry G f v = if v = v0 then γ v0 else bdry G f' v + if v = w0 then -γ v0 else 0 := by
        intro v _
        unfold bdry
        have hdiff : ∀ e : Fin m,
            ((if G.h e = v then f e else 0) - (if G.t e = v then f e else 0)) =
            ((if G.h e = v then f' e else 0) - (if G.t e = v then f' e else 0)) +
            (if e = e0 then ((if G.h e0 = v then val0 else 0) - (if G.t e0 = v then val0 else 0)) else 0) := by
          intro e
          by_cases he : e = e0
          · subst he; simp [f, hfe0_not]
          · simp [f, he]
        simp_rw [hdiff]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hne := G.loopless e0
        by_cases hv : v = v0
        · rw [hv]
          have hf'v0 : (∑ e : Fin m, ((if G.h e = v0 then f' e else 0) - (if G.t e = v0 then f' e else 0))) = 0 := by
            apply Finset.sum_eq_zero; intro e _
            by_cases heF' : e ∈ F'
            · have heU' := hF'sub heF'; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heU'
              have h1 : G.t e ≠ v0 := (Finset.mem_erase.mp heU'.1).1
              have h2 : G.h e ≠ v0 := (Finset.mem_erase.mp heU'.2).1
              simp [h1, h2]
            · simp [hf'0 e heF']
          rw [hf'v0, zero_add, if_pos rfl]
          dsimp only [val0]
          rcases he0inc with ht | hh
          · have hh' : G.h e0 ≠ v0 := fun h => hne (ht.trans h.symm)
            simp [ht, hh']
          · have ht' : G.t e0 ≠ v0 := fun h => hne (h.trans hh.symm)
            simp [hh, ht']
        · rw [if_neg hv]
          congr 1
          dsimp only [val0, w0]
          rcases he0inc with ht | hh
          · have hh' : G.h e0 ≠ v0 := fun h => hne (ht.trans h.symm)
            have htv : G.t e0 ≠ v := fun h => hv (h.symm.trans ht)
            simp only [hh', ↓reduceIte, htv]
            by_cases hhv : G.h e0 = v
            · subst hhv; simp
            · have hvw : v ≠ G.h e0 := Ne.symm hhv
              simp [hhv, hvw]
          · have ht' : G.t e0 ≠ v0 := fun h => hne (h.trans hh.symm)
            have hvv0 : v0 ≠ v := Ne.symm hv
            simp only [hh, hvv0, ↓reduceIte]
            by_cases htv : G.t e0 = v
            · subst htv; simp
            · have hvw : v ≠ G.t e0 := Ne.symm htv
              simp [htv, hvw]
      refine ⟨f, ⟨fun e heF => ?_, fun v hvU => ?_⟩, fun g ⟨hg0, hgb⟩ => ?_⟩
      · have hne : e ≠ e0 := fun h => heF (h ▸ he0F)
        have hne' : e ∉ F' := fun h => heF (Finset.mem_of_mem_erase h)
        simp [f, hne, hf'0 e hne']
      · rw [hbdry_f v hvU]
        by_cases hv : v = v0
        · subst hv; simp
        · rw [if_neg hv]
          have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨hv, hvU⟩
          rw [hf'b v hvU']
          dsimp only [γ']
          split_ifs <;> ring
      · -- Uniqueness: show g e0 = val0 and (fun e => if e = e0 then 0 else g e) = f'
        have hge0 : g e0 = val0 := by
          have hv := hgb v0 hv0U
          unfold bdry at hv
          have honly : (∑ e : Fin m, ((if G.h e = v0 then g e else 0) - (if G.t e = v0 then g e else 0))) =
              (if G.h e0 = v0 then g e0 else 0) - (if G.t e0 = v0 then g e0 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ {e0})]
            · simp
            · intro e _ hne
              have hne' : e ≠ e0 := fun h => hne (Finset.mem_singleton.mpr h)
              by_cases heF : e ∈ F
              · have hnot : ¬(G.t e = v0 ∨ G.h e = v0) := fun h => hne' ((he0uniq e heF).mp h)
                push Not at hnot; simp [hnot.1, hnot.2]
              · simp [hg0 e heF]
          rw [honly] at hv
          have hne := G.loopless e0
          dsimp only [val0]
          rcases he0inc with ht | hh
          · have hh' : G.h e0 ≠ v0 := fun h => hne (ht.trans h.symm)
            simp [ht, hh'] at hv ⊢; omega
          · have ht' : G.t e0 ≠ v0 := fun h => hne (h.trans hh.symm)
            simp [hh, ht'] at hv ⊢; omega
        let g' : Fin m → ℤ := fun e => if e = e0 then 0 else g e
        have hg'eq : g' = f' := by
          refine hf'uniq g' ⟨fun e heF' => ?_, fun v hvU' => ?_⟩
          · by_cases he : e = e0
            · simp [g', he]
            · simp [g', he, hg0 e (fun h => heF' (Finset.mem_erase.mpr ⟨he, h⟩))]
          · have hvU : v ∈ U := Finset.mem_of_mem_erase hvU'
            have hvne : v ≠ v0 := (Finset.mem_erase.mp hvU').1
            have hgbv := hgb v hvU
            unfold bdry at hgbv ⊢
            have hsplit : ∀ e : Fin m,
                ((if G.h e = v then g e else 0) - (if G.t e = v then g e else 0)) =
                ((if G.h e = v then g' e else 0) - (if G.t e = v then g' e else 0)) +
                (if e = e0 then ((if G.h e0 = v then val0 else 0) - (if G.t e0 = v then val0 else 0)) else 0) := by
              intro e; by_cases he : e = e0
              · subst he; simp [g', hge0]
              · simp [g', he]
            simp_rw [hsplit] at hgbv
            rw [Finset.sum_add_distrib] at hgbv
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hgbv
            have hne := G.loopless e0
            dsimp only [γ', val0, w0] at hgbv ⊢
            rcases he0inc with ht | hh
            · have hh' : G.h e0 ≠ v0 := fun h => hne (ht.trans h.symm)
              have htv : G.t e0 ≠ v := fun h => hvne (h.symm.trans ht)
              simp only [hh', ↓reduceIte, htv] at hgbv ⊢
              by_cases hhv : G.h e0 = v
              · subst hhv; simp at hgbv ⊢; linarith
              · have hvw : v ≠ G.h e0 := Ne.symm hhv
                simp [hhv, hvw] at hgbv ⊢; linarith
            · have ht' : G.t e0 ≠ v0 := fun h => hne (h.trans hh.symm)
              have hvv0 : v0 ≠ v := Ne.symm hvne
              simp only [hh, hvv0, ↓reduceIte] at hgbv ⊢
              by_cases htv : G.t e0 = v
              · subst htv; simp at hgbv ⊢; linarith
              · have hvw : v ≠ G.t e0 := Ne.symm htv
                simp [htv, hvw] at hgbv ⊢; linarith
        ext e
        by_cases he : e = e0
        · subst he; simp [f, hge0]
        · have := congrFun hg'eq e; simp [g', f, he] at this ⊢; exact this

-- ### Part 2C: Fundamental Cycle Basis, Unimodularity (det U_J)^2 = 1, and Min-Weight Tree Bound

private lemma spanTree_route_unique {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (β : Fin n → ℤ) (hβ : (∑ v : Fin n, β v) = 0) :
    ∃! f : Fin m → ℤ, (∀ e, e ∉ T → f e = 0) ∧ (∀ v : Fin n, bdry G f v = β v) := by
  have hsub : T ⊆ innerEdges G Finset.univ := fun e _ => by simp [innerEdges]
  have hcard : T.card + 1 = (Finset.univ : Finset (Fin n)).card := by simpa using hT.2
  simpa using tree_route_unique G Finset.univ T hsub hT.1 hcard β hβ

private noncomputable def spanTreeRoute {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (β : Fin n → ℤ) (hβ : (∑ v : Fin n, β v) = 0) : Fin m → ℤ :=
  Classical.choose (spanTree_route_unique G T hT β hβ).exists

private lemma spanTreeRoute_spec {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (β : Fin n → ℤ) (hβ : (∑ v : Fin n, β v) = 0) :
    (∀ e, e ∉ T → spanTreeRoute G T hT β hβ e = 0) ∧
    (∀ v : Fin n, bdry G (spanTreeRoute G T hT β hβ) v = β v) :=
  Classical.choose_spec (spanTree_route_unique G T hT β hβ).exists

private lemma spanTree_zero_of_bdry_zero {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (f : Fin m → ℤ)
    (hsupp : ∀ e, e ∉ T → f e = 0) (hbd : ∀ v : Fin n, bdry G f v = 0) :
    f = 0 := by
  have h0 : (∑ _v : Fin n, (0 : ℤ)) = 0 := by simp
  exact (spanTree_route_unique G T hT (fun _ => 0) h0).unique ⟨hsupp, hbd⟩ ⟨fun _ _ => rfl, fun v => by simp [bdry]⟩

private noncomputable def fundCycle {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (f : Fin m) : Fin m → ℤ :=
  let β : Fin n → ℤ := fun v => (if G.t f = v then 1 else 0) - (if G.h f = v then 1 else 0)
  have hβ : (∑ v : Fin n, β v) = 0 := by
    dsimp only [β]; rw [Finset.sum_sub_distrib]; simp
  fun e => (if e = f then 1 else 0) + spanTreeRoute G T hT β hβ e

private lemma fundCycle_bdry_zero {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (f : Fin m) (v : Fin n) :
    bdry G (fundCycle G T hT f) v = 0 := by
  unfold fundCycle bdry
  dsimp only
  have hsplit : ∀ (g : Fin m → ℤ) (e : Fin m),
      ((if G.h e = v then (if e = f then (1 : ℤ) else 0) + g e else 0) -
        (if G.t e = v then (if e = f then (1 : ℤ) else 0) + g e else 0)) =
      ((if G.h e = v then (if e = f then (1 : ℤ) else 0) else 0) -
        (if G.t e = v then (if e = f then (1 : ℤ) else 0) else 0)) +
      ((if G.h e = v then g e else 0) - (if G.t e = v then g e else 0)) := by
    intro g e; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ e : Fin m, ((if G.h e = v then (if e = f then (1 : ℤ) else 0) else 0) -
      (if G.t e = v then (if e = f then (1 : ℤ) else 0) else 0))) =
      (if G.h f = v then (1 : ℤ) else 0) - (if G.t f = v then 1 else 0) := by
    rw [Finset.sum_sub_distrib]
    have ha : (∑ e : Fin m, if G.h e = v then (if e = f then (1 : ℤ) else 0) else 0) =
        if G.h f = v then (1 : ℤ) else 0 := by
      have : ∀ e : Fin m, (if G.h e = v then (if e = f then (1 : ℤ) else 0) else 0) =
          if e = f then (if G.h f = v then 1 else 0) else 0 := by
        intro e; by_cases he : e = f <;> simp [he]
      simp_rw [this]; simp
    have hb : (∑ e : Fin m, if G.t e = v then (if e = f then (1 : ℤ) else 0) else 0) =
        if G.t f = v then (1 : ℤ) else 0 := by
      have : ∀ e : Fin m, (if G.t e = v then (if e = f then (1 : ℤ) else 0) else 0) =
          if e = f then (if G.t f = v then 1 else 0) else 0 := by
        intro e; by_cases he : e = f <;> simp [he]
      simp_rw [this]; simp
    rw [ha, hb]
  have h2 := (spanTreeRoute_spec G T hT
    (fun w => (if G.t f = w then (1 : ℤ) else 0) - (if G.h f = w then 1 else 0))
    (by rw [Finset.sum_sub_distrib]; simp)).2 v
  unfold bdry at h2
  linarith

private lemma fundCycle_apply_outside {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (f e : Fin m) (he : e ∉ T) :
    fundCycle G T hT f e = if e = f then 1 else 0 := by
  unfold fundCycle
  have h0 := (spanTreeRoute_spec G T hT
    (fun w => (if G.t f = w then (1 : ℤ) else 0) - (if G.h f = w then 1 else 0))
    (by rw [Finset.sum_sub_distrib]; simp)).1 e he
  linarith

private lemma circulation_eq_sum_fundCycle {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) (z : Fin m → ℤ) (hz : ∀ v : Fin n, bdry G z v = 0) :
    ∀ e : Fin m, z e = ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e := by
  let diff : Fin m → ℤ := fun e => z e - ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e
  have hsupp : ∀ e, e ∉ T → diff e = 0 := by
    intro e he
    have hec : e ∈ Tᶜ := Finset.mem_compl.mpr he
    dsimp only [diff]
    have hsum : (∑ f ∈ Tᶜ, z f * fundCycle G T hT f e) = z e := by
      have h1 : ∀ f ∈ Tᶜ, z f * fundCycle G T hT f e = if e = f then z f else 0 := by
        intro f _
        rw [fundCycle_apply_outside G T hT f e he]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1]
      simp [hec]
    linarith
  have hbd : ∀ v : Fin n, bdry G diff v = 0 := by
    intro v
    have hlin : bdry G diff v = bdry G z v - ∑ f ∈ Tᶜ, z f * bdry G (fundCycle G T hT f) v := by
      unfold bdry diff
      have h1 : (∑ e : Fin m, ((if G.h e = v then z e - ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e else 0) -
          (if G.t e = v then z e - ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e else 0))) =
          (∑ e : Fin m, ((if G.h e = v then z e else 0) - (if G.t e = v then z e else 0))) -
          ∑ e : Fin m, ∑ f ∈ Tᶜ, z f * ((if G.h e = v then fundCycle G T hT f e else 0) -
            (if G.t e = v then fundCycle G T hT f e else 0)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        have ha : (if G.h e = v then z e - ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e else 0) =
            (if G.h e = v then z e else 0) - ∑ f ∈ Tᶜ, z f * (if G.h e = v then fundCycle G T hT f e else 0) := by
          by_cases hh : G.h e = v <;> simp [hh]
        have hb : (if G.t e = v then z e - ∑ f ∈ Tᶜ, z f * fundCycle G T hT f e else 0) =
            (if G.t e = v then z e else 0) - ∑ f ∈ Tᶜ, z f * (if G.t e = v then fundCycle G T hT f e else 0) := by
          by_cases ht : G.t e = v <;> simp [ht]
        rw [ha, hb]
        have hc : (∑ f ∈ Tᶜ, z f * ((if G.h e = v then fundCycle G T hT f e else 0) -
            (if G.t e = v then fundCycle G T hT f e else 0))) =
            (∑ f ∈ Tᶜ, z f * (if G.h e = v then fundCycle G T hT f e else 0)) -
            (∑ f ∈ Tᶜ, z f * (if G.t e = v then fundCycle G T hT f e else 0)) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro f _; ring
        linarith
      rw [h1, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.mul_sum]
    rw [hlin, hz v]
    simp [fundCycle_bdry_zero]
  have hzero := spanTree_zero_of_bdry_zero G T hT diff hsupp hbd
  intro e
  have := congrFun hzero e
  dsimp only [diff, Pi.zero_apply] at this
  linarith

-- Cycle basis matrix U(e, j) = fundCycle G T hT j.1 e for j : {f // f ∈ Tᶜ}
private noncomputable def cycleMatZ {n m : ℕ} (G : MGraph n m) (T : Finset (Fin m))
    (hT : IsSpanTree G T) : Matrix (Fin m) {f : Fin m // f ∈ Tᶜ} ℤ :=
  fun e j => fundCycle G T hT j.1 e

private lemma cycleMatZ_submatrix_det_sq_eq_one {n m : ℕ} (G : MGraph n m)
    (T T' : Finset (Fin m)) (hT : IsSpanTree G T) (hT' : IsSpanTree G T')
    (eEq : {f : Fin m // f ∈ T'ᶜ} ≃ {f : Fin m // f ∈ Tᶜ}) :
    let Usub : Matrix {f : Fin m // f ∈ Tᶜ} {f : Fin m // f ∈ Tᶜ} ℤ :=
      fun i j => cycleMatZ G T hT (eEq.symm i).1 j
    (Usub.det : ℝ) ^ 2 = 1 := by
  intro Usub
  let V : Matrix {f : Fin m // f ∈ Tᶜ} {f : Fin m // f ∈ Tᶜ} ℤ :=
    fun j k => fundCycle G T' hT' (eEq.symm k).1 j.1
  have hmul : Usub * V = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [Usub, V, cycleMatZ]
    have hcirc := circulation_eq_sum_fundCycle G T hT
      (fundCycle G T' hT' (eEq.symm k).1) (fundCycle_bdry_zero G T' hT' _) (eEq.symm i).1
    have hsum_eq : (∑ j : {f : Fin m // f ∈ Tᶜ},
        fundCycle G T hT j.1 (eEq.symm i).1 * fundCycle G T' hT' (eEq.symm k).1 j.1) =
        ∑ f ∈ Tᶜ, fundCycle G T' hT' (eEq.symm k).1 f * fundCycle G T hT f (eEq.symm i).1 := by
      rw [← Finset.sum_attach (s := Tᶜ)]
      rw [← Finset.univ_eq_attach]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum_eq, ← hcirc]
    have hni : (eEq.symm i).1 ∉ T' := Finset.mem_compl.mp (eEq.symm i).2
    rw [fundCycle_apply_outside G T' hT' (eEq.symm k).1 (eEq.symm i).1 hni]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : (eEq.symm i).1 ≠ (eEq.symm k).1 := fun h => hik (eEq.symm.injective (Subtype.ext h))
      simp [hik, hne]
  have hdet : Usub.det * V.det = 1 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact this
  have hpm : Usub.det = 1 ∨ Usub.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rcases hpm with h | h <;> simp [h]

private lemma min_spanTree_le_weight {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G)
    (p : Fin m → ℝ) (hp0 : ∀ e, 0 ≤ p e)
    (hpsum : (∑ e : Fin m, p e) = (n : ℝ) - 1)
    (hpsub : ∀ X : Finset (Fin n), X.Nonempty → (∑ e ∈ innerEdges G X, p e) ≤ (X.card : ℝ) - 1)
    (t : Fin m → ℝ) (ht0 : ∀ e, 0 ≤ t e) :
    ∃ T : Finset (Fin m), IsSpanTree G T ∧ (∑ e ∈ T, t e) ≤ ∑ e : Fin m, p e * t e := by
  let allT : Finset (Finset (Fin m)) := Finset.univ.filter fun T => IsSpanTree G T
  have hall_ne : allT.Nonempty := by
    obtain ⟨T0, hT0⟩ := exists_spanTree G hconn
    exact ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image allT (fun T => ∑ e ∈ T, t e) hall_ne
  have hT : IsSpanTree G T := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, hT, ?_⟩
  -- Key threshold bound: for every λ : ℝ, ((T.filter (t · > λ)).card : ℝ) ≤ ∑ e with t e > λ, p e
  have hthresh : ∀ lam : ℝ, ((T.filter fun e => lam < t e).card : ℝ) ≤
      ∑ e ∈ Finset.univ.filter (fun e => lam < t e), p e := by
    intro lam
    let F : Finset (Fin m) := Finset.univ.filter fun e => t e ≤ lam
    -- Connected components of F
    let adjF (u v : Fin n) : Prop := ∃ e ∈ F, (G.t e = u ∧ G.h e = v) ∨ (G.h e = u ∧ G.t e = v)
    let reachF (u v : Fin n) : Prop := Relation.ReflTransGen adjF u v
    have hreach_symm : ∀ u v, reachF u v → reachF v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        obtain ⟨e, heF, hec⟩ := hab
        refine Relation.ReflTransGen.head ⟨e, heF, ?_⟩ ih
        rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩
    let comp (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => reachF v w
    let Comps : Finset (Finset (Fin n)) := Finset.univ.image comp
    have hcomp_ne : ∀ C ∈ Comps, C.Nonempty := by
      intro C hC; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
    have hcomp_disj : (Comps : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro C1 hC1 C2 hC2 hne
      obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨v2, _, rfl⟩ := Finset.mem_image.mp hC2
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro w hw1 hw2
      have hr1 : reachF v1 w := (Finset.mem_filter.mp hw1).2
      have hr2 : reachF v2 w := (Finset.mem_filter.mp hw2).2
      have hr12 : reachF v1 v2 := hr1.trans (hreach_symm v2 w hr2)
      apply hne
      ext x
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hreach_symm v1 v2 hr12).trans h, fun h => hr12.trans h⟩
    have hcomp_biUnion : Comps.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨comp v, Finset.mem_image_of_mem _ (Finset.mem_univ v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
    have hsum_card : (∑ C ∈ Comps, C.card) = n := by
      have h := Finset.card_biUnion hcomp_disj
      rw [hcomp_biUnion] at h
      simpa using h.symm
    -- Every edge of F lies inside innerEdges G C for some C ∈ Comps
    have hF_in_biUnion : F ⊆ Comps.biUnion (fun C => innerEdges G C) := by
      intro e heF
      refine Finset.mem_biUnion.mpr ⟨comp (G.t e), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      simp only [innerEdges, comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hinner_disj : (Comps : Set (Finset (Fin n))).PairwiseDisjoint (fun C => innerEdges G C) := by
      intro C1 hC1 C2 hC2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp (hcomp_disj hC1 hC2 hne)
        (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
    have hpF_le : (∑ e ∈ F, p e) ≤ (n : ℝ) - (Comps.card : ℝ) := by
      calc (∑ e ∈ F, p e) ≤ ∑ e ∈ Comps.biUnion (fun C => innerEdges G C), p e :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_in_biUnion (fun e _ _ => hp0 e)
        _ = ∑ C ∈ Comps, ∑ e ∈ innerEdges G C, p e := Finset.sum_biUnion hinner_disj
        _ ≤ ∑ C ∈ Comps, ((C.card : ℝ) - 1) := Finset.sum_le_sum (fun C hC => hpsub C (hcomp_ne C hC))
        _ = (∑ C ∈ Comps, (C.card : ℝ)) - (Comps.card : ℝ) := by rw [Finset.sum_sub_distrib]; simp
        _ = (n : ℝ) - (Comps.card : ℝ) := by
            have : (∑ C ∈ Comps, (C.card : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_card
            linarith
    -- Exchange property: T ∩ F connects every C ∈ Comps!
    have hTF_conn : ∀ C ∈ Comps, ConnectsWith G ((T ∩ F) ∩ innerEdges G C) C := by
      intro C hC
      refine ⟨hcomp_ne C hC, fun A hAne hAss => ?_⟩
      by_contra hno0; have hno : ∀ i ∈ (T ∩ F) ∩ innerEdges G C, ¬(G.t i ∈ A ∧ G.h i ∈ C \ A) ∧ ¬(G.h i ∈ A ∧ G.t i ∈ C \ A) := fun i hi => not_or.mp (fun h => hno0 ⟨i, hi, h⟩)
      -- Since C is a component of F, there IS an edge e ∈ F crossing between A and C \ A!
      have he_ex : ∃ e ∈ F, (G.t e ∈ A ∧ G.h e ∈ C \ A) ∨ (G.h e ∈ A ∧ G.t e ∈ C \ A) := by
        obtain ⟨u0, hu0A⟩ := hAne
        obtain ⟨v0, hv0C, hv0nA⟩ := Finset.exists_of_ssubset hAss
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hC
        have hru : reachF r0 u0 := (Finset.mem_filter.mp (hAss.subset hu0A)).2
        have hrv : reachF r0 v0 := (Finset.mem_filter.mp hv0C).2
        have huv : reachF u0 v0 := (hreach_symm r0 u0 hru).trans hrv
        have hcross : ∀ x y, reachF x y → x ∈ A → y ∈ comp r0 \ A →
            ∃ e ∈ F, (G.t e ∈ A ∧ G.h e ∈ comp r0 \ A) ∨ (G.h e ∈ A ∧ G.t e ∈ comp r0 \ A) := by
          intro x y hxy
          induction hxy with
          | refl => intro hxA hynA; exact absurd hxA (Finset.mem_sdiff.mp hynA).2
          | @tail a b hab hbc ih =>
            intro hxA hbnA
            by_cases haA : a ∈ A
            · obtain ⟨e, heF, hec⟩ := hbc
              refine ⟨e, heF, ?_⟩
              rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1 ▸ haA, h2 ▸ hbnA⟩
              · right; exact ⟨h1 ▸ haA, h2 ▸ hbnA⟩
            · have haC : a ∈ comp r0 := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                (Finset.mem_filter.mp (hAss.subset hxA)).2.trans hab⟩
              exact ih hxA (Finset.mem_sdiff.mpr ⟨haC, haA⟩)
        exact hcross u0 v0 huv hu0A (Finset.mem_sdiff.mpr ⟨hv0C, hv0nA⟩)
      obtain ⟨e, heF, hec⟩ := he_ex
      have hte_le : t e ≤ lam := (Finset.mem_filter.mp heF).2
      -- Let W be vertices reachable from G.t e using T ∩ F; then G.h e ∉ W (since no edge of T ∩ F crosses A / C \ A and all edges of F stay in C)!
      let adjTF (u v : Fin n) : Prop := ∃ i ∈ T ∩ F, (G.t i = u ∧ G.h i = v) ∨ (G.h i = u ∧ G.t i = v)
      let W : Finset (Fin n) := Finset.univ.filter fun w => Relation.ReflTransGen adjTF (G.t e) w
      have hteW : G.t e ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hheW : G.h e ∉ W := by
        -- Show every w ∈ W stays on the same side of A as G.t e!
        have hsame : ∀ w, Relation.ReflTransGen adjTF (G.t e) w → (w ∈ A ↔ G.t e ∈ A) ∧ w ∈ C := by
          intro w hw
          induction hw with
          | refl =>
            refine ⟨Iff.rfl, ?_⟩
            rcases hec with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hAss.subset h1
            · exact (Finset.mem_sdiff.mp h2).1
          | @tail a b _ hab ih =>
            obtain ⟨i, hiTF, hic⟩ := hab
            have hiF : i ∈ F := (Finset.mem_inter.mp hiTF).2
            have hbC : b ∈ C := by
              obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hC
              have hra : reachF r0 a := (Finset.mem_filter.mp ih.2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, Relation.ReflTransGen.tail hra ⟨i, hiF, hic⟩⟩
            have hiIn : i ∈ (T ∩ F) ∩ innerEdges G C := by
              refine Finset.mem_inter.mpr ⟨hiTF, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
              rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1 ▸ ih.2, h2 ▸ hbC⟩
              · exact ⟨h2 ▸ hbC, h1 ▸ ih.2⟩
            have habA : b ∈ A ↔ a ∈ A := by
              constructor
              · intro hbA
                by_contra haA
                rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact (hno i hiIn).2 ⟨h2 ▸ hbA, Finset.mem_sdiff.mpr ⟨h1 ▸ ih.2, h1 ▸ haA⟩⟩
                · exact (hno i hiIn).1 ⟨h2 ▸ hbA, Finset.mem_sdiff.mpr ⟨h1 ▸ ih.2, h1 ▸ haA⟩⟩
              · intro haA
                by_contra hbA
                rcases hic with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact (hno i hiIn).1 ⟨h1 ▸ haA, Finset.mem_sdiff.mpr ⟨h2 ▸ hbC, h2 ▸ hbA⟩⟩
                · exact (hno i hiIn).2 ⟨h1 ▸ haA, Finset.mem_sdiff.mpr ⟨h2 ▸ hbC, h2 ▸ hbA⟩⟩
            exact ⟨habA.trans ih.1, hbC⟩
        intro hmem
        have hs := (hsame (G.h e) (Finset.mem_filter.mp hmem).2).1
        rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Finset.mem_sdiff.mp h2).2 (hs.mpr h1)
        · exact (Finset.mem_sdiff.mp h2).2 (hs.mp h1)
      -- Route δ_{t e} - δ_{h e} on T via spanTreeRoute!
      let βe : Fin n → ℤ := fun v => (if G.t e = v then 1 else 0) - (if G.h e = v then 1 else 0)
      have hβe : (∑ v : Fin n, βe v) = 0 := by dsimp only [βe]; rw [Finset.sum_sub_distrib]; simp
      let ae := spanTreeRoute G T hT βe hβe
      have hae_spec := spanTreeRoute_spec G T hT βe hβe
      -- Sum bdry G ae over W = 1, so some f ∈ T with ae f ≠ 0 crosses (W, Wᶜ)!
      have hsumW : (∑ v ∈ W, bdry G ae v) = 1 := by
        have h1 : (∑ v ∈ W, bdry G ae v) = ∑ v ∈ W, βe v :=
          Finset.sum_congr rfl fun v _ => hae_spec.2 v
        rw [h1]; dsimp only [βe]; rw [Finset.sum_sub_distrib]
        simp [hteW, hheW]
      have hf_ex : ∃ f ∈ T, ae f ≠ 0 ∧ (G.t f ∈ W) ≠ (G.h f ∈ W) := by
        by_contra hnone; push Not at hnone
        rw [sum_bdry_subset] at hsumW
        have h0 : (∑ i : Fin m, ((if G.h i ∈ W then ae i else 0) - (if G.t i ∈ W then ae i else 0))) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          by_cases hiT : i ∈ T
          · by_cases ha0 : ae i = 0
            · simp [ha0]
            · have heq := hnone i hiT ha0
              by_cases htW : G.t i ∈ W
              · have hhW : G.h i ∈ W := heq.mp htW; simp [htW, hhW]
              · have hhW : G.h i ∉ W := fun h => htW (heq.mpr h); simp [htW, hhW]
          · simp [ae, hae_spec.1 i hiT]
        omega
      obtain ⟨f, hfT, haef, hfcross⟩ := hf_ex
      -- Since f crosses W and W is closed under T ∩ F, we have f ∉ F, so lam < t f!
      have hf_notF : f ∉ F := by
        intro hfF
        have hfTF : f ∈ T ∩ F := Finset.mem_inter.mpr ⟨hfT, hfF⟩
        by_cases htW : G.t f ∈ W
        · have hhW : G.h f ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp htW).2 ⟨f, hfTF, Or.inl ⟨rfl, rfl⟩⟩⟩
          exact hfcross (by simp [htW, hhW])
        · have hhW : G.h f ∈ W := by by_contra h; exact hfcross (by simp [htW, h])
          have htW' : G.t f ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hhW).2 ⟨f, hfTF, Or.inr ⟨rfl, rfl⟩⟩⟩
          exact htW htW'
      have htf_gt : lam < t f := by
        by_contra hle; push Not at hle; exact hf_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hle⟩)
      -- Swap f for e: T' = insert e (T.erase f) is a spanning tree of STRICTLY smaller weight!
      have he_notT : e ∉ T := fun heT => by
        have heTF : e ∈ T ∩ F := Finset.mem_inter.mpr ⟨heT, heF⟩
        exact hheW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single ⟨e, heTF, Or.inl ⟨rfl, rfl⟩⟩⟩)
      let T' : Finset (Fin m) := insert e (T.erase f)
      have hT'card : T'.card + 1 = n := by
        have hene : e ∉ T.erase f := fun h => he_notT (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hene, Finset.card_erase_of_mem hfT]
        have := Finset.card_pos.mpr ⟨f, hfT⟩
        have := hT.2
        omega
      have hT'conn : ConnectsWith G T' Finset.univ := by
        refine ⟨hT.1.1, fun Z hZne hZss => ?_⟩
        by_cases hother : ∃ i ∈ T.erase f, (G.t i ∈ Z ∧ G.h i ∈ Finset.univ \ Z) ∨ (G.h i ∈ Z ∧ G.t i ∈ Finset.univ \ Z)
        · obtain ⟨i, hi, hic⟩ := hother; exact ⟨i, Finset.mem_insert_of_mem hi, hic⟩
        · -- No edge of T \ {f} crosses Z! Since T connects univ, f MUST cross Z, so ∑_{v ∈ Z} bdry G ae v = ±ae f ≠ 0, hence e crosses Z!
          have hother' : ∀ i ∈ T.erase f, ¬(G.t i ∈ Z ∧ G.h i ∈ Finset.univ \ Z) ∧ ¬(G.h i ∈ Z ∧ G.t i ∈ Finset.univ \ Z) := fun i hi => not_or.mp (fun h => hother ⟨i, hi, h⟩)
          obtain ⟨i0, hi0T, hi0c⟩ := hT.1.2 Z hZne hZss
          have hi0f : i0 = f := by
            by_contra hne
            rcases hi0c with h1 | h2
            · exact (hother' i0 (Finset.mem_erase.mpr ⟨hne, hi0T⟩)).1 h1
            · exact (hother' i0 (Finset.mem_erase.mpr ⟨hne, hi0T⟩)).2 h2
          rw [hi0f] at hi0c
          have hsumZ_ne : (∑ v ∈ Z, bdry G ae v) ≠ 0 := by
            rw [sum_bdry_subset]
            have honly : (∑ i : Fin m, ((if G.h i ∈ Z then ae i else 0) - (if G.t i ∈ Z then ae i else 0))) =
                (if G.h f ∈ Z then ae f else 0) - (if G.t f ∈ Z then ae f else 0) := by
              rw [Finset.sum_eq_single f]
              · intro i _ hne
                by_cases hiT : i ∈ T
                · have hno' := hother' i (Finset.mem_erase.mpr ⟨hne, hiT⟩)
                  by_cases htZ : G.t i ∈ Z
                  · have hhZ : G.h i ∈ Z := by
                      by_contra hh; exact hno'.1 ⟨htZ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩⟩
                    simp [htZ, hhZ]
                  · have hhZ : G.h i ∉ Z := fun hh => hno'.2 ⟨hh, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htZ⟩⟩
                    simp [htZ, hhZ]
                · simp [ae, hae_spec.1 i hiT]
              · intro h; exact absurd (Finset.mem_univ f) h
            rw [honly]
            rcases hi0c with ⟨htZ, hhZ⟩ | ⟨hhZ, htZ⟩
            · have hh' : G.h f ∉ Z := (Finset.mem_sdiff.mp hhZ).2
              simp only [htZ, hh', ↓reduceIte, zero_sub, ne_eq, neg_eq_zero]; exact haef
            · have ht' : G.t f ∉ Z := (Finset.mem_sdiff.mp htZ).2
              simp only [hhZ, ht', ↓reduceIte, sub_zero, ne_eq]; exact haef
          have hsumZ_eq : (∑ v ∈ Z, bdry G ae v) = (if G.t e ∈ Z then (1 : ℤ) else 0) - (if G.h e ∈ Z then 1 else 0) := by
            have h1 : (∑ v ∈ Z, bdry G ae v) = ∑ v ∈ Z, βe v := Finset.sum_congr rfl fun v _ => hae_spec.2 v
            rw [h1]; dsimp only [βe]; rw [Finset.sum_sub_distrib]; simp
          rw [hsumZ_eq] at hsumZ_ne
          refine ⟨e, Finset.mem_insert_self e _, ?_⟩
          by_cases hteZ : G.t e ∈ Z <;> by_cases hheZ : G.h e ∈ Z
          · simp [hteZ, hheZ] at hsumZ_ne
          · left; exact ⟨hteZ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hheZ⟩⟩
          · right; exact ⟨hheZ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hteZ⟩⟩
          · simp [hteZ, hheZ] at hsumZ_ne
      have hT'mem : T' ∈ allT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'conn, hT'card⟩
      have hT'wt : (∑ i ∈ T', t i) < ∑ i ∈ T, t i := by
        have hene : e ∉ T.erase f := fun h => he_notT (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hene]
        have hadd := Finset.add_sum_erase T t hfT
        linarith
      exact absurd (hTmin T' hT'mem) (not_le_of_gt hT'wt)
    -- Therefore (T ∩ F).card >= n - Comps.card >= ∑_{e ∈ F} p e!
    have hTF_card : ((n : ℝ) - (Comps.card : ℝ)) ≤ ((T ∩ F).card : ℝ) := by
      have hsub : Comps.biUnion (fun C => (T ∩ F) ∩ innerEdges G C) ⊆ T ∩ F := by
        intro e he; obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_inter.mp heC).1
      have hdisj' : (Comps : Set (Finset (Fin n))).PairwiseDisjoint (fun C => (T ∩ F) ∩ innerEdges G C) := by
        intro C1 hC1 C2 hC2 hne
        exact (hinner_disj hC1 hC2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hle_nat : (∑ C ∈ Comps, (C.card - 1)) ≤ (T ∩ F).card := by
        calc (∑ C ∈ Comps, (C.card - 1))
            ≤ ∑ C ∈ Comps, ((T ∩ F) ∩ innerEdges G C).card := Finset.sum_le_sum fun C hC => by
              have hc := connectsWith_card_ge G ((T ∩ F) ∩ innerEdges G C) C Finset.inter_subset_right (hTF_conn C hC)
              omega
          _ = (Comps.biUnion (fun C => (T ∩ F) ∩ innerEdges G C)).card := (Finset.card_biUnion hdisj').symm
          _ ≤ (T ∩ F).card := Finset.card_le_card hsub
      have hsum_nat : (∑ C ∈ Comps, (C.card - 1)) + Comps.card = n := by
        have h1 : (∑ C ∈ Comps, (C.card - 1)) + Comps.card = ∑ C ∈ Comps, C.card := by
          have : Comps.card = ∑ _C ∈ Comps, (1 : ℕ) := by simp
          rw [this, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro C hC
          have := Finset.card_pos.mpr (hcomp_ne C hC); omega
        linarith [hsum_card]
      have hle_real : ((∑ C ∈ Comps, (C.card - 1) : ℕ) : ℝ) ≤ ((T ∩ F).card : ℝ) := by exact_mod_cast hle_nat
      have hsum_real : ((∑ C ∈ Comps, (C.card - 1) : ℕ) : ℝ) + (Comps.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_nat
      linarith
    -- Complement! T = (T ∩ F) ∪ (T.filter (lam < t ·)) and univ = F ∪ (univ.filter (lam < t ·))!
    have hTsplit : (T ∩ F).card + (T.filter fun e => lam < t e).card = T.card := by
      have hd : Disjoint (T ∩ F) (T.filter fun e => lam < t e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have a := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have b := (Finset.mem_filter.mp h2).2; linarith
      have hu : (T ∩ F) ∪ (T.filter fun e => lam < t e) = T := by
        ext e; simp only [F, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt (t e) lam with hle | hgt
          · left; exact ⟨h, hle⟩
          · right; exact ⟨h, hgt⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hTcardR : (T.card : ℝ) = (n : ℝ) - 1 := by
      have : (T.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hT.2
      linarith
    have hpsplit : (∑ e ∈ F, p e) + (∑ e ∈ Finset.univ.filter (fun e => lam < t e), p e) = (n : ℝ) - 1 := by
      have hdisj : Disjoint F (Finset.univ.filter fun e => lam < t e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; linarith
      have hunion : F ∪ Finset.univ.filter (fun e => lam < t e) = Finset.univ := by
        ext e; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt (t e) lam
      rw [← Finset.sum_union hdisj, hunion, hpsum]
    have hTsplitR : ((T ∩ F).card : ℝ) + ((T.filter fun e => lam < t e).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hTsplit
    linarith
  -- Now peel off min positive value of t by strong induction on {e | 0 < t e}.card!
  suffices hpeel : ∀ k : ℕ, ∀ (w : Fin m → ℝ), (∀ e, 0 ≤ w e) →
      (Finset.univ.filter fun e => 0 < w e).card = k →
      (∀ lam : ℝ, 0 ≤ lam → ((T.filter fun e => lam < w e).card : ℝ) ≤
        ∑ e ∈ Finset.univ.filter (fun e => lam < w e), p e) →
      (∑ e ∈ T, w e) ≤ ∑ e : Fin m, p e * w e by
    exact hpeel _ t ht0 rfl (fun lam _ => hthresh lam)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw0 hk hth
    let S : Finset (Fin m) := Finset.univ.filter fun e => 0 < w e
    by_cases hS : S.Nonempty
    · obtain ⟨e0, he0S, he0min⟩ := Finset.exists_min_image S w hS
      let μ : ℝ := w e0
      have hμ : 0 < μ := (Finset.mem_filter.mp he0S).2
      let w' : Fin m → ℝ := fun e => if 0 < w e then w e - μ else 0
      have hw'0 : ∀ e, 0 ≤ w' e := fun e => by
        dsimp only [w']; split_ifs with h
        · have := he0min e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩); linarith
        · exact le_rfl
      have hS'_ss : (Finset.univ.filter fun e => 0 < w' e) ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun heq => ?_⟩
        · have h1 := (Finset.mem_filter.mp he).2
          dsimp only [w'] at h1
          by_cases h : 0 < w e
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩
          · simp [h] at h1
        · have : e0 ∈ Finset.univ.filter (fun e => 0 < w' e) := heq ▸ he0S
          have h1 := (Finset.mem_filter.mp this).2
          dsimp only [w', μ] at h1
          simp [hμ] at h1
      have hth' : ∀ lam : ℝ, 0 ≤ lam → ((T.filter fun e => lam < w' e).card : ℝ) ≤
          ∑ e ∈ Finset.univ.filter (fun e => lam < w' e), p e := by
        intro lam hlam
        have hflt : ∀ e : Fin m, lam < w' e ↔ lam + μ < w e := fun e => by
          dsimp only [w']; split_ifs with h
          · constructor <;> intro h1 <;> linarith
          · constructor <;> intro h1 <;> linarith
        have heq1 : T.filter (fun e => lam < w' e) = T.filter (fun e => lam + μ < w e) := by
          ext e; simp [hflt]
        have heq2 : Finset.univ.filter (fun e => lam < w' e) = Finset.univ.filter (fun e => lam + μ < w e) := by
          ext e; simp [hflt]
        rw [heq1, heq2]
        exact hth (lam + μ) (by linarith)
      have hih := ih _ (hk ▸ Finset.card_lt_card hS'_ss) w' hw'0 rfl hth'
      have hstep0 := hth 0 le_rfl
      have hT_decomp : (∑ e ∈ T, w e) = (∑ e ∈ T, w' e) + μ * ((T.filter fun e => 0 < w e).card : ℝ) := by
        have h1 : ∀ e ∈ T, w e = w' e + if 0 < w e then μ else 0 := fun e _ => by
          dsimp only [w']; split_ifs with h
          · ring
          · have := hw0 e; linarith
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp [Finset.sum_ite, mul_comm]
      have hp_decomp : (∑ e : Fin m, p e * w e) =
          (∑ e : Fin m, p e * w' e) + μ * (∑ e ∈ Finset.univ.filter (fun e => 0 < w e), p e) := by
        have h1 : ∀ e : Fin m, p e * w e = p e * w' e + if 0 < w e then μ * p e else 0 := fun e => by
          by_cases h : 0 < w e
          · simp only [w', if_pos h]; ring
          · have hwz : w e = 0 := le_antisymm (not_lt.mp h) (hw0 e)
            simp [w', h, hwz]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hwz : ∀ e, w e = 0 := fun e => by
        have : e ∉ S := hS ▸ Finset.notMem_empty e
        have h1 : ¬ 0 < w e := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
        linarith [hw0 e]
      simp [hwz]

-- ### Part 2D: Coordinatewise Cycle-Space Approximation (Lemma 26 of Jafari arXiv:2610.07034)

private lemma mat_sum_apply {α D : Type*} [Fintype D] (s : Finset α) (f : α → Matrix D D ℝ) (i j : D) :
    (∑ a ∈ s, f a) i j = ∑ a ∈ s, f a i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma rank1_mul_eq {D : Type*} [Fintype D] [DecidableEq D] (u v : D → ℝ) (i j : D) :
    (replicateCol Unit u * replicateRow Unit v) i j = u i * v j := by
  simp [Matrix.mul_apply, replicateCol, replicateRow]

private lemma det_posDef_add_rank1 {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℝ) (hsym : Aᵀ = A) (hpos : ∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v))
    (hdet : 0 < A.det) (w : ℝ) (hw : 0 ≤ w) (ξ : D → ℝ) :
    let A' := A + replicateCol Unit (w • ξ) * replicateRow Unit ξ
    A'ᵀ = A' ∧
    (∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A' *ᵥ v)) ∧
    A'.det = A.det * (1 + w * (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))) ∧
    0 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) ∧
    A.det ≤ A'.det := by
  intro A'
  have hsym' : A'ᵀ = A' := by
    ext i j
    simp only [A', Matrix.transpose_apply, Matrix.add_apply, rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
    rw [show A j i = Aᵀ i j from rfl, hsym]
    ring
  have hquad : ∀ v : D → ℝ, v ⬝ᵥ (A' *ᵥ v) = v ⬝ᵥ (A *ᵥ v) + w * (ξ ⬝ᵥ v) ^ 2 := by
    intro v
    dsimp only [A']
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp only [dotProduct, Matrix.mulVec, rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ i : D, v i * ∑ j : D, w * ξ i * ξ j * v j) =
        w * (∑ i : D, ξ i * v i) * (∑ j : D, ξ j * v j) := by
      calc (∑ i : D, v i * ∑ j : D, w * ξ i * ξ j * v j)
          = ∑ i : D, ∑ j : D, w * (ξ i * v i) * (ξ j * v j) := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i : D, w * (ξ i * v i) * ∑ j : D, ξ j * v j := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        _ = (∑ i : D, w * (ξ i * v i)) * ∑ j : D, ξ j * v j := (Finset.sum_mul _ _ _).symm
        _ = w * (∑ i : D, ξ i * v i) * ∑ j : D, ξ j * v j := by rw [← Finset.mul_sum]
    rw [h1]; ring
  have hpos' : ∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A' *ᵥ v) := fun v hv => by
    rw [hquad v]; have := hpos v hv; nlinarith [sq_nonneg (ξ ⬝ᵥ v)]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hdet_eq : A'.det = A.det * (1 + w * (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))) := by
    dsimp only [A']
    rw [Matrix.det_add_replicateCol_mul_replicateRow hunit (w • ξ) ξ]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, replicateRow, replicateCol, dotProduct, Matrix.mulVec,
      Pi.smul_apply, smul_eq_mul]
    calc (∑ i : D, ξ i * ∑ j : D, A⁻¹ i j * (w * ξ j))
        = ∑ i : D, w * (ξ i * ∑ j : D, A⁻¹ i j * ξ j) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
      _ = w * ∑ i : D, ξ i * ∑ j : D, A⁻¹ i j * ξ j := (Finset.mul_sum _ _ _).symm
  have hinv_nn : 0 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) := by
    let y : D → ℝ := A⁻¹ *ᵥ ξ
    have hAy : A *ᵥ y = ξ := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    have heq : ξ ⬝ᵥ y = y ⬝ᵥ (A *ᵥ y) := by
      rw [← hAy, dotProduct_comm]
    change 0 ≤ ξ ⬝ᵥ y
    rw [heq]
    by_cases hy : y = 0
    · simp [hy]
    · exact (hpos y hy).le
  refine ⟨hsym', hpos', hdet_eq, hinv_nn, ?_⟩
  rw [hdet_eq]
  nlinarith [mul_nonneg hw hinv_nn]

private lemma round_dist_le (y : ℝ) (z : ℤ) : |y - (round y : ℝ)| ≤ |y - (z : ℝ)| := by
  have h1 := abs_sub_round y
  by_cases h : |y - (z : ℝ)| < 1 / 2
  · have hz : round y = z := by
      rw [round_eq_iff]
      have hab := abs_lt.mp h
      constructor <;> linarith
    rw [hz]
  · push Not at h; linarith

private lemma continuous_abs_sub_round : Continuous (fun y : ℝ => |y - (round y : ℝ)|) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : |y - (round y : ℝ)| ≤ |x - (round x : ℝ)| + |y - x| := by
    calc |y - (round y : ℝ)| ≤ |y - (round x : ℝ)| := round_dist_le y (round x)
      _ = |(y - x) + (x - (round x : ℝ))| := by ring_nf
      _ ≤ |y - x| + |x - (round x : ℝ)| := abs_add_le _ _
      _ = |x - (round x : ℝ)| + |y - x| := add_comm _ _
  have h2 : |x - (round x : ℝ)| ≤ |y - (round y : ℝ)| + |y - x| := by
    calc |x - (round x : ℝ)| ≤ |x - (round y : ℝ)| := round_dist_le x (round y)
      _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
      _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _
      _ = |y - (round y : ℝ)| + |y - x| := by rw [abs_sub_comm, add_comm]
  rw [abs_lt]; constructor <;> linarith

private lemma coord_approx {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G)
    (T : Finset (Fin m)) (hT : IsSpanTree G T)
    (p : Fin m → ℝ) (hp0 : ∀ e, 0 < p e) (hp1 : ∀ e, p e < 1)
    (hpsum : (∑ e : Fin m, p e) = (n : ℝ) - 1)
    (hpsub : ∀ X : Finset (Fin n), X.Nonempty → (∑ e ∈ innerEdges G X, p e) ≤ (X.card : ℝ) - 1)
    (b : Fin m → ℝ) :
    let D := {f : Fin m // f ∈ Tᶜ}
    let U : Matrix (Fin m) D ℝ := fun e j => (cycleMatZ G T hT e j : ℝ)
    ∃ (x : D → ℝ) (z : Fin m → ℤ), ∀ e : Fin m, |(U *ᵥ x) e - b e - (z e : ℝ)| ≤ p e / 2 := by
  intro D U
  let ξ : Fin m → D → ℝ := fun e j => U e j
  let c : Fin m → ℝ := fun e => 1 - p e
  have hc0 : ∀ e, 0 < c e := fun e => by dsimp only [c]; linarith [hp1 e]
  -- Nonempty m and D (since ∑ p = n - 1 and p < 1 -> n - 1 < m -> Tᶜ nonempty if n >= 2; wait: what if n = 1?
  -- If n = 1, m = 0 (loopless!), ∀ e : Fin 0 is vacuous!)
  by_cases hm0 : m = 0
  · refine ⟨0, 0, fun e => Fin.elim0 (hm0 ▸ e)⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hD_ne : Nonempty D := by
    have hcard : T.card + Tᶜ.card = m := by simpa using Finset.card_add_card_compl T
    have hlt : (T.card : ℝ) < (m : ℝ) := by
      have h1 : (T.card : ℝ) = (n : ℝ) - 1 := by
        have : (T.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hT.2
        linarith
      have h2 : (∑ e : Fin m, p e) < ∑ _e : Fin m, (1 : ℝ) :=
        Finset.sum_lt_sum (fun e _ => (hp1 e).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hp1 _⟩
      simp at h2; linarith
    have hTlt : T.card < m := by exact_mod_cast hlt
    have hTc : 0 < Tᶜ.card := by omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hTc
    exact ⟨⟨f, hf⟩⟩
  -- Matrix M_S(t) = ∑ e ∈ S, exp(t e) ξ_e ξ_eᵀ
  let M_sub (S : Finset (Fin m)) (t : Fin m → ℝ) : Matrix D D ℝ :=
    ∑ e ∈ S, replicateCol Unit (Real.exp (t e) • ξ e) * replicateRow Unit (ξ e)
  let M_mat (t : Fin m → ℝ) : Matrix D D ℝ := M_sub Finset.univ t
  -- Fundamental property: for ANY spanning tree T', M_mat t is symmetric posdef, det > 0, and det >= exp(∑_{T'ᶜ} t)!
  have hM_props : ∀ (t : Fin m → ℝ) (T' : Finset (Fin m)), IsSpanTree G T' →
      (M_mat t)ᵀ = M_mat t ∧
      (∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M_mat t *ᵥ v)) ∧
      0 < (M_mat t).det ∧
      Real.exp (∑ e ∈ T'ᶜ, t e) ≤ (M_mat t).det := by
    intro t T' hT'
    have hcard_eq : Fintype.card {f : Fin m // f ∈ T'ᶜ} = Fintype.card D := by
      simp only [Fintype.card_coe, D]
      have h1 := Finset.card_add_card_compl T
      have h2 := Finset.card_add_card_compl T'
      have := hT.2; have := hT'.2; omega
    let eEq : {f : Fin m // f ∈ T'ᶜ} ≃ D := Fintype.equivOfCardEq hcard_eq
    let UsubZ : Matrix D D ℤ := fun i j => cycleMatZ G T hT (eEq.symm i).1 j
    let UsubR : Matrix D D ℝ := fun i j => (UsubZ i j : ℝ)
    have hdetZ := cycleMatZ_submatrix_det_sq_eq_one G T T' hT hT' eEq
    have hdetR : UsubR.det ^ 2 = 1 := by
      have hdet_map : UsubR.det = (UsubZ.det : ℝ) := ((Int.castRingHom ℝ).map_det UsubZ).symm
      rw [hdet_map]
      exact hdetZ
    have hdetR_ne : UsubR.det ≠ 0 := fun h => by rw [h] at hdetR; norm_num at hdetR
    -- Show M_sub T'ᶜ t = UsubRᵀ * diagonal (fun i => exp(t (eEq.symm i).1)) * UsubR
    have hbase_eq : M_sub T'ᶜ t =
        UsubRᵀ * Matrix.diagonal (fun i : D => Real.exp (t (eEq.symm i).1)) * UsubR := by
      ext j k
      dsimp only [M_sub]
      rw [mat_sum_apply]
      have hlhs : (∑ e ∈ T'ᶜ, (replicateCol Unit (Real.exp (t e) • ξ e) * replicateRow Unit (ξ e)) j k) =
          ∑ i : D, Real.exp (t (eEq.symm i).1) * ξ (eEq.symm i).1 j * ξ (eEq.symm i).1 k := by
        simp only [rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_attach (s := T'ᶜ), ← Finset.univ_eq_attach]
        exact (Equiv.sum_comp eEq.symm (fun f => Real.exp (t f.1) * ξ f.1 j * ξ f.1 k)).symm
      rw [hlhs, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      dsimp only [UsubR, UsubZ, ξ, U]
      ring
    have hbase_sym : (M_sub T'ᶜ t)ᵀ = M_sub T'ᶜ t := by
      rw [hbase_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hbase_pos : ∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M_sub T'ᶜ t *ᵥ v) := by
      intro v hv
      rw [hbase_eq]
      let y : D → ℝ := UsubR *ᵥ v
      have hy : y ≠ 0 := by
        intro h
        have hv0 : v = 0 := by
          have := congrArg (UsubR⁻¹ *ᵥ ·) h
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul UsubR (isUnit_iff_ne_zero.mpr hdetR_ne),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        exact hv hv0
      have hquad : v ⬝ᵥ ((UsubRᵀ * Matrix.diagonal (fun i : D => Real.exp (t (eEq.symm i).1)) * UsubR) *ᵥ v) =
          ∑ i : D, Real.exp (t (eEq.symm i).1) * (y i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, y]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hquad]
      obtain ⟨i0, hi0⟩ : ∃ i0 : D, y i0 ≠ 0 := by
        by_contra h; push Not at h; exact hy (funext h)
      exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ⟨i0, Finset.mem_univ i0, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi0)⟩
    have hbase_det : (M_sub T'ᶜ t).det = Real.exp (∑ e ∈ T'ᶜ, t e) := by
      rw [hbase_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      have hprod : (∏ i : D, Real.exp (t (eEq.symm i).1)) = Real.exp (∑ e ∈ T'ᶜ, t e) := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.sum_attach (s := T'ᶜ), ← Finset.univ_eq_attach]
        exact Equiv.sum_comp eEq.symm (fun f => t f.1)
      rw [hprod]
      calc UsubR.det * Real.exp (∑ e ∈ T'ᶜ, t e) * UsubR.det
          = UsubR.det ^ 2 * Real.exp (∑ e ∈ T'ᶜ, t e) := by ring
        _ = Real.exp (∑ e ∈ T'ᶜ, t e) := by rw [hdetR, one_mul]
    -- Now add remaining edges K ⊆ T' one by one via det_posDef_add_rank1!
    have hind : ∀ K : Finset (Fin m), Disjoint T'ᶜ K →
        (M_sub (T'ᶜ ∪ K) t)ᵀ = M_sub (T'ᶜ ∪ K) t ∧
        (∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M_sub (T'ᶜ ∪ K) t *ᵥ v)) ∧
        0 < (M_sub (T'ᶜ ∪ K) t).det ∧
        Real.exp (∑ e ∈ T'ᶜ, t e) ≤ (M_sub (T'ᶜ ∪ K) t).det := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.union_empty]
        exact ⟨hbase_sym, hbase_pos, hbase_det ▸ Real.exp_pos _, hbase_det.ge⟩
      | @insert a s ha ih =>
        intro hdisj
        have hdisj_s : Disjoint T'ᶜ s := hdisj.mono_right (Finset.subset_insert a s)
        have ha_not : a ∉ T'ᶜ ∪ s := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hdisj h1 (Finset.mem_insert_self a s)
          · exact ha h2
        obtain ⟨hsym, hpos, hdet_pos, hdet_ge⟩ := ih hdisj_s
        have hunion : M_sub (T'ᶜ ∪ insert a s) t =
            M_sub (T'ᶜ ∪ s) t + replicateCol Unit (Real.exp (t a) • ξ a) * replicateRow Unit (ξ a) := by
          rw [Finset.union_insert]
          dsimp only [M_sub]
          rw [Finset.sum_insert ha_not, add_comm]
        rw [hunion]
        obtain ⟨hsym', hpos', _, _, hle⟩ :=
          det_posDef_add_rank1 (M_sub (T'ᶜ ∪ s) t) hsym hpos hdet_pos (Real.exp (t a)) (Real.exp_pos _).le (ξ a)
        exact ⟨hsym', hpos', lt_of_lt_of_le hdet_pos hle, hdet_ge.trans hle⟩
    have hdisj : Disjoint T'ᶜ T' := disjoint_compl_left
    have hunion : T'ᶜ ∪ T' = Finset.univ := by ext e; simp; exact (em (e ∈ T')).symm
    have hres := hind T' hdisj
    rw [hunion] at hres
    exact hres
  -- For any 0 < ε < 1, prove there exist x ∈ [0,1]^D and z : Fin m → ℤ with |r e| ≤ (1 - (1 - ε) * c e)/2!
  have happrox_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ x : D → ℝ, (∀ j : D, x j ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ e : Fin m, |((U *ᵥ x) e - b e) - (round ((U *ᵥ x) e - b e) : ℝ)| ≤ (1 - (1 - ε) * c e) / 2 := by
    intro ε hε0 hε1
    let F : (Fin m → ℝ) → ℝ := fun t => Real.log (M_mat t).det - (1 - ε) * ∑ e : Fin m, c e * t e
    have hM_pos : ∀ t, 0 < (M_mat t).det := fun t => (hM_props t T hT).2.2.1
    -- Coercivity on [0, ∞)^m: F t >= ε * ∑ c e * t e
    have hF_coerc : ∀ t : Fin m → ℝ, (∀ e, 0 ≤ t e) → ε * (∑ e : Fin m, c e * t e) ≤ F t := by
      intro t ht0
      obtain ⟨T', hT', hT'le⟩ := min_spanTree_le_weight G hconn p (fun e => (hp0 e).le) hpsum hpsub t ht0
      have hdet_ge := (hM_props t T' hT').2.2.2
      have hlog_ge : (∑ e ∈ T'ᶜ, t e) ≤ Real.log (M_mat t).det := by
        have := (Real.le_log_iff_exp_le (hM_pos t)).mpr hdet_ge; exact this
      have hsum_compl : (∑ e ∈ T'ᶜ, t e) + (∑ e ∈ T', t e) = ∑ e : Fin m, t e :=
        Finset.sum_compl_add_sum T' t
      have hc_eq : (∑ e : Fin m, c e * t e) = (∑ e : Fin m, t e) - ∑ e : Fin m, p e * t e := by
        dsimp only [c]; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; ring
      dsimp only [F]
      linarith
    -- Global minimizer t* on [0, ∞)^m via compact cube [0, R]^m
    let cmin : ℝ := (Finset.univ.image c).min' (Finset.image_nonempty.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩)
    have hcmin_pos : 0 < cmin := by
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image c) (Finset.image_nonempty.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩))
      dsimp only [cmin]; rw [← he]; exact hc0 e
    have hcmin_le : ∀ e : Fin m, cmin ≤ c e := fun e =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem c (Finset.mem_univ e))
    let R : ℝ := (|F 0| + 1) / (ε * cmin)
    have hR0 : 0 ≤ R := by positivity
    let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hK_ne : K.Nonempty := ⟨0, fun e _ => ⟨le_rfl, hR0⟩⟩
    have hF_cont : Continuous F := by
      have hM_cont_ij : ∀ i j : D, Continuous (fun t => M_mat t i j) := by
        intro i j
        have heq : (fun t => M_mat t i j) = fun t => ∑ e : Fin m, Real.exp (t e) * ξ e i * ξ e j := by
          ext t; dsimp only [M_mat, M_sub]; rw [mat_sum_apply]
          apply Finset.sum_congr rfl; intro e _; rw [rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        exact continuous_finsetSum _ fun e _ =>
          ((Real.continuous_exp.comp (continuous_apply e)).mul continuous_const).mul continuous_const
      have hdet_cont : Continuous (fun t => (M_mat t).det) := by
        have heq : (fun t => (M_mat t).det) = fun t => ∑ σ : Equiv.Perm D, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : D, M_mat t (σ i) i := by
          ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [heq]
        exact continuous_finsetSum _ fun σ _ => continuous_const.mul (by
          induction (Finset.univ : Finset D) using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            have hstep : (fun t => ∏ i ∈ insert a s, M_mat t (σ i) i) =
                fun t => M_mat t (σ a) a * ∏ i ∈ s, M_mat t (σ i) i := by
              ext t; exact Finset.prod_insert ha
            rw [hstep]; exact (hM_cont_ij (σ a) a).mul ih)
      exact (Continuous.log hdet_cont (fun t => (hM_pos t).ne')).sub
        (continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)))
    obtain ⟨tstar, htstar_K, htstar_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
    have htstar_nn : ∀ e, 0 ≤ tstar e := fun e => (htstar_K e (Set.mem_univ e)).1
    have htstar_glob : ∀ t : Fin m → ℝ, (∀ e, 0 ≤ t e) → F tstar ≤ F t := by
      intro t ht0
      by_cases htK : t ∈ K
      · exact htstar_min htK
      · simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies] at htK
        push Not at htK
        obtain ⟨e0, he0⟩ := htK
        have he0gt : R < t e0 := he0 (ht0 e0)
        have hsum_ge : cmin * t e0 ≤ ∑ e : Fin m, c e * t e := by
          calc cmin * t e0 ≤ c e0 * t e0 := mul_le_mul_of_nonneg_right (hcmin_le e0) (ht0 e0)
            _ ≤ ∑ e : Fin m, c e * t e := Finset.single_le_sum (fun e _ => mul_nonneg (hc0 e).le (ht0 e)) (Finset.mem_univ e0)
        have hFt_big : |F 0| + 1 < F t := by
          have h1 : ε * (cmin * R) = |F 0| + 1 := by dsimp only [R]; field_simp [hε0.ne', hcmin_pos.ne']
          have h2 : ε * (cmin * R) < ε * (cmin * t e0) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he0gt hcmin_pos) hε0
          have h3 : ε * (cmin * t e0) ≤ ε * (∑ e : Fin m, c e * t e) := mul_le_mul_of_nonneg_left hsum_ge hε0.le
          linarith [hF_coerc t ht0]
        have h0K : (0 : Fin m → ℝ) ∈ K := fun _ _ => ⟨le_rfl, hR0⟩
        have hF0 : F tstar ≤ F 0 := htstar_min h0K
        linarith [le_abs_self (F 0)]
    -- Extract leverage bound ℓ_e >= (1 - ε) * c e via det_posDef_add_rank1 + log(1+y) <= y!
    let w : Fin m → ℝ := fun e => Real.exp (tstar e)
    let M : Matrix D D ℝ := M_mat tstar
    have hM_sym : Mᵀ = M := (hM_props tstar T hT).1
    have hM_pd : ∀ v : D → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := (hM_props tstar T hT).2.1
    have hM_det : 0 < M.det := (hM_props tstar T hT).2.2.1
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det.ne'
    let ell : Fin m → ℝ := fun e => w e * (ξ e ⬝ᵥ (M⁻¹ *ᵥ ξ e))
    have hell_ge : ∀ e : Fin m, (1 - ε) * c e ≤ ell e := by
      intro e
      have hstep : ∀ s : ℝ, 0 < s → (1 - ε) * c e * s ≤ (Real.exp s - 1) * ell e := by
        intro s hs
        let ts : Fin m → ℝ := Function.update tstar e (tstar e + s)
        have hts_nn : ∀ i, 0 ≤ ts i := fun i => by
          dsimp only [ts]; by_cases hi : i = e
          · subst hi; simp; linarith [htstar_nn i]
          · simp [hi, htstar_nn i]
        have hM_upd : M_mat ts = M + replicateCol Unit ((w e * (Real.exp s - 1)) • ξ e) * replicateRow Unit (ξ e) := by
          ext j k
          simp only [M_mat, M_sub, M, Matrix.add_apply, Matrix.sum_apply, rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
          have h1 : (∑ i : Fin m, Real.exp (ts i) * ξ i j * ξ i k) - (∑ i : Fin m, Real.exp (tstar i) * ξ i j * ξ i k) =
              w e * (Real.exp s - 1) * ξ e j * ξ e k := by
            rw [← Finset.sum_sub_distrib]
            have honly : ∀ i : Fin m,
                Real.exp (ts i) * ξ i j * ξ i k - Real.exp (tstar i) * ξ i j * ξ i k =
                if i = e then w e * (Real.exp s - 1) * ξ e j * ξ e k else 0 := by
              intro i; dsimp only [ts, w]
              by_cases hi : i = e
              · subst hi; simp [Real.exp_add]; ring
              · simp [hi]
            simp_rw [honly]; simp
          linarith
        have hdw : 0 ≤ w e * (Real.exp s - 1) :=
          mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp s])
        obtain ⟨_, _, hdet_s, hinv_nn, _⟩ := det_posDef_add_rank1 M hM_sym hM_pd hM_det (w e * (Real.exp s - 1)) hdw (ξ e)
        rw [← hM_upd] at hdet_s
        have h1pos : 0 < 1 + (Real.exp s - 1) * ell e := by
          have : 0 ≤ (Real.exp s - 1) * ell e := by
            dsimp only [ell]
            have : (Real.exp s - 1) * (w e * (ξ e ⬝ᵥ (M⁻¹ *ᵥ ξ e))) = (w e * (Real.exp s - 1)) * (ξ e ⬝ᵥ (M⁻¹ *ᵥ ξ e)) := by ring
            rw [this]; exact mul_nonneg hdw hinv_nn
          linarith
        have hlog_diff : Real.log (M_mat ts).det - Real.log M.det = Real.log (1 + (Real.exp s - 1) * ell e) := by
          rw [hdet_s, Real.log_mul hM_det.ne' (by
            have heq : 1 + w e * (Real.exp s - 1) * (ξ e ⬝ᵥ (M⁻¹ *ᵥ ξ e)) = 1 + (Real.exp s - 1) * ell e := by dsimp only [ell]; ring
            rw [heq]; exact h1pos.ne')]
          have heq : 1 + w e * (Real.exp s - 1) * (ξ e ⬝ᵥ (M⁻¹ *ᵥ ξ e)) = 1 + (Real.exp s - 1) * ell e := by dsimp only [ell]; ring
          rw [heq]; ring
        have hsum_diff : (∑ i : Fin m, c i * ts i) - (∑ i : Fin m, c i * tstar i) = c e * s := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∀ i : Fin m, c i * ts i - c i * tstar i = if i = e then c e * s else 0 := by
            intro i; dsimp only [ts]; by_cases hi : i = e
            · subst hi; simp; ring
            · simp [hi]
          simp_rw [h1]; simp
        have hmin := htstar_glob ts hts_nn
        dsimp only [F] at hmin
        dsimp only [M] at hlog_diff
        have hlog_le : Real.log (1 + (Real.exp s - 1) * ell e) ≤ (Real.exp s - 1) * ell e := by
          linarith [Real.log_le_sub_one_of_pos h1pos]
        have hmul_diff : (1 - ε) * (∑ i : Fin m, c i * ts i) - (1 - ε) * (∑ i : Fin m, c i * tstar i) = (1 - ε) * c e * s := by
          calc (1 - ε) * (∑ i : Fin m, c i * ts i) - (1 - ε) * (∑ i : Fin m, c i * tstar i)
              = (1 - ε) * ((∑ i : Fin m, c i * ts i) - (∑ i : Fin m, c i * tstar i)) := by ring
            _ = (1 - ε) * (c e * s) := by rw [hsum_diff]
            _ = (1 - ε) * c e * s := by ring
        linarith
      -- Divide by s > 0 and take s -> 0+ (since (exp s - 1)/s -> 1)
      have hdiv : ∀ s : ℝ, 0 < s → (1 - ε) * c e ≤ ((Real.exp s - 1) / s) * ell e := fun s hs => by
        have h1 := hstep s hs
        rw [show ((Real.exp s - 1) / s) * ell e = ((Real.exp s - 1) * ell e) / s by ring, le_div_iff₀ hs]
        exact h1
      have htend : Tendsto (fun s : ℝ => ((Real.exp s - 1) / s) * ell e) (𝓝[>] 0) (𝓝 (ell e)) := by
        have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
        simp only [Real.exp_zero, smul_eq_mul, inv_mul_eq_div] at hd
        simpa using hd.mul_const (ell e)
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hdiv)
    -- Now minimize Φ(x, z) = ∑ e, w e * ((U *ᵥ x) e - b e - z e)^2 via compact [0, 1]^D!
    let ψ : (D → ℝ) → ℝ := fun x => ∑ e : Fin m, w e * |((U *ᵥ x) e - b e) - (round ((U *ᵥ x) e - b e) : ℝ)| ^ 2
    let Q : Set (D → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
    have hQ_ne : Q.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    have hψ_cont : Continuous ψ := by
      refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
      have hlin : Continuous (fun x : D → ℝ => (U *ᵥ x) e - b e) := by
        have : (fun x : D → ℝ => (U *ᵥ x) e - b e) = fun x => (∑ j : D, U e j * x j) - b e := by
          ext x; simp [Matrix.mulVec, dotProduct]
        rw [this]
        exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).sub continuous_const
      exact (continuous_abs_sub_round.comp hlin).pow 2
    obtain ⟨xstar, hxstar_Q, hxstar_min⟩ := hQ_comp.exists_isMinOn hQ_ne hψ_cont.continuousOn
    let zstar : Fin m → ℤ := fun e => round ((U *ᵥ xstar) e - b e)
    let Φ : (D → ℝ) → (Fin m → ℤ) → ℝ := fun x z => ∑ e : Fin m, w e * ((U *ᵥ x) e - b e - (z e : ℝ)) ^ 2
    have hΦ_glob : ∀ (x : D → ℝ) (z : Fin m → ℤ), Φ xstar zstar ≤ Φ x z := by
      intro x z
      let fl : D → ℤ := fun j => ⌊x j⌋
      let x' : D → ℝ := fun j => x j - (fl j : ℝ)
      have hx'_Q : x' ∈ Q := fun j _ => ⟨sub_nonneg.mpr (Int.floor_le (x j)),
        by linarith [Int.lt_floor_add_one (x j)]⟩
      -- Shift z by U_Z *ᵥ fl (integer!) so U *ᵥ x' - b - z' = U *ᵥ x - b - z!
      let z' : Fin m → ℤ := fun e => z e - ∑ j : D, cycleMatZ G T hT e j * fl j
      have hsame : ∀ e : Fin m, (U *ᵥ x') e - b e - (z' e : ℝ) = (U *ᵥ x) e - b e - (z e : ℝ) := by
        intro e
        have hUx : (U *ᵥ x') e = (U *ᵥ x) e - ∑ j : D, (cycleMatZ G T hT e j : ℝ) * (fl j : ℝ) := by
          simp only [Matrix.mulVec, dotProduct, x', U]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hUx]
        dsimp only [z']
        push_cast
        ring
      have h1 : Φ xstar zstar = ψ xstar := by
        dsimp only [Φ, ψ, zstar]
        apply Finset.sum_congr rfl; intro e _; rw [sq_abs]
      have h2 : ψ x' ≤ Φ x' z' := by
        dsimp only [ψ, Φ]
        apply Finset.sum_le_sum; intro e _
        have hd := round_dist_le ((U *ᵥ x') e - b e) (z' e)
        have hsq : |((U *ᵥ x') e - b e) - (round ((U *ᵥ x') e - b e) : ℝ)| ^ 2 ≤
            ((U *ᵥ x') e - b e - (z' e : ℝ)) ^ 2 := by
          rw [← sq_abs (((U *ᵥ x') e - b e) - (z' e : ℝ))]
          nlinarith [abs_nonneg (((U *ᵥ x') e - b e) - (round ((U *ᵥ x') e - b e) : ℝ))]
        exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos (tstar e)).le
      have h3 : Φ x' z' = Φ x z := by
        dsimp only [Φ]; apply Finset.sum_congr rfl; intro e _; rw [hsame e]
      have hmin_x : ψ xstar ≤ ψ x' := hxstar_min hx'_Q
      linarith
    -- Residual r and first-order optimality ∑ e, w e * r e * (ξ e ⬝ᵥ h) = 0
    let r : Fin m → ℝ := fun e => (U *ᵥ xstar) e - b e - (zstar e : ℝ)
    have horth : ∀ h : D → ℝ, (∑ e : Fin m, w e * r e * (ξ e ⬝ᵥ h)) = 0 := by
      intro h
      let A2 : ℝ := ∑ e : Fin m, w e * (ξ e ⬝ᵥ h) ^ 2
      let B1 : ℝ := ∑ e : Fin m, w e * r e * (ξ e ⬝ᵥ h)
      have hquad : ∀ τ : ℝ, 0 ≤ 2 * τ * B1 + τ ^ 2 * A2 := by
        intro τ
        have hm := hΦ_glob (xstar + τ • h) zstar
        have hexp : Φ (xstar + τ • h) zstar - Φ xstar zstar = 2 * τ * B1 + τ ^ 2 * A2 := by
          dsimp only [Φ, B1, A2]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _
          have hlin : (U *ᵥ (xstar + τ • h)) e - b e - (zstar e : ℝ) = r e + τ * (ξ e ⬝ᵥ h) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]; dsimp only [r, ξ]; simp [Matrix.mulVec]; ring
          rw [hlin]; ring
        linarith
      by_contra hB
      have hA_nn : 0 ≤ A2 := Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      rcases hA_nn.eq_or_lt with hA0 | hApos
      · have := hquad (-B1)
        rw [← hA0] at this; nlinarith [sq_pos_of_ne_zero hB]
      · have := hquad (-B1 / A2)
        have heq : 2 * (-B1 / A2) * B1 + (-B1 / A2) ^ 2 * A2 = -(B1 ^ 2 / A2) := by field_simp [hApos.ne']; ring
        rw [heq] at this
        have hpos : 0 < B1 ^ 2 / A2 := div_pos (sq_pos_of_ne_zero hB) hApos
        linarith
    -- Unit-shift exchange for each edge i and sign s ∈ {1, -1}!
    refine ⟨xstar, fun j => hxstar_Q j (Set.mem_univ j), fun i => ?_⟩
    let hi : D → ℝ := w i • (M⁻¹ *ᵥ ξ i)
    have hMhi : M *ᵥ hi = w i • ξ i := by
      dsimp only [hi]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hquad_hi : (∑ e : Fin m, w e * (ξ e ⬝ᵥ hi) ^ 2) = w i * ell i := by
      have h1 : (∑ e : Fin m, w e * (ξ e ⬝ᵥ hi) ^ 2) = hi ⬝ᵥ (M *ᵥ hi) := by
        dsimp only [M, M_mat, M_sub, w]
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, rank1_mul_eq, Pi.smul_apply, smul_eq_mul]
        have hswap : (∑ j : D, hi j * ∑ k : D, (∑ e : Fin m, Real.exp (tstar e) * ξ e j * ξ e k) * hi k) =
            ∑ e : Fin m, Real.exp (tstar e) * (∑ j : D, ξ e j * hi j) * (∑ k : D, ξ e k * hi k) := by
          have ha : ∀ j : D, hi j * ∑ k : D, (∑ e : Fin m, Real.exp (tstar e) * ξ e j * ξ e k) * hi k =
              ∑ e : Fin m, Real.exp (tstar e) * (ξ e j * hi j) * (∑ k : D, ξ e k * hi k) := by
            intro j
            rw [Finset.mul_sum]
            have h2 : (∑ k : D, hi j * ((∑ e : Fin m, Real.exp (tstar e) * ξ e j * ξ e k) * hi k)) =
                ∑ k : D, ∑ e : Fin m, Real.exp (tstar e) * (ξ e j * hi j) * (ξ e k * hi k) := by
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
            rw [h2, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
          simp_rw [ha]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hswap]; apply Finset.sum_congr rfl; intro e _; ring
      rw [h1, hMhi]
      dsimp only [hi, ell]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hxi_hi : ξ i ⬝ᵥ hi = ell i := by
      dsimp only [hi, ell]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hshift : ∀ s : ℤ, s = 1 ∨ s = -1 → 0 ≤ w i * (1 - ell i - 2 * (s : ℝ) * r i) := by
      intro s hs
      have hs2 : ((s : ℝ)) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      let znew : Fin m → ℤ := fun e => zstar e + if e = i then s else 0
      have hm := hΦ_glob (xstar + (s : ℝ) • hi) znew
      have hexp : Φ (xstar + (s : ℝ) • hi) znew - Φ xstar zstar = w i * (1 - ell i - 2 * (s : ℝ) * r i) := by
        have hstep : ∀ e : Fin m,
            w e * ((U *ᵥ (xstar + (s : ℝ) • hi)) e - b e - (znew e : ℝ)) ^ 2 - w e * (r e) ^ 2 =
            2 * (s : ℝ) * (w e * r e * (ξ e ⬝ᵥ hi)) + w e * (ξ e ⬝ᵥ hi) ^ 2 +
            if e = i then w i * (1 - 2 * ell i - 2 * (s : ℝ) * r i) else 0 := by
          intro e
          have hlin : (U *ᵥ (xstar + (s : ℝ) • hi)) e - b e - (znew e : ℝ) =
              r e + (s : ℝ) * (ξ e ⬝ᵥ hi) - (if e = i then (s : ℝ) else 0) := by
            have hUh : (U *ᵥ hi) e = ξ e ⬝ᵥ hi := rfl
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hUh]
            dsimp only [r, znew]
            push_cast
            split_ifs <;> ring
          rw [hlin]
          by_cases hei : e = i
          · subst hei; simp only [if_true, hxi_hi]
            calc w e * (r e + (s : ℝ) * ell e - (s : ℝ)) ^ 2 - w e * r e ^ 2
                = 2 * (s : ℝ) * (w e * r e * ell e) + w e * ((s : ℝ) ^ 2) * ell e ^ 2 +
                  w e * ((s : ℝ) ^ 2 - 2 * ((s : ℝ) ^ 2) * ell e - 2 * (s : ℝ) * r e) := by ring
              _ = 2 * (s : ℝ) * (w e * r e * ell e) + w e * ell e ^ 2 +
                  w e * (1 - 2 * ell e - 2 * (s : ℝ) * r e) := by rw [hs2]; ring
          · simp only [hei, if_false, add_zero, sub_zero]
            calc w e * (r e + (s : ℝ) * (ξ e ⬝ᵥ hi)) ^ 2 - w e * r e ^ 2
                = 2 * (s : ℝ) * (w e * r e * (ξ e ⬝ᵥ hi)) + w e * ((s : ℝ) ^ 2) * (ξ e ⬝ᵥ hi) ^ 2 := by ring
              _ = 2 * (s : ℝ) * (w e * r e * (ξ e ⬝ᵥ hi)) + w e * (ξ e ⬝ᵥ hi) ^ 2 := by rw [hs2]; ring
        dsimp only [Φ]
        rw [← Finset.sum_sub_distrib]
        have hsum_eq : (∑ e : Fin m, (w e * ((U *ᵥ (xstar + (s : ℝ) • hi)) e - b e - (znew e : ℝ)) ^ 2 - w e * r e ^ 2)) =
            2 * (s : ℝ) * (∑ e : Fin m, w e * r e * (ξ e ⬝ᵥ hi)) + (∑ e : Fin m, w e * (ξ e ⬝ᵥ hi) ^ 2) +
            w i * (1 - 2 * ell i - 2 * (s : ℝ) * r i) := by
          rw [Finset.sum_congr rfl (fun e _ => hstep e), Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          simp
        rw [hsum_eq, horth hi, hquad_hi]
        ring
      linarith
    have hp1' := hshift 1 (Or.inl rfl)
    have hm1' := hshift (-1) (Or.inr rfl)
    push_cast at hp1' hm1'
    have hwi : 0 < w i := Real.exp_pos _
    have hle1 : 2 * r i ≤ 1 - ell i := by nlinarith
    have hle2 : -(2 * r i) ≤ 1 - ell i := by nlinarith
    have hab : |r i| ≤ (1 - ell i) / 2 := by rw [abs_le]; constructor <;> linarith
    have hell := hell_ge i
    dsimp only [r, zstar] at hab
    linarith
  -- Compactness as ε_k = 1 / (k + 2) → 0 on Q = [0, 1]^D!
  let Q : Set (D → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have heps_mem : ∀ k : ℕ, 0 < eps k ∧ eps k < 1 := fun k => by
    dsimp only [eps]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let seq : ℕ → (D → ℝ) := fun k => Classical.choose (happrox_eps (eps k) (heps_mem k).1 (heps_mem k).2)
  have hseq_spec : ∀ k : ℕ, (∀ j : D, seq k j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ e : Fin m, |((U *ᵥ seq k) e - b e) - (round ((U *ᵥ seq k) e - b e) : ℝ)| ≤ (1 - (1 - eps k) * c e) / 2 :=
    fun k => Classical.choose_spec (happrox_eps (eps k) (heps_mem k).1 (heps_mem k).2)
  obtain ⟨x_lim, _, φ, hφ_mono, hφ_tend⟩ := hQ_comp.tendsto_subseq (fun k => fun j _ => (hseq_spec k).1 j)
  refine ⟨x_lim, fun e => round ((U *ᵥ x_lim) e - b e), fun e => ?_⟩
  have hcont_e : Continuous (fun x : D → ℝ => |((U *ᵥ x) e - b e) - (round ((U *ᵥ x) e - b e) : ℝ)|) := by
    have hlin : Continuous (fun x : D → ℝ => (U *ᵥ x) e - b e) := by
      have : (fun x : D → ℝ => (U *ᵥ x) e - b e) = fun x => (∑ j : D, U e j * x j) - b e := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [this]
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).sub continuous_const
    exact continuous_abs_sub_round.comp hlin
  have htend_lhs := (hcont_e.continuousAt.tendsto.comp hφ_tend)
  have htend_rhs : Tendsto (fun k : ℕ => (1 - (1 - eps (φ k)) * c e) / 2) atTop (𝓝 (p e / 2)) := by
    have he0 : Tendsto (fun k : ℕ => eps (φ k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      have h2 : Tendsto eps atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
      exact h2.comp hφ_mono.tendsto_atTop
    have h3 : Tendsto (fun k : ℕ => (1 - (1 - eps (φ k)) * c e) / 2) atTop (𝓝 ((1 - (1 - 0) * c e) / 2)) :=
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.sub he0).mul_const (c e))).div_const 2)
    have hpe : (1 - (1 - 0) * c e) / 2 = p e / 2 := by dsimp only [c]; ring
    rwa [hpe] at h3
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall fun k => (hseq_spec (φ k)).2 e)

private lemma coord_approx_mod3 {n m : ℕ} (G : MGraph n m) (hconn : IsGraphConn G)
    (p : Fin m → ℝ) (hp0 : ∀ e, 0 < p e) (hp1 : ∀ e, p e < 1)
    (hpsum : (∑ e : Fin m, p e) = (n : ℝ) - 1)
    (hpsub : ∀ X : Finset (Fin n), X.Nonempty → (∑ e ∈ innerEdges G X, p e) ≤ (X.card : ℝ) - 1)
    (β : Fin n → ZMod 3) (hβ : (∑ v : Fin n, β v) = 0) :
    ∃ (u : Fin m → ℝ) (η : Fin n → ℤ),
      (∀ e : Fin m, |u e| ≤ 3 * p e) ∧
      (∀ v : Fin n, bdryR G u v = (η v : ℝ)) ∧
      (∑ v : Fin n, η v) = 0 ∧
      (∀ v : Fin n, (η v : ZMod 3) = β v) ∧
      (∀ v : Fin n, 2 ∣ ((deg G v : ℤ) + η v)) := by
  obtain ⟨T, hT⟩ := exists_spanTree G hconn
  -- Lift β to balanced γ : Fin n → ℤ
  have h0 : 0 < n := hconn.1
  let v0 : Fin n := ⟨0, h0⟩
  let γ : Fin n → ℤ := fun v =>
    if v = v0 then -(∑ w ∈ Finset.univ.erase v0, (β w).val) else ((β v).val : ℤ)
  have hγ_sum : (∑ v : Fin n, γ v) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ v0)]
    have h1 : (∑ w ∈ Finset.univ.erase v0, γ w) = ∑ w ∈ Finset.univ.erase v0, ((β w).val : ℤ) := by
      apply Finset.sum_congr rfl; intro w hw; simp [γ, (Finset.mem_erase.mp hw).1]
    rw [h1]; simp [γ]
  have hγ_mod : ∀ v : Fin n, (γ v : ZMod 3) = β v := by
    intro v
    by_cases hv : v = v0
    · subst hv; dsimp only [γ]; rw [if_pos rfl]
      push_cast
      have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ v0)
      have h2 : (∑ w ∈ Finset.univ.erase v0, ((β w).val : ZMod 3)) = ∑ w ∈ Finset.univ.erase v0, β w := by
        apply Finset.sum_congr rfl; intro w _; exact ZMod.natCast_zmod_val (β w)
      rw [h2]; linear_combination -h1 - hβ
    · dsimp only [γ]; rw [if_neg hv]; exact_mod_cast ZMod.natCast_zmod_val (β v)
  let target : Fin n → ℤ := fun v => 2 * (γ v + bdry G (fun _ => 1) v)
  have htarget_sum : (∑ v : Fin n, target v) = 0 := by
    dsimp only [target]; rw [← Finset.mul_sum, Finset.sum_add_distrib, hγ_sum, sum_bdry_univ]; simp
  let a : Fin m → ℤ := spanTreeRoute G T hT target htarget_sum
  have ha_spec := (spanTreeRoute_spec G T hT target htarget_sum).2
  let b : Fin m → ℝ := fun e => (1 / 2 - (a e : ℝ)) / 3
  obtain ⟨x, z, hxz⟩ := coord_approx G hconn T hT p hp0 hp1 hpsum hpsub b
  let D := {f : Fin m // f ∈ Tᶜ}
  let U : Matrix (Fin m) D ℝ := fun e j => (cycleMatZ G T hT e j : ℝ)
  let u : Fin m → ℝ := fun e => 6 * ((U *ᵥ x) e - b e - (z e : ℝ))
  let η : Fin n → ℤ := fun v => 2 * bdry G a v - bdry G (fun _ => 1) v - 6 * bdry G z v
  have hbdryU : ∀ v : Fin n, bdryR G (U *ᵥ x) v = 0 := by
    intro v
    unfold bdryR
    have h1 : ∀ e : Fin m,
        ((if G.h e = v then (U *ᵥ x) e else 0) - (if G.t e = v then (U *ᵥ x) e else 0)) =
        ∑ j : D, x j * ((if G.h e = v then U e j else 0) - (if G.t e = v then U e j else 0)) := by
      intro e
      simp only [Matrix.mulVec, dotProduct]
      by_cases hh : G.h e = v <;> by_cases ht : G.t e = v
      · simp [hh, ht]
      · simp [hh, ht]; apply Finset.sum_congr rfl; intro j _; ring
      · simp [hh, ht]; apply Finset.sum_congr rfl; intro j _; ring
      · simp [hh, ht]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.mul_sum]
    have hZ := fundCycle_bdry_zero G T hT j.1 v
    have hR : (∑ e : Fin m, ((if G.h e = v then U e j else 0) - (if G.t e = v then U e j else 0))) =
        (bdry G (fundCycle G T hT j.1) v : ℝ) := by
      unfold bdry; simp only [Int.cast_sum, Int.cast_sub]; apply Finset.sum_congr rfl; intro e _; dsimp only [U, cycleMatZ]; split_ifs <;> simp
    rw [hR, hZ]; simp
  refine ⟨u, η, fun e => ?_, fun v => ?_, ?_, fun v => ?_, fun v => ?_⟩
  · dsimp only [u]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith [hxz e]
  · have hu_eq : ∀ e : Fin m, u e = 6 * (U *ᵥ x) e + 2 * (a e : ℝ) - 1 - 6 * (z e : ℝ) := fun e => by
      dsimp only [u, b]; ring
    have hlin : bdryR G u v = 6 * bdryR G (U *ᵥ x) v + 2 * (bdry G a v : ℝ) -
        (bdry G (fun _ => 1) v : ℝ) - 6 * (bdry G z v : ℝ) := by
      unfold bdryR bdry; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; rw [hu_eq e]; split_ifs <;> ring
    rw [hlin, hbdryU v]; dsimp only [η]; push_cast; ring
  · dsimp only [η]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_bdry_univ, sum_bdry_univ, sum_bdry_univ]
    simp
  · dsimp only [η]; rw [ha_spec v]; dsimp only [target]
    have h3 : 2 * (2 * (γ v + bdry G (fun _ => 1) v)) - bdry G (fun _ => 1) v - 6 * bdry G z v =
        γ v + 3 * (γ v + bdry G (fun _ => 1) v - 2 * bdry G z v) := by ring
    rw [h3]; push_cast
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, zero_mul, add_zero, hγ_mod v]
  · dsimp only [η]
    have hpar1 : (deg G v : ℤ) - bdry G (fun _ => 1) v =
        2 * (Finset.univ.filter fun e : Fin m => G.t e = v).card := by
      unfold deg bdry
      rw [Finset.card_filter, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _
      have hne := G.loopless e
      by_cases ht : G.t e = v <;> by_cases hh : G.h e = v
      · exact absurd (ht.trans hh.symm) hne
      · simp [ht, hh]
      · simp [ht, hh]
      · simp [ht, hh]
    refine ⟨bdry G a v - 3 * bdry G z v + (Finset.univ.filter fun e : Fin m => G.t e = v).card, ?_⟩
    linarith

-- ### Part 3A: Lemma 17 (Uniform Density -> Z3-Connected) and Theorem 14 (Reduced -> Simple & (3,6)-Sparse)

private lemma compl_nonempty_of_ne_univ {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply hS
  have := congrArg (fun A : Finset α => Aᶜ) h
  simpa using this

private lemma bond_cut_le_sub_n_add_two {n m : ℕ} (G : MGraph n m) (S : Finset (Fin n))
    (hbond : IsBond G S) :
    (cutEdges G S).card + n ≤ m + 2 := by
  obtain ⟨hSne, hSnu, hSconn, hSc_conn⟩ := hbond
  obtain ⟨T1, hT1sub, _, hT1card⟩ := exists_min_connecting G S hSconn
  obtain ⟨T2, hT2sub, _, hT2card⟩ := exists_min_connecting G Sᶜ hSc_conn
  have h1 : S.card ≤ (innerEdges G S).card + 1 := by
    have := Finset.card_le_card hT1sub; omega
  have h2 : Sᶜ.card ≤ (innerEdges G Sᶜ).card + 1 := by
    have := Finset.card_le_card hT2sub; omega
  have hpart : (innerEdges G S).card + (innerEdges G Sᶜ).card + (cutEdges G S).card = m := by
    have hd1 : Disjoint (innerEdges G S) (innerEdges G Sᶜ) := by
      rw [Finset.disjoint_left]; intro e h1' h2'
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2').2.1) (Finset.mem_filter.mp h1').2.1
    have hd2 : Disjoint (innerEdges G S ∪ innerEdges G Sᶜ) (cutEdges G S) := by
      rw [Finset.disjoint_left]; intro e h1' h2'
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2'
      rcases Finset.mem_union.mp h1' with ha | hb
      · have := (Finset.mem_filter.mp ha).2; exact h2' (by simp [this.1, this.2])
      · have := (Finset.mem_filter.mp hb).2
        exact h2' (by simp [Finset.mem_compl.mp this.1, Finset.mem_compl.mp this.2])
    have hunion : (innerEdges G S ∪ innerEdges G Sᶜ) ∪ cutEdges G S = Finset.univ := by
      ext e
      simp only [innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, iff_true]
      by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S <;> simp [ht, hh]
    have hcard := Finset.card_union_of_disjoint hd2
    rw [hunion, Finset.card_union_of_disjoint hd1] at hcard
    simpa using hcard.symm
  have hSc : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  omega

private lemma lemma17_uniform_density {n m : ℕ} (G : MGraph n m) (hn : 3 ≤ n)
    (hm : 3 * n - 5 ≤ m)
    (hdense : ∀ Y : Finset (Fin n), Y.Nonempty → Y ≠ Finset.univ →
      ((innerEdges G Y).card : ℝ) ≤ (m : ℝ) / ((n : ℝ) - 1) * ((Y.card : ℝ) - 1)) :
    Z3Connected G := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Step 1: G is connected
  have hconn : IsGraphConn G := by
    refine ⟨by omega, fun S hSne hSnu => ?_⟩
    by_contra hcut_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hcut_emp
    have hSc_ne : Sᶜ.Nonempty := compl_nonempty_of_ne_univ hSnu
    have hSc_nu : Sᶜ ≠ Finset.univ := fun h => by
      have : S = ∅ := by simpa using congrArg (fun A : Finset (Fin n) => Aᶜ) h
      exact hSne.ne_empty this
    have hd1 : Disjoint (innerEdges G S) (innerEdges G Sᶜ) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
    have hunion : innerEdges G S ∪ innerEdges G Sᶜ = Finset.univ := by
      ext e
      simp only [innerEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, iff_true]
      by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S
      · left; exact ⟨ht, hh⟩
      · exfalso; have : e ∈ cutEdges G S := by simp [cutEdges, ht, hh]
        rw [hcut_emp] at this; exact Finset.notMem_empty e this
      · exfalso; have : e ∈ cutEdges G S := by simp [cutEdges, ht, hh]
        rw [hcut_emp] at this; exact Finset.notMem_empty e this
      · right; exact ⟨ht, hh⟩
    have hm_eq : (innerEdges G S).card + (innerEdges G Sᶜ).card = m := by
      have := Finset.card_union_of_disjoint hd1; rw [hunion] at this; simpa using this.symm
    have hSc_card : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_add_card_compl S : S.card + Sᶜ.card = n)
    have h1 := hdense S hSne hSnu
    have h2 := hdense Sᶜ hSc_ne hSc_nu
    have hm_eqR : ((innerEdges G S).card : ℝ) + ((innerEdges G Sᶜ).card : ℝ) = (m : ℝ) := by
      exact_mod_cast hm_eq
    have hsum : (m : ℝ) ≤ (m : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      calc (m : ℝ) = ((innerEdges G S).card : ℝ) + ((innerEdges G Sᶜ).card : ℝ) := hm_eqR.symm
        _ ≤ (m : ℝ) / ((n : ℝ) - 1) * ((S.card : ℝ) - 1) + (m : ℝ) / ((n : ℝ) - 1) * ((Sᶜ.card : ℝ) - 1) := add_le_add h1 h2
        _ = (m : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) - 2) := by rw [← mul_add]; congr 1; linarith
    have hlt : (m : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) - 2) < (m : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn1_pos]; nlinarith
    linarith
  -- Step 2: Apply coord_approx_mod3 with uniform p e = (n - 1) / m
  intro β hβ
  let p : Fin m → ℝ := fun _ => ((n : ℝ) - 1) / (m : ℝ)
  have hp0 : ∀ e, 0 < p e := fun _ => div_pos hn1_pos hm_pos
  have hp1 : ∀ e, p e < 1 := fun _ => by
    dsimp only [p]; rw [div_lt_one hm_pos]
    have : (n : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : n < m + 1)
    linarith
  have hpsum : (∑ e : Fin m, p e) = (n : ℝ) - 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hpsub : ∀ X : Finset (Fin n), X.Nonempty → (∑ e ∈ innerEdges G X, p e) ≤ (X.card : ℝ) - 1 := by
    intro X hXne
    simp only [p, Finset.sum_const, nsmul_eq_mul]
    by_cases hXu : X = Finset.univ
    · subst hXu
      have hi : (innerEdges G Finset.univ).card = m := by simp [innerEdges]
      rw [hi, Finset.card_univ, Fintype.card_fin]
      have : (m : ℝ) * (((n : ℝ) - 1) / (m : ℝ)) = (n : ℝ) - 1 := by field_simp [hm_pos.ne']
      linarith
    · have hd := hdense X hXne hXu
      have hmul := mul_le_mul_of_nonneg_right hd (div_nonneg hn1_pos.le hm_pos.le)
      have heq : (m : ℝ) / ((n : ℝ) - 1) * ((X.card : ℝ) - 1) * (((n : ℝ) - 1) / (m : ℝ)) =
          (X.card : ℝ) - 1 := by field_simp [hm_pos.ne', hn1_pos.ne']
      linarith
  obtain ⟨u, η, hu_bd, hbdry, hη_sum, hη_mod, hη_par⟩ :=
    coord_approx_mod3 G hconn p hp0 hp1 hpsum hpsub β hβ
  -- Step 3: Verify |η(S)| <= |δ_G(S)| on every bond S via parity!
  have hbond_ok : ∀ S : Finset (Fin n), IsBond G S → |∑ v ∈ S, η v| ≤ (cutEdges G S).card := by
    intro S hbond
    let c : ℕ := (cutEdges G S).card
    have hc_lt : c < m := by
      have h := bond_cut_le_sub_n_add_two G S hbond
      omega
    have h3p : 3 * (((n : ℝ) - 1) / (m : ℝ)) ≤ 1 + 2 / (m : ℝ) := by
      have hmR : 3 * (n : ℝ) ≤ (m : ℝ) + 5 := by exact_mod_cast (by omega : 3 * n ≤ m + 5)
      rw [show 1 + 2 / (m : ℝ) = ((m : ℝ) + 2) / (m : ℝ) by field_simp [hm_pos.ne']]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hm_pos]
      linarith
    have habsR : |((∑ v ∈ S, η v : ℤ) : ℝ)| < (c : ℝ) + 2 := by
      have heq : ((∑ v ∈ S, η v : ℤ) : ℝ) = ∑ v ∈ S, bdryR G u v := by
        push_cast; apply Finset.sum_congr rfl; intro v _; exact (hbdry v).symm
      rw [heq]
      have h1 := abs_sum_bdryR_le_cut G u S
      have h2 : (∑ e ∈ cutEdges G S, |u e|) ≤ (c : ℝ) * (1 + 2 / (m : ℝ)) := by
        calc (∑ e ∈ cutEdges G S, |u e|)
            ≤ ∑ _e ∈ cutEdges G S, (1 + 2 / (m : ℝ)) := Finset.sum_le_sum fun e _ => (hu_bd e).trans h3p
          _ = (c : ℝ) * (1 + 2 / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcR : (c : ℝ) < (m : ℝ) := by exact_mod_cast hc_lt
      have h3 : (c : ℝ) * (1 + 2 / (m : ℝ)) < (c : ℝ) + 2 := by
        have hdiv : (c : ℝ) * (2 / (m : ℝ)) < 2 := by
          rw [show (c : ℝ) * (2 / (m : ℝ)) = 2 * (c : ℝ) / (m : ℝ) by ring, div_lt_iff₀ hm_pos]
          linarith
        linarith
      linarith
    have habsZ : |∑ v ∈ S, η v| < (c : ℤ) + 2 := by
      have : ((|∑ v ∈ S, η v| : ℤ) : ℝ) < ((c : ℤ) + 2 : ℤ) := by simpa using habsR
      exact_mod_cast this
    -- Parity: 2 ∣ (c + ∑ v ∈ S, η v)
    have hparS : 2 ∣ ((c : ℤ) + ∑ v ∈ S, η v) := by
      have hsum_par : 2 ∣ ∑ v ∈ S, ((deg G v : ℤ) + η v) := Finset.dvd_sum fun v _ => hη_par v
      rw [Finset.sum_add_distrib] at hsum_par
      have hdegS : (∑ v ∈ S, (deg G v : ℤ)) = 2 * (innerEdges G S).card + (c : ℤ) := by
        exact_mod_cast sum_deg_subset G S
      rw [hdegS] at hsum_par
      have : (2 * ((innerEdges G S).card : ℤ) + (c : ℤ)) + ∑ v ∈ S, η v =
          2 * ((innerEdges G S).card : ℤ) + ((c : ℤ) + ∑ v ∈ S, η v) := by ring
      rw [this] at hsum_par
      exact (Int.dvd_add_right (dvd_mul_right 2 _)).mp hsum_par
    obtain ⟨q, hq⟩ := hparS
    rcases le_or_gt 0 (∑ v ∈ S, η v) with hnn | hng
    · rw [abs_of_nonneg hnn] at habsZ ⊢; omega
    · rw [abs_of_neg hng] at habsZ ⊢; omega
  obtain ⟨o, ho⟩ := hakimi_bonds G hconn η hη_sum hη_par hbond_ok
  exact ⟨o, fun v => by rw [ho v, hη_mod v]⟩

private def Z3Reduced {n m : ℕ} (G : MGraph n m) : Prop :=
  ∀ (k r : ℕ) (Vsub : Fin k ↪ Fin n) (Esub : Fin r ↪ Fin m) (Q : MGraph k r),
    2 ≤ k → 0 < r →
    (∀ j : Fin r, G.t (Esub j) = Vsub (Q.t j)) →
    (∀ j : Fin r, G.h (Esub j) = Vsub (Q.h j)) →
    ¬ Z3Connected Q

private lemma parallel_z3Connected (Q : MGraph 2 2) : Z3Connected Q := by
  intro β hβ
  have hsum : β 0 + β 1 = 0 := by simpa [Fin.sum_univ_two] using hβ
  -- Each edge of Q connects 0 and 1 (loopless!). Orientation b on edge i gives s_i ∈ {±1} at vertex 1!
  let sgn (i : Fin 2) (b : Bool) : ℤ :=
    (if Q.h i = 1 then (if b then 1 else -1) else 0) -
    (if Q.t i = 1 then (if b then 1 else -1) else 0)
  have hsgn_pm : ∀ i : Fin 2, ∃ b0 b1 : Bool, sgn i b0 = 1 ∧ sgn i b1 = -1 := by
    intro i
    have hne := Q.loopless i
    have hcases : (Q.t i = 0 ∧ Q.h i = 1) ∨ (Q.t i = 1 ∧ Q.h i = 0) := by
      generalize ht : Q.t i = a
      generalize hh : Q.h i = b
      rw [ht, hh] at hne
      fin_cases a <;> fin_cases b
      · exact absurd rfl hne
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    rcases hcases with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨true, false, by simp [sgn, ht, hh], by simp [sgn, ht, hh]⟩
    · exact ⟨false, true, by simp [sgn, ht, hh], by simp [sgn, ht, hh]⟩
  obtain ⟨b0p, b0m, h0p, h0m⟩ := hsgn_pm 0
  obtain ⟨b1p, b1m, h1p, h1m⟩ := hsgn_pm 1
  have h1_suff : ∀ o : Fin 2 → Bool, (orientBdry Q o 1 : ZMod 3) = β 1 →
      ∀ v : Fin 2, (orientBdry Q o v : ZMod 3) = β v := by
    intro o ho1 v
    fin_cases v
    · change (orientBdry Q o 0 : ZMod 3) = β 0
      have hs := sum_bdry_univ Q (fun e => if o e then (1 : ℤ) else -1)
      have hs' : orientBdry Q o 0 + orientBdry Q o 1 = 0 := by simpa [orientBdry, Fin.sum_univ_two] using hs
      have hcast : ((orientBdry Q o 0 : ℤ) : ZMod 3) + ((orientBdry Q o 1 : ℤ) : ZMod 3) = 0 := by
        rw [← Int.cast_add, hs', Int.cast_zero]
      linear_combination hcast - hsum - ho1
    · change (orientBdry Q o 1 : ZMod 3) = β 1
      exact ho1
  have horient1 : ∀ o : Fin 2 → Bool, orientBdry Q o 1 = sgn 0 (o 0) + sgn 1 (o 1) := by
    intro o; dsimp only [orientBdry, bdry, sgn]; rw [Fin.sum_univ_two]
  have hβ1 : β 1 = 0 ∨ β 1 = 1 ∨ β 1 = 2 := by
    have hv := (β 1).val; have hlt := (β 1).val_lt
    have heq : β 1 = ((β 1).val : ZMod 3) := (ZMod.natCast_zmod_val (β 1)).symm
    rw [heq]; interval_cases (β 1).val <;> decide
  rcases hβ1 with h | h | h
  · refine ⟨fun i => if i = 0 then b0p else b1m, h1_suff _ ?_⟩
    rw [horient1]; simp [h0p, h1m, h]
  · refine ⟨fun i => if i = 0 then b0m else b1m, h1_suff _ ?_⟩
    rw [horient1]; simp [h0m, h1m, h]; decide
  · refine ⟨fun i => if i = 0 then b0p else b1p, h1_suff _ ?_⟩
    rw [horient1]; simp [h0p, h1p, h]

private lemma simple_innerEdges_le_choose_two {n m : ℕ} (G : MGraph n m) (hsimp : IsSimple G)
    (Y : Finset (Fin n)) :
    (innerEdges G Y).card ≤ Y.card.choose 2 := by
  let F : {e : Fin m // e ∈ innerEdges G Y} → {s : Finset (Fin n) // s ∈ Y.powersetCard 2} :=
    fun e => ⟨{G.t e.1, G.h e.1}, Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      have h := (Finset.mem_filter.mp e.2).2
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h.1
      · rw [Finset.mem_singleton.mp hx']; exact h.2,
      Finset.card_pair (G.loopless e.1)⟩⟩
  have hFinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply hsimp
    dsimp only
    have hset : ({G.t a.1, G.h a.1} : Finset (Fin n)) = {G.t b.1, G.h b.1} := congrArg Subtype.val hab
    have ha1 : G.t a.1 ∈ ({G.t b.1, G.h b.1} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
    have ha2 : G.h a.1 ∈ ({G.t b.1, G.h b.1} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp ha1 with h1 | h1
    · rcases Finset.mem_insert.mp ha2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (G.loopless a.1)
      · rw [h1, Finset.mem_singleton.mp h2]
    · rw [Finset.mem_singleton.mp h1]
      rcases Finset.mem_insert.mp ha2 with h2 | h2
      · rw [h2, Sym2.eq_swap]
      · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) (G.loopless a.1)
  have hle := Fintype.card_le_of_injective F hFinj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard] at hle
  exact hle

private lemma theorem14_reduced_simple_sparse {n m : ℕ} (G : MGraph n m) (hred : Z3Reduced G) :
    IsSimple G ∧ IsSparse36 G := by
  have hsimp : IsSimple G := by
    intro e1 e2 heq
    by_contra hne
    let u := G.t e1
    let v := G.h e1
    have huv : u ≠ v := G.loopless e1
    have hne' : e1 ≠ e2 := hne
    let Vsub : Fin 2 ↪ Fin n := ⟨fun i => if i = 0 then u else v, fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [huv.symm]⟩
    let Esub : Fin 2 ↪ Fin m := ⟨fun i => if i = 0 then e1 else e2, fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [hne'.symm]⟩
    have he2 : (G.t e2 = u ∧ G.h e2 = v) ∨ (G.t e2 = v ∧ G.h e2 = u) := Sym2.eq_iff.mp heq.symm
    let qt : Fin 2 → Fin 2 := fun i => if i = 0 then 0 else if G.t e2 = u then 0 else 1
    let qh : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else if G.t e2 = u then 1 else 0
    let Q : MGraph 2 2 := ⟨qt, qh, fun i => by fin_cases i <;> simp [qt, qh] <;> split_ifs <;> decide⟩
    have hqt : ∀ j : Fin 2, G.t (Esub j) = Vsub (Q.t j) := fun j => by
      fin_cases j
      · change G.t e1 = u; rfl
      · change G.t e2 = if (if G.t e2 = u then (0 : Fin 2) else 1) = 0 then u else v
        rcases he2 with ⟨ht2, _⟩ | ⟨ht2, _⟩
        · simp [ht2]
        · have : G.t e2 ≠ u := fun h => huv (h.symm.trans ht2)
          simp [this, ht2]
    have hqh : ∀ j : Fin 2, G.h (Esub j) = Vsub (Q.h j) := fun j => by
      fin_cases j
      · change G.h e1 = v; rfl
      · change G.h e2 = if (if G.t e2 = u then (1 : Fin 2) else 0) = 0 then u else v
        rcases he2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · simp [ht2, hh2]
        · have : G.t e2 ≠ u := fun h => huv (h.symm.trans ht2)
          simp [this, hh2]
    exact hred 2 2 Vsub Esub Q le_rfl (by omega) hqt hqh (parallel_z3Connected Q)
  refine ⟨hsimp, ?_⟩
  by_contra hnot
  unfold IsSparse36 at hnot
  push Not at hnot
  let bad := Finset.univ.filter fun Y : Finset (Fin n) => 3 ≤ Y.card ∧ 3 * Y.card - 6 < (innerEdges G Y).card
  have hbad_ne : bad.Nonempty := by obtain ⟨Y, h1, h2⟩ := hnot; exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  obtain ⟨Y, hYbad, hYmin⟩ := Finset.exists_min_image bad Finset.card hbad_ne
  obtain ⟨hY3, hYbig⟩ := (Finset.mem_filter.mp hYbad).2
  have hY5 : 5 ≤ Y.card := by
    have hch := simple_innerEdges_le_choose_two G hsimp Y
    by_contra hlt; push Not at hlt
    interval_cases hc : Y.card
    · simp [Nat.choose] at hch; omega
    · simp [Nat.choose] at hch; omega
  -- Keep exactly M = 3 * Y.card - 5 edges inside Y!
  let M : ℕ := 3 * Y.card - 5
  obtain ⟨E0, hE0sub, hE0card⟩ := Finset.exists_subset_card_eq (by omega : M ≤ (innerEdges G Y).card)
  let eV : Y ≃ Fin Y.card := Y.equivFin
  let eE : E0 ≃ Fin M := E0.equivFinOfCardEq hE0card
  let Vsub : Fin Y.card ↪ Fin n := ⟨fun i => (eV.symm i).1, fun a b hab => eV.symm.injective (Subtype.ext hab)⟩
  let Esub : Fin M ↪ Fin m := ⟨fun j => (eE.symm j).1, fun a b hab => eE.symm.injective (Subtype.ext hab)⟩
  have hmemY : ∀ j : Fin M, G.t (Esub j) ∈ Y ∧ G.h (Esub j) ∈ Y := fun j =>
    (Finset.mem_filter.mp (hE0sub (eE.symm j).2)).2
  let Q : MGraph Y.card M :=
    ⟨fun j => eV ⟨G.t (Esub j), (hmemY j).1⟩,
     fun j => eV ⟨G.h (Esub j), (hmemY j).2⟩,
     fun j heq => G.loopless (Esub j) (congrArg Subtype.val (eV.injective heq))⟩
  have hQt : ∀ j : Fin M, G.t (Esub j) = Vsub (Q.t j) := fun j => by
    change G.t (Esub j) = (eV.symm (eV ⟨G.t (Esub j), (hmemY j).1⟩)).1; simp
  have hQh : ∀ j : Fin M, G.h (Esub j) = Vsub (Q.h j) := fun j => by
    change G.h (Esub j) = (eV.symm (eV ⟨G.h (Esub j), (hmemY j).2⟩)).1; simp
  have hQsimp : IsSimple Q := fun a b hab => by
    apply Esub.injective; apply hsimp
    dsimp only
    have h1 := Sym2.eq_iff.mp hab
    rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [hQt a, hQt b, hQh a, hQh b, ht, hh]
    · rw [hQt a, hQt b, hQh a, hQh b, ht, hh, Sym2.eq_swap]
  have hQdense : ∀ X : Finset (Fin Y.card), X.Nonempty → X ≠ Finset.univ →
      ((innerEdges Q X).card : ℝ) ≤ (M : ℝ) / ((Y.card : ℝ) - 1) * ((X.card : ℝ) - 1) := by
    intro X hXne hXnu
    have hXlt : X.card < Y.card := by
      have hle : X.card ≤ (Finset.univ : Finset (Fin Y.card)).card := Finset.card_le_univ X
      have hne : X.card ≠ Y.card := fun h => hXnu (Finset.eq_univ_of_card X (by simpa using h))
      simp at hle; omega
    have hY1_pos : (0 : ℝ) < (Y.card : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY5
      linarith
    by_cases hX1 : X.card = 1
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hX1
      have hi0 : innerEdges Q {u} = ∅ := by
        ext j; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩; exact Q.loopless j (h1.trans h2.symm)
      simp [hi0]
    · by_cases hX2 : X.card = 2
      · have hi1 : (innerEdges Q X).card ≤ 1 := by
          have := simple_innerEdges_le_choose_two Q hQsimp X
          rw [hX2] at this; simpa [Nat.choose] using this
        have h1 : ((innerEdges Q X).card : ℝ) ≤ 1 := by exact_mod_cast hi1
        have h2 : (1 : ℝ) ≤ (M : ℝ) / ((Y.card : ℝ) - 1) := by
          rw [le_div_iff₀ hY1_pos]
          have : (Y.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : Y.card ≤ M + 1)
          linarith
        rw [hX2]; push_cast; linarith
      · have hX3 : 3 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
        let X' : Finset (Fin n) := X.image Vsub
        have hX'card : X'.card = X.card := Finset.card_image_of_injective X Vsub.injective
        have hX'le : (innerEdges G X').card ≤ 3 * X'.card - 6 := by
          by_contra hgt; push Not at hgt
          have hm : X' ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hgt⟩
          have := hYmin X' hm; omega
        have hQle : (innerEdges Q X).card ≤ (innerEdges G X').card := by
          have hsub : (innerEdges Q X).image Esub ⊆ innerEdges G X' := by
            intro e he
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
            have hj' := (Finset.mem_filter.mp hj).2
            simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and, X']
            rw [hQt j, hQh j]
            exact ⟨Finset.mem_image_of_mem Vsub hj'.1, Finset.mem_image_of_mem Vsub hj'.2⟩
          rw [← Finset.card_image_of_injective (innerEdges Q X) Esub.injective]
          exact Finset.card_le_card hsub
        have hle_nat : (innerEdges Q X).card ≤ 3 * X.card - 6 := by omega
        have hleR : ((innerEdges Q X).card : ℝ) ≤ 3 * (X.card : ℝ) - 6 := by
          have : (innerEdges Q X).card + 6 ≤ 3 * X.card := by omega
          have hR : ((innerEdges Q X).card : ℝ) + 6 ≤ 3 * (X.card : ℝ) := by exact_mod_cast this
          linarith
        have hMR : (M : ℝ) = 3 * (Y.card : ℝ) - 5 := by
          have : M + 5 = 3 * Y.card := by omega
          have hR : (M : ℝ) + 5 = 3 * (Y.card : ℝ) := by exact_mod_cast this
          linarith
        have hltR : (X.card : ℝ) + 1 ≤ (Y.card : ℝ) := by exact_mod_cast (by omega : X.card + 1 ≤ Y.card)
        have h3R : (3 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX3
        have hgap : 3 * (X.card : ℝ) - 6 ≤ (M : ℝ) / ((Y.card : ℝ) - 1) * ((X.card : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hY1_pos, hMR]
          nlinarith
        linarith
  have hQconn : Z3Connected Q := lemma17_uniform_density Q (by omega) (by omega) hQdense
  exact hred Y.card M Vsub Esub Q (by omega) (by omega) hQt hQh hQconn

-- ### Part 3B-1: Elementary Tightness Properties and Bond Equality Formula (B.5)

private lemma tight_min_deg_ge_three {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G) (hn : 5 ≤ n)
    (v : Fin n) : 3 ≤ deg G v := by
  let Y : Finset (Fin n) := Finset.univ.erase v
  have hYcard : Y.card = n - 1 := by simp [Y]
  have hsp := hT.2.1 Y (by omega)
  have hdisj : Disjoint (innerEdges G Y) (Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases h2' with ht | hh
    · exact (Finset.mem_erase.mp h1'.1).1 ht
    · exact (Finset.mem_erase.mp h1'.2).1 hh
  have hunion : innerEdges G Y ∪ (Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v) = Finset.univ := by
    ext e
    simp only [innerEdges, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, iff_true]
    by_cases ht : G.t e = v
    · right; left; exact ht
    · by_cases hh : G.h e = v
      · right; right; exact hh
      · left; exact ⟨ht, hh⟩
  have hsum : (innerEdges G Y).card + deg G v = m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h
    unfold deg; simpa using h.symm
  have hm := hT.2.2
  omega

private lemma tight_cut_ge_six {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (hSc : 3 ≤ Sᶜ.card) :
    6 ≤ (cutEdges G S).card := by
  have hsp1 := hT.2.1 S hS
  have hsp2 := hT.2.1 Sᶜ hSc
  have hd1 : Disjoint (innerEdges G S) (innerEdges G Sᶜ) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hd2 : Disjoint (innerEdges G S ∪ innerEdges G Sᶜ) (cutEdges G S) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have := (Finset.mem_filter.mp ha).2; exact h2 (by simp [this.1, this.2])
    · have := (Finset.mem_filter.mp hb).2
      exact h2 (by simp [Finset.mem_compl.mp this.1, Finset.mem_compl.mp this.2])
  have hunion : (innerEdges G S ∪ innerEdges G Sᶜ) ∪ cutEdges G S = Finset.univ := by
    ext e
    simp only [innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, iff_true]
    by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S <;> simp [ht, hh]
  have hpart : (innerEdges G S).card + (innerEdges G Sᶜ).card + (cutEdges G S).card = m := by
    have h := Finset.card_union_of_disjoint hd2
    rw [hunion, Finset.card_union_of_disjoint hd1] at h
    simpa using h.symm
  have hScard : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  have hm := hT.2.2
  omega

private lemma tight_cut_ge_three {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G) (hn : 5 ≤ n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    3 ≤ (cutEdges G S).card := by
  have hside : ∀ A : Finset (Fin n), A.card = 1 ∨ A.card = 2 → 3 ≤ (cutEdges G A).card := by
    intro A hA
    rcases hA with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have heq : cutEdges G {v} = Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v := by
        ext e
        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hne := G.loopless e
        by_cases ht : G.t e = v <;> by_cases hh : G.h e = v
        · exact absurd (ht.trans hh.symm) hne
        · simp [ht, hh]
        · simp [ht, hh]
        · simp [ht, hh]
      rw [heq]; exact tight_min_deg_ge_three G hT hn v
    · have hsum := sum_deg_subset G A
      have hge : 6 ≤ ∑ v ∈ A, deg G v := by
        have h1 : ∑ _v ∈ A, (3 : ℕ) ≤ ∑ v ∈ A, deg G v :=
          Finset.sum_le_sum fun v _ => tight_min_deg_ge_three G hT hn v
        simp [h2] at h1; omega
      have hin : (innerEdges G A).card ≤ 1 := by
        have := simple_innerEdges_le_choose_two G hT.1 A
        rw [h2] at this; simpa [Nat.choose] using this
      omega
  have hScard : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hScpos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr (compl_nonempty_of_ne_univ hSnu)
  by_cases h1 : S.card ≤ 2
  · exact hside S (by omega)
  · by_cases h2 : Sᶜ.card ≤ 2
    · rw [← cutEdges_compl]; exact hside Sᶜ (by omega)
    · have := tight_cut_ge_six G hT S (by omega) (by omega); omega

private lemma tight_isGraphConn {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G) (hn : 5 ≤ n) :
    IsGraphConn G :=
  ⟨by omega, fun S hSne hSnu => Finset.card_pos.mp (by have := tight_cut_ge_three G hT hn S hSne hSnu; omega)⟩

private lemma tight_bond_equality_side {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G) (hn : 6 ≤ n)
    (u : Fin m → ℝ) (η : Fin n → ℤ)
    (hu : ∀ e : Fin m, |u e| ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2))
    (hbd : ∀ v : Fin n, bdryR G u v = (η v : ℝ))
    (hpar : ∀ v : Fin n, 2 ∣ ((deg G v : ℤ) + η v))
    (S : Finset (Fin n)) (hbond : IsBond G S)
    (hviol : ((cutEdges G S).card : ℤ) + 2 ≤ ∑ v ∈ S, η v) :
    (cutEdges G S).card = 2 * n - 4 ∧
    (∑ v ∈ S, η v) = 2 * (n : ℤ) - 2 ∧
    ∀ w ∈ S, η w =
      (((cutEdges G S).filter fun e => G.t e = w ∨ G.h e = w).card : ℤ) + 2 -
      (((innerEdges G S).filter fun e => G.t e = w ∨ G.h e = w).card : ℤ) := by
  let a : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 2)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha_eq : a = 1 + 1 / ((n : ℝ) - 2) := by
    dsimp only [a]; field_simp [hn2_pos.ne']; ring
  let C := cutEdges G S
  have hm := hT.2.2
  have hC_le : C.card ≤ 2 * n - 4 := by
    have := bond_cut_le_sub_n_add_two G S hbond
    dsimp only [C]; omega
  let sC : Fin m → ℝ := fun e => (if G.h e ∈ S then (1 : ℝ) else 0) - (if G.t e ∈ S then 1 else 0)
  have hsumS_eq : ((∑ v ∈ S, η v : ℤ) : ℝ) = ∑ e ∈ C, sC e * u e := by
    have h1 : ((∑ v ∈ S, η v : ℤ) : ℝ) = ∑ v ∈ S, bdryR G u v := by
      push_cast; apply Finset.sum_congr rfl; intro v _; exact (hbd v).symm
    rw [h1]
    unfold bdryR
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ C)]
    · apply Finset.sum_congr rfl; intro e _
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      dsimp only [sC]; split_ifs <;> ring
    · intro e _ heC
      have hsame : (G.t e ∈ S) = (G.h e ∈ S) := by
        by_contra hne; exact heC (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases ht : G.t e ∈ S
      · have hh : G.h e ∈ S := hsame ▸ ht; simp [ht, hh]
      · have hh : G.h e ∉ S := fun h => ht (hsame.symm ▸ h); simp [ht, hh]
  have hsC_le : ∀ e ∈ C, sC e * u e ≤ a := fun e he => by
    have hne : (G.t e ∈ S) ≠ (G.h e ∈ S) := (Finset.mem_filter.mp he).2
    have hab := abs_le.mp (hu e)
    dsimp only [sC]
    by_cases ht : G.t e ∈ S
    · have hh : G.h e ∉ S := fun h => hne (by simp [ht, h])
      simp only [hh, ↓reduceIte, ht]; linarith
    · have hh : G.h e ∈ S := by by_contra h; exact hne (by simp [ht, h])
      simp only [hh, ↓reduceIte, ht]; linarith
  have hchain : (C.card : ℝ) + 2 ≤ ∑ e ∈ C, sC e * u e ∧
      (∑ e ∈ C, sC e * u e) ≤ (C.card : ℝ) * a ∧
      (C.card : ℝ) * a ≤ (C.card : ℝ) + 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hsumS_eq]; exact_mod_cast hviol
    · calc (∑ e ∈ C, sC e * u e) ≤ ∑ _e ∈ C, a := Finset.sum_le_sum hsC_le
        _ = (C.card : ℝ) * a := by simp
    · have hCR : (C.card : ℝ) ≤ 2 * ((n : ℝ) - 2) := by
        have : C.card + 4 ≤ 2 * n := by omega
        have hR : (C.card : ℝ) + 4 ≤ 2 * (n : ℝ) := by exact_mod_cast this
        linarith
      rw [ha_eq]
      have hdiv : (C.card : ℝ) * (1 / ((n : ℝ) - 2)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hn2_pos]; linarith
      linarith
  have hC_eq : C.card = 2 * n - 4 := by
    have heq : (C.card : ℝ) * a = (C.card : ℝ) + 2 := by linarith [hchain.1, hchain.2.1, hchain.2.2]
    rw [ha_eq] at heq
    have hexp : (C.card : ℝ) * (1 + 1 / ((n : ℝ) - 2)) = (C.card : ℝ) + (C.card : ℝ) / ((n : ℝ) - 2) := by ring
    have h1 : (C.card : ℝ) / ((n : ℝ) - 2) = 2 := by linarith
    have h2 : (C.card : ℝ) = 2 * ((n : ℝ) - 2) := (div_eq_iff hn2_pos.ne').mp h1
    have h3 : (C.card : ℝ) + 4 = 2 * (n : ℝ) := by linarith
    have h4 : C.card + 4 = 2 * n := by exact_mod_cast h3
    omega
  have hsumS_val : (∑ v ∈ S, η v) = 2 * (n : ℤ) - 2 := by
    have hR : ((∑ v ∈ S, η v : ℤ) : ℝ) = (C.card : ℝ) + 2 := by linarith [hchain.1, hchain.2.1, hchain.2.2, hsumS_eq]
    have hZ : (∑ v ∈ S, η v) = (C.card : ℤ) + 2 := by exact_mod_cast hR
    omega
  have hsC_eq : ∀ e ∈ C, sC e * u e = a := by
    intro e he
    by_contra hne
    have hlt : sC e * u e < a := lt_of_le_of_ne (hsC_le e he) hne
    have hsum_lt : (∑ i ∈ C, sC i * u i) < ∑ _i ∈ C, a :=
      Finset.sum_lt_sum hsC_le ⟨e, he, hlt⟩
    simp at hsum_lt
    linarith [hchain.1, hchain.2.2]
  obtain ⟨T1, hT1sub, hT1conn, hT1card⟩ := exists_min_connecting G S hbond.2.2.1
  obtain ⟨T2, hT2sub, _, hT2card⟩ := exists_min_connecting G Sᶜ hbond.2.2.2
  have hpart : (innerEdges G S).card + (innerEdges G Sᶜ).card + C.card = m := by
    have hd1 : Disjoint (innerEdges G S) (innerEdges G Sᶜ) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
    have hd2 : Disjoint (innerEdges G S ∪ innerEdges G Sᶜ) C := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [C, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; exact h2 (by simp [this.1, this.2])
      · have := (Finset.mem_filter.mp hb).2
        exact h2 (by simp [Finset.mem_compl.mp this.1, Finset.mem_compl.mp this.2])
    have hunion : (innerEdges G S ∪ innerEdges G Sᶜ) ∪ C = Finset.univ := by
      ext e; simp only [C, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_compl, iff_true]
      by_cases ht : G.t e ∈ S <;> by_cases hh : G.h e ∈ S <;> simp [ht, hh]
    have h := Finset.card_union_of_disjoint hd2
    rw [hunion, Finset.card_union_of_disjoint hd1] at h
    simpa using h.symm
  have hScard : S.card + Sᶜ.card = n := by simpa using Finset.card_add_card_compl S
  have hS_tree_card : (innerEdges G S).card + 1 = S.card := by
    have := Finset.card_le_card hT1sub; have := Finset.card_le_card hT2sub; omega
  have hS_tree_eq : T1 = innerEdges G S := Finset.eq_of_subset_of_card_le hT1sub (by omega)
  have hS_conn_in : ConnectsWith G (innerEdges G S) S := hS_tree_eq ▸ hT1conn
  -- Helper: if F ⊂ S is nonempty with unique crossing edge e0 ∈ innerEdges G S, then ∑_{v ∈ F} η v = b_F + 1!
  have hcomp_val : ∀ (F : Finset (Fin n)) (e0 : Fin m), F.Nonempty → F ⊂ S →
      e0 ∈ innerEdges G S →
      (∀ e ∈ innerEdges G S, ((G.t e ∈ F) ≠ (G.h e ∈ F)) ↔ e = e0) →
      (∑ v ∈ F, η v) = ((C.filter fun e => G.t e ∈ F ∨ G.h e ∈ F).card : ℤ) + 1 := by
    intro F e0 hFne hFss he0in huniq_e0
    let CF := C.filter fun e => G.t e ∈ F ∨ G.h e ∈ F
    have he0_notC : e0 ∉ C := by
      intro h; have h1 := (Finset.mem_filter.mp he0in).2
      exact (Finset.mem_filter.mp h).2 (by simp [h1.1, h1.2])
    have hcutF_eq : cutEdges G F = insert e0 CF := by
      ext e
      simp only [cutEdges, CF, C, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases heS : e ∈ innerEdges G S
      · have h1 := huniq_e0 e heS
        have hnotC : ¬((G.t e ∈ S) ≠ (G.h e ∈ S)) := by
          have := (Finset.mem_filter.mp heS).2; simp [this.1, this.2]
        constructor
        · intro h; left; exact h1.mp h
        · rintro (rfl | ⟨hC', _⟩)
          · exact h1.mpr rfl
          · exact absurd hC' hnotC
      · have hne0 : e ≠ e0 := fun h => heS (h ▸ he0in)
        constructor
        · intro hcross; right
          by_cases htF : G.t e ∈ F
          · have hhF : G.h e ∉ F := fun h => hcross (by simp [htF, h])
            have htS : G.t e ∈ S := hFss.subset htF
            have hhS : G.h e ∉ S := fun h => heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, htS, h⟩)
            exact ⟨by simp [htS, hhS], Or.inl htF⟩
          · have hhF : G.h e ∈ F := by by_contra h; exact hcross (by simp [htF, h])
            have hhS : G.h e ∈ S := hFss.subset hhF
            have htS : G.t e ∉ S := fun h => heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h, hhS⟩)
            exact ⟨by simp [htS, hhS], Or.inr hhF⟩
        · rintro (rfl | ⟨hC', hinc⟩)
          · exact absurd rfl hne0
          · rcases hinc with htF | hhF
            · have htS : G.t e ∈ S := hFss.subset htF
              have hhS : G.h e ∉ S := fun h => hC' (by simp [htS, h])
              have hhF : G.h e ∉ F := fun h => hhS (hFss.subset h)
              simp [htF, hhF]
            · have hhS : G.h e ∈ S := hFss.subset hhF
              have htS : G.t e ∉ S := fun h => hC' (by simp [h, hhS])
              have htF : G.t e ∉ F := fun h => htS (hFss.subset h)
              simp [htF, hhF]
    have hcutF_card : (cutEdges G F).card = CF.card + 1 := by
      rw [hcutF_eq, Finset.card_insert_of_notMem (fun h => he0_notC (Finset.mem_filter.mp h).1)]
    have hF_in_card : (innerEdges G F).card + (innerEdges G (S \ F)).card + 1 = (innerEdges G S).card := by
      have hd1 : Disjoint (innerEdges G F) (innerEdges G (S \ F)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.1).2 (Finset.mem_filter.mp h1).2.1
      have he0_not : e0 ∉ innerEdges G F ∪ innerEdges G (S \ F) := by
        intro h; have hcross := (huniq_e0 e0 he0in).mpr rfl
        rcases Finset.mem_union.mp h with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; exact hcross (by simp [this.1, this.2])
        · have := (Finset.mem_filter.mp h2).2
          exact hcross (by simp [(Finset.mem_sdiff.mp this.1).2, (Finset.mem_sdiff.mp this.2).2])
      have hun : insert e0 (innerEdges G F ∪ innerEdges G (S \ F)) = innerEdges G S := by
        ext e
        simp only [Finset.mem_insert, Finset.mem_union, innerEdges, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff]
        constructor
        · rintro (rfl | ⟨ht, hh⟩ | ⟨⟨ht, _⟩, ⟨hh, _⟩⟩)
          · exact (Finset.mem_filter.mp he0in).2
          · exact ⟨hFss.subset ht, hFss.subset hh⟩
          · exact ⟨ht, hh⟩
        · intro heS
          by_cases hcross : (G.t e ∈ F) ≠ (G.h e ∈ F)
          · left; exact (huniq_e0 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heS⟩)).mp hcross
          · push Not at hcross
            by_cases htF : G.t e ∈ F
            · right; left; exact ⟨htF, hcross ▸ htF⟩
            · right; right; exact ⟨⟨heS.1, htF⟩, ⟨heS.2, fun h => htF (hcross.symm ▸ h)⟩⟩
      have h := Finset.card_insert_of_notMem he0_not
      rw [hun, Finset.card_union_of_disjoint hd1] at h
      omega
    -- Both F and S \ F are connected inside innerEdges G S!
    have hside_conn : ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊂ S →
        (∀ e ∈ innerEdges G S, ((G.t e ∈ Z) ≠ (G.h e ∈ Z)) ↔ e = e0) →
        ConnectsWith G (innerEdges G Z) Z := by
      intro Z hZne hZss hZuniq
      refine ⟨hZne, fun A hAne hAss => ?_⟩
      have hBne : (Z \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hAss.ne (Finset.Subset.antisymm hAss.subset h))
      have hBss : Z \ A ⊂ S := (Finset.sdiff_subset.trans_ssubset hZss)
      have he0c : (G.t e0 ∈ Z) ≠ (G.h e0 ∈ Z) := (hZuniq e0 he0in).mpr rfl
      by_cases he0A : G.t e0 ∈ A ∨ G.h e0 ∈ A
      · -- e0 does not touch Z \ A (since only one endpoint of e0 is in Z, and it is in A)!
        obtain ⟨e, heS, hec⟩ := hS_conn_in.2 (Z \ A) hBne hBss
        have he_ne : e ≠ e0 := by
          intro hee0
          rw [hee0] at hec
          have hnotB : G.t e0 ∉ Z \ A ∧ G.h e0 ∉ Z \ A := by
            rcases he0A with htA | hhA
            · have hhZ : G.h e0 ∉ Z := fun h => he0c (propext ⟨fun _ => h, fun _ => hAss.subset htA⟩)
              exact ⟨fun h => (Finset.mem_sdiff.mp h).2 htA, fun h => hhZ (Finset.mem_sdiff.mp h).1⟩
            · have htZ : G.t e0 ∉ Z := fun h => he0c (propext ⟨fun _ => hAss.subset hhA, fun _ => h⟩)
              exact ⟨fun h => htZ (Finset.mem_sdiff.mp h).1, fun h => (Finset.mem_sdiff.mp h).2 hhA⟩
          rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hnotB.1 h1
          · exact hnotB.2 h1
        have hsameZ : (G.t e ∈ Z) = (G.h e ∈ Z) := by
          by_contra hne; exact he_ne ((hZuniq e heS).mp hne)
        rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have htZ : G.t e ∈ Z := (Finset.mem_sdiff.mp h1).1
          have hhZ : G.h e ∈ Z := hsameZ ▸ htZ
          have hhA : G.h e ∈ A := by by_contra h; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mpr ⟨hhZ, h⟩)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, htZ, hhZ⟩, Or.inr ⟨hhA, h1⟩⟩
        · have hhZ : G.h e ∈ Z := (Finset.mem_sdiff.mp h1).1
          have htZ : G.t e ∈ Z := hsameZ.symm ▸ hhZ
          have htA : G.t e ∈ A := by by_contra h; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mpr ⟨htZ, h⟩)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, htZ, hhZ⟩, Or.inl ⟨htA, h1⟩⟩
      · obtain ⟨e, heS, hec⟩ := hS_conn_in.2 A hAne (hAss.trans hZss)
        have he_ne : e ≠ e0 := by
          rintro rfl
          rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact he0A (Or.inl h1)
          · exact he0A (Or.inr h1)
        have hsameZ : (G.t e ∈ Z) = (G.h e ∈ Z) := by
          by_contra hne; exact he_ne ((hZuniq e heS).mp hne)
        rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have htZ : G.t e ∈ Z := hAss.subset h1
          have hhZ : G.h e ∈ Z := hsameZ ▸ htZ
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, htZ, hhZ⟩,
            Or.inl ⟨h1, Finset.mem_sdiff.mpr ⟨hhZ, (Finset.mem_sdiff.mp h2).2⟩⟩⟩
        · have hhZ : G.h e ∈ Z := hAss.subset h1
          have htZ : G.t e ∈ Z := hsameZ.symm ▸ hhZ
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, htZ, hhZ⟩,
            Or.inr ⟨h1, Finset.mem_sdiff.mpr ⟨htZ, (Finset.mem_sdiff.mp h2).2⟩⟩⟩
    have hSF_ne : (S \ F).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hFss.ne (Finset.Subset.antisymm hFss.subset h))
    have hSF_ss : S \ F ⊂ S := Finset.sdiff_ssubset hFss.subset hFne
    have hSF_uniq : ∀ e ∈ innerEdges G S, ((G.t e ∈ S \ F) ≠ (G.h e ∈ S \ F)) ↔ e = e0 := by
      intro e heS
      have h1 := (Finset.mem_filter.mp heS).2
      rw [← huniq_e0 e heS]
      simp only [Finset.mem_sdiff, h1.1, h1.2, true_and]
      by_cases ht : G.t e ∈ F <;> by_cases hh : G.h e ∈ F <;> simp [ht, hh]
    have hF_conn := hside_conn F hFne hFss huniq_e0
    have hSF_conn := hside_conn (S \ F) hSF_ne hSF_ss hSF_uniq
    have hF_ge := connectsWith_card_ge G (innerEdges G F) F subset_rfl hF_conn
    have hSF_ge := connectsWith_card_ge G (innerEdges G (S \ F)) (S \ F) subset_rfl hSF_conn
    have hcard_SF : F.card + (S \ F).card = S.card := by
      have := Finset.card_sdiff_add_card_eq_card hFss.subset; omega
    have hF_tree : (innerEdges G F).card + 1 = F.card := by omega
    have hSF_tree : (innerEdges G (S \ F)).card + 1 = (S \ F).card := by omega
    -- Degree bound gives CF.card >= 2 and (C \ CF).card >= 2!
    have hCF_ge2 : 2 ≤ CF.card := by
      have hsum := sum_deg_subset G F
      have hmin : 3 * F.card ≤ ∑ v ∈ F, deg G v := by
        have h1 : ∑ _v ∈ F, (3 : ℕ) ≤ ∑ v ∈ F, deg G v :=
          Finset.sum_le_sum fun v _ => tight_min_deg_ge_three G hT (by omega) v
        simp at h1; omega
      have hFpos : 1 ≤ F.card := Finset.card_pos.mpr hFne
      omega
    have hCF_le : CF.card ≤ 2 * n - 6 := by
      let CSF := C.filter fun e => G.t e ∈ S \ F ∨ G.h e ∈ S \ F
      have hcutSF : (cutEdges G (S \ F)).card = CSF.card + 1 := by
        have hsub : cutEdges G (S \ F) = insert e0 CSF := by
          ext e
          simp only [cutEdges, CSF, C, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases heS : e ∈ innerEdges G S
          · have h1 := hSF_uniq e heS
            have hnotC : ¬((G.t e ∈ S) ≠ (G.h e ∈ S)) := by
              have := (Finset.mem_filter.mp heS).2; simp [this.1, this.2]
            constructor
            · intro h; left; exact h1.mp h
            · rintro (rfl | ⟨hC', _⟩); exact h1.mpr rfl; exact absurd hC' hnotC
          · have hne0 : e ≠ e0 := fun h => heS (h ▸ he0in)
            constructor
            · intro hcross; right
              by_cases ht : G.t e ∈ S \ F
              · have hh : G.h e ∉ S \ F := fun h => hcross (by simp [ht, h])
                have htS : G.t e ∈ S := (Finset.mem_sdiff.mp ht).1
                have hhS : G.h e ∉ S := fun h => heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, htS, h⟩)
                exact ⟨by simp [htS, hhS], Or.inl ht⟩
              · have hh : G.h e ∈ S \ F := by by_contra h; exact hcross (by simp [ht, h])
                have hhS : G.h e ∈ S := (Finset.mem_sdiff.mp hh).1
                have htS : G.t e ∉ S := fun h => heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h, hhS⟩)
                exact ⟨by simp [htS, hhS], Or.inr hh⟩
            · rintro (rfl | ⟨hC', hinc⟩); exact absurd rfl hne0
              rcases hinc with ht | hh
              · have htS : G.t e ∈ S := (Finset.mem_sdiff.mp ht).1
                have hhS : G.h e ∉ S := fun h => hC' (by simp [htS, h])
                simp [ht, show G.h e ∉ S \ F from fun h => hhS (Finset.mem_sdiff.mp h).1]
              · have hhS : G.h e ∈ S := (Finset.mem_sdiff.mp hh).1
                have htS : G.t e ∉ S := fun h => hC' (by simp [h, hhS])
                simp [hh, show G.t e ∉ S \ F from fun h => htS (Finset.mem_sdiff.mp h).1]
        rw [hsub, Finset.card_insert_of_notMem (fun h => he0_notC (Finset.mem_filter.mp h).1)]
      have hCSF_ge2 : 2 ≤ CSF.card := by
        have hsum := sum_deg_subset G (S \ F)
        have hmin : 3 * (S \ F).card ≤ ∑ v ∈ S \ F, deg G v := by
          have h1 : ∑ _v ∈ S \ F, (3 : ℕ) ≤ ∑ v ∈ S \ F, deg G v :=
            Finset.sum_le_sum fun v _ => tight_min_deg_ge_three G hT (by omega) v
          simp at h1; omega
        have hSFpos : 1 ≤ (S \ F).card := Finset.card_pos.mpr hSF_ne
        omega
      have hdisjC : Disjoint CF CSF := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hC' := (Finset.mem_filter.mp h1).1
        have hneC : (G.t e ∈ S) ≠ (G.h e ∈ S) := (Finset.mem_filter.mp hC').2
        rcases (Finset.mem_filter.mp h1).2 with htF | hhF <;> rcases (Finset.mem_filter.mp h2).2 with htSF | hhSF
        · exact (Finset.mem_sdiff.mp htSF).2 htF
        · exact hneC (by simp [hFss.subset htF, (Finset.mem_sdiff.mp hhSF).1])
        · exact hneC (by simp [(Finset.mem_sdiff.mp htSF).1, hFss.subset hhF])
        · exact (Finset.mem_sdiff.mp hhSF).2 hhF
      have hleC : CF.card + CSF.card ≤ C.card := by
        rw [← Finset.card_union_of_disjoint hdisjC]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      omega
    -- Now compute ∑_{v ∈ F} bdryR G u v = a * CF.card + (± u e0)!
    have hsumF_eq : ((∑ v ∈ F, η v : ℤ) : ℝ) =
        (CF.card : ℝ) * a + ((if G.h e0 ∈ F then (1 : ℝ) else 0) - (if G.t e0 ∈ F then 1 else 0)) * u e0 := by
      have h1 : ((∑ v ∈ F, η v : ℤ) : ℝ) = ∑ v ∈ F, bdryR G u v := by
        push_cast; apply Finset.sum_congr rfl; intro v _; exact (hbd v).symm
      rw [h1]; unfold bdryR; rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ (cutEdges G F))]
      · rw [hcutF_eq, Finset.sum_insert (fun h => he0_notC (Finset.mem_filter.mp h).1)]
        have hCF_sum : (∑ e ∈ CF, ∑ v ∈ F, ((if G.h e = v then u e else 0) - (if G.t e = v then u e else 0))) =
            (CF.card : ℝ) * a := by
          have hterm : ∀ e ∈ CF, (∑ v ∈ F, ((if G.h e = v then u e else 0) - (if G.t e = v then u e else 0))) = a := by
            intro e heCF
            have heC : e ∈ C := (Finset.mem_filter.mp heCF).1
            have hneS : (G.t e ∈ S) ≠ (G.h e ∈ S) := (Finset.mem_filter.mp heC).2
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            have hseq : ((if G.h e ∈ F then u e else 0) - (if G.t e ∈ F then u e else 0)) = sC e * u e := by
              dsimp only [sC]
              rcases (Finset.mem_filter.mp heCF).2 with htF | hhF
              · have htS : G.t e ∈ S := hFss.subset htF
                have hhS : G.h e ∉ S := fun h => hneS (by simp [htS, h])
                have hhF : G.h e ∉ F := fun h => hhS (hFss.subset h)
                simp [htF, hhF, htS, hhS]
              · have hhS : G.h e ∈ S := hFss.subset hhF
                have htS : G.t e ∉ S := fun h => hneS (by simp [h, hhS])
                have htF : G.t e ∉ F := fun h => htS (hFss.subset h)
                simp [htF, hhF, htS, hhS]
            rw [hseq, hsC_eq e heC]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [hCF_sum, add_comm]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        split_ifs <;> ring
      · intro e _ heF
        have hsame : (G.t e ∈ F) = (G.h e ∈ F) := by
          by_contra hne; exact heF (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        by_cases ht : G.t e ∈ F
        · have hh : G.h e ∈ F := hsame ▸ ht; simp [ht, hh]
        · have hh : G.h e ∉ F := fun h => ht (hsame.symm ▸ h); simp [ht, hh]
    have he0_bd : -a ≤ ((if G.h e0 ∈ F then (1 : ℝ) else 0) - (if G.t e0 ∈ F then 1 else 0)) * u e0 ∧
        ((if G.h e0 ∈ F then (1 : ℝ) else 0) - (if G.t e0 ∈ F then 1 else 0)) * u e0 ≤ a := by
      have hab := abs_le.mp (hu e0)
      have ha_nn : 0 ≤ a := by dsimp only [a]; exact div_nonneg (by linarith) hn2_pos.le
      by_cases hh : G.h e0 ∈ F <;> by_cases ht : G.t e0 ∈ F <;> simp [hh, ht] <;> (try constructor) <;> linarith
    have hCF_lo : (CF.card : ℝ) - 1 < ((∑ v ∈ F, η v : ℤ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (CF.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (CF.card : ℝ) := by exact_mod_cast hCF_ge2
        linarith
      have h2 : (0 : ℝ) < ((CF.card : ℝ) - 1) / ((n : ℝ) - 2) := div_pos (by linarith) hn2_pos
      have h3 : ((CF.card : ℝ) - 1) * a = ((CF.card : ℝ) - 1) + ((CF.card : ℝ) - 1) / ((n : ℝ) - 2) := by
        rw [ha_eq]; ring
      linarith [hsumF_eq, he0_bd.1]
    have hCF_hi : ((∑ v ∈ F, η v : ℤ) : ℝ) < (CF.card : ℝ) + 3 := by
      have h1 : (CF.card : ℝ) + 1 < 2 * ((n : ℝ) - 2) := by
        have : CF.card + 6 ≤ 2 * n := by omega
        have hR : (CF.card : ℝ) + 6 ≤ 2 * (n : ℝ) := by exact_mod_cast this
        linarith
      have h2 : ((CF.card : ℝ) + 1) / ((n : ℝ) - 2) < 2 := (div_lt_iff₀ hn2_pos).mpr h1
      have h3 : ((CF.card : ℝ) + 1) * a = ((CF.card : ℝ) + 1) + ((CF.card : ℝ) + 1) / ((n : ℝ) - 2) := by
        rw [ha_eq]; ring
      linarith [hsumF_eq, he0_bd.2]
    have hloZ : (CF.card : ℤ) - 1 < ∑ v ∈ F, η v := by exact_mod_cast hCF_lo
    have hhiZ : ∑ v ∈ F, η v < (CF.card : ℤ) + 3 := by exact_mod_cast hCF_hi
    have hparF : 2 ∣ (((CF.card : ℤ) + 1) + ∑ v ∈ F, η v) := by
      have hsum_par : 2 ∣ ∑ v ∈ F, ((deg G v : ℤ) + η v) := Finset.dvd_sum fun v _ => hpar v
      rw [Finset.sum_add_distrib] at hsum_par
      have hdegF : (∑ v ∈ F, (deg G v : ℤ)) = 2 * (innerEdges G F).card + (CF.card + 1 : ℤ) := by
        have := sum_deg_subset G F; rw [hcutF_card] at this; exact_mod_cast this
      rw [hdegF] at hsum_par
      have : (2 * ((innerEdges G F).card : ℤ) + ((CF.card : ℤ) + 1)) + ∑ v ∈ F, η v =
          2 * ((innerEdges G F).card : ℤ) + (((CF.card : ℤ) + 1) + ∑ v ∈ F, η v) := by ring
      rw [this] at hsum_par
      exact (Int.dvd_add_right (dvd_mul_right 2 _)).mp hsum_par
    obtain ⟨q, hq⟩ := hparF
    dsimp only [CF] at hloZ hhiZ hq
    omega
  -- Now prove the vertex formula for every w ∈ S by partitioning S \ {w} into components of H[S] - w!
  refine ⟨hC_eq, hsumS_val, fun w hwS => ?_⟩
  let incS : Finset (Fin m) := (innerEdges G S).filter fun e => G.t e = w ∨ G.h e = w
  let Trest : Finset (Fin m) := (innerEdges G S).filter fun e => G.t e ≠ w ∧ G.h e ≠ w
  let adjR (x y : Fin n) : Prop := ∃ e ∈ Trest, (G.t e = x ∧ G.h e = y) ∨ (G.h e = x ∧ G.t e = y)
  let reachR (x y : Fin n) : Prop := Relation.ReflTransGen adjR x y
  have hreachR_symm : ∀ x y, reachR x y → reachR y x := by
    intro x y h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      obtain ⟨e, heT, hec⟩ := hab
      refine Relation.ReflTransGen.head ⟨e, heT, ?_⟩ ih
      rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩
  let other (e : Fin m) : Fin n := if G.t e = w then G.h e else G.t e
  let Fe (e : Fin m) : Finset (Fin n) := S.filter fun x => reachR (other e) x
  have hFe_not_w : ∀ e ∈ incS, w ∉ Fe e := by
    intro e he hmem
    have hr := (Finset.mem_filter.mp hmem).2
    have hnotw : ∀ x, reachR (other e) x → x ≠ w := by
      intro x hx; induction hx with
      | refl =>
        dsimp only [other]
        have hne := G.loopless e
        rcases (Finset.mem_filter.mp he).2 with ht | hh
        · simp [ht]; exact fun h => hne (ht.trans h.symm)
        · have ht' : G.t e ≠ w := fun h => hne (h.trans hh.symm)
          simp [ht']
      | @tail a b _ hab _ =>
        obtain ⟨i, hiT, hic⟩ := hab
        have hi := (Finset.mem_filter.mp hiT).2
        rcases hic with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 ▸ hi.2
        · exact h2 ▸ hi.1
    exact hnotw w hr rfl
  have hFe_ne : ∀ e ∈ incS, (Fe e).Nonempty := by
    intro e he
    have heS := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    refine ⟨other e, Finset.mem_filter.mpr ⟨?_, Relation.ReflTransGen.refl⟩⟩
    dsimp only [other]; split_ifs <;> [exact heS.2; exact heS.1]
  have hFe_ss : ∀ e ∈ incS, Fe e ⊂ S := fun e he =>
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hFe_not_w e he (h ▸ hwS)⟩
  -- Disjointness: if e1 ≠ e2 in incS, Fe e1 and Fe e2 are disjoint (else T_S \ {e1} connects S)!
  have hFe_disj : (incS : Set (Fin m)).PairwiseDisjoint Fe := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hr12 : reachR (other e1) (other e2) :=
      (Finset.mem_filter.mp hx1).2.trans (hreachR_symm _ _ (Finset.mem_filter.mp hx2).2)
    -- Show (innerEdges G S).erase e1 still connects S, contradicting connectsWith_card_ge!
    have hconn' : ConnectsWith G ((innerEdges G S).erase e1) S := by
      refine ⟨hS_conn_in.1, fun A hAne hAss => ?_⟩
      obtain ⟨i, hiS, hic⟩ := hS_conn_in.2 A hAne hAss
      by_cases hi1 : i = e1
      · rw [hi1] at hic
        -- e1 connects w and other e1 across (A, S \ A); replace it with e2 + path in Trest!
        have he1_ends : (w ∈ A ∧ other e1 ∈ S \ A) ∨ (other e1 ∈ A ∧ w ∈ S \ A) := by
          have h1 := (Finset.mem_filter.mp he1).2
          dsimp only [other]
          rcases h1 with ht | hh
          · simp only [ht, ↓reduceIte]; rw [ht] at hic; exact hic
          · have ht' : G.t e1 ≠ w := fun h => G.loopless e1 (h.trans hh.symm)
            simp only [ht', ↓reduceIte]; rw [hh] at hic
            exact hic.symm
        have hstep_path : ∀ a b, reachR a b → a ∈ A → b ∈ S \ A →
            ∃ j ∈ Trest, (G.t j ∈ A ∧ G.h j ∈ S \ A) ∨ (G.h j ∈ A ∧ G.t j ∈ S \ A) := by
          intro a b hab
          induction hab with
          | refl => intro ha hb; exact absurd ha (Finset.mem_sdiff.mp hb).2
          | @tail c d _ hcd ih =>
            intro ha hd
            by_cases hcA : c ∈ A
            · obtain ⟨j, hjT, hjc⟩ := hcd
              refine ⟨j, hjT, ?_⟩
              rcases hjc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1 ▸ hcA, h2 ▸ hd⟩
              · right; exact ⟨h1 ▸ hcA, h2 ▸ hd⟩
            · obtain ⟨j, hjT, hjc⟩ := hcd
              have hjS := (Finset.mem_filter.mp (Finset.mem_filter.mp hjT).1).2
              have hcS : c ∈ S := by rcases hjc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ hjS.1; exact h1 ▸ hjS.2]
              exact ih ha (Finset.mem_sdiff.mpr ⟨hcS, hcA⟩)
        have he2_mem : e2 ∈ (innerEdges G S).erase e1 :=
          Finset.mem_erase.mpr ⟨hne.symm, (Finset.mem_filter.mp he2).1⟩
        have hTrest_sub : Trest ⊆ (innerEdges G S).erase e1 := fun j hj => by
          have hjS := (Finset.mem_filter.mp hj).1
          have hjnotw := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ e1 := fun h => by
            subst h; rcases (Finset.mem_filter.mp he1).2 with ht | hh
            · exact hjnotw.1 ht
            · exact hjnotw.2 hh
          exact Finset.mem_erase.mpr ⟨hjne, hjS⟩
        have he2S := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
        have hoth2S : other e2 ∈ S := by dsimp only [other]; split_ifs <;> [exact he2S.2; exact he2S.1]
        rcases he1_ends with ⟨hwA, hoth1B⟩ | ⟨hoth1A, hwB⟩
        · by_cases hoth2A : other e2 ∈ A
          · obtain ⟨j, hjT, hjc⟩ := hstep_path (other e2) (other e1) (hreachR_symm _ _ hr12) hoth2A hoth1B
            exact ⟨j, hTrest_sub hjT, hjc⟩
          · refine ⟨e2, he2_mem, ?_⟩
            rcases (Finset.mem_filter.mp he2).2 with ht | hh
            · left; exact ⟨ht.symm ▸ hwA, Finset.mem_sdiff.mpr ⟨he2S.2, by simpa [other, ht] using hoth2A⟩⟩
            · have ht' : G.t e2 ≠ w := fun h => G.loopless e2 (h.trans hh.symm)
              right; exact ⟨hh.symm ▸ hwA, Finset.mem_sdiff.mpr ⟨he2S.1, by simpa [other, ht'] using hoth2A⟩⟩
        · by_cases hoth2A : other e2 ∈ A
          · refine ⟨e2, he2_mem, ?_⟩
            rcases (Finset.mem_filter.mp he2).2 with ht | hh
            · right; exact ⟨by simpa [other, ht] using hoth2A, ht.symm ▸ hwB⟩
            · have ht' : G.t e2 ≠ w := fun h => G.loopless e2 (h.trans hh.symm)
              left; exact ⟨by simpa [other, ht'] using hoth2A, hh.symm ▸ hwB⟩
          · obtain ⟨j, hjT, hjc⟩ := hstep_path (other e1) (other e2) hr12 hoth1A (Finset.mem_sdiff.mpr ⟨hoth2S, hoth2A⟩)
            exact ⟨j, hTrest_sub hjT, hjc⟩
      · exact ⟨i, Finset.mem_erase.mpr ⟨hi1, hiS⟩, hic⟩
    have hge := connectsWith_card_ge G ((innerEdges G S).erase e1) S (Finset.erase_subset _ _) hconn'
    have hcard_er := Finset.card_erase_of_mem (Finset.mem_filter.mp he1).1
    have hpos : 0 < (innerEdges G S).card := Finset.card_pos.mpr ⟨e1, (Finset.mem_filter.mp he1).1⟩
    omega
  -- Unique crossing edge of Fe e is e!
  have hFe_uniq : ∀ e ∈ incS, ∀ i ∈ innerEdges G S, ((G.t i ∈ Fe e) ≠ (G.h i ∈ Fe e)) ↔ i = e := by
    intro e he i hiS
    constructor
    · intro hcross
      by_cases hiw : G.t i = w ∨ G.h i = w
      · have hi_inc : i ∈ incS := Finset.mem_filter.mpr ⟨hiS, hiw⟩
        by_contra hne
        have hdisj := Finset.disjoint_left.mp (hFe_disj he hi_inc (Ne.symm hne))
        have hoth_mem : other i ∈ Fe i := Finset.mem_filter.mpr ⟨by
          have := (Finset.mem_filter.mp hiS).2; dsimp only [other]; split_ifs <;> [exact this.2; exact this.1],
          Relation.ReflTransGen.refl⟩
        have hnotw := hFe_not_w e he
        rcases hiw with ht | hh
        · have hhFe : G.h i ∈ Fe e := by by_contra h; exact hcross (by simp [ht, hnotw, h])
          exact hdisj hhFe (by simpa [other, ht] using hoth_mem)
        · have htFe : G.t i ∈ Fe e := by by_contra h; exact hcross (by simp [hh, hnotw, h])
          have ht' : G.t i ≠ w := fun h => G.loopless i (h.trans hh.symm)
          exact hdisj htFe (by simpa [other, ht'] using hoth_mem)
      · push Not at hiw
        have hiT : i ∈ Trest := Finset.mem_filter.mpr ⟨hiS, hiw⟩
        exfalso; apply hcross; apply propext; constructor
        · intro ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2.2,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 ⟨i, hiT, Or.inl ⟨rfl, rfl⟩⟩⟩
        · intro hh; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2.1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 ⟨i, hiT, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rintro rfl
      have hnotw := hFe_not_w i he
      have hoth_mem : other i ∈ Fe i := by
        refine Finset.mem_filter.mpr ⟨?_, Relation.ReflTransGen.refl⟩
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        dsimp only [other]; split_ifs
        · exact h1.2
        · exact h1.1
      rcases (Finset.mem_filter.mp he).2 with ht | hh
      · have hhFe : G.h i ∈ Fe i := by simpa [other, ht] using hoth_mem
        intro heq; rw [ht] at heq; exact hnotw (heq.mpr hhFe)
      · have ht' : G.t i ≠ w := fun h => G.loopless i (h.trans hh.symm)
        have htFe : G.t i ∈ Fe i := by simpa [other, ht'] using hoth_mem
        intro heq; rw [hh] at heq; exact hnotw (heq.mp htFe)
  -- Covering: incS.biUnion Fe = S.erase w!
  have hFe_cover : incS.biUnion Fe = S.erase w := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨e, he, hx⟩
      exact ⟨fun h => hFe_not_w e he (h ▸ hx), (Finset.mem_filter.mp hx).1⟩
    · rintro ⟨hxw, hxS⟩
      -- Let U = {y ∈ S | reachR y x}; since w ∉ U (no, wait: take U = {y ∈ S | reachR x y}), U ⊂ S is nonempty!
      let U : Finset (Fin n) := S.filter fun y => reachR x y
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩
      have hwU : w ∉ U := by
        intro hw; have hr := (Finset.mem_filter.mp hw).2
        have hnotw : ∀ y, reachR x y → y ≠ w := by
          intro y hy; induction hy with
          | refl => exact hxw
          | @tail a b _ hab _ =>
            obtain ⟨i, hiT, hic⟩ := hab; have hi := (Finset.mem_filter.mp hiT).2
            rcases hic with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hi.2; exact h2 ▸ hi.1]
        exact hnotw w hr rfl
      have hUss : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hwU (h ▸ hwS)⟩
      obtain ⟨e, heS, hec⟩ := hS_conn_in.2 U ⟨x, hxU⟩ hUss
      -- e cannot be in Trest (else both endpoints would be in U), so e ∈ incS and its other endpoint is in U!
      have hew : G.t e = w ∨ G.h e = w := by
        by_contra hnw; push Not at hnw
        have heT : e ∈ Trest := Finset.mem_filter.mpr ⟨heS, hnw⟩
        rcases hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h2).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h1).2 ⟨e, heT, Or.inl ⟨rfl, rfl⟩⟩⟩)
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h2).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h1).2 ⟨e, heT, Or.inr ⟨rfl, rfl⟩⟩⟩)
      have he_inc : e ∈ incS := Finset.mem_filter.mpr ⟨heS, hew⟩
      refine ⟨e, he_inc, Finset.mem_filter.mpr ⟨hxS, hreachR_symm x (other e) ?_⟩⟩
      rcases hew with ht | hh
      · have hhU : G.h e ∈ U := by
          rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (ht ▸ h1) hwU
          · exact h1
        simpa [other, ht] using (Finset.mem_filter.mp hhU).2
      · have ht' : G.t e ≠ w := fun h => G.loopless e (h.trans hh.symm)
        have htU : G.t e ∈ U := by
          rcases hec with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd (hh ▸ h1) hwU
        simpa [other, ht'] using (Finset.mem_filter.mp htU).2
  -- Sum η over S = η w + ∑_{e ∈ incS} ∑_{v ∈ Fe e} η v!
  have hsum_split : (∑ v ∈ S, η v) = η w + ∑ e ∈ incS, (((C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e).card : ℤ) + 1) := by
    rw [← Finset.add_sum_erase S η hwS, ← hFe_cover, Finset.sum_biUnion hFe_disj]
    congr 1
    apply Finset.sum_congr rfl; intro e he
    exact hcomp_val (Fe e) e (hFe_ne e he) (hFe_ss e he) (Finset.mem_filter.mp he).1 (hFe_uniq e he)
  -- Sum of crossing counts ∑_{e ∈ incS} b_{Fe e} = C.card - d_C(w)!
  let Cw : Finset (Fin m) := C.filter fun i => G.t i = w ∨ G.h i = w
  have hC_split : (∑ e ∈ incS, (C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e).card) + Cw.card = C.card := by
    have hdisj_b : (incS : Set (Fin m)).PairwiseDisjoint (fun e => C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e) := by
      intro e1 he1 e2 he2 hne
      rw [Function.onFun, Finset.disjoint_left]; intro i hi1 hi2
      have hC' : (G.t i ∈ S) ≠ (G.h i ∈ S) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
      have hd := Finset.disjoint_left.mp (hFe_disj he1 he2 hne)
      rcases (Finset.mem_filter.mp hi1).2 with ht1 | hh1 <;> rcases (Finset.mem_filter.mp hi2).2 with ht2 | hh2
      · exact hd ht1 ht2
      · exact hC' (by simp [(hFe_ss e1 he1).subset ht1, (hFe_ss e2 he2).subset hh2])
      · exact hC' (by simp [(hFe_ss e2 he2).subset ht2, (hFe_ss e1 he1).subset hh1])
      · exact hd hh1 hh2
    have hdisj_w : Disjoint (incS.biUnion fun e => C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e) Cw := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      obtain ⟨e, he, hiF⟩ := Finset.mem_biUnion.mp hi1
      have hC' : (G.t i ∈ S) ≠ (G.h i ∈ S) := (Finset.mem_filter.mp (Finset.mem_filter.mp hiF).1).2
      rcases (Finset.mem_filter.mp hiF).2 with htF | hhF <;> rcases (Finset.mem_filter.mp hi2).2 with htw | hhw
      · exact hFe_not_w e he (htw ▸ htF)
      · exact hC' (by simp [(hFe_ss e he).subset htF, hhw.symm ▸ hwS])
      · exact hC' (by simp [htw.symm ▸ hwS, (hFe_ss e he).subset hhF])
      · exact hFe_not_w e he (hhw ▸ hhF)
    have hun_C : (incS.biUnion fun e => C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e) ∪ Cw = C := by
      ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Cw, Finset.mem_filter]
      constructor
      · rintro (⟨_, _, h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hiC
        have hC' : (G.t i ∈ S) ≠ (G.h i ∈ S) := (Finset.mem_filter.mp hiC).2
        by_cases htS : G.t i ∈ S
        · by_cases htw : G.t i = w
          · right; exact ⟨hiC, Or.inl htw⟩
          · left
            have hm : G.t i ∈ incS.biUnion Fe := hFe_cover.symm ▸ Finset.mem_erase.mpr ⟨htw, htS⟩
            obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hm
            exact ⟨e, he, hiC, Or.inl hmem⟩
        · have hhS : G.h i ∈ S := by by_contra h; exact hC' (by simp [htS, h])
          by_cases hhw : G.h i = w
          · right; exact ⟨hiC, Or.inr hhw⟩
          · left
            have hm : G.h i ∈ incS.biUnion Fe := hFe_cover.symm ▸ Finset.mem_erase.mpr ⟨hhw, hhS⟩
            obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hm
            exact ⟨e, he, hiC, Or.inr hmem⟩
    rw [← Finset.card_biUnion hdisj_b, ← Finset.card_union_of_disjoint hdisj_w, hun_C]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_split
  have hC_splitZ : (∑ e ∈ incS, ((C.filter fun i => G.t i ∈ Fe e ∨ G.h i ∈ Fe e).card : ℤ)) + (Cw.card : ℤ) = (C.card : ℤ) := by
    exact_mod_cast hC_split
  have hCw_eq : Cw = (cutEdges G S).filter fun e => G.t e = w ∨ G.h e = w := rfl
  have hinc_eq : incS = (innerEdges G S).filter fun e => G.t e = w ∨ G.h e = w := rfl
  rw [← hCw_eq, ← hinc_eq]
  dsimp only [C] at hC_eq hC_splitZ hsum_split
  omega

-- ### Part 3B-2: Lemma 27 (Degree-5 Zero Boundary Case via Admissible Perturbation)

private lemma lemma27_deg5_zero {n m : ℕ} (G : MGraph n m) (hT : IsTight36 G) (hn : 5 ≤ n)
    (v : Fin n) (hdeg5 : deg G v = 5)
    (β : Fin n → ZMod 3) (hβ : (∑ w : Fin n, β w) = 0) (hβv : β v = 0) :
    HasMod3Orient G β := by
  by_contra hno
  have hm := hT.2.2
  have hconn : IsGraphConn G := tight_isGraphConn G hT hn
  -- Simple graph with a degree-5 vertex has n >= 6!
  have hn6 : 6 ≤ n := by
    let incV : Finset (Fin m) := Finset.univ.filter fun e => G.t e = v ∨ G.h e = v
    let nbr : {e : Fin m // e ∈ incV} → {w : Fin n // w ∈ Finset.univ.erase v} := fun e =>
      ⟨if G.t e.1 = v then G.h e.1 else G.t e.1, Finset.mem_erase.mpr ⟨by
        have hne := G.loopless e.1
        rcases (Finset.mem_filter.mp e.2).2 with ht | hh
        · simp [ht]; exact fun h => hne (ht.trans h.symm)
        · have ht' : G.t e.1 ≠ v := fun h => hne (h.trans hh.symm)
          simp [ht'], Finset.mem_univ _⟩⟩
    have hnbr_inj : Function.Injective nbr := by
      intro a b hab
      apply Subtype.ext; apply hT.1
      have hv : (if G.t a.1 = v then G.h a.1 else G.t a.1) = (if G.t b.1 = v then G.h b.1 else G.t b.1) :=
        congrArg Subtype.val hab
      dsimp only
      rcases (Finset.mem_filter.mp a.2).2 with hta | hha <;> rcases (Finset.mem_filter.mp b.2).2 with htb | hhb
      · simp only [hta, htb, ↓reduceIte] at hv; rw [hta, htb, hv]
      · have htb' : G.t b.1 ≠ v := fun h => G.loopless b.1 (h.trans hhb.symm)
        simp only [hta, htb', ↓reduceIte] at hv; rw [hta, hhb, hv, Sym2.eq_swap]
      · have hta' : G.t a.1 ≠ v := fun h => G.loopless a.1 (h.trans hha.symm)
        simp only [hta', htb, ↓reduceIte] at hv; rw [hha, htb, hv, Sym2.eq_swap]
      · have hta' : G.t a.1 ≠ v := fun h => G.loopless a.1 (h.trans hha.symm)
        have htb' : G.t b.1 ≠ v := fun h => G.loopless b.1 (h.trans hhb.symm)
        simp only [hta', htb', ↓reduceIte] at hv; rw [hha, hhb, hv]
    have hle := Fintype.card_le_of_injective nbr hnbr_inj
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have : incV.card = 5 := hdeg5
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  have hmR : (m : ℝ) = 3 * ((n : ℝ) - 2) := by
    have : m + 6 = 3 * n := by omega
    have hR : (m : ℝ) + 6 = 3 * (n : ℝ) := by exact_mod_cast this
    linarith
  let a : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 2)
  let p0 : ℝ := a / 3
  have hp0_eq : p0 = ((n : ℝ) - 1) / (m : ℝ) := by
    dsimp only [p0, a]; rw [hmR]; field_simp [hn2_pos.ne']
  have hp0_lo : (1 : ℝ) / 3 < p0 := by
    dsimp only [p0, a]; rw [div_div, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hp0_hi : p0 ≤ (5 : ℝ) / 12 := by
    dsimp only [p0, a]; rw [div_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  let Δ : Fin m → ℝ := fun e => (if G.t e = v ∨ G.h e = v then (1 : ℝ) else 0) - 5 / (m : ℝ)
  have hΔ_sum : (∑ e : Fin m, Δ e) = 0 := by
    dsimp only [Δ]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h5 : ((Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v).card : ℝ) = 5 := by
      exact_mod_cast hdeg5
    rw [h5]; field_simp [hm_pos.ne']; ring
  have hΔ_abs : ∀ e : Fin m, |Δ e| ≤ 1 := fun e => by
    dsimp only [Δ]
    have h5m : 0 ≤ 5 / (m : ℝ) ∧ 5 / (m : ℝ) ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hm_pos]; exact_mod_cast (by omega : 5 ≤ m)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let t0 : ℝ := 1 / (5 * (n : ℝ))
  have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
  have ht0_le : t0 ≤ 1 / 30 := by
    dsimp only [t0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  -- Sequence t_k = t0 / (k + 1) -> (u_k, η_k, S_k)
  let tk : ℕ → ℝ := fun k => t0 / ((k : ℝ) + 1)
  have htk_pos : ∀ k, 0 < tk k := fun k => by dsimp only [tk]; positivity
  have htk_le : ∀ k, tk k ≤ t0 := fun k => by
    dsimp only [tk]; exact div_le_self ht0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let pk (k : ℕ) (e : Fin m) : ℝ := p0 + tk k * Δ e
  have hstep_k : ∀ k : ℕ, ∃ (u : Fin m → ℝ) (η : Fin n → ℤ) (S : Finset (Fin n)),
      (∀ e : Fin m, |u e| ≤ 3 * pk k e) ∧
      (∀ w : Fin n, bdryR G u w = (η w : ℝ)) ∧
      (∑ w : Fin n, η w) = 0 ∧
      (∀ w : Fin n, (η w : ZMod 3) = β w) ∧
      (∀ w : Fin n, 2 ∣ ((deg G w : ℤ) + η w)) ∧
      IsBond G S ∧
      ((cutEdges G S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w := by
    intro k
    have hpk0 : ∀ e, 0 < pk k e := fun e => by
      dsimp only [pk]; have := (abs_le.mp (hΔ_abs e)).1; have := htk_le k; have := htk_pos k; nlinarith
    have hpk1 : ∀ e, pk k e < 1 := fun e => by
      dsimp only [pk]; have := (abs_le.mp (hΔ_abs e)).2; have := htk_le k; have := htk_pos k; nlinarith
    have hpk_sum : (∑ e : Fin m, pk k e) = (n : ℝ) - 1 := by
      dsimp only [pk]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hΔ_sum, mul_zero, add_zero, hp0_eq]
      field_simp [hm_pos.ne']
    have hpk_sub : ∀ X : Finset (Fin n), X.Nonempty → (∑ e ∈ innerEdges G X, pk k e) ≤ (X.card : ℝ) - 1 := by
      intro X hXne
      by_cases hXu : X = Finset.univ
      · subst hXu
        have hi : innerEdges G Finset.univ = Finset.univ := by ext e; simp [innerEdges]
        rw [hi, hpk_sum, Finset.card_univ, Fintype.card_fin]
      · by_cases hX1 : X.card = 1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hX1
          have hi : innerEdges G {w} = ∅ := by
            ext e; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨h1, h2⟩; exact G.loopless e (h1.trans h2.symm)
          simp [hi]
        · by_cases hX2 : X.card = 2
          · have hi1 : (innerEdges G X).card ≤ 1 := by
              have := simple_innerEdges_le_choose_two G hT.1 X
              rw [hX2] at this; simpa [Nat.choose] using this
            calc (∑ e ∈ innerEdges G X, pk k e)
                ≤ ∑ _e ∈ innerEdges G X, (1 : ℝ) := Finset.sum_le_sum fun e _ => (hpk1 e).le
              _ = ((innerEdges G X).card : ℝ) := by simp
              _ ≤ 1 := by exact_mod_cast hi1
              _ = (X.card : ℝ) - 1 := by rw [hX2]; norm_num
          · have hX3 : 3 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
            have hXlt : X.card < n := by
              have hle : X.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ X
              have hne : X.card ≠ n := fun h => hXu (Finset.eq_univ_of_card X (by simpa using h))
              simp at hle; omega
            have hsp := hT.2.1 X hX3
            have hΔ_le : (∑ e ∈ innerEdges G X, Δ e) ≤ 5 := by
              calc (∑ e ∈ innerEdges G X, Δ e)
                  ≤ ∑ e ∈ innerEdges G X, (if G.t e = v ∨ G.h e = v then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum fun e _ => by dsimp only [Δ]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) hm_pos.le]
                _ ≤ ∑ e : Fin m, (if G.t e = v ∨ G.h e = v then (1 : ℝ) else 0) :=
                    Finset.sum_le_univ_sum_of_nonneg fun e => by split_ifs <;> norm_num
                _ = 5 := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                    exact_mod_cast hdeg5
            have hspR : ((innerEdges G X).card : ℝ) ≤ 3 * ((X.card : ℝ) - 2) := by
              have : (innerEdges G X).card + 6 ≤ 3 * X.card := by omega
              have hR : ((innerEdges G X).card : ℝ) + 6 ≤ 3 * (X.card : ℝ) := by exact_mod_cast this
              linarith
            have hterm1 : ((innerEdges G X).card : ℝ) * p0 ≤ (X.card : ℝ) - 1 - 1 / ((n : ℝ) - 2) := by
              have h1 : ((innerEdges G X).card : ℝ) * p0 ≤ 3 * ((X.card : ℝ) - 2) * p0 :=
                mul_le_mul_of_nonneg_right hspR (by linarith)
              have h2 : 3 * ((X.card : ℝ) - 2) * p0 = ((X.card : ℝ) - 2) * a := by dsimp only [p0]; ring
              have h3 : ((X.card : ℝ) - 2) * a = (X.card : ℝ) - 1 - ((n : ℝ) - (X.card : ℝ)) / ((n : ℝ) - 2) := by
                dsimp only [a]; field_simp [hn2_pos.ne']; ring
              have h4 : (1 : ℝ) ≤ (n : ℝ) - (X.card : ℝ) := by
                have : (X.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : X.card + 1 ≤ n)
                linarith
              have h5 : 1 / ((n : ℝ) - 2) ≤ ((n : ℝ) - (X.card : ℝ)) / ((n : ℝ) - 2) :=
                div_le_div_of_nonneg_right h4 hn2_pos.le
              linarith
            have hterm2 : tk k * (∑ e ∈ innerEdges G X, Δ e) ≤ 1 / ((n : ℝ) - 2) := by
              have h1 : tk k * (∑ e ∈ innerEdges G X, Δ e) ≤ t0 * 5 := by
                have := htk_pos k; have := htk_le k; nlinarith
              have h2 : t0 * 5 = 1 / (n : ℝ) := by
                dsimp only [t0]; have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                field_simp [hn0]
              have h3 : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 2) :=
                one_div_le_one_div_of_le hn2_pos (by linarith)
              linarith
            calc (∑ e ∈ innerEdges G X, pk k e)
                = ((innerEdges G X).card : ℝ) * p0 + tk k * ∑ e ∈ innerEdges G X, Δ e := by
                    dsimp only [pk]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
              _ ≤ (X.card : ℝ) - 1 := by linarith
    obtain ⟨u, η, hu, hbd, hηsum, hηmod, hηpar⟩ :=
      coord_approx_mod3 G hconn (pk k) hpk0 hpk1 hpk_sum hpk_sub β hβ
    -- Must violate some bond (else hakimi_bonds gives a β-orientation!)
    have hviol_ex : ∃ S : Finset (Fin n), IsBond G S ∧ ((cutEdges G S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w := by
      by_contra hok; push Not at hok
      have hbond_ok : ∀ S : Finset (Fin n), IsBond G S → |∑ w ∈ S, η w| ≤ (cutEdges G S).card := by
        intro S hbond
        have hparS : ∀ A : Finset (Fin n), 2 ∣ (((cutEdges G A).card : ℤ) + ∑ w ∈ A, η w) := fun A => by
          have hs : 2 ∣ ∑ w ∈ A, ((deg G w : ℤ) + η w) := Finset.dvd_sum fun w _ => hηpar w
          rw [Finset.sum_add_distrib] at hs
          have hd : (∑ w ∈ A, (deg G w : ℤ)) = 2 * (innerEdges G A).card + (cutEdges G A).card := by
            exact_mod_cast sum_deg_subset G A
          rw [hd] at hs
          have : (2 * ((innerEdges G A).card : ℤ) + (cutEdges G A).card) + ∑ w ∈ A, η w =
              2 * ((innerEdges G A).card : ℤ) + ((cutEdges G A).card + ∑ w ∈ A, η w) := by ring
          rw [this] at hs
          exact (Int.dvd_add_right (dvd_mul_right 2 _)).mp hs
        have hlt1 := hok S hbond
        have hbondc : IsBond G Sᶜ := by
          refine ⟨compl_nonempty_of_ne_univ hbond.2.1, fun h => hbond.1.ne_empty (by simpa using congrArg (fun A : Finset (Fin n) => Aᶜ) h),
            hbond.2.2.2, by simpa using hbond.2.2.1⟩
        have hlt2 := hok Sᶜ hbondc
        rw [cutEdges_compl] at hlt2
        have hsum_compl : (∑ w ∈ S, η w) + (∑ w ∈ Sᶜ, η w) = 0 := by
          rw [Finset.sum_add_sum_compl, hηsum]
        obtain ⟨q1, hq1⟩ := hparS S
        rw [abs_le]; constructor <;> omega
      obtain ⟨o, ho⟩ := hakimi_bonds G hconn η hηsum hηpar hbond_ok
      exact hno ⟨o, fun w => by rw [ho w, hηmod w]⟩
    obtain ⟨S, hbond, hviol⟩ := hviol_ex
    exact ⟨u, η, S, hu, hbd, hηsum, hηmod, hηpar, hbond, hviol⟩
  -- Extract sequences u_seq, η_seq, S_seq
  let u_seq : ℕ → Fin m → ℝ := fun k => Classical.choose (hstep_k k)
  let η_seq : ℕ → Fin n → ℤ := fun k => Classical.choose (Classical.choose_spec (hstep_k k))
  let S_seq : ℕ → Finset (Fin n) := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep_k k)))
  have hspec : ∀ k : ℕ,
      (∀ e : Fin m, |u_seq k e| ≤ 3 * pk k e) ∧
      (∀ w : Fin n, bdryR G (u_seq k) w = (η_seq k w : ℝ)) ∧
      (∑ w : Fin n, η_seq k w) = 0 ∧
      (∀ w : Fin n, (η_seq k w : ZMod 3) = β w) ∧
      (∀ w : Fin n, 2 ∣ ((deg G w : ℤ) + η_seq k w)) ∧
      IsBond G (S_seq k) ∧
      ((cutEdges G (S_seq k)).card : ℤ) + 2 ≤ ∑ w ∈ S_seq k, η_seq k w :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep_k k)))
  -- Uniform bound |u_seq k e| <= 3 and |η_seq k w| <= 6 * m!
  have hu_bd3 : ∀ k e, |u_seq k e| ≤ 3 := fun k e => by
    have h1 := (hspec k).1 e
    have h2 : pk k e ≤ 1 := by
      dsimp only [pk]; have := (abs_le.mp (hΔ_abs e)).2; have := htk_le k; have := htk_pos k; nlinarith
    linarith
  have hη_bd : ∀ k w, |η_seq k w| ≤ 6 * (m : ℤ) := fun k w => by
    have h1 : |(η_seq k w : ℝ)| ≤ 6 * (m : ℝ) := by
      rw [← (hspec k).2.1 w]; unfold bdryR
      calc |∑ e : Fin m, ((if G.h e = w then u_seq k e else 0) - (if G.t e = w then u_seq k e else 0))|
          ≤ ∑ e : Fin m, |(if G.h e = w then u_seq k e else 0) - (if G.t e = w then u_seq k e else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin m, (6 : ℝ) := Finset.sum_le_sum fun e _ => by
            have := hu_bd3 k e; have := abs_le.mp this
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        _ = 6 * (m : ℝ) := by simp [mul_comm]
    have h2 : ((|η_seq k w| : ℤ) : ℝ) ≤ ((6 * (m : ℤ) : ℤ) : ℝ) := by simpa using h1
    exact_mod_cast h2
  -- Pigeonhole on finite range of (η_seq k, S_seq k)!
  let Bnd := Finset.Icc (-(6 * (m : ℤ))) (6 * (m : ℤ))
  let Fmap : ℕ → (Fin n → {x : ℤ // x ∈ Bnd}) × Finset (Fin n) := fun k =>
    (fun w => ⟨η_seq k w, Finset.mem_Icc.mpr (abs_le.mp (hη_bd k w))⟩, S_seq k)
  obtain ⟨pair0, hinf⟩ := Finite.exists_infinite_fiber Fmap
  have hinfS : (Fmap ⁻¹' {pair0}).Infinite := Set.infinite_coe_iff.mp hinf
  -- Build strictly monotone subsequence ψ : ℕ → ℕ in Fmap ⁻¹' {pair0}
  have hex_gt : ∀ N : ℕ, ∃ k, N < k ∧ Fmap k = pair0 := fun N => by
    obtain ⟨k, hk_mem, hk_gt⟩ := hinfS.exists_gt N
    exact ⟨k, hk_gt, hk_mem⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_gt 0)) (fun _ prev => Classical.choose (hex_gt prev))
  have hψ_mem : ∀ j : ℕ, Fmap (ψ j) = pair0 := by
    intro j; cases j with
    | zero => exact (Classical.choose_spec (hex_gt 0)).2
    | succ j => exact (Classical.choose_spec (hex_gt (ψ j))).2
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j => (Classical.choose_spec (hex_gt (ψ j))).1
  let η : Fin n → ℤ := fun w => (pair0.1 w).1
  let S : Finset (Fin n) := pair0.2
  have hψ_eq : ∀ j : ℕ, η_seq (ψ j) = η ∧ S_seq (ψ j) = S := fun j => by
    have h := hψ_mem j
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨funext fun w => congrArg Subtype.val (congrFun h1 w), h2⟩
  -- Compactness on u_seq (ψ j) ∈ [-3, 3]^m!
  let Qbox : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-3 : ℝ) 3
  have hQcomp : IsCompact Qbox := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨u_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    hQcomp.tendsto_subseq (fun j => fun e _ => abs_le.mp (hu_bd3 (ψ j) e))
  -- Limit satisfies |u_lim e| <= a and bdryR G u_lim w = η w!
  have hu_lim_bd : ∀ e : Fin m, |u_lim e| ≤ a := by
    intro e
    have hlhs : Tendsto (fun j : ℕ => |u_seq (ψ (φ j)) e|) atTop (𝓝 |u_lim e|) :=
      (continuous_abs.comp (continuous_apply e)).continuousAt.tendsto.comp hφ_tend
    have hrhs : Tendsto (fun j : ℕ => 3 * pk (ψ (φ j)) e) atTop (𝓝 a) := by
      have htk0 : Tendsto (fun j : ℕ => tk (ψ (φ j))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        have h2 : Tendsto tk atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
        exact h2.comp (hψ_mono.comp hφ_mono).tendsto_atTop
      have h3 : Tendsto (fun j : ℕ => 3 * (p0 + tk (ψ (φ j)) * Δ e)) atTop (𝓝 (3 * (p0 + 0 * Δ e))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (htk0.mul_const (Δ e)))
      have heq : 3 * (p0 + 0 * Δ e) = a := by dsimp only [p0]; ring
      rwa [heq] at h3
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun j => (hspec (ψ (φ j))).1 e)
  have hu_lim_bdry : ∀ w : Fin n, bdryR G u_lim w = (η w : ℝ) := by
    intro w
    have hcont : Continuous (fun u : Fin m → ℝ => bdryR G u w) := by
      unfold bdryR
      refine continuous_finsetSum _ fun e _ => Continuous.sub ?_ ?_
      · by_cases h : G.h e = w <;> simp [h]; exact continuous_apply e; exact continuous_const
      · by_cases h : G.t e = w <;> simp [h]; exact continuous_apply e; exact continuous_const
    have ht1 : Tendsto (fun j : ℕ => bdryR G (u_seq (ψ (φ j))) w) atTop (𝓝 (bdryR G u_lim w)) :=
      hcont.continuousAt.tendsto.comp hφ_tend
    have hconst : (fun j : ℕ => bdryR G (u_seq (ψ (φ j))) w) = fun _ => (η w : ℝ) := by
      ext j; rw [(hspec (ψ (φ j))).2.1 w, (hψ_eq (φ j)).1]
    rw [hconst] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  -- Extract properties of (η, S) from index k0 = ψ 0!
  let k0 := ψ 0
  have hη_eq0 := (hψ_eq 0).1
  have hS_eq0 := (hψ_eq 0).2
  have hη_sum : (∑ w : Fin n, η w) = 0 := by rw [← hη_eq0]; exact (hspec k0).2.2.1
  have hη_mod : ∀ w : Fin n, (η w : ZMod 3) = β w := fun w => by rw [← hη_eq0]; exact (hspec k0).2.2.2.1 w
  have hη_par : ∀ w : Fin n, 2 ∣ ((deg G w : ℤ) + η w) := fun w => by rw [← hη_eq0]; exact (hspec k0).2.2.2.2.1 w
  have hS_bond : IsBond G S := by rw [← hS_eq0]; exact (hspec k0).2.2.2.2.2.1
  have hS_viol : ((cutEdges G S).card : ℤ) + 2 ≤ ∑ w ∈ S, η w := by
    rw [← hη_eq0, ← hS_eq0]; exact (hspec k0).2.2.2.2.2.2
  -- Apply tight_bond_equality_side to get |C| = 2n - 4 and d_C(v) <= 3!
  obtain ⟨hC_eq, hsumS_val, hformS⟩ :=
    tight_bond_equality_side G hT hn6 u_lim η hu_lim_bd hu_lim_bdry hη_par S hS_bond hS_viol
  let dCv : ℕ := ((cutEdges G S).filter fun e => G.t e = v ∨ G.h e = v).card
  have hdCv_le3 : dCv ≤ 3 := by
    have hd_part : ∀ A : Finset (Fin n), v ∈ A →
        ((cutEdges G A).filter fun e => G.t e = v ∨ G.h e = v).card +
        ((innerEdges G A).filter fun e => G.t e = v ∨ G.h e = v).card = 5 := by
      intro A hvA
      have hd : Disjoint ((cutEdges G A).filter fun e => G.t e = v ∨ G.h e = v)
          ((innerEdges G A).filter fun e => G.t e = v ∨ G.h e = v) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (by simp [this.1, this.2])
      have hu : ((cutEdges G A).filter fun e => G.t e = v ∨ G.h e = v) ∪
          ((innerEdges G A).filter fun e => G.t e = v ∨ G.h e = v) =
          Finset.univ.filter fun e => G.t e = v ∨ G.h e = v := by
        ext e; simp only [cutEdges, innerEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hinc
          by_cases hcross : (G.t e ∈ A) ≠ (G.h e ∈ A)
          · left; exact ⟨hcross, hinc⟩
          · push Not at hcross; right
            rcases hinc with ht | hh
            · exact ⟨⟨ht.symm ▸ hvA, hcross ▸ (ht.symm ▸ hvA)⟩, Or.inl ht⟩
            · exact ⟨⟨hcross.symm ▸ (hh.symm ▸ hvA), hh.symm ▸ hvA⟩, Or.inr hh⟩
      rw [← Finset.card_union_of_disjoint hd, hu]; exact hdeg5
    have hdiv3 : (3 : ℤ) ∣ η v := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hη_mod v, hβv]
    have hform_v : η v = 2 * (dCv : ℤ) - 3 ∨ η v = -(2 * (dCv : ℤ) - 3) := by
      by_cases hvS : v ∈ S
      · left
        have hf := hformS v hvS
        have hp := hd_part S hvS
        omega
      · right
        have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
        have hSc_bond : IsBond G Sᶜ :=
          ⟨compl_nonempty_of_ne_univ hS_bond.2.1,
           fun h => hS_bond.1.ne_empty (by simpa using congrArg (fun A : Finset (Fin n) => Aᶜ) h),
           hS_bond.2.2.2, by simpa using hS_bond.2.2.1⟩
        have hSc_viol : ((cutEdges G Sᶜ).card : ℤ) + 2 ≤ ∑ w ∈ Sᶜ, (-η w) := by
          rw [cutEdges_compl, Finset.sum_neg_distrib]
          have : (∑ w ∈ S, η w) + (∑ w ∈ Sᶜ, η w) = 0 := by rw [Finset.sum_add_sum_compl, hη_sum]
          omega
        have hneg_bd : ∀ w, bdryR G (fun e => -u_lim e) w = ((-η w : ℤ) : ℝ) := fun w => by
          rw [Int.cast_neg, ← hu_lim_bdry w]; unfold bdryR; rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
        have hneg_par : ∀ w, 2 ∣ ((deg G w : ℤ) + (-η w)) := fun w => by
          obtain ⟨q, hq⟩ := hη_par w; exact ⟨q - η w, by linarith⟩
        obtain ⟨_, _, hformSc⟩ := tight_bond_equality_side G hT hn6 (fun e => -u_lim e) (fun w => -η w)
          (fun e => by simpa using hu_lim_bd e) hneg_bd hneg_par Sᶜ hSc_bond hSc_viol
        have hf := hformSc v hvSc
        rw [cutEdges_compl] at hf
        have hp := hd_part Sᶜ hvSc
        rw [cutEdges_compl] at hp
        omega
    have hdCv_le5 : dCv ≤ 5 := by
      have hsub : (cutEdges G S).filter (fun e => G.t e = v ∨ G.h e = v) ⊆
          Finset.univ.filter (fun e => G.t e = v ∨ G.h e = v) := fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
      have := Finset.card_le_card hsub; exact hdeg5 ▸ this
    obtain ⟨q, hq⟩ := hdiv3
    rcases hform_v with h | h <;> omega
  -- Compute Δ(C) <= -1/3 < 0 and get contradiction at index k0!
  have hΔC_neg : (∑ e ∈ cutEdges G S, Δ e) < 0 := by
    dsimp only [Δ]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hCR : ((cutEdges G S).card : ℝ) = 2 * ((n : ℝ) - 2) := by
      have : (cutEdges G S).card + 4 = 2 * n := by omega
      have hR : ((cutEdges G S).card : ℝ) + 4 = 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hratio : ((cutEdges G S).card : ℝ) * (5 / (m : ℝ)) = 10 / 3 := by
      rw [hCR, hmR]; field_simp [hn2_pos.ne']; ring
    have hdR : (dCv : ℝ) ≤ 3 := by exact_mod_cast hdCv_le3
    change (dCv : ℝ) - ((cutEdges G S).card : ℝ) * (5 / (m : ℝ)) < 0
    linarith
  have hcontrad : ((cutEdges G S).card : ℝ) + 2 < ((cutEdges G S).card : ℝ) + 2 := by
    have h1 : ((cutEdges G S).card : ℝ) + 2 ≤ ∑ w ∈ S, bdryR G (u_seq k0) w := by
      have heq : (∑ w ∈ S, bdryR G (u_seq k0) w) = ((∑ w ∈ S, η w : ℤ) : ℝ) := by
        push_cast; apply Finset.sum_congr rfl; intro w _; rw [(hspec k0).2.1 w, hη_eq0]
      rw [heq]; exact_mod_cast hS_viol
    have h2 : (∑ w ∈ S, bdryR G (u_seq k0) w) ≤ ∑ e ∈ cutEdges G S, |u_seq k0 e| :=
      (le_abs_self _).trans (abs_sum_bdryR_le_cut G (u_seq k0) S)
    have h3 : (∑ e ∈ cutEdges G S, |u_seq k0 e|) ≤ ∑ e ∈ cutEdges G S, 3 * pk k0 e :=
      Finset.sum_le_sum fun e _ => (hspec k0).1 e
    have h4 : (∑ e ∈ cutEdges G S, 3 * pk k0 e) =
        ((cutEdges G S).card : ℝ) * a + 3 * tk k0 * ∑ e ∈ cutEdges G S, Δ e := by
      dsimp only [pk]
      have hterm : ∀ e ∈ cutEdges G S, 3 * (p0 + tk k0 * Δ e) = a + 3 * tk k0 * Δ e := fun e _ => by
        dsimp only [p0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h5 : ((cutEdges G S).card : ℝ) * a = ((cutEdges G S).card : ℝ) + 2 := by
      have hCR : ((cutEdges G S).card : ℝ) = 2 * ((n : ℝ) - 2) := by
        have : (cutEdges G S).card + 4 = 2 * n := by omega
        have hR : ((cutEdges G S).card : ℝ) + 4 = 2 * (n : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [a]; rw [hCR]; field_simp [hn2_pos.ne']; ring
    have h6 : 3 * tk k0 * ∑ e ∈ cutEdges G S, Δ e < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) (htk_pos k0)) hΔC_neg
    linarith
  exact lt_irrefl _ hcontrad

-- ### Part 4A: Quotient Contraction, Lemma 28 (Potential Under Contraction), and Lemma 29 (Vertex Splitting)

private lemma two_vertex_multigraph_z3Connected {m : ℕ} (G : MGraph 2 m) (hm : 2 ≤ m) :
    Z3Connected G := by
  intro β hβ
  -- Pick two distinct edges e0 = ⟨0, _⟩ and e1 = ⟨1, _⟩; orient all other edges true, then solve on {e0, e1} via parallel_z3Connected!
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  let Q : MGraph 2 2 := ⟨fun j => if j = 0 then G.t e0 else G.t e1,
    fun j => if j = 0 then G.h e0 else G.h e1,
    fun j => by fin_cases j <;> simp [G.loopless]⟩
  let frest : Fin m → ℤ := fun e => if e = e0 ∨ e = e1 then 0 else 1
  let βQ : Fin 2 → ZMod 3 := fun v => β v - (bdry G frest v : ZMod 3)
  have hβQ : (∑ v : Fin 2, βQ v) = 0 := by
    dsimp only [βQ]; rw [Finset.sum_sub_distrib, hβ, zero_sub, neg_eq_zero, ← Int.cast_sum, sum_bdry_univ, Int.cast_zero]
  obtain ⟨oQ, hoQ⟩ := parallel_z3Connected Q βQ hβQ
  refine ⟨fun e => if e = e0 then oQ 0 else if e = e1 then oQ 1 else true, fun v => ?_⟩
  have hsplit : orientBdry G (fun e => if e = e0 then oQ 0 else if e = e1 then oQ 1 else true) v =
      orientBdry Q oQ v + bdry G frest v := by
    unfold orientBdry bdry
    have hQsum : (∑ j : Fin 2, ((if Q.h j = v then (if oQ j then (1 : ℤ) else -1) else 0) -
        (if Q.t j = v then (if oQ j then (1 : ℤ) else -1) else 0))) =
        ((if G.h e0 = v then (if oQ 0 then (1 : ℤ) else -1) else 0) -
          (if G.t e0 = v then (if oQ 0 then (1 : ℤ) else -1) else 0)) +
        ((if G.h e1 = v then (if oQ 1 then (1 : ℤ) else -1) else 0) -
          (if G.t e1 = v then (if oQ 1 then (1 : ℤ) else -1) else 0)) := by
      rw [Fin.sum_univ_two]; simp [Q]
    rw [hQsum]
    have hne : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
    have hterm : ∀ e : Fin m,
        ((if G.h e = v then (if (if e = e0 then oQ 0 else if e = e1 then oQ 1 else true) then (1 : ℤ) else -1) else 0) -
          (if G.t e = v then (if (if e = e0 then oQ 0 else if e = e1 then oQ 1 else true) then (1 : ℤ) else -1) else 0)) =
        ((if G.h e = v then frest e else 0) - (if G.t e = v then frest e else 0)) +
        (if e = e0 then ((if G.h e0 = v then (if oQ 0 then (1 : ℤ) else -1) else 0) -
            (if G.t e0 = v then (if oQ 0 then (1 : ℤ) else -1) else 0)) else 0) +
        (if e = e1 then ((if G.h e1 = v then (if oQ 1 then (1 : ℤ) else -1) else 0) -
            (if G.t e1 = v then (if oQ 1 then (1 : ℤ) else -1) else 0)) else 0) := by
      intro e; by_cases h0 : e = e0
      · subst h0; simp [frest, hne]
      · by_cases h1 : e = e1
        · subst h1; simp [frest, h0]
        · simp [frest, h0, h1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hsplit, Int.cast_add, hoQ v]
  dsimp only [βQ]; ring

private lemma lemma28_potential_contraction {n m : ℕ} (J : MGraph n m)
    (hconn : IsGraphConn J) (hbr : IsBridgeless J)
    (hσ : ∀ X : Finset (Fin n), 2 ≤ X.card → (innerEdges J X).card + 1 ≤ 3 * (X.card - 1))
    (γ : Fin n → ZMod 3) (hγ : (∑ v : Fin n, γ v) = 0) (hinfeas : ¬ HasMod3Orient J γ) :
    m + 6 ≤ 3 * n ∧ (m + 6 = 3 * n → IsTight36 J) := by
  -- Quotient of (J, γ) by any surjection π : Fin n → Fin k
  let hasQuot (k : ℕ) : Prop :=
    ∃ (π : Fin n → Fin k), Function.Surjective π ∧
      let Erem : Finset (Fin m) := Finset.univ.filter fun e => π (J.t e) ≠ π (J.h e)
      let eE : Erem ≃ Fin Erem.card := Erem.equivFin
      let Q : MGraph k Erem.card :=
        ⟨fun i => π (J.t (eE.symm i).1), fun i => π (J.h (eE.symm i).1),
          fun i => (Finset.mem_filter.mp (eE.symm i).2).2⟩
      let γQ : Fin k → ZMod 3 := fun c => ∑ v ∈ Finset.univ.filter (fun v => π v = c), γ v
      ¬ HasMod3Orient Q γQ
  have hex_k : ∃ k : ℕ, hasQuot k := by
    refine ⟨n, id, Function.surjective_id, ?_⟩
    dsimp only
    intro ⟨oQ, hoQ⟩
    let Erem : Finset (Fin m) := Finset.univ.filter fun e => J.t e ≠ J.h e
    have hEuniv : Erem = Finset.univ := by ext e; simp [Erem, J.loopless e]
    let eE : Erem ≃ Fin Erem.card := Erem.equivFin
    refine hinfeas ⟨fun e => oQ (eE ⟨e, hEuniv ▸ Finset.mem_univ e⟩), fun v => ?_⟩
    dsimp only [id] at hoQ
    have hγeq : (∑ w ∈ Finset.univ.filter (fun w : Fin n => w = v), γ w) = γ v := by
      rw [Finset.filter_eq']; simp
    rw [← hγeq, ← hoQ v]
    congr 1
    unfold orientBdry bdry
    have h1 : (∑ i : Fin Erem.card, ((if J.h (eE.symm i).1 = v then (if oQ i then (1 : ℤ) else -1) else 0) -
        (if J.t (eE.symm i).1 = v then (if oQ i then (1 : ℤ) else -1) else 0))) =
        ∑ x : Erem, ((if J.h x.1 = v then (if oQ (eE x) then (1 : ℤ) else -1) else 0) -
          (if J.t x.1 = v then (if oQ (eE x) then (1 : ℤ) else -1) else 0)) := by
      rw [← Equiv.sum_comp eE.symm]
      apply Finset.sum_congr rfl; intro i _; simp
    rw [h1, Finset.univ_eq_attach]
    -- Wait: sum over Erem = sum over univ
    have h2 : (∑ x ∈ Erem.attach, ((if J.h x.1 = v then (if oQ (eE x) then (1 : ℤ) else -1) else 0) -
        (if J.t x.1 = v then (if oQ (eE x) then (1 : ℤ) else -1) else 0))) =
        ∑ e : Fin m, ((if J.h e = v then (if oQ (eE ⟨e, hEuniv ▸ Finset.mem_univ e⟩) then (1 : ℤ) else -1) else 0) -
          (if J.t e = v then (if oQ (eE ⟨e, hEuniv ▸ Finset.mem_univ e⟩) then (1 : ℤ) else -1) else 0)) := by
      refine Finset.sum_bij (fun x _ => x.1)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e _ => ⟨⟨e, hEuniv ▸ Finset.mem_univ e⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)
    exact h2.symm
  obtain ⟨k, hk_spec, hk_min⟩ : ∃ k : ℕ, hasQuot k ∧ ∀ k' < k, ¬ hasQuot k' :=
    ⟨Nat.find hex_k, Nat.find_spec hex_k, fun k' hlt => Nat.find_min hex_k hlt⟩
  obtain ⟨π, hπ_surj, hQ_infeas⟩ := hk_spec
  let Erem : Finset (Fin m) := Finset.univ.filter fun e => π (J.t e) ≠ π (J.h e)
  let eE : Erem ≃ Fin Erem.card := Erem.equivFin
  let Q : MGraph k Erem.card :=
    ⟨fun i => π (J.t (eE.symm i).1), fun i => π (J.h (eE.symm i).1),
      fun i => (Finset.mem_filter.mp (eE.symm i).2).2⟩
  let γQ : Fin k → ZMod 3 := fun c => ∑ v ∈ Finset.univ.filter (fun v => π v = c), γ v
  change ¬ HasMod3Orient Q γQ at hQ_infeas
  have hγQ_sum : (∑ c : Fin k, γQ c) = 0 := by
    dsimp only [γQ]
    rw [Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact hγ
  -- Cut size preservation: for any A ⊆ Fin k, (cutEdges Q A).card = (cutEdges J (π⁻¹ A)).card!
  have hcut_eq : ∀ A : Finset (Fin k),
      (cutEdges Q A).card = (cutEdges J (Finset.univ.filter fun v => π v ∈ A)).card := by
    intro A
    let S : Finset (Fin n) := Finset.univ.filter fun v => π v ∈ A
    have hsub : cutEdges J S ⊆ Erem := fun e he => by
      have hcross := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun heq => hcross ?_⟩
      simp [S, heq]
    let f : {i : Fin Erem.card // i ∈ cutEdges Q A} → {e : Fin m // e ∈ cutEdges J S} := fun i =>
      ⟨(eE.symm i.1).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp i.2).2; simpa [Q, S] using h⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab => by
        have h1 := congrArg Subtype.val hab
        dsimp only [f] at h1
        exact Subtype.ext (eE.symm.injective (Subtype.ext h1)), fun b => ?_⟩
      let i : Fin Erem.card := eE ⟨b.1, hsub b.2⟩
      refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩, Subtype.ext (by simp [f, i])⟩
      have h := (Finset.mem_filter.mp b.2).2
      simpa [Q, S, i] using h
    simpa [Fintype.card_coe] using Fintype.card_of_bijective hf_bij
  -- Show 3 ≤ k!
  have hk_pos : 0 < k := by
    have hn_pos : 0 < n := hconn.1
    exact Fin.pos (π ⟨0, hn_pos⟩)
  have hk3 : 3 ≤ k := by
    by_contra hlt; push Not at hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with hk1 | hk2
    · -- k = 1: Q has 0 edges (loopless!) and γQ 0 = 0!
      have hE0 : Erem.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; have hne := (Finset.mem_filter.mp he).2
        have h1 := (π (J.t e)).isLt; have h2 := (π (J.h e)).isLt
        exact hne (Fin.ext (by omega))
      apply hQ_infeas
      refine ⟨fun _ => true, fun c => ?_⟩
      have hc0 : ∀ x : Fin k, x = c := fun x => Fin.ext (by have := x.isLt; have := c.isLt; omega)
      have hγc : γQ c = 0 := by
        have h1 : (∑ x : Fin k, γQ x) = γQ c := by
          rw [Finset.sum_eq_single c]
          · intro b _ hbc; exact absurd (hc0 b) hbc
          · intro hc; exact absurd (Finset.mem_univ c) hc
        rw [← h1, hγQ_sum]
      have hob : orientBdry Q (fun _ => true) c = 0 := by
        unfold orientBdry bdry
        apply Finset.sum_eq_zero; intro i _; exact absurd i.isLt (by omega)
      rw [hob, hγc]; simp
    · -- k = 2: cutEdges Q {0} = cutEdges J (π⁻¹ {0}) has card ≥ 2 (bridgeless!), so Q has ≥ 2 edges -> Z3Connected!
      let c0 : Fin k := ⟨0, by omega⟩
      let c1 : Fin k := ⟨1, by omega⟩
      have hS_ne : (Finset.univ.filter fun v => π v ∈ ({c0} : Finset (Fin k))).Nonempty := by
        obtain ⟨v, hv⟩ := hπ_surj c0
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_singleton.mpr hv⟩⟩
      have hS_nu : (Finset.univ.filter fun v => π v ∈ ({c0} : Finset (Fin k))) ≠ Finset.univ := by
        intro h
        obtain ⟨v, hv⟩ := hπ_surj c1
        have hm : v ∈ Finset.univ.filter fun w => π w ∈ ({c0} : Finset (Fin k)) := by rw [h]; exact Finset.mem_univ v
        have heq := Finset.mem_singleton.mp (Finset.mem_filter.mp hm).2
        rw [hv] at heq; have := congrArg Fin.val heq; simp [c0, c1] at this
      have hcut2 : 2 ≤ (cutEdges Q {c0}).card := by
        rw [hcut_eq {c0}]; exact hbr _ hS_ne hS_nu
      have hE2 : 2 ≤ Erem.card := by
        have hle : (cutEdges Q {c0}).card ≤ (Finset.univ : Finset (Fin Erem.card)).card := Finset.card_le_univ _
        simp at hle; omega
      -- Transport Q to MGraph 2 Erem.card via hk2!
      let eqK : Fin k ≃ Fin 2 := finCongr hk2
      let Q2 : MGraph 2 Erem.card := ⟨fun i => eqK (Q.t i), fun i => eqK (Q.h i),
        fun i h => Q.loopless i (eqK.injective h)⟩
      let β2 : Fin 2 → ZMod 3 := fun x => γQ (eqK.symm x)
      have hβ2 : (∑ x : Fin 2, β2 x) = 0 := by
        dsimp only [β2]; rw [Equiv.sum_comp eqK.symm]; exact hγQ_sum
      obtain ⟨o2, ho2⟩ := two_vertex_multigraph_z3Connected Q2 hE2 β2 hβ2
      apply hQ_infeas
      refine ⟨o2, fun c => ?_⟩
      have h1 := ho2 (eqK c)
      dsimp only [β2] at h1; rw [Equiv.symm_apply_apply] at h1
      rw [← h1]; congr 1
      unfold orientBdry bdry; apply Finset.sum_congr rfl; intro i _
      dsimp only [Q2]
      have hEq1 : (eqK (Q.h i) = eqK c) ↔ (Q.h i = c) := eqK.injective.eq_iff
      have hEq2 : (eqK (Q.t i) = eqK c) ↔ (Q.t i = c) := eqK.injective.eq_iff
      simp [hEq1, hEq2]
  -- Show Z3Reduced Q by minimality of k!
  have hQ_red : Z3Reduced Q := by
    intro r s Vsub Esub R hr2 hs0 hRt hRh hRconn
    -- Collapse U = Vsub '' univ (card = r >= 2) into a single vertex!
    let U : Finset (Fin k) := Finset.univ.image Vsub
    have hUcard : U.card = r := by rw [Finset.card_image_of_injective _ Vsub.injective, Finset.card_univ, Fintype.card_fin]
    have hUc_card : Uᶜ.card = k - r := by
      have h1 := Finset.card_add_card_compl U
      rw [Fintype.card_fin, hUcard] at h1
      omega
    let k' : ℕ := k - r + 1
    have hk'_lt : k' < k := by
      have : r ≤ k := by rw [← hUcard]; have := Finset.card_le_univ U; simpa using this
      omega
    let Uc : Finset (Fin k) := Uᶜ
    let eUc : Uc ≃ Fin (k - r) := Uc.equivFinOfCardEq hUc_card
    let ρ : Fin k → Fin k' := fun c =>
      if h : c ∈ Uᶜ then ⟨(eUc ⟨c, h⟩).1, by omega⟩ else ⟨k - r, by omega⟩
    have hρ_surj : Function.Surjective ρ := by
      intro y
      by_cases hy : y.1 < k - r
      · let x := eUc.symm ⟨y.1, hy⟩
        refine ⟨x.1, ?_⟩
        dsimp only [ρ]; rw [dif_pos x.2]; apply Fin.ext; simp [x]
      · have hy_eq : y.1 = k - r := by have := y.isLt; omega
        let c0 : Fin k := Vsub ⟨0, by omega⟩
        have hc0U : c0 ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨c0, ?_⟩
        dsimp only [ρ]; rw [dif_neg (Finset.mem_compl.not.mpr (not_not.mpr hc0U))]
        exact Fin.ext hy_eq.symm
    let π' : Fin n → Fin k' := ρ ∘ π
    have hπ'_surj : Function.Surjective π' := hρ_surj.comp hπ_surj
    -- By minimality of k, (J / π', γ_{π'}) HAS a mod-3 orientation o'!
    have hnot := hk_min k' hk'_lt
    have hex_o' : ∃ o' : Fin (Finset.univ.filter fun e : Fin m => π' (J.t e) ≠ π' (J.h e)).card → Bool,
        let Erem' := Finset.univ.filter fun e : Fin m => π' (J.t e) ≠ π' (J.h e)
        let eE' := Erem'.equivFin
        let Q' : MGraph k' Erem'.card :=
          ⟨fun i => π' (J.t (eE'.symm i).1), fun i => π' (J.h (eE'.symm i).1),
            fun i => (Finset.mem_filter.mp (eE'.symm i).2).2⟩
        ∀ d : Fin k', (orientBdry Q' o' d : ZMod 3) = ∑ v ∈ Finset.univ.filter (fun v => π' v = d), γ v := by
      by_contra hnone
      exact hnot ⟨π', hπ'_surj, hnone⟩
    obtain ⟨o', ho'⟩ := hex_o'
    let Erem' : Finset (Fin m) := Finset.univ.filter fun e => π' (J.t e) ≠ π' (J.h e)
    let eE' : Erem' ≃ Fin Erem'.card := Erem'.equivFin
    let Q' : MGraph k' Erem'.card :=
      ⟨fun i => π' (J.t (eE'.symm i).1), fun i => π' (J.h (eE'.symm i).1),
        fun i => (Finset.mem_filter.mp (eE'.symm i).2).2⟩
    -- Notice Erem' ⊆ Erem! Lift o' to an orientation of Q using Z3Connected R!
    have hEsub_rem : Erem' ⊆ Erem := fun e he => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun h => (Finset.mem_filter.mp he).2 ?_⟩
      dsimp only [π', Function.comp_apply]; rw [h]
    -- Map every edge i : Fin Erem.card: if (eE.symm i).1 ∈ Erem', use o' on it; else if i ∉ Esub '' univ, orient true!
    let Rset : Finset (Fin Erem.card) := Finset.univ.image Esub
    have hR_in_U : ∀ i ∈ Rset, ρ (Q.t i) = ⟨k - r, by omega⟩ ∧ ρ (Q.h i) = ⟨k - r, by omega⟩ := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have htU : Q.t (Esub j) ∈ U := hRt j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hhU : Q.h (Esub j) ∈ U := hRh j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨by dsimp only [ρ]; rw [dif_neg (Finset.mem_compl.not.mpr (not_not.mpr htU))],
        by dsimp only [ρ]; rw [dif_neg (Finset.mem_compl.not.mpr (not_not.mpr hhU))]⟩
    have hR_not_Erem' : ∀ i ∈ Rset, (eE.symm i).1 ∉ Erem' := fun i hi hm => by
      have h1 := hR_in_U i hi
      have h2 := (Finset.mem_filter.mp hm).2
      exact h2 (h1.1.trans h1.2.symm)
    let fbase : Fin Erem.card → ℤ := fun i =>
      if i ∈ Rset then 0
      else if h : (eE.symm i).1 ∈ Erem' then (if o' (eE' ⟨(eE.symm i).1, h⟩) then 1 else -1)
      else 1
    let βR : Fin r → ZMod 3 := fun j => γQ (Vsub j) - (bdry Q fbase (Vsub j) : ZMod 3)
    -- Show ∑ j : Fin r, βR j = 0!
    have hβR_sum : (∑ j : Fin r, βR j) = 0 := by
      dsimp only [βR]; rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin r, γQ (Vsub j)) = ∑ v ∈ Finset.univ.filter (fun v => π' v = ⟨k - r, by omega⟩), γ v := by
        rw [← Finset.sum_image (f := γQ) (g := Vsub) (fun a _ b _ h => Vsub.injective h)]
        change ∑ c ∈ U, ∑ v ∈ Finset.univ.filter (fun v => π v = c), γ v = _
        rw [← Finset.sum_biUnion]
        · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨c, hcU, hvc⟩
            dsimp only [π', Function.comp_apply, ρ]; rw [hvc, dif_neg (Finset.mem_compl.not.mpr (not_not.mpr hcU))]
          · intro hπv
            refine ⟨π v, ?_, rfl⟩
            by_contra hnU
            have hc : π v ∈ Uᶜ := Finset.mem_compl.mpr hnU
            dsimp only [π', Function.comp_apply, ρ] at hπv; rw [dif_pos hc] at hπv
            have := congrArg Fin.val hπv; dsimp only at this
            have := (eUc ⟨π v, hc⟩).isLt; omega
        · intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have h2 : (∑ j : Fin r, (bdry Q fbase (Vsub j) : ZMod 3)) =
          (orientBdry Q' o' ⟨k - r, by omega⟩ : ZMod 3) := by
        rw [← Int.cast_sum]; congr 1
        rw [← Finset.sum_image (f := bdry Q fbase) (g := Vsub) (fun a _ b _ h => Vsub.injective h)]
        change (∑ c ∈ U, bdry Q fbase c) = orientBdry Q' o' ⟨k - r, by omega⟩
        rw [sum_bdry_subset]
        -- Only edges in Erem' contribute to ∑_i ((if Q.h i ∈ U then fbase i else 0) - (if Q.t i ∈ U then fbase i else 0))!
        have hiffU : ∀ c : Fin k, (c ∈ U) ↔ (ρ c = ⟨k - r, by omega⟩) := fun c => by
          dsimp only [ρ]
          by_cases hc : c ∈ Uᶜ
          · rw [dif_pos hc]
            have hlt := (eUc ⟨c, hc⟩).isLt
            simp only [Finset.mem_compl.mp hc, false_iff]
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          · rw [dif_neg hc]
            have hU : c ∈ U := by by_contra h; exact hc (Finset.mem_compl.mpr h)
            simp [hU]
        let Srem' : Finset (Fin Erem.card) := Finset.univ.filter fun i => (eE.symm i).1 ∈ Erem'
        rw [← Finset.sum_subset (Finset.subset_univ Srem')]
        · -- Biject Srem' with Fin Erem'.card via i ↦ eE' ⟨(eE.symm i).1, _⟩!
          unfold orientBdry bdry
          refine Finset.sum_bij (fun i hi => eE' ⟨(eE.symm i).1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have h1 := congrArg Subtype.val (eE'.injective hab)
              exact eE.symm.injective (Subtype.ext h1))
            (fun j _ => by
              let e := (eE'.symm j).1
              have he_rem : e ∈ Erem := hEsub_rem (eE'.symm j).2
              refine ⟨eE ⟨e, he_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using (eE'.symm j).2⟩, ?_⟩
              simp [e])
            (fun i hi => by
              have hi' : (eE.symm i).1 ∈ Erem' := (Finset.mem_filter.mp hi).2
              have hnotR : i ∉ Rset := fun hR => hR_not_Erem' i hR hi'
              have hf : fbase i = if o' (eE' ⟨(eE.symm i).1, hi'⟩) then (1 : ℤ) else -1 := by
                dsimp only [fbase]; rw [if_neg hnotR, dif_pos hi']
              rw [hf]
              have hh_iff : (Q.h i ∈ U) ↔ (Q'.h (eE' ⟨(eE.symm i).1, hi'⟩) = ⟨k - r, by omega⟩) := by
                rw [hiffU]; simp [Q, Q', π']
              have ht_iff : (Q.t i ∈ U) ↔ (Q'.t (eE' ⟨(eE.symm i).1, hi'⟩) = ⟨k - r, by omega⟩) := by
                rw [hiffU]; simp [Q, Q', π']
              simp [hh_iff, ht_iff])
        · intro i _ hi
          have hnot : (eE.symm i).1 ∉ Erem' := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hsame : ρ (Q.t i) = ρ (Q.h i) := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hiff : (Q.t i ∈ U) ↔ (Q.h i ∈ U) := by rw [hiffU, hiffU, hsame]
          by_cases ht : Q.t i ∈ U
          · simp [ht, hiff.mp ht]
          · simp [ht, mt hiff.mpr ht]
      rw [h1, h2, ho' ⟨k - r, by omega⟩, sub_self]
    obtain ⟨oR, hoR⟩ := hRconn βR hβR_sum
    -- Assemble full orientation oQ of Q!
    let oQ : Fin Erem.card → Bool := fun i =>
      if hR : i ∈ Rset then oR (Classical.choose (Finset.mem_image.mp hR))
      else if h' : (eE.symm i).1 ∈ Erem' then o' (eE' ⟨(eE.symm i).1, h'⟩)
      else true
    apply hQ_infeas
    refine ⟨oQ, fun c => ?_⟩
    -- Check boundary at c ∈ U vs c ∈ Uᶜ!
    have hR_val : ∀ j : Fin s, oQ (Esub j) = oR j := fun j => by
      have hm : Esub j ∈ Rset := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      dsimp only [oQ]; rw [dif_pos hm]
      have hspec := Classical.choose_spec (Finset.mem_image.mp hm)
      have heq : Classical.choose (Finset.mem_image.mp hm) = j := Esub.injective hspec.2
      rw [heq]
    have hsplit_c : orientBdry Q oQ c =
        bdry Q fbase c + ∑ j : Fin s,
          ((if Q.h (Esub j) = c then (if oR j then (1 : ℤ) else -1) else 0) -
            (if Q.t (Esub j) = c then (if oR j then (1 : ℤ) else -1) else 0)) := by
      unfold orientBdry bdry
      have hpart : (∑ i : Fin Erem.card, ((if Q.h i = c then (if oQ i then (1 : ℤ) else -1) else 0) -
          (if Q.t i = c then (if oQ i then (1 : ℤ) else -1) else 0))) =
          (∑ i : Fin Erem.card, ((if Q.h i = c then fbase i else 0) - (if Q.t i = c then fbase i else 0))) +
          ∑ i ∈ Rset, ((if Q.h i = c then (if oQ i then (1 : ℤ) else -1) else 0) -
            (if Q.t i = c then (if oQ i then (1 : ℤ) else -1) else 0)) := by
        have hRif : (∑ i ∈ Rset, ((if Q.h i = c then (if oQ i then (1 : ℤ) else -1) else 0) -
            (if Q.t i = c then (if oQ i then (1 : ℤ) else -1) else 0))) =
            ∑ i : Fin Erem.card, if i ∈ Rset then ((if Q.h i = c then (if oQ i then (1 : ℤ) else -1) else 0) -
              (if Q.t i = c then (if oQ i then (1 : ℤ) else -1) else 0)) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ Rset)]
          · apply Finset.sum_congr rfl; intro i hi; simp [hi]
          · intro i _ hi; simp [hi]
        rw [hRif, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        by_cases hiR : i ∈ Rset
        · simp [fbase, hiR]
        · simp only [fbase, oQ, hiR, ↓reduceIte, ↓reduceDIte, add_zero]
          by_cases h' : (eE.symm i).1 ∈ Erem' <;> simp [h']
      rw [hpart]; congr 1
      rw [Finset.sum_image (fun a _ b _ h => Esub.injective h)]
      apply Finset.sum_congr rfl; intro j _; rw [hR_val j]
    by_cases hcU : c ∈ U
    · obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp hcU
      have hRsum : (∑ j : Fin s, ((if Q.h (Esub j) = Vsub j0 then (if oR j then (1 : ℤ) else -1) else 0) -
          (if Q.t (Esub j) = Vsub j0 then (if oR j then (1 : ℤ) else -1) else 0))) = orientBdry R oR j0 := by
        unfold orientBdry bdry; apply Finset.sum_congr rfl; intro j _
        simp only [hRh j, hRt j, Vsub.injective.eq_iff]
      rw [hsplit_c, hRsum, Int.cast_add, hoR j0]
      dsimp only [βR]; ring
    · -- c ∈ Uᶜ: R has no edge touching c, and ρ c = ⟨(eUc ⟨c, _⟩).1, _⟩ has singleton ρ-fiber {c}!
      have hcUc : c ∈ Uᶜ := Finset.mem_compl.mpr hcU
      have hRzero : (∑ j : Fin s, ((if Q.h (Esub j) = c then (if oR j then (1 : ℤ) else -1) else 0) -
          (if Q.t (Esub j) = c then (if oR j then (1 : ℤ) else -1) else 0))) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        have h1 : Q.h (Esub j) ≠ c := fun h => hcU (h ▸ hRh j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h2 : Q.t (Esub j) ≠ c := fun h => hcU (h ▸ hRt j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        simp [h1, h2]
      have hρ_uniq : ∀ c2 : Fin k, ρ c2 = ρ c ↔ c2 = c := fun c2 => by
        constructor
        · intro heq
          dsimp only [ρ] at heq
          rw [dif_pos hcUc] at heq
          by_cases hc2 : c2 ∈ Uᶜ
          · rw [dif_pos hc2] at heq
            have hval := congrArg Fin.val heq; dsimp only at hval
            exact congrArg Subtype.val (eUc.injective (Fin.ext hval))
          · rw [dif_neg hc2] at heq
            have hval := congrArg Fin.val heq; dsimp only at hval
            have := (eUc ⟨c, hcUc⟩).isLt; omega
        · rintro rfl; rfl
      have hfb_eq : bdry Q fbase c = orientBdry Q' o' (ρ c) := by
        unfold bdry orientBdry
        let Srem' : Finset (Fin Erem.card) := Finset.univ.filter fun i => (eE.symm i).1 ∈ Erem'
        rw [← Finset.sum_subset (Finset.subset_univ Srem')]
        · refine Finset.sum_bij (fun i hi => eE' ⟨(eE.symm i).1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ hab => by
              have h1 := congrArg Subtype.val (eE'.injective hab)
              dsimp only at h1
              exact eE.symm.injective (Subtype.ext h1))
            (fun j _ => ⟨eE ⟨(eE'.symm j).1, hEsub_rem (eE'.symm j).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (eE'.symm j).2⟩, by simp⟩)
            (fun i hi => by
              have hi' : (eE.symm i).1 ∈ Erem' := (Finset.mem_filter.mp hi).2
              have hnotR : i ∉ Rset := fun hR => hR_not_Erem' i hR hi'
              have hf : fbase i = if o' (eE' ⟨(eE.symm i).1, hi'⟩) then (1 : ℤ) else -1 := by
                dsimp only [fbase]; rw [if_neg hnotR, dif_pos hi']
              rw [hf]
              have hh_iff : (Q.h i = c) ↔ (Q'.h (eE' ⟨(eE.symm i).1, hi'⟩) = ρ c) := by
                rw [← hρ_uniq]; simp [Q, Q', π']
              have ht_iff : (Q.t i = c) ↔ (Q'.t (eE' ⟨(eE.symm i).1, hi'⟩) = ρ c) := by
                rw [← hρ_uniq]; simp [Q, Q', π']
              simp [hh_iff, ht_iff])
        · intro i _ hi
          have hnot : (eE.symm i).1 ∉ Erem' := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hsame : ρ (Q.t i) = ρ (Q.h i) := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have h1 : Q.h i ≠ c := fun h => by
            rw [h, hρ_uniq] at hsame; exact Q.loopless i (hsame.trans h.symm)
          have h2 : Q.t i ≠ c := fun h => by
            rw [h] at hsame; have := (hρ_uniq (Q.h i)).mp hsame.symm; exact Q.loopless i (h.trans this.symm)
          simp [h1, h2]
      have hγ_eq : γQ c = ∑ v ∈ Finset.univ.filter (fun v => π' v = ρ c), γ v := by
        dsimp only [γQ]; congr 1; ext v; simp [π', hρ_uniq]
      rw [hsplit_c, hRzero, add_zero, hfb_eq, ho' (ρ c), ← hγ_eq]
  -- Apply Theorem 14 to Q!
  obtain ⟨hQsimp, hQsp⟩ := theorem14_reduced_simple_sparse Q hQ_red
  have hQ_m : Erem.card + 6 ≤ 3 * k := by
    have h := hQsp Finset.univ (by simp; omega)
    have hi : (innerEdges Q Finset.univ).card = Erem.card := by simp [innerEdges]
    simp [hi] at h; omega
  -- Apply (B.6): partition vertices and edges by fibers of π!
  let fib (c : Fin k) : Finset (Fin n) := Finset.univ.filter fun v => π v = c
  have hfib_ne : ∀ c : Fin k, (fib c).Nonempty := fun c => by
    obtain ⟨v, hv⟩ := hπ_surj c; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hfib_sum : (∑ c : Fin k, (fib c).card) = n := by
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fib := by
      intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hun : Finset.univ.biUnion fib = Finset.univ := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter, iff_true]
      exact ⟨π v, rfl⟩
    have := Finset.card_biUnion hdisj; rw [hun] at this; simpa using this.symm
  have hedge_sum : Erem.card + ∑ c : Fin k, (innerEdges J (fib c)).card = m := by
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun c => innerEdges J (fib c)) := by
      intro c1 _ c2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
      have a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2
      have b := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
      exact hne (a.symm.trans b)
    have hd2 : Disjoint Erem (Finset.univ.biUnion fun c => innerEdges J (fib c)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp h2
      have h := (Finset.mem_filter.mp hec).2
      exact (Finset.mem_filter.mp h1).2 ((Finset.mem_filter.mp h.1).2.trans (Finset.mem_filter.mp h.2).2.symm)
    have hun : Erem ∪ (Finset.univ.biUnion fun c => innerEdges J (fib c)) = Finset.univ := by
      ext e; simp only [Erem, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        innerEdges, fib, Finset.mem_filter, iff_true]
      by_cases h : π (J.t e) = π (J.h e)
      · right; exact ⟨π (J.t e), rfl, h.symm⟩
      · left; exact h
    have h := Finset.card_union_of_disjoint hd2
    rw [hun, Finset.card_biUnion hdisj] at h
    simpa using h.symm
  have hfib_le : ∀ c : Fin k, (innerEdges J (fib c)).card + 3 ≤ 3 * (fib c).card := fun c => by
    by_cases h1 : (fib c).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hi : innerEdges J (fib c) = ∅ := by
        rw [hv]; ext e; simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨a, b⟩; exact J.loopless e (a.trans b.symm)
      rw [hi, Finset.card_empty, h1]
    · have h2 : 2 ≤ (fib c).card := by have := Finset.card_pos.mpr (hfib_ne c); omega
      have := hσ (fib c) h2; omega
  have hsum_le : (∑ c : Fin k, (innerEdges J (fib c)).card) + 3 * k ≤ 3 * n := by
    have h1 : (∑ c : Fin k, ((innerEdges J (fib c)).card + 3)) ≤ ∑ c : Fin k, (3 * (fib c).card) :=
      Finset.sum_le_sum fun c _ => hfib_le c
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, hfib_sum] at h1
    omega
  refine ⟨by omega, fun htight => ?_⟩
  -- Equality forces EVERY fiber to have card 1!
  have hall1 : ∀ c : Fin k, (fib c).card = 1 := by
    intro c
    by_contra hne1
    have h2 : 2 ≤ (fib c).card := by have := Finset.card_pos.mpr (hfib_ne c); omega
    have hstrict : (innerEdges J (fib c)).card + 3 < 3 * (fib c).card := by have := hσ (fib c) h2; omega
    have hlt : (∑ x : Fin k, ((innerEdges J (fib x)).card + 3)) < ∑ x : Fin k, (3 * (fib x).card) :=
      Finset.sum_lt_sum (fun x _ => hfib_le x) ⟨c, Finset.mem_univ c, hstrict⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, hfib_sum] at hlt
    omega
  -- Hence π is injective (and bijective!), Erem = univ, and J ≅ Q is simple and (3,6)-sparse!
  have hπ_inj : Function.Injective π := fun a b hab => by
    have ha : a ∈ fib (π a) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have hb : b ∈ fib (π a) := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hall1 (π a))
    rw [hw, Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  have hEuniv : Erem = Finset.univ := by
    ext e; simp only [Erem, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun h => J.loopless e (hπ_inj h)
  have hJsimp : IsSimple J := fun e1 e2 heq => by
    have h1 : eE ⟨e1, hEuniv ▸ Finset.mem_univ e1⟩ = eE ⟨e2, hEuniv ▸ Finset.mem_univ e2⟩ :=
      hQsimp (by
        dsimp only [Q]; simp only [Equiv.symm_apply_apply]
        rcases Sym2.eq_iff.mp heq with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh]
        · rw [ht, hh, Sym2.eq_swap])
    exact congrArg Subtype.val (eE.injective h1)
  have hJsp : IsSparse36 J := fun Y hY3 => by
    let Y' : Finset (Fin k) := Y.image π
    have hY'card : Y'.card = Y.card := Finset.card_image_of_injective Y hπ_inj
    have hQle := hQsp Y' (by omega)
    have hle : (innerEdges J Y).card ≤ (innerEdges Q Y').card := by
      let f : {e : Fin m // e ∈ innerEdges J Y} → {i : Fin Erem.card // i ∈ innerEdges Q Y'} := fun e =>
        ⟨eE ⟨e.1, hEuniv ▸ Finset.mem_univ e.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp e.2).2
          dsimp only [Q]; simp only [Equiv.symm_apply_apply]
          exact ⟨Finset.mem_image_of_mem π h.1, Finset.mem_image_of_mem π h.2⟩⟩⟩
      have hfinj : Function.Injective f := fun a b hab => by
        have h1 := congrArg Subtype.val hab
        dsimp only [f] at h1
        have h2 := eE.injective h1
        have h3 := congrArg Subtype.val h2
        exact Subtype.ext h3
      have hcard := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hcard; exact hcard
    omega
  exact ⟨hJsimp, hJsp, by omega⟩

-- ### Part 4B: Lemma 29 (Splitting a Low-Degree Vertex)

private lemma lemma29_split_low_deg {n m : ℕ} (H : MGraph n m) (hT : IsTight36 H) (hn : 6 ≤ n)
    (u : Fin n) (hdeg_lo : 3 ≤ deg H u) (hdeg_hi : deg H u ≤ 5)
    (β : Fin n → ZMod 3) (hβ : (∑ w : Fin n, β w) = 0)
    (ℓ : ℕ) (hℓ_pos : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ deg H u) (hrem : deg H u ≤ 2 * ℓ + 2)
    (hunp : (2 * ℓ = deg H u ∧ β u = 0) ∨ (2 * ℓ < deg H u ∧ β u ≠ 0)) :
    ∃ (m' : ℕ) (H' : MGraph (n - 1) m') (β' : Fin (n - 1) → ZMod 3),
      m' = m - deg H u + ℓ ∧
      (∑ w : Fin (n - 1), β' w) = 0 ∧
      IsGraphConn H' ∧
      IsBridgeless H' ∧
      (∀ X : Finset (Fin (n - 1)), 2 ≤ X.card → (innerEdges H' X).card + 1 ≤ 3 * (X.card - 1)) ∧
      (HasMod3Orient H' β' → HasMod3Orient H β) := by
  let V' : Finset (Fin n) := Finset.univ.erase u
  have hV'card : V'.card = n - 1 := by simp [V']
  let eV : V' ≃ Fin (n - 1) := V'.equivFinOfCardEq hV'card
  let E_old : Finset (Fin m) := innerEdges H V'
  let E_inc : Finset (Fin m) := Finset.univ.filter fun e => H.t e = u ∨ H.h e = u
  have hE_disj : Disjoint E_old E_inc := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2 with ht | hh
    · exact (Finset.mem_erase.mp h1'.1).1 ht
    · exact (Finset.mem_erase.mp h1'.2).1 hh
  have hE_un : E_old ∪ E_inc = Finset.univ := by
    ext e; simp only [E_old, E_inc, innerEdges, V', Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, and_true, iff_true]
    by_cases ht : H.t e = u
    · right; left; exact ht
    · by_cases hh : H.h e = u
      · right; right; exact hh
      · left; exact ⟨ht, hh⟩
  have hE_sum : E_old.card + deg H u = m := by
    have h := Finset.card_union_of_disjoint hE_disj
    rw [hE_un] at h; unfold deg; simpa using h.symm
  have hE_inc_card : E_inc.card = deg H u := rfl
  let eOld : E_old ≃ Fin E_old.card := E_old.equivFin
  let eInc : Fin (deg H u) ≃ E_inc := (E_inc.equivFinOfCardEq hE_inc_card).symm
  -- Neighbor map on E_inc into V' (injective because H is simple!)
  let nbr (e : Fin m) : Fin n := if H.t e = u then H.h e else H.t e
  have hnbr_mem : ∀ e ∈ E_inc, nbr e ∈ V' := fun e he => by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    dsimp only [nbr]
    rcases (Finset.mem_filter.mp he).2 with ht | hh
    · simp only [ht, ↓reduceIte]; exact fun h => H.loopless e (ht.trans h.symm)
    · have ht' : H.t e ≠ u := fun h => H.loopless e (h.trans hh.symm)
      simp only [ht', ↓reduceIte]; exact ht'
  have hnbr_inj : ∀ e1 ∈ E_inc, ∀ e2 ∈ E_inc, nbr e1 = nbr e2 → e1 = e2 := fun e1 he1 e2 he2 h => by
    apply H.loopless e1 |> fun _ => hT.1
    dsimp only [nbr] at h ⊢
    rcases (Finset.mem_filter.mp he1).2 with ht1 | hh1 <;> rcases (Finset.mem_filter.mp he2).2 with ht2 | hh2
    · simp only [ht1, ht2, ↓reduceIte] at h; rw [ht1, ht2, h]
    · have ht2' : H.t e2 ≠ u := fun x => H.loopless e2 (x.trans hh2.symm)
      simp only [ht1, ht2', ↓reduceIte] at h; rw [ht1, hh2, h, Sym2.eq_swap]
    · have ht1' : H.t e1 ≠ u := fun x => H.loopless e1 (x.trans hh1.symm)
      simp only [ht1', ht2, ↓reduceIte] at h; rw [hh1, ht2, h, Sym2.eq_swap]
    · have ht1' : H.t e1 ≠ u := fun x => H.loopless e1 (x.trans hh1.symm)
      have ht2' : H.t e2 ≠ u := fun x => H.loopless e2 (x.trans hh2.symm)
      simp only [ht1', ht2', ↓reduceIte] at h; rw [hh1, hh2, h]
  -- Pair k : Fin ℓ pairs eInc ⟨2*k, _⟩ (endpoint a_k) and eInc ⟨2*k+1, _⟩ (endpoint b_k)!
  let p1 (k : Fin ℓ) : Fin m := (eInc ⟨2 * k.1, by omega⟩).1
  let p2 (k : Fin ℓ) : Fin m := (eInc ⟨2 * k.1 + 1, by omega⟩).1
  have hp1_mem : ∀ k : Fin ℓ, p1 k ∈ E_inc := fun k => (eInc ⟨2 * k.1, by omega⟩).2
  have hp2_mem : ∀ k : Fin ℓ, p2 k ∈ E_inc := fun k => (eInc ⟨2 * k.1 + 1, by omega⟩).2
  let m' : ℕ := E_old.card + ℓ
  let H' : MGraph (n - 1) m' :=
    ⟨fun i => if h : i.1 < E_old.card then
        eV ⟨H.t (eOld.symm ⟨i.1, h⟩).1, (Finset.mem_filter.mp (eOld.symm ⟨i.1, h⟩).2).2.1⟩
      else
        let k : Fin ℓ := ⟨i.1 - E_old.card, by omega⟩
        eV ⟨nbr (p1 k), hnbr_mem (p1 k) (hp1_mem k)⟩,
     fun i => if h : i.1 < E_old.card then
        eV ⟨H.h (eOld.symm ⟨i.1, h⟩).1, (Finset.mem_filter.mp (eOld.symm ⟨i.1, h⟩).2).2.2⟩
      else
        let k : Fin ℓ := ⟨i.1 - E_old.card, by omega⟩
        eV ⟨nbr (p2 k), hnbr_mem (p2 k) (hp2_mem k)⟩,
     fun i heq => by
       by_cases h : i.1 < E_old.card
       · simp only [dif_pos h] at heq
         exact H.loopless _ (congrArg Subtype.val (eV.injective heq))
       · simp only [dif_neg h] at heq
         let k : Fin ℓ := ⟨i.1 - E_old.card, by omega⟩
         have hne_val : nbr (p1 k) = nbr (p2 k) := congrArg Subtype.val (eV.injective heq)
         have he12 : p1 k = p2 k := hnbr_inj _ (hp1_mem k) _ (hp2_mem k) hne_val
         have := eInc.injective (Subtype.ext he12)
         have := congrArg Fin.val this; dsimp only at this; omega⟩
  -- Choose orientation of unpaired incident edges (indices 2*ℓ .. deg H u - 1) realizing β u at u!
  let sgnU (e : Fin m) (b : Bool) : ℤ :=
    (if H.h e = u then (if b then 1 else -1) else 0) - (if H.t e = u then (if b then 1 else -1) else 0)
  have hsgnU_pm : ∀ e ∈ E_inc, ∃ b_pos b_neg : Bool, sgnU e b_pos = 1 ∧ sgnU e b_neg = -1 := fun e he => by
    have hne := H.loopless e
    rcases (Finset.mem_filter.mp he).2 with ht | hh
    · have hh' : H.h e ≠ u := fun h => hne (ht.trans h.symm)
      exact ⟨false, true, by simp [sgnU, ht, hh'], by simp [sgnU, ht, hh']⟩
    · have ht' : H.t e ≠ u := fun h => hne (h.trans hh.symm)
      exact ⟨true, false, by simp [sgnU, hh, ht'], by simp [sgnU, hh, ht']⟩
  let Unp : Finset (Fin m) := (Finset.univ.filter fun j : Fin (deg H u) => 2 * ℓ ≤ j.1).image (fun j => (eInc j).1)
  have hUnp_sub : Unp ⊆ E_inc := fun e he => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact (eInc j).2
  have hUnp_card : Unp.card = deg H u - 2 * ℓ := by
    rw [Finset.card_image_of_injective _ (fun a b h => eInc.injective (Subtype.ext h))]
    have hbi : (Finset.univ.filter fun j : Fin (deg H u) => 2 * ℓ ≤ j.1).card = deg H u - 2 * ℓ := by
      let f : {j : Fin (deg H u) // 2 * ℓ ≤ j.1} → Fin (deg H u - 2 * ℓ) := fun j => ⟨j.1.1 - 2 * ℓ, by omega⟩
      have hfb : Function.Bijective f :=
        ⟨fun a b h => Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; have := a.2; have := b.2; omega)),
         fun y => ⟨⟨⟨2 * ℓ + y.1, by have := y.isLt; omega⟩, Nat.le_add_right _ _⟩, Fin.ext (by dsimp only [f]; omega)⟩⟩
      have hc := Fintype.card_of_bijective hfb
      rw [Fintype.card_subtype, Fintype.card_fin] at hc
      exact hc
    exact hbi
  have hex_unp : ∃ o_unp : Fin m → Bool,
      ((∑ e ∈ Unp, sgnU e (o_unp e) : ℤ) : ZMod 3) = β u := by
    have hcnt : Unp.card = 0 ∨ Unp.card = 1 ∨ Unp.card = 2 := by omega
    rcases hcnt with h0 | h1 | h2
    · have hβ0 : β u = 0 := by rcases hunp with ⟨_, h⟩ | ⟨hlt, _⟩; exact h; omega
      refine ⟨fun _ => true, ?_⟩
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, Int.cast_zero, hβ0]
    · have hβne : β u ≠ 0 := by rcases hunp with ⟨heq, _⟩ | ⟨_, h⟩; omega; exact h
      obtain ⟨e0, he0eq⟩ := Finset.card_eq_one.mp h1
      obtain ⟨bp, bn, hbp, hbn⟩ := hsgnU_pm e0 (hUnp_sub (he0eq ▸ Finset.mem_singleton_self e0))
      have hβ12 : β u = 1 ∨ β u = 2 := by
        have hv := (β u).val; have hlt := (β u).val_lt
        have heq : β u = ((β u).val : ZMod 3) := (ZMod.natCast_zmod_val (β u)).symm
        rw [heq] at hβne ⊢; interval_cases (β u).val
        · exact absurd rfl hβne
        · left; decide
        · right; decide
      rcases hβ12 with h | h
      · exact ⟨fun _ => bp, by rw [he0eq, Finset.sum_singleton, hbp, h]; decide⟩
      · exact ⟨fun _ => bn, by rw [he0eq, Finset.sum_singleton, hbn, h]; decide⟩
    · have hβne : β u ≠ 0 := by rcases hunp with ⟨heq, _⟩ | ⟨_, h⟩; omega; exact h
      obtain ⟨e0, e1, hne, he01⟩ := Finset.card_eq_two.mp h2
      obtain ⟨bp0, bn0, hbp0, hbn0⟩ := hsgnU_pm e0 (hUnp_sub (he01 ▸ Finset.mem_insert_self e0 {e1}))
      obtain ⟨bp1, bn1, hbp1, hbn1⟩ := hsgnU_pm e1 (hUnp_sub (he01 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e1)))
      have hβ12 : β u = 1 ∨ β u = 2 := by
        have hv := (β u).val; have hlt := (β u).val_lt
        have heq : β u = ((β u).val : ZMod 3) := (ZMod.natCast_zmod_val (β u)).symm
        rw [heq] at hβne ⊢; interval_cases (β u).val
        · exact absurd rfl hβne
        · left; decide
        · right; decide
      rcases hβ12 with h | h
      · refine ⟨fun e => if e = e0 then bn0 else bn1, ?_⟩
        rw [he01, Finset.sum_pair hne]; simp [hne.symm, hbn0, hbn1, h]; decide
      · refine ⟨fun e => if e = e0 then bp0 else bp1, ?_⟩
        rw [he01, Finset.sum_pair hne]; simp [hne.symm, hbp0, hbp1, h]
  obtain ⟨o_unp, ho_unp⟩ := hex_unp
  let f_unp : Fin m → ℤ := fun e => if e ∈ Unp then (if o_unp e then 1 else -1) else 0
  let β' : Fin (n - 1) → ZMod 3 := fun x => β (eV.symm x).1 - (bdry H f_unp (eV.symm x).1 : ZMod 3)
  have hβ'_sum : (∑ x : Fin (n - 1), β' x) = 0 := by
    dsimp only [β']; rw [Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin (n - 1), β (eV.symm x).1) = -β u := by
      rw [Equiv.sum_comp eV.symm (fun w : V' => β w.1), Finset.univ_eq_attach, Finset.sum_attach (s := V') (f := β)]
      have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ u)
      linear_combination hadd + hβ
    have h2 : (∑ x : Fin (n - 1), (bdry H f_unp (eV.symm x).1 : ZMod 3)) = -β u := by
      rw [← Int.cast_sum, Equiv.sum_comp eV.symm (fun w : V' => bdry H f_unp w.1),
        Finset.univ_eq_attach, Finset.sum_attach (s := V') (f := bdry H f_unp)]
      have hadd := Finset.add_sum_erase Finset.univ (bdry H f_unp) (Finset.mem_univ u)
      rw [sum_bdry_univ] at hadd
      have hbu : (bdry H f_unp u : ZMod 3) = β u := by
        rw [← ho_unp]; congr 1
        unfold bdry; rw [← Finset.sum_subset (Finset.subset_univ Unp)]
        · apply Finset.sum_congr rfl; intro e he; simp [f_unp, sgnU, he]
        · intro e _ he; simp [f_unp, he]
      have hsumV : (∑ w ∈ V', bdry H f_unp w) = -bdry H f_unp u := by linarith
      rw [hsumV, Int.cast_neg, hbu]
    rw [h1, h2, sub_self]
  -- Connectedness & bridgelessness: prove EVERY nontrivial cut of H' has >= 2 edges (already in H - u)!
  have hcut2 : ∀ X : Finset (Fin (n - 1)), X.Nonempty → X ≠ Finset.univ → 2 ≤ (cutEdges H' X).card := by
    intro X hXne hXnu
    let X0 : Finset (Fin n) := X.image (fun x => (eV.symm x).1)
    let Y0 : Finset (Fin n) := V' \ X0
    have hX0sub : X0 ⊆ V' := fun w hw => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact (eV.symm x).2
    have hX0card : X0.card = X.card := Finset.card_image_of_injective X (fun a b h => eV.symm.injective (Subtype.ext h))
    have hY0card : Y0.card = n - 1 - X.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hX0sub
      change Y0.card + X0.card = V'.card at h1
      omega
    have hX0pos : 1 ≤ X0.card := by rw [hX0card]; exact Finset.card_pos.mpr hXne
    have hY0pos : 1 ≤ Y0.card := by
      have hlt : X.card < n - 1 := by
        have hle := Finset.card_le_univ X; simp at hle
        have hne : X.card ≠ n - 1 := fun h => hXnu (Finset.eq_univ_of_card X (by simpa using h))
        omega
      omega
    -- Old cut edges in E_old crossing (X0, Y0) inject into cutEdges H' X!
    let oldCut : Finset (Fin m) := E_old.filter fun e => (H.t e ∈ X0) ≠ (H.h e ∈ X0)
    have hold_le : oldCut.card ≤ (cutEdges H' X).card := by
      let f : {e : Fin m // e ∈ oldCut} → {i : Fin m' // i ∈ cutEdges H' X} := fun e =>
        let e_mem : e.1 ∈ E_old := (Finset.mem_filter.mp e.2).1
        let idx : Fin E_old.card := eOld ⟨e.1, e_mem⟩
        ⟨⟨idx.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [H']; rw [dif_pos idx.isLt, dif_pos idx.isLt]
          have hcross := (Finset.mem_filter.mp e.2).2
          have hiff : ∀ (w : Fin n) (hw : w ∈ V'), (eV ⟨w, hw⟩ ∈ X) ↔ (w ∈ X0) := fun w hw => by
            constructor
            · intro h; exact Finset.mem_image.mpr ⟨eV ⟨w, hw⟩, h, by simp⟩
            · intro h; obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp h
              have : eV ⟨w, hw⟩ = x := by
                have : (⟨w, hw⟩ : V') = eV.symm x := Subtype.ext hxw.symm
                rw [this, Equiv.apply_symm_apply]
              rwa [this]
          have he_sub : eOld.symm ⟨idx.1, idx.isLt⟩ = ⟨e.1, e_mem⟩ := by
            have : (⟨idx.1, idx.isLt⟩ : Fin E_old.card) = idx := Fin.ext rfl
            rw [this]; simp [idx]
          have h1 := hiff (H.t (eOld.symm ⟨idx.1, idx.isLt⟩).1) (Finset.mem_filter.mp (eOld.symm ⟨idx.1, idx.isLt⟩).2).2.1
          have h2 := hiff (H.h (eOld.symm ⟨idx.1, idx.isLt⟩).1) (Finset.mem_filter.mp (eOld.symm ⟨idx.1, idx.isLt⟩).2).2.2
          have ht_eq : H.t (eOld.symm ⟨idx.1, idx.isLt⟩).1 = H.t e.1 := congrArg (fun x : E_old => H.t x.1) he_sub
          have hh_eq : H.h (eOld.symm ⟨idx.1, idx.isLt⟩).1 = H.h e.1 := congrArg (fun x : E_old => H.h x.1) he_sub
          have h1' : (eV ⟨H.t (eOld.symm ⟨idx.1, idx.isLt⟩).1, (Finset.mem_filter.mp (eOld.symm ⟨idx.1, idx.isLt⟩).2).2.1⟩ ∈ X) ↔
              (H.t e.1 ∈ X0) := h1.trans (by rw [ht_eq])
          have h2' : (eV ⟨H.h (eOld.symm ⟨idx.1, idx.isLt⟩).1, (Finset.mem_filter.mp (eOld.symm ⟨idx.1, idx.isLt⟩).2).2.2⟩ ∈ X) ↔
              (H.h e.1 ∈ X0) := h2.trans (by rw [hh_eq])
          intro heq; apply hcross; exact propext (h1'.symm.trans (by rw [heq]; exact h2'))⟩⟩
      have hfinj : Function.Injective f := fun a b hab => by
        have h1 := congrArg (fun z : {i : Fin m' // i ∈ cutEdges H' X} => z.1.1) hab
        dsimp only [f] at h1
        have h2 := eOld.injective (Fin.ext h1)
        have h3 := congrArg Subtype.val h2
        exact Subtype.ext h3
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    -- Notice oldCut = (cutEdges H Z) \ (edges between Z and u) for Z = X0 or Z = Y0!
    have hloss : ∀ Z : Finset (Fin n), Z ⊆ V' →
        ((cutEdges H Z).filter fun e => H.t e = u ∨ H.h e = u).card ≤ Z.card := by
      intro Z hZV
      let f : {e : Fin m // e ∈ (cutEdges H Z).filter fun e => H.t e = u ∨ H.h e = u} → {w : Fin n // w ∈ Z} := fun e =>
        ⟨nbr e.1, by
          have h1 := (Finset.mem_filter.mp e.2).1
          have hcross := (Finset.mem_filter.mp h1).2
          have huZ : u ∉ Z := fun h => (Finset.mem_erase.mp (hZV h)).1 rfl
          dsimp only [nbr]
          rcases (Finset.mem_filter.mp e.2).2 with ht | hh
          · simp only [ht, ↓reduceIte]; by_contra h; exact hcross (by simp [ht, huZ, h])
          · have ht' : H.t e.1 ≠ u := fun h => H.loopless e.1 (h.trans hh.symm)
            simp only [ht', ↓reduceIte]; by_contra h; exact hcross (by simp [hh, huZ, h])⟩
      have hfinj : Function.Injective f := fun a b hab => Subtype.ext (hnbr_inj a.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.2).2⟩)
        b.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp b.2).2⟩) (congrArg Subtype.val hab))
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    have hcut_minus_u : ∀ Z : Finset (Fin n), (Z = X0 ∨ Z = Y0) →
        (cutEdges H Z).card ≤ oldCut.card + ((cutEdges H Z).filter fun e => H.t e = u ∨ H.h e = u).card := by
      intro Z hZ
      have hsub : cutEdges H Z ⊆ oldCut ∪ (cutEdges H Z).filter (fun e => H.t e = u ∨ H.h e = u) := by
        intro e he
        by_cases heu : H.t e = u ∨ H.h e = u
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, heu⟩)
        · push Not at heu
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            Finset.mem_erase.mpr ⟨heu.1, Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨heu.2, Finset.mem_univ _⟩⟩, ?_⟩)
          have hcross := (Finset.mem_filter.mp he).2
          rcases hZ with rfl | rfl
          · exact hcross
          · have h1 : H.t e ∈ V' := Finset.mem_erase.mpr ⟨heu.1, Finset.mem_univ _⟩
            have h2 : H.h e ∈ V' := Finset.mem_erase.mpr ⟨heu.2, Finset.mem_univ _⟩
            simp only [Y0, Finset.mem_sdiff, h1, h2, true_and] at hcross
            by_cases ht : H.t e ∈ X0 <;> by_cases hh : H.h e ∈ X0 <;> simp_all
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hold2 : 2 ≤ oldCut.card := by
      by_cases hX1 : X0.card = 1
      · have h3 := tight_cut_ge_three H hT (by omega) X0 (Finset.card_pos.mp (by omega))
          (fun h => (Finset.mem_erase.mp (hX0sub (h ▸ Finset.mem_univ u))).1 rfl)
        have hl := hloss X0 hX0sub; have hc := hcut_minus_u X0 (Or.inl rfl); omega
      · by_cases hX2 : X0.card = 2
        · have hsum := sum_deg_subset H X0
          have hmin : 6 ≤ ∑ w ∈ X0, deg H w := by
            have h1 : ∑ _w ∈ X0, (3 : ℕ) ≤ ∑ w ∈ X0, deg H w :=
              Finset.sum_le_sum fun w _ => tight_min_deg_ge_three H hT (by omega) w
            simp [hX2] at h1; omega
          have hin : (innerEdges H X0).card ≤ 1 := by
            have := simple_innerEdges_le_choose_two H hT.1 X0; rw [hX2] at this; simpa [Nat.choose] using this
          have h4 : 4 ≤ (cutEdges H X0).card := by omega
          have hl := hloss X0 hX0sub; have hc := hcut_minus_u X0 (Or.inl rfl); omega
        · by_cases hY1 : Y0.card = 1
          · have h3 := tight_cut_ge_three H hT (by omega) Y0 (Finset.card_pos.mp (by omega))
              (fun h => (Finset.mem_erase.mp (Finset.sdiff_subset (h ▸ Finset.mem_univ u))).1 rfl)
            have hl := hloss Y0 Finset.sdiff_subset; have hc := hcut_minus_u Y0 (Or.inr rfl); omega
          · by_cases hY2 : Y0.card = 2
            · have hsum := sum_deg_subset H Y0
              have hmin : 6 ≤ ∑ w ∈ Y0, deg H w := by
                have h1 : ∑ _w ∈ Y0, (3 : ℕ) ≤ ∑ w ∈ Y0, deg H w :=
                  Finset.sum_le_sum fun w _ => tight_min_deg_ge_three H hT (by omega) w
                simp [hY2] at h1; omega
              have hin : (innerEdges H Y0).card ≤ 1 := by
                have := simple_innerEdges_le_choose_two H hT.1 Y0; rw [hY2] at this; simpa [Nat.choose] using this
              have h4 : 4 ≤ (cutEdges H Y0).card := by omega
              have hl := hloss Y0 Finset.sdiff_subset; have hc := hcut_minus_u Y0 (Or.inr rfl); omega
            · -- Both X0.card >= 3 and Y0.card >= 3! Sum of edges to u from X0 and Y0 is deg H u <= 5, so one has <= 2!
              have hX3 : 3 ≤ X0.card := by omega
              have hY3 : 3 ≤ Y0.card := by omega
              have hdisj_u : Disjoint ((cutEdges H X0).filter fun e => H.t e = u ∨ H.h e = u)
                  ((cutEdges H Y0).filter fun e => H.t e = u ∨ H.h e = u) := by
                rw [Finset.disjoint_left]; intro e h1 h2
                have hne := H.loopless e
                have huX : u ∉ X0 := fun h => (Finset.mem_erase.mp (hX0sub h)).1 rfl
                have huY : u ∉ Y0 := fun h => (Finset.mem_erase.mp (Finset.sdiff_subset h)).1 rfl
                have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                rcases (Finset.mem_filter.mp h1).2 with ht | hh
                · have hhX : H.h e ∈ X0 := by by_contra h; exact hc1 (by simp [ht, huX, h])
                  have hhY : H.h e ∈ Y0 := by by_contra h; exact hc2 (by simp [ht, huY, h])
                  exact (Finset.mem_sdiff.mp hhY).2 hhX
                · have htX : H.t e ∈ X0 := by by_contra h; exact hc1 (by simp [hh, huX, h])
                  have htY : H.t e ∈ Y0 := by by_contra h; exact hc2 (by simp [hh, huY, h])
                  exact (Finset.mem_sdiff.mp htY).2 htX
              have hsum_u : ((cutEdges H X0).filter fun e => H.t e = u ∨ H.h e = u).card +
                  ((cutEdges H Y0).filter fun e => H.t e = u ∨ H.h e = u).card ≤ deg H u := by
                rw [← Finset.card_union_of_disjoint hdisj_u]
                exact Finset.card_le_card (Finset.union_subset
                  (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩)
                  (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩))
              have hX0c : 3 ≤ X0ᶜ.card := by have h1 := Finset.card_add_card_compl X0; rw [Fintype.card_fin] at h1; omega
              have hY0c : 3 ≤ Y0ᶜ.card := by have h1 := Finset.card_add_card_compl Y0; rw [Fintype.card_fin] at h1; omega
              have h6X := tight_cut_ge_six H hT X0 hX3 hX0c
              have h6Y := tight_cut_ge_six H hT Y0 hY3 hY0c
              have hcX := hcut_minus_u X0 (Or.inl rfl)
              have hcY := hcut_minus_u Y0 (Or.inr rfl)
              omega
    omega
  -- Verify σ_{H'}(X) >= 1 for all X with 2 <= X.card!
  have hσ' : ∀ X : Finset (Fin (n - 1)), 2 ≤ X.card → (innerEdges H' X).card + 1 ≤ 3 * (X.card - 1) := by
    intro X hX2
    let X0 : Finset (Fin n) := X.image (fun x => (eV.symm x).1)
    have hX0sub : X0 ⊆ V' := fun w hw => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact (eV.symm x).2
    have hX0card : X0.card = X.card := Finset.card_image_of_injective X (fun a b h => eV.symm.injective (Subtype.ext h))
    have huX0 : u ∉ X0 := fun h => (Finset.mem_erase.mp (hX0sub h)).1 rfl
    let inOld : Finset (Fin m') := (innerEdges H' X).filter fun i => i.1 < E_old.card
    let inNew : Finset (Fin m') := (innerEdges H' X).filter fun i => ¬ i.1 < E_old.card
    have hsplit_in : (innerEdges H' X).card = inOld.card + inNew.card := by
      have hd : Disjoint inOld inNew := by
        rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : inOld ∪ inNew = innerEdges H' X := by
        ext i; simp only [inOld, inNew, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hold_le : inOld.card ≤ (innerEdges H X0).card := by
      let f : {i : Fin m' // i ∈ inOld} → {e : Fin m // e ∈ innerEdges H X0} := fun i =>
        let hlt : i.1.1 < E_old.card := (Finset.mem_filter.mp i.2).2
        ⟨(eOld.symm ⟨i.1.1, hlt⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp i.2).1).2
          dsimp only [H'] at hi; rw [dif_pos hlt, dif_pos hlt] at hi
          exact ⟨Finset.mem_image.mpr ⟨_, hi.1, by simp⟩, Finset.mem_image.mpr ⟨_, hi.2, by simp⟩⟩⟩⟩
      have hfinj : Function.Injective f := fun a b hab => by
        have h1 := congrArg Subtype.val hab
        dsimp only [f] at h1
        have h2 := congrArg Fin.val (eOld.symm.injective (Subtype.ext h1))
        exact Subtype.ext (Fin.ext h2)
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    -- Each new edge in inNew gives 2 DISTINCT edges of H between u and X0 (contained in innerEdges H (insert u X0) \ innerEdges H X0)!
    let matchE : Finset (Fin m) := inNew.biUnion fun i =>
      if h : i.1 < E_old.card then (∅ : Finset (Fin m))
      else {p1 ⟨i.1 - E_old.card, by omega⟩, p2 ⟨i.1 - E_old.card, by omega⟩}
    have hmatch_card : matchE.card = 2 * inNew.card := by
      have hdisj : (inNew : Set (Fin m')).PairwiseDisjoint (fun i =>
          if h : i.1 < E_old.card then (∅ : Finset (Fin m))
          else {p1 ⟨i.1 - E_old.card, by omega⟩, p2 ⟨i.1 - E_old.card, by omega⟩}) := by
        intro a ha b hb hne
        have ha' : ¬ a.1 < E_old.card := (Finset.mem_filter.mp ha).2
        have hb' : ¬ b.1 < E_old.card := (Finset.mem_filter.mp hb).2
        rw [Function.onFun, dif_neg ha', dif_neg hb', Finset.disjoint_left]
        intro e he1 he2
        have hka : a.1 - E_old.card ≠ b.1 - E_old.card := fun h => hne (Fin.ext (by omega))
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
          (have := congrArg Fin.val (eInc.injective (Subtype.ext h)); dsimp only at this; omega)
      rw [Finset.card_biUnion hdisj]
      have h2 : ∀ i ∈ inNew, (if h : i.1 < E_old.card then (∅ : Finset (Fin m))
          else {p1 ⟨i.1 - E_old.card, by omega⟩, p2 ⟨i.1 - E_old.card, by omega⟩}).card = 2 := by
        intro i hi
        have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
        rw [dif_neg hi', Finset.card_pair]
        intro h; have := congrArg Fin.val (eInc.injective (Subtype.ext h)); dsimp only at this; omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmatch_sub : matchE ⊆ innerEdges H (insert u X0) := by
      intro e he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
      rw [dif_neg hi', Finset.mem_insert, Finset.mem_singleton] at hei
      have hXi := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      dsimp only [H'] at hXi; rw [dif_neg hi', dif_neg hi'] at hXi
      let k : Fin ℓ := ⟨i.1 - E_old.card, by omega⟩
      have hmem_in : ∀ (e0 : Fin m) (he0 : e0 ∈ E_inc), eV ⟨nbr e0, hnbr_mem e0 he0⟩ ∈ X → e0 ∈ innerEdges H (insert u X0) := by
        intro e0 he0 hnbrX
        have hnbrX0 : nbr e0 ∈ X0 := Finset.mem_image.mpr ⟨_, hnbrX, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e0, ?_⟩
        rcases (Finset.mem_filter.mp he0).2 with ht | hh
        · exact ⟨ht.symm ▸ Finset.mem_insert_self u X0, Finset.mem_insert_of_mem (by simpa [nbr, ht] using hnbrX0)⟩
        · have ht' : H.t e0 ≠ u := fun h => H.loopless e0 (h.trans hh.symm)
          exact ⟨Finset.mem_insert_of_mem (by simpa [nbr, ht'] using hnbrX0), hh.symm ▸ Finset.mem_insert_self u X0⟩
      rcases hei with rfl | rfl
      · exact hmem_in (p1 k) (hp1_mem k) hXi.1
      · exact hmem_in (p2 k) (hp2_mem k) hXi.2
    have hmatch_disj : Disjoint (innerEdges H X0) matchE := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp h2
      have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
      rw [dif_neg hi', Finset.mem_insert, Finset.mem_singleton] at hei
      have heInc : e ∈ E_inc := by rcases hei with rfl | rfl; exact hp1_mem _; exact hp2_mem _
      have hX := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp heInc).2 with ht | hh
      · exact huX0 (ht ▸ hX.1)
      · exact huX0 (hh ▸ hX.2)
    have hXu_le : (innerEdges H X0).card + 2 * inNew.card ≤ (innerEdges H (insert u X0)).card := by
      rw [← hmatch_card, ← Finset.card_union_of_disjoint hmatch_disj]
      exact Finset.card_le_card (Finset.union_subset (fun e he => by
        have h := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩)
        hmatch_sub)
    by_cases hXeq2 : X.card = 2
    · have h1 : (innerEdges H X0).card ≤ 1 := by
        have := simple_innerEdges_le_choose_two H hT.1 X0; rw [hX0card, hXeq2] at this; simpa [Nat.choose] using this
      have hmatch_le2 : 2 * inNew.card ≤ 2 := by
        have f_le : matchE.card ≤ X0.card := by
          let f : {e : Fin m // e ∈ matchE} → {w : Fin n // w ∈ X0} := fun e =>
            ⟨nbr e.1, by
              have hm := hmatch_sub e.2
              have h1' := (Finset.mem_filter.mp hm).2
              obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp e.2
              have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
              rw [dif_neg hi', Finset.mem_insert, Finset.mem_singleton] at hei
              have heInc : e.1 ∈ E_inc := by rcases hei with h | h <;> rw [h]; exact hp1_mem _; exact hp2_mem _
              rcases (Finset.mem_filter.mp heInc).2 with ht | hh
              · simp only [nbr, ht, ↓reduceIte]
                rcases Finset.mem_insert.mp h1'.2 with heq | hmem
                · exact absurd (ht.trans heq.symm) (H.loopless e.1)
                · exact hmem
              · have ht' : H.t e.1 ≠ u := fun h => H.loopless e.1 (h.trans hh.symm)
                simp only [nbr, ht', ↓reduceIte]
                rcases Finset.mem_insert.mp h1'.1 with heq | hmem
                · exact absurd heq ht'
                · exact hmem⟩
          have hfinj : Function.Injective f := fun a b hab => by
            have haInc : a.1 ∈ E_inc := by
              obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp a.2
              have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
              rw [dif_neg hi', Finset.mem_insert, Finset.mem_singleton] at hei
              rcases hei with h | h <;> rw [h]; exact hp1_mem _; exact hp2_mem _
            have hbInc : b.1 ∈ E_inc := by
              obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp b.2
              have hi' : ¬ i.1 < E_old.card := (Finset.mem_filter.mp hi).2
              rw [dif_neg hi', Finset.mem_insert, Finset.mem_singleton] at hei
              rcases hei with h | h <;> rw [h]; exact hp1_mem _; exact hp2_mem _
            exact Subtype.ext (hnbr_inj a.1 haInc b.1 hbInc (congrArg Subtype.val hab))
          have hle := Fintype.card_le_of_injective f hfinj
          rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
        omega
      omega
    · have hX3 : 3 ≤ X0.card := by omega
      have hsp1 := hT.2.1 X0 hX3
      have hsp2 := hT.2.1 (insert u X0) (by rw [Finset.card_insert_of_notMem huX0]; omega)
      rw [Finset.card_insert_of_notMem huX0] at hsp2
      omega
  -- Lifting any β'-orientation o' of H' to a β-orientation of H!
  refine ⟨m', H', β', by omega, hβ'_sum,
    ⟨by omega, fun X hXne hXnu => Finset.card_pos.mp (by have := hcut2 X hXne hXnu; omega)⟩,
    hcut2, hσ', fun ⟨o', ho'⟩ => ?_⟩
  -- Define orientation o of H:
  -- on E_old: copy o' from eOld; on p1 k / p2 k: orient as a_k -> u -> b_k (if o' = true) else b_k -> u -> a_k; on Unp: o_unp!
  let o : Fin m → Bool := fun e =>
    if h1 : e ∈ E_old then o' ⟨(eOld ⟨e, h1⟩).1, by omega⟩
    else if h2 : e ∈ E_inc then
      let j := eInc.symm ⟨e, h2⟩
      if hj : j.1 < 2 * ℓ then
        let bdir : Bool := o' ⟨E_old.card + j.1 / 2, by omega⟩
        if j.1 % 2 = 0 then
          -- p1 edge: want +1 at u, -1 at a_k when bdir = true! (i.e. head=u => bdir, tail=u => !bdir)
          if H.h e = u then bdir else !bdir
        else
          -- p2 edge: want -1 at u, +1 at b_k when bdir = true! (i.e. head=u => !bdir, tail=u => bdir)
          if H.h e = u then !bdir else bdir
      else o_unp e
    else true
  -- Check that the contribution of each edge e to orientBdry H o w matches!
  let contrib (e : Fin m) (w : Fin n) : ℤ :=
    (if H.h e = w then (if o e then (1 : ℤ) else -1) else 0) -
    (if H.t e = w then (if o e then (1 : ℤ) else -1) else 0)
  have hpair_contrib : ∀ (k : Fin ℓ) (w : Fin n),
      contrib (p1 k) w + contrib (p2 k) w =
      (if nbr (p2 k) = w then (if o' ⟨E_old.card + k.1, by omega⟩ then (1 : ℤ) else -1) else 0) -
      (if nbr (p1 k) = w then (if o' ⟨E_old.card + k.1, by omega⟩ then (1 : ℤ) else -1) else 0) := by
    intro k w
    let bdir := o' ⟨E_old.card + k.1, by omega⟩
    have hp1_notOld : p1 k ∉ E_old := Finset.disjoint_right.mp hE_disj (hp1_mem k)
    have hp2_notOld : p2 k ∉ E_old := Finset.disjoint_right.mp hE_disj (hp2_mem k)
    have ho1 : o (p1 k) = if H.h (p1 k) = u then bdir else !bdir := by
      dsimp only [o]; rw [dif_neg hp1_notOld, dif_pos (hp1_mem k)]
      have hj : eInc.symm ⟨p1 k, hp1_mem k⟩ = ⟨2 * k.1, by have := k.isLt; omega⟩ := by
        apply eInc.injective; simp [p1]
      have haux : ∀ j : Fin (deg H u), j = ⟨2 * k.1, by have := k.isLt; omega⟩ →
          (if hj : j.1 < 2 * ℓ then
            let bdir0 : Bool := o' ⟨E_old.card + j.1 / 2, by omega⟩
            if j.1 % 2 = 0 then (if H.h (p1 k) = u then bdir0 else !bdir0)
            else (if H.h (p1 k) = u then !bdir0 else bdir0)
          else o_unp (p1 k)) = if H.h (p1 k) = u then bdir else !bdir := by
        rintro _ rfl
        have hklt := k.isLt
        rw [dif_pos (by omega : 2 * k.1 < 2 * ℓ), if_pos (by omega : (2 * k.1) % 2 = 0)]
        have hdiv : (⟨E_old.card + (2 * k.1) / 2, by omega⟩ : Fin m') = ⟨E_old.card + k.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [bdir, hdiv]
      exact haux _ hj
    have ho2 : o (p2 k) = if H.h (p2 k) = u then !bdir else bdir := by
      dsimp only [o]; rw [dif_neg hp2_notOld, dif_pos (hp2_mem k)]
      have hj : eInc.symm ⟨p2 k, hp2_mem k⟩ = ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ := by
        apply eInc.injective; simp [p2]
      have haux : ∀ j : Fin (deg H u), j = ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ →
          (if hj : j.1 < 2 * ℓ then
            let bdir0 : Bool := o' ⟨E_old.card + j.1 / 2, by omega⟩
            if j.1 % 2 = 0 then (if H.h (p2 k) = u then bdir0 else !bdir0)
            else (if H.h (p2 k) = u then !bdir0 else bdir0)
          else o_unp (p2 k)) = if H.h (p2 k) = u then !bdir else bdir := by
        rintro _ rfl
        have hklt := k.isLt
        rw [dif_pos (by omega : 2 * k.1 + 1 < 2 * ℓ), if_neg (by omega : (2 * k.1 + 1) % 2 ≠ 0)]
        have hdiv : (⟨E_old.card + (2 * k.1 + 1) / 2, by omega⟩ : Fin m') = ⟨E_old.card + k.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [bdir, hdiv]
      exact haux _ hj
    have hc1 : contrib (p1 k) w =
        (if u = w then (if bdir then (1 : ℤ) else -1) else 0) -
        (if nbr (p1 k) = w then (if bdir then (1 : ℤ) else -1) else 0) := by
      dsimp only [contrib, nbr]; rw [ho1]
      have hne := H.loopless (p1 k)
      rcases (Finset.mem_filter.mp (hp1_mem k)).2 with ht | hh
      · have hh' : H.h (p1 k) ≠ u := fun h => hne (ht.trans h.symm)
        simp only [ht, hh', ↓reduceIte]
        cases bdir <;> by_cases h1 : u = w <;> by_cases h2 : H.h (p1 k) = w <;> simp [h1, h2]
      · have ht' : H.t (p1 k) ≠ u := fun h => hne (h.trans hh.symm)
        simp only [hh, ht', ↓reduceIte]
    have hc2 : contrib (p2 k) w =
        (if nbr (p2 k) = w then (if bdir then (1 : ℤ) else -1) else 0) -
        (if u = w then (if bdir then (1 : ℤ) else -1) else 0) := by
      dsimp only [contrib, nbr]; rw [ho2]
      have hne := H.loopless (p2 k)
      rcases (Finset.mem_filter.mp (hp2_mem k)).2 with ht | hh
      · have hh' : H.h (p2 k) ≠ u := fun h => hne (ht.trans h.symm)
        simp only [ht, hh', ↓reduceIte]
      · have ht' : H.t (p2 k) ≠ u := fun h => hne (h.trans hh.symm)
        simp only [hh, ht', ↓reduceIte]
        cases bdir <;> by_cases h1 : u = w <;> by_cases h2 : H.t (p2 k) = w <;> simp [h1, h2]
    linarith
  have hsum_split : ∀ w : Fin n, orientBdry H o w =
      (∑ i : Fin E_old.card, contrib (eOld.symm i).1 w) +
      (∑ k : Fin ℓ, (contrib (p1 k) w + contrib (p2 k) w)) +
      bdry H f_unp w := by
    intro w
    change (∑ e : Fin m, contrib e w) = _
    rw [← hE_un, Finset.sum_union hE_disj]
    have h1 : (∑ e ∈ E_old, contrib e w) = ∑ i : Fin E_old.card, contrib (eOld.symm i).1 w := by
      rw [← Finset.sum_attach (s := E_old), ← Finset.univ_eq_attach]
      exact (Equiv.sum_comp eOld.symm (fun x : E_old => contrib x.1 w)).symm
    have h2 : (∑ e ∈ E_inc, contrib e w) =
        (∑ k : Fin ℓ, (contrib (p1 k) w + contrib (p2 k) w)) + bdry H f_unp w := by
      rw [← Finset.sum_attach (s := E_inc), ← Finset.univ_eq_attach, ← Equiv.sum_comp eInc (fun x : E_inc => contrib x.1 w)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (deg H u) => j.1 < 2 * ℓ)]
      congr 1
      · -- Sum over j < 2*ℓ splits into pairs (2k, 2k+1)!
        have heq_f : (∑ j ∈ Finset.univ.filter (fun j : Fin (deg H u) => j.1 < 2 * ℓ), contrib (eInc j).1 w) =
            ∑ k : Fin ℓ, (contrib (p1 k) w + contrib (p2 k) w) := by
          rw [Finset.sum_add_distrib]
          have hpar_split := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun j : Fin (deg H u) => j.1 < 2 * ℓ) (fun j : Fin (deg H u) => j.1 % 2 = 0)
            (fun j => contrib (eInc j).1 w)).symm
          rw [hpar_split]; congr 1
          · refine Finset.sum_bij (fun j hj => ⟨j.1 / 2, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hab => by
                have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
                have h3 := congrArg Fin.val hab; dsimp only at h3; exact Fin.ext (by omega))
              (fun k _ => ⟨⟨2 * k.1, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj => by
                have h1 := (Finset.mem_filter.mp hj).2; have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                have hlt := j.isLt
                have : (⟨2 * (j.1 / 2), by omega⟩ : Fin (deg H u)) = j := Fin.ext (by dsimp only; omega)
                dsimp only [p1]; rw [this])
          · refine Finset.sum_bij (fun j hj => ⟨j.1 / 2, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hab => by
                have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
                have h3 := congrArg Fin.val hab; dsimp only at h3; exact Fin.ext (by omega))
              (fun k _ => ⟨⟨2 * k.1 + 1, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj => by
                have h1 := (Finset.mem_filter.mp hj).2; have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                have hlt := j.isLt
                have : (⟨2 * (j.1 / 2) + 1, by omega⟩ : Fin (deg H u)) = j := Fin.ext (by dsimp only; omega)
                dsimp only [p2]; rw [this])
        exact heq_f
      · -- Sum over ¬(j < 2*ℓ) equals bdry H f_unp w!
        have hflt : Finset.univ.filter (fun j : Fin (deg H u) => ¬ j.1 < 2 * ℓ) =
            Finset.univ.filter (fun j : Fin (deg H u) => 2 * ℓ ≤ j.1) := by ext j; simp [not_lt]
        rw [hflt]
        unfold bdry
        rw [← Finset.sum_subset (Finset.subset_univ Unp)]
        · rw [Finset.sum_image (fun a _ b _ h => eInc.injective (Subtype.ext h))]
          apply Finset.sum_congr rfl; intro j hj
          have hjge : 2 * ℓ ≤ j.1 := (Finset.mem_filter.mp hj).2
          have heUnp : (eInc j).1 ∈ Unp := Finset.mem_image_of_mem _ hj
          have heNotOld : (eInc j).1 ∉ E_old := Finset.disjoint_right.mp hE_disj (eInc j).2
          have ho_eq : o (eInc j).1 = o_unp (eInc j).1 := by
            dsimp only [o]; rw [dif_neg heNotOld, dif_pos (eInc j).2]
            have hj0 : eInc.symm ⟨(eInc j).1, (eInc j).2⟩ = j := by apply eInc.injective; simp
            have haux : ∀ j1 : Fin (deg H u), j1 = j →
                (if hj1 : j1.1 < 2 * ℓ then
                  let bdir0 : Bool := o' ⟨E_old.card + j1.1 / 2, by omega⟩
                  if j1.1 % 2 = 0 then (if H.h (eInc j).1 = u then bdir0 else !bdir0)
                  else (if H.h (eInc j).1 = u then !bdir0 else bdir0)
                else o_unp (eInc j).1) = o_unp (eInc j).1 := by
              rintro _ rfl; rw [dif_neg (by omega)]
            exact haux _ hj0
          simp [contrib, f_unp, heUnp, ho_eq]
        · intro e _ he; simp [f_unp, he]
    rw [h1, h2]; ring
  refine ⟨o, fun w => ?_⟩
  by_cases hwu : w = u
  · rw [hwu, hsum_split u]
    have h1 : (∑ i : Fin E_old.card, contrib (eOld.symm i).1 u) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hm := (Finset.mem_filter.mp (eOld.symm i).2).2
      have h1' : H.t (eOld.symm i).1 ≠ u := (Finset.mem_erase.mp hm.1).1
      have h2' : H.h (eOld.symm i).1 ≠ u := (Finset.mem_erase.mp hm.2).1
      simp [contrib, h1', h2']
    have h2 : (∑ k : Fin ℓ, (contrib (p1 k) u + contrib (p2 k) u)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [hpair_contrib k u]
      have h1' : nbr (p1 k) ≠ u := (Finset.mem_erase.mp (hnbr_mem (p1 k) (hp1_mem k))).1
      have h2' : nbr (p2 k) ≠ u := (Finset.mem_erase.mp (hnbr_mem (p2 k) (hp2_mem k))).1
      simp [h1', h2']
    rw [h1, h2, zero_add, zero_add]
    rw [← ho_unp]; congr 1
    unfold bdry; rw [← Finset.sum_subset (Finset.subset_univ Unp)]
    · apply Finset.sum_congr rfl; intro e he; simp [f_unp, sgnU, he]
    · intro e _ he; simp [f_unp, he]
  · have hwV' : w ∈ V' := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
    let x : Fin (n - 1) := eV ⟨w, hwV'⟩
    have hx_eq : (eV.symm x).1 = w := by simp [x]
    have horient_eq : (∑ i : Fin E_old.card, contrib (eOld.symm i).1 w) +
        (∑ k : Fin ℓ, (contrib (p1 k) w + contrib (p2 k) w)) = orientBdry H' o' x := by
      unfold orientBdry bdry
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m' => i.1 < E_old.card)]
      congr 1
      · refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by
            dsimp only [contrib]
            have hHh : H'.h ⟨i.1, by omega⟩ = eV ⟨H.h (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.2⟩ := by
              dsimp only [H']; rw [dif_pos i.isLt]
            have hHt : H'.t ⟨i.1, by omega⟩ = eV ⟨H.t (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.1⟩ := by
              dsimp only [H']; rw [dif_pos i.isLt]
            rw [hHh, hHt]
            have ho_eq : o (eOld.symm i).1 = o' ⟨i.1, by omega⟩ := by
              dsimp only [o]; rw [dif_pos (eOld.symm i).2]; simp
            have h1 : (eV ⟨H.h (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.2⟩ = x) ↔
                (H.h (eOld.symm i).1 = w) := by
              dsimp only [x]; rw [eV.injective.eq_iff, Subtype.ext_iff]
            have h2 : (eV ⟨H.t (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.1⟩ = x) ↔
                (H.t (eOld.symm i).1 = w) := by
              dsimp only [x]; rw [eV.injective.eq_iff, Subtype.ext_iff]
            simp [ho_eq, h1, h2])
      · refine Finset.sum_bij (fun k _ => ⟨E_old.card + k.1, by omega⟩)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          (fun j hj => ⟨⟨j.1 - E_old.card, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
          (fun k _ => by
            rw [hpair_contrib k w]
            have hnot : ¬ E_old.card + k.1 < E_old.card := by omega
            have hHh : H'.h ⟨E_old.card + k.1, by omega⟩ = eV ⟨nbr (p2 k), hnbr_mem (p2 k) (hp2_mem k)⟩ := by
              dsimp only [H']; rw [dif_neg hnot]
              have hk : (⟨E_old.card + k.1 - E_old.card, by have := k.isLt; omega⟩ : Fin ℓ) = k := Fin.ext (by dsimp only; omega)
              simp only [hk]
            have hHt : H'.t ⟨E_old.card + k.1, by omega⟩ = eV ⟨nbr (p1 k), hnbr_mem (p1 k) (hp1_mem k)⟩ := by
              dsimp only [H']; rw [dif_neg hnot]
              have hk : (⟨E_old.card + k.1 - E_old.card, by have := k.isLt; omega⟩ : Fin ℓ) = k := Fin.ext (by dsimp only; omega)
              simp only [hk]
            rw [hHh, hHt]
            have h1 : (eV ⟨nbr (p2 k), hnbr_mem (p2 k) (hp2_mem k)⟩ = x) ↔ (nbr (p2 k) = w) := by
              dsimp only [x]; rw [eV.injective.eq_iff, Subtype.ext_iff]
            have h2 : (eV ⟨nbr (p1 k), hnbr_mem (p1 k) (hp1_mem k)⟩ = x) ↔ (nbr (p1 k) = w) := by
              dsimp only [x]; rw [eV.injective.eq_iff, Subtype.ext_iff]
            simp [h1, h2])
    rw [hsum_split w, horient_eq, Int.cast_add, ho' x]
    dsimp only [β']; rw [hx_eq]; ring

-- ### Part 4C: Base Case n = 5, Theorem 25 ((3,6)-Tight -> Z3-Connected), and Final Solution

private lemma base_case_five_tight {m : ℕ} (G : MGraph 5 m) (hT : IsTight36 G) :
    Z3Connected G := by
  have hm9 : m = 9 := by have := hT.2.2; omega
  -- Every vertex has deg <= 4 and ∑ deg = 18, so some vertex a has deg a <= 3!
  have hdeg_le4 : ∀ v : Fin 5, deg G v ≤ 4 := fun v => by
    let incV := Finset.univ.filter fun e : Fin m => G.t e = v ∨ G.h e = v
    let nbr : {e : Fin m // e ∈ incV} → {w : Fin 5 // w ∈ Finset.univ.erase v} := fun e =>
      ⟨if G.t e.1 = v then G.h e.1 else G.t e.1, Finset.mem_erase.mpr ⟨by
        have hne := G.loopless e.1
        rcases (Finset.mem_filter.mp e.2).2 with ht | hh
        · simp [ht]; exact fun h => hne (ht.trans h.symm)
        · have ht' : G.t e.1 ≠ v := fun h => hne (h.trans hh.symm)
          simp [ht'], Finset.mem_univ _⟩⟩
    have hinj : Function.Injective nbr := fun a b hab => by
      apply Subtype.ext; apply hT.1
      have hv := congrArg Subtype.val hab; dsimp only [nbr] at hv ⊢
      rcases (Finset.mem_filter.mp a.2).2 with hta | hha <;> rcases (Finset.mem_filter.mp b.2).2 with htb | hhb
      · simp only [hta, htb, ↓reduceIte] at hv; rw [hta, htb, hv]
      · have htb' : G.t b.1 ≠ v := fun h => G.loopless b.1 (h.trans hhb.symm)
        simp only [hta, htb', ↓reduceIte] at hv; rw [hta, hhb, hv, Sym2.eq_swap]
      · have hta' : G.t a.1 ≠ v := fun h => G.loopless a.1 (h.trans hha.symm)
        simp only [hta', htb, ↓reduceIte] at hv; rw [hha, htb, hv, Sym2.eq_swap]
      · have hta' : G.t a.1 ≠ v := fun h => G.loopless a.1 (h.trans hha.symm)
        have htb' : G.t b.1 ≠ v := fun h => G.loopless b.1 (h.trans hhb.symm)
        simp only [hta', htb', ↓reduceIte] at hv; rw [hha, hhb, hv]
    have hle := Fintype.card_le_of_injective nbr hinj
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- Find a non-adjacent pair {a, b} (exists since m = 9 < 10 = (univ.powersetCard 2).card)!
  let edgePairs : Finset (Finset (Fin 5)) := Finset.univ.image fun e : Fin m => ({G.t e, G.h e} : Finset (Fin 5))
  have hep_sub : edgePairs ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 2 := fun s hs => by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (G.loopless e)⟩
  have hep_card : edgePairs.card = 9 := by
    rw [Finset.card_image_of_injective _ (fun e1 e2 heq => by
      apply hT.1; dsimp only
      have ha1 : G.t e1 ∈ ({G.t e2, G.h e2} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self _ _
      have ha2 : G.h e1 ∈ ({G.t e2, G.h e2} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp ha1 with h1 | h1
      · rcases Finset.mem_insert.mp ha2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (G.loopless e1)
        · rw [h1, Finset.mem_singleton.mp h2]
      · rw [Finset.mem_singleton.mp h1]
        rcases Finset.mem_insert.mp ha2 with h2 | h2
        · rw [h2, Sym2.eq_swap]
        · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) (G.loopless e1))]
    simp [hm9]
  have hdiff_ne : (((Finset.univ : Finset (Fin 5)).powersetCard 2) \ edgePairs).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hep_sub, Finset.card_powersetCard]
    simp [hep_card, Nat.choose]
  obtain ⟨miss, hmiss⟩ := hdiff_ne
  have hmiss_p2 := (Finset.mem_sdiff.mp hmiss).1
  have hmiss_not : miss ∉ edgePairs := (Finset.mem_sdiff.mp hmiss).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hmiss_p2).2
  -- Every OTHER pair {x, y} ≠ {a, b} (x ≠ y) IS in edgePairs!
  have hall_other : ∀ x y : Fin 5, x ≠ y → ({x, y} : Finset (Fin 5)) ≠ {a, b} →
      ∃ e : Fin m, ({G.t e, G.h e} : Finset (Fin 5)) = {x, y} := by
    intro x y hxy hne
    have hmem_p2 : ({x, y} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
    have hmiss_eq : ((Finset.univ : Finset (Fin 5)).powersetCard 2) \ edgePairs = {{a, b}} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hmiss, fun s hs => ?_⟩
      have hcard1 : (((Finset.univ : Finset (Fin 5)).powersetCard 2) \ edgePairs).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hep_sub, Finset.card_powersetCard]
        simp [hep_card, Nat.choose]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz, Finset.mem_singleton] at hmiss hs
      exact hs.trans hmiss.symm
    have hmem : ({x, y} : Finset (Fin 5)) ∈ edgePairs := by
      by_contra hnot
      have : ({x, y} : Finset (Fin 5)) ∈ {{a, b}} := hmiss_eq ▸ Finset.mem_sdiff.mpr ⟨hmem_p2, hnot⟩
      exact hne (Finset.mem_singleton.mp this)
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
    exact ⟨e, he⟩
  -- Label remaining 3 vertices R = (univ.erase a).erase b as r1, r3, hub!
  let R : Finset (Fin 5) := (Finset.univ.erase a).erase b
  have hRcard : R.card = 3 := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
  let eR : R ≃ Fin 3 := R.equivFinOfCardEq hRcard
  let v0 : Fin 5 := a
  let v1 : Fin 5 := (eR.symm 0).1
  let v2 : Fin 5 := b
  let v3 : Fin 5 := (eR.symm 1).1
  let hub : Fin 5 := (eR.symm 2).1
  -- All 5 vertices are pairwise distinct!
  have hv_memR : ∀ i : Fin 3, (eR.symm i).1 ≠ a ∧ (eR.symm i).1 ≠ b := fun i =>
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (eR.symm i).2).2).1, (Finset.mem_erase.mp (eR.symm i).2).1⟩
  have hR_inj : ∀ i j : Fin 3, i ≠ j → (eR.symm i).1 ≠ (eR.symm j).1 := fun i j hne h =>
    hne (eR.symm.injective (Subtype.ext h))
  have hne_pair : ∀ x y : Fin 5, (x ∉ ({a, b} : Finset (Fin 5)) ∨ y ∉ ({a, b} : Finset (Fin 5))) →
      ({x, y} : Finset (Fin 5)) ≠ {a, b} := fun x y h heq => by
    rcases h with hx | hy
    · exact hx (heq ▸ Finset.mem_insert_self x {y})
    · exact hy (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hv1_not : v1 ∉ ({a, b} : Finset (Fin 5)) := by simp [v1, (hv_memR 0).1, (hv_memR 0).2]
  have hv3_not : v3 ∉ ({a, b} : Finset (Fin 5)) := by simp [v3, (hv_memR 1).1, (hv_memR 1).2]
  have hhub_not : hub ∉ ({a, b} : Finset (Fin 5)) := by simp [hub, (hv_memR 2).1, (hv_memR 2).2]
  -- Extract the 8 wheel edges (4 rim + 4 spokes)!
  obtain ⟨er0, her0⟩ := hall_other v0 v1 (hv_memR 0).1.symm (hne_pair _ _ (Or.inr hv1_not))
  obtain ⟨er1, her1⟩ := hall_other v1 v2 (hv_memR 0).2 (hne_pair _ _ (Or.inl hv1_not))
  obtain ⟨er2, her2⟩ := hall_other v2 v3 (hv_memR 1).2.symm (hne_pair _ _ (Or.inr hv3_not))
  obtain ⟨er3, her3⟩ := hall_other v3 v0 (hv_memR 1).1 (hne_pair _ _ (Or.inl hv3_not))
  obtain ⟨es0, hes0⟩ := hall_other hub v0 (hv_memR 2).1 (hne_pair _ _ (Or.inl hhub_not))
  obtain ⟨es1, hes1⟩ := hall_other hub v1 (hR_inj 2 0 (by decide)) (hne_pair _ _ (Or.inl hhub_not))
  obtain ⟨es2, hes2⟩ := hall_other hub v2 (hv_memR 2).2 (hne_pair _ _ (Or.inl hhub_not))
  obtain ⟨es3, hes3⟩ := hall_other hub v3 (hR_inj 2 1 (by decide)) (hne_pair _ _ (Or.inl hhub_not))
  -- Helper: orient an edge e with endpoints {x, y} to contribute +sgn at y and -sgn at x!
  let setDir (e : Fin m) (tgt : Fin 5) (b : Bool) : Bool := if G.h e = tgt then b else !b
  have hdir_val : ∀ (e : Fin m) (x y : Fin 5), x ≠ y → ({G.t e, G.h e} : Finset (Fin 5)) = {x, y} →
      ∀ (b : Bool) (w : Fin 5),
      (((if G.h e = w then (if setDir e y b then (1 : ℤ) else -1) else 0) -
        (if G.t e = w then (if setDir e y b then (1 : ℤ) else -1) else 0) : ℤ) : ZMod 3) =
      (if y = w then (if b then (1 : ZMod 3) else -1) else 0) -
      (if x = w then (if b then (1 : ZMod 3) else -1) else 0) := by
    intro e x y hxy heq b w
    have ht_in : G.t e ∈ ({x, y} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self _ _
    have hh_in : G.h e ∈ ({x, y} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcases : (G.t e = x ∧ G.h e = y) ∨ (G.t e = y ∧ G.h e = x) := by
      rcases Finset.mem_insert.mp ht_in with h1 | h1
      · rcases Finset.mem_insert.mp hh_in with h2 | h2
        · exact absurd (h1.trans h2.symm) (G.loopless e)
        · left; exact ⟨h1, Finset.mem_singleton.mp h2⟩
      · rcases Finset.mem_insert.mp hh_in with h2 | h2
        · right; exact ⟨Finset.mem_singleton.mp h1, h2⟩
        · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) (G.loopless e)
    dsimp only [setDir]
    rcases hcases with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp only [ht, hh, ↓reduceIte]; cases b <;> by_cases hxw : x = w <;> by_cases hyw : y = w <;> simp [hxw, hyw]
    · simp only [ht, hh, hxy, ↓reduceIte]; cases b <;> by_cases hxw : x = w <;> by_cases hyw : y = w <;> simp [hxw, hyw]
  -- Now given any balanced β : Fin 5 → ZMod 3:
  intro β hβ
  let W8 : Finset (Fin m) := {er0, er1, er2, er3, es0, es1, es2, es3}
  let frest : Fin m → ℤ := fun e => if e ∈ W8 then 0 else 1
  let β' : Fin 5 → ZMod 3 := fun w => β w - (bdry G frest w : ZMod 3)
  have hβ'_sum : (∑ w : Fin 5, β' w) = 0 := by
    dsimp only [β']; rw [Finset.sum_sub_distrib, hβ, zero_sub, neg_eq_zero, ← Int.cast_sum, sum_bdry_univ, Int.cast_zero]
  obtain ⟨x0, x1, x2, x3, hx0, hx1, hx2, hx3⟩ := wheel4_zmod3_rim (β' v0) (β' v1) (β' v2) (β' v3)
  obtain ⟨s0, hs0⟩ := zmod3_ne_zero_eq_pm _ hx0
  obtain ⟨s1, hs1⟩ := zmod3_ne_zero_eq_pm _ hx1
  obtain ⟨s2, hs2⟩ := zmod3_ne_zero_eq_pm _ hx2
  obtain ⟨s3, hs3⟩ := zmod3_ne_zero_eq_pm _ hx3
  -- The 8 wheel edges are pairwise distinct (their endpoint pairs are pairwise distinct)!
  have hpair_ne : ∀ {e1 e2 : Fin m} {p1 q1 p2 q2 : Fin 5},
      ({G.t e1, G.h e1} : Finset (Fin 5)) = {p1, q1} →
      ({G.t e2, G.h e2} : Finset (Fin 5)) = {p2, q2} →
      ({p1, q1} : Finset (Fin 5)) ≠ {p2, q2} → e1 ≠ e2 := fun h1 h2 hne heq => hne (h1.symm.trans (heq ▸ h2))
  have h5_all : ∀ w : Fin 5, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = hub := fun w => by
    by_cases h0 : w = a
    · left; exact h0
    · by_cases h2 : w = b
      · right; right; left; exact h2
      · have hwR : w ∈ R := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ w⟩⟩
        have hval := (eR ⟨w, hwR⟩)
        have hcases : eR ⟨w, hwR⟩ = 0 ∨ eR ⟨w, hwR⟩ = 1 ∨ eR ⟨w, hwR⟩ = 2 := by
          generalize hi : eR ⟨w, hwR⟩ = i; fin_cases i <;> simp
        rcases hcases with h | h | h
        · right; left; dsimp only [v1]; rw [← h, Equiv.symm_apply_apply]
        · right; right; right; left; dsimp only [v3]; rw [← h, Equiv.symm_apply_apply]
        · right; right; right; right; dsimp only [hub]; rw [← h, Equiv.symm_apply_apply]
  have hnd :
      (er0 ≠ er1 ∧ er0 ≠ er2 ∧ er0 ≠ er3 ∧ er0 ≠ es0 ∧ er0 ≠ es1 ∧ er0 ≠ es2 ∧ er0 ≠ es3) ∧
      (er1 ≠ er2 ∧ er1 ≠ er3 ∧ er1 ≠ es0 ∧ er1 ≠ es1 ∧ er1 ≠ es2 ∧ er1 ≠ es3) ∧
      (er2 ≠ er3 ∧ er2 ≠ es0 ∧ er2 ≠ es1 ∧ er2 ≠ es2 ∧ er2 ≠ es3) ∧
      (er3 ≠ es0 ∧ er3 ≠ es1 ∧ er3 ≠ es2 ∧ er3 ≠ es3) ∧
      (es0 ≠ es1 ∧ es0 ≠ es2 ∧ es0 ≠ es3) ∧
      (es1 ≠ es2 ∧ es1 ≠ es3) ∧
      (es2 ≠ es3) := by
    have hneq_set : ∀ {x1 y1 x2 y2 : Fin 5},
        (x1 ≠ x2 ∧ x1 ≠ y2) ∨ (y1 ≠ x2 ∧ y1 ≠ y2) → ({x1, y1} : Finset (Fin 5)) ≠ {x2, y2} := by
      intro x1 y1 x2 y2 h heq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : x1 ∈ ({x2, y2} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_self x1 {y1}
        simp [h1, h2] at this
      · have : y1 ∈ ({x2, y2} : Finset (Fin 5)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y1)
        simp [h1, h2] at this
    have d01 : v0 ≠ v1 := (hv_memR 0).1.symm
    have d02 : v0 ≠ v2 := hab
    have d03 : v0 ≠ v3 := (hv_memR 1).1.symm
    have d0h : v0 ≠ hub := (hv_memR 2).1.symm
    have d12 : v1 ≠ v2 := (hv_memR 0).2
    have d13 : v1 ≠ v3 := hR_inj 0 1 (by decide)
    have d1h : v1 ≠ hub := hR_inj 0 2 (by decide)
    have d23 : v2 ≠ v3 := (hv_memR 1).2.symm
    have d2h : v2 ≠ hub := (hv_memR 2).2.symm
    have d3h : v3 ≠ hub := hR_inj 1 2 (by decide)
    exact ⟨⟨hpair_ne her0 her1 (hneq_set (Or.inl ⟨d01, d02⟩)),
             hpair_ne her0 her2 (hneq_set (Or.inl ⟨d02, d03⟩)),
             hpair_ne her0 her3 (hneq_set (Or.inr ⟨d13, d01.symm⟩)),
             hpair_ne her0 hes0 (hneq_set (Or.inr ⟨d1h, d01.symm⟩)),
             hpair_ne her0 hes1 (hneq_set (Or.inl ⟨d0h, d01⟩)),
             hpair_ne her0 hes2 (hneq_set (Or.inl ⟨d0h, d02⟩)),
             hpair_ne her0 hes3 (hneq_set (Or.inl ⟨d0h, d03⟩))⟩,
            ⟨hpair_ne her1 her2 (hneq_set (Or.inl ⟨d12, d13⟩)),
             hpair_ne her1 her3 (hneq_set (Or.inl ⟨d13, d01.symm⟩)),
             hpair_ne her1 hes0 (hneq_set (Or.inl ⟨d1h, d01.symm⟩)),
             hpair_ne her1 hes1 (hneq_set (Or.inr ⟨d2h, d12.symm⟩)),
             hpair_ne her1 hes2 (hneq_set (Or.inl ⟨d1h, d12⟩)),
             hpair_ne her1 hes3 (hneq_set (Or.inl ⟨d1h, d13⟩))⟩,
            ⟨hpair_ne her2 her3 (hneq_set (Or.inl ⟨d23, d02.symm⟩)),
             hpair_ne her2 hes0 (hneq_set (Or.inl ⟨d2h, d02.symm⟩)),
             hpair_ne her2 hes1 (hneq_set (Or.inl ⟨d2h, d12.symm⟩)),
             hpair_ne her2 hes2 (hneq_set (Or.inr ⟨d3h, d23.symm⟩)),
             hpair_ne her2 hes3 (hneq_set (Or.inl ⟨d2h, d23⟩))⟩,
            ⟨hpair_ne her3 hes0 (hneq_set (Or.inl ⟨d3h, d03.symm⟩)),
             hpair_ne her3 hes1 (hneq_set (Or.inl ⟨d3h, d13.symm⟩)),
             hpair_ne her3 hes2 (hneq_set (Or.inl ⟨d3h, d23.symm⟩)),
             hpair_ne her3 hes3 (hneq_set (Or.inr ⟨d0h, d03⟩))⟩,
            ⟨hpair_ne hes0 hes1 (hneq_set (Or.inr ⟨d0h, d01⟩)),
             hpair_ne hes0 hes2 (hneq_set (Or.inr ⟨d0h, d02⟩)),
             hpair_ne hes0 hes3 (hneq_set (Or.inr ⟨d0h, d03⟩))⟩,
            ⟨hpair_ne hes1 hes2 (hneq_set (Or.inr ⟨d1h, d12⟩)),
             hpair_ne hes1 hes3 (hneq_set (Or.inr ⟨d1h, d13⟩))⟩,
            hpair_ne hes2 hes3 (hneq_set (Or.inr ⟨d2h, d23⟩))⟩
  let o : Fin m → Bool := fun e =>
    if e = er0 then setDir er0 v0 x0
    else if e = er1 then setDir er1 v1 x1
    else if e = er2 then setDir er2 v2 x2
    else if e = er3 then setDir er3 v3 x3
    else if e = es0 then setDir es0 v0 s0
    else if e = es1 then setDir es1 v1 s1
    else if e = es2 then setDir es2 v2 s2
    else if e = es3 then setDir es3 v3 s3
    else true
  -- Evaluate orientBdry G o w (mod 3) at each of the 5 vertices!
  have horient_mod : ∀ w : Fin 5, (orientBdry G o w : ZMod 3) =
      (bdry G frest w : ZMod 3) +
      ((if v0 = w then (if x0 then (1 : ZMod 3) else -1) else 0) - (if v1 = w then (if x0 then 1 else -1) else 0)) +
      ((if v1 = w then (if x1 then (1 : ZMod 3) else -1) else 0) - (if v2 = w then (if x1 then 1 else -1) else 0)) +
      ((if v2 = w then (if x2 then (1 : ZMod 3) else -1) else 0) - (if v3 = w then (if x2 then 1 else -1) else 0)) +
      ((if v3 = w then (if x3 then (1 : ZMod 3) else -1) else 0) - (if v0 = w then (if x3 then 1 else -1) else 0)) +
      ((if v0 = w then (if s0 then (1 : ZMod 3) else -1) else 0) - (if hub = w then (if s0 then 1 else -1) else 0)) +
      ((if v1 = w then (if s1 then (1 : ZMod 3) else -1) else 0) - (if hub = w then (if s1 then 1 else -1) else 0)) +
      ((if v2 = w then (if s2 then (1 : ZMod 3) else -1) else 0) - (if hub = w then (if s2 then 1 else -1) else 0)) +
      ((if v3 = w then (if s3 then (1 : ZMod 3) else -1) else 0) - (if hub = w then (if s3 then 1 else -1) else 0)) := by
    intro w
    let c (e : Fin m) : ℤ :=
      (if G.h e = w then (if o e then (1 : ℤ) else -1) else 0) -
      (if G.t e = w then (if o e then (1 : ℤ) else -1) else 0)
    have hcompl : (∑ e ∈ W8ᶜ, c e) = bdry G frest w := by
      unfold bdry; rw [← Finset.sum_subset (Finset.subset_univ W8ᶜ)]
      · apply Finset.sum_congr rfl; intro e he
        have hn : e ∉ W8 := Finset.mem_compl.mp he
        have hne : e ≠ er0 ∧ e ≠ er1 ∧ e ≠ er2 ∧ e ≠ er3 ∧ e ≠ es0 ∧ e ≠ es1 ∧ e ≠ es2 ∧ e ≠ es3 := by
          simp only [W8, Finset.mem_insert, Finset.mem_singleton, not_or] at hn; exact hn
        have ho_e : o e = true := by
          dsimp only [o]
          rw [if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2.1, if_neg hne.2.2.2.1,
              if_neg hne.2.2.2.2.1, if_neg hne.2.2.2.2.2.1, if_neg hne.2.2.2.2.2.2.1, if_neg hne.2.2.2.2.2.2.2]
        dsimp only [c, frest]; rw [if_neg hn, ho_e]; simp
      · intro e _ he; have hmem : e ∈ W8 := by by_contra h; exact he (Finset.mem_compl.mpr h)
        dsimp only [frest]; rw [if_pos hmem]; simp
    have hsplit : orientBdry G o w = bdry G frest w + ∑ e ∈ W8, c e := by
      change (∑ e : Fin m, c e) = _
      rw [← Finset.sum_add_sum_compl W8 c, hcompl, add_comm]
    have hW8_sum : ∑ e ∈ W8, c e = c er0 + (c er1 + (c er2 + (c er3 + (c es0 + (c es1 + (c es2 + c es3)))))) := by
      dsimp only [W8]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.2.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.2.2.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.2.2.2.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.2.2.2.2.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnd.2.2.2.2.2.1)]
      rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hnd.2.2.2.2.2.2)]
      rw [Finset.sum_singleton]
    rw [hsplit, hW8_sum]
    simp only [Int.cast_add]
    have ho_r0 : o er0 = setDir er0 v0 x0 := by dsimp only [o]; rw [if_pos rfl]
    have ho_r1 : o er1 = setDir er1 v1 x1 := by dsimp only [o]; rw [if_neg hnd.1.1.symm, if_pos rfl]
    have ho_r2 : o er2 = setDir er2 v2 x2 := by dsimp only [o]; rw [if_neg hnd.1.2.1.symm, if_neg hnd.2.1.1.symm, if_pos rfl]
    have ho_r3 : o er3 = setDir er3 v3 x3 := by
      dsimp only [o]; rw [if_neg hnd.1.2.2.1.symm, if_neg hnd.2.1.2.1.symm, if_neg hnd.2.2.1.1.symm, if_pos rfl]
    have ho_s0 : o es0 = setDir es0 v0 s0 := by
      dsimp only [o]; rw [if_neg hnd.1.2.2.2.1.symm, if_neg hnd.2.1.2.2.1.symm, if_neg hnd.2.2.1.2.1.symm, if_neg hnd.2.2.2.1.1.symm, if_pos rfl]
    have ho_s1 : o es1 = setDir es1 v1 s1 := by
      dsimp only [o]; rw [if_neg hnd.1.2.2.2.2.1.symm, if_neg hnd.2.1.2.2.2.1.symm, if_neg hnd.2.2.1.2.2.1.symm, if_neg hnd.2.2.2.1.2.1.symm, if_neg hnd.2.2.2.2.1.1.symm, if_pos rfl]
    have ho_s2 : o es2 = setDir es2 v2 s2 := by
      dsimp only [o]; rw [if_neg hnd.1.2.2.2.2.2.1.symm, if_neg hnd.2.1.2.2.2.2.1.symm, if_neg hnd.2.2.1.2.2.2.1.symm, if_neg hnd.2.2.2.1.2.2.1.symm, if_neg hnd.2.2.2.2.1.2.1.symm, if_neg hnd.2.2.2.2.2.1.1.symm, if_pos rfl]
    have ho_s3 : o es3 = setDir es3 v3 s3 := by
      dsimp only [o]; rw [if_neg hnd.1.2.2.2.2.2.2.symm, if_neg hnd.2.1.2.2.2.2.2.symm, if_neg hnd.2.2.1.2.2.2.2.symm, if_neg hnd.2.2.2.1.2.2.2.symm, if_neg hnd.2.2.2.2.1.2.2.symm, if_neg hnd.2.2.2.2.2.1.2.symm, if_neg hnd.2.2.2.2.2.2.symm, if_pos rfl]
    have hcr0 := hdir_val er0 v1 v0 (hv_memR 0).1 (by rw [her0, Finset.pair_comm]) x0 w
    have hcr1 := hdir_val er1 v2 v1 (hv_memR 0).2.symm (by rw [her1, Finset.pair_comm]) x1 w
    have hcr2 := hdir_val er2 v3 v2 (hv_memR 1).2 (by rw [her2, Finset.pair_comm]) x2 w
    have hcr3 := hdir_val er3 v0 v3 (hv_memR 1).1.symm (by rw [her3, Finset.pair_comm]) x3 w
    have hcs0 := hdir_val es0 hub v0 (hv_memR 2).1 hes0 s0 w
    have hcs1 := hdir_val es1 hub v1 (hR_inj 2 0 (by decide)) hes1 s1 w
    have hcs2 := hdir_val es2 hub v2 (hv_memR 2).2 hes2 s2 w
    have hcs3 := hdir_val es3 hub v3 (hR_inj 2 1 (by decide)) hes3 s3 w
    dsimp only [c]; rw [ho_r0, ho_r1, ho_r2, ho_r3, ho_s0, ho_s1, ho_s2, ho_s3]
    rw [hcr0, hcr1, hcr2, hcr3, hcs0, hcs1, hcs2, hcs3]
    ring
  refine ⟨o, fun w => ?_⟩
  have hrim : ∀ i ∈ ({v0, v1, v2, v3} : Finset (Fin 5)), (orientBdry G o i : ZMod 3) = β i := by
    intro i hi
    have d01 : v0 ≠ v1 := (hv_memR 0).1.symm
    have d02 : v0 ≠ v2 := hab
    have d03 : v0 ≠ v3 := (hv_memR 1).1.symm
    have d0h : v0 ≠ hub := (hv_memR 2).1.symm
    have d12 : v1 ≠ v2 := (hv_memR 0).2
    have d13 : v1 ≠ v3 := hR_inj 0 1 (by decide)
    have d1h : v1 ≠ hub := hR_inj 0 2 (by decide)
    have d23 : v2 ≠ v3 := (hv_memR 1).2.symm
    have d2h : v2 ≠ hub := (hv_memR 2).2.symm
    have d3h : v3 ≠ hub := hR_inj 1 2 (by decide)
    rw [horient_mod i]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h
    · rw [h]; simp only [↓reduceIte, d01.symm, d02.symm, d03.symm, d0h.symm, hs0]; dsimp only [β']; ring
    · rw [h]; simp only [↓reduceIte, d01, d12.symm, d13.symm, d1h.symm, hs1]; dsimp only [β']; ring
    · rw [h]; simp only [↓reduceIte, d02, d12, d23.symm, d2h.symm, hs2]; dsimp only [β']; ring
    · rw [h]; simp only [↓reduceIte, d03, d13, d23, d3h.symm, hs3]; dsimp only [β']; ring
  rcases h5_all w with h | h | h | h | h
  · rw [h]; exact hrim v0 (by simp)
  · rw [h]; exact hrim v1 (by simp)
  · rw [h]; exact hrim v2 (by simp)
  · rw [h]; exact hrim v3 (by simp)
  · -- Hub follows from sum = 0!
    rw [h]
    have hsumO : (∑ x : Fin 5, (orientBdry G o x : ZMod 3)) = 0 := by
      rw [← Int.cast_sum]; unfold orientBdry; rw [sum_bdry_univ, Int.cast_zero]
    have hsub : ∀ x ∈ (Finset.univ : Finset (Fin 5)).erase hub, (orientBdry G o x : ZMod 3) = β x := by
      intro x hx
      have hxh : x ≠ hub := (Finset.mem_erase.mp hx).1
      rcases h5_all x with hx' | hx' | hx' | hx' | hx'
      · rw [hx']; exact hrim v0 (by simp)
      · rw [hx']; exact hrim v1 (by simp)
      · rw [hx']; exact hrim v2 (by simp)
      · rw [hx']; exact hrim v3 (by simp)
      · exact absurd hx' hxh
    have ha1 := Finset.add_sum_erase Finset.univ (fun x => (orientBdry G o x : ZMod 3)) (Finset.mem_univ hub)
    have ha2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ hub)
    rw [Finset.sum_congr rfl hsub] at ha1
    linear_combination ha1 - ha2 + hsumO - hβ

private lemma theorem25_tight_z3Connected :
    ∀ n : ℕ, 5 ≤ n → ∀ (m : ℕ) (H : MGraph n m), IsTight36 H → Z3Connected H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn m H hT
    by_cases hn5 : n = 5
    · subst hn5; exact base_case_five_tight H hT
    have hn6 : 6 ≤ n := by omega
    intro β hβ
    by_contra hinfeas
    -- Sum of degrees is 2 * m = 6 * n - 12 < 6 * n, so some vertex u has deg H u <= 5 (and >= 3)!
    have hex_u : ∃ u : Fin n, 3 ≤ deg H u ∧ deg H u ≤ 5 := by
      by_contra hall; push Not at hall
      have hge6 : ∀ v : Fin n, 6 ≤ deg H v := fun v => by
        have h3 := tight_min_deg_ge_three H hT hn v
        have hgt := hall v h3; omega
      have hsum_ge : 6 * n ≤ ∑ v : Fin n, deg H v := by
        have h1 : ∑ _v : Fin n, (6 : ℕ) ≤ ∑ v : Fin n, deg H v := Finset.sum_le_sum fun v _ => hge6 v
        simp at h1; omega
      have hsum_eq : (∑ v : Fin n, deg H v) = 2 * m := by
        have h := sum_deg_subset H Finset.univ
        have hi : (innerEdges H Finset.univ).card = m := by simp [innerEdges]
        have hc : (cutEdges H Finset.univ).card = 0 := by simp [cutEdges]
        omega
      have hm := hT.2.2; omega
    obtain ⟨u, hdeg3, hdeg5⟩ := hex_u
    by_cases h50 : deg H u = 5 ∧ β u = 0
    · exact hinfeas (lemma27_deg5_zero H hT hn u h50.1 β hβ h50.2)
    · by_cases h30 : deg H u = 3 ∧ β u = 0
      · -- Delete u, orienting all 3 incident edges OUT of u (total -3 = 0 mod 3 at u); H - u is (3,6)-tight on n - 1 vertices!
        let V' : Finset (Fin n) := Finset.univ.erase u
        have hV'card : V'.card = n - 1 := by simp [V']
        let eV : V' ≃ Fin (n - 1) := V'.equivFinOfCardEq hV'card
        let E_old : Finset (Fin m) := innerEdges H V'
        let E_inc : Finset (Fin m) := Finset.univ.filter fun e => H.t e = u ∨ H.h e = u
        have hE_disj : Disjoint E_old E_inc := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          rcases (Finset.mem_filter.mp h2).2 with ht | hh
          · exact (Finset.mem_erase.mp h1'.1).1 ht
          · exact (Finset.mem_erase.mp h1'.2).1 hh
        have hE_un : E_old ∪ E_inc = Finset.univ := by
          ext e; simp only [E_old, E_inc, innerEdges, V', Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_erase, and_true, iff_true]
          by_cases ht : H.t e = u
          · right; left; exact ht
          · by_cases hh : H.h e = u
            · right; right; exact hh
            · left; exact ⟨ht, hh⟩
        have hE_sum : E_old.card + 3 = m := by
          have h := Finset.card_union_of_disjoint hE_disj; rw [hE_un] at h
          have : E_inc.card = 3 := h30.1; simp at h; omega
        let eOld : E_old ≃ Fin E_old.card := E_old.equivFin
        let H' : MGraph (n - 1) E_old.card :=
          ⟨fun i => eV ⟨H.t (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.1⟩,
           fun i => eV ⟨H.h (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.2⟩,
           fun i heq => H.loopless _ (congrArg Subtype.val (eV.injective heq))⟩
        have hH'T : IsTight36 H' := by
          refine ⟨fun a b hab => ?_, fun X hX3 => ?_, by have := hT.2.2; omega⟩
          · apply eOld.symm.injective; apply Subtype.ext; apply hT.1; dsimp only
            rcases Sym2.eq_iff.mp hab with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · have ht' : H.t (eOld.symm a).1 = H.t (eOld.symm b).1 := congrArg Subtype.val (eV.injective ht)
              have hh' : H.h (eOld.symm a).1 = H.h (eOld.symm b).1 := congrArg Subtype.val (eV.injective hh)
              rw [ht', hh']
            · have ht' : H.t (eOld.symm a).1 = H.h (eOld.symm b).1 := congrArg Subtype.val (eV.injective ht)
              have hh' : H.h (eOld.symm a).1 = H.t (eOld.symm b).1 := congrArg Subtype.val (eV.injective hh)
              rw [ht', hh', Sym2.eq_swap]
          · let X0 : Finset (Fin n) := X.image (fun x => (eV.symm x).1)
            have hX0card : X0.card = X.card := Finset.card_image_of_injective X (fun a b h => eV.symm.injective (Subtype.ext h))
            have hle : (innerEdges H' X).card ≤ (innerEdges H X0).card := by
              let f : {i : Fin E_old.card // i ∈ innerEdges H' X} → {e : Fin m // e ∈ innerEdges H X0} := fun i =>
                ⟨(eOld.symm i.1).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h := (Finset.mem_filter.mp i.2).2
                  exact ⟨Finset.mem_image.mpr ⟨H'.t i.1, h.1, by simp [H']⟩,
                    Finset.mem_image.mpr ⟨H'.h i.1, h.2, by simp [H']⟩⟩⟩⟩
              have hfinj : Function.Injective f := fun a b hab => by
                have h1 := congrArg Subtype.val hab
                dsimp only [f] at h1
                exact Subtype.ext (eOld.symm.injective (Subtype.ext h1))
              have hc := Fintype.card_le_of_injective f hfinj
              rw [Fintype.card_coe, Fintype.card_coe] at hc; exact hc
            have hsp := hT.2.1 X0 (by omega)
            omega
        -- Orient every e ∈ E_inc away from u (tail=u => true, head=u => false), contributing -1 at u and +1 at neighbor!
        let f_inc : Fin m → ℤ := fun e => if e ∈ E_inc then (if H.t e = u then 1 else -1) else 0
        have hf_u : (bdry H f_inc u : ZMod 3) = 0 := by
          have h1 : bdry H f_inc u = -3 := by
            unfold bdry; rw [← Finset.sum_subset (Finset.subset_univ E_inc)]
            · have hterm : ∀ e ∈ E_inc, ((if H.h e = u then f_inc e else 0) - (if H.t e = u then f_inc e else 0)) = -1 := by
                intro e he; have hne := H.loopless e
                rcases (Finset.mem_filter.mp he).2 with ht | hh
                · have hh' : H.h e ≠ u := fun h => hne (ht.trans h.symm)
                  simp [f_inc, he, ht, hh']
                · have ht' : H.t e ≠ u := fun h => hne (h.trans hh.symm)
                  simp [f_inc, he, hh, ht']
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
              have : E_inc.card = 3 := h30.1; omega
            · intro e _ he; simp [f_inc, he]
          rw [h1]; decide
        let β' : Fin (n - 1) → ZMod 3 := fun x => β (eV.symm x).1 - (bdry H f_inc (eV.symm x).1 : ZMod 3)
        have hβ'_sum : (∑ x : Fin (n - 1), β' x) = 0 := by
          dsimp only [β']; rw [Finset.sum_sub_distrib]
          have h1 : (∑ x : Fin (n - 1), β (eV.symm x).1) = 0 := by
            rw [Equiv.sum_comp eV.symm (fun w : V' => β w.1), Finset.univ_eq_attach, Finset.sum_attach (s := V') (f := β)]
            have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ u)
            rw [h30.2, zero_add] at hadd; exact hadd.trans hβ
          have h2 : (∑ x : Fin (n - 1), (bdry H f_inc (eV.symm x).1 : ZMod 3)) = 0 := by
            rw [← Int.cast_sum, Equiv.sum_comp eV.symm (fun w : V' => bdry H f_inc w.1),
              Finset.univ_eq_attach, Finset.sum_attach (s := V') (f := bdry H f_inc)]
            have hadd := Finset.add_sum_erase Finset.univ (bdry H f_inc) (Finset.mem_univ u)
            rw [sum_bdry_univ] at hadd
            have hsumV : (∑ w ∈ V', bdry H f_inc w) = -bdry H f_inc u := by linarith
            rw [hsumV, Int.cast_neg, hf_u, neg_zero]
          rw [h1, h2, sub_self]
        obtain ⟨o', ho'⟩ := ih (n - 1) (by omega) (by omega) E_old.card H' hH'T β' hβ'_sum
        apply hinfeas
        let o : Fin m → Bool := fun e => if h1 : e ∈ E_old then o' (eOld ⟨e, h1⟩) else if H.t e = u then true else false
        refine ⟨o, fun w => ?_⟩
        have hsplit : orientBdry H o w =
            (∑ i : Fin E_old.card, ((if H.h (eOld.symm i).1 = w then (if o' i then (1 : ℤ) else -1) else 0) -
              (if H.t (eOld.symm i).1 = w then (if o' i then (1 : ℤ) else -1) else 0))) + bdry H f_inc w := by
          have hbd_inc : bdry H f_inc w = ∑ e ∈ E_inc, ((if H.h e = w then f_inc e else 0) - (if H.t e = w then f_inc e else 0)) := by
            unfold bdry; rw [← Finset.sum_subset (Finset.subset_univ E_inc)]
            · intro e _ he; simp [f_inc, he]
          rw [hbd_inc]
          unfold orientBdry bdry; rw [← hE_un, Finset.sum_union hE_disj]; congr 1
          · rw [← Finset.sum_attach (s := E_old), ← Finset.univ_eq_attach, ← Equiv.sum_comp eOld.symm]
            apply Finset.sum_congr rfl; intro i _
            have h1 : o (eOld.symm i).1 = o' i := by dsimp only [o]; rw [dif_pos (eOld.symm i).2]; simp
            dsimp only; rw [h1]
          · apply Finset.sum_congr rfl; intro e he
            have hnot : e ∉ E_old := Finset.disjoint_right.mp hE_disj he
            have ho_e : (if o e then (1 : ℤ) else -1) = f_inc e := by
              simp only [o, f_inc, hnot, he, ↓reduceDIte, ↓reduceIte]
              by_cases h : H.t e = u <;> simp [h]
            dsimp only; rw [ho_e]
        by_cases hwu : w = u
        · rw [hsplit, hwu]
          have h0 : (∑ i : Fin E_old.card, ((if H.h (eOld.symm i).1 = u then (if o' i then (1 : ℤ) else -1) else 0) -
              (if H.t (eOld.symm i).1 = u then (if o' i then (1 : ℤ) else -1) else 0))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hm := (Finset.mem_filter.mp (eOld.symm i).2).2
            simp [(Finset.mem_erase.mp hm.1).1, (Finset.mem_erase.mp hm.2).1]
          rw [h0, zero_add, hf_u, h30.2]
        · have hwV' : w ∈ V' := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          let x := eV ⟨w, hwV'⟩
          have heq : (∑ i : Fin E_old.card, ((if H.h (eOld.symm i).1 = w then (if o' i then (1 : ℤ) else -1) else 0) -
              (if H.t (eOld.symm i).1 = w then (if o' i then (1 : ℤ) else -1) else 0))) = orientBdry H' o' x := by
            unfold orientBdry bdry; apply Finset.sum_congr rfl; intro i _
            dsimp only [H', x]
            have h1 : (eV ⟨H.h (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.2⟩ = eV ⟨w, hwV'⟩) ↔
                (H.h (eOld.symm i).1 = w) := by rw [eV.injective.eq_iff, Subtype.ext_iff]
            have h2 : (eV ⟨H.t (eOld.symm i).1, (Finset.mem_filter.mp (eOld.symm i).2).2.1⟩ = eV ⟨w, hwV'⟩) ↔
                (H.t (eOld.symm i).1 = w) := by rw [eV.injective.eq_iff, Subtype.ext_iff]
            simp [h1, h2]
          rw [hsplit, heq, Int.cast_add, ho' x]
          dsimp only [β']; simp [x]
      · -- Remaining 4 cases: apply Lemma 29 + Lemma 28 + IH!
        have hrun : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ ≤ deg H u → deg H u ≤ 2 * ℓ + 2 →
            ((2 * ℓ = deg H u ∧ β u = 0) ∨ (2 * ℓ < deg H u ∧ β u ≠ 0)) →
            3 + deg H u - ℓ ≤ 6 → False := by
          intro ℓ hℓ1 h2ℓ hrem hunp hP6
          obtain ⟨m', H', β', hm', hβ', hconn', hbr', hσ', hlift⟩ :=
            lemma29_split_low_deg H hT hn6 u hdeg3 hdeg5 β hβ ℓ hℓ1 h2ℓ hrem hunp
          have hinfeas' : ¬ HasMod3Orient H' β' := fun h => hinfeas (hlift h)
          obtain ⟨hge6, htight'⟩ := lemma28_potential_contraction H' hconn' hbr' hσ' β' hβ' hinfeas'
          have hmH := hT.2.2
          have heq6 : m' + 6 = 3 * (n - 1) := by omega
          exact hinfeas' (ih (n - 1) (by omega) (by omega) m' H' (htight' heq6) β' hβ')
        have hd345 : deg H u = 3 ∨ deg H u = 4 ∨ deg H u = 5 := by omega
        rcases hd345 with hd3 | hd4 | hd5
        · have hβne : β u ≠ 0 := fun h => h30 ⟨hd3, h⟩
          exact hrun 1 le_rfl (by omega) (by omega) (Or.inr ⟨by omega, hβne⟩) (by omega)
        · by_cases hβ0 : β u = 0
          · exact hrun 2 (by omega) (by omega) (by omega) (Or.inl ⟨by omega, hβ0⟩) (by omega)
          · exact hrun 1 le_rfl (by omega) (by omega) (Or.inr ⟨by omega, hβ0⟩) (by omega)
        · have hβne : β u ≠ 0 := fun h => h50 ⟨hd5, h⟩
          exact hrun 2 (by omega) (by omega) (by omega) (Or.inr ⟨by omega, hβne⟩) (by omega)

end Proof

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1.H1 := by
  intro n m hn7 _ hm_gt _ t h hloop hsimp hdel
  let G : MGraph n m := ⟨t, h, hloop⟩
  by_cases hred : Z3Reduced G
  · obtain ⟨hGsimp, hGsp⟩ := theorem14_reduced_simple_sparse G hred
    have hm_le : m ≤ 3 * n - 6 := by
      have h := hGsp Finset.univ (by simp; omega)
      have hi : (innerEdges G Finset.univ).card = m := by simp [innerEdges]
      simp [hi] at h; omega
    have hT : IsTight36 G := ⟨hGsimp, hGsp, by omega⟩
    obtain ⟨o, ho⟩ := theorem25_tight_z3Connected n (by omega) m G hT (fun _ => 0) (by simp)
    refine ⟨o, fun w => ?_⟩
    have hw := ho w
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
    simpa [orientBdry, bdry, G] using hw
  · unfold Z3Reduced at hred
    push Not at hred
    obtain ⟨k, r, Vsub, Esub, Q, hk2, hr0, ht, hh, hQconn⟩ := hred
    exact lift_from_z3Connected_subgraph G hdel Vsub Esub hr0 Q ht hh hQconn
