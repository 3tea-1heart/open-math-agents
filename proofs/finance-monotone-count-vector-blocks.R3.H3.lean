import OMAReductions.R_finance_monotone_count_vector_blocks_R3
import Mathlib

/-!
# Equalizing gapless lists with two permutations

The main ingredient is a spreading lemma ('chip'). In the list of
sums of two permutations we can replace two copies of any value s
by s+1 and s-1, leaving all other designated sums unchanged.

View the permutations as pairs, either (x,y) or (x,y+1). The first
picture is a union of cycles on [0,m), and the second has one path
joining 0 to m in addition to its cycles. A segment joining the two
distinguished edges permits a transfer. In the absence of such a
segment, we can reverse the orientation on a side containing just
one distinguished edge. Reversing twice, once in each picture,
decreases a positive distance by one, giving a contradiction.
The Lean proof uses cuts of permutations and Hall's theorem to
carry this out without an explicit graph representation.

Finally, move the two extreme entries of a nonconstant gapless list
one step toward the mean. This reduces the sum of squares. A chain
of spreading steps, using the intermediate entries, lifts the solution
of this smaller problem to the original one.

This proof concerns H3 only. The interval-removal reduction and the
team discussion motivating the permutation problem are recorded in
https://github.com/lefttosolve2/open-math-agents/pull/394521 .
-/

open Finset
namespace BlockChips

/-- Recover a permutation from the equality of all counting sums. -/
private theorem reindex_column {m : ℕ} (a u : Fin m → ℕ) (hu : Function.Injective u)
    (h : ∀ F : ℕ → ℕ, ∑ k, F (a k) = ∑ k, F (u k)) :
    ∃ p : Equiv.Perm (Fin m), ∀ k, u (p k) = a k := by
  classical
  have hex : ∀ i, ∃ k, a k = u i := by
    intro i
    by_contra! hno
    have hc := h (fun x => if x = u i then 1 else 0)
    have hpos : 0 < ∑ k, if u k = u i then 1 else 0 := by
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, by simp⟩
    have hz : (∑ k, if a k = u i then 1 else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (hno k)
    exact (ne_of_gt hpos) (hc.symm.trans hz)
  choose r hr using hex
  have inj : Function.Injective r := by
    intro i j hij
    exact hu ((hr i).symm.trans ((congrArg a hij).trans (hr j)))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, fun k => ?_⟩
  have hk : r (e.symm k) = k := e.apply_symm_apply k
  exact (hr (e.symm k)).symm.trans (congrArg a hk)

/-- Orient a collection of unordered pairs with endpoint multiset
[0,m) + [t,m+t), for t equal to 0 or 1. Only one endpoint in total
can lie outside [0,m), so Hall's condition holds for the first column. -/
private theorem orient_pairs {m t : ℕ} (ht : t ≤ 1) (a b : Fin m → ℕ)
    (h : ∀ F : ℕ → ℕ, (∑ k, (F (a k) + F (b k))) =
        ∑ k : Fin m, (F k.val + F (k.val + t))) :
    ∃ p q : Equiv.Perm (Fin m), ∀ k, (p k).val + (q k).val + t = a k + b k := by
  classical
  let L (k : Fin m) := ({a k, b k} : Finset ℕ).filter (· < m)
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion L).card := by
    intro s
    let V := s.biUnion L
    let F (z : ℕ) : ℕ := if z ∈ V ∨ m ≤ z then 1 else 0
    have hit (k : Fin m) (hk : k ∈ s) (x : ℕ) (hx : x = a k ∨ x = b k) :
        F x = 1 := by
      apply if_pos
      by_cases hl : x < m
      · exact Or.inl (mem_biUnion.mpr ⟨k, hk, by simpa [L, hl] using hx⟩)
      · exact Or.inr (le_of_not_gt hl)
    have hs : s.card * 2 ≤ ∑ k, (F (a k) + F (b k)) := by
      calc
        s.card * 2 = ∑ _k ∈ s, (2:ℕ) := by simp
        _ = ∑ k ∈ s, (F (a k) + F (b k)) := by
          refine sum_congr rfl fun k hk => ?_
          rw [hit k hk _ (Or.inl rfl), hit k hk _ (Or.inr rfl)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h0 : ∑ k : Fin m, F k.val ≤ V.card := by
      rw [Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ z ∈ range m, if z ∈ V then (1:ℕ) else 0 := by
          refine sum_congr rfl fun z hz => ?_
          simp [F, not_le.mpr (mem_range.mp hz)]
        _ = ((range m).filter (· ∈ V)).card := by rw [← sum_filter]; simp
        _ ≤ V.card := card_le_card (fun _ hz => (mem_filter.mp hz).2)
    have h1 : ∑ k : Fin m, F (k.val + t) ≤ V.card + 1 := by
      rcases Nat.eq_zero_or_pos t with htz | htp
      · simpa [htz] using h0.trans (Nat.le_succ _)
      have ht1 : t = 1 := by omega
      rw [ht1, Fin.sum_univ_eq_sum_range (fun x => F (x+1))]
      rw [Fin.sum_univ_eq_sum_range] at h0
      have hh := (sum_range_succ' F m).symm.trans (sum_range_succ F m)
      have hm : F m = 1 := if_pos (Or.inr le_rfl)
      omega
    rw [h F, sum_add_distrib] at hs
    change s.card ≤ V.card
    omega
  obtain ⟨u, hu, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have hlt (k : Fin m) := (mem_filter.mp (hmem k)).2
  let f (k : Fin m) : Fin m := ⟨u k, hlt k⟩
  have hfi : Function.Injective f := fun _ _ he => hu (congrArg Fin.val he)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let v (k : Fin m) := if u k = a k then b k else a k
  have he (k : Fin m) (F : ℕ → ℕ) :
      F (p k).val + F (v k) = F (a k) + F (b k) := by
    change F (u k) + F (v k) = _
    have hok : u k = a k ∨ u k = b k := by
      simpa using (mem_filter.mp (hmem k)).1
    by_cases hka : u k = a k
    · simp [v, hka]
    · rw [show v k = a k from if_neg hka, hok.resolve_left hka, add_comm]
  have hv : ∀ F : ℕ → ℕ, ∑ k, F (v k) = ∑ k : Fin m, F (k.val + t) := by
    intro F
    have hh := (sum_congr (s₁ := univ) rfl (fun k _ => he k F)).trans (h F)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun k => F k.val)] at hh
    exact Nat.add_left_cancel hh
  obtain ⟨q, hq⟩ := reindex_column v (fun k : Fin m => k.val + t)
    (fun _ _ e => Fin.ext (Nat.add_right_cancel e)) hv
  refine ⟨p, q, fun k => ?_⟩
  have hk : (q k).val + t = v k := hq k
  rw [add_assoc, hk]
  exact he k id

/-- Two sets with equal size and the same membership away from i,j
either both separate i,j or neither does. -/
private theorem cut_pair {m : ℕ} (S T : Finset (Fin m)) (i j : Fin m)
    (hs : i ∈ S ↔ j ∉ S) (hc : T.card = S.card)
    (he : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) :
    i ∈ T ↔ j ∉ T := by
  constructor
  · intro it jt
    have sub : S ⊆ T := by
      intro k hk
      by_cases ki : k = i
      · exact ki.symm ▸ it
      by_cases kj : k = j
      · exact kj.symm ▸ jt
      exact (he k ki kj).mp hk
    have eq := eq_of_subset_of_card_le sub hc.le
    rw [eq] at hs
    exact (hs.mp it) jt
  · intro jt
    by_contra it
    have sub : T ⊆ S := by
      intro k hk
      have ki : k ≠ i := fun e => it (e ▸ hk)
      have kj : k ≠ j := fun e => jt (e ▸ hk)
      exact (he k ki kj).mpr hk
    have eq := eq_of_subset_of_card_le sub hc.ge
    rw [← eq] at hs
    exact it (hs.mpr jt)

/-- Follow the permutation matching shifted second entries to first
entries. The cut ends immediately before a return to i or an arrival
at j. Use its complement when the cyclic wrap occurs inside it. -/
private theorem split_cut {m t : ℕ} (ht : t ≤ 1) (p q : Equiv.Perm (Fin m))
    (i j : Fin m) (hne : i ≠ j) :
    ∃ S T : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧ (i ∈ T ↔ j ∉ T) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) ∧
      (∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let step (x : Fin m) : Fin m :=
    if h : x.val + t < m then ⟨x.val + t, h⟩ else ⟨0, hm⟩
  have hinj : Function.Injective step := by
    intro x y he
    apply Fin.ext
    have h := congrArg Fin.val he
    unfold step at h
    split_ifs at h <;> simp only at h <;> omega
  let rot := Equiv.ofBijective step (Finite.injective_iff_bijective.mp hinj)
  let σ : Equiv.Perm (Fin m) := (q.trans rot).trans p.symm
  have hσ (k : Fin m) (bound : (q k).val + t < m) :
      (p (σ k)).val = (q k).val + t := by
    change (p (p.symm (step (q k)))).val = _
    rw [p.apply_symm_apply]
    simp [step, bound]
  let r (a b : Fin m) : Prop := σ a = b ∧ b ≠ i ∧ b ≠ j
  let R := univ.filter (Relation.ReflTransGen r i)
  have memR (k : Fin m) : k ∈ R ↔ Relation.ReflTransGen r i k := by simp [R]
  have ri : i ∈ R := (memR i).mpr .refl
  have rj : j ∉ R := by
    intro hj
    rcases ((memR j).mp hj).cases_tail with e | ⟨_, _, h⟩
    · exact hne e.symm
    · exact h.2.2 rfl
  have reach (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      k ∈ R ↔ σ.symm k ∈ R := by
    rw [memR, memR]
    constructor
    · intro hk
      rcases hk.cases_tail with e | ⟨a, ha, h⟩
      · exact (ki e).elim
      · rw [← (σ.eq_symm_apply.mpr h.1)]
        exact ha
    · intro hk
      exact hk.tail ⟨σ.apply_symm_apply k, ki, kj⟩
  obtain ⟨S, hs, inv, ok⟩ : ∃ S : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ σ.symm k ∈ S)) ∧
      ∀ k ∈ S, (q k).val + t < m := by
    by_cases wrap : ∃ k ∈ R, m ≤ (q k).val + t
    · refine ⟨Rᶜ, by simp [ri, rj], ?_, ?_⟩
      · intro k ki kj
        rw [mem_compl, mem_compl]
        exact not_congr (reach k ki kj)
      · obtain ⟨a, ha, hbig⟩ := wrap
        intro k hk
        by_contra h
        have eq : k = a := q.injective (Fin.ext (by omega))
        exact (mem_compl.mp hk) (eq.symm ▸ ha)
    · refine ⟨R, by simp [ri, rj], reach, ?_⟩
      intro k hk
      exact lt_of_not_ge (fun h => wrap ⟨k, hk, h⟩)
  let T := S.map σ.toEmbedding
  have he (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : k ∈ S ↔ k ∈ T := by
    unfold T
    rw [mem_map_equiv]
    exact inv k ki kj
  refine ⟨S, T, hs, cut_pair S T i j hs (card_map _) he, he, ?_⟩
  intro F
  unfold T
  rw [sum_map]
  apply sum_congr rfl
  intro k hk
  exact congrArg F (hσ k (ok k hk)).symm

private def Fixed {m : ℕ} (G : Fin m → ℕ) (p q : Equiv.Perm (Fin m)) : Prop :=
  ∀ k, (p k).val + (q k).val = G k

private def Fires {m : ℕ} (G : Fin m → ℕ) (i j : Fin m) : Prop :=
  ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) =
    G k + (if k = i then 1 else 0)

private theorem fire_symm {m : ℕ} {G : Fin m → ℕ} {i j : Fin m} (he : G i = G j)
    (h : Fires G j i) : Fires G i j := by
  obtain ⟨p, q, hpq⟩ := h
  refine ⟨(Equiv.swap i j).trans p, (Equiv.swap i j).trans q, fun k => ?_⟩
  have he' : G (Equiv.swap i j k) = G k := by
    by_cases ki : k = i
    · simp [ki, he]
    by_cases kj : k = j
    · simp [kj, he]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have hi : Equiv.swap i j k = i ↔ k = j := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := j)]
    simp
  have hj : Equiv.swap i j k = j ↔ k = i := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := i)]
    simp
  simpa only [Equiv.trans_apply, he', hi, hj] using hpq (Equiv.swap i j k)

private theorem sum_switch {m : ℕ} (S : Finset (Fin m)) (x y : Fin m → ℕ) :
    (∑ k, (if k ∈ S then x k else y k)) + ∑ k ∈ S, y k =
      (∑ k, y k) + ∑ k ∈ S, x k := by
  have h (z : Fin m → ℕ) :
      ∑ k ∈ S, z k = ∑ k, if k ∈ S then z k else 0 := by
    rw [← sum_filter]
    simp
  rw [h x, h y, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by by_cases hk : k ∈ S <;> simp [hk, add_comm]

private theorem column_bound {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (k : Fin m) (hk : k ∈ T) : t ≤ (p k).val := by
  by_contra! hlt
  have hz : (∑ z ∈ S, if (q z).val + t < t then (1:ℕ) else 0) = 0 :=
    sum_eq_zero fun z _ => if_neg (by omega)
  have hp : 0 < ∑ z ∈ T, if (p z).val < t then (1:ℕ) else 0 :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hk, by simp [hlt]⟩
  exact (ne_of_gt hp) ((h (fun u => if u < t then 1 else 0)).symm.trans hz)

private theorem exchange_total {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (F : ℕ → ℕ) :
    (∑ k ∈ T, F ((p k).val - t)) = ∑ k ∈ S, F (q k).val := by
  simpa only [Nat.add_sub_cancel] using (h (fun u => F (u - t))).symm

/-- Along a segment of the t-shifted matching, exchange consecutive
entries in the other matching. The two interior changes cancel. -/
private theorem cross_cut {m t : ℕ} (ht : t ≤ 1) {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j)
    {S T : Finset (Fin m)} (hsi : i ∈ S) (hsj : j ∉ S) (hti : i ∉ T) (htj : j ∈ T)
    (hout : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T))
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) :
    Fires G i j := by
  let r := 1 - t
  have hr : r + t = 1 := Nat.sub_add_cancel ht
  let a (k : Fin m) := if k ∈ T then (p k).val - t + r else (p k).val
  let b (k : Fin m) := if k ∈ S then (q k).val + t else (q k).val + r
  have pool (F : ℕ → ℕ) :
      ∑ k, (F (a k) + F (b k)) = ∑ k : Fin m, (F k.val + F (k.val + r)) := by
    have hA : (∑ k, F (a k)) + ∑ k ∈ T, F (p k).val =
        (∑ k, F (p k).val) + ∑ k ∈ T, F ((p k).val - t + r) := by
      simpa only [a, apply_ite F] using
        sum_switch T (fun k => F ((p k).val - t + r)) (fun k => F (p k).val)
    have hB : (∑ k, F (b k)) + ∑ k ∈ S, F ((q k).val + r) =
        (∑ k, F ((q k).val + r)) + ∑ k ∈ S, F ((q k).val + t) := by
      simpa only [b, apply_ite F] using
        sum_switch S (fun k => F ((q k).val + t)) (fun k => F ((q k).val + r))
    rw [exchange_total h (fun u => F (u+r)), Equiv.sum_comp p (fun k => F k.val)] at hA
    rw [h F, Equiv.sum_comp q (fun k => F (k.val+r))] at hB
    rw [sum_add_distrib, sum_add_distrib]
    omega
  obtain ⟨u, v, huv⟩ := orient_pairs (by omega : r ≤ 1) a b pool
  have ai : (u i).val + (v i).val + r = G i + t := by
    have hi := huv i
    simp only [a, b, if_neg hti, if_pos hsi] at hi
    have := hpq i
    omega
  have aj : (u j).val + (v j).val + t = G j + r := by
    have hj := huv j
    simp only [a, b, if_pos htj, if_neg hsj] at hj
    have := hpq j
    have := column_bound h j htj
    omega
  have ao (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      (u k).val + (v k).val = G k := by
    have hk := huv k
    have := hpq k
    simp only [a, b, hout k ki kj] at hk
    by_cases kt : k ∈ T
    · simp only [if_pos kt] at hk
      have := column_bound h k kt
      omega
    · simp only [if_neg kt] at hk
      omega
  by_cases ht0 : t = 0
  · apply fire_symm he
    refine ⟨u, v, fun k => ?_⟩
    by_cases ki : k = i
    · rw [ki, if_pos rfl, if_neg hne]; omega
    by_cases kj : k = j
    · rw [kj, if_neg (Ne.symm hne), if_pos rfl]; omega
    rw [if_neg ki, if_neg kj, ao k ki kj]
  · refine ⟨u, v, fun k => ?_⟩
    by_cases ki : k = i
    · rw [ki, if_neg hne, if_pos rfl]; omega
    by_cases kj : k = j
    · rw [kj, if_pos rfl, if_neg (Ne.symm hne)]; omega
    rw [if_neg ki, if_neg kj, ao k ki kj]

/-- If the desired spreading is impossible, the cut must close. Reverse
the chosen side. It contains exactly one of the two distinguished rows. -/
private theorem mirror {m t : ℕ} (ht : t ≤ 1) {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ Fires G i j) :
    (p i).val ≠ (q j).val + t ∧
    ∃ a b : Equiv.Perm (Fin m), Fixed G a b ∧
      (((a i).val = (q i).val + t ∧ (b i).val + t = (p i).val ∧
          a j = p j ∧ b j = q j) ∨
       ((a j).val = (q j).val + t ∧ (b j).val + t = (p j).val ∧
          a i = p i ∧ b i = q i)) := by
  obtain ⟨S, T, hs, ht', ho, h⟩ := split_cut ht p q i j hne
  have hit : i ∈ S ↔ i ∈ T := by
    constructor
    · intro si
      by_contra ti
      exact hn (cross_cut ht hpq hne he si (hs.mp si) ti (by tauto) ho h)
    · intro ti
      by_contra si
      apply hn
      apply fire_symm he
      exact cross_cut ht hpq (Ne.symm hne) he.symm (by tauto) si (ht'.mp ti) ti
        (fun k kj ki => ho k ki kj) h
  have hst : T = S := by
    ext k
    by_cases ki : k = i
    · subst k; exact hit.symm
    by_cases kj : k = j
    · subst k; tauto
    exact (ho k ki kj).symm
  subst T
  let x (k : Fin m) := if k ∈ S then (q k).val + t else (p k).val
  let y (k : Fin m) := if k ∈ S then (p k).val - t else (q k).val
  have hx (F : ℕ → ℕ) : ∑ k, F (x k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((q k).val + t)) (fun k => F (p k).val)
    rw [h F] at hh
    simpa only [x, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp p (fun k => F k.val))
  have hy (F : ℕ → ℕ) : ∑ k, F (y k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((p k).val - t)) (fun k => F (q k).val)
    rw [exchange_total h F] at hh
    simpa only [y, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp q (fun k => F k.val))
  obtain ⟨a, ha⟩ := reindex_column x Fin.val Fin.val_injective hx
  obtain ⟨b, hb⟩ := reindex_column y Fin.val Fin.val_injective hy
  have hin (k : Fin m) (hk : k ∈ S) :
      (a k).val = (q k).val + t ∧ (b k).val + t = (p k).val := by
    rw [ha k, hb k]
    simp only [x, y, if_pos hk, Nat.sub_add_cancel (column_bound h k hk), and_self]
  have hout (k : Fin m) (hk : k ∉ S) : a k = p k ∧ b k = q k :=
    ⟨Fin.ext ((ha k).trans (if_neg hk)), Fin.ext ((hb k).trans (if_neg hk))⟩
  have hab : Fixed G a b := by
    intro k
    by_cases hk : k ∈ S
    · have h1 := hin k hk
      have h2 := hpq k
      omega
    rw [(hout k hk).1, (hout k hk).2, hpq k]
  by_cases si : i ∈ S
  · obtain ⟨ai, bi⟩ := hin i si
    obtain ⟨aj, bj⟩ := hout j (hs.mp si)
    refine ⟨?_, a, b, hab, Or.inl ⟨ai, bi, aj, bj⟩⟩
    intro hbad
    apply hne
    apply b.injective
    rw [bj]
    exact Fin.ext (by omega)
  · obtain ⟨aj, bj⟩ := hin j (by tauto)
    obtain ⟨ai, bi⟩ := hout i si
    refine ⟨?_, a, b, hab, Or.inr ⟨aj, bj, ai, bi⟩⟩
    intro hbad
    apply hne
    apply a.injective
    rw [ai]
    exact Fin.ext (by omega)

/-- In an unshifted pairing we can also reverse the entire orientation.
Hence we may prescribe which of the two pairs to turn over. -/
private theorem turn_first {m : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ Fires G i j) :
    (p i).val ≠ (q j).val ∧
    ∃ a b : Equiv.Perm (Fin m), Fixed G a b ∧
      a i = q i ∧ b i = p i ∧ a j = p j ∧ b j = q j := by
  obtain ⟨h0, a, b, ha, h⟩ := mirror (t:=0) (by decide) hpq hne he hn
  refine ⟨h0, ?_⟩
  rcases h with ⟨ai, bi, aj, bj⟩ | ⟨aj, bj, ai, bi⟩
  · exact ⟨a, b, ha, Fin.ext ai, Fin.ext bi, aj, bj⟩
  · exact ⟨b, a, fun k => (Nat.add_comm _ _).trans (ha k), bi, ai, Fin.ext bj, Fin.ext aj⟩

/-- A positive gap between the first entry at i and the second at j
decreases after reversing the same side once in each matching. -/
private theorem impossible_gap {m : ℕ} {G : Fin m → ℕ}
    {i j : Fin m} (hne : i ≠ j) (he : G i = G j) (hn : ¬ Fires G i j)
    (n : ℕ) (p q : Equiv.Perm (Fin m)) (hpq : Fixed G p q)
    (hlt : (q j).val < (p i).val) (hgap : (p i).val ≤ (q j).val + n) : False := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    obtain ⟨hd, a, b, hab, hs⟩ := mirror (t:=1) le_rfl hpq hne he hn
    obtain ⟨_, x, y, hxy, xi, yi, xj, yj⟩ := turn_first hab hne he hn
    rcases hs with ⟨ai, bi, aj, bj⟩ | ⟨aj, bj, ai, bi⟩
    · apply ih x y hxy
      · rw [xi, yj, bj]; omega
      · rw [xi, yj, bj]; omega
    · apply ih y x (fun k => (Nat.add_comm _ _).trans (hxy k))
      · rw [yi, ai, xj]; omega
      · rw [yi, ai, xj]; omega

/-- Two occurrences of a sum s in a sum of permutations can be
replaced by s+1 and s-1, leaving all other designated sums fixed. -/
private theorem chip {m : ℕ} (p q : Equiv.Perm (Fin m)) (i j : Fin m)
    (hne : i ≠ j) (heq : (p i).val + (q i).val = (p j).val + (q j).val) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k,
      (a k).val + (b k).val + (if k = j then 1 else 0) =
      (p k).val + (q k).val + (if k = i then 1 else 0) := by
  let G (k : Fin m) := (p k).val + (q k).val
  have hpq : Fixed G p q := fun _ => rfl
  change Fires G i j
  by_contra hn
  have he : G i = G j := heq
  have hne' := (turn_first hpq hne he hn).1
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hqp : Fixed G q p := fun _ => Nat.add_comm _ _
    exact impossible_gap hne he hn m q p hqp (by omega) (by omega)
  · exact impossible_gap hne he hn m p q hpq hgt (by omega)

/-- The gap condition fills every value between two entries. -/
private theorem fireBetween {m : ℕ} (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (i j : Fin m) (t : ℕ) (lo : f i ≤ t) (hi : t ≤ f j) :
    ∃ k, f k = t := by
  induction t, lo using Nat.le_induction with
  | base => exact ⟨i, rfl⟩
  | succ t _ ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := gap k j (by omega)
    exact ⟨l, by omega⟩

/-- Compare two lists agreeing away from two positions. -/
private theorem fireEdit {m : ℕ} (f g : Fin m → ℕ) (i j : Fin m) (ij : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) + f i + f j = (∑ k, f k) + g i + g j := by
  have H (k : Fin m) :
      g k + (if k = i then f i else 0) + (if k = j then f j else 0) =
      f k + (if k = i then g i else 0) + (if k = j then g j else 0) := by
    by_cases ki : k = i
    · subst k
      simp [ij, Nat.add_comm]
    by_cases kj : k = j
    · subst k
      simp [Ne.symm ij, Nat.add_comm]
    simp [ki, kj, he k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun k _ => H k)

/-- Each of two opposite permutations contributes half of this constant total. -/
private theorem fireMean {m c : ℕ} (f : Fin m → ℕ)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    (∑ i, (f i + (m - 1))) = c * m := by
  calc
    _ = ∑ i : Fin m, (f i + i.val + (Fin.revPerm i).val) := by
      apply sum_congr rfl
      intro i _
      change f i + (m - 1) = f i + i.val + i.rev.val
      rw [Fin.val_rev]
      omega
    _ = c * m := by
      have hh := Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)
      simp only [sum_add_distrib] at hs ⊢
      rw [hh]
      exact hs

/-- Move a unit shortage up the list to a row two below the excess row.
At each step the two permutation sums coincide, so spreading repairs the
old row and moves the shortage. -/
private theorem fireTransfer {m c : ℕ} (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (i j : Fin m) (dist : f i + 2 ≤ f j) (p q : Equiv.Perm (Fin m))
    (h : ∀ k, f k + (p k).val + (q k).val + (if k = i then 1 else 0) =
      c + (if k = j then 1 else 0)) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k, f k + (a k).val + (b k).val = c := by
  generalize hd : f j - f i = d
  induction d using Nat.strong_induction_on generalizing i p q with
  | h d ih =>
    have ij : i ≠ j := by intro e; subst j; omega
    have hi := h i
    simp [ij] at hi
    by_cases close : f i + 2 = f j
    · have hj := h j
      simp [Ne.symm ij] at hj
      obtain ⟨a, b, hab⟩ := chip p q i j ij (by omega)
      exact ⟨a, b, fun k => by have h1 := hab k; have h2 := h k; omega⟩
    obtain ⟨r, hr⟩ := gap i j (by omega)
    have ir : i ≠ r := by intro e; subst r; omega
    have rj : r ≠ j := by intro e; subst r; omega
    have ht := h r
    simp only [if_neg (Ne.symm ir), if_neg rj] at ht
    obtain ⟨a, b, hab⟩ := chip p q i r ir (by omega)
    exact ih (f j - f r) (by omega) r (by omega) a b
      (fun k => by have h1 := hab k; have h2 := h k; omega) rfl

/-- Equalize a gapless list by smoothing its extrema, inducting on
the sum of squares, then spreading equal permutation sums. -/
private theorem balanced (m c : ℕ) (hm : 2 ≤ m) (f : Fin m → ℕ)
    (gap : ∀ i j, f i < f j → ∃ k, f k = f i + 1)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    ∃ p q : Equiv.Perm (Fin m), ∀ i, f i + (p i).val + (q i).val = c := by
  generalize hd : (∑ k, (f k)^2) = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := exists_min_image univ f ne
    obtain ⟨j, _, hj⟩ := exists_max_image univ f ne
    have low (k : Fin m) := hi k (mem_univ _)
    have high (k : Fin m) := hj k (mem_univ _)
    have H := fireMean f hs
    by_cases same : f i = f j
    · have he (k : Fin m) : f k = f i := by
        have := low k
        have := high k
        omega
      have hc : f i + (m - 1) = c := by
        have e : (f i + (m - 1)) * m = c * m := by
          calc
            _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
            _ = _ := by simpa [he] using H
        exact Nat.eq_of_mul_eq_mul_right (by omega) e
      refine ⟨Equiv.refl _, Fin.revPerm, ?_⟩
      intro k
      change f k + k.val + k.rev.val = c
      rw [Fin.val_rev, he]
      omega
    have lt : f i < f j := lt_of_le_of_ne (low j) same
    have dist : f i + 2 ≤ f j := by
      have lc : f i + (m - 1) < c := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
          _ < ∑ k, (f k + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (low k) _) ⟨j, mem_univ _, by omega⟩
          _ = _ := H
      have hc : c < f j + (m - 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ k, (f k + (m - 1)) := H.symm
          _ < ∑ _k : Fin m, (f j + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (high k) _) ⟨i, mem_univ _, by omega⟩
          _ = _ := by simp [Nat.mul_comm]
      omega
    have ij : i ≠ j := by intro e; subst j; omega
    let g (k : Fin m) := if k = i then f i + 1 else if k = j then f j - 1 else f k
    have gi : g i = f i + 1 := by simp [g]
    have gj : g j + 1 = f j := by simp [g, Ne.symm ij]; omega
    have ge (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : g k = f k := by simp [g, ki, kj]
    have rng (k : Fin m) : f i ≤ g k ∧ g k ≤ f j := by
      have := low k
      have := high k
      unfold g
      split_ifs <;> omega
    have gapg : ∀ a b, g a < g b → ∃ k, g k = g a + 1 := by
      intro a b ab
      by_cases succ : g b = g a + 1
      · exact ⟨b, succ⟩
      have ha := rng a
      have hb := rng b
      obtain ⟨k, hk⟩ := fireBetween f gap i j (g a + 1) (by omega) (by omega)
      have ki : k ≠ i := by intro h; subst k; omega
      have kj : k ≠ j := by intro h; subst k; omega
      exact ⟨k, (ge k ki kj).trans hk⟩
    have sg : (∑ k, (g k + k.val + k.val)) = c * m := by
      have h := fireEdit (fun k => f k + k.val + k.val) (fun k => g k + k.val + k.val)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      omega
    have dg : (∑ k, (g k)^2) < d := by
      have h := fireEdit (fun k => (f k)^2) (fun k => (g k)^2)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      have hlt : (g i)^2 + (g j)^2 < (f i)^2 + (f j)^2 := by
        rw [gi, ← gj]
        nlinarith
      omega
    obtain ⟨p, q, he⟩ := ih _ dg g gapg sg rfl
    apply fireTransfer f gap i j dist p q
    intro k
    have hk := he k
    by_cases ki : k = i
    · subst k; simp [ij]; omega
    by_cases kj : k = j
    · subst k; simp [Ne.symm ij]; omega
    simp [ki, kj, ← ge k ki kj, hk]

end BlockChips

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R3.H3 := by
  intro m c hm f gap hs
  exact BlockChips.balanced m c hm f gap hs
