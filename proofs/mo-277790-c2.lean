import OMAStatements.S_mo_277790_c2
namespace OMA.P_mo_277790_c2
open OMA.S_mo_277790_c2

lemma infix_iff_drop {A : Type*} (w t : List A) : w <:+: t ↔ ∃ i, w <+: t.drop i := by
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨u, h1, h2⟩
    rw [List.suffix_iff_eq_drop] at h2
    exact ⟨_, h2 ▸ h1⟩
  · rintro ⟨i, h⟩
    exact ⟨_, h, List.drop_suffix i t⟩

lemma uniq {A : Type*} {m : ℕ} {t w : List A} (h : UniqueSubstrings m t) (hm : 1 ≤ m)
    (hw : w.length = m) {i j : ℕ} (hi : w <+: t.drop i) (hj : w <+: t.drop j) : i = j := by
  have h1 := hi.length_le
  have h2 := hj.length_le
  rw [List.length_drop] at h1 h2
  rw [List.prefix_iff_eq_take] at hi hj
  rw [hw] at hi hj
  exact h i j (by omega) (by omega) (hi.symm.trans hj)

lemma cons_unique {A : Type*} {m : ℕ} {t : List A} {a : A} (h : UniqueSubstrings m t)
    (hn : ¬ (a :: t).take m <:+: t) : UniqueSubstrings m (a :: t) := by
  have key : ∀ j, ¬ ((a :: t).take m = (t.drop j).take m) := by
    intro j hj
    apply hn
    rw [hj, infix_iff_drop]
    exact ⟨j, List.take_prefix _ _⟩
  intro i j hi hj hij
  rw [List.length_cons] at hi hj
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact absurd hij (key j)
  · exact absurd hij.symm (key i)
  · rw [h i j (by omega) (by omega) hij]

lemma upper {A : Type*} [Fintype A] {m : ℕ} {s : List A} (h : UniqueSubstrings m s) :
    s.length + 1 - m ≤ Fintype.card A ^ m := by
  classical
  have := Fintype.card_le_of_injective
    (show Fin (s.length + 1 - m) → List.Vector A m from fun i => ⟨(s.drop i).take m, by
      rw [List.length_take, List.length_drop]; omega⟩) (by
      intro i j hij
      have h2 := congrArg Subtype.val hij
      exact Fin.ext (h i j (by omega) (by omega) h2))
  simpa [card_vector] using this

lemma lower {A : Type*} [Fintype A] {m : ℕ} {s : List A} (hm : 1 ≤ m)
    (h : ∀ w : List A, w.length = m → w <:+: s) : Fintype.card A ^ m ≤ s.length + 1 - m := by
  classical
  have h' : ∀ w : List.Vector A m, ∃ i, w.1 <+: s.drop i := fun w =>
    (infix_iff_drop _ _).1 (h w.1 w.2)
  choose f hf using h'
  have hlt : ∀ w, f w < s.length + 1 - m := by
    intro w
    have h1 := (hf w).length_le
    rw [List.length_drop, w.2] at h1
    omega
  have := Fintype.card_le_of_injective
    (fun w : List.Vector A m => (⟨f w, hlt w⟩ : Fin (s.length + 1 - m))) (by
      intro v w hvw
      have h2 : f v = f w := congrArg Fin.val hvw
      have h3 := List.prefix_iff_eq_take.1 (hf v)
      have h4 := List.prefix_iff_eq_take.1 (hf w)
      apply Subtype.ext
      rw [h3, h4, h2, v.2, w.2])
  simpa [card_vector] using this

lemma head_pos {A : Type*} {a : A} {v t : List A} {i : ℕ} (h : a :: v <+: t.drop i) :
    t[i]? = some a ∧ v <+: t.drop (i + 1) := by
  obtain ⟨r, hr⟩ := h
  constructor
  · have : (t.drop i)[0]? = some a := by rw [← hr]; simp
    simpa using this
  · refine ⟨r, ?_⟩
    rw [← List.drop_drop, ← hr]
    simp

lemma snoc_pos {A : Type*} (z : A) {v t : List A} {i : ℕ} (h : v <+: t.drop i)
    (hi : i + v.length < t.length) : v ++ [t.getD (i + v.length) z] <+: t.drop i := by
  obtain ⟨r, hr⟩ := h
  rcases r with _ | ⟨c, r⟩
  · have := congrArg List.length hr
    simp at this
    omega
  · have h1 : (t.drop i)[v.length]? = some c := by rw [← hr]; simp
    have h2 : t.getD (i + v.length) z = c := by
      rw [List.getElem?_drop] at h1
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    rw [h2]
    exact ⟨r, by rw [← hr]; simp⟩

/-- Positions of the word `v` of length `k`. -/
noncomputable def pos {A : Type*} (k : ℕ) (t v : List A) : Finset ℕ := by
  classical
  exact (Finset.range (t.length - k + 1)).filter (fun i => v <+: t.drop i)

lemma left_card {n k : ℕ} {t v : List (Fin n)} (hv : v.length = k)
    (h : ∀ a, a :: v <:+: t) : n ≤ ((pos k t v).erase 0).card := by
  classical
  have h' : ∀ a, ∃ i, a :: v <+: t.drop i := fun a => (infix_iff_drop _ _).1 (h a)
  choose f hf using h'
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
    (t := (pos k t v).erase 0) (fun a => f a + 1) (by
      intro a _
      have h1 := (hf a).length_le
      rw [List.length_drop, List.length_cons, hv] at h1
      simp only [pos, Finset.coe_erase, Finset.coe_filter, Finset.mem_range, Set.mem_sdiff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨⟨by omega, (head_pos (hf a)).2⟩, by omega⟩) (by
      intro a _ b _ hab
      have h2 : f a = f b := by simpa using hab
      have h3 := (head_pos (hf a)).1
      rw [h2, (head_pos (hf b)).1] at h3
      exact (Option.some.inj h3).symm)
  simpa using this

lemma right_card {n k : ℕ} [NeZero n] {t v : List (Fin n)} (hu : UniqueSubstrings (k + 1) t)
    (hv : v.length = k) :
    ((pos k t v).erase (t.length - k)).card ≤ n ∧
    (n ≤ ((pos k t v).erase (t.length - k)).card → ∀ b, v ++ [b] <:+: t) := by
  classical
  set P := (pos k t v).erase (t.length - k) with hP
  have hmem : ∀ i ∈ P, v ++ [t.getD (i + k) 0] <+: t.drop i := by
    intro i hi
    simp only [hP, pos, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hi
    have := snoc_pos (0 : Fin n) hi.2.2 (by omega)
    rwa [hv] at this
  have hinj : Set.InjOn (fun i => t.getD (i + k) (0 : Fin n)) P := by
    intro i hi j hj hij
    have h1 := hmem i hi
    have h2 := hmem j hj
    simp only at hij
    rw [hij] at h1
    exact uniq hu (by omega) (by simp [hv]) h1 h2
  constructor
  · have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n))) _
      (fun _ _ => by simp) hinj
    simpa using this
  · intro hn b
    have := Finset.surjOn_of_injOn_of_card_le (t := (Finset.univ : Finset (Fin n))) _
      (fun _ _ => by simp) hinj (by simpa using hn)
    obtain ⟨i, hi, hb⟩ := this (show b ∈ ((Finset.univ : Finset (Fin n)) : Set (Fin n)) by simp)
    have h1 := hmem i hi
    simp only at hb
    rw [hb] at h1
    exact (infix_iff_drop _ _).2 ⟨i, h1⟩

lemma all_occur {n k : ℕ} [NeZero n] {t : List (Fin n)} (hk : k ≤ t.length)
    (hu : UniqueSubstrings (k + 1) t) (hz : t.drop (t.length - k) = List.replicate k 0)
    (hp : ∀ (x : List (Fin n)) (a b : Fin n), x.length = k → a :: x <:+: t → a < b →
      b :: x <:+: t)
    (hs : ∀ a : Fin n, (a :: t).take (k + 1) <:+: t) :
    ∀ w : List (Fin n), w.length = k + 1 → w <:+: t := by
  classical
  have hlast : ∀ v : List (Fin n), v.length = k →
      (t.length - k ∈ pos k t v ↔ v = List.replicate k 0) := by
    intro v hv
    simp only [pos, Finset.mem_filter, Finset.mem_range, hz]
    constructor
    · rintro ⟨_, h⟩
      exact h.eq_of_length (by simp [hv])
    · rintro rfl
      exact ⟨by omega, List.prefix_rfl⟩
  have hlv : (t.take k).length = k := by simp [hk]
  have hfirst : ∀ v : List (Fin n), v.length = k → (0 ∈ pos k t v ↔ v = t.take k) := by
    intro v hv
    simp only [pos, Finset.mem_filter, Finset.mem_range, List.drop_zero]
    rw [List.prefix_iff_eq_take, hv]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hfull0 : ∀ a : Fin n, a :: t.take k <:+: t := by simpa using hs
  have hstart : t.take k = List.replicate k 0 := by
    by_contra hne
    have h1 := left_card hlv hfull0
    have h2 := (right_card hu hlv).1
    rw [Finset.erase_eq_of_notMem (fun h => hne ((hlast _ hlv).1 h))] at h2
    have h3 := Finset.card_erase_add_one ((hfirst _ hlv).2 rfl)
    omega
  have hstep : ∀ v : List (Fin n), v.length = k → (∀ a, a :: v <:+: t) →
      ∀ b, v ++ [b] <:+: t := by
    intro v hv hf
    apply (right_card hu hv).2
    refine (left_card hv hf).trans (le_of_eq ?_)
    by_cases h : v = List.replicate k 0
    · rw [Finset.card_erase_of_mem ((hlast v hv).2 h),
        Finset.card_erase_of_mem ((hfirst v hv).2 (h.trans hstart.symm))]
    · rw [Finset.erase_eq_of_notMem (fun h' => h ((hlast v hv).1 h')),
        Finset.erase_eq_of_notMem (fun h' => h (((hfirst v hv).1 h').trans hstart))]
  have hzero : ∀ v : List (Fin n), v.length = k → 0 :: v <:+: t → ∀ a, a :: v <:+: t := by
    intro v hv h a
    rcases eq_or_ne a 0 with rfl | ha
    · exact h
    · exact hp v 0 a hv h (Fin.pos_iff_ne_zero.2 ha)
  have hall : ∀ x : List (Fin n), ∀ j, j + x.length = k →
      ∀ a, a :: (List.replicate j 0 ++ x) <:+: t := by
    intro x
    induction x using List.reverseRecOn with
    | nil =>
      intro j hj a
      simp only [List.length_nil, Nat.add_zero] at hj
      subst hj
      rw [List.append_nil, ← hstart]
      exact hfull0 a
    | append_singleton x b ih =>
      intro j hj
      rw [List.length_append, List.length_singleton] at hj
      apply hzero _ (by simp; omega)
      have h1 := hstep (List.replicate (j + 1) 0 ++ x) (by simp; omega) (ih (j + 1) (by omega)) b
      simpa [List.replicate_succ] using h1
  intro w hw
  rcases w with _ | ⟨a, x⟩
  · simp at hw
  · have := hall x 0 (by simpa using hw) a
    simpa using this

lemma step_spec {n : ℕ} (m : ℕ) (s : List (Fin n)) :
    (∃ a, greedyStep m s = a :: s ∧ ¬ (a :: s).take m <:+: s ∧
      ∀ b, a < b → (b :: s).take m <:+: s) ∨
    (greedyStep m s = s ∧ ∀ a, (a :: s).take m <:+: s) := by
  unfold greedyStep
  rcases h : (List.finRange n).reverse.find? (fun a => ¬ (a :: s).take m <:+: s) with _ | a
  · right
    refine ⟨rfl, fun a => ?_⟩
    rw [List.find?_eq_none] at h
    simpa using h a (by simp)
  · left
    refine ⟨a, rfl, ?_⟩
    rw [List.find?_eq_some_iff_append] at h
    obtain ⟨h1, as, bs, h2, h3⟩ := h
    refine ⟨by simpa using h1, fun b hb => ?_⟩
    have h4 : (List.finRange n).reverse.Pairwise (fun x y => y < x) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_finRange n
    have h5 : b ∈ as ++ a :: bs := by rw [← h2]; simp
    rw [h2, List.pairwise_append, List.pairwise_cons] at h4
    rw [List.mem_append, List.mem_cons] at h5
    rcases h5 with h5 | h5 | h5
    · simpa using h3 b h5
    · exact absurd h5 hb.ne'
    · exact absurd (h4.2.1.1 b h5) hb.asymm

lemma greedy_inv {n k : ℕ} [NeZero n] (N : ℕ) :
    ∃ t : List (Fin n), t = (greedyStep (k + 1))^[N] (List.replicate k 0) ∧ k ≤ t.length ∧
      UniqueSubstrings (k + 1) t ∧ t.drop (t.length - k) = List.replicate k 0 ∧
      (∀ (x : List (Fin n)) (a b : Fin n), x.length = k → a :: x <:+: t → a < b →
        b :: x <:+: t) ∧
      (t.length = k + N ∨ ∀ a : Fin n, (a :: t).take (k + 1) <:+: t) := by
  induction N with
  | zero =>
    refine ⟨_, rfl, ?_⟩
    simp only [Function.iterate_zero, id, List.length_replicate, le_refl, Nat.sub_self,
      List.drop_zero, Nat.add_zero, true_or, and_true, true_and]
    constructor
    · intro i j hi
      simp at hi
      omega
    · intro x a b hx h
      have := h.length_le
      simp [hx] at this
  | succ N ih =>
    obtain ⟨t, ht, hk, hu, hz, hp, hl⟩ := ih
    rw [Function.iterate_succ_apply', ← ht]
    rcases step_spec (k + 1) t with ⟨a, h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h1]
      refine ⟨_, rfl, by simp; omega, cons_unique hu h2, ?_, ?_, ?_⟩
      · rw [List.length_cons, Nat.succ_sub hk, List.drop_succ_cons, hz]
      · intro x c b hx hc hb
        rw [List.infix_cons_iff] at hc
        apply List.infix_cons
        rcases hc with hc | hc
        · rw [List.cons_prefix_cons, List.prefix_iff_eq_take, hx] at hc
          obtain ⟨rfl, hc⟩ := hc
          have := h3 b hb
          rwa [List.take_succ_cons, ← hc] at this
        · exact hp x c b hx hc hb
      · left
        rcases hl with hl | hl
        · simp [hl]; omega
        · exact absurd (hl a) h2
    · rw [h1]
      exact ⟨t, rfl, hk, hu, hz, hp, Or.inr h2⟩

lemma greedy_ok (n m : ℕ) [NeZero n] (hm : 1 ≤ m) :
    UniqueSubstrings m (greedy n m) ∧ (greedy n m).length = n ^ m + m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, ht, hk, hu, hz, hp, hl⟩ := greedy_inv (n := n) (k := k) (n ^ (k + 1))
  have hg : greedy n (k + 1) = t := ht.symm
  rw [hg]
  refine ⟨hu, ?_⟩
  rcases hl with hl | hl
  · omega
  · have h1 := upper hu
    have h2 := lower (by omega) (all_occur hk hu hz hp hl)
    rw [Fintype.card_fin] at h1 h2
    omega

lemma map_unique {A B : Type*} {m : ℕ} {s : List A} (f : A → B) (hf : Function.Injective f)
    (h : UniqueSubstrings m s) : UniqueSubstrings m (s.map f) := by
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  rw [← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take] at hij
  exact h i j hi hj (List.map_injective_iff.2 hf hij)

end OMA.P_mo_277790_c2

open OMA.S_mo_277790_c2 OMA.P_mo_277790_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_277790_c2.main := by
  refine ⟨?_, fun n m _ hm => greedy_ok n m hm⟩
  intro A _ _ m hm
  constructor
  · haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
    obtain ⟨h1, h2⟩ := greedy_ok (Fintype.card A) m hm
    exact ⟨(greedy (Fintype.card A) m).map (Fintype.equivFin A).symm,
      by rw [List.length_map, h2], map_unique _ (Fintype.equivFin A).symm.injective h1⟩
  · rintro l ⟨s, rfl, hs⟩
    have := upper hs
    omega
