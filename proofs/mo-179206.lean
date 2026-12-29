import OMAStatements.S_mo_179206
import Mathlib

namespace OMA.P_mo_179206

open OMA.S_mo_179206

variable {N M : ℕ}

private theorem rev (v : Fin N → Fin M → ℝ) (σ : Equiv.Perm (Fin M)) (w : Fin M → Option (Fin N))
    (Z : Finset (Fin N × Fin M)) (h : ∀ t i, w t = some i ↔ (i, σ t) ∈ Z) :
    auctionRevenue v σ w = matchingWeight v Z := by
  unfold auctionRevenue matchingWeight
  rw [← Finset.univ_inter Z, ← Finset.sum_ite_mem, Fintype.sum_prod_type_right]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans (Equiv.sum_comp σ _)
  simp only [← h]
  cases w t <;> simp

private theorem build (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMatching X)
    (hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X) (S) (hS : S ⊆ X) :
    ∃ r : Fin N × Fin M → ℕ, ∀ p ∈ S, ∀ k,
      (∀ q ∈ X, (q ∈ S → r q < r p) → q.1 ≠ k) → v k p.2 ≤ v p.1 p.2 := by
  induction S using Finset.eraseInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have : Nonempty (Fin N) := ⟨hne.choose.1⟩
    obtain ⟨p, hp, hpk⟩ : ∃ p ∈ S, ∀ k, (∀ q ∈ X, q ∉ S → q.1 ≠ k) → v k p.2 ≤ v p.1 p.2 := by
      by_contra! h
      choose! kk hkk hlt using h
      obtain ⟨P, ⟨hPS, hPne, hcl⟩, hmin⟩ := (Set.toFinite {P : Finset (Fin N × Fin M) |
          P ⊆ S ∧ P.Nonempty ∧ ∀ p ∈ P, ∀ q ∈ X, q.1 = kk p → q ∈ P}).exists_minimal
        ⟨S, subset_rfl, hne, fun p hp q hq e => by_contra fun h => hkk p hp q hq h e⟩
      have hinj : Set.InjOn kk P := fun a ha b hb e => by
        by_contra hab
        have h : P.image Prod.fst ⊆ P.image kk := Finset.image_subset_iff.2 fun c hc => by
          by_contra h
          exact Finset.notMem_erase c P (hmin ⟨(P.erase_subset c).trans hPS,
            Finset.Nontrivial.erase_nonempty ⟨a, ha, b, hb, hab⟩, fun p hp q hq e =>
            Finset.mem_erase.2 ⟨fun ec => h (Finset.mem_image.2 ⟨p, Finset.mem_of_mem_erase hp,
              ec ▸ e.symm⟩), hcl p (Finset.mem_of_mem_erase hp) q hq e⟩⟩ (P.erase_subset c) hc)
        refine hab (Finset.card_image_iff.1 (le_antisymm Finset.card_image_le ?_) ha hb e)
        rw [← Finset.card_image_of_injOn (f := Prod.fst)
          fun a ha b hb => hX.1 a (hS (hPS ha)) b (hS (hPS hb))]
        exact Finset.card_le_card h
      let b := P.piecewise kk Prod.fst
      have hb : Set.InjOn b X := fun a ha c hc e => by
        by_cases h1 : a ∈ P <;> by_cases h2 : c ∈ P <;> simp [b, h1, h2] at e
        · exact hinj h1 h2 e
        · exact absurd (hcl a h1 c hc e.symm) h2
        · exact absurd (hcl c h2 a ha e) h1
        · exact hX.1 a ha c hc e
      have hY : IsMatching (X.image fun p => (b p, p.2)) := by
        constructor <;> simp only [Finset.forall_mem_image] <;> intro a ha c hc e
        · rw [hb ha hc e]
        · rw [hX.2 a ha c hc e]
      have hlt' : ∀ p ∈ P, v p.1 p.2 < v (b p) p.2 := fun p hp => by
        simpa [b, hp] using hlt p (hPS hp)
      have hg : Set.InjOn (fun p => (b p, p.2)) X :=
        fun a ha c hc e => hX.2 a ha c hc (Prod.mk.inj e).2
      refine (hW _ hY).not_gt ?_
      unfold matchingWeight
      rw [Finset.sum_image hg]
      obtain ⟨p, hp⟩ := hPne
      refine Finset.sum_lt_sum (fun q _ => ?_) ⟨p, hS (hPS hp), hlt' p hp⟩
      by_cases h : q ∈ P
      · exact (hlt' q h).le
      · simp [b, h]
    obtain ⟨r, hr⟩ := ih p hp ((S.erase_subset p).trans hS)
    refine ⟨fun q => if q = p then 0 else r q + 1, fun s hs k hk => ?_⟩
    by_cases h : s = p
    · subst h
      exact hpk k fun q hq hqS => hk q hq fun h => absurd h hqS
    · refine hr s (Finset.mem_erase.2 ⟨h, hs⟩) k fun q hq hlt => hk q hq fun hqS => ?_
      by_cases e : q = p
      · simp [e, h]
      · simpa [e, h] using hlt (Finset.mem_erase.2 ⟨e, hqS⟩)

end OMA.P_mo_179206

open OMA.S_mo_179206 OMA.P_mo_179206 in
theorem OMA.solution : type_of% @OMA.S_mo_179206.main:= by
  intro N M v hv
  obtain ⟨X0, h0, h0max⟩ := (Set.toFinite {X : Finset (Fin N × Fin M) | IsMatching X}).exists_maximalFor
    (matchingWeight v) _ ⟨∅, by simp [IsMatching]⟩
  obtain ⟨X, ⟨hX, hW⟩, hmax⟩ := (Set.toFinite {X | IsMaxMatching v X}).exists_maximal
    ⟨X0, h0, fun Y hY => (le_total _ _).elim id (h0max hY)⟩
  have hfull : ∀ j, (∀ i, (i, j) ∉ X) → ∀ i, ∃ j, (i, j) ∈ X := fun j hj i => by
    by_contra! hi
    have hY : IsMaxMatching v (insert (i, j) X) := by
      refine ⟨?_, fun Y hY => (hW Y hY).trans ?_⟩
      · constructor <;> simp only [Finset.forall_mem_insert]
        · exact ⟨⟨fun _ => trivial, fun b h e => (hi b.2 (e ▸ h)).elim⟩,
            fun a h => ⟨fun e => (hi a.2 (e ▸ h)).elim, hX.1 a h⟩⟩
        · exact ⟨⟨fun _ => trivial, fun b h e => (hj b.1 (e ▸ h)).elim⟩,
            fun a h => ⟨fun e => (hj a.1 (e ▸ h)).elim, hX.2 a h⟩⟩
      · unfold matchingWeight
        rw [Finset.sum_insert (hi j)]
        exact le_add_of_nonneg_left (hv i j)
    exact hi j (hmax hY (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  refine ⟨X, ⟨hX, hW⟩, fun σ w hrun => ?_, ?_⟩
  · have key : ∀ s t i, s < t → w s = some i → w t ≠ some i := fun s t i h hs ht => by
      have := hrun t
      rw [ht] at this
      exact this.1 s h hs
    rw [rev v σ w (Finset.univ.filter fun p => w (σ.symm p.2) = some p.1) (by simp)]
    refine hW _ ⟨fun a ha b hb e => ?_, fun a ha b hb e => ?_⟩ <;> rw [Finset.mem_filter_univ] at ha hb
    · rw [← e] at hb
      rcases lt_trichotomy (σ.symm a.2) (σ.symm b.2) with h | h | h
      · exact (key _ _ _ h ha hb).elim
      · exact Prod.ext e (σ.symm.injective h)
      · exact (key _ _ _ h hb ha).elim
    · rw [e, hb] at ha
      exact Prod.ext (Option.some.inj ha).symm e
  · obtain ⟨r, hr⟩ := build v X hX hW X subset_rfl
    choose f hf using fun j => show ∃ o : Option (Fin N), ∀ i, o = some i ↔ (i, j) ∈ X by
      by_cases h : ∃ i, (i, j) ∈ X
      · obtain ⟨k, hk⟩ := h
        exact ⟨some k, fun i => ⟨fun e => Option.some.inj e ▸ hk,
          fun hi => congrArg (some ·.1) (hX.2 _ hk _ hi rfl)⟩⟩
      · exact ⟨none, fun i => ⟨nofun, fun hi => (h ⟨i, hi⟩).elim⟩⟩
    let key : Fin M → WithTop ℕ := fun j => (f j).elim ⊤ fun i => r (i, j)
    let σ := Tuple.sort key
    have hkey : ∀ i j, (i, j) ∈ X → key j = r (i, j) := fun i j h => by simp [key, (hf _ _).2 h]
    have hlt : ∀ i j t, (i, j) ∈ X → r (i, j) < key (σ t) → σ.symm j < t :=
      fun i j t h ht => (Tuple.monotone_sort key).reflect_lt (by simpa [σ, hkey i j h] using ht)
    let w := fun t => f (σ t)
    refine ⟨σ, w, fun t => ?_, rev v σ w X fun t => hf _⟩
    cases h : w t with
    | none =>
      intro i
      obtain ⟨j, hj⟩ := hfull (σ t) (fun i hi => by simp [w, (hf _ _).2 hi] at h) i
      exact ⟨σ.symm j, hlt i j t hj (by simp [key, show f (σ t) = none from h]),
        (hf _ _).2 (by simpa using hj)⟩
    | some i =>
      have hi := (hf _ _).1 h
      refine ⟨fun s hs e => ?_, fun k hk => hr _ hi k fun q hq hq' e => ?_⟩
      · exact hs.ne (σ.injective (Prod.mk.inj (hX.1 _ ((hf _ _).1 e) _ hi rfl)).2)
      · refine hk (σ.symm q.2) (hlt q.1 q.2 t hq ?_) ((hf _ _).2 (by simpa [← e] using hq))
        rw [hkey _ _ hi]
        exact_mod_cast hq' hq
