import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R2

-- Credit: @William7743
-- Source: https://www.erdosproblems.com/49 (exact maximality variant)
-- Parent: @jaykobdetar's prime-square reduction, PR #206439.

/-!
For a composite c its prime conflicts occupy the ranks
π(φ(c))+1 through π(c). A smallest failing chain is either a singleton
or has a rigid pattern. Any missing prime in the span would split the
chain into two smaller ones. Every proper prefix and suffix must fit
in its span. Thus the rank b+i at zero-based position i lies strictly
between the two cutoffs, except for equality with the left cutoff at
the first position and the right cutoff at the last position.

The two obstructions below are open. The chain test involves only
prime counts, with no auxiliary set of deleted primes or squares.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1

open Finset


private lemma ranks (u v : ℕ) (h : u ≤ v) :
    (v.primesLE \ u.primesLE).card + u.primeCounting = v.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact card_sdiff_add_card_eq_card (Nat.primesLE_mono h)

private lemma left_rank (A : Finset ℕ) (c : ℕ) (hc : c ∈ A) :
    (A.filter (· ≤ c)).card = (A.filter (· < c)).card + 1 := by
  have e : A.filter (· ≤ c) = insert c (A.filter (· < c)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h,le⟩
      rcases le.eq_or_lt with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h,h'⟩
    · rintro (rfl | ⟨h,h'⟩)
      · exact ⟨hc,le_rfl⟩
      · exact ⟨h,h'.le⟩
  rw [e,card_insert_of_notMem (by simp)]

/-- A nonsquare composite cannot have an empty interval of prime conflicts. -/
def H1 : Prop :=
  ∀ c : ℕ, 1 < c → ¬ c.Prime → (¬ ∃ p : ℕ, p.Prime ∧ c = p^2) →
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c

/-- Exclude a chain straddling consecutive prime ranks, pinned at both ends.
Here i is the number of selected terms strictly preceding c. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (b : ℕ), 1 < A.card →
    (∀ c ∈ A, 1 < c ∧ ¬ c.Prime) → StrictMonoOn Nat.totient (A : Set ℕ) →
    (∀ c ∈ A, let i := (A.filter (· < c)).card
      (if i = 0 then c.totient.primeCounting = b else c.totient.primeCounting < b+i) ∧
      (if i+1 = A.card then c.primeCounting = b+i else b+i < c.primeCounting)) →
    False


lemma local_bound (one : H1) (two : H2) (A U : Finset ℕ)
    (good : ∀ c ∈ A, 1 < c ∧ ¬ c.Prime ∧
      (∀ p : ℕ, p.Prime → c = p^2 → ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c))
    (mono : StrictMonoOn Nat.totient (A : Set ℕ))
    (cover : ∀ c ∈ A, ∀ q : ℕ, q.Prime → c.totient < q → q ≤ c → q ∈ U) :
    A.card ≤ U.card := by
  induction A using Finset.strongInductionOn generalizing U with
  | _ A ih =>
    by_contra! bad
    have ne : A.Nonempty := card_pos.mp (by omega)
    let x := A.min' ne
    let y := A.max' ne
    have hx : x ∈ A := min'_mem A ne
    have hy : y ∈ A := max'_mem A ne
    have lo : ∀ c ∈ A, x ≤ c := fun _ h => min'_le A _ h
    have hi : ∀ c ∈ A, c ≤ y := fun _ h => le_max' A _ h
    have big : 1 < A.card := by
      by_contra! small
      obtain ⟨h1,h2,h3⟩ := good x hx
      have h : ∃ q : ℕ, q.Prime ∧ x.totient < q ∧ q < x := by
        by_cases sq : ∃ p : ℕ, p.Prime ∧ x = p^2
        · obtain ⟨p,hp,he⟩ := sq
          exact h3 p hp he
        · exact one x h1 h2 sq
      obtain ⟨q,hp,hl,hu⟩ := h
      have : 0 < U.card := card_pos.mpr ⟨q,cover x hx q hp hl hu.le⟩
      omega
    have fit (D V : Finset ℕ) (sub : D ⊂ A)
        (h : ∀ c ∈ D, ∀ q : ℕ, q.Prime → c.totient < q → q ≤ c → q ∈ V) :
        D.card ≤ V.card := by
      apply ih D sub V (fun c hc => good c (sub.1 hc)) _ h
      exact fun a ha b hb hab => mono (sub.1 ha) (sub.1 hb) hab
    -- A missing prime inside the span would give two proper subchains
    -- with disjoint budgets. Neither one could account for the deficit.
    have span : y.primesLE \ x.totient.primesLE ⊆ U := by
      intro q hq
      obtain ⟨hqy,hqx⟩ := mem_sdiff.mp hq
      obtain ⟨hupper,hp⟩ := Nat.mem_primesLE.mp hqy
      have hlower : x.totient < q := by
        exact lt_of_not_ge (fun h => hqx (Nat.mem_primesLE.mpr ⟨h,hp⟩))
      by_contra hmiss
      have hxq : x < q := lt_of_not_ge (fun h => hmiss (cover x hx q hp hlower h))
      have hL : (A.filter (· < q)).card ≤ (U.filter (· < q)).card := by
        apply fit
        · exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨y,hy,by simp [hupper]⟩
        · intro c hc p hpp h1 h2
          obtain ⟨ha,lt⟩ := mem_filter.mp hc
          exact mem_filter.mpr ⟨cover c ha p hpp h1 h2,h2.trans_lt lt⟩
      have hR : (A.filter (fun c => ¬ c < q)).card ≤ (U.filter (fun p => ¬ p < q)).card := by
        apply fit
        · exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,by simp [hxq]⟩
        · intro c hc p hpp h1 h2
          obtain ⟨ha,lt⟩ := mem_filter.mp hc
          have hqc : q ≤ c.totient := le_of_not_gt
            (fun h => hmiss (cover c ha q hp h (le_of_not_gt lt)))
          exact mem_filter.mpr ⟨cover c ha p hpp h1 h2,by omega⟩
      have hh := Nat.add_le_add hL hR
      rw [card_filter_add_card_filter_not, card_filter_add_card_filter_not] at hh
      omega
    have xy := (Nat.totient_le x).trans (hi x hx)
    have loss : y.primeCounting < x.totient.primeCounting + A.card := by
      have := card_le_card span
      have := ranks _ _ xy
      omega
    have interval (D : Finset ℕ) (u v : ℕ) (huv : u ≤ v) (hD : D ⊂ A)
        (hlo : ∀ c ∈ D, u ≤ c.totient) (hhi : ∀ c ∈ D, c ≤ v) :
        u.primeCounting + D.card ≤ v.primeCounting := by
      have h : D.card ≤ (v.primesLE \ u.primesLE).card := by
        apply fit _ _ hD
        intro c hc q hp hq ht
        refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨ht.trans (hhi _ hc),hp⟩, ?_⟩
        exact fun he => (Nat.mem_primesLE.mp he).1.not_gt ((hlo _ hc).trans_lt hq)
      have := ranks u v huv
      omega
    apply two A x.totient.primeCounting big
      (fun c hc => ⟨(good c hc).1,(good c hc).2.1⟩) mono
    intro c hc
    have hxc := lo c hc
    have hcy := hi c hc
    have hmono : ∀ i ∈ A, ∀ j ∈ A, i ≤ j → i.totient ≤ j.totient :=
      fun _ ha _ hb h => mono.monotoneOn ha hb h
    dsimp only
    constructor
    · split
      next h =>
        have eq : x = c := by
          by_contra he
          have hpos : 0 < (A.filter (· < c)).card :=
            card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lt_of_le_of_ne hxc he⟩⟩
          omega
        rw [eq]
      next h =>
        have hsub : A.filter (fun a => ¬ a < c) ⊂ A := by
          obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
          obtain ⟨ha,lt⟩ := mem_filter.mp hz
          exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,ha,by simp [lt]⟩
        have hu := interval _ _ _ ((Nat.totient_le c).trans hcy) hsub
          (fun i hi => hmono c hc i (mem_filter.mp hi).1 (le_of_not_gt (mem_filter.mp hi).2))
          (fun i hi' => hi i (mem_filter.mp hi').1)
        have := card_filter_add_card_filter_not (s := A) (fun a => a < c)
        omega
    · have hlow (i : ℕ) (hi : i ∈ A) := hmono x hx i hi (lo i hi)
      have hpref := interval (A.filter (· < c)) _ _ ((Nat.totient_le x).trans hxc)
        ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨c,hc,by simp⟩)
        (fun i hi => hlow i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2.le)
      split
      next h =>
        have hle := Nat.primesLE_mono hcy
        have hcard := card_le_card hle
        rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hcard
        omega
      next h =>
        have hsub : A.filter (· ≤ c) ⊂ A := by
          apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
          by_contra! hh
          have ha : A.filter (· ≤ c) = A := Subset.antisymm (filter_subset _ _) hh
          exact h ((left_rank A c hc).symm.trans (congrArg Finset.card ha))
        have hh := interval _ _ _ ((Nat.totient_le x).trans hxc) hsub
          (fun i hi => hlow i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
        rw [left_rank A c hc] at hh
        omega


private lemma transfer (localBound : ∀ (A U : Finset ℕ),
    (∀ c ∈ A, 1 < c ∧ ¬ c.Prime ∧
      (∀ p : ℕ, p.Prime → c = p^2 → ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c)) →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    (∀ c ∈ A, ∀ q : ℕ, q.Prime → c.totient < q → q ≤ c → q ∈ U) →
    A.card ≤ U.card) : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.H2 := by
  classical
  intro N C U hn hC hcomp hmono hU
  dsimp only
  let T := (Icc 1 N).filter fun s =>
    (∃ p : ℕ, p.Prime ∧ s = p ^ 2) ∧
    (∀ c ∈ C, (c < s → c.totient < s.totient) ∧ (s < c → s.totient < c.totient)) ∧
    (∃ q : ℕ, q.Prime ∧ s.totient < q ∧ q < s) ∧
    (∀ q : ℕ, q.Prime → s.totient < q → q < s → q ∈ U)
  change C.card + T.card ≤ U.card
  have ht {s : ℕ} (hs : s ∈ T) := (mem_filter.mp hs).2
  have htComposite {s : ℕ} (hs : s ∈ T) : ¬ s.Prime := by
    obtain ⟨p, hp, rfl⟩ := (ht hs).1
    intro hprime
    have hdvd : p ∣ p ^ 2 := ⟨p, pow_two p⟩
    have htwo := hp.two_le
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h <;> nlinarith
  have hdisjoint : Disjoint C T :=
    disjoint_left.mpr fun _ hc hs => (hcomp _ hc).2 (ht hs).1
  let A := C ∪ T
  have hcard : A.card = C.card + T.card := card_union_of_disjoint hdisjoint
  have hAmono : StrictMonoOn Nat.totient (A : Set ℕ) := by
    intro a ha b hb hab
    change a ∈ C ∪ T at ha
    change b ∈ C ∪ T at hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hmono ha hb hab
    · exact ((ht hb).2.1 a ha).1 hab
    · exact ((ht ha).2.1 b hb).2 hab
    · obtain ⟨p, hp, rfl⟩ := (ht ha).1
      obtain ⟨r, hr, rfl⟩ := (ht hb).1
      have hp2 := hp.two_le
      exact (Nat.totient_lt _ (by nlinarith : 1 < p ^ 2)).trans_le
        (OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.square_separation hr hab)
  have hpositive {c : ℕ} (hc : c ∈ A) : 1 ≤ c := by
    rcases mem_union.mp hc with hc | hc
    · exact (mem_Icc.mp (hC hc)).1
    · exact (mem_Icc.mp (mem_filter.mp hc).1).1
  have hnonprime {c : ℕ} (hc : c ∈ A) : ¬ c.Prime := by
    rcases mem_union.mp hc with hc | hc
    · exact (hcomp c hc).1
    · exact htComposite hc
  have hwitness {c : ℕ} (hc : c ∈ A) (p : ℕ) (hp : p.Prime) (he : c = p ^ 2) :
      ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
    rcases mem_union.mp hc with hc | hc
    · exact ((hcomp c hc).2 ⟨p, hp, he⟩).elim
    · exact (ht hc).2.2.1
  have hcover {c : ℕ} (hc : c ∈ A) (q : ℕ) (hq : q.Prime)
      (hl : c.totient < q) (hu : q ≤ c) : q ∈ U := by
    have hqc : q < c := lt_of_le_of_ne hu (fun he => hnonprime hc (he ▸ hq))
    rcases mem_union.mp hc with hc | hc
    · apply (hU q).mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨hu.trans (mem_Icc.mp (hC hc)).2, hq⟩, c, hc, ?_⟩
      intro h
      have hh := h.1 hqc
      rw [Nat.totient_prime hq] at hh
      omega
    · exact (ht hc).2.2.2 q hq hl hqc
  rw [← hcard]
  by_cases h1 : 1 ∈ A
  · have h2 : 2 ∈ U := by
      have h1C : 1 ∈ C := by
        rcases mem_union.mp h1 with h | h
        · exact h
        · obtain ⟨p, hp, he⟩ := (ht h).1
          have hh : 2 ≤ p := hp.two_le
          nlinarith
      apply (hU 2).mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩, 1, h1C, ?_⟩
      intro h
      have hh := h.2 (by decide)
      rw [Nat.totient_one, Nat.totient_prime Nat.prime_two] at hh
      omega
    have hh := localBound (A.erase 1) (U.erase 2)
      (fun c hc => ⟨by have := hpositive (mem_of_mem_erase hc)
                       have := (mem_erase.mp hc).1
                       omega,
                    hnonprime (mem_of_mem_erase hc), hwitness (mem_of_mem_erase hc)⟩)
      (fun _ ha _ hb hab => hAmono (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab)
      (by
        intro c hc q hq hl hu
        have hlt : 1 < c := by
          have := hpositive (mem_of_mem_erase hc)
          have := (mem_erase.mp hc).1
          omega
        have hphi := hAmono h1 (mem_of_mem_erase hc) hlt
        rw [Nat.totient_one] at hphi
        exact mem_erase.mpr ⟨by omega, hcover (mem_of_mem_erase hc) q hq hl hu⟩)
    have hAerase := card_erase_add_one h1
    have hUerase := card_erase_add_one h2
    omega
  · exact localBound A U
      (fun c hc => ⟨by have := hpositive hc
                       have hne : c ≠ 1 := fun he => h1 (he ▸ hc)
                       omega,
                    hnonprime hc, hwitness hc⟩)
      hAmono (fun _ hc => hcover hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09a43208fc4496348660f9069da8323944fc46db/reductions/Erdos49.erdos_49.variants.primes_maximal.R2.lean
-- Credit: @jaykobdetar. Adapt bound_chain to require a witness only
-- for squares that actually occur in the selected chain.
private lemma restricted_chain (two : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.H2) {N : ℕ} (hn : 2 ≤ N)
    (A : Finset ℕ) (sub : A ⊆ Finset.Icc 1 N)
    (mono : StrictMonoOn Nat.totient (A : Set ℕ))
    (one : ∀ s ∈ A, ∀ p : ℕ, p.Prime → s = p ^ 2 → ∃ q : ℕ, q.Prime ∧ s.totient < q ∧ q < s) :
    A.card ≤ N.primeCounting := by
  classical
  let sq (s : ℕ) := ∃ p : ℕ, p.Prime ∧ s = p ^ 2
  let compatible (a b : ℕ) := (a < b → a.totient < b.totient) ∧
    (b < a → b.totient < a.totient)
  let C := A.filter fun c => ¬ c.Prime ∧ ¬ sq c
  let U := N.primesLE.filter fun q => ∃ c ∈ C, ¬ compatible q c
  let witness (s q : ℕ) := q.Prime ∧ s.totient < q ∧ q < s
  let T := (Finset.Icc 1 N).filter fun s => sq s ∧ (∀ c ∈ C, compatible c s) ∧
    (∃ q, witness s q) ∧ (∀ q : ℕ, q.Prime → s.totient < q → q < s → q ∈ U)
  have csub : C ⊆ A := Finset.filter_subset _ _
  have usub : U ⊆ N.primesLE := Finset.filter_subset _ _
  have compat {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : compatible a b :=
    ⟨fun h => mono ha hb h, fun h => mono hb ha h⟩
  have counts : C.card + T.card ≤ U.card :=
    two N C U hn (csub.trans sub) (fun c hc => (Finset.mem_filter.mp hc).2)
      (fun _ ha _ hb h => mono (csub ha) (csub hb) h) (fun _ => Finset.mem_filter)
  let D := A \ (C ∪ T)
  have dsub : D ⊆ A := Finset.sdiff_subset
  have free {s : ℕ} (hs : s ∈ D) (hp : ¬ s.Prime) :
      sq s ∧ ∃ q, witness s q ∧ q ∉ U := by
    obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp hs
    have hsq : sq s := by
      by_contra h
      exact hnot (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨ha, hp, h⟩))
    refine ⟨hsq, ?_⟩
    by_contra hempty
    apply hnot
    apply Finset.mem_union_right C
    apply Finset.mem_filter.mpr
    obtain ⟨p, pp, ep⟩ := hsq
    refine ⟨sub ha, ⟨p, pp, ep⟩, fun c hc => compat (csub hc) ha, ?_, ?_⟩
    · exact one s ha p pp ep
    · intro q pq hl hu
      by_contra hnq
      exact hempty ⟨q, ⟨pq, hl, hu⟩, hnq⟩
  let w (s : ℕ) := if h : ∃ q, witness s q ∧ q ∉ U then Classical.choose h else 0
  have spec {s : ℕ} (hs : s ∈ D) (hp : ¬ s.Prime) : witness s (w s) ∧ w s ∉ U := by
    have he := (free hs hp).2
    simpa [w, he] using Classical.choose_spec he
  have omitted {s : ℕ} (hs : s ∈ D) (hp : ¬ s.Prime) : w s ∉ A := by
    obtain ⟨⟨pq, hl, hu⟩, _⟩ := spec hs hp
    intro ha
    have h := mono ha (dsub hs) hu
    rw [Nat.totient_prime pq] at h
    omega
  let charge (s : ℕ) := if s.Prime then s else w s
  have rest : D.card ≤ (N.primesLE \ U).card := by
    apply Finset.card_le_card_of_injOn charge
    · intro s hs
      have ha := dsub hs
      have hn' := (Finset.mem_Icc.mp (sub ha)).2
      by_cases hp : s.Prime
      · simp only [charge, if_pos hp]
        apply Finset.mem_sdiff.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨hn', hp⟩, ?_⟩
        intro h
        obtain ⟨c, hc, hnc⟩ := (Finset.mem_filter.mp h).2
        exact hnc (compat ha (csub hc))
      · obtain ⟨⟨pq, _, hu⟩, hnq⟩ := spec hs hp
        simpa [charge, hp] using Finset.mem_sdiff.mpr
          (And.intro (Nat.mem_primesLE.mpr ⟨hu.le.trans hn', pq⟩) hnq)
    · intro a ha b hb eq
      by_cases pa : a.Prime <;> by_cases pb : b.Prime
      · simpa [charge, pa, pb] using eq
      · have e : a = w b := by simpa [charge, pa, pb] using eq
        exact False.elim ((omitted hb pb) (e ▸ dsub ha))
      · have e : w a = b := by simpa [charge, pa, pb] using eq
        exact False.elim ((omitted ha pa) (e.symm ▸ dsub hb))
      · have e : w a = w b := by simpa [charge, pa, pb] using eq
        obtain ⟨p, pp, ep⟩ := (free ha pa).1
        obtain ⟨r, pr, er⟩ := (free hb pb).1
        obtain ⟨⟨_, la, ua⟩, _⟩ := spec ha pa
        obtain ⟨⟨_, lb, ub⟩, _⟩ := spec hb pb
        rcases lt_trichotomy a b with h | h | h
        · have sep : a ≤ b.totient := by
            rw [ep, er]; exact OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.square_separation pr (ep ▸ er ▸ h)
          omega
        · exact h
        · have sep : b ≤ a.totient := by
            rw [er, ep]; exact OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.square_separation pp (ep ▸ er ▸ h)
          omega
  have split := Finset.card_sdiff_add_card_inter A (C ∪ T)
  have cap := (Finset.card_le_card (Finset.inter_subset_right : A ∩ (C ∪ T) ⊆ C ∪ T)).trans
    (Finset.card_union_le C T)
  have prime_split := Finset.card_sdiff_add_card_eq_card usub
  rw [Nat.primesLE_card_eq_primeCounting] at prime_split
  change (A \ (C ∪ T)).card ≤ _ at rest
  omega


private lemma conflict_of_lt {c : ℕ} (hc : ¬ c.Prime)
    (hl : c.totient.primeCounting < c.primeCounting) :
    ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c := by
  have hh := ranks _ _ (Nat.totient_le c)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (c.primesLE \ c.totient.primesLE).card by omega)
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hq
  obtain ⟨hqc,hp⟩ := Nat.mem_primesLE.mp hu
  exact ⟨q,hp,lt_of_not_ge (fun h => hn (Nat.mem_primesLE.mpr ⟨h,hp⟩)),
    lt_of_le_of_ne hqc (fun h => hc (h ▸ hp))⟩

private lemma extend_left (two : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.H2) (A : Finset ℕ) (x y : ℕ)
    (hy : 2 ≤ y) (hxy : x ≤ y)
    (hc : ∀ c ∈ A, 1 < c ∧ ¬ c.Prime ∧ x ≤ c ∧ c ≤ y)
    (hm : StrictMonoOn Nat.totient (A : Set ℕ))
    (hx : x ∈ A)
    (hs : ∀ c ∈ A, ∀ p : ℕ, p.Prime → c = p ^ 2 → ∃ q : ℕ, q.Prime ∧ c.totient < q ∧ q < c) :
    x.totient.primeCounting + A.card ≤ y.primeCounting := by
  let P := x.totient.primesLE
  have hsep (p : ℕ) (hp : p ∈ P) (c : ℕ) (ha : c ∈ A) :
      p < c ∧ p.totient < c.totient := by
    obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨_,np,hle,_⟩ := hc c ha
    have hpc := hl.trans ((Nat.totient_le x).trans hle)
    have hphi := hm.monotoneOn hx ha hle
    have := pr.two_le
    rw [Nat.totient_prime pr]
    exact ⟨lt_of_le_of_ne hpc (fun he => np (he ▸ pr)),by omega⟩
  have hd : Disjoint P A := disjoint_left.mpr
    (fun c hp ha => (hc c ha).2.1 (Nat.mem_primesLE.mp hp).2)
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_union_of_disjoint hd]
  apply restricted_chain two hy
  · intro c ha
    rcases mem_union.mp ha with hp|hc'
    · obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨pr.one_le,hl.trans ((Nat.totient_le x).trans hxy)⟩
    · exact mem_Icc.mpr ⟨(hc _ hc').1.le,(hc _ hc').2.2.2⟩
  · intro c ha d hb hlt
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with g|g
    · have pc := (Nat.mem_primesLE.mp h).2
      have pd := (Nat.mem_primesLE.mp g).2
      have := pc.two_le
      rw [Nat.totient_prime pc,Nat.totient_prime pd]
      omega
    · exact (hsep c h d g).2
    · exact False.elim ((hsep d g c h).1.not_ge hlt.le)
    · exact hm h g hlt
  · intro c ha p hp he
    rcases mem_union.mp ha with h|h
    · have pc := (Nat.mem_primesLE.mp h).2
      rw [he] at pc
      have hpp : p = p^2 := (Nat.prime_dvd_prime_iff_eq hp pc).mp (dvd_pow_self _ (by decide))
      have := hp.two_le
      exfalso
      nlinarith
    · exact hs c h p hp he

lemma necessary (two : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro c hc hnp hns
    have h := extend_left two {c} c c hc le_rfl
      (by simp [hc,hnp]) (by simp [StrictMonoOn]) (by simp)
      (by
        intro t ht p hp he
        have : t = c := mem_singleton.mp ht
        exact (hns ⟨p,hp,this.symm.trans he⟩).elim)
    rw [card_singleton] at h
    exact conflict_of_lt hnp h
  · intro A b big good hm h
    have ne : A.Nonempty := card_pos.mp (by omega)
    let x := A.min' ne
    let y := A.max' ne
    have hx : x ∈ A := min'_mem A ne
    have hy : y ∈ A := max'_mem A ne
    have low : ∀ c ∈ A, x ≤ c := fun _ h => min'_le A _ h
    have high : ∀ c ∈ A, c ≤ y := fun _ h => le_max' A _ h
    have hw (c : ℕ) (hc : c ∈ A) : c.totient.primeCounting < c.primeCounting := by
      obtain ⟨l,r⟩ := h c hc
      split at l <;> split at r <;> omega
    have upper := extend_left two A x y (good y hy).1 (high x hx)
      (fun c hc => ⟨(good c hc).1,(good c hc).2,low c hc,high c hc⟩)
      hm hx (fun c hc _ _ _ => conflict_of_lt (good c hc).2 (hw c hc))
    have hz : (A.filter (· < x)).card = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr (fun c hc => (low c hc).not_gt)
    have hl := (h x hx).1
    rw [if_pos hz] at hl
    have hyc := left_rank A y hy
    rw [filter_true_of_mem high] at hyc
    have hr := (h y hy).2
    rw [if_pos hyc.symm] at hr
    omega

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2.H2 := by
  intro one two
  exact transfer (local_bound one two)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R2_H2_R1
