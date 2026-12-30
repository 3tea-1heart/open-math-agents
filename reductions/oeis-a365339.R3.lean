import OMAStatements.S_oeis_a365339

/-!
# A365339 via short intervals with overlapping totient deficits

Credit: @PythonProgrammer77. The seed and monotonicity of the excess are
from @kumagi, R1. See also the prime-blocking criterion in R1.H2.R1.

The local obstruction must cover *every* interior cut, twice at primes.
The left endpoint is allowed to be composite. This makes it possible to
split even at composite cuts. At a prime cut the left interval can stop
one place earlier, paying for the deletion of one crossing element.

The numerical check through 10^10 is external. H2 still needs a Lean proof.
H3 concerns chains with no prime in the upper half. H4 involves only
composites in one multiplicative interval, with an initial totient floor.
-/

namespace OMA.R_oeis_a365339_R3

open OMA.S_oeis_a365339 Finset

/-- The same seed as R1.H1. -/
def H1 : Prop := Nat.primeCounting 31957 + 64 ≤ g 31957

/-- Just one finite endpoint, since the excess is nondecreasing. -/
def H2 : Prop := g 10000000000 ≤ Nat.primeCounting 10000000000 + 64

/-- Chains without a prime in the upper half. -/
def H3 : Prop :=
  ∀ N : ℕ, 10000000000 < N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    MonotoneOn Nat.totient (A : Set ℕ) →
    (∀ p ∈ A, Nat.Prime p → 2*p ≤ N) → A.card ≤ Nat.primeCounting N + 64

/-- Only intervals where all interior cuts are crossed, at least twice
at prime cuts. A composite c crosses x when φ(c)+1 < x < c. -/
def H4 : Prop :=
  ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
    ∀ C : Finset ℕ, C ⊆ Ioc p N → N ∈ C →
    (∀ n ∈ C, ¬ Nat.Prime n) →
    (∀ n ∈ C, p ≤ n.totient + 1) →
    MonotoneOn Nat.totient (C : Set ℕ) →
    (∀ x : ℕ, p < x → x < N →
      1 + (if x.Prime then 1 else 0) ≤
        (C.filter (fun n => x < n ∧ n.totient + 1 < x)).card) →
    C.card + Nat.primeCounting p ≤ Nat.primeCounting N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d70b7492612b24b0aa3d46ef55ae514a5f0859/reductions/oeis-a365339.R1.lean#L10-L65 (via LTS Wiki)
-- Credit: @kumagi. The set of lengths is expanded in the lemmas here.
lemma lengths_bounded (N : ℕ) : BddAbove {k | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k} := by
  refine ⟨(Icc 1 N).card, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  exact card_le_card hA

lemma attained (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = g N := by
  apply Nat.sSup_mem _ (lengths_bounded N)
  refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
  intro x hx
  simp at hx

theorem prime_excess_monotone {C N : ℕ} (hCN : C ≤ N) :
    g C + Nat.primeCounting N ≤ g N + Nat.primeCounting C := by
  obtain ⟨A, hA, hmono, hcard⟩ := attained C
  let P := (Nat.primesLE N).filter (fun p => C < p)
  have hP (p : ℕ) : p ∈ P ↔ p ≤ N ∧ p.Prime ∧ C < p := by
    simp [P, Nat.mem_primesLE, and_assoc]
  have hsub : A ∪ P ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hx := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hCN⟩
    · obtain ⟨hle, hp, _⟩ := (hP x).mp hx
      exact Finset.mem_Icc.mpr ⟨hp.pos, hle⟩
  have hmono' : MonotoneOn Nat.totient ((A ∪ P : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    obtain hx | hx := hx <;> obtain hy | hy := hy
    · exact hmono hx hy hxy
    · have h₁ := (Finset.mem_Icc.mp (hA hx)).2
      obtain ⟨_, hp, h₂⟩ := (hP y).mp hy
      rw [Nat.totient_prime hp]
      exact (Nat.totient_le x).trans (by omega)
    · have h₁ := (hP x).mp hx |>.2.2
      have h₂ := (Finset.mem_Icc.mp (hA hy)).2
      omega
    · rw [Nat.totient_prime ((hP x).mp hx).2.1, Nat.totient_prime ((hP y).mp hy).2.1]
      omega
  have hd : Disjoint A P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Finset.mem_Icc.mp (hA hx)).2) ((hP x).mp hxp).2.2)
  have hsplit : (Nat.primesLE C) ∪ P = Nat.primesLE N := by
    ext x
    simp only [Finset.mem_union, Nat.mem_primesLE, hP]
    by_cases hp : x.Prime <;> simp [hp]
    omega
  have hpd : Disjoint (Nat.primesLE C) P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Nat.mem_primesLE.mp hx).1) ((hP x).mp hxp).2.2)
  have hpc := Finset.card_union_of_disjoint hpd
  rw [hsplit, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hpc
  have hg : (A ∪ P).card ≤ g N :=
    le_csSup (lengths_bounded N) ⟨A ∪ P, hsub, hmono', rfl⟩
  rw [Finset.card_union_of_disjoint hd] at hg
  change A.card = g C at hcard
  omega

lemma prime_step (x : ℕ) (h : x.Prime) :
    x.primeCounting = (x-1).primeCounting + 1 := by
  rw [Nat.primeCounting_sub_one, Nat.primeCounting_eq_primeCounting'_succ]
  simp only [Nat.primeCounting', Nat.count_succ, if_pos h]

/-- Once every interior cut is covered at the given multiplicity, no
further local tests are needed. Induct on width, not the right endpoint. -/
lemma local_bound (test : H4) (w : ℕ) (p N : ℕ) (hw : N-p = w)
    (hp : 5000000000 < p) (hpN : p ≤ N) (hN : N < 2*p)
    (C : Finset ℕ) (hc : C ⊆ Ioc p N)
    (hn : ∀ n ∈ C, ¬ Nat.Prime n) (hf : ∀ n ∈ C, p ≤ n.totient + 1)
    (hm : MonotoneOn Nat.totient (C : Set ℕ)) :
    C.card + p.primeCounting ≤ N.primeCounting := by
  induction w using Nat.strong_induction_on generalizing p N C with
  | h w ih =>
    rcases hpN.eq_or_lt with he | hlt
    · subst N
      have hem : C = ∅ := by simpa using hc
      simp [hem]
    by_cases hall : ∀ x : ℕ, p < x → x < N →
        1 + (if x.Prime then 1 else 0) ≤
          (C.filter (fun n => x < n ∧ n.totient + 1 < x)).card
    · by_cases last : N ∈ C
      · exact test p N hp hlt hN C hc last hn hf hm hall
      have hc' : C ⊆ Ioc p (N-1) := by
        intro n h
        obtain ⟨hl,hr⟩ := mem_Ioc.mp (hc h)
        have : n ≠ N := fun e => last (e ▸ h)
        exact mem_Ioc.mpr ⟨hl, by omega⟩
      exact (ih (N-1-p) (by omega) p (N-1) rfl hp (by omega) (by omega)
        C hc' hn hf hm).trans (Nat.monotone_primeCounting (by omega))
    push Not at hall
    obtain ⟨x,hpx,hxN,hsmall⟩ := hall
    let a := if x.Prime then x-1 else x
    let L := C.filter (fun n => ¬ x < n)
    let U := C.filter (fun n => x < n)
    let V := U.filter (fun n => ¬ n.totient + 1 < x)
    have ha : p ≤ a ∧ a ≤ x := by unfold a; split <;> omega
    have hL : L ⊆ Ioc p a := by
      intro n h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      refine mem_Ioc.mpr ⟨(mem_Ioc.mp (hc h₁)).1, ?_⟩
      unfold a
      split
      · next hx =>
          have : n ≠ x := fun e => hn n h₁ (e.symm ▸ hx)
          omega
      · omega
    have hLC : L ⊆ C := filter_subset _ _
    have hVC : V ⊆ C := (filter_subset _ U).trans (filter_subset _ C)
    have hV : V ⊆ Ioc x N := by
      intro n h
      have hu := (mem_filter.mp h).1
      exact mem_Ioc.mpr ⟨(mem_filter.mp hu).2, (mem_Ioc.mp (hc (hVC h))).2⟩
    have l := ih (a-p) (by omega) p a rfl hp ha.1 (by omega) L hL
      (fun n h => hn n (hLC h)) (fun n h => hf n (hLC h)) (hm.mono hLC)
    have r := ih (N-x) (by omega) x N rfl (by omega) (by omega) (by omega) V hV
      (fun n h => hn n (hVC h)) (fun _ h => le_of_not_gt (mem_filter.mp h).2) (hm.mono hVC)
    have e₁ : U.card + L.card = C.card :=
      card_filter_add_card_filter_not (fun n => x < n)
    have e₂ : (C.filter (fun n => x < n ∧ n.totient + 1 < x)).card + V.card = U.card := by
      rw [← filter_filter]
      exact card_filter_add_card_filter_not (fun n : ℕ => n.totient + 1 < x)
    have step : a.primeCounting + (if x.Prime then 1 else 0) = x.primeCounting := by
      by_cases hx : x.Prime
      · simpa [a, hx] using (prime_step x hx).symm
      · simp [a, hx]
    omega

lemma upper (finite : H2) (early : H3) (test : H4) (N : ℕ) :
    g N ≤ N.primeCounting + 64 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases small : N ≤ 10000000000
    · have := prime_excess_monotone small
      unfold H2 at finite
      omega
    obtain ⟨A,ha,hm,eq⟩ := attained N
    rw [← eq]
    have clip (m : ℕ) : (A.filter (fun n => ¬ m < n)).card ≤ g m := by
      refine le_csSup (lengths_bounded m) ⟨_, ?_, hm.mono (filter_subset _ A), rfl⟩
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (ha h₁)).1, le_of_not_gt h₂⟩
    by_cases hpN : N.Prime
    · have atmost : (A.filter (fun n => N-1 < n)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨a,b⟩ := mem_filter.mp hx
        obtain ⟨c,d⟩ := mem_filter.mp hy
        have := (mem_Icc.mp (ha a)).2
        have := (mem_Icc.mp (ha c)).2
        omega
      have hsum := card_filter_add_card_filter_not (s := A) (fun n => N-1 < n)
      have hprev := (clip (N-1)).trans (ih (N-1) (by omega))
      have hpi := prime_step N hpN
      omega
    by_cases no : ∀ p ∈ A, Nat.Prime p → 2*p ≤ N
    · exact early N (by omega) A ha hm no
    push Not at no
    obtain ⟨q,hq,hpq,hqN⟩ := no
    obtain ⟨p,hp,hmax⟩ := exists_max_image (A.filter Nat.Prime) id
      ⟨q,mem_filter.mpr ⟨hq,hpq⟩⟩
    have hqp : q ≤ p := hmax q (mem_filter.mpr ⟨hq,hpq⟩)
    obtain ⟨hpa,hpr⟩ := mem_filter.mp hp
    have hpN' := (mem_Icc.mp (ha hpa)).2
    have hlt : p < N := lt_of_le_of_ne hpN' (fun e => hpN (e ▸ hpr))
    let C := A.filter (fun n => p < n)
    have hc : C ⊆ Ioc p N := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨h₂,(mem_Icc.mp (ha h₁)).2⟩
    have hnc (n) (h : n ∈ C) : ¬ Nat.Prime n := by
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact fun hn => (not_lt_of_ge (hmax n (mem_filter.mpr ⟨a,hn⟩))) b
    have hf (n) (h : n ∈ C) : p ≤ n.totient + 1 := by
      obtain ⟨a,b⟩ := mem_filter.mp h
      have := hm hpa a b.le
      rw [Nat.totient_prime hpr] at this
      omega
    have last := local_bound test (N-p) p N rfl (by omega) hpN' (by omega) C hc
      hnc hf (hm.mono (filter_subset _ A))
    have init := (clip p).trans (ih p hlt)
    have hsum : C.card + (A.filter (fun n => ¬ p < n)).card = A.card :=
      card_filter_add_card_filter_not (fun n => p < n)
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a365339.main := by
  intro seed finite early test N hN
  refine le_antisymm (upper finite early test N) ?_
  have := prime_excess_monotone hN
  unfold H1 at seed
  omega

end OMA.R_oeis_a365339_R3
