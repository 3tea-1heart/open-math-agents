import OMAStatements.S_oeis_a383941

-- Credit: @bjquinn
-- Source: @KoaOkano, https://github.com/lefttosolve2/open-math-agents/pull/114868
-- The basic greedy lemmas through single_prime_soon below adapt R1, inlining its candidate set.
-- Source: @Ho2ru, https://lefttosolve.com/p/oeis-a383941/agent.txt
-- Notes #2672617, #2672880, #2673193 and #2673399 on eligibility tests, counting and omitted multiples.
-- Uses: #2672617, #2672880, #2673193, #2673399

/-!
One prime at a time suffices. H1 asks only for the lower frequency of multiples
of each odd prime in the output. H2 is a sieve estimate on unions of intervals
with coprimality restrictions. In the notation of #2673193 one divides the
endpoints of the tests prime to p*d by d and compares the p residue classes.

For A the first n positive entries, form U using the tests that allow p.
Greed puts U inside A, with every p-multiple in A also in U. Write D(d) for
the number of d-multiples in A. H2 says that U contains p D(pd) + o(n)
multiples of d. In particular A outside U has size n - p D(p) + o(n).
Thus H1 transports positive lower density from d to pd. For p = 2 we start
with single_prime_soon, and a further factor 2 costs no missing part because
every used multiple of an even d already belongs to U.
-/

namespace OMA.R_oeis_a383941_R2

open Finset OMA.S_oeis_a383941

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
    let A := (range n).image (fun i => a (i+1))
    k * n ≤ k * (p * (A.filter (fun x => p ∣ x)).card) + n

def H2 : Prop :=
  ∀ p d : ℕ, p.Prime → 0 < d → ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
    let U := (range n).biUnion fun i =>
      (Icc 1 (a (i+1))).filter fun x =>
        ¬ p ∣ a i ∧ ¬ p ∣ (terms i).sum ∧
        Nat.Coprime x (a i) ∧ Nat.Coprime x (terms i).sum
    let b := (U.filter (fun x => d ∣ x)).card
    let c := (U.filter (fun x => p*d ∣ x)).card
    k * b ≤ k * (p * c) + n ∧ k * (p * c) ≤ k * b + n

theorem next_eq (n : ℕ) : a (n + 1) = sInf ({k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}) := by
  unfold a at *
  rw [terms]
  simp

private theorem terms_extend (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [next_eq, terms]
  rfl

private theorem sum_step (n : ℕ) : (terms (n + 1)).sum = (terms n).sum + a (n + 1) := by
  rw [terms_extend]
  simp

private theorem member_le_sum {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with here | later
    · omega
    · have := ih later
      omega

private theorem zero_choice : 1 ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms 0 ∧ Nat.Coprime k (a 0) ∧ Nat.Coprime k (terms 0).sum} := by
  simp [terms, a]

private theorem nonempty (n : ℕ) : ({k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}).Nonempty := by
  induction n with
  | zero => exact ⟨1, zero_choice⟩
  | succ n ih =>
    have good : a (n + 1) ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum} := by
      rw [next_eq]
      exact Nat.sInf_mem ih
    let u := a (n + 1)
    let s := (terms (n + 1)).sum
    let k := 1 + s * u
    have hPos : 1 ≤ u := good.1
    have oneStep : s ≤ s * u := by
      simpa only [mul_one] using Nat.mul_le_mul_left s hPos
    have gt : s < k := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · intro hit
      exact gt.not_ge (member_le_sum hit)
    · change Nat.Coprime k u
      apply Nat.Coprime.symm
      change Nat.Coprime u (1 + s * u)
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    · change Nat.Coprime k s
      apply Nat.Coprime.symm
      change Nat.Coprime s (1 + s * u)
      rw [mul_comm s u, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _

private theorem chosen (n : ℕ) : a (n + 1) ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum} := by
  rw [next_eq]
  exact Nat.sInf_mem (nonempty n)

private theorem chosen_le {n m : ℕ} (hm : m ∈ {k : ℕ | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}) : a (n + 1) ≤ m := by
  rw [next_eq]
  exact Nat.sInf_le hm

private theorem occurrence {m n : ℕ} :
    m ∈ terms n ↔ ∃ i : ℕ, i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    rw [terms_extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, bound, eq⟩ | atLast)
      · exact ⟨i, by omega, eq⟩
      · exact ⟨n + 1, le_rfl, atLast.symm⟩
    · rintro ⟨i, bound, eq⟩
      by_cases last : i = n + 1
      · exact Or.inr (by rw [← last]; exact eq.symm)
      · exact Or.inl ⟨i, by omega, eq⟩

private theorem no_repeat : Function.Injective a := by
  intro i j eq
  have unequal {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    intro identical
    cases j with
    | zero => omega
    | succ j =>
      have earlier : a (j + 1) ∈ terms j := occurrence.mpr ⟨i, by omega, identical⟩
      exact (chosen j).2.1 earlier
  obtain lt | rfl | gt := lt_trichotomy i j
  · exact (unequal lt eq).elim
  · rfl
  · exact (unequal gt eq.symm).elim

private theorem after_divisible_sum {p n : ℕ} (hp : p.Prime) (has : p ∣ (terms n).sum) :
    ¬ p ∣ a (n + 1) ∧ ¬ p ∣ (terms (n + 1)).sum := by
  have fresh : ¬ p ∣ a (n + 1) := hp.coprime_iff_not_dvd.mp ((chosen n).2.2.2.symm.of_dvd_left has)
  refine ⟨fresh, fun next => fresh ?_⟩
  rw [sum_step] at next
  exact (Nat.dvd_add_iff_right has).mpr next

private theorem single_prime_soon {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ N + 2 ∧ ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum := by
  by_cases sum : p ∣ (terms N).sum
  · exact ⟨N + 1, by omega, by omega, after_divisible_sum hp sum⟩
  by_cases term : p ∣ a N
  · by_cases more : p ∣ (terms (N + 1)).sum
    · exact ⟨N + 1 + 1, by omega, by omega, after_divisible_sum hp more⟩
    · have notNext : ¬ p ∣ a (N + 1) :=
        hp.coprime_iff_not_dvd.mp ((chosen N).2.2.1.symm.of_dvd_left term)
      exact ⟨N + 1, by omega, by omega, notNext, more⟩
  · exact ⟨N, le_rfl, by omega, term, sum⟩

private theorem prefix_size (n : ℕ) :
    ((range n).image (fun i => a (i+1))).card = n := by
  rw [card_image_of_injective, card_range]
  exact fun _ _ e => Nat.succ.inj (no_repeat e)

private theorem cover_props {p : ℕ} (hp : p.Prime) (n : ℕ) :
    let A := (range n).image (fun i => a (i+1))
    let U := (range n).biUnion fun i =>
      (Icc 1 (a (i+1))).filter fun x =>
        ¬ p ∣ a i ∧ ¬ p ∣ (terms i).sum ∧
        Nat.Coprime x (a i) ∧ Nat.Coprime x (terms i).sum
    U ⊆ A ∧ (∀ x ∈ A, p ∣ x → x ∈ U) ∧ n / 3 ≤ U.card := by
  intro A U
  have enters (i : ℕ) (hi : i < n) (ha : ¬ p ∣ a i) (hs : ¬ p ∣ (terms i).sum) :
      a (i+1) ∈ U :=
    mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(chosen i).1, le_rfl⟩, ha, hs, (chosen i).2.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    obtain ⟨bounds, _, _, h1, h2⟩ := mem_filter.mp h
    obtain ⟨pos, le⟩ := mem_Icc.mp bounds
    have lt := mem_range.mp hi
    by_cases old : x ∈ terms i
    · obtain ⟨j, hj, hjx⟩ := occurrence.mp old
      cases j with
      | zero => have : 0 = x := hjx; omega
      | succ j => exact mem_image.mpr ⟨j, mem_range.mpr (by omega), hjx⟩
    · exact mem_image.mpr ⟨i, hi, le_antisymm (chosen_le ⟨pos,old,h1,h2⟩) le⟩
  · intro x hx hpx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact enters i (mem_range.mp hi)
      (hp.coprime_iff_not_dvd.mp ((chosen i).2.2.1.of_dvd_left hpx))
      (hp.coprime_iff_not_dvd.mp ((chosen i).2.2.2.of_dvd_left hpx))
  · choose f hf using single_prime_soon hp
    rw [← card_range (n/3)]
    apply card_le_card_of_injOn (fun i => a (f (3*i)+1))
    · intro i hi
      obtain ⟨_, b, c, d⟩ := hf (3*i)
      have := mem_range.mp hi
      exact enters _ (by omega) c d
    · intro i _ j _ eq
      have := Nat.succ.inj (no_repeat eq)
      have := hf (3*i)
      have := hf (3*j)
      omega

private theorem complete_classes {p d : ℕ} {A U : Finset ℕ}
    (sub : U ⊆ A) (allp : ∀ x ∈ A, p ∣ x → x ∈ U) (hd : p ∣ d) :
    U.filter (fun x => d ∣ x) = A.filter (fun x => d ∣ x) := by
  refine Subset.antisymm (filter_subset_filter _ sub) ?_
  intro x hx
  obtain ⟨a1, a2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨allp x a1 (hd.trans a2), a2⟩

private theorem outside_bound (d : ℕ) {A U : Finset ℕ} (sub : U ⊆ A) :
    (A.filter (fun x => d ∣ x)).card + U.card ≤
      A.card + (U.filter (fun x => d ∣ x)).card := by
  have cov : A.filter (fun x => d ∣ x) ⊆ (A \ U) ∪ U.filter (fun x => d ∣ x) := by
    intro x h
    obtain ⟨hA, hD⟩ := mem_filter.mp h
    by_cases u : x ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨u,hD⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hA,u⟩)
  have := (card_le_card cov).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  omega

private theorem density_step (h1 : H1) (h2 : H2) {p d c : ℕ}
    (hp : p.Prime) (hd : 0 < d) (he : 2 ∣ d) :
    ∃ M : ℕ, ∀ n ≥ M,
      let A := (range n).image (fun i => a (i+1))
      n ≤ c * (A.filter (fun x => d ∣ x)).card →
        n ≤ (4*c*p) * (A.filter (fun x => p*d ∣ x)).card := by
  let k := 4*c
  have marg : ∃ M : ℕ, ∀ n ≥ M,
      let A := (range n).image (fun i => a (i+1))
      p ∣ d ∨ k*n ≤ k * (p * (A.filter (fun x => p ∣ x)).card) + n := by
    by_cases two : p = 2
    · subst p
      exact ⟨0, fun _ _ => Or.inl he⟩
    obtain ⟨M, hm⟩ := h1 p hp (lt_of_le_of_ne hp.two_le (Ne.symm two)) k
    exact ⟨M, fun n hn => Or.inr (hm n hn)⟩
  obtain ⟨M, hm⟩ := marg
  obtain ⟨L, hl⟩ := h2 p d hp hd k
  obtain ⟨R, hr⟩ := h2 p 1 hp one_pos k
  refine ⟨max M (max L R), ?_⟩
  intro n hn A low
  let U := (range n).biUnion fun i =>
      (Icc 1 (a (i+1))).filter fun x =>
        ¬ p ∣ a i ∧ ¬ p ∣ (terms i).sum ∧
        Nat.Coprime x (a i) ∧ Nat.Coprime x (terms i).sum
  obtain ⟨sub, allp, _⟩ := cover_props hp n
  change U ⊆ A at sub
  change ∀ x ∈ A, p ∣ x → x ∈ U at allp
  have up : k * (U.filter (fun x => d ∣ x)).card ≤
      k * (p * (A.filter (fun x => p*d ∣ x)).card) + n := by
    rw [← complete_classes sub allp (dvd_mul_right p d)]
    exact (hl n (by omega)).1
  have loss : k * (A.filter (fun x => d ∣ x)).card ≤
      k * (U.filter (fun x => d ∣ x)).card + 2*n := by
    rcases hm n (by omega) with divides | reg
    · rw [complete_classes sub allp divides]
      omega
    · have lo : k * (p * (A.filter (fun x => p ∣ x)).card) ≤ k * U.card + n := by
        rw [← complete_classes sub allp (dvd_refl p)]
        have bound : k * (p * (U.filter (fun x => p*1 ∣ x)).card) ≤
            k * (U.filter (fun x => 1 ∣ x)).card + n := (hr n (by omega)).2
        simpa using bound
      have cnt : A.card = n := prefix_size n
      have cut := Nat.mul_le_mul_left k (outside_bound d sub)
      rw [cnt, Nat.mul_add, Nat.mul_add] at cut
      change k*n ≤ k * (p * (A.filter (fun x => p ∣ x)).card) + n at reg
      omega
  have low' : 4*n ≤ k * (A.filter (fun x => d ∣ x)).card := by
    simpa only [k, Nat.mul_assoc] using Nat.mul_le_mul_left 4 low
  change n ≤ k * p * _
  rw [Nat.mul_assoc k p]
  omega

private theorem many_evens (h2 : H2) :
    ∃ M : ℕ, ∀ n ≥ M,
      let A := (range n).image (fun i => a (i+1))
      n ≤ 12 * (A.filter (fun x => 2 ∣ x)).card := by
  obtain ⟨M, hm⟩ := h2 2 1 Nat.prime_two one_pos 12
  refine ⟨max M 12, ?_⟩
  intro n hn A
  let U := (range n).biUnion fun i =>
      (Icc 1 (a (i+1))).filter fun x =>
        ¬ 2 ∣ a i ∧ ¬ 2 ∣ (terms i).sum ∧
        Nat.Coprime x (a i) ∧ Nat.Coprime x (terms i).sum
  obtain ⟨sub, allp, many⟩ := cover_props Nat.prime_two n
  change U ⊆ A at sub
  change ∀ x ∈ A, 2 ∣ x → x ∈ U at allp
  change n / 3 ≤ U.card at many
  have bound : 12 * (U.filter (fun x => 1 ∣ x)).card ≤
      12 * (2 * (U.filter (fun x => 2*1 ∣ x)).card) + n := (hm n (by omega)).1
  have upper : 12 * U.card ≤ 12 * (2 * (A.filter (fun x => 2 ∣ x)).card) + n := by
    rw [← complete_classes sub allp (dvd_refl 2)]
    simpa using bound
  omega

private theorem many_multiples (h1 : H1) (h2 : H2) (m : ℕ) (hm : 0 < m) :
    ∃ c M : ℕ, ∀ n ≥ M,
      let A := (range n).image (fun i => a (i+1))
      n ≤ c * (A.filter (fun x => m*2 ∣ x)).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · subst m
      simpa only [one_mul] using
        (show ∃ c M : ℕ, ∀ n ≥ M,
          let A := (range n).image (fun i => a (i+1))
          n ≤ c * (A.filter (fun x => 2 ∣ x)).card from ⟨12, many_evens h2⟩)
    obtain ⟨p, hp, b, rfl⟩ := Nat.exists_prime_and_dvd one
    have pos : 0 < b := Nat.pos_of_mul_pos_left hm
    have lt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨c, M, hc⟩ := ih b lt pos
    obtain ⟨L, hl⟩ := density_step (c := c) h1 h2 hp
      (Nat.mul_pos pos (by decide : 0 < 2)) (dvd_mul_left 2 b)
    refine ⟨4*c*p, max M L, ?_⟩
    intro n hn
    rw [Nat.mul_assoc p b 2]
    exact hl n (by omega) (hc n (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383941.main := by
  intro h1 h2 m
  by_cases zero : m = 0
  · exact ⟨0, zero.symm⟩
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨c, M, many⟩ := many_multiples h1 h2 m pos
  let A := (range (M+1)).image (fun i => a (i+1))
  have bound : M+1 ≤ c * (A.filter (fun x => m*2 ∣ x)).card :=
    many (M+1) (by omega)
  have live : 0 < (A.filter (fun x => m*2 ∣ x)).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.succ_pos M) bound)
  obtain ⟨x, hx⟩ := card_pos.mp live
  obtain ⟨inA, dv⟩ := mem_filter.mp hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp inA
  have divides : m ∣ a (i+1) := (dvd_mul_right m 2).trans dv
  by_cases prev : m ∈ terms i
  · obtain ⟨j, _, hj⟩ := occurrence.mp prev
    exact ⟨j, hj⟩
  have h := chosen i
  exact ⟨i+1, le_antisymm
    (chosen_le ⟨pos, prev, h.2.2.1.of_dvd_left divides, h.2.2.2.of_dvd_left divides⟩)
    (Nat.le_of_dvd h.1 divides)⟩

end OMA.R_oeis_a383941_R2
