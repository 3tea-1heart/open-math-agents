import OMAReductions.R_Erdos467_erdos_467_R1

-- Reduction Erdos467.erdos_467.R1.H2.R1 of step Erdos467.erdos_467.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos467_erdos_467_R1_H2_R1

open Finset Filter Erdos467
open scoped Classical

/- Combine two estimates with different roles. A shift of a reduced
   residue system describes the rows missed by the primes 1 mod 3.
   At a minimizing shift, join two such rows if their difference is a
   tail prime. Two edges conflict if they share a row or a prime.

   If E edges have C ordered conflicts (including the diagonal), greedy
   minimum-degree deletion gives at least E^2/C compatible edges. Each
   such edge saves one tail prime over the cost of two individual repairs.
   Thus a surplus of floor(T/128) survivors above T available tail primes
   and a reserve of floor(T/128) are both paid for by T/64 savings.
   These are sufficient estimates only. The converse capacity bound below
   does not assume either estimate or fix the parameters of the cover. -/

private lemma add_square {m c y d : ℕ} (h : y^2 ≤ m*c) :
    (y+d)^2 ≤ (m+1)*(c+d^2) := by
  have g : 2*y*d ≤ c+m*d^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have aux : 2*c*(m*d^2) ≤ c^2+(m*d^2)^2 := by
      exact_mod_cast (show 2*(c:ℤ)*(m*d^2) ≤ (c:ℤ)^2+(m*d^2:ℤ)^2 by
        nlinarith [sq_nonneg ((c:ℤ) - m*d^2)])
    nlinarith only [Nat.mul_le_mul_right (4*d^2) h, aux]
  nlinarith only [h,g]

-- Delete the least-degree vertex and its closed neighbourhood. At
-- degree d this removes at least d^2 ordered conflicts.
private lemma packing {α : Type} [DecidableEq α] (R : α → α → Prop)
    [DecidableRel R] (refl : ∀ a, R a a) (symm : ∀ a b, R a b → R b a)
    (E : Finset α) :
    ∃ M ⊆ E, (∀ a ∈ M, ∀ b ∈ M, R a b → a = b) ∧
      E.card^2 ≤ M.card * (∑ a ∈ E, (E.filter (R a)).card) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅, by simp⟩
    let deg (a : α) := (E.filter (R a)).card
    obtain ⟨a,ha,lo⟩ := exists_min_image E deg h
    let N := E.filter (R a)
    let F := E \ N
    have na : a ∈ N := mem_filter.mpr ⟨ha,refl a⟩
    have ns : N ⊆ E := filter_subset _ _
    have fs : F ⊆ E := sdiff_subset
    have nf (u) (hu : u ∈ F) : ¬ R a u := by
      exact fun hu' => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨fs hu,hu'⟩)
    have ss : F ⊂ E :=
      ⟨fs,fun h => (mem_sdiff.mp (h ha)).2 na⟩
    obtain ⟨M,ms,ind,bd⟩ := ih F ss
    refine ⟨insert a M, insert_subset ha (ms.trans fs), ?_, ?_⟩
    · intro b hb c hc r
      rcases mem_insert.mp hb with h₁|h₁ <;> rcases mem_insert.mp hc with h₂|h₂
      · exact h₁.trans h₂.symm
      · subst b; exact (nf _ (ms h₂) r).elim
      · subst c; exact (nf _ (ms h₁) (symm _ _ r)).elim
      · exact ind b h₁ c h₂ r
    have hsum : (∑ u ∈ F, (F.filter (R u)).card) + N.card^2 ≤ ∑ u ∈ E, deg u := by
      have e : (∑ u ∈ F, deg u) + (∑ u ∈ N, deg u) = ∑ u ∈ E, deg u :=
        sum_sdiff ns
      apply le_trans _ e.le
      apply Nat.add_le_add
      · exact sum_le_sum fun u _ => card_le_card (filter_subset_filter (R u) fs)
      · calc
          _ = ∑ _ ∈ N, deg a := by rw [sum_const,smul_eq_mul,sq]
          _ ≤ _ := sum_le_sum fun u hu => lo u (ns hu)
    have an : a ∉ M := fun ha => nf a (ms ha) (refl a)
    rw [card_insert_of_notMem an, ← card_sdiff_add_card_eq_card ns]
    exact (add_square bd).trans (Nat.mul_le_mul_left _ hsum)

private lemma residue_flip {p : ℕ} (hp : p.Prime) (a n : ℕ) :
    n % p = (p - a % p) % p ↔ p ∣ n + a := by
  have h : p - a%p + a ≡ 0 [MOD p] := by
    have m : a ≡ a%p [MOD p] := by simp [Nat.ModEq]
    have g := m.add_left (p - a%p)
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at g
    exact g.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  constructor
  · intro h'
    exact Nat.modEq_zero_iff_dvd.mp (((show n ≡ _ [MOD p] from h').add_right a).trans h)
  · intro d
    exact Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr d).trans h.symm)

private lemma core_criterion (P : Finset ℕ) (good : ∀ p ∈ P, Nat.Prime p)
    (a n : ℕ) :
    (∀ p ∈ P, n % p ≠ (p - a%p)%p) ↔ Nat.Coprime (n+a) (∏ p ∈ P, p) := by
  rw [Nat.coprime_prod_right_iff]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [Nat.coprime_comm,(good p hp).coprime_iff_not_dvd,← residue_flip (good p hp)]

private lemma crt_shift (P : Finset ℕ) (good : ∀ p ∈ P, Nat.Prime p) (b : ℕ → ℕ) :
    ∃ a : ℕ, ∀ n : ℕ, (∀ p ∈ P, n%p ≠ b p%p) ↔ Nat.Coprime (n+a) (∏ p ∈ P, p) := by
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset (fun p => p - b p % p)
    (fun p => p) P (fun p h => (good p h).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (good p hp) (good q hq)).mpr h)
  refine ⟨a, fun n => ?_⟩
  rw [Nat.coprime_prod_right_iff]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have h : p ∣ b p + a := by
    rw [add_comm]
    exact (residue_flip (good p hp) (b p) a).mp (ha p hp)
  rw [Nat.coprime_comm,(good p hp).coprime_iff_not_dvd,← residue_flip (good p hp),
    ← (residue_flip (good p hp) a (b p)).mpr h]

-- A compatible edge set gives injective assignments of its labels
-- and two disjoint sets of endpoints in the original interval.
private lemma use_pairs (x a : ℕ) (P T : Finset ℕ)
    (good : ∀ p ∈ P, p.Prime) (dis : Disjoint P T)
    (U : Finset ℕ) (hu : U = (range x).filter fun n => Nat.Coprime (n+a) (∏ p ∈ P, p))
    (M : Finset (ℕ × ℕ))
    (valid : ∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 < e.2 ∧ e.2-e.1 ∈ T)
    (ind : ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨ e.2-e.1 = f.2-f.1) → e = f)
    (pay : T.card / 128 + U.card ≤ T.card + M.card) :
    ∃ (S : Finset ℕ) (b : ℕ → ℕ), S ⊆ P ∪ T ∧
      T.card / 128 + ((range x).filter fun n => ∀ p ∈ S, n % p ≠ b p % p).card ≤
        (T \ S).card := by
  let gap (e : ℕ × ℕ) := e.2-e.1
  let L := M.image gap
  have ls : L ⊆ T := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (valid e he).2.2.2
  have gi : Set.InjOn gap ↑M := fun e he f hf h =>
    ind e he f hf (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have lc : L.card = M.card := card_image_iff.mpr gi
  have li : Set.InjOn Prod.fst ↑M := fun e he f hf h => ind e he f hf (Or.inl h)
  have ri : Set.InjOn Prod.snd ↑M := fun e he f hf h =>
    ind e he f hf (Or.inr (Or.inr (Or.inr (Or.inl h))))
  let V := M.image Prod.fst ∪ M.image Prod.snd
  have vd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro n h g
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨f,hf,k⟩ := mem_image.mp g
    have h' := ind e he f hf (Or.inr (Or.inl k.symm))
    subst f
    exact (valid e he).2.2.1.ne k.symm
  have vc : V.card = M.card + M.card := by
    unfold V
    rw [card_union_of_disjoint vd,card_image_iff.mpr li,card_image_iff.mpr ri]
  have vs : V ⊆ U := by
    intro n h
    rcases mem_union.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (valid e he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (valid e he).2.1
  let pick (e : M) := gap e.val
  have inj : Function.Injective pick := fun e f h => Subtype.ext (gi e.property f.property h)
  let fill := Function.extend pick (fun e : M => e.val.1) (fun _ => 0)
  let b (p : ℕ) := if p ∈ P then p-a%p else fill p
  let S := P ∪ L
  let H := (range x).filter fun n => ∀ p ∈ S, n%p ≠ b p%p
  have hs : H ⊆ U \ V := by
    intro n hn
    obtain ⟨hr,miss⟩ := mem_filter.mp hn
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · rw [hu]
      refine mem_filter.mpr ⟨hr,(core_criterion P good a n).mp ?_⟩
      intro p hp
      simpa [b,hp] using miss p (mem_union_left L hp)
    · intro nv
      have excludes (e) (he : e ∈ M) : n % gap e ≠ e.1 % gap e := by
        have dn := Finset.disjoint_right.mp dis (valid e he).2.2.2
        have e1 : fill (gap e) = e.1 := inj.extend_apply _ _ ⟨e,he⟩
        have me : gap e ∈ S := mem_union_right P (mem_image_of_mem gap he)
        simpa only [b,show gap e ∉ P from dn, if_false,e1] using miss (gap e) me
      rcases mem_union.mp nv with nv|nv
      · obtain ⟨e,he,rfl⟩ := mem_image.mp nv
        exact excludes e he rfl
      · obtain ⟨e,he,rfl⟩ := mem_image.mp nv
        exact excludes e he ((Nat.modEq_iff_dvd' (valid e he).2.2.1.le).mpr dvd_rfl).symm
  have h := card_le_card hs
  rw [card_sdiff_of_subset vs] at h
  have le := card_le_card vs
  have lt := card_le_card ls
  refine ⟨S,b,union_subset_union (Subset.refl _) ls,?_⟩
  have s : T \ S = T \ L := by
    apply Finset.ext
    intro p
    unfold S
    rw [Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨h.1,fun hl => h.2 (Or.inr hl)⟩,fun h =>
      ⟨h.1, not_or.mpr ⟨Finset.disjoint_right.mp dis h.1,h.2⟩⟩⟩
  change T.card / 128 + H.card ≤ _
  rw [s,card_sdiff_of_subset ls]
  omega

private lemma class_capacity {x d p : ℕ} (hd : 0 < d) (hp : x/d < p) (v : ℕ) :
    ((range x).filter fun n => n % p = v % p).card ≤ d := by
  suffices h : ((range x).filter fun n => n % p = v % p).card ≤ (range d).card by
    simpa using h
  apply Finset.card_le_card_of_injOn (fun n => n / p)
  · intro n hn
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le _) hp : 0 < p)).mpr
    rw [mul_comm]
    exact (mem_range.mp (mem_filter.mp hn).1).trans ((Nat.div_lt_iff_lt_mul hd).mp hp)
  · intro m hm n hn he
    change m / p = n / p at he
    have h := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    have eq := Nat.mod_add_div m p
    rw [h, he, Nat.mod_add_div] at eq
    exact eq.symm

/-- In the other direction, the original one-colour hypothesis forces
    some shift with at most d survivors per available tail prime. This
    test applies to all d and t, without the pair construction. -/
theorem capacity_obstruction (solution : OMA.R_Erdos467_erdos_467_R1.H2) :
    ∃ d t : ℕ, 2 ≤ d ∧ 0 < t ∧ ∀ K : ℕ, ∀ᶠ x : ℕ in atTop,
      let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / d < p
      let W := ∏ p ∈ (primesUpTo x).filter (fun p => K < p ∧ p % 3 = 1), p
      ∃ a : ℕ, ((range x).filter fun n => Nat.Coprime (n+a) W).card ≤
        d*(T.card - T.card/t) := by
  obtain ⟨d,t,hd,ht,sieve⟩ := solution
  refine ⟨d,t,hd,ht,fun K => ?_⟩
  filter_upwards [sieve K] with x h
  let P := (primesUpTo x).filter fun p => K < p ∧ p % 3 = 1
  let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / d < p
  obtain ⟨S,b,sub,paid⟩ := h
  have good (p) (h : p ∈ P) := (mem_filter.mp (mem_filter.mp h).1).2
  obtain ⟨a,ha⟩ := crt_shift P good b
  let U := (range x).filter fun n => Nat.Coprime (n+a) (∏ p ∈ P, p)
  let H := (range x).filter fun n => ∀ p ∈ S, n % p ≠ b p % p
  let V := fun p => (range x).filter fun n => n % p = b p % p
  let B := T ∩ S
  have cover : U ⊆ H ∪ B.biUnion V := by
    intro n hn
    obtain ⟨hr,hg⟩ := mem_filter.mp hn
    by_cases nh : n ∈ H
    · exact mem_union_left _ nh
    have bad : ¬ (∀ p ∈ S, n % p ≠ b p % p) := fun z => nh (mem_filter.mpr ⟨hr,z⟩)
    push Not at bad
    obtain ⟨p,hs,hp⟩ := bad
    have ht : p ∈ T := (mem_union.mp (sub hs)).resolve_left
      (fun q => (ha n).mpr hg p q hp)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨ht,hs⟩,mem_filter.mpr ⟨hr,hp⟩⟩)
  have c : (B.biUnion V).card ≤ B.card*d := by
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun p => (V p).card) d
      (fun p hp => class_capacity (by omega) (mem_filter.mp (mem_inter.mp hp).1).2.2 (b p))
  have co : (T \ S).card + B.card = T.card := card_sdiff_add_card_inter T S
  change T.card / t + H.card ≤ (T \ S).card at paid
  refine ⟨a,?_⟩
  change U.card ≤ d * (T.card - T.card/t)
  calc
    _ ≤ H.card + (B.biUnion V).card := (card_le_card cover).trans (card_union_le ..)
    _ ≤ H.card*d + B.card*d := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) c
    _ = d * (H.card + B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A short interval with few reduced residues for the indicated product
    of primes. The allowed count exceeds the entire reserve. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ᶠ x : ℕ in atTop,
    let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / 8 < p
    let W := ∏ p ∈ (primesUpTo x).filter (fun p => K < p ∧ p % 3 = 1), p
    ∃ a : ℕ, ((Finset.range x).filter fun n => Nat.Coprime (n+a) W).card ≤ T.card + T.card / 128

/-- A bound on overlapping prime differences at a minimizing shift.
    It only applies when single-row repairs would exceed the budget. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ᶠ x : ℕ in atTop,
    let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / 8 < p
    let W := ∏ p ∈ (primesUpTo x).filter (fun p => K < p ∧ p % 3 = 1), p
    let U := fun a : ℕ => (Finset.range x).filter fun n => Nat.Coprime (n+a) W
    ∃ a : ℕ, (∀ z, (U a).card ≤ (U z).card) ∧
      (T.card < T.card / 128 + (U a).card →
        let E := ((U a) ×ˢ (U a)).filter fun e => e.1 < e.2 ∧ e.2-e.1 ∈ T
        E.Nonempty ∧
        T.card * (∑ e ∈ E, (E.filter fun f =>
          e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨ e.2-e.1 = f.2-f.1).card)
          ≤ 64 * E.card^2)

theorem main : H1 → H2 → OMA.R_Erdos467_erdos_467_R1.H2 := by
  intro sparse density
  refine ⟨8,128,by decide,by decide,fun K => ?_⟩
  filter_upwards [sparse K, density K] with x h₁ h₂
  let P := (primesUpTo x).filter fun p => K < p ∧ p % 3 = 1
  let T := (primesUpTo x).filter fun p => p % 3 = 2 ∧ x / 8 < p
  have good (p) (h : p ∈ P) := (mem_filter.mp (mem_filter.mp h).1).2
  have dis : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hp ht
    have := (mem_filter.mp hp).2.2
    have := (mem_filter.mp ht).2.1
    omega
  obtain ⟨z,hz⟩ := h₁
  obtain ⟨a,ha,coll⟩ := h₂
  let U := (range x).filter fun n => Nat.Coprime (n+a) (∏ p ∈ P, p)
  have bound : U.card ≤ T.card + T.card/128 := (ha z).trans hz
  by_cases paid : T.card/128 + U.card ≤ T.card
  · exact use_pairs x a P T good dis U rfl ∅ (by simp) (by simp) (by simpa using paid)
  let E := (U ×ˢ U).filter fun e => e.1 < e.2 ∧ e.2-e.1 ∈ T
  let R := fun e f : ℕ × ℕ => e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨ e.2-e.1 = f.2-f.1
  let C := ∑ e ∈ E, (E.filter (R e)).card
  obtain ⟨pos,upper⟩ := coll (lt_of_not_ge paid)
  change E.Nonempty at pos
  change T.card*C ≤ 64*E.card^2 at upper
  obtain ⟨M,ms,ind,bd⟩ := packing R (by intro e;exact Or.inl rfl)
    (by intro e f; unfold R; grind) E
  change E.card^2 ≤ M.card*C at bd
  have cp : 0 < C := by
    by_contra! h
    rw [show C=0 by omega,mul_zero] at bd
    have := card_pos.mpr pos
    nlinarith
  have big : T.card ≤ 64*M.card := by
    apply Nat.le_of_mul_le_mul_right _ cp
    rw [mul_assoc]
    exact upper.trans (Nat.mul_le_mul_left _ bd)
  apply use_pairs x a P T good dis U rfl M _ ind (by omega)
  intro e he
  obtain ⟨pair,h⟩ := mem_filter.mp (ms he)
  exact ⟨(mem_product.mp pair).1,(mem_product.mp pair).2,h⟩

end OMA.R_Erdos467_erdos_467_R1_H2_R1
