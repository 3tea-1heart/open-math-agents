import OMAReductions.R_oeis_a359256_R1_H2_R2

-- Reduction oeis-a359256.R1.H2.R2.H1.R1 of step oeis-a359256.R1.H2.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a359256_R1_H2_R2_H1_R1

open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (a_eq a_add_three length_terms terms_succ)

-- Work at stride 6. For either direction a test only needs one witness
-- in a long ordered list. Group the shifted values by binary size and
-- by the exponents of 2 and 3. Each test uses a finite prefix of length L,
-- which may depend on the group. The two tests can use different prefixes.
-- Increasing lists are tested at arbitrarily large binary scales.
def H1 : Prop :=
  ∃ k : ℕ, ∀ T : ℕ, ∃ r : ℕ, T ≤ r ∧
    ∀ b u v N : ℕ, ∃ L : ℕ, N ≤ L ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r) →
        (∀ i ∈ I, (a i+6).log2 = b ∧ (a i+6).factorization 2 = u ∧
          (a i+6).factorization 3 = v) →
        StrictMonoOn a (↑I : Set ℕ) → r^k < I.card →
        ∃ i ∈ I, ∃ j : ℕ, 2 ≤ j ∧ j < L ∧ a i + 6 ≤ a (j+1) ∧
          (a j + (a i + 6)).primeFactors ⊆ (a i + 6).primeFactors

-- Decreasing lists can use any scale between T and its square.
def H2 : Prop :=
  ∃ k : ℕ, ∀ T : ℕ, 2 ≤ T → ∃ r : ℕ, T ≤ r ∧ r ≤ T^2 ∧
    ∀ b u v N : ℕ, ∃ L : ℕ, N ≤ L ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r) →
        (∀ i ∈ I, (a i+6).log2 = b ∧ (a i+6).factorization 2 = u ∧
          (a i+6).factorization 3 = v) →
        StrictAntiOn a (↑I : Set ℕ) → r^k < I.card →
        ∃ i ∈ I, ∃ j : ℕ, 2 ≤ j ∧ j < L ∧ a i + 6 ≤ a (j+1) ∧
          (a j + (a i + 6)).primeFactors ⊆ (a i + 6).primeFactors

-- The prefix and last-value arguments follow the corresponding private
-- lemmas in the parent reduction, which credits @Deldor14 and PR 193073.
lemma prefix_hit {k x : ℕ} (h : x ∈ terms k) : ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have h' : i < k + 2 := by simpa only [length_terms] using hi
  refine ⟨i+1, Nat.succ_pos _, ?_⟩
  rw [a_eq k (i+1) (Nat.succ_pos _) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

lemma last_value (k : ℕ) : (terms k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => rw [show k+1+2=k+3 by omega, a_add_three, terms_succ]; simp

-- If a candidate is admissible and the actual step goes at least as
-- high, the candidate has either already appeared or is chosen now.
lemma step_certificate {x j : ℕ} (hx : 0 < x) (hj : 2 ≤ j)
    (h : (a j + x).primeFactors ⊆ x.primeFactors) (hge : x ≤ a (j+1)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
  by_contra hm
  obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  have he : x ∈ {v : ℕ | 0 < v ∧ v ∉ terms k ∧
      ∀ p : ℕ, p.Prime → p ∣ (terms k).getLastD 0 + v → p ∣ v} := by
    refine ⟨hx,fun hv => hm (prefix_hit hv),?_⟩
    rw [last_value]
    intro p hp hd
    exact (Nat.mem_primeFactors.mp (h (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))).2.1
  have hle : a (k+3) ≤ x := by
    rw [a_add_three]
    exact Nat.sInf_le he
  exact hm ⟨k+3,by omega,le_antisymm hle hge⟩

lemma class_bounds {x r : ℕ} (hx : 0 < x) (hr : x ≤ 2^r) :
    x.log2 ≤ r ∧ x.factorization 2 ≤ r ∧ x.factorization 3 ≤ r := by
  have cmp : ∀ p : ℕ, 2 ≤ p → x.factorization p ≤ r := by
    intro p hp
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left hp _).trans ((Nat.le_of_dvd hx (Nat.ordProj_dvd x p)).trans hr)
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le hx.ne').trans hr), cmp 2 le_rfl, cmp 3 (by decide)⟩

-- Each of the three parameters has at most r+1 possible values.
lemma count_classes (I : Finset ℕ) (r k : ℕ) (hr : 2 ≤ r)
    (hi : ∀ i ∈ I, a i + 6 ≤ 2^r)
    (bound : ∀ J ⊆ I, ∀ b u v : ℕ, (∀ i ∈ J, (a i+6).log2 = b ∧
      (a i+6).factorization 2 = u ∧ (a i+6).factorization 3 = v) → J.card ≤ r^k) :
    I.card ≤ r^(6+k) := by
  let key := fun i => ((a i + 6).log2, (a i + 6).factorization 2, (a i + 6).factorization 3)
  let V := Finset.range (r+1)
  let C := V ×ˢ V ×ˢ V
  have mem : ∀ i ∈ I, key i ∈ C := by
    intro i him
    obtain ⟨h₁,h₂,h₃⟩ := class_bounds (by omega) (hi i him)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₂),
        Finset.mem_range.mpr (Nat.lt_succ_of_le h₃)⟩⟩
  have size : C.card ≤ r^6 := by
    have e : r+1 ≤ r^2 := by nlinarith
    simp only [C,V,Finset.card_product,Finset.card_range]
    exact (Nat.mul_le_mul e (Nat.mul_le_mul e e)).trans (by ring_nf; exact le_rfl)
  calc
    I.card = ∑ c ∈ C, ∑ i ∈ I with key i = c, 1 :=
      (Finset.card_eq_sum_ones I).trans (Finset.sum_fiberwise_of_maps_to mem (fun _ => 1)).symm
    _ ≤ ∑ _c ∈ C, r^k := by
      apply Finset.sum_le_sum
      rintro ⟨b,u,v⟩ _
      rw [← Finset.card_eq_sum_ones]
      apply bound _ (Finset.filter_subset ..) b u v
      intro i hi'
      simpa only [key, Prod.mk.injEq] using (Finset.mem_filter.mp hi').2
    _ = C.card * r^k := by simp
    _ ≤ r^(6+k) := by rw [pow_add]; exact Nat.mul_le_mul_right _ size

-- For a finite list of permanent gaps choose a test prefix containing
-- the entire list. One certified step contradicts a permanent omission.
lemma chain_limit (r k : ℕ) (R : Finset ℕ → Prop) (hr : 2 ≤ r)
    (hit : ∀ b u v N : ℕ, ∃ L : ℕ, N ≤ L ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r) →
        (∀ i ∈ I, (a i+6).log2 = b ∧ (a i+6).factorization 2 = u ∧
          (a i+6).factorization 3 = v) →
        R I → r^k < I.card →
        ∃ i ∈ I, ∃ j : ℕ, 2 ≤ j ∧ j < L ∧ a i + 6 ≤ a (j+1) ∧
          (a j + (a i + 6)).primeFactors ⊆ (a i + 6).primeFactors) (I : Finset ℕ)
    (eligible : ∀ i ∈ I, 1 ≤ i ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r ∧
      ¬ (∃ n : ℕ, 1 ≤ n ∧ a n = a i + 6))
    (hI : ∀ J ⊆ I, R J) : I.card ≤ r^(6+k) := by
  apply count_classes I r k hr (fun i hi => (eligible i hi).2.2.2.1)
  intro J hJ b u v hclass
  by_contra! hlt
  obtain ⟨L,hL,ok⟩ := hit b u v (J.sup id)
  have good : ∀ i ∈ J, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r := by
    intro i hi
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := eligible i (hJ hi)
    exact ⟨h₁, (Finset.le_sup (f := id) hi).trans hL,h₂,h₃,h₄⟩
  obtain ⟨i,hi,j,hj,_,ht,he⟩ := ok J good hclass (hI J hJ) hlt
  exact (eligible i (hJ hi)).2.2.2.2 (step_certificate (by omega) hj he ht)

-- Each omitted multiple belongs to the block following its last seen
-- multiple. Use zero as a sentinel for an initial block.
lemma blocks (d X : ℕ) (S : ℕ → Prop) (hd : 0 < d) (A : Finset ℕ)
    (boundary : ∀ m, 0 < m → d ∣ m → m+d ≤ X → S m → ¬ S (m+d) → m ∈ A) :
    ∃ I : Finset (ℕ × ℕ), I.card ≤ A.card + 1 ∧
      (∀ i ∈ I, 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ X ∧
        ∀ x : ℕ, d ∣ x → i.1 ≤ x → x ≤ i.2 → ¬ S x) ∧
      ∀ x : ℕ, 0 < x → d ∣ x → x ≤ X → ¬ S x → ∃ i ∈ I, i.1 ≤ x ∧ x ≤ i.2 := by
  classical
  let clear := fun (m u : ℕ) => ∀ z : ℕ, d ∣ z → m < z → z ≤ u → ¬ S z
  let top := fun m => Nat.findGreatest (clear m) X
  let f := fun m => (m+1, top m)
  let B := (insert 0 A).filter fun m => m < top m
  refine ⟨B.image f, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_insert_le ..))
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have hc : clear m (top m) :=
      Nat.findGreatest_spec (Nat.zero_le X) (show clear m 0 from fun z _ hz hz' => by omega)
    exact ⟨Nat.succ_pos _,(Finset.mem_filter.mp hm).2,Nat.findGreatest_le X,
      fun z hz h₁ h₂ => hc z hz h₁ h₂⟩
  · intro x hx hdX hX hnot
    let P := fun m => m = 0 ∨ (d ∣ m ∧ S m)
    let m := Nat.findGreatest P x
    have pm : P m := Nat.findGreatest_spec (Nat.zero_le x) (Or.inl rfl)
    have hm : m < x := lt_of_le_of_ne (Nat.findGreatest_le x) (by
      intro he
      rw [he] at pm
      exact pm.elim (Nat.ne_of_gt hx) (fun v => hnot v.2))
    have block : clear m x := by
      intro z hz hlt hle hs
      exact Nat.findGreatest_is_greatest hlt hle (Or.inr ⟨hz,hs⟩)
    have htop : x ≤ top m := Nat.le_findGreatest hX block
    have mem : m ∈ insert 0 A := by
      rcases pm with hzero|⟨hdm,hsm⟩
      · exact Finset.mem_insert.mpr (Or.inl hzero)
      by_cases hzero : m = 0
      · exact Finset.mem_insert.mpr (Or.inl hzero)
      have le : d ≤ x - m := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdX hdm)
      have miss : ¬ S (m+d) := block _ (dvd_add hdm (dvd_refl _)) (by omega) (by omega)
      exact Finset.mem_insert.mpr (Or.inr (boundary m (by omega) hdm (by omega) hsm miss))
    exact ⟨f m,Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨mem,hm.trans_le htop⟩),hm,htop⟩



-- The rank argument of Erdős and Szekeres. Label a point by the maximum
-- length of a chain strictly below it in both coordinates.
lemma ranks {α : Type} [LinearOrder α] (A : Finset ℕ) (f : ℕ → α) (r : ℕ)
    (bound : ∀ J ⊆ A, StrictMonoOn f (↑J : Set ℕ) → J.card ≤ r) :
    ∃ b : ℕ → ℕ, (∀ i ∈ A, b i ≤ r) ∧
      ∀ i ∈ A, ∀ j ∈ A, i < j → f i < f j → b i < b j := by
  classical
  let C := fun i => A.powerset.filter fun J : Finset ℕ =>
    (∀ j ∈ J, j < i ∧ f j < f i) ∧ StrictMonoOn f (↑J : Set ℕ)
  have ne (i) : (C i).Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_, ?_⟩⟩
    · simp
    · intro x hx
      simp at hx
  choose W hw hmax using fun i => Finset.exists_max_image (C i) Finset.card (ne i)
  have info (i) := Finset.mem_filter.mp (hw i)
  refine ⟨fun i => (W i).card,fun i _ => bound _ (Finset.mem_powerset.mp (info i).1)
    (info i).2.2,?_⟩
  intro i hi j _ hij hf
  have old := (info i).2.1
  have hn : i ∉ W i := fun h => (lt_irrefl _) (old i h).1
  have hnew : insert i (W i) ∈ C j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi
        (Finset.mem_powerset.mp (info i).1)), ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨hij,hf⟩
      · exact ⟨(old _ hk).1.trans hij,(old _ hk).2.trans hf⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (lt_irrefl _ hxy).elim
      · exact (not_lt_of_ge (old _ hy).1.le hxy).elim
      · exact (old _ hx).2
      · exact (info i).2.2 hx hy hxy
  have h := hmax _ _ hnew
  rw [Finset.card_insert_of_notMem hn] at h
  exact h

-- Use the ordinary and opposite orders to get two ranks. Their pair
-- determines the point when the coordinate values are distinct.
lemma ordered_bound (A : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (↑A : Set ℕ))
    (u v : ℕ) (asc : ∀ J ⊆ A, StrictMonoOn f (↑J : Set ℕ) → J.card ≤ u)
    (desc : ∀ J ⊆ A, StrictAntiOn f (↑J : Set ℕ) → J.card ≤ v) :
    A.card ≤ (u+1)*(v+1) := by
  obtain ⟨b,hb,hb'⟩ := ranks A f u asc
  obtain ⟨c,hc,hc'⟩ := ranks A (fun i => OrderDual.toDual (f i)) v desc
  let label := fun i => (b i,c i)
  let W := Finset.range (u+1) ×ˢ Finset.range (v+1)
  have dif (i) (hi : i ∈ A) (j) (hj : j ∈ A) (lt : i < j) : label i ≠ label j := by
    intro heq
    rcases lt_trichotomy (f i) (f j) with hlt|he|hgt
    · exact (hb' i hi j hj lt hlt).ne (congrArg Prod.fst heq)
    · exact lt.ne (hf hi hj he)
    · exact (hc' i hi j hj lt hgt).ne (congrArg Prod.snd heq)
  have inj : Set.InjOn label (↑A : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (dif i hi j hj h he).elim
    · exact h
    · exact (dif j hj i hi h he.symm).elim
  have maps : Set.MapsTo label (↑A : Set ℕ) (↑W : Set (ℕ × ℕ)) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb i hi)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hc i hi))⟩
  simpa [W] using Finset.card_le_card_of_injOn label maps inj

-- Select one index per seen multiple followed by a missing one.
-- Count these indices with the two ranks and then construct the cover.
lemma count_edges (r s k l X : ℕ) (hx : X ≤ 2^r) (hy : X ≤ 2^s)
    (hr : 2 ≤ r) (hs : 2 ≤ s)
    (up : ∀ b u v N : ℕ, ∃ L : ℕ, N ≤ L ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^r) →
        (∀ i ∈ I, (a i+6).log2 = b ∧ (a i+6).factorization 2 = u ∧
          (a i+6).factorization 3 = v) →
        StrictMonoOn a (↑I : Set ℕ) → r^k < I.card →
        ∃ i ∈ I, ∃ j : ℕ, 2 ≤ j ∧ j < L ∧ a i + 6 ≤ a (j+1) ∧
          (a j + (a i + 6)).primeFactors ⊆ (a i + 6).primeFactors)
    (down : ∀ b u v N : ℕ, ∃ L : ℕ, N ≤ L ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ L ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ 2^s) →
        (∀ i ∈ I, (a i+6).log2 = b ∧ (a i+6).factorization 2 = u ∧
          (a i+6).factorization 3 = v) →
        StrictAntiOn a (↑I : Set ℕ) → s^l < I.card →
        ∃ i ∈ I, ∃ j : ℕ, 2 ≤ j ∧ j < L ∧ a i + 6 ≤ a (j+1) ∧
          (a j + (a i + 6)).primeFactors ⊆ (a i + 6).primeFactors) :
    ∃ I : Finset (ℕ × ℕ), I.card ≤ (r^(6+k)+1)*(s^(6+l)+1) + 1 ∧
      (∀ i ∈ I, 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ X ∧
        ∀ x : ℕ, 6 ∣ x → i.1 ≤ x → x ≤ i.2 → ¬ (∃ n : ℕ, 1 ≤ n ∧ a n = x)) ∧
      ∀ x : ℕ, 0 < x → 6 ∣ x → x ≤ X →
        (¬ (∃ n : ℕ, 1 ≤ n ∧ a n = x)) → ∃ i ∈ I, i.1 ≤ x ∧ x ≤ i.2 := by
  classical
  let S := fun x : ℕ => ∃ n : ℕ, 1 ≤ n ∧ a n = x
  let A := (Finset.range X).filter fun m =>
    0 < m ∧ 6 ∣ m ∧ m+6 ≤ X ∧ S m ∧ ¬ S (m+6)
  have ha : ∀ m, 0 < m → 6 ∣ m → m+6 ≤ X → S m → ¬ S (m+6) → m ∈ A :=
    fun m h₁ h₂ h₃ h₄ h₅ => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),h₁,h₂,h₃,h₄,h₅⟩
  let f := fun m => if h : S m then Classical.choose h else 0
  have hf (m : ℕ) (hm : m ∈ A) : 1 ≤ f m ∧ a (f m) = m := by
    have hs := (Finset.mem_filter.mp hm).2.2.2.2.1
    simp only [f,dif_pos hs]
    exact Classical.choose_spec hs
  let J := A.image f
  have info (i : ℕ) (hi : i ∈ J) :
      1 ≤ i ∧ 0 < a i ∧ 6 ∣ a i ∧ a i + 6 ≤ X ∧ ¬ S (a i + 6) := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁,h₂,h₃,_,h₄⟩ := (Finset.mem_filter.mp hm).2
    rw [(hf m hm).2]
    exact ⟨(hf m hm).1,h₁,h₂,h₃,h₄⟩
  have inj : Set.InjOn a (↑J : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    rw [(hf m hm).2,(hf n hn).2] at he
    exact congrArg f he
  have hJ : J.card ≤ (r^(6+k)+1)*(s^(6+l)+1) := by
    apply ordered_bound J a inj
    · intro I hI hi
      apply chain_limit r k (fun I => StrictMonoOn a (↑I : Set ℕ)) hr up I _ (fun J hJ => hi.mono hJ)
      intro i him
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := info i (hI him)
      exact ⟨h₁,h₂,h₃,h₄.trans hx,h₅⟩
    · intro I hI hi
      apply chain_limit s l (fun I => StrictAntiOn a (↑I : Set ℕ)) hs down I _ (fun J hJ => hi.mono hJ)
      intro i him
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := info i (hI him)
      exact ⟨h₁,h₂,h₃,h₄.trans hy,h₅⟩
  have injf : Set.InjOn f (↑A : Set ℕ) := by
    intro m hm n hn eq
    exact (hf m hm).2.symm.trans ((congrArg a eq).trans (hf n hn).2)
  have hA : A.card ≤ (r^(6+k)+1)*(s^(6+l)+1) :=
    (Finset.card_image_of_injOn injf).symm.le.trans hJ
  obtain ⟨I,hi,hs,hc⟩ := blocks 6 X S (by decide) A ha
  exact ⟨I,hi.trans (Nat.add_le_add_right hA 1),hs,hc⟩

-- Square root rounding absorbs a change of base and the possible
-- quadratic separation between the two binary scales.
lemma rescale (B r s t k l : ℕ) (ht : 2 ≤ t) (hb : 4*B ≤ t)
    (hlo : t*t ≤ r) (hhi : r < (t+1)*(t+1)) (hs : s ≤ r^2) :
    B^(4*t) ≤ 2^r ∧ (r^k + 1)*(s^l + 1) + 1 ≤ t^((4*k+1)+(8*l+1)+1) := by
  constructor
  · calc
      B^(4*t) ≤ (2^B)^(4*t) := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _
      _ = 2^(4*B*t) := by rw [← pow_mul]; ring_nf
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right t hb).trans hlo)
  have hd : t + 1 ≤ t^2 := by nlinarith
  have hr : r ≤ t^4 := by
    calc
      r ≤ (t+1)*(t+1) := hhi.le
      _ ≤ t^2*t^2 := Nat.mul_le_mul hd hd
      _ = t^4 := by ring
  have hs' : s ≤ t^8 := by
    calc
      s ≤ r^2 := hs
      _ ≤ (t^4)^2 := Nat.pow_le_pow_left hr _
      _ = t^8 := by ring
  have raise (x n : ℕ) (h : x ≤ t^n) : x + 1 ≤ t^(n+1) := by
    have pos : 1 ≤ t^n := Nat.pow_pos (by omega)
    rw [pow_succ]
    nlinarith
  apply raise
  rw [pow_add]
  apply Nat.mul_le_mul
  · apply raise
    rw [pow_mul]
    exact Nat.pow_le_pow_left hr k
  · apply raise
    rw [pow_mul]
    exact Nat.pow_le_pow_left hs' l

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1_H2_R2.H1 := by
  rintro ⟨k,up⟩ ⟨l,down⟩
  refine ⟨6,(4*(6+k)+1)+(8*(6+l)+1)+1,by decide,?_⟩
  intro B hB T
  let U := 4*B+T+2
  obtain ⟨r,hr,hg⟩ := up (U*U)
  let t := Nat.sqrt r
  have hut : U ≤ t := Nat.le_sqrt.mpr hr
  have h2 : 2 ≤ t := by dsimp [U] at hut; omega
  have hl : t*t ≤ r := Nat.sqrt_le r
  obtain ⟨s,hrs,hs,hd⟩ := down r (by nlinarith)
  obtain ⟨hx,hb⟩ := rescale B r s t (6+k) (6+l) h2 (by dsimp [U] at hut; omega) hl
    (Nat.lt_succ_sqrt r) hs
  have hy : B^(4*t) ≤ 2^s := hx.trans (Nat.pow_le_pow_right (by decide) hrs)
  obtain ⟨I,hI,h₁,h₂⟩ := count_edges r s k l (B^(4*t)) hx hy (by nlinarith) (by nlinarith) hg hd
  exact ⟨t,by dsimp [U] at hut; omega,I,hI.trans hb,h₁,h₂⟩

end OMA.R_oeis_a359256_R1_H2_R2_H1_R1
