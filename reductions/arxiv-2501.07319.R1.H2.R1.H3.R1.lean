import OMAReductions.R_arxiv_2501_07319_R1_H2_R1

/-!
# Persistence for complete multipartite graphs and a reduction off that class

For positive i, k, the shift membership criterion is support size > i and
  ∑ j, min (mass j) (k + min i (support_in_part j - 1)) ≥ 2*k + i.
Necessity uses a signed cone contraction. For sufficiency, trim to the
lowest possible total degree and build cycles as differences of cones.
For k ≥ i, a deficient monomial admits an edge preserving the deficiency.
Indeed three parts exceeding their caps would already supply at least 3*k.
This yields the colon test and transports every associated prime.

Prior result for this class: Ficarra and Lu, arXiv:2509.11977,
Corollary 7.5(c). The proof here works directly with Koszul faces.
See also the minimum-degree observation in desk note #3192535.
For the other graphs, H1 concerns supports only, H2 and H3 embedded primes.
The parent step is from @MBimrose (#236763).
-/
namespace OMA.R_arxiv_2501_07319_R1_H2_R1_H3_R1
open OMA.S_arxiv_2501_07319 MvPolynomial Finset
open Finsupp (single)
open scoped Classical

variable {n i k : ℕ} {K : Type} [Field K] {G : SimpleGraph (Fin n)}
  {a b : Exponent n} {x y : Fin n} {D S : Support n}

variable (c : Fin n → Fin n)

private def mass (a : Exponent n) (j : Fin n) := ∑ x with c x = j, a x
private def countP (S : Support n) (j : Fin n) := (S.filter fun x => c x = j).card
private def cap (k i : ℕ) (a : Exponent n) (j : Fin n) :=
  min (mass c a j) (k + min i (countP c a.support j - 1))
private def cut (k i : ℕ) (a : Exponent n) := ∑ j, cap c k i a j

lemma total (a : Exponent n) : ∑ j, mass c a j = a.degree :=
  (sum_fiberwise univ c a).trans (Finsupp.degree_eq_sum a).symm

lemma mass_add (a b : Exponent n) (j : Fin n) :
    mass c (a + b) j = mass c a j + mass c b j := by
  simp [mass,sum_add_distrib]

lemma mass_pt (a : Exponent n) (x j : Fin n) :
    mass c (a + single x 1) j = mass c a j + if c x = j then 1 else 0 := by
  rw [mass_add]
  simp [mass,Finsupp.single_apply]

lemma mass_pos {j : Fin n} : 0 < mass c a j ↔ ∃ x ∈ a.support, c x = j := by
  simp [mass, Nat.pos_iff_ne_zero, Finsupp.mem_support_iff,
    and_comm, not_forall]

lemma one_mass (a : Exponent n) (j : Fin n) : mass c a j ≤ a.degree := by
  rw [← total c]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma two_mass (a : Exponent n) {j l : Fin n} (hne : j ≠ l) :
    mass c a j + mass c a l ≤ a.degree := by
  rw [← total c, ← add_sum_erase _ _ (mem_univ j)]
  exact Nat.add_le_add_left (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne.symm,mem_univ l⟩)) _

lemma count_mono (h : S ⊆ D) (j : Fin n) : countP c S j ≤ countP c D j :=
  card_le_card (filter_subset_filter _ h)

lemma count_erase (hx : x ∈ D) (j : Fin n) :
    countP c D j = countP c (D.erase x) j + if c x = j then 1 else 0 := by
  unfold countP
  conv => lhs; rw [← insert_erase hx, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma count_pt (a : Exponent n) (x j : Fin n) :
    countP c (a + single x 1).support j = countP c a.support j +
      if x ∉ a.support ∧ c x = j then 1 else 0 := by
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero, union_singleton]
  by_cases h : x ∈ a.support
  · simp [h]
  · rw [count_erase c (mem_insert_self x a.support)]
    simp [h]

lemma cap_mono (h : a ≤ b) (k i : ℕ) (j : Fin n) : cap c k i a j ≤ cap c k i b j :=
  min_le_min (sum_le_sum fun x _ => h x) (Nat.add_le_add_left
    (min_le_min le_rfl (Nat.sub_le_sub_right (count_mono c (Finsupp.support_mono h) j) 1)) k)

lemma cut_mono (h : a ≤ b) (k i : ℕ) : cut c k i a ≤ cut c k i b :=
  sum_le_sum fun j _ => cap_mono c h k i j

lemma cut_le (a : Exponent n) (k i : ℕ) : cut c k i a ≤ a.degree := by
  rw [← total c]
  exact sum_le_sum fun j _ => min_le_left _ _

lemma sat (a : Exponent n) (k i : ℕ) (he : a.degree ≤ cut c k i a) (j : Fin n) :
    mass c a j ≤ k + min i (countP c a.support j - 1) := by
  rw [← total c] at he
  unfold cut at he
  have eq := (sum_eq_sum_iff_of_le (s := univ) (f := cap c k i a) (g := mass c a)
    (fun _ _ => min_le_left _ _)).mp (le_antisymm (sum_le_sum fun _ _ => min_le_left _ _) he)
  exact le_of_eq_of_le (eq j (mem_univ _)).symm (min_le_right _ _)

lemma drop_pt (hx : x ∈ a.support) : ∃ b : Exponent n, a = b + single x 1 :=
  (le_iff_exists_add'.mp (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))))

lemma repeated {T : Support n} (h : T.card < ∑ x ∈ T, a x) :
    ∃ x ∈ T, 1 < a x := by
  by_contra! bad
  have hle := sum_le_sum bad
  simp at hle
  omega

lemma mass_sum_support (a : Exponent n) (j : Fin n) :
    mass c a j = ∑ x ∈ a.support with c x = j, a x := by
  symm
  apply sum_subset (filter_subset_filter _ (subset_univ _))
  intro x hx hn
  exact not_not.mp fun h => hn (mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr h,(mem_filter.mp hx).2⟩)

lemma choose_drop (hk : 0 < k) (hs : i < a.support.card) (hd : 2*k+i < a.degree) :
    ∃ x ∈ a.support, (i+1 < a.support.card ∨ 1 < a x) ∧
      (a.degree = cut c k i a ∨
        (k + min i (countP c a.support (c x) - 1) < mass c a (c x) ∧
         (1 < a x ∨ i+1 < countP c a.support (c x)))) := by
  by_cases e : a.degree = cut c k i a
  · by_cases big : i+1 < a.support.card
    · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < a.support.card)
      exact ⟨x,hx,.inl big,.inl e⟩
    have hh : a.support.card < ∑ x ∈ a.support, a x := by
      change a.support.card < a.degree
      omega
    obtain ⟨x,hx,h⟩ := repeated hh
    exact ⟨x,hx,.inr h,.inl e⟩
  have exc : ∃ j, k + min i (countP c a.support j - 1) < mass c a j := by
    by_contra! h
    apply e
    rw [← total c]
    exact sum_congr rfl fun j _ => (min_eq_left (h j)).symm
  obtain ⟨j,hj⟩ := exc
  by_cases big : mass c a j ≤ countP c a.support j
  · obtain ⟨x,hx,eq⟩ := (mass_pos c).mp (show 0 < mass c a j by omega)
    have sub : countP c a.support j ≤ a.support.card := card_le_card (filter_subset _ _)
    refine ⟨x,hx,.inl (by omega),.inr ?_⟩
    rw [eq]
    exact ⟨hj,.inr (by omega)⟩
  have hh : countP c a.support j < ∑ x ∈ a.support with c x = j, a x := by
    rw [← mass_sum_support]
    omega
  obtain ⟨x,hx,h⟩ := repeated hh
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  refine ⟨x,hx,.inr h,.inr ?_⟩
  rw [eq]
  exact ⟨hj,.inl h⟩

lemma trim (hk : 0 < k) (hs : i < a.support.card) (hc : 2*k+i ≤ cut c k i a) :
    ∃ b ≤ a, b.degree = 2*k+i ∧ i < b.support.card ∧
      ∀ j, mass c b j ≤ k + min i (countP c b.support j - 1) := by
  induction a using WellFounded.induction (measure (fun d : Exponent n => d.degree)).wf with
  | h a ih =>
  have hd := cut_le c a k i
  by_cases he : a.degree = 2*k+i
  · exact ⟨a,le_rfl,he,hs,sat c a k i (he ▸ hc)⟩
  obtain ⟨x,hx,hbig,hot⟩ := choose_drop c hk hs (by omega : 2*k+i < a.degree)
  obtain ⟨b,rfl⟩ := drop_pt hx
  have deg : (b + single x 1).degree = b.degree + 1 := by simp
  have size : i < b.support.card := by
    rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero,union_singleton] at hs hbig
    by_cases h : x ∈ b.support
    · simpa [h] using hs
    rw [card_insert_of_notMem h] at hbig
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp h] at hbig
    omega
  have keep : 2*k+i ≤ cut c k i b := by
    let f := cap c k i (b + single x 1)
    let g := cap c k i b
    have rest : ∑ j ∈ univ.erase (c x), f j = ∑ j ∈ univ.erase (c x), g j := by
      apply sum_congr rfl
      intro j hj
      have ne := (mem_erase.mp hj).1.symm
      simp [f,g,cap,mass_pt,count_pt,ne]
    have step : f (c x) ≤ g (c x) + 1 := by
      simp only [f,g,cap,mass_pt,count_pt,if_true]
      split <;> omega
    unfold cut at hot hc ⊢
    rw [← add_sum_erase _ g (mem_univ (c x)), ← rest]
    rw [← add_sum_erase _ f (mem_univ (c x))] at hc
    rcases hot with eq|gt
    · rw [← add_sum_erase _ f (mem_univ (c x))] at eq
      omega
    have same : f (c x) ≤ g (c x) := by
      by_cases h : x ∈ b.support
      · simp [f,g,cap,mass_pt,count_pt,h] at gt ⊢
        omega
      · simp [f,g,cap,mass_pt,count_pt,h,Finsupp.notMem_support_iff.mp h] at gt ⊢
        omega
    omega
  obtain ⟨d,hle,heq,h⟩ := ih b (show b.degree < (b + single x 1).degree by omega) size keep
  exact ⟨d,hle.trans le_self_add,heq,h⟩

lemma three_sum (f : Fin n → ℕ) {r s t : Fin n} (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) : f r + f s + f t ≤ ∑ j, f j := by
  have h := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ ({r,s,t} : Finset _)) (fun _ _ _ => Nat.zero_le _)
  simpa [hrs,hrt,hst,add_assoc] using h

lemma pick (ha : a.support.Nonempty) (T : Fin n → Prop) (he : ∀ j, T j → 0 < mass c a j)
    (few : ∀ r s t, T r → T s → T t → r ≠ s → r ≠ t → s ≠ t → False)
    (diff : ∀ r, ∃ y ∈ a.support, c y ≠ r) :
    ∃ x ∈ a.support, ∃ y ∈ a.support, c x ≠ c y ∧ ∀ j, T j → j = c x ∨ j = c y := by
  have first : ∃ x ∈ a.support, (∃ j, T j) → T (c x) := by
    by_cases h : ∃ j, T j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨x,hx,e⟩ := (mass_pos c).mp (he j hj)
      exact ⟨x,hx,fun _ => e.symm ▸ hj⟩
    · obtain ⟨x,hx⟩ := ha
      exact ⟨x,hx,fun hh => (h hh).elim⟩
  obtain ⟨x,hx,ht⟩ := first
  by_cases h : ∃ j, T j ∧ c x ≠ j
  · obtain ⟨j,hj,ne⟩ := h
    obtain ⟨y,hy,rfl⟩ := (mass_pos c).mp (he j hj)
    refine ⟨x,hx,y,hy,ne,fun z hz => ?_⟩
    by_contra! bad
    exact few _ _ _ (ht ⟨z,hz⟩) hj hz ne bad.1.symm bad.2.symm
  · obtain ⟨y,hy,ne⟩ := diff (c x)
    exact ⟨x,hx,y,hy,ne.symm,fun z hz => .inl
      (Classical.byContradiction fun he => h ⟨z,hz,Ne.symm he⟩)⟩

lemma outside (j : Fin n) (h : mass c a j < a.degree) :
    ∃ y ∈ a.support, c y ≠ j := by
  by_contra! bad
  rw [mass_sum_support, filter_true_of_mem bad] at h
  exact lt_irrefl _ h

variable (hg : ∀ x y, G.Adj x y ↔ c x ≠ c y)
include hg

lemma power_exact (K : Type) [Field K] (hd : a.degree = 2*k)
    (hm : ∀ j, mass c a j ≤ k) :
    monomial a (1 : K) ∈ edgeIdeal K G ^ k := by
  induction k generalizing a with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    have hs : a.support.Nonempty := by
      by_contra! h
      rw [Finsupp.support_eq_empty.mp h] at hd
      simp at hd
    obtain ⟨x,hx,y,hy,ne,cover⟩ := pick c hs (fun j => k+1 ≤ mass c a j)
      (fun _ h => Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h)
      (by
        intro r s t hr hs ht rs rt st
        have h := three_sum (mass c a) rs rt st
        rw [total] at h
        omega)
      (fun j => outside c j (by have := hm j; omega))
    obtain ⟨b,rfl⟩ := drop_pt hy
    have hn : y ≠ x := fun h => ne (congrArg c h.symm)
    have hx' : x ∈ b.support := by simpa [Finsupp.mem_support_iff,Finsupp.single_apply,hn] using hx
    obtain ⟨d,rfl⟩ := drop_pt hx'
    simp only [map_add,Finsupp.degree_single] at hd
    have hd' : d.degree = 2*k := by omega
    have hm' (j) : mass c d j ≤ k := by
      have hh := hm j
      specialize cover j
      rw [mass_pt,mass_pt] at hh cover
      split_ifs at hh cover <;> grind
    rw [monomial_add_single,monomial_add_single,pow_one,pow_one,mul_assoc,pow_succ]
    exact Ideal.mul_mem_mul (ih hd' hm') (Ideal.subset_span ⟨x,y,(hg _ _).mpr ne,rfl⟩)

lemma power_span (K : Type) [Field K] (k : ℕ) :
    edgeIdeal K G ^ k = Ideal.span ((fun a => monomial a (1 : K)) ''
      {a : Exponent n | a.degree = 2*k ∧ ∀ j, mass c a j ≤ k}) := by
  induction k with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,eq_comm,Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0,by simp [mass],by simp⟩
  | succ k ih =>
    apply le_antisymm
    · rw [pow_succ,ih,edgeIdeal,Ideal.span_mul_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_,⟨a,⟨hd,hm⟩,rfl⟩,_,⟨x,y,hxy,rfl⟩,rfl⟩
      refine Ideal.subset_span ⟨a + single x 1 + single y 1, ⟨?_,?_⟩,?_⟩
      · simp; omega
      · intro j
        rw [mass_pt,mass_pt]
        have := (hg x y).mp hxy
        specialize hm j
        split_ifs <;> grind
      · simp [monomial_add_single,mul_assoc]
    · apply Ideal.span_le.mpr
      rintro _ ⟨a,⟨hd,hm⟩,rfl⟩
      exact power_exact c hg K hd hm

lemma power_test (K : Type) [Field K] (hk : 0 < k) :
    monomial a (1 : K) ∈ edgeIdeal K G ^ k ↔ 2*k ≤ cut c k 0 a := by
  rw [power_span c hg,mem_ideal_span_monomial_image]
  simp only [support_monomial,one_ne_zero,if_false,mem_singleton,forall_eq,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d,hd,h⟩
    refine le_trans ?_ (cut_mono c h k 0)
    rw [← hd.1,← total c]
    exact le_of_eq (sum_congr rfl fun j _ => by simp [cap,min_eq_left (hd.2 j)])
  · intro h
    have hs : 0 < a.support.card := by
      by_contra! hh
      have hdeg := h.trans (cut_le c a k 0)
      rw [Finsupp.support_eq_empty.mp (card_eq_zero.mp (by omega : a.support.card = 0))] at hdeg
      simp at hdeg
      omega
    obtain ⟨b,hb,hd,_,hm⟩ := trim c hk hs (by simpa)
    exact ⟨b,⟨by simpa using hd,by simpa using hm⟩,hb⟩

omit hg
lemma face_sub {J : Ideal (MvPolynomial (Fin n) K)} (hf : KoszulFace J a S) :
    S ⊆ a.support := fun _ hj => Finsupp.mem_support_iff.mpr (hf.1 _ hj).ne'

lemma units_le (h : S ⊆ a.support) : (∑ x ∈ S, single x 1 : Exponent n) ≤ a := by
  intro j
  by_cases hj : j ∈ S
  · simpa [Finsupp.finsetSum_apply,Finsupp.single_apply,hj] using
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hj))
  · simp [Finsupp.finsetSum_apply,Finsupp.single_apply,hj]

lemma units_mass (S : Support n) (j : Fin n) :
    mass c (∑ x ∈ S, single x 1) j = countP c S j := by
  unfold mass countP
  simp_rw [Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply, sum_boole]

lemma units_deg (S : Support n) :
    (∑ x ∈ S, single x 1 : Exponent n).degree = S.card := by simp

-- Signed contraction from @Falcury, reduction #302209 (Apache-2.0).
theorem cone_boundary (r : Fin n) (z : Support n → K)
    (cycle : ∀ S, boundary z S = 0) :
    let w := fun S : Support n =>
      if r ∈ S then (-1 : K) ^ (S.filter fun v => v < r).card * z (S.erase r) else 0
    ∀ S, boundary w S = z S := by
  intro w
  let s (S : Support n) (j : Fin n) := (-1 : K) ^ (S.filter fun v => v < j).card
  have sq (S : Support n) (j : Fin n) : s S j * s S j = 1 := by
    unfold s
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  have self (S : Support n) (hr : r ∉ S) : w (insert r S) = s S r * z S := by
    simp [w,s,filter_insert,hr]
  have sign (S : Support n) (j t : Fin n) (ht : t ∉ S) :
      s (insert t S) j = if t < j then -s S j else s S j := by
    unfold s
    rw [filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (fun h => ht (mem_filter.mp h).1),pow_succ,mul_neg_one]
    · rfl
  intro U
  by_cases hu : r ∈ U
  · let S := U.erase r
    have hr : r ∉ S := notMem_erase _ _
    have eq : U = insert r S := (insert_erase hu).symm
    rw [eq]
    let L := univ.filter (fun j => j ∉ S)
    have mem : r ∈ L := mem_filter.mpr ⟨mem_univ _,hr⟩
    have cut : univ.filter (fun j => j ∉ insert r S) = L.erase r := by
      ext j
      simp [L]
    let f (j : Fin n) := s S j * z (insert j S)
    have zero : ∑ j ∈ L, f j = 0 := cycle S
    rw [← add_sum_erase _ f mem] at zero
    have rem : ∑ j ∈ L.erase r, f j = -f r := by
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans zero)
    unfold boundary
    rw [cut]
    change ∑ j ∈ L.erase r, s (insert r S) j * w (insert j (insert r S)) = z (insert r S)
    calc
      _ = ∑ j ∈ L.erase r, -s S r * f j := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        have nj := (mem_filter.mp hj).2
        rw [insert_comm j r,self _ (by simp [hr,ne.symm]), sign S j r hr,sign S r j nj]
        unfold f
        rcases lt_or_gt_of_ne ne with lt|lt
        · rw [if_neg lt.not_gt,if_pos lt]; ring
        · rw [if_pos lt,if_neg lt.not_gt]; ring
      _ = z (insert r S) := by
        rw [← mul_sum,rem,neg_mul_neg]
        unfold f
        rw [← mul_assoc,sq,one_mul]
  · unfold boundary
    rw [sum_eq_single_of_mem r (mem_filter.mpr ⟨mem_univ _,hu⟩)]
    · change s U r * w (insert r U) = z U
      rw [self U hu,← mul_assoc,sq,one_mul]
    · intro j _ ne
      simp [w,hu,Ne.symm ne]

lemma escape {J : Ideal (MvPolynomial (Fin n) K)} (h : HasKoszulHomology J a i)
    (r : Fin n) : ∃ S : Support n, S.card = i ∧ KoszulFace J a S ∧
      r ∉ S ∧ ¬ KoszulFace J a (insert r S) := by
  by_contra! bad
  obtain ⟨z,chain,cycle,notb⟩ := h
  apply notb
  refine ⟨_,?_,cone_boundary r z cycle⟩
  intro S hs
  by_cases mem : r ∈ S
  · have nz : z (S.erase r) ≠ 0 := by intro e; simp [e] at hs
    obtain ⟨size,face⟩ := chain _ nz
    have v := bad _ size face (notMem_erase _ _)
    rw [insert_erase mem] at v
    exact ⟨by rw [← size,card_erase_add_one mem],v⟩
  · simp [mem] at hs

lemma face_exists {J : Ideal (MvPolynomial (Fin n) K)} (h : HasKoszulHomology J a i) :
    ∃ S : Support n, S.card = i ∧ KoszulFace J a S := by
  obtain ⟨z,chain,_,notb⟩ := h
  by_contra! bad
  apply notb
  refine ⟨0,fun _ hs => (hs rfl).elim,fun S => ?_⟩
  have h0 : z S = 0 := by
    by_contra ne
    exact bad S (chain _ ne).1 (chain _ ne).2
  simp [boundary,h0]

lemma hom_size {J : Ideal (MvPolynomial (Fin n) K)} (h : HasKoszulHomology J a i)
    (hi : 0 < i) : i < a.support.card := by
  obtain ⟨S,hs,hf⟩ := face_exists h
  obtain ⟨r,hr⟩ := card_pos.mp (hs.symm ▸ hi : 0 < S.card)
  obtain ⟨T,ht,hg,hn,_⟩ := escape h r
  have := card_le_card (insert_subset (face_sub hf hr) (face_sub hg))
  rw [card_insert_of_notMem hn,ht] at this
  exact this

include hg
lemma mass_limit (hk : 0 < k) (h : HasKoszulHomology (edgeIdeal K G ^ k) a i)
    (j : Fin n) : mass c a j ≤ k + (countP c a.support j - 1) := by
  by_contra! bad
  obtain ⟨x,hx,hj⟩ := (mass_pos c).mp (show 0 < mass c a j by omega)
  obtain ⟨S,_,hf,hn,no⟩ := escape h x
  apply no
  have sub := insert_subset hx (face_sub hf)
  refine ⟨fun y hy => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (sub hy)),?_⟩
  let b := a - ∑ t ∈ insert x S, single t 1
  have e : b + (∑ t ∈ insert x S, single t 1) = a := tsub_add_cancel_of_le (units_le sub)
  have eq : a - (∑ t ∈ S, single t 1) = b + single x 1 := by
    rw [sum_insert hn,← add_assoc] at e
    exact tsub_eq_of_eq_add e.symm
  have top : k ≤ mass c b j := by
    have he := congrArg (fun d => mass c d j) e
    simp only [mass_add,units_mass] at he
    have := count_mono c sub j
    omega
  have yes := (power_test c hg K hk).mp hf.2
  rw [eq] at yes
  apply (power_test c hg K hk).mpr
  refine yes.trans (le_of_eq (sum_congr rfl fun l _ => ?_))
  by_cases hl : c x = l
  · subst l
    rw [← hj] at top
    change cap c k 0 (b + single x 1) (c x) = cap c k 0 b (c x)
    simp [cap,mass_pt,min_eq_right top,min_eq_right (show k ≤ mass c b (c x) + 1 by omega)]
  · change cap c k 0 (b + single x 1) l = cap c k 0 b l
    simp [cap,mass_pt,hl]

lemma face_data (hf : KoszulFace (edgeIdeal K G ^ k) a S) :
    ∃ b : Exponent n, b.degree = 2*k ∧ (∀ j, mass c b j ≤ k) ∧
       b + (∑ x ∈ S, single x 1) ≤ a := by
  have m := hf.2
  rw [power_span c hg,mem_ideal_span_monomial_image] at m
  obtain ⟨b,⟨hd,hm⟩,hb⟩ := m (a - ∑ j ∈ S, single j 1) (by simp [support_monomial])
  exact ⟨b,hd,hm,(add_le_add hb le_rfl).trans (tsub_add_cancel_of_le (units_le (face_sub hf))).le⟩

lemma necessary (hk : 0 < k) (h : HasKoszulHomology (edgeIdeal K G ^ k) a i) :
    2*k+i ≤ cut c k i a := by
  obtain ⟨S,hs,hf⟩ := face_exists h
  obtain ⟨b,hd,hm,hle⟩ := face_data c hg hf
  let d := b + ∑ x ∈ S, single x 1
  have eq : d.degree = 2*k+i := by simp [d,hd,hs]
  rw [← eq, ← total c]
  apply sum_le_sum
  intro j _
  have hma : mass c d j ≤ mass c a j := sum_le_sum fun x _ => hle x
  have half : mass c d j ≤ k+i := by
    unfold d
    rw [mass_add,units_mass]
    have hh : countP c S j ≤ S.card := card_le_card (filter_subset _ _)
    have := hm j
    omega
  have := mass_limit c hg hk h j
  unfold cap
  omega

omit hg
/-- Enlarge a cycle by coning it to two vertices with opposite signs.
The first apex is fresh, so the result cannot vanish. -/
lemma double_cone (z : Support n → K) (hc : ∀ S, boundary z S = 0)
    (hn : ∃ S, z S ≠ 0) (hx : ∀ S, z S ≠ 0 → x ∉ S) (ne : x ≠ y) :
    ∃ w : Support n → K, (∀ S, boundary w S = 0) ∧ (∃ S, w S ≠ 0) ∧
    ∀ T, w T ≠ 0 → ∃ S, z S ≠ 0 ∧ ∃ t, (t = x ∨ t = y) ∧ t ∉ S ∧ T = insert t S := by
  let v (t : Fin n) (S : Support n) :=
    if t ∈ S then (-1 : K) ^ (S.filter fun r => r < t).card * z (S.erase t) else 0
  have supp (t : Fin n) (T : Support n) (h : v t T ≠ 0) :
      t ∈ T ∧ z (T.erase t) ≠ 0 := by
    constructor
    · by_contra he; simp [v,he] at h
    · intro he; simp [v,he] at h
  refine ⟨fun S => v x S - v y S,?_,?_,?_⟩
  · intro S
    change boundary (fun T => v x T - v y T) S = 0
    simp only [boundary,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((cone_boundary x z hc S).trans (cone_boundary y z hc S).symm)
  · obtain ⟨S,hS⟩ := hn
    have hh := hx S hS
    have hz : v y (insert x S) = 0 := by
      by_contra bad
      exact hx _ (supp _ _ bad).2 (mem_erase.mpr ⟨ne,mem_insert_self _ _⟩)
    refine ⟨insert x S,?_⟩
    simp only [hz,sub_zero]
    simp [v,hh,hS]
  · intro T h
    by_cases ht : v x T = 0
    · have hy : v y T ≠ 0 := fun e => h (by simp [ht,e])
      exact ⟨_,(supp _ _ hy).2,y,.inr rfl,notMem_erase _ _,(insert_erase (supp _ _ hy).1).symm⟩
    · exact ⟨_,(supp _ _ ht).2,x,.inl rfl,notMem_erase _ _,(insert_erase (supp _ _ ht).1).symm⟩

lemma pick_cycle (hd : a.degree = 2*k+(i+1)) (hs : i+1 < D.card)
    (hm : ∀ j, mass c a j ≤ k + min (i+1) (countP c D j - 1)) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ (mass c a (c x) ≤ k ∨ c x = c y) ∧
      ∀ j, c x ≠ j → mass c a j ≤ k+i := by
  have choose : ∃ x ∈ D, ∀ j, c x ≠ j → mass c a j ≤ k+i := by
    by_cases h : ∃ j, k+i < mass c a j
    · obtain ⟨j,hj⟩ := h
      have := hm j
      have ne : 0 < countP c D j := by omega
      obtain ⟨x,hx⟩ := card_pos.mp ne
      obtain ⟨hxD,rfl⟩ := mem_filter.mp hx
      refine ⟨x,hxD,fun l hl => ?_⟩
      have := two_mass c a hl
      omega
    · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < D.card)
      exact ⟨x,hx,fun j _ => le_of_not_gt fun he => h ⟨j,he⟩⟩
  obtain ⟨x,hx,h⟩ := choose
  by_cases le : mass c a (c x) ≤ k
  · obtain ⟨y,hy,ne⟩ := exists_mem_ne (by omega : 1 < D.card) x
    exact ⟨x,hx,y,hy,ne.symm,.inl le,h⟩
  · have := hm (c x)
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (by omega : 1 < countP c D (c x)) x
    exact ⟨x,hx,y,(mem_filter.mp hy).1,ne.symm,.inr (mem_filter.mp hy).2.symm,h⟩

/-- Nonzero cycles in the smallest possible total degree.
Keep a set of available coordinates through the induction. -/
lemma cycles (K : Type) [Field K] (hd : a.degree = 2*k+i) (hs : i < D.card)
    (sub : D ⊆ a.support)
    (hm : ∀ j, mass c a j ≤ k + min i (countP c D j - 1)) :
    ∃ z : Support n → K, (∀ S, boundary z S = 0) ∧ (∃ S, z S ≠ 0) ∧
      ∀ S, z S ≠ 0 → S.card = i ∧ S ⊆ D ∧
        ∀ j, mass c a j ≤ k + countP c S j := by
  induction i generalizing a D with
  | zero =>
    refine ⟨fun S => if S = ∅ then 1 else 0,?_,⟨∅,by simp⟩,?_⟩
    · intro S; simp [boundary]
    · intro S h
      by_cases e : S = ∅
      · subst S
        simpa [countP] using hm
      · simp [e] at h
  | succ i ih =>
    obtain ⟨x,hx,y,hy,ne,ok,rest⟩ := pick_cycle c hd hs hm
    obtain ⟨b,rfl⟩ := drop_pt (sub hx)
    have hd' : b.degree = 2*k+i := by simp at hd; omega
    have hs' : i < (D.erase x).card := by rw [card_erase_of_mem hx]; omega
    have sub' : D.erase x ⊆ b.support := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      simpa [Finsupp.mem_support_iff,Finsupp.single_apply,hne.symm] using sub hj
    have hm' (j) : mass c b j ≤ k + min i (countP c (D.erase x) j - 1) := by
      have h := hm j
      specialize rest j
      rw [mass_pt,count_erase c hx] at h
      rw [mass_pt] at rest
      split_ifs at h rest <;> omega
    obtain ⟨z,hc,hn,hz⟩ := ih hd' hs' sub' hm'
    obtain ⟨w,hw,nw,step⟩ := double_cone z hc hn
      (fun S h hh => (mem_erase.mp ((hz S h).2.1 hh)).1 rfl) ne
    refine ⟨w,hw,nw,?_⟩
    intro T hT
    obtain ⟨S,hS,t,ht,nt,rfl⟩ := step T hT
    obtain ⟨size,st,part⟩ := hz S hS
    have td : t ∈ D := by rcases ht with rfl|rfl <;> assumption
    refine ⟨by rw [card_insert_of_notMem nt,size],insert_subset td (st.trans (erase_subset _ _)),?_⟩
    intro j
    have e := count_erase c (mem_insert_self t S) j
    rw [erase_insert nt] at e
    have := part j
    rw [mass_pt,e]
    rw [mass_pt] at ok
    split_ifs <;> grind

include hg
lemma attain (K : Type) [Field K] (hd : a.degree = 2*k+i) (hs : i < a.support.card)
    (hm : ∀ j, mass c a j ≤ k + min i (countP c a.support j - 1)) :
    HasKoszulHomology (edgeIdeal K G ^ k) a i := by
  obtain ⟨z,hc,hn,hz⟩ := cycles c K hd hs (Subset.refl _) hm
  refine ⟨z,?_,hc,?_⟩
  · intro S h
    obtain ⟨he,sub,part⟩ := hz S h
    refine ⟨he,fun _ hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (sub hj)),?_⟩
    let b := a - ∑ x ∈ S, single x 1
    have e : b + (∑ x ∈ S, single x 1) = a := tsub_add_cancel_of_le (units_le sub)
    apply power_exact c hg K
    · have eh := congrArg Finsupp.degree e
      rw [map_add,units_deg,he] at eh
      change b.degree = _
      omega
    · intro j
      have eh := congrArg (fun d => mass c d j) e
      simp only [mass_add,units_mass] at eh
      change mass c b j ≤ k
      specialize part j
      omega
  · rintro ⟨w,hw,hb⟩
    have zero (T) : w T = 0 := by
      by_contra h
      obtain ⟨size,face⟩ := hw T h
      obtain ⟨b,hb,_,le⟩ := face_data c hg face
      have dd : (b + ∑ x ∈ T, single x 1).degree ≤ a.degree := by
        rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum]
        exact sum_le_sum fun x _ => le x
      rw [map_add,units_deg,hb,size] at dd
      omega
    obtain ⟨T,ht⟩ := hn
    exact ht (by rw [← hb]; simp [boundary,zero])

/-- Exact membership test, including non-minimal monomials. -/
lemma shift_test (p : MvPolynomial (Fin n) K) (hi : 0 < i) (hk : 0 < k) :
    p ∈ shiftIdeal (edgeIdeal K G ^ k) i ↔
      ∀ a ∈ p.support, i < a.support.card ∧ 2*k+i ≤ cut c k i a := by
  have e : shiftIdeal (edgeIdeal K G ^ k) i =
      Ideal.span ((fun a => monomial a (1 : K)) ''
        {a | HasKoszulHomology (edgeIdeal K G ^ k) a i}) := by
    unfold shiftIdeal
    congr 1
    ext f
    simp [eq_comm]
  rw [e,mem_ideal_span_monomial_image]
  constructor
  · intro h a ha
    obtain ⟨b,hb,hba⟩ := h a ha
    exact ⟨(hom_size hb hi).trans_le (card_le_card (Finsupp.support_mono hba)),
      (necessary c hg hk hb).trans (cut_mono c hba k i)⟩
  · intro h a ha
    obtain ⟨hs,hc⟩ := h a ha
    obtain ⟨b,hba,hd,hs',hm⟩ := trim c hk hs hc
    exact ⟨b,attain c hg K hd hs' hm,hba⟩

omit hg
lemma up (h : c x ≠ c y) (i k : ℕ) (a : Exponent n) :
    cut c k i a + 2 ≤ cut c (k+1) i (a + single x 1 + single y 1) := by
  have step (j : Fin n) :
      cap c k i a j + (if c x = j then 1 else 0) + (if c y = j then 1 else 0) ≤
        cap c (k+1) i (a + single x 1 + single y 1) j := by
    have le : a ≤ a + single x 1 + single y 1 := le_self_add.trans le_self_add
    have := count_mono c (Finsupp.support_mono le) j
    unfold cap
    rw [mass_pt,mass_pt]
    split_ifs with e f g
    · exact (h (e.trans f.symm)).elim
    all_goals omega
  have hh := sum_le_sum (s := univ) (fun j _ => step j)
  simpa [sum_add_distrib,cut,add_assoc] using hh

lemma outside_cut (j : Fin n) (h : 2*k+i ≤ cut c k i a) :
    k + mass c a j ≤ a.degree := by
  unfold cut at h
  rw [← add_sum_erase _ _ (mem_univ j)] at h
  have le : ∑ l ∈ univ.erase j, cap c k i a l ≤ ∑ l ∈ univ.erase j, mass c a l :=
    sum_le_sum fun _ _ => min_le_left _ _
  have lim : cap c k i a j ≤ k+i := by unfold cap; omega
  rw [← total c,← add_sum_erase _ _ (mem_univ j)]
  omega

lemma down (hi : i ≤ k) (hk : 0 < k) (edges : ∃ x y, c x ≠ c y)
    (all : ∀ x y, c x ≠ c y →
      i < (a + single x 1 + single y 1).support.card ∧
      2*(k+1)+i ≤ cut c (k+1) i (a + single x 1 + single y 1)) :
    i < a.support.card ∧ 2*k+i ≤ cut c k i a := by
  obtain ⟨u,v,uv⟩ := edges
  have hdeg := (all u v uv).2.trans (cut_le c _ _ _)
  simp only [map_add,Finsupp.degree_single] at hdeg
  have ha : a.support.Nonempty := by
    by_contra! hh
    rw [Finsupp.support_eq_empty.mp hh] at hdeg
    simp at hdeg
    omega
  have diff (j) : ∃ y ∈ a.support, c y ≠ j := by
    by_contra! bad
    obtain ⟨x,hx⟩ := ha
    have hj := bad x hx
    have eq : mass c a j = a.degree := by
      rw [mass_sum_support,filter_true_of_mem bad]; rfl
    obtain ⟨y,ne⟩ : ∃ y, c x ≠ c y := by
      by_cases hu : c x = c u
      · exact ⟨v,hu ▸ uv⟩
      exact ⟨u,hu⟩
    have hh := outside_cut c j (all x y ne).2
    rw [mass_pt,mass_pt] at hh
    simp only [map_add,Finsupp.degree_single,hj,if_true,eq] at hh
    omega
  have size {x y : Fin n} (hx : x ∈ a.support) (hy : y ∈ a.support) :
      (a + single x 1 + single y 1).support = a.support := by
    simp [Finsupp.support_add_eq_union,hx,hy]
  constructor
  · obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy,ne⟩ := diff (c x)
    simpa only [size hx hy] using (all x y ne.symm).1
  by_contra! low
  let T (j : Fin n) := cap c k i a j < mass c a j
  have pos (j) (h : T j) : 0 < mass c a j := (Nat.zero_le _).trans_lt h
  have high (j) (h : T j) : k ≤ cap c k i a j := by
    unfold T cap at h
    unfold cap
    omega
  have few : ∀ r s t, T r → T s → T t → r ≠ s → r ≠ t → s ≠ t → False := by
    intro r s t hr hs ht rs rt st
    have := three_sum (cap c k i a) rs rt st
    unfold cut at low
    have := high r hr
    have := high s hs
    have := high t ht
    omega
  obtain ⟨x,hx,y,hy,ne,cover⟩ := pick c ha T pos few diff
  have h := (all x y ne).2
  have step (j : Fin n) :
      cap c (k+1) i (a + single x 1 + single y 1) j ≤
        cap c k i a j + (if c x = j then 1 else 0) + (if c y = j then 1 else 0) := by
    have hot := cover j
    unfold T cap at hot
    unfold cap
    rw [mass_pt,mass_pt,size hx hy]
    split_ifs with e f g
    · exact (ne (e.trans f.symm)).elim
    · omega
    · omega
    · have lim := le_of_not_gt fun he => (hot he).elim (Ne.symm e) (Ne.symm g)
      omega
  have rev := sum_le_sum (s := univ) (fun j _ => step j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at rev
  unfold cut at h low
  omega

include hg
/-- Each monomial outside the old shift has some edge taking it outside
the new shift. Every edge takes the old shift into the new shift. -/
lemma cancel_shift (hi : 0 < i) (hk : i ≤ k) (nonempty : G ≠ ⊥)
    (p : MvPolynomial (Fin n) K) :
    p ∈ shiftIdeal (edgeIdeal K G ^ k) i ↔
      ∀ x y, G.Adj x y → p * monomial (single x 1 + single y 1) 1 ∈
        shiftIdeal (edgeIdeal K G ^ (k+1)) i := by
  rw [shift_test c hg p hi (hi.trans_le hk)]
  constructor
  · intro hp x y hxy
    apply (shift_test c hg _ hi (Nat.succ_pos _)).mpr
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    have e : b = single x 1 + single y 1 := mem_singleton.mp (support_monomial_subset hb)
    rw [e,← add_assoc]
    obtain ⟨hs,hc⟩ := hp a ha
    have hh := up c ((hg x y).mp hxy) i k a
    change cut c k i a + 2 ≤ cut c k.succ i _ at hh
    refine ⟨hs.trans_le (card_le_card (Finsupp.support_mono (le_self_add.trans le_self_add))),?_⟩
    omega
  · intro h a ha
    have ex : ∃ x y, c x ≠ c y := by
      by_contra! bad
      apply nonempty
      ext u v
      simp [hg,bad u v]
    apply down c hk (hi.trans_le hk) ex
    intro x y ne
    rw [add_assoc]
    apply (shift_test c hg _ hi (Nat.succ_pos _)).mp (h x y ((hg x y).mpr ne))
    rw [mem_support_iff,coeff_mul_monomial,mul_one]
    exact mem_support_iff.mp ha

omit hg

-- The finite-intersection method is also used by @mrcoven94 in R1.H2.R1.H2.
lemma transfer {R : Type} [CommRing R] [IsNoetherianRing R] {J L : Ideal R}
    {E : Type} [Fintype E] (m : E → R)
    (h : ∀ f, f ∈ J ↔ ∀ e, f * m e ∈ L) :
    associatedPrimes R (R ⧸ J) ⊆ associatedPrimes R (R ⧸ L) := by
  intro P hp
  obtain ⟨prime,q,hq⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
  let A (e : E) : Ideal R :=
    (⊥ : Submodule R (R ⧸ L)).colon {Ideal.Quotient.mk L (f * m e)}
  have eq : P = univ.inf A := by
    ext g
    rw [hq,Submodule.mem_colon_singleton,Submodule.mem_bot]
    change Ideal.Quotient.mk J (g*f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,h,Finset.inf_eq_iInf]
    simp only [Submodule.mem_iInf,mem_univ,forall_true_left]
    apply forall_congr'
    intro e
    rw [mul_assoc]
    unfold A
    rw [Submodule.mem_colon_singleton,Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨e,he,hle⟩ := prime.inf_le'.mp eq.ge
  exact isAssociatedPrime_iff.mpr ⟨prime,Ideal.Quotient.mk L (f * m e),
    le_antisymm (eq.le.trans (inf_le he)) hle⟩

include hg
theorem multipartite (K : Type) [Field K] (nonempty : G ≠ ⊥) (hi : 0 < i) (hk : i ≤ k) :
    associatedToQuotient (shiftIdeal (edgeIdeal K G ^ k) i) ⊆
      associatedToQuotient (shiftIdeal (edgeIdeal K G ^ (k+1)) i) := by
  let E := {e : Fin n × Fin n // G.Adj e.1 e.2}
  apply transfer (fun e : E => monomial (single e.val.1 1 + single e.val.2 1) (1 : K))
  intro p
  rw [cancel_shift c hg hi hk nonempty]
  exact ⟨fun h e => h _ _ e.property,fun h x y he => h ⟨(x,y),he⟩⟩
omit hg

/-- A support containment suffices for one containment of radicals.
An exponent bound depending on the source monomial is enough. -/
lemma rad_le {J L : Ideal (MvPolynomial (Fin n) K)}
    (h : ∀ a : Exponent n, HasKoszulHomology J a i →
      ∃ b : Exponent n, HasKoszulHomology L b i ∧ b.support ⊆ a.support) :
    (shiftIdeal J i).radical ≤ (shiftIdeal L i).radical := by
  rw [Ideal.radical_le_radical_iff]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,e⟩ := h a ha
  have le : b ≤ b.degree • a := by
    apply (Finsupp.le_iff _ _).mpr
    intro j hj
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact (Finsupp.le_degree j b).trans (Nat.le_mul_of_pos_right _
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (e hj))))
  obtain ⟨d,hd⟩ := le_iff_exists_add.mp le
  refine ⟨b.degree,?_⟩
  rw [monomial_pow,one_pow,hd,← mul_one (1 : K),← monomial_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨b,hb,rfl⟩)

lemma support_transfer {J L : Ideal (MvPolynomial (Fin n) K)}
    (h : ∀ S : Support n,
      (∃ a : Exponent n, HasKoszulHomology J a i ∧ a.support ⊆ S) ↔
      ∃ b : Exponent n, HasKoszulHomology L b i ∧ b.support ⊆ S)
    {P : Ideal (MvPolynomial (Fin n) K)} (hp : (shiftIdeal J i).IsMinimalPrime P) :
    P ∈ associatedToQuotient (shiftIdeal L i) := by
  have eq : (shiftIdeal J i).radical = (shiftIdeal L i).radical :=
    le_antisymm (rad_le fun a ha => (h a.support).mp ⟨a,ha,Subset.refl _⟩)
      (rad_le fun a ha => (h a.support).mpr ⟨a,ha,Subset.refl _⟩)
  apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
  rw [Ideal.annihilator_quotient,← Ideal.radical_minimalPrimes,← eq,Ideal.radical_minimalPrimes]
  exact hp

/-- On the remaining graphs, compare existence of Betti degrees supported
in an arbitrary vertex set. This step has no associated primes in it. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 2 ≤ i → i < n → i ≤ k →
    (¬ ∃ c : Fin n → Fin n, ∀ x y, G.Adj x y ↔ c x ≠ c y) →
    ∀ S : Support n,
      (∃ a : Exponent n, HasKoszulHomology (edgeIdeal K G ^ k) a i ∧ a.support ⊆ S) ↔
      ∃ b : Exponent n, HasKoszulHomology (edgeIdeal K G ^ (k+1)) b i ∧ b.support ⊆ S

/-- Embedded primes containing the original edge ideal (vertex covers). -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 2 ≤ i → i < n → i ≤ k →
    (¬ ∃ c : Fin n → Fin n, ∀ x y, G.Adj x y ↔ c x ≠ c y) →
    ∀ P ∈ associatedToQuotient (shiftIdeal (edgeIdeal K G ^ k) i),
      ¬ (shiftIdeal (edgeIdeal K G ^ k) i).IsMinimalPrime P →
      edgeIdeal K G ≤ P →
      P ∈ associatedToQuotient (shiftIdeal (edgeIdeal K G ^ (k+1)) i)

/-- Embedded primes missing an edge. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 2 ≤ i → i < n → i ≤ k →
    (¬ ∃ c : Fin n → Fin n, ∀ x y, G.Adj x y ↔ c x ≠ c y) →
    ∀ P ∈ associatedToQuotient (shiftIdeal (edgeIdeal K G ^ k) i),
      ¬ (shiftIdeal (edgeIdeal K G ^ k) i).IsMinimalPrime P →
      ¬ edgeIdeal K G ≤ P →
      P ∈ associatedToQuotient (shiftIdeal (edgeIdeal K G ^ (k+1)) i)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2501_07319_R1_H2_R1.H3 := by
  intro hs hc ho n K inst G i k hG hi _ hk
  by_cases size : i < n
  · by_cases part : ∃ c : Fin n → Fin n, ∀ x y, G.Adj x y ↔ c x ≠ c y
    · obtain ⟨c,adj⟩ := part
      exact multipartite c adj K hG (by omega) hk
    intro P hp
    by_cases hmin : (shiftIdeal (edgeIdeal K G ^ k) i).IsMinimalPrime P
    · exact support_transfer (hs n K G i k hG hi size hk part) hmin
    by_cases cover : edgeIdeal K G ≤ P
    · exact hc n K G i k hG hi size hk part P hp hmin cover
    · exact ho n K G i k hG hi size hk part P hp hmin cover
  · have zero (J : Ideal (MvPolynomial (Fin n) K)) : shiftIdeal J i = ⊥ := by
      apply le_bot_iff.mp
      apply Ideal.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      have hh := (hom_size ha (by omega)).trans_le (card_le_univ _)
      rw [Fintype.card_fin] at hh
      exact (size hh).elim
    rw [zero,zero]

end OMA.R_arxiv_2501_07319_R1_H2_R1_H3_R1
