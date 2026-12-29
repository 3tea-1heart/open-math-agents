import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1
import Mathlib

-- Reduction Erdos30.erdos_30.variants.O_one.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.variants.O_one.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1

/-!
Two widths, near-complete circles and sliding a cut in a Sidon set

Write n = 2k. The three arguments below are independent of H1 and H2.

* Count ordered collisions of sums of a mark and a shift. Every ordered pair
  of different shifts contributes exactly once unless its difference is absent.
  Projection gives a local bound on every arithmetic progression. At widths nt
  and 2nt the two windows share both end profiles. Completing the square and
  rounding 5(n²-M)/(16n) gives 25(n²-M)² + 32n² ≤ 96n³.
* Fold the signed differences modulo p ≥ M. If no four distinct marks have
  pair sums a distance p apart, each double occupancy has a repeated endpoint.
  Encoding the endpoint and the order of the other two marks costs at most
  four slots per mark. Even after erasing a mark this accounts for all but
  8n nonzero residues when p ≤ n²+n. A failure at p ≤ M+n already gives
  the desired estimate with constant 8.
* Minimize M at fixed n. A cut in the middle third has a following empty
  interval of length ⌊n/4⌋. Slide the whole right block into that interval.
  The central count cannot decrease and the progression bound restores both
  half bounds. Thus every positive slide meets an internal distance, while
  shift zero cannot. The resulting question about extension to zero uses
  two individually Sidon sets with disjoint internal distance sets.

The two remaining tasks are a gap bound for the near-complete circles and
a run extension for the blocks when every candidate period survives deletion.
Neither the two-width estimate nor the experiments establish linear error.
-/

open Finset

/-- Gap on a nearly complete difference circle after at most one deletion.
D lists positive distances. R witnesses a period by two disjoint pairs. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n M p : ℕ) (A U : Finset ℕ),
    let D := fun B : Finset ℕ =>
      ((B ×ˢ B).filter (fun z => z.1 < z.2)).image (fun z => z.2-z.1)
    let R := fun (B : Finset ℕ) (w : ℕ) =>
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ e ∈ B, a < b ∧ b < c ∧ c < e ∧ c+e=a+b+w
    882 ≤ n → Even n → M+8*n < n^2 →
    (A ⊆ Icc 1 M ∧ A.card=n ∧ 1 ∈ A ∧ M ∈ A ∧
     4*(A.filter (· ≤ M/2)).card < 3*n ∧ 4*(A.filter (M/2 < ·)).card < 3*n ∧
     n < 2*(A.filter (fun x => M/4 < x ∧ x ≤ 3*M/4)).card) →
    IsSidon (A : Set ℕ) →
    (25*(n^2-M)^2+32*n^2 ≤ 96*n^3 ∧
     ∀ b q m t : ℕ, 0 < q → 0 < t → n ≤ q*(t^2+2*t)+1 →
       let V := A ∩ ((range m).image (fun i => b+q*i))
       (n*V.card-(m+n*t))^2 ≤ (m+n*t)*(2*q*n*(t+1))) →
    (∀ w : ℕ, M ≤ w → w ≤ M+n → ∀ T : Finset ℕ, T.card ≤ 1 → R (A \ T) w) →
    M+n < p → p ≤ n^2+n → n^2+1 ≤ p+7*n → U.card ≤ 1 → ¬ R (A \ U) p →
    (Ico 1 p \ (D (A \ U) ∪ (D (A \ U)).image (fun x => p-x))).card ≤ 8*n →
    p ≤ M+C*n

/-- Extend a run of hits to shift zero. A hit means a cross distance exceeds
an internal distance by the specified shift. Only X and Y separately must be Sidon. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n M j : ℕ) (X Y : Finset ℕ),
    let A := X ∪ Y
    let D := fun B : Finset ℕ =>
      ((B ×ˢ B).filter (fun z => z.1 < z.2)).image (fun z => z.2-z.1)
    let R := fun (B : Finset ℕ) (w : ℕ) =>
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ e ∈ B, a < b ∧ b < c ∧ c < e ∧ c+e=a+b+w
    let hit := fun s : ℕ => ∃ x ∈ X, ∃ y ∈ Y, ∃ d ∈ D X ∪ D Y, y=x+d+s
    882 ≤ n → Even n → M+C*n < n^2 → M ≤ 3*j → 3*j ≤ 2*M →
    (∀ x ∈ X, x ≤ j) → (∀ y ∈ Y, j+n/4 < y) →
    IsSidon (X : Set ℕ) → IsSidon (Y : Set ℕ) → Disjoint (D X) (D Y) →
    (A ⊆ Icc 1 M ∧ A.card=n ∧ 1 ∈ A ∧ M ∈ A ∧
     4*(A.filter (· ≤ M/2)).card < 3*n ∧ 4*(A.filter (M/2 < ·)).card < 3*n ∧
     n < 2*(A.filter (fun x => M/4 < x ∧ x ≤ 3*M/4)).card) →
    (25*(n^2-M)^2+32*n^2 ≤ 96*n^3 ∧
     ∀ b q m t : ℕ, 0 < q → 0 < t → n ≤ q*(t^2+2*t)+1 →
       let V := A ∩ ((range m).image (fun i => b+q*i))
       (n*V.card-(m+n*t))^2 ≤ (m+n*t)*(2*q*n*(t+1))) →
    (∀ w : ℕ, M ≤ w → w ≤ n^2+n → ∀ T : Finset ℕ, T.card ≤ 1 → R (A \ T) w) →
    (∀ s : ℕ, 1 ≤ s → s ≤ n/4 → hit s) → hit 0

section Proof

private abbrev P := ℕ × ℕ
private def key (p : P) := p.1 + p.2
private def occ (A T : Finset ℕ) (y : ℕ) := ((A ×ˢ T).filter (fun p => key p=y)).card
private def meetings (A T : Finset ℕ) : Finset (P × P) :=
  (A ×ˢ T).offDiag.filter (fun p => key p.1 = key p.2)
private def gaps (A T : Finset ℕ) : Finset P :=
  T.offDiag.filter fun p => ∀ a ∈ A, ∀ b ∈ A, a+p.1 ≠ b+p.2

variable {A T J : Finset ℕ}

private lemma mass (h : ∀ p ∈ A ×ˢ T, key p ∈ J) :
    ∑ y ∈ J, occ A T y=A.card*T.card := by
  unfold occ
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem h,card_product]

private lemma submass (A T : Finset ℕ) (J : Finset ℕ) (U : Finset ℕ) (hU : U ⊆ A)
    (h : ∀ x ∈ U, ∀ t ∈ T, x+t ∈ J) :
    U.card*T.card ≤ ∑ y ∈ J, occ A T y := by
  unfold occ
  rw [sum_card_fiberwise_eq_card_filter,← card_product]
  apply card_le_card
  rintro ⟨x,t⟩ hp
  obtain ⟨hx,ht⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hU hx,ht⟩,h x hx t ht⟩

private lemma offCount {α : Type*} (s : Finset α) :
    s.offDiag.card+s.card=s.card^2 := by
  classical
  have h : s.offDiag= (s ×ˢ s) \ s.image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp only [mem_offDiag,mem_sdiff,mem_product,mem_image,Prod.mk.injEq]
    grind
  rw [h,sq,← card_product]
  have hle : s.image (fun x => (x,x)) ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨hx,hx⟩
  simpa only [card_image_of_injective _ (show Function.Injective (fun x : α => (x,x)) by
    intro x y he;exact congrArg Prod.fst he)] using card_sdiff_add_card_eq_card hle

private lemma sumSq (h : ∀ p ∈ A ×ˢ T, key p ∈ J) :
    ∑ y ∈ J, (occ A T y)^2=(meetings A T).card+A.card*T.card := by
  have one (y : ℕ) :
      (occ A T y)^2 = ((meetings A T).filter (fun p => key p.1=y)).card + occ A T y := by
    have eq : (meetings A T).filter (fun p => key p.1=y) =
        ((A ×ˢ T).filter (fun p => key p=y)).offDiag := by
      ext ⟨p,q⟩
      simp only [meetings,mem_filter,mem_offDiag]
      grind
    rw [eq]
    exact (offCount _).symm
  simp_rw [one]
  rw [sum_add_distrib,mass h,sum_card_fiberwise_eq_card_filter]
  have hJ : ∀ p ∈ meetings A T, key p.1 ∈ J :=
    fun p hp => h p.1 (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [filter_true_of_mem hJ]

private lemma countPairs (hA : IsSidon (A : Set ℕ)) (T : Finset ℕ) :
    (meetings A T).card+(gaps A T).card+T.card=T.card^2 := by
  let proj (p : P × P) : P := (p.1.2,p.2.2)
  have ok (p : P × P) (hp : p ∈ meetings A T) :
      p.1.1 ∈ A ∧ p.2.1 ∈ A ∧ p.1.2 ∈ T ∧ p.2.2 ∈ T ∧
      p.1.2 ≠ p.2.2 ∧ p.1.1+p.1.2=p.2.1+p.2.2 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp hp
    obtain ⟨ha,hi⟩ := mem_product.mp h1
    obtain ⟨hb,hj⟩ := mem_product.mp h2
    refine ⟨ha,hb,hi,hj,?_,he⟩
    intro h
    dsimp only [key] at he
    exact h3 (Prod.ext (by omega) h)
  have hi : Set.InjOn proj (meetings A T : Set (P × P)) := by
    rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ hp ⟨⟨c,z⟩,⟨d,w⟩⟩ hq he
    obtain ⟨ha,hb,_,_,hxy,h₁⟩ := ok _ hp
    obtain ⟨hc,hd,_,_,_,h₂⟩ := ok _ hq
    simp only [proj,Prod.mk.injEq] at he
    dsimp only at h₁ h₂ hxy
    rcases hA a ha c hc d hd b hb (show a+d=c+b by omega) with ⟨e,f⟩|⟨e,_⟩
    · exact Prod.ext (Prod.ext e he.1) (Prod.ext f.symm he.2)
    · omega
  have hm : (meetings A T).image proj=T.offDiag \ gaps A T := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hb,hx,hy,hxy,he⟩ := ok _ hq
      exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,fun h =>
        (mem_filter.mp h).2 _ ha _ hb he⟩
    · intro hp
      obtain ⟨hp,hg⟩ := mem_sdiff.mp hp
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      have hh : ¬ ∀ a ∈ A, ∀ b ∈ A, a+p.1 ≠ b+p.2 := fun h => hg (mem_filter.mpr ⟨hp,h⟩)
      push Not at hh
      obtain ⟨a,ha,b,hb,he⟩ := hh
      refine mem_image.mpr ⟨((a,p.1),(b,p.2)),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_product.mpr ⟨ha,hx⟩,mem_product.mpr ⟨hb,hy⟩,
        fun h => hxy (congrArg Prod.snd h)⟩,he⟩
  have hsub : gaps A T ⊆ T.offDiag := filter_subset _ _
  rw [← card_image_of_injOn hi,hm,card_sdiff_add_card_eq_card hsub,offCount]

private def variance (A T J : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ y ∈ J, ((occ A T y : ℤ)-t)^2

private lemma exactEnergy (h : ∀ p ∈ A ×ˢ T, key p ∈ J) (hA : IsSidon (A : Set ℕ)) (t : ℕ) :
    variance A T J t + (gaps A T).card + T.card + 2*t*(A.card:ℤ)*T.card =
      (T.card:ℤ)^2 + (A.card:ℤ)*T.card + J.card*(t:ℤ)^2 := by
  have h1 : ∑ y ∈ J, (occ A T y:ℤ)=(A.card:ℤ)*T.card := by exact_mod_cast mass h
  have h2 : ∑ y ∈ J, (occ A T y:ℤ)^2=((meetings A T).card:ℤ)+(A.card:ℤ)*T.card := by
    exact_mod_cast sumSq h
  have h3 : ((meetings A T).card:ℤ)+(gaps A T).card+T.card=(T.card:ℤ)^2 := by
    exact_mod_cast countPairs hA T
  unfold variance
  simp_rw [sub_sq,mul_right_comm (2:ℤ) _ (t:ℤ)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h1,h2,sum_const,nsmul_eq_mul]
  linear_combination h3

variable {n M L t : ℕ}

private lemma energy (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hT : T ⊆ Icc 0 L) (hw : T.card=n*t) :
    variance A T (Icc 1 (M+L)) t + (gaps A T).card + ((n:ℤ)^2-M)*(t:ℤ)^2 =
      n*t*((n:ℤ)-1) + (L:ℤ)*t^2 := by
  have h : ∀ p ∈ A ×ˢ T, key p ∈ Icc 1 (M+L) := by
    intro p hp
    obtain ⟨ha,hx⟩ := mem_product.mp hp
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hB ha)
    obtain ⟨_,hx2⟩ := mem_Icc.mp (hT hx)
    rw [mem_Icc,key]
    omega
  have he := exactEnergy h hA t
  rw [hw,hn,show (Icc 1 (M+L)).card=M+L by simp] at he
  push_cast at he
  linear_combination he

private lemma cauchy (R : Finset ℕ) (f : ℕ → ℤ) :
    (∑ y ∈ R, f y)^2 ≤ R.card * ∑ y ∈ R, (f y)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℤ)) f

private lemma project {R U : Finset ℕ} (hu : U ⊆ A) (hR : R ⊆ J)
    (h : ∀ a ∈ U, ∀ x ∈ T, a+x ∈ R) (hw : T.card=n*t) :
    ((n*U.card - R.card : ℕ) : ℤ)^2*(t:ℤ)^2 ≤ (R.card:ℤ)*variance A T J t := by
  have h0 : 0 ≤ variance A T J t := sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hh : n*U.card ≤ R.card
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (by positivity) h0
  let f (i : ℕ) := (occ A T i:ℤ)-t
  have hl : (↑(n*U.card - R.card : ℕ) : ℤ)*t ≤ ∑ y ∈ R, f y := by
    have hc := submass A T R U hu h
    rw [hw] at hc
    have hc' : (U.card:ℤ)*(n*t) ≤ ∑ y ∈ R, (occ A T y:ℤ) := by exact_mod_cast hc
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sub (lt_of_not_ge hh).le,Nat.cast_mul]
    linarith only [hc']
  have hv : ∑ y ∈ R, (f y)^2 ≤ variance A T J t :=
    sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => sq_nonneg _
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans
    ((cauchy R f).trans (mul_le_mul_of_nonneg_left hv (by positivity)))

private lemma intervalShift (n t : ℕ) : (range (n*t)) ⊆ Icc 0 (n*t) := by
  intro x hx
  exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hx).le⟩

private lemma globalBound (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n)
    {q : ℕ} (hs : n ≤ q*(t^2+2*t)+1)
    (hT : T ⊆ Icc 0 (q*(n*t))) (hw : T.card=n*t) :
    variance A T (Icc 1 (M+q*(n*t))) t + (gaps A T).card + ((n:ℤ)^2-M)*t^2 ≤
      2*q*(n:ℤ)*(t+1)*t^2 := by
  rw [energy hB hA hn hT hw]
  have h' : (n:ℤ)-1 ≤ q*((t:ℤ)^2+2*t) := by
    have hh : (n:ℤ) ≤ q*((t:ℤ)^2+2*t)+1 := by exact_mod_cast hs
    linarith only [hh]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (n:ℤ)*t)]

private lemma shifts (q n t : ℕ) (hq : 0 < q) :
    ∃ T : Finset ℕ, T ⊆ Icc 0 (q*(n*t)) ∧ T.card=n*t ∧
      ∀ z ∈ T, ∃ j < n*t, z=q*j := by
  refine ⟨(range (n*t)).image (fun x => q*x),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.mul_le_mul_left _ (mem_range.mp hi).le⟩
  · rw [card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_left hq h),card_range]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,rfl⟩

/-- Control of excess in a finite arithmetic progression, with truncated subtraction. -/
private lemma prog (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : M ≤ n^2)
    (b q m t : ℕ) (hq : 0 < q) (ht : 0 < t) (hs : n ≤ q*(t^2+2*t)+1) :
    let U := A ∩ ((range m).image (fun i => b+q*i))
    (n*U.card-(m+n*t))^2 ≤ (m+n*t)*(2*q*n*(t+1)) := by
  intro U
  obtain ⟨T,hT,hw,hsh⟩ := shifts q n t hq
  let J := Icc 1 (M+q*(n*t))
  let R := J ∩ (range (m+n*t)).image (fun j => b+q*j)
  have hR : R.card ≤ m+n*t := by
    exact (card_le_card inter_subset_right).trans (card_image_le.trans (card_range _).le)
  have hu : U ⊆ A := inter_subset_left
  have hm (a : ℕ) (ha : a ∈ U) (x : ℕ) (hx : x ∈ T) : a+x ∈ R := by
    refine mem_inter.mpr ⟨?_,?_⟩
    · obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hB (hu ha))
      have hx' := (mem_Icc.mp (hT hx)).2
      exact mem_Icc.mpr (by omega)
    · obtain ⟨i,hi,e⟩ := mem_image.mp (mem_inter.mp ha).2
      obtain ⟨j,hj,ej⟩ := hsh x hx
      exact mem_image.mpr ⟨i+j,mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) hj),
        by rw [mul_add,← add_assoc,e,ej]⟩
  have hE := globalBound hB hA hn hs hT hw
  have hM' : 0 ≤ (n:ℤ)^2-M := sub_nonneg.mpr (by exact_mod_cast hM)
  have hV : variance A T J t ≤ 2*q*(n:ℤ)*(t+1)*t^2 := by
    apply le_trans _ hE
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (mul_nonneg hM' (sq_nonneg _))
  have h' := (project hu (show R ⊆ J from inter_subset_left) hm hw).trans
    (mul_le_mul_of_nonneg_left hV (by positivity))
  rw [← mul_assoc] at h'
  have h'' : (n*U.card-R.card)^2 ≤ R.card*(2*q*n*(t+1)) := by
    exact_mod_cast le_of_mul_le_mul_right h' (by positivity : (0:ℤ) < (t:ℤ)^2)
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hR _) _).trans
    (h''.trans (Nat.mul_le_mul_right _ hR))

private def up (A : Finset ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
private def distances (A : Finset ℕ) := (up A).image (fun p => p.2-p.1)
private def mirrors (A : Finset ℕ) (P : ℕ) := (distances A).image (fun x => P-x)

private lemma twoUp (A : Finset ℕ) :
    2*(up A).card+A.card=A.card^2 := by
  have hu : up A ∪ (up A).image Prod.swap=A.offDiag := by
    ext ⟨a,b⟩
    simp only [up,mem_union,mem_image,mem_filter,mem_product,mem_offDiag,Prod.exists,
      Prod.swap_prod_mk,Prod.mk.injEq]
    grind
  have hd : Disjoint (up A) ((up A).image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    exact (mem_filter.mp hp).2.not_ge (mem_filter.mp hq).2.le
  have h := offCount A
  rw [← hu,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,← two_mul] at h
  exact h

private lemma distCount (hA : IsSidon (A : Set ℕ)) :
    2*(distances A).card+A.card=A.card^2 := by
  have hi : Set.InjOn (fun p : P => p.2-p.1) (↑(up A)) := by
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    obtain ⟨hq1,hq2⟩ := mem_product.mp hq
    dsimp only at he
    rcases hA _ hp2 _ hq2 _ hq1 _ hp1 (by omega) with ⟨e,f⟩|⟨e,_⟩
    · exact Prod.ext f.symm e
    · omega
  rw [distances,card_image_of_injOn hi,twoUp]

private lemma distLT (hB : A ⊆ Icc 1 M) {d : ℕ} (hd : d ∈ distances A) :
    1 ≤ d ∧ d < M := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hlt⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have := mem_Icc.mp (hB ha)
  have := mem_Icc.mp (hB hb)
  omega

/-- Nonzero residues that are missing from the signed differences. -/
private def holes (A : Finset ℕ) (p : ℕ) :=
  (Ico 1 p) \ (distances A ∪ mirrors A p)

private lemma wrapExact (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : 0 < M) (s : ℕ) :
    n^2 + 1 + (holes A (M+s)).card = M + s + n + (distances A ∩ mirrors A (M+s)).card := by
  have hm : (mirrors A (M+s)).card=(distances A).card := by
    unfold mirrors
    apply card_image_of_injOn
    intro d hd e he h
    obtain ⟨_,hd'⟩ := distLT hB hd
    obtain ⟨_,he'⟩ := distLT hB he
    dsimp only at h;omega
  have hh : distances A ∪ mirrors A (M+s) ⊆ Ico 1 (M+s) := by
    intro d hd
    rw [mem_Ico]
    rcases mem_union.mp hd with h|h
    · have := distLT hB h;omega
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have := distLT hB hx;omega
  have hc := card_sdiff_add_card_eq_card hh
  unfold holes
  rw [Nat.card_Ico] at hc
  have h := card_union_add_card_inter (distances A) (mirrors A (M+s))
  rw [hm] at h
  have hh' := distCount hA
  rw [hn] at hh'
  omega


private lemma wrapCount (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : 0 < M) (s : ℕ) :
    n^2 + 1 ≤ M + s + n + (distances A ∩ mirrors A (M+s)).card :=
  (Nat.le_add_right _ _).trans (wrapExact hB hA hn hM s).le

private lemma shiftFiber (A : Finset ℕ) (w j : ℕ) :
    occ A (range w) j = (A.filter fun a => a ≤ j ∧ j < a+w).card := by
  unfold occ
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,ht⟩ := mem_product.mp hp
    have := mem_range.mp ht
    dsimp only [key] at he
    exact mem_filter.mpr ⟨ha,by omega⟩
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    dsimp only [key] at hp' hq'
    exact Prod.ext he (by omega)
  · intro a ha
    obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨(a,j-a),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_range.mpr (by dsimp;omega)⟩,
       by dsimp [key];omega⟩,rfl⟩

private lemma sameLeft (hB : A ⊆ Icc 1 M) {w z i : ℕ} (hw : w ≤ z) (hi : i < w) :
    occ A (range w) (i+1) = occ A (range z) (i+1) := by
  rw [shiftFiber,shiftFiber]
  congr 1
  exact filter_congr (fun a ha => by have := mem_Icc.mp (hB ha);omega)

private lemma sameRight (hB : A ⊆ Icc 1 M) {w z i : ℕ} (hw : w ≤ z) :
    occ A (range w) (M+i+1) = occ A (range z) (M+(z-w)+i+1) := by
  rw [shiftFiber,shiftFiber]
  congr 1
  exact filter_congr (fun a ha => by have := mem_Icc.mp (hB ha);omega)

private def err (A : Finset ℕ) (w u i : ℕ) : ℤ :=
  ((occ A (range w) (i+1) : ℤ)-u)^2

private def bulk (A : Finset ℕ) (M w z u : ℕ) : ℤ :=
  ∑ i ∈ range (M+(z-w)-w), err A z u (w+i)

private lemma parts (A : Finset ℕ) (M w z u : ℕ) (hM : w ≤ M) (hz : w ≤ z) :
    variance A (range z) (Icc 1 (M+z)) u =
      bulk A M w z u +
        ∑ i ∈ range w, (err A z u i + err A z u (M+(z-w)+i)) := by
  have h : variance A (range z) (Icc 1 (M+z)) u = ∑ i ∈ range (M+z), err A z u i := by
    symm
    unfold variance
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]
      omega
    · intros;omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intros;rfl
  rw [h,show M+z=w+(M+(z-w)-w)+w by omega,sum_range_add,sum_range_add,
    show w+(M+(z-w)-w)=M+(z-w) by omega,sum_add_distrib]
  unfold bulk
  ring

private lemma jointVariance (hB : A ⊆ Icc 1 M)
    (w z u v : ℕ) (hw : w ≤ z) (hm : w ≤ M) :
    bulk A M w w u + bulk A M w z v + (w:ℤ)*((v:ℤ)-u)^2 ≤
      variance A (range w) (Icc 1 (M+w)) u + variance A (range z) (Icc 1 (M+z)) v := by
  have low (x : ℤ) :
      ((v:ℤ)-u)^2 ≤ 2*((x-u)^2+(x-v)^2) := by
    nlinarith only [sq_nonneg (2*x-u-v)]
  have h : (w:ℤ)*((v:ℤ)-u)^2 ≤ ∑ i ∈ range w,
      ((err A w u i + err A w u (M+(w-w)+i)) + (err A z v i + err A z v (M+(z-w)+i))) := by
    rw [show (w:ℤ)*((v:ℤ)-u)^2= ∑ _i ∈ range w, ((v:ℤ)-u)^2 by simp]
    apply sum_le_sum
    intro i hi
    simp only [err,Nat.sub_self,Nat.add_zero,← sameLeft hB hw (mem_range.mp hi),
      ← sameRight (i:=i) hB hw]
    linarith only [low (occ A (range w) (i+1)),low (occ A (range w) (M+i+1))]
  rw [parts A M w w u hm le_rfl,parts A M w z v hm hw]
  rw [sum_add_distrib] at h
  linarith only [h]

private def expense (A : Finset ℕ) (M n u v : ℕ) : ℤ :=
  bulk A M (n*u) (n*u) u + bulk A M (n*u) (n*v) v +
    (gaps A (range (n*u))).card + (gaps A (range (n*v))).card

private lemma cost (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ)) (hn : A.card=n)
    (u v : ℕ) (huv : u ≤ v) (hm : n*u ≤ M) :
    expense A M n u v + ((n:ℤ)^2-M)*(u^2+v^2 : ℤ) ≤
      n*((n:ℤ)-1)*(u+v) + n*(u^3+v^3-u*((v:ℤ)-u)^2) := by
  have h := jointVariance hB (n*u) (n*v) u v (Nat.mul_le_mul_left _ huv) hm
  have h1 := energy hB hA hn (intervalShift n u) (card_range _)
  have h2 := energy hB hA hn (intervalShift n v) (card_range _)
  push_cast at h h1 h2
  unfold expense
  linarith only [h,h1,h2]

private lemma expense_nonneg (A : Finset ℕ) (M n u v : ℕ) : 0 ≤ expense A M n u v := by
  have h (w z a : ℕ) : 0 ≤ bulk A M w z a := sum_nonneg (fun _ _ => sq_nonneg _)
  exact add_nonneg (add_nonneg (add_nonneg (h ..) (h ..)) (by positivity)) (by positivity)

private lemma pairBound (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ)) (hn : A.card=n)
    (hM : M ≤ n^2) (t : ℕ) (hm : n*t ≤ M)
    (hl : 16*n*t ≤ 5*(n^2-M)+8*n) (hu : 5*(n^2-M) ≤ 16*n*t+8*n) :
    32*(n:ℤ)*expense A M n t (2*t) + (25*((n:ℤ)^2-M)^2 + 32*n^2)*t ≤
      96*(n:ℤ)^3*t := by
  have h := cost hB hA hn t (2*t) (by omega) hm
  push_cast at h
  have hl' : 16*(n:ℤ)*t ≤ 5*(((n^2-M:ℕ)):ℤ)+8*n := by exact_mod_cast hl
  have hu' : 5*(((n^2-M:ℕ)):ℤ) ≤ 16*(n:ℤ)*t+8*n := by exact_mod_cast hu
  rw [Nat.cast_sub hM,Nat.cast_pow] at hl' hu'
  have hq : (5*((n:ℤ)^2-M)-16*n*t)^2 ≤ (8*(n:ℤ))^2 := by
    rw [sq_le_sq]
    exact (abs_le.mpr (by constructor <;> linarith only [hl',hu'])).trans (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℤ) ≤ 32*n),
    mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (t:ℤ))]

private lemma rounded (n D : ℕ) (hn : 0 < n) :
    let t := (5*D+8*n)/(16*n)
    16*n*t ≤ 5*D+8*n ∧ 5*D ≤ 16*n*t+8*n := by
  intro t
  refine ⟨Nat.mul_div_le _ _,?_⟩
  have hp : 0 < 16*n := by positivity
  have h : 5*D+8*n < (t+1)*(16*n) := (Nat.div_lt_iff_lt_mul hp).mp (by exact Nat.lt_succ_self _)
  rw [Nat.succ_mul t,mul_comm t] at h
  omega

private lemma smallWidth (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ)) (hn : A.card=n)
    (hn0 : 6 ≤ n) (hM : 0 < M) (t : ℕ)
    (hl : 16*n*t ≤ 5*(n^2-M)+8*n) :
    n*t ≤ M := by
  rw [mul_assoc 16] at hl
  have hb := wrapCount hB hA hn hM 0
  have ha : distances A ∩ mirrors A (M+0) ⊆ Ico 1 M := by
    intro d hd
    exact mem_Ico.mpr (distLT hB (mem_inter.mp hd).1)
  have hc := card_le_card ha
  rw [Nat.card_Ico] at hc
  have h : 6*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right n hn0
  omega

/-- Unconditional diameter estimate from the joint variance at two widths. -/
private lemma diameter (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ)) (hn : A.card=n)
    (hn0 : 6 ≤ n) (hM : 0 < M) (hM' : M ≤ n^2) :
    25*(n^2-M)^2+32*n^2 ≤ 96*n^3 := by
  let t := (5*(n^2-M)+8*n)/(16*n)
  obtain ⟨hl,hu⟩ := rounded n (n^2-M) (by omega)
  by_cases ht : t=0
  · change 5*(n^2-M) ≤ 16*n*t+8*n at hu
    rw [ht,mul_zero,zero_add] at hu
    have h := Nat.pow_le_pow_left hu 2
    have hn' := Nat.mul_le_mul_right (n^2) (show 1 ≤ n by omega)
    nlinarith only [h,hn']
  have hw := smallWidth hB hA hn hn0 hM t hl
  have h := pairBound hB hA hn hM' t hw hl hu
  have hE := mul_nonneg (by positivity : (0:ℤ) ≤ 32*n) (expense_nonneg A M n t (2*t))
  have h' := le_of_mul_le_mul_right ((le_add_of_nonneg_left hE).trans h) (by positivity : (0:ℤ) < t)
  rw [← Nat.cast_pow,← Nat.cast_sub hM'] at h'
  exact_mod_cast h'

/-- Two distinct, disjoint pairs have sums a given distance apart. -/
private def relation (A : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A, a < b ∧ b < c ∧ c < e ∧ c+e=a+b+d

private lemma orderPair (hA : IsSidon (A : Set ℕ)) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (he : a+b=c+d) (ho : a ≤ b ↔ c ≤ d) : a=c := by
  rcases hA _ ha _ hc _ hb _ hd he with ⟨h,_⟩|⟨_,_⟩ <;> omega

private lemma toRelation {a b c d p : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h1 : a < b) (h2 : c < d) (h3 : a < d) (h4 : c < b)
    (he : b+d=a+c+p) (hlo : a ≠ c) (hhi : b ≠ d) : relation A p := by
  rcases lt_or_gt_of_ne hlo with hl|hl <;> rcases lt_or_gt_of_ne hhi with hh|hh
  · exact ⟨a,ha,c,hc,b,hb,d,hd,hl,h4,hh,he⟩
  · exact ⟨a,ha,c,hc,d,hd,b,hb,hl,h2,hh,by omega⟩
  · exact ⟨c,hc,a,ha,b,hb,d,hd,hl,h1,hh,by omega⟩
  · exact ⟨c,hc,a,ha,d,hd,b,hb,hl,h3,hh,by omega⟩

private lemma degenerate (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    {p : ℕ} (hp : M ≤ p) (hbad : ¬ relation A p) :
    (distances A ∩ mirrors A p).card ≤ 4*A.card := by
  classical
  let I := distances A ∩ mirrors A p
  have hpair (x : ℕ) (h : x ∈ I) :
      ∃ a b c d : ℕ, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
        b = a+x ∧ b+d=a+c+p ∧ (a=c ∨ b=d) := by
    obtain ⟨hx,hy⟩ := mem_inter.mp h
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    have hym := distLT hB hy
    obtain ⟨⟨a,b⟩,hab,hx'⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,hcd,hy'⟩ := mem_image.mp hy
    simp only [up,mem_filter,mem_product] at hab hcd
    obtain ⟨⟨ha,hb⟩,hl⟩ := hab
    obtain ⟨⟨hc,hd⟩,hr⟩ := hcd
    dsimp only at hx' hy'
    have ha' := mem_Icc.mp (hB ha)
    have hb' := mem_Icc.mp (hB hb)
    have hc' := mem_Icc.mp (hB hc)
    have hd' := mem_Icc.mp (hB hd)
    have hg : b+d=a+c+p := by omega
    refine ⟨a,b,c,d,ha,hb,hc,hd,by omega,hg,?_⟩
    by_contra! h'
    exact hbad (toRelation ha hb hc hd hl hr (by omega) (by omega) hg h'.1 h'.2)
  choose a b c d spec using hpair
  let code (x : ℕ) (hx : x ∈ I) : ℕ × ℕ :=
    if a x hx=c x hx then (a x hx,if b x hx ≤ d x hx then 0 else 1)
    else (b x hx,if a x hx ≤ c x hx then 2 else 3)
  have hc : I.card ≤ (A ×ˢ range 4).card := by
    refine card_le_card_of_injOn (fun x => if hx : x ∈ I then code x hx else (0,0)) ?_ ?_
    · intro x hx
      change x ∈ I at hx
      simp only [dif_pos hx]
      obtain ⟨ha,hb,_,_,_,_,_⟩ := spec x hx
      simp only [mem_coe,mem_product,mem_range,code]
      split <;> simp only <;> constructor
      · exact ha
      · split <;> omega
      · exact hb
      · split <;> omega
    · intro x hx y hy hxy
      change x ∈ I at hx
      change y ∈ I at hy
      simp only [dif_pos hx,dif_pos hy] at hxy
      obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := spec x hx
      obtain ⟨ha',hb',hc',hd',he',hf',hg'⟩ := spec y hy
      by_cases h : a x hx=c x hx
      · by_cases h' : a y hy=c y hy
        · simp only [code,if_pos h,if_pos h',Prod.mk.injEq] at hxy
          have hh := orderPair hA hb hd hb' hd' (by omega)
            (by have hz := hxy.2; split_ifs at hz <;> first | contradiction | omega)
          omega
        · simp only [code,if_pos h,if_neg h',Prod.mk.injEq] at hxy
          have hz := hxy.2; split_ifs at hz <;> contradiction
      · by_cases h' : a y hy=c y hy
        · simp only [code,if_neg h,if_pos h',Prod.mk.injEq] at hxy
          have hz := hxy.2; split_ifs at hz <;> contradiction
        · simp only [code,if_neg h,if_neg h',Prod.mk.injEq] at hxy
          have hh := orderPair hA ha hc ha' hc' (by omega)
            (by have hz := hxy.2; split_ifs at hz <;> first | contradiction | omega)
          omega
  rw [card_product,card_range,mul_comm] at hc
  exact hc

private lemma force (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hM : 0 < M) {p : ℕ} (hp : M ≤ p) (h : p+5*A.card < A.card^2) :
    relation A p := by
  by_contra hbad
  have hd := degenerate hB hA hp hbad
  have hw := wrapCount hB hA rfl hM (p-M)
  rw [Nat.add_sub_of_le hp] at hw
  omega

private lemma avoid (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : 0 < M) {p : ℕ} (hp : M ≤ p)
    (U : Finset ℕ) (ht : p + (5+2*U.card)*n < n^2) :
    relation (A \ U) p := by
  have hsub := sdiff_subset (s:=A) (t:=U)
  have hs : IsSidon ((A \ U : Finset ℕ) : Set ℕ) :=
    fun a ha b hb c hc d hd => hA a (hsub ha) b (hsub hb) c (hsub hc) d (hsub hd)
  apply force (hsub.trans hB) hs hM hp
  have h₁ : (A \ U).card ≤ n := (card_le_card hsub).trans hn.le
  have h₂ : n ≤ (A \ U).card + U.card := by
    have h := card_le_card (show A ⊆ (A \ U) ∪ U by
      intro a ha
      by_cases h : a ∈ U
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,h⟩)))
    exact hn.ge.trans (h.trans (card_union_le _ _))
  nlinarith only [ht,h₁,Nat.mul_le_mul_left n h₂,Nat.mul_le_mul_left (A \ U).card h₂,
    Nat.mul_le_mul_left U.card h₁]

private lemma halfNum (hn0 : 882 ≤ n) {m r : ℕ} (hm : 2*m ≤ n^2)
    (hr : (n*r-(m+n*(n/28)))^2 ≤ (m+n*(n/28))*(2*n*(n/28+1))) :
    4*r < 3*n := by
  by_contra! h
  let t := n/28
  let u := m+n*t
  let v := 2*n*(t+1)
  have ht : 28*t ≤ n := Nat.mul_div_le _ _
  have hb : 112*u ≤ 60*n^2 := by
    unfold u
    nlinarith only [hm,Nat.mul_le_mul_left n ht]
  have hv : 112*v ≤ 9*n^2 := by
    unfold v
    nlinarith only [Nat.mul_le_mul_left n ht,Nat.mul_le_mul_left n hn0]
  have hl : 24*n^2 ≤ 112*(n*r-u) := by
    have hh := Nat.mul_le_mul_left n h
    have : 84*n^2 ≤ 112*(n*r) := by nlinarith only [hh]
    omega
  have h1 : (24*n^2)^2 ≤ (112*(n*r-u))^2 := Nat.pow_le_pow_left hl 2
  have h2 := Nat.mul_le_mul hb hv
  have h3 : (n*r-u)^2 ≤ u*v := hr
  have hn4 : 0 < n^4 := by positivity
  nlinarith only [h1,h2,h3,hn4]

private lemma halfWindow (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hn0 : 882 ≤ n) (hM : M ≤ n^2)
    {b m : ℕ} (hm : 2*m ≤ n^2) {U : Finset ℕ}
    (hU : U ⊆ A) (hu : ∀ a ∈ U, b ≤ a ∧ a < b+m) : 4*U.card < 3*n := by
  have hq : n ≤ 1*((n/28)^2+2*(n/28))+1 := by
    have : 28 ≤ n/28 := by omega
    nlinarith only [Nat.mul_le_mul_right (n/28+1) (show 28 ≤ n/28+1 by omega),
      show n ≤ 28*(n/28+1) by omega]
  have hp := prog hB hA hn hM b 1 m (n/28) (by decide) (by omega) hq
  simp only [mul_one,one_mul] at hp
  apply lt_of_le_of_lt _ (halfNum hn0 hm hp)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨h1,h2⟩ := hu a ha
  exact mem_inter.mpr ⟨hU ha,mem_image.mpr ⟨a-b,mem_range.mpr (by omega),by omega⟩⟩

private lemma balanced (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hn0 : 882 ≤ n) (hM : M < n^2) :
    4*(A.filter (· ≤ M/2)).card < 3*n ∧ 4*(A.filter (M/2 < ·)).card < 3*n := by
  constructor
  · apply halfWindow hB hA hn hn0 hM.le (b:=1) (m:=M/2) (by omega) (filter_subset _ _)
    intro a ha
    have := mem_Icc.mp (hB (mem_filter.mp ha).1)
    have := (mem_filter.mp ha).2
    omega
  · apply halfWindow hB hA hn hn0 hM.le (b:=M/2+1) (m:=M-M/2) (by omega) (filter_subset _ _)
    intro a ha
    have := mem_Icc.mp (hB (mem_filter.mp ha).1)
    have := (mem_filter.mp ha).2
    omega

private lemma span (hn0 : 882 ≤ n) (hM : M ≤ n^2)
    (hd : 25*(n^2-M)^2+32*n^2 ≤ 96*n^3) : 9*n^2 ≤ 10*M := by
  by_contra! h
  have hs := Nat.pow_le_pow_left (show n^2 ≤ 10*(n^2-M) by omega) 2
  have hp : 0 < n^3 := by positivity
  nlinarith only [hs,hd,hp,Nat.mul_le_mul_right (n^3) hn0]

/-- One middle-third cut is not blocked by the preceding n/4 slots of any mark. -/
private lemma gapCut (A : Finset ℕ) (hn : A.card=n) (hn0 : 882 ≤ n)
    (hM : 9*n^2 ≤ 10*M) :
    ∃ j : ℕ, M ≤ 3*j ∧ 3*j ≤ 2*M ∧ 9*(n/4) ≤ M ∧
      ∀ a ∈ A, a ≤ j ∨ j+n/4 < a := by
  let R := Icc 1 (n/4)
  let S := (A ×ˢ R).image (fun p => p.1-p.2)
  have hc : S.card ≤ n*(n/4) := by
    apply card_image_le.trans
    rw [card_product,hn,show R.card=n/4 by simp [R]]
  have hu : 4*(n*(n/4)) ≤ n^2 := by
    nlinarith only [Nat.mul_le_mul_left n (show 4*(n/4) ≤ n by omega)]
  have hl : 882*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn0
  have hj : S.card < (Icc (M/3+1) (2*M/3)).card := by
    rw [Nat.card_Icc];omega
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hj
  rw [mem_Icc] at hj
  refine ⟨j,by omega,by omega,by omega,?_⟩
  intro a ha
  by_contra! h
  exact hj' (mem_image.mpr ⟨(a,a-j),mem_product.mpr ⟨ha,mem_Icc.mpr (by omega)⟩,
    by dsimp;omega⟩)

variable {X Y : Finset ℕ} {j s : ℕ}

/-- A cross distance exceeds an internal distance by exactly s. -/
private def hit (X Y : Finset ℕ) (s : ℕ) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ d ∈ distances X ∪ distances Y, y=x+d+s

private def left (A : Finset ℕ) (j : ℕ) := A.filter (· ≤ j)
private def right (A : Finset ℕ) (j : ℕ) := A.filter (j < ·)

private lemma distance_iff {d : ℕ} :
    d ∈ distances X ↔ ∃ a ∈ X, ∃ b ∈ X, a < b ∧ b=a+d := by
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,h,e⟩ := mem_image.mp hd
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    dsimp only at h' e
    exact ⟨x,hx,y,hy,h',by omega⟩
  · rintro ⟨x,hx,y,hy,hl,h⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hl⟩,
      by dsimp;omega⟩

private lemma hered (hA : IsSidon (A : Set ℕ)) (hs : X ⊆ A) :
    IsSidon (X : Set ℕ) :=
  fun a ha b hb c hc d hd => hA a (hs ha) b (hs hb) c (hs hc) d (hs hd)

private lemma splitFacts (hA : IsSidon (A : Set ℕ)) (j : ℕ) :
    IsSidon ((left A j : Finset ℕ) : Set ℕ) ∧ IsSidon ((right A j : Finset ℕ) : Set ℕ) ∧
    Disjoint (distances (left A j)) (distances (right A j)) ∧
    ¬ hit (left A j) (right A j) 0 := by
  refine ⟨hered hA (filter_subset _ _),hered hA (filter_subset _ _),?_,?_⟩
  · rw [disjoint_left]
    intro d hd hd'
    obtain ⟨a,ha,b,hb,hl,h₁⟩ := distance_iff.mp hd
    obtain ⟨c,hc,e,he,hr,h₂⟩ := distance_iff.mp hd'
    simp only [left,right,mem_filter] at ha hb hc he
    rcases hA _ hb.1 _ ha.1 _ hc.1 _ he.1 (by omega) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  · rintro ⟨a,ha,b,hb,d,hd,he⟩
    simp only [left,right,mem_filter] at ha hb
    rcases mem_union.mp hd with hd|hd <;>
      obtain ⟨x,hx,y,hy,hxy,hy'⟩ := distance_iff.mp hd <;>
      simp only [left,right,mem_filter] at hx hy <;>
      rcases hA _ hb.1 _ ha.1 _ hx.1 _ hy.1 (by omega) with ⟨_,_⟩|⟨_,_⟩ <;> omega

private def move (j s a : ℕ) := if a ≤ j then a else a-s

private lemma moveStrict (hg : ∀ a ∈ A, a ≤ j ∨ j+s < a)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : move j s a < move j s b ↔ a < b := by
  have := hg a ha
  have := hg b hb
  unfold move
  split_ifs <;> omega

private lemma moveInj (hg : ∀ a ∈ A, a ≤ j ∨ j+s < a) :
    Set.InjOn (move j s) (↑A) := by
  intro a ha b hb he
  have := moveStrict hg ha hb
  have := moveStrict hg hb ha
  omega

private lemma delta (hg : ∀ a ∈ A, a ≤ j ∨ j+s < a)
    {a b d : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hl : move j s a < move j s b) (he : move j s b=move j s a+d) :
    (b=a+d ∧ d ∈ distances (left A j) ∪ distances (right A j)) ∨
    (b=a+d+s ∧ a ∈ left A j ∧ b ∈ right A j) := by
  have h := (moveStrict hg ha hb).mp hl
  have := hg a ha
  have := hg b hb
  by_cases h₁ : b ≤ j
  · have h₀ : a ≤ j := h.le.trans h₁
    simp only [move,if_pos h₀,if_pos h₁] at he
    exact Or.inl ⟨he,mem_union.mpr (Or.inl (distance_iff.mpr
      ⟨a,mem_filter.mpr ⟨ha,h₀⟩,b,mem_filter.mpr ⟨hb,h₁⟩,h,he⟩))⟩
  by_cases h₀ : a ≤ j
  · simp only [move,if_pos h₀,if_neg h₁] at he
    exact Or.inr ⟨by omega,mem_filter.mpr ⟨ha,h₀⟩,mem_filter.mpr ⟨hb,by omega⟩⟩
  simp only [move,if_neg h₀,if_neg h₁] at he
  exact Or.inl ⟨by omega,mem_union.mpr (Or.inr (distance_iff.mpr
    ⟨a,mem_filter.mpr ⟨ha,by omega⟩,b,mem_filter.mpr ⟨hb,by omega⟩,h,by omega⟩))⟩

private lemma slideSidon (hA : IsSidon (A : Set ℕ))
    (hg : ∀ a ∈ A, a ≤ j ∨ j+s < a) (hm : ¬ hit (left A j) (right A j) s) :
    IsSidon ((A.image (move j s) : Finset ℕ) : Set ℕ) := by
  let f := move j s
  have hpos {a b c e : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : e ∈ A)
      (h : f a < f b) (hs : f a+f c=f b+f e) : f a=f e ∧ f c=f b := by
    let d := f b-f a
    have hl : f b=f a+d := by dsimp [d];omega
    have hr : f c=f e+d := by omega
    have h1 := delta hg ha hb h hl
    have h2 := delta hg he hc (show f e < f c by omega) hr
    have hab := (moveStrict hg ha hb).mp h
    have eq : a+c=b+e := by
      rcases h1 with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩ <;>
        rcases h2 with ⟨h₄,h₅⟩|⟨h₄,h₅,h₆⟩
      · omega
      · exact False.elim (hm ⟨e,h₅,c,h₆,d,h₂,h₄⟩)
      · exact False.elim (hm ⟨a,h₂,b,h₃,d,h₅,h₁⟩)
      · omega
    rcases hA _ ha _ hb _ hc _ he eq with ⟨_,_⟩|⟨rfl,rfl⟩
    · omega
    · exact ⟨rfl,rfl⟩
  intro x hx y hy z hz w hw hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  rcases lt_trichotomy (f a) (f b) with h|h|h
  · exact Or.inr (hpos ha hb hc he h hs)
  · change f a + f c = f b + f e at hs
    rw [h] at hs
    exact Or.inl ⟨h,Nat.add_left_cancel hs⟩
  · obtain ⟨hl,hr⟩ := hpos hb ha he hc h hs.symm
    exact Or.inr ⟨hr.symm,hl.symm⟩

/-- Pinned marks with both half bounds and a strict majority in the middle half. -/
private def core (A : Finset ℕ) (n M : ℕ) : Prop :=
  A ⊆ Icc 1 M ∧ A.card=n ∧ 1 ∈ A ∧ M ∈ A ∧
  4*(A.filter (· ≤ M/2)).card < 3*n ∧ 4*(A.filter (M/2 < ·)).card < 3*n ∧
  n < 2*(A.filter (fun x => M/4 < x ∧ x ≤ 3*M/4)).card

private lemma smaller (hn0 : 882 ≤ n) (hM : M < n^2)
    (hc : core A n M) (hA : IsSidon (A : Set ℕ))
    (hj : M ≤ 3*j) (hj' : 3*j ≤ 2*M) (hs : 9*s ≤ M)
    (hg : ∀ a ∈ A, a ≤ j ∨ j+s < a) (hm : ¬ hit (left A j) (right A j) s) :
    ∃ B, core B n (M-s) ∧ IsSidon (B : Set ℕ) := by
  obtain ⟨hB,hn,h1,hmax,_,_,hmid⟩ := hc
  let B := A.image (move j s)
  have hp := mem_Icc.mp (hB hmax)
  have hS := slideSidon hA hg hm
  have hn' : B.card=n := (card_image_of_injOn (moveInj hg)).trans hn
  have hB' : B ⊆ Icc 1 (M-s) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hB ha)
    have := hg a ha
    rw [mem_Icc]
    unfold move
    split <;> omega
  obtain ⟨hl,hr⟩ := balanced hB' hS hn' hn0 (by omega)
  refine ⟨B,⟨hB',hn',?_,?_,hl,hr,?_⟩,hS⟩
  · exact mem_image.mpr ⟨1,h1,if_pos (by omega)⟩
  · exact mem_image.mpr ⟨M,hmax,if_neg (by omega)⟩
  · apply hmid.trans_le
    apply Nat.mul_le_mul_left
    refine card_le_card_of_injOn (move j s) ?_ ((moveInj hg).mono (filter_subset _ _))
    intro a ha
    obtain ⟨ha,hc,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_image_of_mem _ ha,?_⟩
    unfold move
    split <;> constructor <;> omega

private lemma sparse (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : 0 < M) {p : ℕ} (hp : M ≤ p) (hpn : p ≤ n^2+n)
    {U : Finset ℕ} (hu : U.card ≤ 1) (hbad : ¬ relation (A \ U) p) :
    n^2+1 ≤ p+7*n ∧ (holes (A \ U) p).card ≤ 8*n := by
  have hs := sdiff_subset (s:=A) (t:=U)
  have hs' := hs.trans hB
  have ha := hered hA hs
  have h := wrapExact hs' ha rfl hM (p-M)
  rw [Nat.add_sub_of_le hp] at h
  have hb := degenerate hs' ha hp hbad
  have hl := card_le_card hs
  have hr : n ≤ (A \ U).card+1 := by
    have ht := card_le_card (show A ⊆ (A \ U) ∪ U by
      intro x hx
      by_cases h : x ∈ U
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩)))
    have := ht.trans (card_union_le _ _)
    omega
  have hq : n^2 ≤ (A \ U).card^2+2*n := by
    nlinarith only [Nat.mul_le_mul_left n hr,Nat.mul_le_mul_left (A \ U).card hr,hl,hn]
  omega

/-- Quantitative constraints imposed by the two window widths and by progression shifts. -/
private def regular (A : Finset ℕ) (n M : ℕ) : Prop :=
  25*(n^2-M)^2+32*n^2 ≤ 96*n^3 ∧
  ∀ b q m t : ℕ, 0 < q → 0 < t → n ≤ q*(t^2+2*t)+1 →
    let U := A ∩ ((range m).image (fun i => b+q*i))
    (n*U.card-(m+n*t))^2 ≤ (m+n*t)*(2*q*n*(t+1))

/-- Four distinct marks still witness each period after any one mark is removed. -/
private def robust (A : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, lo ≤ p → p ≤ hi → ∀ U : Finset ℕ, U.card ≤ 1 → relation (A \ U) p

private lemma initial (hB : A ⊆ Icc 1 M) (hA : IsSidon (A : Set ℕ))
    (hn : A.card=n) (hM : 0 < M) (hd : M+8*n < n^2) :
    robust A M (M+n) := by
  intro p hp hq U hu
  apply avoid hB hA hn hM hp
  have := Nat.mul_le_mul_right n (show 5+2*U.card ≤ 7 by omega)
  omega

private lemma descent (hn0 : 882 ≤ n) (hM : M < n^2)
    (hc : core A n M) (hA : IsSidon (A : Set ℕ))
    (hd : 25*(n^2-M)^2+32*n^2 ≤ 96*n^3)
    (hmin : ∀ N : ℕ, N < M → ¬ ∃ B, core B n N ∧ IsSidon (B : Set ℕ)) :
    ∃ j : ℕ, M ≤ 3*j ∧ 3*j ≤ 2*M ∧
      (∀ a ∈ A, a ≤ j ∨ j+n/4 < a) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ n/4 → hit (left A j) (right A j) s := by
  obtain ⟨j,hj,hj',hw,hg⟩ := gapCut A hc.2.1 hn0 (span hn0 hM.le hd)
  refine ⟨j,hj,hj',hg,?_⟩
  intro s hs hs'
  by_contra hm
  apply hmin (M-s) (by omega)
  exact smaller hn0 hM hc hA hj hj' (by omega)
    (fun a ha => by have := hg a ha;omega) hm

private lemma extremal (h1 : H1) (h2 : H2) :
    ∃ C : ℕ, ∀ n M : ℕ, 882 ≤ n → Even n → M < n^2 →
      (∃ A, core A n M ∧ IsSidon (A : Set ℕ)) → n^2 ≤ M+C*n := by
  classical
  obtain ⟨c,hc⟩ := h1
  obtain ⟨d,hd⟩ := h2
  let C := max (c+8) d
  refine ⟨C,?_⟩
  intro n N hn he hN h
  let P (m : ℕ) := ∃ A, core A n m ∧ IsSidon (A : Set ℕ)
  have hex : ∃ m, P m := ⟨N,h⟩
  let M := Nat.find hex
  have hle : M ≤ N := Nat.find_min' hex h
  have hmin : ∀ m : ℕ, m < M → ¬ P m := fun _ hh => Nat.find_min hex hh
  obtain ⟨A,ha,hs⟩ := Nat.find_spec hex
  change core A n M at ha
  have hm := ha.2.1
  have hM : 0 < M := (mem_Icc.mp (ha.1 ha.2.2.1)).2
  have hM' : M < n^2 := hle.trans_lt hN
  by_contra! hbad
  have hc' := Nat.mul_le_mul_right n (show c+8 ≤ C from le_max_left _ _)
  have hd' := Nat.mul_le_mul_right n (show d ≤ C from le_max_right _ _)
  rw [add_mul] at hc'
  have hfast : M+8*n < n^2 := by omega
  have hreg : regular A n M :=
    ⟨diameter ha.1 hs hm (by omega) hM hM'.le,prog ha.1 hs hm hM'.le⟩
  have hlow := initial ha.1 hs hm hM hfast
  have hall : robust A M (n^2+n) := by
    intro p hp hp' U hu
    by_cases hshort : p ≤ M+n
    · exact hlow p hp hshort U hu
    by_contra hmiss
    obtain ⟨hpn,hholes⟩ := sparse ha.1 hs hm hM hp hp' hu hmiss
    have := hc n M p A U hn he hfast ha hs hreg hlow (by omega) hp' hpn hu hmiss hholes
    omega
  obtain ⟨j,hj,hj',hg,hh⟩ := descent hn hM' ha hs hreg.1 hmin
  obtain ⟨hl,hr,hdis,hno⟩ := splitFacts hs j
  have hjoin : left A j ∪ right A j=A := by
    ext a
    simp only [left,right,mem_union,mem_filter]
    grind
  have hcA : core (left A j ∪ right A j) n M := by rwa [hjoin]
  have hrA : regular (left A j ∪ right A j) n M := by rwa [hjoin]
  have hpA : robust (left A j ∪ right A j) M (n^2+n) := by rwa [hjoin]
  refine hno (hd n M j _ _ hn he (by omega) hj hj' ?_ ?_ hl hr hdis hcA hrA hpA hh)
  · exact fun _ hx => (mem_filter.mp hx).2
  · intro y hy
    obtain ⟨hy,hj⟩ := mem_filter.mp hy
    have := hg y hy
    omega

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C,h⟩ := extremal h1 h2
  refine ⟨C,?_⟩
  rintro M k hk hM ⟨A,hB,hs,hn,ha,hb,hl,hr,hm⟩
  rw [← show (2*k)^2=4*k^2 by ring] at hM ⊢
  exact h (2*k) M (by omega) ⟨k,by omega⟩ hM
    ⟨A,⟨hB,hn,ha,hb,by omega,by omega,by omega⟩,hs⟩

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1
