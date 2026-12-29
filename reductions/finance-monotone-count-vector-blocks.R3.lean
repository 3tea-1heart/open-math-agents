import OMAStatements.S_finance_monotone_count_vector_blocks
import Mathlib

/-!
# Two intervals and the remaining short profiles

A positive top coefficient lets us remove a full run of m consecutive
values. After two runs, the remaining multiset can be arranged in
equal-size packets whose sums have no gaps. This follows by minimizing
the sum of squares of the packet sums and exchanging consecutive values.
A permutation problem then suffices, regardless of the remaining width.

The interval and permutation approach was discussed by @JasonZhu314,
@Alex-Bouchet and @PythonProgrammer77 in the Left to Solve notes,
including #3213684, #3231474 and #3231514. This file uses a
minimum-energy argument instead of sorting the remaining values.
Source: https://lefttosolve.com/p/finance-monotone-count-vector-blocks
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks
namespace OMA.R_finance_monotone_count_vector_blocks_R3

/-- No full interval. The whole alphabet has fewer letters than packets. -/
def H1 : Prop :=
  ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → K + 1 < m → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v < K, y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n * m →
      ∑ v ∈ range (K+1), v * y v = c * m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y

/-- One full interval. The required packet sums are consecutive. -/
def H2 : Prop :=
  ∀ n K m c : ℕ, 1 ≤ n → K + 1 < m → m - 1 ≤ c →
    ∀ y : ℕ → ℕ, (∀ v < K, y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n * m →
      (∑ v ∈ range (K+1), v * y v) + (∑ i : Fin m, i.val) = c * m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = countMultiset K y

/-- Two full intervals. A list of packet sums with no gaps can be
equalized by adding two permutations, provided the mean is integral. -/
def H3 : Prop :=
  ∀ m c : ℕ, 2 ≤ m → ∀ f : Fin m → ℕ,
    (∀ i j, f i < f j → ∃ k, f k = f i + 1) →
    ∑ i, (f i + i.val + i.val) = c * m →
    ∃ p q : Equiv.Perm (Fin m), ∀ i, f i + (p i).val + (q i).val = c

lemma deal (m n : ℕ) (s : Multiset ℕ) (hc : s.card = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ ∑ i, B i = s := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero, Multiset.card_eq_zero] at hc
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp [hc]⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hc
    let a : Multiset ℕ := s.toList.take n
    let b : Multiset ℕ := s.toList.drop n
    have hab : a + b = s := by
      unfold a b
      rw [Multiset.coe_add, List.take_append_drop, Multiset.coe_toList]
    have ha : a.card = n := by simp [a, hc]
    have hb : b.card = n * m := by
      rw [← hab, Multiset.card_add, ha] at hc
      omega
    obtain ⟨B,hB,eB⟩ := ih b hb
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hB i
    · rw [Fin.sum_univ_succ]
      simpa [eB] using hab

lemma change_two {m : ℕ} {α : Type} [AddCommMonoid α]
    (F G : Fin m → Multiset ℕ) (φ : Multiset ℕ → α)
    (i j : Fin m) (hne : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → G k = F k) :
    (∑ k, φ (G k)) + φ (F i) + φ (F j) =
    (∑ k, φ (F k)) + φ (G i) + φ (G j) := by
  have e : ∀ k, φ (G k) + (if k = i then φ (F i) else 0) +
      (if k = j then φ (F j) else 0) =
      φ (F k) + (if k = i then φ (G i) else 0) +
      (if k = j then φ (G j) else 0) := by
    intro k
    by_cases ki : k = i
    · subst k
      simp [hne, add_comm]
    by_cases kj : k = j
    · subst k
      simp [ki, add_comm]
    simp [ki, kj, h k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun k _ => e k)

lemma stable {m n : ℕ} (s : Multiset ℕ) (hc : s.card = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ (∑ i, B i) = s ∧
      ∀ i j x, x ∈ B i → x + 1 ∈ B j → (B j).sum ≤ (B i).sum + 1 := by
  classical
  let P := fun e : ℕ => ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧
    (∑ i, B i) = s ∧ ∑ i, (B i).sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨B,hB,eB⟩ := deal m n s hc
    exact ⟨_,B,hB,eB,rfl⟩
  obtain ⟨B,hB,eB,best⟩ := Nat.find_spec ex
  refine ⟨B,hB,eB,?_⟩
  intro i j x xi xj
  by_cases ij : i = j
  · subst j
    omega
  obtain ⟨A,hA⟩ := Multiset.exists_cons_of_mem xi
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem xj
  let G := fun k => if k = i then (x+1) ::ₘ A else if k = j then x ::ₘ C else B k
  have gi : G i = (x+1) ::ₘ A := by simp [G]
  have gj : G j = x ::ₘ C := by simp [G, Ne.symm ij]
  have off : ∀ k, k ≠ i → k ≠ j → G k = B k := by
    intro k ki kj
    simp [G,ki,kj]
  have size : ∀ k, (G k).card = n := by
    intro k
    by_cases ki : k = i
    · subst k
      simpa [gi,hA] using hB i
    by_cases kj : k = j
    · subst k
      simpa [gj,hC] using hB j
    rw [off k ki kj, hB]
  have cover : (∑ k, G k) = s := by
    have delta := change_two B G id i j ij off
    have swap : G i + G j = B i + B j := by
      rw [gi, gj, hA, hC]
      simp only [Multiset.cons_add, Multiset.add_cons]
      rw [Multiset.cons_swap]
    simp only [id_eq, add_assoc, swap, add_left_inj] at delta
    exact delta.trans eB
  have low : (∑ k, (B k).sum ^ 2) ≤ ∑ k, (G k).sum ^ 2 := by
    rw [best]
    exact Nat.find_min' ex ⟨G,size,cover,rfl⟩
  have step := change_two B G (fun M => M.sum ^ 2) i j ij off
  have edits : (G i).sum ^ 2 + (G j).sum ^ 2 ≥ (B i).sum ^ 2 + (B j).sum ^ 2 := by
    omega
  rw [gi,gj,hA,hC] at edits
  rw [hA,hC]
  simp only [Multiset.sum_cons] at edits ⊢
  nlinarith

lemma mem_counts {K x : ℕ} {y : ℕ → ℕ} :
    x ∈ countMultiset K y ↔ x ≤ K ∧ 0 < y x := by
  simp only [countMultiset, Multiset.mem_sum, mem_range, Multiset.mem_replicate]
  constructor
  · rintro ⟨i,hi,hx,rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨x,by omega,by omega,rfl⟩

lemma mass (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K+1), y v := by
  change Multiset.cardHom (countMultiset K y) = _
  unfold countMultiset
  rw [map_sum]
  exact sum_congr rfl fun v _ => Multiset.card_replicate _ _

lemma weight (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K+1), v * y v := by
  change Multiset.sumAddMonoidHom (countMultiset K y) = _
  unfold countMultiset
  rw [map_sum]
  apply sum_congr rfl
  intro v _
  change (Multiset.replicate (y v) v).sum = _
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

lemma total {m : ℕ} (B : Fin m → Multiset ℕ) :
    (∑ i, B i).sum = ∑ i, (B i).sum :=
  map_sum Multiset.sumAddMonoidHom B univ

/-- At a missing sum, classify packets as low or high. If a value
appears in a high packet, every smaller value occurs in a high packet
and none of the strictly smaller values occurs in a low packet. -/
lemma no_gaps {m n K : ℕ} {y : ℕ → ℕ}
    (hy : ∀ v < K, y (v+1) ≤ y v)
    (B : Fin m → Multiset ℕ) (size : ∀ i, (B i).card = n)
    (cover : ∑ i, B i = countMultiset K y)
    (good : ∀ i j x, x ∈ B i → x + 1 ∈ B j → (B j).sum ≤ (B i).sum + 1) :
    ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  classical
  intro i j ij
  by_contra gap
  have pred : ∀ z l, z+1 ∈ B l → ∃ k, z ∈ B k := by
    intro z l hz
    have mem : z+1 ∈ countMultiset K y := by
      rw [← cover]
      exact Multiset.mem_sum.mpr ⟨l,mem_univ _,hz⟩
    obtain ⟨hK,hp⟩ := mem_counts.mp mem
    have back : z ∈ countMultiset K y :=
      mem_counts.mpr ⟨by omega, lt_of_lt_of_le hp (hy z hK)⟩
    rw [← cover] at back
    obtain ⟨k,_,hk⟩ := Multiset.mem_sum.mp back
    exact ⟨k,hk⟩
  have sep : ∀ z l, z ∈ B l → (B i).sum < (B l).sum → ∀ x ∈ B i, z ≤ x := by
    intro z
    induction z with
    | zero => intros; omega
    | succ z ih =>
      intro l zl il x xi
      have ne := fun k => show (B k).sum ≠ (B i).sum + 1 from fun e => gap ⟨k,e⟩
      have step : ∀ k, z ∈ B k → (B i).sum < (B k).sum := by
        intro k zk
        have := good k l z zk zl
        have := ne l
        omega
      obtain ⟨k,zk⟩ := pred z l zl
      have hx := ih k zk (step k zk) x xi
      by_cases e : z = x
      · subst x
        exact (lt_irrefl _ (step i xi)).elim
      omega
  have nonempty : B i ≠ 0 := by
    intro hi
    have hj : B j = 0 := Multiset.card_eq_zero.mp (by rw [size, ← size i, hi]; rfl)
    simp [hi,hj] at ij
  have ex := Multiset.exists_mem_of_ne_zero nonempty
  have hi := Multiset.card_nsmul_le_sum (s := B i) (a := Nat.find ex)
    (fun x hx => Nat.find_min' ex hx)
  have hj := Multiset.sum_le_card_nsmul (B j) (Nat.find ex)
    (fun z hz => sep z j hz ij _ (Nat.find_spec ex))
  rw [size] at hi hj
  exact (not_le_of_gt ij) (hj.trans hi)

lemma trim (K : ℕ) (y : ℕ → ℕ) :
    ∃ L, L ≤ K ∧ (L = 0 ∨ 0 < y L) ∧ countMultiset K y = countMultiset L y := by
  induction K with
  | zero => exact ⟨0,le_rfl,Or.inl rfl,rfl⟩
  | succ K ih =>
    by_cases h : 0 < y (K+1)
    · exact ⟨K+1,le_rfl,Or.inr h,rfl⟩
    obtain ⟨L,le,pos,eq⟩ := ih
    refine ⟨L,by omega,pos,?_⟩
    rw [← eq]
    have hz : y (K+1) = 0 := by omega
    unfold countMultiset
    rw [sum_range_succ, hz, Multiset.replicate_zero, add_zero]

lemma peel {K m : ℕ} (hm : 2 ≤ m) (wide : m ≤ K+1)
    {y : ℕ → ℕ} (hy : ∀ v < K, y (v+1) ≤ y v) (pos : K = 0 ∨ 0 < y K) :
    ∃ (a : ℕ) (z : ℕ → ℕ), a + m = K+1 ∧ (∀ v < K, z (v+1) ≤ z v) ∧
      countMultiset K y =
        countMultiset K z + ∑ i : Fin m, ({a + i.val} : Multiset ℕ) := by
  let a := K+1-m
  have am : a + m = K+1 := by unfold a; omega
  have ypos : ∀ i ≤ K, 1 ≤ y i := by
    intro i hi
    have mono : ∀ j, i ≤ j → j ≤ K → y j ≤ y i := by
      intro j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro h
        exact (hy j (by omega)).trans (ih (by omega))
    have := mono K hi le_rfl
    omega
  let z := fun v => if a ≤ v then y v - 1 else y v
  refine ⟨a,z,am,?_,?_⟩
  · intro v hv
    have := hy v hv
    unfold z
    split_ifs <;> omega
  unfold countMultiset
  rw [← am, sum_range_add, sum_range_add,
    Fin.sum_univ_eq_sum_range (fun j => ({a+j} : Multiset ℕ)), add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    simp [z, not_le.mpr (mem_range.mp hv)]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have e : y (a+i) = z (a+i) + 1 := by
      have := ypos (a+i) (by omega)
      simp [z,Nat.sub_add_cancel this]
    rw [e,Multiset.replicate_add,Multiset.replicate_one]

lemma strip {m n c a : ℕ} (s t : Multiset ℕ)
    (eq : s = t + ∑ i : Fin m, ({a + i.val} : Multiset ℕ))
    (sz : s.card = (n+1)*m) (wt : s.sum = c*m) :
    t.card = n*m ∧ t.sum + (∑ i : Fin m, i.val) + a*m = c*m := by
  have card : (∑ i : Fin m, ({a+i.val} : Multiset ℕ)).card = m := by
    change Multiset.cardHom _ = _
    rw [map_sum]
    simp
  rw [eq,Multiset.card_add,card,Nat.succ_mul] at sz
  rw [eq,Multiset.sum_add,total] at wt
  simp only [Multiset.sum_singleton,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at wt
  rw [mul_comm a]
  constructor <;> omega

lemma finish {m n K c : ℕ} {y : ℕ → ℕ} (B : Fin m → Multiset ℕ)
    (size : ∀ i, (B i).card = n) (wt : ∀ i, (B i).sum = c)
    (eq : ∑ i, B i = countMultiset K y) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  refine ⟨B,fun i => ⟨size i,?_,wt i⟩,eq⟩
  intro x hx
  have mem : x ∈ countMultiset K y := by
    rw [← eq]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩
  exact (mem_counts.mp mem).1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_finance_monotone_count_vector_blocks.main := by
  intro short one two n K m c hn _ hm hc y hy num moment
  have sz : (countMultiset K y).card = n*m := (mass K y).trans num
  have wt : (countMultiset K y).sum = c*m := (weight K y).trans moment
  by_cases hm1 : m = 1
  · subst m
    simp only [mul_one] at sz wt
    exact finish (fun _ : Fin 1 => countMultiset K y) (fun _ => sz) (fun _ => wt) (by rw [Fin.sum_univ_succ]; simp)
  have m2 : 2 ≤ m := by omega
  obtain ⟨L,lk,lp,eq⟩ := trim K y
  rw [eq] at sz wt
  have ly : ∀ i < L, y (i+1) ≤ y i := fun i hi => hy i (hi.trans_le lk)
  by_cases small : L+1 < m
  · by_cases zero : L = 0
    · subst L
      simp [countMultiset] at sz wt
      have cz : c = 0 := by omega
      refine finish (fun _ : Fin m => Multiset.replicate n 0) (by simp) (by simp [cz]) ?_
      rw [eq]
      simp [countMultiset, sz, Multiset.nsmul_replicate, mul_comm]
    obtain ⟨B,hB,eB⟩ := short n L m c hn (by omega) small (by omega)
      y ly ((mass L y).symm.trans sz) ((weight L y).symm.trans wt)
    exact finish B (fun i => (hB i).1) (fun i => (hB i).2.2) (eB.trans eq.symm)
  obtain ⟨a,z,am,hz,cut⟩ := peel m2 (by omega : m ≤ L+1) ly lp
  have na : n = (n-1)+1 := by omega
  have sz' : (countMultiset L y).card = ((n-1)+1)*m := by rw [← na,sz]
  obtain ⟨size,bal⟩ := strip _ _ cut sz' wt
  obtain ⟨J,jl,jp,trimmed⟩ := trim L z
  rw [trimmed] at size bal cut
  have jz : ∀ i < J, z (i+1) ≤ z i := fun i hi => hz i (hi.trans_le jl)
  by_cases narrow : J+1 < m
  · have rem : (∑ v ∈ range (J+1), v * z v) + (∑ i : Fin m, i.val) = (c-a)*m := by
      rw [← weight, Nat.sub_mul]
      omega
    obtain ⟨B,hB,eB⟩ := one (n-1) J m (c-a) (by omega) narrow (by omega)
      z jz ((mass J z).symm.trans size) rem
    refine finish (fun i => B i + ({a+i.val} : Multiset ℕ)) ?_ ?_ ?_
    · intro i
      rw [Multiset.card_add, (hB i).1, Multiset.card_singleton]
      omega
    · intro i
      have := (hB i).2
      rw [Multiset.sum_add, Multiset.sum_singleton]
      omega
    · rw [sum_add_distrib, eB, eq, cut]
  obtain ⟨b,w,_,hw,second⟩ := peel m2 (by omega : m ≤ J+1) jz jp
  rw [second, Multiset.card_add] at size
  have nc : (∑ i : Fin m, ({b+i.val} : Multiset ℕ)).card = m := by
    change Multiset.cardHom _ = _
    rw [map_sum]
    simp
  rw [nc, show n-1 = (n-2)+1 by omega, Nat.succ_mul] at size
  obtain ⟨B,hB,eB,good⟩ := stable (n:=n-2) (m:=m) (countMultiset J w) (by omega)
  have gap := no_gaps hw B hB eB good
  rw [second, Multiset.sum_add, total] at bal
  simp only [Multiset.sum_singleton,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at bal
  have ab : a+b ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [Nat.add_mul, mul_comm b]
    omega
  have sums : ∑ i, ((B i).sum + i.val + i.val) = (c-(a+b))*m := by
    rw [sum_add_distrib, sum_add_distrib, ← total, eB, Nat.sub_mul, Nat.add_mul, mul_comm b]
    omega
  obtain ⟨p,q,pq⟩ := two m (c-(a+b)) m2 (fun i => (B i).sum) gap sums
  refine finish (fun i => B i + ({b+(p i).val} : Multiset ℕ) +
    ({a+(q i).val} : Multiset ℕ)) ?_ ?_ ?_
  · intro i
    simp only [Multiset.card_add, hB, Multiset.card_singleton]
    omega
  · intro i
    have := pq i
    simp only [Multiset.sum_add, Multiset.sum_singleton]
    omega
  · rw [sum_add_distrib, sum_add_distrib, eB, eq, cut, second,
      Equiv.sum_comp p (fun i => ({b+i.val} : Multiset ℕ)),
      Equiv.sum_comp q (fun i => ({a+i.val} : Multiset ℕ))]

end OMA.R_finance_monotone_count_vector_blocks_R3
