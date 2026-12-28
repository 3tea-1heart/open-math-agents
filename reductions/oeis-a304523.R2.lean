import OMAStatements.S_oeis_a304523
import Mathlib

/-!
# Local obstructions and sparse large-summand cases for A304523

Source: https://oeis.org/A304523, Zhi-Wei Sun (2018).
Statement by @JeremyDevs. Credit: @thesky1231 with OpenAI Codex assistance.
See also Granville and Soundararajan, The order of 2 mod p^2, Prop. 3,
https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf#page=7
for the related small-prime sieve for general sequences. We give a
finite count for the Lucas recurrence with the oddness constraint.

Unconditionally, for fixed s, the positive values a(n) at most s occur
on a set of natural density zero (positive_bounded_density). Either
every fixed threshold is exceeded on a density-one set or there is
an entire arithmetic progression of zeros AND a prime p > 5 such that
p^2 divides F_(p^2-1) (scarce_or_progression). Neither alternative is
assumed in the proof. At an ordinary prime we lift an index by shifting
by a multiple of a factorial power. The preceding congruences persist
and two consecutive shifts cannot both fail at the new prime.

H1 tests local coverage through exceptional levels. H2 asks for witnesses
on a set proved to have density zero (thin_inputs), using the threshold
l^2 ≤ n for a small Lucas summand. Outside Sun's list at least one new
summand in H2 must be large. Both are unresolved hypotheses.
-/

namespace LucasTail
open Finset OMA.S_oeis_a304523
open scoped Classical

lemma coprime_sieve {y p : ℕ} (hp : p.Prime) (hy : y < p) :
    p.Coprime (y.factorial ^ 2) := by
  have hv (k : ℕ) (hk : k < p) : p.Coprime k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]
      exact Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr
        (fun h => (not_le.mpr hk) (Nat.le_of_dvd (by omega) h))) (ih (by omega))
  exact (hv y hy).pow_right 2

lemma joint_eq {x y m p : ℕ} (h : m.Coprime p)
    (ho : x ≡ y [MOD m]) (hp : x ≡ y [MOD p]) : x ≡ y [MOD m*p] := by
  have aux {u v : ℕ} (hu : u ≤ v) (hm : u ≡ v [MOD m]) (ht : u ≡ v [MOD p]) :
      u ≡ v [MOD m*p] :=
    (Nat.modEq_iff_dvd' hu).mpr (h.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' hu).mp hm) ((Nat.modEq_iff_dvd' hu).mp ht))
  rcases le_total x y with ht|ht
  · exact aux ht ho hp
  · exact (aux ht ho.symm hp.symm).symm

lemma count_fibre (N m p r z : ℕ) (hc : m.Coprime p) :
    Finset.card ((range N).filter fun x => x ≡ r [MOD m] ∧ x ≡ z [MOD p]) ≤ N/m/p + 1 := by
  rw [Nat.div_div_eq_div_mul, ← card_range (N/(m*p)+1)]
  refine card_le_card_of_injOn (fun x => x / (m*p)) ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_range] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
  · intro x hx y hy eq
    simp only [mem_coe,mem_filter,mem_range] at hx hy
    have he : x%(m*p) = y%(m*p) :=
      joint_eq hc (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)
    change x/(m*p) = y/(m*p) at eq
    exact (Nat.mod_add_div x (m*p)).symm.trans (by rw [he,eq,Nat.mod_add_div])

lemma inv_sq_step (N k : ℕ) (hk : 0 < k) :
    N / ((k+1)*(k+1)) + N / (k+1) ≤ N / k := by
  rw [Nat.le_div_iff_mul_le hk,←Nat.div_div_eq_div_mul]
  have h := Nat.mul_div_le (N/(k+1)) (k+1)
  have g := Nat.mul_div_le N (k+1)
  rw [Nat.add_mul]
  have h' := (Nat.mul_le_mul_right (N/(k+1)/(k+1)) (Nat.le_succ k)).trans h
  linarith only [h',g]

lemma tail_sum (B y k : ℕ) (hy : 0 < y) :
    (∑ p ∈ range k, if y < p then B/(p*p) else 0) ≤ B/y := by
  have h (v : ℕ) : (∑ p ∈ range v, if y < p then B/(p*p) else 0) +
      B/(max y (v-1)) ≤ B/y := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [sum_range_succ,Nat.succ_sub_one]
      by_cases hv : y < v
      · rw [if_pos hv,max_eq_right hv.le]
        rw [max_eq_right (show y ≤ v-1 by omega)] at ih
        have hi := inv_sq_step B (v-1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hi
        omega
      · rw [if_neg hv,max_eq_left (by omega : v ≤ y),add_zero]
        rwa [max_eq_left (by omega : v-1 ≤ y)] at ih
  exact le_trans (Nat.le_add_right _ _) (h k)

lemma count_rough {y : ℕ} (hy : 2 ≤ y) (N r z : ℕ) :
    let M := y.factorial ^ 2
    Finset.card ((range N).filter fun n => n ≡ r [MOD M] ∧
        ∃ p : ℕ, p.Prime ∧ y < p ∧ p ≤ N.sqrt ∧ n ≡ z [MOD p*p]) ≤
        (N/M)/y + (N.sqrt+1) := by
  intro M
  let D := fun p : ℕ => (range N).filter fun n => n ≡ r [MOD M] ∧ n ≡ z [MOD p*p]
  let A := fun p : ℕ => if p.Prime ∧ y < p then D p else ∅
  refine le_trans (b := #((range (N.sqrt+1)).biUnion A)) (card_le_card ?_) ?_
  · intro n hn
    obtain ⟨hN,hr,p,hp,hpy,hpn,hmod⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,mem_range.mpr (Nat.lt_succ_of_le hpn),by
      rw [show A p = D p from if_pos ⟨hp,hpy⟩]
      exact mem_filter.mpr ⟨hN,hr,hmod⟩⟩
  refine (card_biUnion_le).trans ?_
  have bound (p : ℕ) : #(A p) ≤ (if y < p then N/M/(p*p) else 0)+1 := by
    unfold A
    split
    · rename_i h
      rw [if_pos h.2]
      have hpc : M.Coprime p := (coprime_sieve h.1 h.2).symm
      exact count_fibre N M (p*p) r z (hpc.mul_right hpc)
    · simp
  refine (sum_le_sum (fun p _ => bound p)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right (tail_sum _ _ _ (by omega)) _

end LucasTail

namespace LucasTail
open Finset OMA.S_oeis_a304523
open scoped Classical

lemma luc_pos (k : ℕ) : 0 < luc k := by
  cases k with
  | zero => simp [luc]
  | succ k =>
    induction k with
    | zero => simp [luc]
    | succ k ih => rw [luc]; omega

lemma luc_order : StrictMono (fun i : ℕ => luc (i+1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change luc (k+1) < luc (k+2)
  rw [luc]
  have := luc_pos k
  omega

lemma luc_bound (k : ℕ) : luc k ≤ 2^(k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [luc]
  | one => simp [luc]
  | more k ih ih' =>
    rw [luc]
    have he : 2^(k+1) ≤ (2:ℕ)^(k+1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ (2:ℕ) (k+2)]
    exact (Nat.add_le_add (ih.trans he) ih').trans_eq (by rw [mul_two])

lemma luc_rec (i : ℕ) : luc (i+2) = luc i + luc (i+1) := rfl

lemma cycle_start {m d : ℕ} (i : ℕ)
    (h : luc i ≡ luc (i+d) [MOD m])
    (h' : luc (i+1) ≡ luc (i+d+1) [MOD m]) :
    luc 0 ≡ luc d [MOD m] ∧ luc 1 ≡ luc (d+1) [MOD m] := by
  induction i with
  | zero => simpa using And.intro h h'
  | succ i ih =>
    rw [show i.succ+d = i+d+1 by omega] at h h'
    rw [luc_rec i, luc_rec (i+d)] at h'
    exact ih (h.add_right_cancel h') h

lemma cycle_exists (m : ℕ) (hm : 0 < m) :
    ∃ d, 0 < d ∧ d ≤ m*m ∧ ∀ j, luc j ≡ luc (j+d) [MOD m] := by
  let f := fun i => (luc i % m,luc (i+1) % m)
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (m*m+1)) (t := range m ×ˢ range m) (f := f)
    (by rw [card_product,card_range,card_range]; omega)
    (fun i _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hm)⟩)
  have ordered : ∃ i j, i < j ∧ j ≤ m*m ∧ f i = f j := by
    simp only [mem_range] at hx hy
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,h,by omega,he⟩
    · exact ⟨y,x,h,by omega,he.symm⟩
  obtain ⟨i,j,hij,b,e⟩ := ordered
  let d := j-i
  have ei : i+d=j := by unfold d;omega
  obtain ⟨h0,h1⟩ := cycle_start (m:=m) (d:=d) i
    (by rw [ei];exact congrArg Prod.fst e)
    (by rw [ei];exact congrArg Prod.snd e)
  refine ⟨d,by unfold d;omega,by unfold d;omega,?_⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa
  | one => simpa only [Nat.add_comm 1 d] using h1
  | more k ih ih' =>
    rw [show k+1+d=k+d+1 by omega] at ih'
    rw [show k+2+d=k+d+2 by omega, luc_rec k,luc_rec (k+d)]
    exact ih.add ih'

lemma repeat_mod {m d : ℕ} (hp : ∀ j, luc j ≡ luc (j+d) [MOD m]) (j t : ℕ) :
    luc j ≡ luc (j+t*d) [MOD m] := by
  induction t with
  | zero => simp only [zero_mul,add_zero]; exact Nat.ModEq.refl _
  | succ t ih =>
    rw [Nat.succ_mul,←add_assoc]
    exact ih.trans (hp _)

lemma shifts {m : ℕ} (hm : 0 < m) (k s : ℕ) :
    ∃ z : ℕ → ℕ, Function.Injective z ∧
      ∀ i ≤ s, (∃ j, z i = luc j) ∧ z i ≤ 2^((s+2)*(m*m)+1) ∧
        z i ≡ luc k [MOD m] := by
  obtain ⟨d,hd,hdm,hp⟩ := cycle_exists m hm
  let j := fun i : ℕ => k%d + i*d + (d-1)
  have he (i) : j i + 1 = k%d+(i+1)*d := by
    unfold j
    rw [Nat.succ_mul]
    omega
  have hmono : StrictMono j := by
    intro i l h
    exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hd) _) _
  refine ⟨fun i => luc (j i+1),(luc_order.comp hmono).injective,?_⟩
  intro i hi
  refine ⟨⟨j i+1,rfl⟩, (luc_bound _).trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · rw [he]
    have hi' := Nat.mul_le_mul (show i+1 ≤ s+1 by omega) hdm
    have h' : k%d < m*m := (Nat.mod_lt k hd).trans_le hdm
    rw [show (s+2)*(m*m)=(s+1)*(m*m)+m*m by ring]
    omega
  · change luc (j i+1) ≡ luc k [MOD m]
    rw [he]
    apply (repeat_mod hp (k%d) (i+1)).symm.trans
    have ht := repeat_mod hp (k%d) (k/d)
    rwa [Nat.mul_comm (k/d),Nat.mod_add_div] at ht

end LucasTail

namespace LucasTail
open Finset OMA.S_oeis_a304523
open scoped Classical

lemma admissible_shift {n k y m z : ℕ} (hy : 2 ≤ y)
    (hm : m = y.factorial ^ 2) (hz : z ≡ luc k [MOD m])
    (r : ℕ) (hr : n ≡ r [MOD m])
    (hc : (r + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ r ≡ luc k [MOD p*p]) :
    (n + z) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ z [MOD p*p] := by
  have hdiv (p : ℕ) (hp : 0 < p) (hpy : p ≤ y) : p*p ∣ m := by
    rw [hm,pow_two]
    exact mul_dvd_mul (Nat.dvd_factorial hp hpy) (Nat.dvd_factorial hp hpy)
  have h2 : 2 ∣ m := dvd_trans (dvd_mul_right 2 2) (hdiv 2 (by decide) hy)
  constructor
  · exact Eq.trans ((hr.add hz).of_dvd h2) hc.1
  · intro p pp hpy he
    have hp := hdiv p pp.pos hpy
    exact hc.2 p pp hpy (((hr.of_dvd hp).symm.trans he).trans (hz.of_dvd hp))

lemma find_large_blocker {n N z y : ℕ} (hs : ∃ j, z = luc j)
    (hzn : z < n) (hn : n < N)
    (h : (n + z) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ z [MOD p*p])
    (hbad : ¬ P n z (n-z)) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ≤ N.sqrt ∧ n ≡ z [MOD p*p] := by
  have hnq : ¬ Squarefree (n-z) := by
    have := h.1
    exact fun hq => hbad ⟨hs,by omega,Nat.odd_iff.mpr (by omega),hq,by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hnq
  push Not at hnq
  obtain ⟨p,hp,hd⟩ := hnq
  have he := ((Nat.modEq_iff_dvd' hzn.le).mpr hd).symm
  exact ⟨p,hp,lt_of_not_ge fun he' => h.2 _ hp he' he,
    Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hd).trans (by omega)),he⟩

lemma finite_reps (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
  apply ((range (n+1) ×ˢ range (n+1)).finite_toSet).subset
  intro t ht
  have hsum := (show P n t.1 t.2 from ht).2.2.2.2
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

lemma card_reps {n s : ℕ} {z : ℕ → ℕ} (hz : Function.Injective z)
    (h : ∀ i ≤ s, P n (z i) (n-z i)) :
    s+1 ≤ a n := by
  let f := fun i => (z i,n-z i)
  have hf : Function.Injective f := fun _ _ e => hz (congrArg Prod.fst e)
  have hs : (↑((range (s+1)).image f) : Set (ℕ × ℕ)) ⊆ {t : ℕ × ℕ | P n t.1 t.2} := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact h i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hu := Set.ncard_le_ncard hs (finite_reps n)
  rwa [Set.ncard_coe_finset,card_image_of_injective _ hf,card_range] at hu

lemma from_a_pos {n : ℕ} (ha : 0 < a n) (y : ℕ) :
    ∃ k, (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p] := by
  obtain ⟨⟨l,t⟩,ht⟩ := (Set.ncard_pos (finite_reps n)).mp ha
  obtain ⟨⟨k,rfl⟩,_,ho,hs,h⟩ := (show P n l t from ht)
  refine ⟨k, by have := Nat.odd_iff.mp ho;omega, ?_⟩
  intro p hp _ he
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by
    have H := (Nat.modEq_iff_dvd' (show luc k ≤ n by omega)).mp he.symm
    rwa [show n-luc k=t by omega] at H)

end LucasTail

namespace LucasTail
open Finset OMA.S_oeis_a304523
open scoped Classical

/-- A quantitative bound for any collection of locally admissible inputs
having at most s representations with Lucas summand at most √n. -/
theorem sieve_bound (bad : ℕ → Prop) [DecidablePred bad] (s : ℕ)
    (localTest : ∀ n, bad n → ∀ y : ℕ, 2 ≤ y → y ≤ n →
      ∃ k, (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p])
    (scarce : ∀ n, bad n → ∀ z : ℕ → ℕ, Function.Injective z →
      (∀ i ≤ s, z i * z i ≤ n ∧ P n (z i) (n-z i)) → False)
    (N y : ℕ) (hy : 2 ≤ y) :
    let M := y.factorial ^ 2
    let B := 2^((s+2)*(M*M)+1)
    Finset.card ((range N).filter bad) ≤ y+B*B+1 + M*((s+1)*((N/M)/y + (N.sqrt+1))) := by
  intro M B
  let C := y+B*B+1
  let part := fun r : ℕ =>
    (range N).filter fun n => bad n ∧ C ≤ n ∧ n % M = r
  have hp : 0 < M := pow_pos (Nat.factorial_pos y) _
  have bound (r : ℕ) : #(part r) ≤ (s+1)*((N/M)/y + (N.sqrt+1)) := by
    rcases (part r).eq_empty_or_nonempty with h|⟨b,hb⟩
    · rw [h,card_empty]; exact Nat.zero_le _
    obtain ⟨_,hbad,hc,hr⟩ := mem_filter.mp hb
    obtain ⟨k,hk⟩ := localTest b hbad y hy (by unfold C at hc;omega)
    obtain ⟨z,hz,hs⟩ := shifts hp k s
    let blocks := fun i : ℕ => (range N).filter fun n =>
      n ≡ b [MOD M] ∧ ∃ p : ℕ, p.Prime ∧ y < p ∧ p ≤ N.sqrt ∧ n ≡ z i [MOD p*p]
    have hsub : part r ⊆ (range (s+1)).biUnion blocks := by
      intro n hn
      obtain ⟨hnN,hb',hsz,hr'⟩ := mem_filter.mp hn
      have hn' : n ≡ b [MOD M] := hr'.trans hr.symm
      have hl (i) (hi : i ≤ s) : z i * z i < n := by
        have hzi : z i ≤ B := (hs i hi).2.1
        have hzz := Nat.mul_le_mul hzi hzi
        unfold C at hsz
        omega
      by_contra hnmem
      apply scarce n hb' z hz
      intro i hi
      refine ⟨(hl i hi).le,?_⟩
      by_contra he
      obtain ⟨hrep,_,hzmod⟩ := hs i hi
      have hzi : z i < n := (Nat.le_self_pow (by decide : 2 ≠ 0) (z i)).trans_lt
        (by rw [pow_two];exact hl i hi)
      have hrem := find_large_blocker hrep hzi (mem_range.mp hnN)
        (admissible_shift hy rfl hzmod b hn' hk) he
      exact hnmem (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨hnN,hn',hrem⟩⟩)
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun i _ => count_rough hy N b (z i))).trans ?_
    rw [sum_const,card_range,smul_eq_mul]
  have sub : (range N).filter bad ⊆ range C ∪ (range M).biUnion part := by
    intro n hn
    obtain ⟨hu,hb⟩ := mem_filter.mp hn
    rcases lt_or_ge n C with lo|hi
    · exact mem_union.mpr (Or.inl (mem_range.mpr lo))
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨n%M,mem_range.mpr (Nat.mod_lt n hp),
      mem_filter.mpr ⟨hu,hb,hi,rfl⟩⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => bound i)).trans ?_)
  rw [sum_const,card_range,smul_eq_mul]

end LucasTail

namespace LucasTail
open Finset OMA.S_oeis_a304523
open scoped Classical

lemma scale_count {s D M y N C b : ℕ} (hy : 2*D*(s+1) ≤ y)
    (hb : b ≤ C + M*((s+1)*((N/M)/y+(N.sqrt+1))))
    (h : (2*(D*C+2*D*M*(s+1)+1))^2 ≤ N) :
    D*b ≤ N := by
  have hlarge : 2*(D*C+2*D*M*(s+1)+1) ≤ N.sqrt := by
    rw [Nat.le_sqrt,← pow_two]
    exact h
  have ha : 1 ≤ N.sqrt := by omega
  have cond : 2*D*(M*((s+1)*(N/M/y))) ≤ N := by
    rw [show 2*D*(M*((s+1)*(N/M/y))) = M*((2*D*(s+1))*(N/M/y)) by ring]
    exact (Nat.mul_le_mul_left M
      ((Nat.mul_le_mul_right (N/M/y) hy).trans (Nat.mul_div_le _ _))).trans
      (Nat.mul_div_le _ _)
  have rest : 2*(D*C+D*M*(s+1)*(N.sqrt+1)) ≤ N := by
    apply le_trans _ (Nat.sqrt_le N)
    apply le_trans _ (Nat.mul_le_mul_right N.sqrt hlarge)
    have h1 := Nat.mul_le_mul_left (D*C) ha
    have h2 := Nat.mul_le_mul_left (D*M*(s+1)) ha
    nlinarith only [h1,h2,ha]
  have hh := Nat.mul_le_mul_left D hb
  linarith only [cond,rest,hh]

/-- Zero natural density, in a denominator-only formulation. -/
theorem sparse (bad : ℕ → Prop) [DecidablePred bad] (s : ℕ)
    (localTest : ∀ n, bad n → ∀ y : ℕ, 2 ≤ y → y ≤ n →
      ∃ k, (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p])
    (scarce : ∀ n, bad n → ∀ z : ℕ → ℕ, Function.Injective z →
      (∀ i ≤ s, z i * z i ≤ n ∧ P n (z i) (n-z i)) → False)
    (D : ℕ) : ∃ N₀, ∀ N ≥ N₀, D * #((range N).filter bad) ≤ N := by
  let y := 2*D*(s+1)+2
  let M := y.factorial^2
  let B := 2^((s+2)*(M*M)+1)
  let C := y+B*B+1
  refine ⟨(2*(D*C+2*D*M*(s+1)+1))^2, fun N hN => ?_⟩
  exact scale_count (M:=M) (y:=y) (C:=C) (s:=s) (by unfold y; omega)
    (sieve_bound bad s localTest scarce N y (by unfold y; omega)) hN

/-- For any fixed positive count threshold the inputs with between
one and that many representations form a set of natural density zero.
No local assumption or conjecture about Lucas numbers is used. -/
theorem positive_bounded_density (s D : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, D * #((range N).filter fun n => 0 < a n ∧ a n ≤ s) ≤ N := by
  refine sparse (fun n => 0 < a n ∧ a n ≤ s) s ?_ ?_ D
  · exact fun _ h y _ _ => from_a_pos h.1 y
  · intro n h z hz hs
    exact (Nat.not_succ_le_self s) ((card_reps hz (fun i hi => (hs i hi).2)).trans h.2)

theorem unique_density (D : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, D * #((range N).filter fun n => a n = 1) ≤ N := by
  simpa only [show (fun n => 0 < a n ∧ a n ≤ 1) = (fun n => a n = 1) by
    funext n; exact propext (by omega)] using positive_bounded_density 1 D

end LucasTail

namespace LucasTail
open OMA.S_oeis_a304523
open scoped Classical

lemma pair_fib {R : Type} [CommRing R] {x z : R}
    (hx : x*x = 1+x) (hz : z*z = 1+z) (k : ℕ) :
    x^k-z^k = Nat.fib k * (x-z) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h g =>
    rw [Nat.fib_add_two,Nat.cast_add,add_mul,←h,←g,pow_add x k 2,pow_add z k 2,
      pow_two x,pow_two z,hx,hz,pow_succ,pow_succ]
    ring

lemma pair_luc {R : Type} [CommRing R] {x z : R}
    (hx : x*x = 1+x) (hz : z*z = 1+z) (hs : x+z=1) (k : ℕ) :
    (luc k : R) = x^k+z^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [luc]
  | one => simp [luc,hs]
  | more k h g =>
    rw [luc,Nat.cast_add,h,g,pow_add x k 2,pow_add z k 2,
      pow_two x,pow_two z,hx,hz,pow_succ,pow_succ]
    ring

lemma ring_step {R : Type} [CommRing R] {x z : R}
    (hx : x*x=1+x) (hz : z*z=1+z) (hs : x+z=1) (hc : x*z= -1)
    (h5 : (x-z)^2 = 5) (u : ℕ) {t : ℕ} (ht : Even t) :
    (luc (u+2*t) : R) = luc u + 5 * Nat.fib t * Nat.fib (u+t) := by
  have h : x^t*z^t=1 := by rw [←mul_pow,hc,ht.neg_one_pow]
  rw [pair_luc hx hz hs, pair_luc hx hz hs]
  have e : (5:R)*Nat.fib t*Nat.fib (u+t) = (x^t-z^t)*(x^(u+t)-z^(u+t)) := by
    rw [pair_fib hx hz,pair_fib hx hz,←h5]
    ring
  rw [e,two_mul,pow_add x u,pow_add z u,pow_add x t,pow_add z t,pow_add x u,pow_add z u]
  linear_combination (x^u+z^u)*h

lemma new_step (u : ℕ) {t : ℕ} (ht : Even t) :
    luc (u+2*t) = luc u + 5 * Nat.fib t * Nat.fib (u+t) := by
  let A := QuadraticAlgebra ℤ 1 1
  let x : A := QuadraticAlgebra.omega
  have hx : x*x=1+x := by
    unfold x
    rw [QuadraticAlgebra.omega_mul_omega_eq_add,one_smul,one_smul]
  have hz : (1-x)*(1-x)=1+(1-x) := by linear_combination hx
  have hc : x*(1-x)= -1 := by linear_combination -hx
  have h5 : (x-(1-x))^2=5 := by linear_combination 4*hx
  have he := ring_step hx hz (by ring) hc h5 u ht
  apply (Nat.cast_injective (R := ℤ))
  apply (QuadraticAlgebra.algebraMap_injective (R:=ℤ) (a:=1) (b:=1))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,map_add,map_mul,map_natCast,map_ofNat] using he

lemma prime_cycle {p : ℕ} (hp : Nat.Prime p) (h5 : 5 < p) :
    p ∣ Nat.fib (p^2-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) 1 1
  let i : ZMod p →+* A := algebraMap _ _
  have inj : Function.Injective i := QuadraticAlgebra.algebraMap_injective
  have : CharP A p := charP_of_injective_ringHom inj p
  have unit2 : IsUnit (2:A) := by
    have h := (ZMod.isUnit_iff_coprime 2 p).mpr (hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
    simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using IsUnit.map i h
  have base5 : (5:ZMod p) ≠ 0 := by
    have h : ¬p ∣ 5 := fun h => (not_le.mpr h5) (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp h
  have frob : (5:A)^(p-1)=1 := by
    simpa only [map_pow,map_ofNat,map_one] using congrArg i (ZMod.pow_card_sub_one_eq_one base5)
  let x : A := QuadraticAlgebra.omega
  have hx : x*x=1+x := by
    unfold x
    rw [QuadraticAlgebra.omega_mul_omega_eq_add,one_smul,one_smul]
  have root (v : A) (hv : v*v=1+v) : v^(p^2-1)=1 := by
    have hs : (v+v-1)^2=5 := by linear_combination 4*hv
    have hh : (v+v-1)^(p^2-1)=1 := by
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
      have hf : p^2-1 = 2*((p-1)*(k+1)) := by
        rw [hk]
        rw [Nat.add_sub_cancel]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [hf,pow_mul,hs,pow_mul,frob,one_pow]
    have hT : (v+v-1)^(p^2)=v+v-1 := by
      calc
        _ = (v+v-1)^(p^2-1)*(v+v-1) := by
          rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ p^2 by nlinarith)]
        _ = _ := by rw [hh,one_mul]
    rw [pow_two p,pow_mul,sub_pow_char,add_pow_char,one_pow,sub_pow_char,
      add_pow_char,one_pow,←pow_mul,←pow_two] at hT
    have ha := unit2.mul_left_cancel (show (2:A)*v^(p^2)=2*v by
      linear_combination hT)
    calc
      _ = v^(p^2-1)*(v*(v-1)) := by rw [show v*(v-1)=1 by linear_combination hv,mul_one]
      _ = 1 := by rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (show 1 ≤ p^2 by nlinarith),ha]
                  linear_combination hv
  have hz : (1-x)*(1-x) = 1+(1-x) := by linear_combination hx
  have eq := pair_fib hx hz (p^2-1)
  rw [root x hx,root (1-x) hz,sub_self] at eq
  have hu : IsUnit (5:A) := by simpa only [map_ofNat] using IsUnit.map i (isUnit_iff_ne_zero.mpr base5)
  have hs : (x-(1-x))^2=5 := by linear_combination 4*hx
  have he : (Nat.fib (p^2-1):A)*5=0 := by
    rw [←hs,pow_two (x-(1-x)),←mul_assoc,←eq,zero_mul]
  have he' := hu.mul_right_cancel (he.trans (zero_mul (5:A)).symm)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply inj
  simpa only [map_natCast,map_zero] using he'

end LucasTail

namespace LucasTail
open OMA.S_oeis_a304523

theorem add_fib (k d : ℕ) :
    Nat.fib (k+d) + Nat.fib k * Nat.fib d =
      Nat.fib (k+1) * Nat.fib d + Nat.fib k * Nat.fib (d+1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [← Nat.add_assoc,Nat.fib_add, Nat.fib_add_two]
    ring

lemma fib_lift {p d : ℕ} (hd : p ∣ Nat.fib d) :
    p*p ∣ Nat.fib (p*d) := by
  rcases p.eq_zero_or_pos with rfl|hp
  · simp
  let f := fun j => (Nat.fib j : ZMod (p*p))
  have nil : f d * f d = 0 := by
    unfold f
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (mul_dvd_mul hd hd)
  have recu (k : ℕ) :
      f (k+d) + f k * f d = f (k+1) * f d + f k * f (d+1) := by
    unfold f
    simpa only [Nat.cast_add,Nat.cast_mul] using (congrArg (fun t : ℕ => (t:ZMod (p*p))) (add_fib k d))
  have recu' (k : ℕ) : f (k+d+1) = f k * f d + f (k+1)*f (d+1) := by
    simp only [f,Nat.fib_add k d,Nat.cast_add,Nat.cast_mul]
  have power (k : ℕ) :
      f ((k+1)*d) = ((k+1:ℕ):ZMod (p*p)) * f d * f (d+1)^k ∧
      f ((k+1)*d+1) = f (d+1)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hz : f ((k+1)*d) * f d = 0 := by
        rw [ih.1]
        calc
          _ = ((k+1:ℕ):ZMod (p*p)) * f (d+1)^k * (f d*f d) := by ring
          _ = _ := by rw [nil,mul_zero]
      constructor
      · rw [Nat.succ_mul (k+1)]
        have h := recu ((k+1)*d)
        rw [hz,add_zero,ih.1,ih.2] at h
        rw [h,pow_succ]
        simp only [Nat.cast_succ]
        ring
      · rw [Nat.succ_mul (k+1),recu',hz,zero_add,ih.2,pow_succ _ (k+1)]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have e := (power (p-1)).1
  rw [Nat.sub_add_cancel hp] at e
  change f (p*d) = 0
  have h0 : (p:ZMod (p*p))*f d = 0 := by
    unfold f
    rw [←Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (mul_dvd_mul_left p hd)
  rw [e,h0,zero_mul]

lemma large_step_dvd {p m : ℕ} (hp : Nat.Prime p) (h : 5 < p)
    (hpm : p ≤ m+1) : p^2-1 ∣ m.factorial ^ 3 := by
  have h₂ : 2 ≤ m := by omega
  have hd : p-1 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : 2 ∣ m.factorial := Nat.dvd_factorial (by omega) h₂
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨x,hx⟩ := ho
  have ht : x+1 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  have id : p^2-1 = (p-1)*2*(x+1) := by
    rw [hx,Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [id,pow_succ,pow_two]
  exact mul_dvd_mul (mul_dvd_mul hd h2) ht

lemma small_div {p m : ℕ} (hp : Nat.Prime p) (hpm : p ≤ m) (hm : 5 ≤ m) :
    p*p ∣ Nat.fib (2*m.factorial^4) := by
  by_cases h : 5 < p
  · have hu := fib_lift (prime_cycle hp h)
    have hv : p*(p^2-1) ∣ m.factorial^4 := by
      rw [pow_succ' _ 3]
      exact mul_dvd_mul (Nat.dvd_factorial hp.pos hpm) (large_step_dvd hp h (by omega))
    exact dvd_trans hu (Nat.fib_dvd _ _ (dvd_mul_of_dvd_right hv 2))
  · have hv : Nat.factorial 5 ∣ 2*m.factorial^4 := by
      exact dvd_mul_of_dvd_right ((Nat.factorial_dvd_factorial hm).trans
        (dvd_pow_self _ (by decide : 4 ≠ 0))) _
    have cases : p=2 ∨ p=3 ∨ p=5 := by
      have := hp.two_le
      have hn : p ≠ 4 := by intro he; subst p; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    rcases cases with rfl|rfl|rfl
    · exact (show 2*2 ∣ Nat.fib 6 by decide).trans (Nat.fib_dvd _ _ ((by decide : 6 ∣ Nat.factorial 5).trans hv))
    · exact (show 3*3 ∣ Nat.fib 12 by decide).trans (Nat.fib_dvd _ _ ((by decide : 12 ∣ Nat.factorial 5).trans hv))
    · have h25 : 25 ∣ 2*m.factorial^4 := by
        apply dvd_mul_of_dvd_right
        have h5 := Nat.dvd_factorial (by decide : 0<5) hm
        exact (mul_dvd_mul h5 h5).trans (by rw [←pow_two];exact pow_dvd_pow _ (by decide : 2 ≤ 4))
      exact (show 5*5 ∣ Nat.fib 25 by decide).trans (Nat.fib_dvd _ _ h25)

end LucasTail

open OMA.S_oeis_a304523
namespace LucasTail

lemma no_collide {p k T : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (ht : Even T) (hu : Nat.gcd k T ∣ 3)
    (hf : p ∣ Nat.fib T) (hn : ¬p*p ∣ Nat.fib T) :
    ¬luc k ≡ luc (k+2*T) [MOD p*p] := by
  have he : ¬p ∣ Nat.fib (k+T) := by
    intro h
    have hb : p ∣ Nat.fib ((k+T).gcd T) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd h hf
    rw [Nat.gcd_add_self_left] at hb
    have h2 : p ∣ Nat.fib 3 := hb.trans (Nat.fib_dvd _ _ hu)
    exact (not_le.mpr h5) ((Nat.le_of_dvd (by decide : 0 < Nat.fib 3) h2).trans (by decide))
  have hq := (hp.coprime_iff_not_dvd.mpr he).pow_left 2
  have h5' : ¬p ∣ 5 := fun h => (not_le.mpr h5) (Nat.le_of_dvd (by decide) h)
  have hr := (hp.coprime_iff_not_dvd.mpr h5').pow_left 2
  rw [pow_two] at hq hr
  rw [new_step k ht,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  intro h
  exact hn (hr.dvd_of_dvd_mul_left (hq.dvd_of_dvd_mul_right h))

theorem unramified_step {p y : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hy : p = y+1) (ho : ¬ p*p ∣ Nat.fib (p^2-1)) :
    let T := 2*y.factorial^4
    p.Coprime T ∧ p ∣ Nat.fib T ∧ ¬ p*p ∣ Nat.fib T := by
  intro T
  have hc : p.Coprime T := by
    have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) hd)
    have hf := coprime_sieve hp (show y < p by omega)
    unfold T
    rw [show y.factorial^4 = (y.factorial^2)^2 by ring]
    exact h2.mul_right (hf.pow_right 2)
  have hd := large_step_dvd hp hp5 hy.le
  have hT : p^2-1 ∣ T :=
    dvd_mul_of_dvd_right (hd.trans (pow_dvd_pow _ (by decide : 3 ≤ 4))) _
  have ha := prime_cycle hp hp5
  refine ⟨hc,ha.trans (Nat.fib_dvd _ _ hT),?_⟩
  intro bad
  have H := Nat.dvd_gcd (fib_lift ha) bad
  rw [←Nat.fib_gcd, Nat.mul_comm p (p^2-1), hc.gcd_mul_right_cancel] at H
  exact ho (H.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_left _ _)))

lemma neighboring_pair {p D : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hd : p.Coprime D) (k : ℕ) :
    ∃ x : ℕ, x ≡ k [MOD D] ∧ ¬p ∣ x ∧ ¬p ∣ x+D := by
  have h1 := hp.coprime_iff_not_dvd.mp hd
  have h2 : ¬p ∣ D+D := by
    rw [←two_mul]
    exact fun he => (hp.dvd_mul.mp he).elim
      (fun h => (not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h)) h1
  have after (x : ℕ) (h : p ∣ x) : (¬p ∣ x+D) ∧ ¬p ∣ x+D+D := by
    rw [add_assoc]
    exact ⟨fun hc => h1 ((Nat.dvd_add_right h).mp hc),fun hc => h2 ((Nat.dvd_add_right h).mp hc)⟩
  have step (x : ℕ) : x+D ≡ x [MOD D] := by simp [Nat.ModEq]
  by_cases a : p ∣ k
  · exact ⟨_,step k,after k a⟩
  by_cases b : p ∣ k+D
  · exact ⟨_,(step (k+D)).trans (step k),after _ b⟩
  exact ⟨k,Nat.ModEq.refl _,a,b⟩

lemma extend_index {p y n k : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hy : p = y+1) (ho : ¬ p*p ∣ Nat.fib (p^2-1))
    (hg : Nat.gcd k (2*y.factorial^4) ∣ 3) :
    let T := 2*y.factorial^4
    ∃ j, j ≡ k [MOD 2*T] ∧ Nat.gcd j (2*p.factorial^4) ∣ 3 ∧ ¬n ≡ luc j [MOD p*p] := by
  intro T
  obtain ⟨hc,hf,hn⟩ := unramified_step hp hp5 hy ho
  have hd : p.Coprime (2*T) := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr (show 2<p by omega)) (Nat.le_of_dvd (by decide) h))).mul_right hc
  obtain ⟨x,hx,hx₀,hx₁⟩ := neighboring_pair hp hp5 hd k
  have hg' (j) (h : j ≡ k [MOD 2*T]) : Nat.gcd j T ∣ 3 := by
    rw [(h.of_dvd (dvd_mul_left T 2)).gcd_eq]
    exact hg
  have up (j) (h : j ≡ k [MOD 2*T]) (hj : ¬ p ∣ j) : Nat.gcd j (2*p.factorial^4) ∣ 3 := by
    have hjp := (hp.coprime_iff_not_dvd.mpr hj).pow_left 4
    have he : 2*p.factorial^4 = T*p^4 := by
      unfold T
      rw [hy,Nat.factorial_succ,mul_pow]
      ring
    rw [he,Nat.gcd_comm,hjp.gcd_mul_right_cancel,Nat.gcd_comm]
    exact hg' j h
  by_cases hb : n ≡ luc x [MOD p*p]
  · have he : x+2*T ≡ k [MOD 2*T] := by
      exact (show x+2*T ≡ x [MOD 2*T] by simp [Nat.ModEq]).trans hx
    exact ⟨_,he,up _ he hx₁,fun h => no_collide hp hp5 (even_two_mul _) (hg' _ hx) hf hn
      (hb.symm.trans h)⟩
  exact ⟨_,hx,up _ hx hx₀,hb⟩
end LucasTail

namespace LucasTail
open OMA.S_oeis_a304523

lemma lift_composite {y k : ℕ} (hy : 5 ≤ y) (hc : ¬ Nat.Prime (y+1))
    (hk : Nat.gcd k (2*y.factorial^4) ∣ 3) :
    Nat.gcd k (2*(y+1).factorial^4) ∣ 3 := by
  let g := k.gcd (2*y.factorial^4)
  have hg : g ∣ 3 := hk
  obtain ⟨u,hu⟩ : g ∣ k := Nat.gcd_dvd_left _ _
  have gf : g*y.factorial ∣ 2*y.factorial^4 := by
    have h3 := Nat.dvd_factorial (by decide : 0 < 3) (show 3 ≤ y by omega)
    exact dvd_mul_of_dvd_right ((mul_dvd_mul (hg.trans h3) (dvd_refl _)).trans
      (by rw [←pow_two];exact pow_dvd_pow _ (by decide : 2 ≤ 4))) _
  have cop : u.Coprime y.factorial := by
    have H : Nat.gcd (g*u) (g*y.factorial) ∣ g :=
      Nat.dvd_gcd (by rw [←hu];exact Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) gf)
    rw [Nat.gcd_mul_left] at H
    have gp : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left gp (by rw [mul_one];exact H))
  have next : u.Coprime (y+1) := by
    apply Nat.coprime_of_dvd
    intro p hp hu' hd
    have hle := Nat.le_of_dvd (by omega : 0 < y+1) hd
    have hn : p ≠ y+1 := fun h => hc (h ▸ hp)
    exact (hp.coprime_iff_not_dvd.mp (cop.coprime_dvd_right
      (Nat.dvd_factorial hp.pos (by omega : p ≤ y))).symm) hu'
  have even : u.Coprime 2 := cop.coprime_dvd_right (Nat.dvd_factorial (by decide) (by omega))
  have h' : u.Coprime (2*(y+1).factorial^4) := by
    rw [Nat.factorial_succ]
    exact even.mul_right ((next.mul_right cop).pow_right 4)
  rw [hu,h'.gcd_mul_right_cancel]
  exact (Nat.gcd_dvd_left _ _).trans hg

lemma preserve_mod {m k j : ℕ} (h : j ≡ k [MOD 2*m]) (he : Even m)
    {q : ℕ} (hq : q ∣ Nat.fib m) :
    luc j ≡ luc k [MOD q] := by
  have ht (a : ℕ) : luc a ≡ luc (a+2*m) [MOD q] := by
    rw [new_step _ he,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _
  have hm (b : ℕ) : luc b ≡ luc (b%(2*m)) [MOD q] := by
    have eq := repeat_mod ht (b%(2*m)) (b/(2*m))
    rw [Nat.mul_comm (b/(2*m)),Nat.mod_add_div] at eq
    exact eq.symm
  have hx := hm j
  rw [show j%(2*m) = k%(2*m) from h] at hx
  exact hx.trans (hm k).symm

private lemma luc_val_0 : luc 0 = 2 := rfl
private lemma luc_val_1 : luc 1 = 1 := rfl
private lemma luc_val_2 : luc 2 = 3 := by rw [luc_rec 0,luc_val_0,luc_val_1]
private lemma luc_val_3 : luc 3 = 4 := by rw [luc_rec 1,luc_val_1,luc_val_2]
private lemma luc_val_4 : luc 4 = 7 := by rw [luc_rec 2,luc_val_2,luc_val_3]
private lemma luc_val_5 : luc 5 = 11 := by rw [luc_rec 3,luc_val_3,luc_val_4]
private lemma luc_val_6 : luc 6 = 18 := by rw [luc_rec 4,luc_val_4,luc_val_5]
private lemma luc_val_7 : luc 7 = 29 := by rw [luc_rec 5,luc_val_5,luc_val_6]
private lemma luc_val_8 : luc 8 = 47 := by rw [luc_rec 6,luc_val_6,luc_val_7]
private lemma luc_val_9 : luc 9 = 76 := by rw [luc_rec 7,luc_val_7,luc_val_8]
private lemma luc_val_10 : luc 10 = 123 := by rw [luc_rec 8,luc_val_8,luc_val_9]
private lemma luc_val_11 : luc 11 = 199 := by rw [luc_rec 9,luc_val_9,luc_val_10]
private lemma luc_val_12 : luc 12 = 322 := by rw [luc_rec 10,luc_val_10,luc_val_11]
private lemma luc_val_13 : luc 13 = 521 := by rw [luc_rec 11,luc_val_11,luc_val_12]
private lemma luc_val_14 : luc 14 = 843 := by rw [luc_rec 12,luc_val_12,luc_val_13]
private lemma luc_val_15 : luc 15 = 1364 := by rw [luc_rec 13,luc_val_13,luc_val_14]
private lemma luc_val_16 : luc 16 = 2207 := by rw [luc_rec 14,luc_val_14,luc_val_15]
private lemma luc_val_17 : luc 17 = 3571 := by rw [luc_rec 15,luc_val_15,luc_val_16]
private lemma luc_val_18 : luc 18 = 5778 := by rw [luc_rec 16,luc_val_16,luc_val_17]
private lemma luc_val_19 : luc 19 = 9349 := by rw [luc_rec 17,luc_val_17,luc_val_18]
private lemma luc_val_20 : luc 20 = 15127 := by rw [luc_rec 18,luc_val_18,luc_val_19]
private lemma luc_val_21 : luc 21 = 24476 := by rw [luc_rec 19,luc_val_19,luc_val_20]
private lemma luc_val_22 : luc 22 = 39603 := by rw [luc_rec 20,luc_val_20,luc_val_21]
private lemma luc_val_23 : luc 23 = 64079 := by rw [luc_rec 21,luc_val_21,luc_val_22]
private lemma luc_val_24 : luc 24 = 103682 := by rw [luc_rec 22,luc_val_22,luc_val_23]
private lemma luc_val_25 : luc 25 = 167761 := by rw [luc_rec 23,luc_val_23,luc_val_24]
private lemma luc_val_26 : luc 26 = 271443 := by rw [luc_rec 24,luc_val_24,luc_val_25]
private lemma luc_val_27 : luc 27 = 439204 := by rw [luc_rec 25,luc_val_25,luc_val_26]
private lemma luc_val_28 : luc 28 = 710647 := by rw [luc_rec 26,luc_val_26,luc_val_27]
private lemma luc_val_29 : luc 29 = 1149851 := by rw [luc_rec 27,luc_val_27,luc_val_28]
private lemma luc_val_30 : luc 30 = 1860498 := by rw [luc_rec 28,luc_val_28,luc_val_29]
private lemma luc_val_31 : luc 31 = 3010349 := by rw [luc_rec 29,luc_val_29,luc_val_30]
private lemma luc_val_32 : luc 32 = 4870847 := by rw [luc_rec 30,luc_val_30,luc_val_31]
private lemma luc_val_33 : luc 33 = 7881196 := by rw [luc_rec 31,luc_val_31,luc_val_32]
private lemma luc_val_34 : luc 34 = 12752043 := by rw [luc_rec 32,luc_val_32,luc_val_33]
private lemma luc_val_35 : luc 35 = 20633239 := by rw [luc_rec 33,luc_val_33,luc_val_34]
private lemma luc_val_36 : luc 36 = 33385282 := by rw [luc_rec 34,luc_val_34,luc_val_35]
private lemma luc_val_37 : luc 37 = 54018521 := by rw [luc_rec 35,luc_val_35,luc_val_36]
private lemma luc_val_38 : luc 38 = 87403803 := by rw [luc_rec 36,luc_val_36,luc_val_37]
private lemma luc_val_39 : luc 39 = 141422324 := by rw [luc_rec 37,luc_val_37,luc_val_38]

set_option maxHeartbeats 600000 in
lemma base_small (n : ℕ) :
    ∃ k, Nat.gcd k (2*(Nat.factorial 5)^4) ∣ 3 ∧
      (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ 5 → ¬ n ≡ luc k [MOD p*p] := by
  have choose (k x : ℕ) (hx : luc k = x) (hg : Nat.gcd k (2*(Nat.factorial 5)^4) ∣ 3)
      (h : n%2 ≠ x%2) (h3 : n%9 ≠ x % 9) (h5 : n%25 ≠ x % 25) :
      ∃ k,
      Nat.gcd k (2*(Nat.factorial 5)^4) ∣ 3 ∧
        (n+luc k)%2=1 ∧ ∀ p : ℕ, p.Prime → p ≤ 5 → ¬n ≡ luc k [MOD p*p] := by
    refine ⟨k,hg,?_⟩
    rw [hx]
    refine ⟨by omega,?_⟩
    intro p hp he
    have hn : p ≠ 4 := by intro he;subst p;exact (by decide : ¬Nat.Prime 4) hp
    have := hp.two_le
    have cases : p=2 ∨ p=3 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl
    · change n%4 ≠ x%4
      omega
    · exact h3
    · exact h5
  by_cases he : n%2=0
  · by_cases h : n%9≠1 ∧ n%25≠1
    · exact choose 1 1 luc_val_1 (by decide) (by rw [show 1%2=1 by decide]; omega) (by rw [show 1%9=1 by decide]; omega) (by rw [show 1%25=1 by decide]; omega)
    by_cases h' : n%9≠2 ∧ n%25≠4
    · exact choose 7 29 luc_val_7 (by decide) (by rw [show 29%2=1 by decide]; omega) (by rw [show 29%9=2 by decide]; omega) (by rw [show 29%25=4 by decide]; omega)
    exact choose 13 521 luc_val_13 (by decide) (by rw [show 521%2=1 by decide]; omega) (by rw [show 521%9=8 by decide]; omega) (by rw [show 521%25=21 by decide]; omega)
  · by_cases h : n%9=4
    · by_cases h' : n%25=1
      · exact choose 39 141422324 luc_val_39 (by decide) (by rw [show 141422324%2=0 by decide]; omega) (by rw [show 141422324%9=5 by decide]; omega) (by rw [show 141422324%25=24 by decide]; omega)
      exact choose 21 24476 luc_val_21 (by decide) (by rw [show 24476%2=0 by decide]; omega) (by rw [show 24476%9=5 by decide]; omega) (by rw [show 24476%25=1 by decide]; omega)
    by_cases h' : n%25=4
    · exact choose 33 7881196 luc_val_33 (by decide) (by rw [show 7881196%2=0 by decide]; omega) (by rw [show 7881196%9=4 by decide]; omega) (by rw [show 7881196%25=21 by decide]; omega)
    exact choose 3 4 luc_val_3 (by decide) (by rw [show 4%2=0 by decide]; omega) (by rw [show 4%9=4 by decide]; omega) (by rw [show 4%25=4 by decide]; omega)

end LucasTail

namespace LucasTail
open OMA.S_oeis_a304523

theorem build_good_index {y : ℕ} (hy : 5 ≤ y)
    (hW : ∀ p : ℕ, p.Prime → 5 < p → p ≤ y → ¬p*p ∣ Nat.fib (p^2-1))
    (n : ℕ) :
    ∃ k, Nat.gcd k (2*y.factorial^4) ∣ 3 ∧
      (n + luc k) % 2 = 1 ∧ ∀ q : ℕ, q.Prime → q ≤ y → ¬ n ≡ luc k [MOD q*q] := by
  induction y,hy using Nat.le_induction with
  | base => exact base_small n
  | succ y hy ih =>
    obtain ⟨k,hg,h2,hq⟩ := ih (fun p hp hp5 hpy => hW p hp hp5 (by omega))
    by_cases hp : (y+1).Prime
    · have he : 5 < y+1 := by omega
      let T := 2*y.factorial^4
      obtain ⟨j,hj,hg',hn⟩ := extend_index (n:=n) hp he rfl (hW _ hp he le_rfl) hg
      have hev : Even T := even_two_mul _
      have hp2 := small_div Nat.prime_two (by omega : 2 ≤ y) hy
      have hd2 : 2 ∣ Nat.fib T := (dvd_mul_left 2 2).trans hp2
      have hparity := preserve_mod hj hev hd2
      refine ⟨j,hg',?_,?_⟩
      · exact Eq.trans (hparity.add_left n) h2
      · intro q pq hqy h
        rcases lt_or_eq_of_le hqy with hlt|rfl
        · exact hq q pq (by omega) (h.trans (preserve_mod hj hev (small_div pq (by omega) hy)))
        · exact hn h
    · refine ⟨k,lift_composite hy hp hg,h2,?_⟩
      intro q pq hqy
      exact hq q pq (by have h : q ≠ y+1 := by intro h;subst q;exact hp pq
                        omega)

theorem bounded_good {n y : ℕ} (hy : 2 ≤ y)
    (hW : ∀ p : ℕ, p.Prime → 5 < p → p ≤ y → ¬p*p ∣ Nat.fib (p^2-1)) :
    let M := y.factorial^2
    ∃ k < M*M, (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p] := by
  intro M
  obtain ⟨k,_,h2,hq⟩ := build_good_index (le_max_left 5 y)
    (fun p hp h5 hpy => hW p hp h5 (by omega)) n
  have hm : 0 < M := pow_pos (Nat.factorial_pos y) _
  obtain ⟨d,hd,hD,ht⟩ := cycle_exists M hm
  have e : luc (k%d) ≡ luc k [MOD M] := by
    have g := repeat_mod ht (k%d) (k/d)
    rwa [Nat.mul_comm (k/d),Nat.mod_add_div] at g
  exact ⟨k%d,(Nat.mod_lt k hd).trans_le hD,
    admissible_shift hy rfl e n (Nat.ModEq.refl _) ⟨h2,fun p hp hpy =>
      hq p hp (hpy.trans (le_max_right _ _))⟩⟩

end LucasTail

namespace OMA.R_oeis_a304523_R2
open OMA.S_oeis_a304523 LucasTail Finset
open scoped Classical

/-- Finite congruence tests, needed only when the sieve already includes
a prime with exceptional Fibonacci lifting. A failure forces a progression of zeros. -/
def H1 : Prop :=
  ∀ y : ℕ, 2 ≤ y → (∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ≤ y ∧ p*p ∣ Nat.fib (p^2-1)) →
    let M := y.factorial ^ 2
    ∀ r < M, ∃ k < M*M, (r + luc k) % 2 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≤ y → ¬ r ≡ luc k [MOD p*p]

/-- On the sparse set passing the local tests but having at most one
representation with a Lucas number ≤ √n, find a representation.
Outside Sun's list, require a large Lucas number and another representation. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∀ y : ℕ, 2 ≤ y → y ≤ n → ∃ k < (y.factorial ^ 2)*(y.factorial ^ 2),
      (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p]) →
    (∀ l t u v : ℕ, l*l ≤ n → u*u ≤ n → P n l t → P n u v → l = u) →
    ∃ l t, P n l t ∧ (n ∈ ({2, 3, 11, 13, 27, 29, 67, 139, 193, 247, 851} : Finset ℕ)
      ∨ (n < l*l ∧ ∃ u v, P n u v ∧ u ≠ l))

lemma finite_test {n y : ℕ} (hy : 2 ≤ y) (h : H1) :
    ∃ k < (y.factorial ^ 2)*(y.factorial ^ 2),
      (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p] := by
  let M := y.factorial^2
  by_cases hw : ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ≤ y ∧ p*p ∣ Nat.fib (p^2-1)
  case neg => exact bounded_good hy (fun p hp h5 hpy hdiv => hw ⟨p,hp,h5,hpy,hdiv⟩)
  obtain ⟨k,hk,hs⟩ := h y hy hw (n%M) (Nat.mod_lt n (pow_pos (Nat.factorial_pos y) 2))
  exact ⟨k,hk,admissible_shift hy rfl (Nat.ModEq.refl _) _ (Nat.mod_mod n M).symm hs⟩

/-- The two premises restricting n in H2 pick out a density-zero set,
even without the uniform solvability assumption H1. -/
theorem thin_inputs (D : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, D * #((range N).filter fun n =>
      (∀ y : ℕ, 2 ≤ y → y ≤ n → ∃ k < (y.factorial^2)*(y.factorial^2),
        (n + luc k) % 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ n ≡ luc k [MOD p*p]) ∧
      (∀ l t u v : ℕ, l*l ≤ n → u*u ≤ n → P n l t → P n u v → l = u)) ≤ N := by
  refine sparse _ 1 ?_ ?_ D
  · intro n h y hy hyn
    obtain ⟨k,_,hk⟩ := h.1 y hy hyn
    exact ⟨k,hk⟩
  · intro n h z hz hi
    have h₀ := hi 0 (by decide)
    have h₁ := hi 1 le_rfl
    exact Nat.zero_ne_one (hz (h.2 _ _ _ _ h₀.1 h₁.1 h₀.2 h₁.2))

theorem obstruction (h : ¬ H1) :
    ∃ M : ℕ, 0 < M ∧ ∃ r < M, ∀ n : ℕ, n % M = r → a n = 0 := by
  dsimp only [H1] at h
  push Not at h
  obtain ⟨y,hy,_,r,hr,hbad⟩ := h
  let M := y.factorial^2
  have hm : 0 < M := pow_pos (Nat.factorial_pos y) _
  refine ⟨M,hm,r,hr,?_⟩
  intro n hn
  by_contra h
  obtain ⟨k,hk⟩ := from_a_pos (Nat.pos_of_ne_zero h) y
  obtain ⟨d,hd,hdM,hp⟩ := cycle_exists M hm
  have he : luc (k%d) ≡ luc k [MOD M] := by
    have ht := repeat_mod hp (k%d) (k/d)
    rwa [Nat.mul_comm (k/d),Nat.mod_add_div] at ht
  have hnr : r ≡ n [MOD M] := (Nat.mod_eq_of_lt hr).trans hn.symm
  have ht := admissible_shift hy rfl he n hnr hk
  obtain ⟨p,hp',hpy,hh⟩ := hbad (k%d) ((Nat.mod_lt k hd).trans_le hdM) ht.1
  exact ht.2 p hp' hpy hh

/-- Either a complete arithmetic progression has no representations,
or every fixed lower threshold for a(n) holds with density one. -/
theorem scarce_or_progression :
    (∀ s D : ℕ, ∃ N₀, ∀ N ≥ N₀, D * #((range N).filter fun n => a n ≤ s) ≤ N) ∨
    ((∃ M : ℕ, 0 < M ∧ ∃ r < M, ∀ n : ℕ, n % M = r → a n = 0) ∧
      ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p*p ∣ Nat.fib (p^2-1)) := by
  by_cases h : H1
  · left
    intro s D
    refine sparse (fun n => a n ≤ s) s ?_ ?_ D
    · intro n _ y hy _
      obtain ⟨k,_,hk⟩ := finite_test (n:=n) hy h
      exact ⟨k,hk⟩
    · intro n hn z hz hi
      exact (Nat.not_succ_le_self s) ((card_reps hz (fun i h' => (hi i h').2)).trans hn)
  · exact Or.inr ⟨obstruction h,by
      by_contra hno
      apply h
      intro y hy hw
      obtain ⟨p,hp,h5,_,hd⟩ := hw
      exact (hno ⟨p,hp,h5,hd⟩).elim⟩

lemma eq_single {n l t u v : ℕ} (ha : a n = 1) (h₁ : P n l t) (h₂ : P n u v) :
    l = u := by
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp ha
  have h₁' : (l,t) ∈ {p : ℕ × ℕ | P n p.1 p.2} := h₁
  have h₂' : (u,v) ∈ {p : ℕ × ℕ | P n p.1 p.2} := h₂
  rw [hx,Set.mem_singleton_iff] at h₁' h₂'
  exact congrArg Prod.fst (h₁'.trans h₂'.symm)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304523.main := by
  intro hs hl n hn
  by_cases h : 1 < n
  · by_cases lo : ∀ l t u v : ℕ, l*l ≤ n → u*u ≤ n → P n l t → P n u v → l = u
    · obtain ⟨l,t,ht,he⟩ := hl n h (fun _ hy _ => finite_test hy hs) lo
      refine ⟨fun _ => (Set.ncard_pos (finite_reps n)).mpr ⟨(l,t),ht⟩,?_⟩
      intro ha
      rcases he with he|⟨_,u,v,hv,hu⟩
      · exact he
      · exact (hu (eq_single ha hv ht)).elim
    · push Not at lo
      obtain ⟨l,t,u,v,_,_,ht,hv,hne⟩ := lo
      exact ⟨fun _ => (Set.ncard_pos (finite_reps n)).mpr ⟨(l,t),ht⟩,
        fun ha => (hne (eq_single ha ht hv)).elim⟩
  · refine ⟨fun h' => (h h').elim,?_⟩
    intro ha
    obtain ⟨⟨x,t⟩,hxt⟩ := (Set.ncard_pos (finite_reps n)).mp (show 0 < a n by omega)
    obtain ⟨⟨k,hk⟩,ht,_,_,hx⟩ := (show P n x t from hxt)
    have := luc_pos k
    omega

end OMA.R_oeis_a304523_R2
