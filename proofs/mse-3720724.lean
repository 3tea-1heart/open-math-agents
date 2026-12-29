import OMAStatements.S_mse_3720724

-- Problem: mse-3720724
-- Credit: @apullin
--
-- For every sufficiently large k, construct a finite set of odd primes
-- with sum 2^k - 1 and product congruent to -1 modulo 2^k.
-- A switch has two choices with the same sum and cardinality; their
-- products differ by an odd multiple of a specified power of two.
-- Build disjoint switches and use them in increasing order of that power.
--
-- The two prime pools are separated by parity of their indices. Finite
-- seed witnesses cover the starting levels and start the filler interval.

namespace MSE3720724

open OMA.S_mse_3720724 (sopf)

theorem prime_prod_data {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) ∧ sopf (∏ p ∈ s, p) = ∑ p ∈ s, p := by
  refine ⟨Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p h ↦ (hp p h).squarefree), ?_⟩
  · intro p hps q hqs hpq
    exact Nat.coprime_iff_isRelPrime.mp ((hp p hps).coprime_iff_not_dvd.mpr
      (fun h ↦ hpq (((hp q hqs).dvd_iff_eq (hp p hps).ne_one).mp h).symm))
  · simp only [sopf, Nat.primeFactors_prod hp]

theorem composite_prime_prod {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (hs : 1 < s.card) :
    1 < (∏ p ∈ s, p) ∧ ¬ Nat.Prime (∏ p ∈ s, p) := by
  have hfac := Nat.primeFactors_prod hp
  constructor
  · apply Nat.nonempty_primeFactors.mp
    rw [hfac, ← Finset.card_pos]
    omega
  · intro h
    rw [h.primeFactors] at hfac
    have he := congrArg Finset.card hfac
    simp at he
    omega


end MSE3720724

-- Equal-sum choices and promotion by one power of two.

namespace MSE3720724

open Finset

def psum (s : Finset ℕ) : ℕ := ∑ p ∈ s, p
def pprod (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

lemma psum_union {s t : Finset ℕ} (h : Disjoint s t) :
    psum (s ∪ t) = psum s + psum t := sum_union h

lemma pprod_union {s t : Finset ℕ} (h : Disjoint s t) :
    pprod (s ∪ t) = pprod s * pprod t := prod_union h

lemma pprod_odd {s : Finset ℕ} (h : ∀ p ∈ s, Odd p) : Odd (pprod s) := by
  induction s using Finset.induction_on with
  | empty => simp [pprod]
  | @insert a s ha ih =>
    rw [pprod, prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun p hp ↦ h p (mem_insert_of_mem hp))

lemma pprod_mod_four {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) :
    (pprod s : ℤ) ≡ (psum s : ℤ) + 1 - (s.card : ℤ) [ZMOD 4] := by
  induction s using Finset.induction_on with
  | empty => norm_num [pprod, psum]
  | @insert a s ha ih =>
    have hao : Odd (a : ℤ) := by exact_mod_cast hs a (mem_insert_self ..)
    have hpo : Odd (pprod s : ℤ) := by
      exact_mod_cast pprod_odd (fun p hp ↦ hs p (mem_insert_of_mem hp))
    have hprev := ih fun p hp ↦ hs p (mem_insert_of_mem hp)
    have hm : ((a : ℤ) * pprod s) ≡ (a : ℤ) + (pprod s - 1) [ZMOD 4] := by
      obtain ⟨u, hu⟩ := hao
      obtain ⟨v, hv⟩ := hpo
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-(u * v), by rw [hu, hv]; ring⟩
    have h' := hm.trans ((Int.ModEq.refl (a : ℤ)).add (hprev.sub (Int.ModEq.refl 1)))
    have hrew : (a : ℤ) + (↑(psum s) + 1 - ↑s.card - 1) =
        ↑(a + psum s) + 1 - ↑(s.card + 1) := by push_cast; ring
    rw [hrew] at h'
    convert h' using 1
    · simp only [pprod, prod_insert ha, Nat.cast_mul]
    · simp [psum, sum_insert ha, card_insert_of_notMem ha]

structure Switch (j : ℕ) where
  left : Finset ℕ
  right : Finset ℕ
  sum_eq : psum right = psum left
  card_eq : right.card = left.card
  even_card : Even left.card
  primes : ∀ p ∈ left ∪ right, p.Prime ∧ Odd p
  flip : ∃ z : ℤ, Odd z ∧ (pprod right : ℤ) - pprod left = (2 : ℤ)^j * z

namespace Switch

def used {j : ℕ} (w : Switch j) : Finset ℕ := w.left ∪ w.right

lemma left_subset {j : ℕ} (w : Switch j) : w.left ⊆ w.used := subset_union_left
lemma right_subset {j : ℕ} (w : Switch j) : w.right ⊆ w.used := subset_union_right

lemma left_odd {j : ℕ} (w : Switch j) : Odd (pprod w.left : ℤ) := by
  exact_mod_cast pprod_odd (fun p hp ↦ (w.primes p (w.left_subset hp)).2)

lemma used_nonempty {j : ℕ} (w : Switch j) : w.used.Nonempty := by
  by_contra! he
  have h2 : w.left = ∅ ∧ w.right = ∅ := Finset.union_eq_empty.mp he
  obtain ⟨z, hz, hd⟩ := w.flip
  have hz0 : (2 : ℤ)^j * z = 0 := by simpa [pprod, h2.1, h2.2] using hd.symm
  have hzz : z ≠ 0 := by have := Int.odd_iff.mp hz; omega
  exact hzz ((mul_eq_zero.mp hz0).resolve_left (by positivity))

def swap {j : ℕ} (w : Switch j) : Switch j where
  left := w.right
  right := w.left
  sum_eq := w.sum_eq.symm
  card_eq := w.card_eq.symm
  even_card := w.card_eq ▸ w.even_card
  primes := by simpa [union_comm] using w.primes
  flip := by
    obtain ⟨z, hz, hd⟩ := w.flip
    exact ⟨-z, hz.neg, by linarith⟩

@[simp] lemma used_swap {j : ℕ} (w : Switch j) : w.swap.used = w.used := union_comm ..

def join {i j k : ℕ} (u : Switch i) (v : Switch j) (h : Disjoint u.used v.used)
    (hf : ∃ z : ℤ, Odd z ∧ (pprod u.right : ℤ) * pprod v.right -
        (pprod u.left : ℤ) * pprod v.left = (2 : ℤ)^k * z) : Switch k where
  left := u.left ∪ v.left
  right := u.right ∪ v.right
  sum_eq := by
    rw [psum_union (h.mono u.right_subset v.right_subset),
      psum_union (h.mono u.left_subset v.left_subset), u.sum_eq, v.sum_eq]
  card_eq := by
    rw [card_union_of_disjoint (h.mono u.right_subset v.right_subset),
      card_union_of_disjoint (h.mono u.left_subset v.left_subset), u.card_eq, v.card_eq]
  even_card := by
    rw [card_union_of_disjoint (h.mono u.left_subset v.left_subset)]
    exact u.even_card.add v.even_card
  primes := by
    intro p hp
    simp only [mem_union] at hp
    rcases hp with (hu | hv) | (hu | hv)
    · exact u.primes p (mem_union_left _ hu)
    · exact v.primes p (mem_union_left _ hv)
    · exact u.primes p (mem_union_right _ hu)
    · exact v.primes p (mem_union_right _ hv)
  flip := by
    rw [pprod_union (h.mono u.right_subset v.right_subset),
      pprod_union (h.mono u.left_subset v.left_subset)]
    push_cast
    exact hf

@[simp] lemma used_join {i j k : ℕ} (u : Switch i) (v : Switch j) (h : Disjoint u.used v.used)
    (hf) : (join (k := k) u v h hf).used = u.used ∪ v.used := by
  simp only [join, used]
  ac_rfl

lemma promote_pair {j : ℕ} (hj : 2 ≤ j) (u v : Switch j) (h : Disjoint u.used v.used) :
    ∃ w : Switch (j+1), w.used = u.used ∪ v.used := by
  let A : ℤ := pprod u.left
  let B : ℤ := pprod v.left
  let C : ℤ := pprod u.right
  let E : ℤ := pprod v.right
  let M : ℤ := 2^j
  obtain ⟨x, hx, hx'⟩ := u.flip
  obtain ⟨y, hy, hy'⟩ := v.flip
  change C - A = M * x at hx'
  change E - B = M * y at hy'
  have hC : C = A + M*x := by linarith
  have hE : E = B + M*y := by linarith
  have hM : 4 ∣ M := by
    change (2 : ℤ)^2 ∣ (2 : ℤ)^j
    exact pow_dvd_pow _ hj
  have hMxy : (M*x*y) % 4 = 0 := Int.emod_eq_zero_of_dvd <|
    (hM.trans (dvd_mul_right M x)).trans (dvd_mul_right (M*x) y)
  have haw : (A*y) % 2 = 1 := Int.odd_iff.mp (u.left_odd.mul hy)
  have hbw : (B*x) % 2 = 1 := Int.odd_iff.mp (v.left_odd.mul hx)
  have hf : (A*y + B*x + M*x*y) % 4 = 2 ∨ (B*x - A*y) % 4 = 2 := by omega
  rcases hf with hf | hf
  · have hf' : ∃ z : ℤ, Odd z ∧ C*E - A*B = (2 : ℤ)^j*2*z := by
      refine ⟨(A*y + B*x + M*x*y) / 2, Int.odd_iff.mpr (by omega), ?_⟩
      have ht : A*y + B*x + M*x*y = 2*((A*y+B*x+M*x*y)/2) := by omega
      change C*E - A*B = M*2*((A*y+B*x+M*x*y)/2)
      rw [mul_assoc, ← ht, hC, hE]
      ring
    exact ⟨join u v h (by simpa [pow_succ] using hf'), used_join ..⟩
  · have hf' : ∃ z : ℤ, Odd z ∧ C*B - A*E = (2 : ℤ)^j*2*z := by
      refine ⟨(B*x - A*y) / 2, Int.odd_iff.mpr (by omega), ?_⟩
      have ht : B*x - A*y = 2*((B*x - A*y)/2) := by omega
      change C*B - A*E = M*2*((B*x-A*y)/2)
      rw [mul_assoc, ← ht, hC, hE]
      ring
    have hsw : Disjoint u.used v.swap.used := by simpa using h
    exact ⟨join u v.swap hsw (by simpa [swap, pow_succ, A, B, C, E] using hf'),
      by simp⟩

lemma of_rectangle {a b c d j : ℕ} (h : a+d=b+c)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a.Prime ∧ Odd a) (hb : b.Prime ∧ Odd b) (hc : c.Prime ∧ Odd c)
    (hd : d.Prime ∧ Odd d)
    (hv : ∃ z : ℤ, Odd z ∧ ((b:ℤ)-a)*((c:ℤ)-a) = (2:ℤ)^j*z) :
    ∃ w : Switch j, w.used = {a,b,c,d} := by
  let w : Switch j :=
    { left := {a,d}
      right := {b,c}
      sum_eq := by simp [psum, had, hbc, h]
      card_eq := by simp [hbc, had]
      even_card := by simp [had]
      primes := by
        intro p hp
        simp only [mem_union, mem_insert, mem_singleton] at hp
        rcases hp with (rfl | rfl) | (rfl | rfl) <;> assumption
      flip := by
        obtain ⟨z, hz, hv'⟩ := hv
        refine ⟨z, hz, ?_⟩
        simp only [pprod, prod_insert (notMem_singleton.mpr had), prod_insert
          (notMem_singleton.mpr hbc), prod_singleton, Nat.cast_mul]
        rw [← hv']
        have hc : (d : ℤ) + a = (b : ℤ) + c := by exact_mod_cast (add_comm d a ▸ h)
        linarith [congrArg (fun x : ℤ ↦ (a : ℤ) * x) hc] }
  exact ⟨w, by ext x; simp only [w, used, mem_union, mem_insert, mem_singleton]; tauto⟩

end Switch
end MSE3720724

-- Dense subsets of an interval contain the needed rectangles.

namespace MSE3720724

open Finset

lemma card_le_bound_by_fiber {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} {B : ℕ} (hf : ∀ x ∈ s, f x ∈ t)
    (hb : ∀ y ∈ t, (s.filter (fun x ↦ f x = y)).card ≤ B) :
    s.card ≤ t.card * B := by
  rw [card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ _ ∈ t, B := sum_le_sum hb
    _ = _ := by simp

lemma eq_of_div_and_mod {a b q : ℕ} (hd : a / q = b / q) (hm : a % q = b % q) : a = b := by
  calc
    a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
    _ = b := by rw [hd, hm, Nat.mod_add_div]

lemma four_points {S : Finset ℕ} {Q H D : ℕ}
    (hQ : 0 < Q) (hD : 0 < D) (hH : 64 * D^2 ≤ H)
    (hS : S ⊆ range (Q*H)) (hS' : Q*H ≤ D*S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a+d = b+c ∧ a % H ≠ b % H ∧ a % H ≠ c % H ∧
        a ≠ d ∧ b ≠ c := by
  let Y := Q*H
  have hH0 : 0 < H := by nlinarith
  have hY0 : 0 < Y := Nat.mul_pos hQ hH0
  let P := S ×ˢ S
  let bad := P.filter (fun p ↦ p.1 % H = p.2 % H)
  let good := P.filter (fun p ↦ p.1 % H ≠ p.2 % H)
  have hSle : S.card ≤ Y := by simpa [Y] using card_le_card hS
  have hb : bad.card ≤ S.card * Q := by
    apply card_le_bound_by_fiber (f := Prod.fst) (t := S) (fun p hp ↦
      (mem_product.mp (mem_filter.mp hp).1).1)
    intro a ha
    have hi : (bad.filter (fun p ↦ p.1 = a)).card ≤ (range Q).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 / H)
      · intro p hp
        have hp' := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
        have hx := mem_range.mp (hS hp')
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH0).mpr hx)
      · intro p hp q hq he
        have hp1 := (mem_filter.mp hp).2
        have hq1 := (mem_filter.mp hq).2
        have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2
        have hq2 := (mem_filter.mp (mem_filter.mp hq).1).2
        exact Prod.ext (hp1.trans hq1.symm)
          (eq_of_div_and_mod he (by rw [← hp2, ← hq2, hp1, hq1]))
    simpa using hi
  let gap : ℕ × ℕ → ℕ := fun p ↦ Y + p.2 - p.1
  have hg_data {p : ℕ × ℕ} (hp : p ∈ good) :
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < Y ∧ p.2 < Y ∧ p.1 % H ≠ p.2 % H := by
    have hx := mem_product.mp (mem_filter.mp hp).1
    exact ⟨hx.1, hx.2, mem_range.mp (hS hx.1), mem_range.mp (hS hx.2), (mem_filter.mp hp).2⟩
  by_contra hnone
  have hg : good.card ≤ (2*Y) * (Q+2) := by
    have hg' : good.card ≤ (range (2*Y)).card * (Q+2) := by
      apply card_le_bound_by_fiber (f := gap)
      · intro p hp
        obtain ⟨_, _, h1, h2, _⟩ := hg_data hp
        apply mem_range.mpr
        dsimp [gap]
        omega
      · intro g _
        let T := good.filter (fun p ↦ gap p = g)
        change T.card ≤ Q+2
        rcases T.eq_empty_or_nonempty with he | ⟨p, hp⟩
        · simp [he]
        let A := T.filter (fun q ↦ q.1 % H = p.1 % H)
        let B := T.filter (fun q ↦ q.1 = p.2)
        let C := T.filter (fun q ↦ q.2 = p.1)
        have hs : T ⊆ (A ∪ B) ∪ C := by
          intro q hq
          by_contra! hn
          have hqa : q.1 % H ≠ p.1 % H := fun h ↦
            hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)))
          have hqb : q.1 ≠ p.2 := fun h ↦
            hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)))
          have hqc : q.2 ≠ p.1 := fun h ↦
            hn (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩))
          refine hnone ⟨p.1, ?_, p.2, ?_, q.1, ?_, q.2, ?_, ?_, ?_, hqa.symm, hqc.symm, hqb.symm⟩
          all_goals
            obtain ⟨hp1, hp2, hp1', hp2', hpH⟩ := hg_data (mem_filter.mp hp).1
            obtain ⟨hq1, hq2, hq1', hq2', hqH⟩ := hg_data (mem_filter.mp hq).1
            have hg1 := (mem_filter.mp hp).2
            have hg2 := (mem_filter.mp hq).2
            dsimp [gap] at hg1 hg2
            first | assumption | omega
        have hgap {p q : ℕ × ℕ} (hp : p ∈ T) (hq : q ∈ T) : p.1 + q.2 = p.2 + q.1 := by
          obtain ⟨_, _, hp1, hp2, _⟩ := hg_data (mem_filter.mp hp).1
          obtain ⟨_, _, hq1, hq2, _⟩ := hg_data (mem_filter.mp hq).1
          have hg1 := (mem_filter.mp hp).2
          have hg2 := (mem_filter.mp hq).2
          dsimp [gap] at hg1 hg2
          omega
        have hA : A.card ≤ (range Q).card := by
          apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 / H)
          · intro x hx
            have hlt := (hg_data (mem_filter.mp (mem_filter.mp hx).1).1).2.2.1
            exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hH0).mpr hlt)
          · intro x hx y hy he
            have h1 := eq_of_div_and_mod he
              ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
            have h2 := hgap (mem_filter.mp hx).1 (mem_filter.mp hy).1
            exact Prod.ext h1 (by omega)
        have hB : B.card ≤ 1 := card_le_one_iff.mpr (fun {x y} hx hy ↦ by
          have h1 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
          have h2 := hgap (mem_filter.mp hx).1 (mem_filter.mp hy).1
          exact Prod.ext h1 (by omega))
        have hC : C.card ≤ 1 := card_le_one_iff.mpr (fun {x y} hx hy ↦ by
          have h1 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
          have h2 := hgap (mem_filter.mp hx).1 (mem_filter.mp hy).1
          exact Prod.ext (by omega) h1)
        have hAB := card_union_le A B
        have hABC := card_union_le (A ∪ B) C
        have := card_le_card hs
        rw [card_range] at hA
        omega
    simpa using hg'
  have hsum : bad.card + good.card = S.card^2 := by
    rw [sq, ← card_product]
    exact card_filter_add_card_filter_not (s := P) _
  have ha : S.card^2 ≤ 7*Y*Q := by
    calc
      _ = bad.card + good.card := hsum.symm
      _ ≤ Y*Q + (2*Y)*(Q+2) := Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ hSle)) hg
      _ ≤ 7*Y*Q := by nlinarith
  have hlt : 7*D^2 < H := by nlinarith
  have hsqu : Y^2 ≤ (D*S.card)^2 := Nat.pow_le_pow_left hS' 2
  have hfinal := calc
    Y^2 ≤ D^2*S.card^2 := by simpa [mul_pow] using hsqu
    _ ≤ D^2*(7*Y*Q) := Nat.mul_le_mul_left _ ha
    _ = (7*D^2)*(Y*Q) := by ring
    _ < H*(Y*Q) := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hY0 hQ)
    _ = Y^2 := by dsimp [Y]; ring
  exact (lt_irrefl _ hfinal)

lemma large_fiber {α : Type*} {P : Finset α} {q D Y : ℕ} {f : α → ℕ}
    (hq : 0 < q) (hf : ∀ p ∈ P, f p < q) (hP : q*Y ≤ D*P.card) :
    ∃ r < q, Y ≤ D * (P.filter (fun p ↦ f p = r)).card := by
  obtain ⟨r, hr, hmax⟩ := (range q).exists_max_image (fun r ↦
    (P.filter (fun p ↦ f p = r)).card) (by simp [hq.ne'])
  have hc := card_le_bound_by_fiber (t := range q) (s := P) (f := f)
    (fun p hp ↦ mem_range.mpr (hf p hp)) hmax
  rw [card_range] at hc
  refine ⟨r, mem_range.mp hr, Nat.le_of_mul_le_mul_left ?_ hq⟩
  exact hP.trans (by simpa [mul_left_comm, mul_comm, mul_assoc] using Nat.mul_le_mul_left D hc)

lemma exists_small_two_level {z : ℤ} {L : ℕ} (h : ¬ (2 : ℤ)^L ∣ z) :
    ∃ u < L, ∃ c : ℤ, Odd c ∧ z = (2 : ℤ)^u * c := by
  induction L generalizing z with
  | zero => simp at h
  | succ L ih =>
    by_cases ho : Odd z
    · exact ⟨0, by omega, z, ho, by simp⟩
    · have hz' : z = 2*(z/2) := by rw [Int.odd_iff] at ho; omega
      have hd : ¬ (2 : ℤ)^L ∣ z/2 := by
        rintro ⟨d, hd⟩
        exact h ⟨d, by rw [hz', hd, pow_succ]; ring⟩
      obtain ⟨u, hu, c, hc, hc'⟩ := ih hd
      exact ⟨u+1, by omega, c, hc, by rw [hz', hc', pow_succ]; ring⟩

end MSE3720724

-- Chebyshev bounds give two disjoint supplies of primes.

namespace MSE3720724

open Finset
open scoped Nat.Prime

lemma pi_pow_two_eq (m : ℕ) (hm : 2 ≤ m) : π (2^m) = π' (2^m) := by
  have hp : ¬ Nat.Prime (2^m) := by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r+2 := ⟨m-2, by omega⟩
    rw [show r+2=(r+1)+1 by omega, pow_succ]
    exact Nat.not_prime_mul (ne_of_gt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega))) (by decide)
  change Nat.count Nat.Prime (2^m+1) = Nat.count Nat.Prime (2^m)
  rw [Nat.count_succ, if_neg hp, add_zero]

lemma two_linear_le_pow {m : ℕ} (hm : 3 ≤ m) : 2*(m+1) ≤ 2^m := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m=r+3 := ⟨m-3, by omega⟩
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show r+1+3=(r+3)+1 by omega, pow_succ]
    omega

lemma lower_pi_power (m : ℕ) (hm : 3 ≤ m) :
    2^m ≤ (2*m)*π' (2^m) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmpos : (0 : ℝ) < m := by positivity
  have rlog : Real.log ((2:ℝ)^m) = (m:ℝ)*Real.log 2 := by rw [Real.log_pow]
  have hlog_le : Real.log (((2:ℝ)^m)+1) ≤ (m+1:ℝ)*Real.log 2 := by
    rw [← Nat.cast_succ, ← Real.log_pow, pow_succ]
    apply Real.log_le_log (by positivity)
    have hh : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    linarith
  have h0 : 0 < Real.log (↑((2:ℕ)^m)) := by push_cast; rw [rlog]; positivity
  have h1 := (div_le_iff₀ h0).mp (Chebyshev.pi_ge ((2:ℕ)^m))
  rw [pi_pow_two_eq m (by omega)] at h1
  push_cast at h1
  rw [rlog] at h1
  have h2 : ((2:ℝ)^m) - (m+1) ≤ (↑(π' (2^m)) : ℝ)*m := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    nlinarith only [h1, hlog_le]
  have h3 : ((2:ℝ)^m) ≤ 2*((π' (2^m) : ℕ) : ℝ)*m := by
    have h4 : 2*((m:ℝ)+1) ≤ (2:ℝ)^m := by exact_mod_cast two_linear_le_pow hm
    linarith only [h4, h2]
  exact_mod_cast (show (2:ℝ)^m ≤ (2*(m:ℝ))*↑(π' (2^m)) by linarith only [h3])

lemma upper_pi_power (t : ℕ) (ht : 8 ≤ t) :
    (2*t)*π' (2^(2*t)) ≤ 5*2^(2*t) := by
  let x : ℝ := (2:ℝ)^(2*t)
  have htpos : (0:ℝ) < t := by positivity
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hx : 1 < x := by
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hsq : Real.sqrt x = (2:ℝ)^t := by
    rw [show x = ((2:ℝ)^t)^2 by dsimp [x]; rw [← pow_mul, mul_comm t 2]]
    exact Real.sqrt_sq (by positivity)
  have hfl : ⌊x⌋₊ = (2:ℕ)^(2*t) := by
    have hx' : x = ↑((2:ℕ)^(2*t)) := by push_cast; rfl
    rw [hx', Nat.floor_natCast]
  have h := Chebyshev.pi_le_log4_mul_div hx
  rw [hfl, pi_pow_two_eq _ (by omega), hsq, Real.log_pow,
    show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow] at h
  push_cast at h
  have h' : (↑(π' (2^(2*t))) : ℝ) ≤ (2*x)/(t:ℝ)+(2:ℝ)^t := by
    convert h using 1
    field_simp
  have h'' := (le_div_iff₀ htpos).mp
    (show (↑(π' (2^(2*t))) : ℝ) - (2:ℝ)^t ≤ (2*x)/(t:ℝ) by linarith only [h'])
  have ha : (2*(t:ℝ)) ≤ (2:ℝ)^t := by
    exact_mod_cast ((show 2*t ≤ 2*(t+1) by omega).trans (two_linear_le_pow (by omega)))
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ (2:ℝ)^t)
  have hpow : (2:ℝ)^t * (2:ℝ)^t = x := by
    dsimp [x]
    rw [← pow_add]
    congr 1
    omega
  have hfinal : (2*(t:ℝ))*↑(π' (2^(2*t))) ≤ 5*x := by
    linarith only [h'', hb, hpow]
  dsimp [x] at hfinal
  exact_mod_cast hfinal

noncomputable def evenPrimePool (X : ℕ) : Finset ℕ :=
  (range ((π' X - 1)/2)).image (fun i ↦ Nat.nth Nat.Prime (2*i+2))

noncomputable def oddPrimeWindow (x y : ℕ) : Finset ℕ :=
  (Ico ((π' x)/2) ((π' y)/2)).image (fun i ↦ Nat.nth Nat.Prime (2*i+1))

lemma nth_prime_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma card_evenPrimePool (X : ℕ) : (evenPrimePool X).card = (π' X - 1)/2 := by
  rw [evenPrimePool, card_image_of_injective, card_range]
  exact nth_prime_strict.injective.comp (by intro i j h; dsimp at h; omega)

lemma card_oddPrimeWindow (x y : ℕ) :
    (oddPrimeWindow x y).card = (π' y)/2-(π' x)/2 := by
  rw [oddPrimeWindow, card_image_of_injective, Nat.card_Ico]
  exact nth_prime_strict.injective.comp (by intro i j h; dsimp at h; omega)

lemma evenPrimePool_data {X p : ℕ} (hp : p ∈ evenPrimePool X) :
    p < X ∧ p.Prime ∧ Odd p := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have hlt : 2*i+2 < π' X := by have := mem_range.mp hi; omega
  have hpr := Nat.prime_nth_prime (2*i+2)
  exact ⟨Nat.nth_lt_of_lt_count hlt, hpr,
    hpr.odd_of_ne_two (by have := Nat.add_two_le_nth_prime (2*i+2); omega)⟩

lemma oddPrimeWindow_data {x y p : ℕ} (hp : p ∈ oddPrimeWindow x y) :
    x ≤ p ∧ p < y ∧ p.Prime ∧ Odd p := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have he := mem_Ico.mp hi
  have hlo : π' x ≤ 2*i+1 := by omega
  have hhi : 2*i+1 < π' y := by omega
  have hpr := Nat.prime_nth_prime (2*i+1)
  refine ⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hlo,
    Nat.nth_lt_of_lt_count hhi, hpr, hpr.odd_of_ne_two ?_⟩
  have := Nat.add_two_le_nth_prime (2*i+1)
  omega

lemma disjoint_prime_pools (X x y : ℕ) : Disjoint (evenPrimePool X) (oddPrimeWindow x y) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i, _, hi⟩ := mem_image.mp hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hq
  have := nth_prime_strict.injective (hi.trans hj.symm)
  omega

set_option maxRecDepth 10000 in
lemma ample_odd_windows (t : ℕ) (ht : 8 ≤ t) :
    2047 ≤ (oddPrimeWindow (2^(2*t)) (16*2^(2*t))).card := by
  let X : ℕ := 2^(2*t)
  let a : ℕ := π' X
  let b : ℕ := π' (16*X)
  have hx : X = 2^(2*t) := rfl
  have h16 : 16*X = 2^(2*t+4) := by rw [hx, pow_add]; norm_num; omega
  have hu : (2*t)*a ≤ 5*X := upper_pi_power t ht
  have hl : 8*X ≤ (2*t+4)*b := by
    have he : 16*X ≤ (2*(2*t+4))*b := by
      change 16*X ≤ (2*(2*t+4))*π' (16*X)
      rw [h16]
      exact lower_pi_power (2*t+4) (by omega)
    nlinarith only [he]
  have hc : 3*(2*t+4) ≤ 4*(2*t) := by omega
  have hba : 6*X ≤ (2*t)*b := by
    nlinarith only [hl, Nat.mul_le_mul_right b hc]
  have h := calc
    (2*t)*a + X ≤ 6*X := by omega
    _ ≤ (2*t)*b := hba
  have hand : (2*t)*4096 ≤ X := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, t=r+8 := ⟨t-8, by omega⟩
    rw [hx, hr]
    clear hr
    induction r with
    | zero => norm_num
    | succ r ih =>
      have hh : 2*(r+1+8) = 2*(r+8)+2 := by omega
      have hc : 2*(r+1+8) ≤ (2*(r+8))*4 := by omega
      calc
        _ ≤ ((2*(r+8))*4)*4096 := Nat.mul_le_mul_right _ hc
        _ = (2*(r+8)*4096)*4 := by ring
        _ ≤ 2^(2*(r+8))*4 := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [hh, pow_add]; rfl
  have hle : a+4096 ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    rw [mul_add]
    exact (Nat.add_le_add_left hand _).trans h
  rw [card_oddPrimeWindow]
  change 2047 ≤ b/2-a/2
  omega

end MSE3720724

-- Turn rectangles and repeated levels into switches.

namespace MSE3720724

open Finset

abbrev TaggedSwitch := Σ j : ℕ, Switch j

def switchUsed (s : TaggedSwitch) : Finset ℕ := s.2.used
def switchLeft (s : TaggedSwitch) : Finset ℕ := s.2.left

private lemma cast_used {i j : ℕ} (h : i = j) (w : Switch i) :
    (h ▸ w : Switch j).used = w.used := by
  subst j
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/mo-466152.lean (proof of this lemma)
lemma pow_two_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h

lemma psum_bound {s : Finset ℕ} {X : ℕ} (h : ∀ p ∈ s, p ≤ X) :
    psum s ≤ s.card*X := by
  calc
    _ ≤ ∑ _ ∈ s, X := sum_le_sum h
    _ = _ := by simp [mul_comm]

lemma rect_switch {P : Finset ℕ} {Q D t L : ℕ}
    (hQ : 0 < Q) (hD : 0 < D) (hH : 64 * D^2 ≤ 2^L)
    (hP : ∀ p ∈ P, p < (2^t)*(Q*2^L) ∧ p.Prime ∧ Odd p)
    (hc : (2^t)*(Q*2^L) ≤ D*P.card) :
    ∃ w : TaggedSwitch, 2*t ≤ w.1 ∧ w.1 < 2*(t+L) ∧
      switchUsed w ⊆ P ∧ (switchUsed w).card ≤ 4 := by
  let q : ℕ := 2^t
  let Y : ℕ := Q*2^L
  have hq : 0 < q := by positivity
  obtain ⟨r, hr, hr'⟩ := large_fiber (q := q) (Y := Y) (f := fun p ↦ p%q)
    hq (fun p _ ↦ Nat.mod_lt p hq) hc
  let T := P.filter (fun p ↦ p % q = r)
  let S := T.image (fun p ↦ p / q)
  have hS : S ⊆ range Y := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    have ha' := (hP a (mem_filter.mp ha).1).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by simpa [q, Y, mul_comm] using ha'))
  have hSc : Y ≤ D*S.card := by
    rw [show S.card = T.card from card_image_of_injOn (fun _ a _ b e ↦
      eq_of_div_and_mod e ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm))]
    exact hr'
  obtain ⟨i, hi, j, hj, k, hk, l, hl, he, hij, hik, hil, hjk⟩ :=
    four_points hQ hD hH hS hSc
  have hkl : k ≠ l := by
    intro h
    apply hij
    obtain rfl : i = j := by omega
    rfl
  have hjl : j ≠ l := by
    intro h
    apply hik
    obtain rfl : i = k := by omega
    rfl
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  obtain ⟨c, hc', rfl⟩ := mem_image.mp hk
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hl
  have decomp (p : ℕ) (hp : p ∈ T) : p = r+q*(p/q) := by
    rw [← (mem_filter.mp hp).2, Nat.mod_add_div]
  have hsum : a + d = b + c := by
    conv_lhs => rw [decomp a ha, decomp d hd]
    conv_rhs => rw [decomp b hb, decomp c hc']
    linarith [congrArg (fun x : ℕ ↦ q*x) he]
  have hdif (p u : ℕ) (hp : p ∈ T) (hu : u ∈ T) :
      (u : ℤ) - p = (2:ℤ)^t*((u/q:ℕ):ℤ) - (2:ℤ)^t*((p/q:ℕ):ℤ) := by
    have heq : (u:ℤ)-(p:ℤ) = (q:ℤ)*(((u/q:ℕ):ℤ)-((p/q:ℕ):ℤ)) := by
      have hpu : u + q*(p/q) = p + q*(u/q) := by
        conv_lhs => rw [decomp u hu]
        conv_rhs => rw [decomp p hp]
        ring
      have hpu' : (u:ℤ)+(q:ℤ)*((p/q:ℕ):ℤ) = (p:ℤ)+(q:ℤ)*((u/q:ℕ):ℤ) := by
        exact_mod_cast hpu
      linarith
    rw [heq]
    have hqc : (q : ℤ) = (2:ℤ)^t := by dsimp [q]
    rw [hqc]
    ring
  have bound_level {f g : ℕ} (h : f % 2^L ≠ g % 2^L) :
      ¬ (2:ℤ)^L ∣ (g:ℤ)-(f:ℤ) := by
    intro hdiv
    exact h (Nat.modEq_iff_dvd.mpr (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiv))
  obtain ⟨u, hu, x, hx, hxu⟩ := exists_small_two_level (bound_level hij)
  obtain ⟨v, hv, y, hy, hyv⟩ := exists_small_two_level (bound_level hik)
  have hval : ∃ z : ℤ, Odd z ∧ ((b:ℤ)-a)*((c:ℤ)-a) = (2:ℤ)^(2*t+u+v)*z := by
    refine ⟨x*y, hx.mul hy, ?_⟩
    rw [hdif a b ha hb, hdif a c ha hc']
    rw [← mul_sub, ← mul_sub, hxu, hyv, show 2*t=t+t by omega, pow_add, pow_add, pow_add]
    ring
  have hab : a ≠ b := fun h ↦ hij (by rw [h])
  have hac : a ≠ c := fun h ↦ hik (by rw [h])
  have had : a ≠ d := fun h ↦ hil (by rw [h])
  have hbc : b ≠ c := fun h ↦ hjk (by rw [h])
  have hbd : b ≠ d := fun h ↦ hjl (by rw [h])
  have hcd : c ≠ d := fun h ↦ hkl (by rw [h])
  obtain ⟨w, hw⟩ := Switch.of_rectangle hsum hab hac had hbc hbd hcd
    (hP a (mem_filter.mp ha).1).2 (hP b (mem_filter.mp hb).1).2
    (hP c (mem_filter.mp hc').1).2 (hP d (mem_filter.mp hd).1).2 hval
  refine ⟨⟨2*t+u+v, w⟩, ?_, ?_, ?_, ?_⟩
  · change 2*t ≤ 2*t+u+v
    omega
  · change 2*t+u+v < 2*(t+L)
    omega
  · change w.used ⊆ P
    rw [hw]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact (mem_filter.mp (by assumption : p ∈ T)).1
  · change w.used.card ≤ 4
    rw [hw]
    have h1 := card_insert_le a ({b,c,d} : Finset ℕ)
    have h2 := card_insert_le b ({c,d} : Finset ℕ)
    have h3 := card_insert_le c ({d} : Finset ℕ)
    simp only [card_singleton] at h3
    omega

lemma pick_many_switches {J : TaggedSwitch → Prop} {m : ℕ}
    (h : ∀ F : Finset ℕ, F.card ≤ 4*m →
      ∃ w : TaggedSwitch, J w ∧ (switchUsed w).card ≤ 4 ∧ Disjoint F (switchUsed w)) :
    ∃ S : Finset TaggedSwitch, S.card = m ∧
      (∀ w ∈ S, J w ∧ (switchUsed w).card ≤ 4) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (switchUsed u) (switchUsed v)) := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨S, hSc, hSj, hSd⟩ := ih (fun F hF ↦ h F (by omega))
    let F := S.biUnion switchUsed
    have hF : F.card ≤ 4*m := by
      calc
        F.card ≤ ∑ u ∈ S, (switchUsed u).card := card_biUnion_le
        _ ≤ ∑ _ ∈ S, 4 := sum_le_sum fun u hu ↦ (hSj u hu).2
        _ = _ := by simp [hSc, mul_comm]
    obtain ⟨w, hw, hWc, hWd⟩ := h F (by omega)
    have hsub (u : TaggedSwitch) (hu : u ∈ S) : switchUsed u ⊆ F := fun p hp ↦
      mem_biUnion.mpr ⟨u, hu, hp⟩
    have hn : w ∉ S := by
      intro hws
      have hh := hWd.mono_left (hsub w hws)
      have hnon := w.2.used_nonempty
      exact hnon.ne_empty (disjoint_self.mp hh)
    refine ⟨insert w S, by simp [hn, hSc], ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hw,hWc⟩
      · exact hSj u hu
    · intro u hu v hv hne
      rcases mem_insert.mp hu with hu' | hu'
      · subst u
        rcases mem_insert.mp hv with hv' | hv'
        · exact (hne hv'.symm).elim
        · exact (hWd.mono_left (hsub v hv')).symm
      · rcases mem_insert.mp hv with hv' | hv'
        · subst v
          exact hWd.mono_left (hsub u hu')
        · exact hSd u hu' v hv' hne

lemma Switch.promote_many {ι : Type*} {v : ℕ} (hv : 2 ≤ v) (d : ℕ)
    (I : Finset ι) (f : ι → Switch v)
    (hI : 2^d ≤ I.card) (hC : ∀ i ∈ I, (f i).used.card ≤ 4)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i).used (f j).used) :
    ∃ w : Switch (v+d), w.used ⊆ I.biUnion (fun i ↦ (f i).used) ∧
      w.used.card ≤ 4*2^d := by
  classical
  induction d generalizing I with
  | zero =>
    have hpos : 0 < I.card := by simpa using hI
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    exact ⟨f i, fun _ hp ↦ mem_biUnion.mpr ⟨i,hi,hp⟩, by simpa using hC i hi⟩
  | succ d ih =>
    have hle : 2^d ≤ I.card := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)).trans hI
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hle
    let B := I \ A
    have hB : B ⊆ I := sdiff_subset
    have hBcard : 2^d ≤ B.card := by
      rw [show B.card = I.card - A.card from card_sdiff_of_subset hA, hAc]
      rw [pow_succ] at hI
      omega
    obtain ⟨a, ha, haC⟩ := ih A (by rw [hAc])
      (fun i hi ↦ hC i (hA hi)) (fun i hi j hj h ↦ hD i (hA hi) j (hA hj) h)
    obtain ⟨b, hb, hbC⟩ := ih B hBcard
      (fun i hi ↦ hC i (hB hi)) (fun i hi j hj h ↦ hD i (hB hi) j (hB hj) h)
    have hab : Disjoint a.used b.used := by
      rw [disjoint_left]
      intro p hpa hpb
      obtain ⟨i, hi, hip⟩ := mem_biUnion.mp (ha hpa)
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp (hb hpb)
      have hne : i ≠ j := fun e ↦ (mem_sdiff.mp hj).2 (e ▸ hi)
      exact disjoint_left.mp (hD i (hA hi) j (hB hj) hne) hip hjp
    obtain ⟨w, hw⟩ := promote_pair (show 2 ≤ v+d by omega) a b hab
    refine ⟨w, ?_, ?_⟩
    · rw [hw]
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨i, hi, hip⟩ := mem_biUnion.mp (ha hp)
        exact mem_biUnion.mpr ⟨i, hA hi, hip⟩
      · obtain ⟨i, hi, hip⟩ := mem_biUnion.mp (hb hp)
        exact mem_biUnion.mpr ⟨i, hB hi, hip⟩
    · rw [hw, pow_succ]
      have hc := card_union_le a.used b.used
      omega

lemma common_level_switch {S : Finset TaggedSwitch} {lo j : ℕ} (hlo : 2 ≤ lo)
    (hSj : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ j)
    (hSc : (j-lo+1)*2^(j-lo) ≤ S.card)
    (hSu : ∀ w ∈ S, (switchUsed w).card ≤ 4)
    (hSd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (switchUsed u) (switchUsed v)) :
    ∃ w : Switch j, w.used ⊆ S.biUnion switchUsed ∧ w.used.card ≤ 4*2^(j-lo) := by
  classical
  let R := Icc lo j
  have hnon : R.Nonempty := by
    have hs : 0 < S.card := lt_of_lt_of_le (by positivity) hSc
    obtain ⟨w, hw⟩ := card_pos.mp hs
    exact ⟨w.1, mem_Icc.mpr (hSj w hw)⟩
  have hl : lo ≤ j := by
    obtain ⟨_, ha⟩ := hnon
    exact (mem_Icc.mp ha).1.trans (mem_Icc.mp ha).2
  obtain ⟨v, hv, hv'⟩ := R.exists_max_image (fun v ↦ (S.filter fun w ↦ w.1 = v).card) hnon
  let T := S.filter (fun w ↦ w.1 = v)
  have he := card_le_bound_by_fiber (s := S) (f := Sigma.fst) (t := R)
    (fun w hw ↦ mem_Icc.mpr (hSj w hw)) hv'
  have hc : R.card = j-lo+1 := by simp [R, Nat.card_Icc]; omega
  have ht : 2^(j-v) ≤ T.card := by
    have hm := hSc.trans he
    rw [hc] at hm
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by have := (mem_Icc.mp hv).1; omega)).trans
      (Nat.le_of_mul_le_mul_left hm (by omega))
  let f (x : T) : Switch v := (mem_filter.mp x.2).2 ▸ x.1.2
  have hf (x : T) : (f x).used = switchUsed x.1 :=
    cast_used (mem_filter.mp x.2).2 x.1.2
  have hv1 := (mem_Icc.mp hv).1
  have hv2 := (mem_Icc.mp hv).2
  obtain ⟨w, hw, hwc⟩ := Switch.promote_many (show 2 ≤ v by omega) (j-v)
    (Finset.univ : Finset T) f (by simpa using ht)
    (fun i _ ↦ by rw [hf]; exact hSu i.1 (mem_filter.mp i.2).1)
    (fun i _ j _ hij ↦ by
      rw [hf, hf]
      exact hSd _ (mem_filter.mp i.2).1 _ (mem_filter.mp j.2).1
        (fun h ↦ hij (Subtype.ext h)))
  have hre : v + (j-v) = j := by omega
  refine ⟨hre ▸ w, ?_, ?_⟩
  · rw [cast_used]
    intro p hp
    obtain ⟨i, _, hip⟩ := mem_biUnion.mp (hw hp)
    exact mem_biUnion.mpr ⟨i.1, (mem_filter.mp i.2).1, hf i ▸ hip⟩
  · rw [cast_used]
    exact hwc.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀
      (by decide : 1 ≤ (2:ℕ)) (by omega)))

lemma density_two_power (n : ℕ) (hn : 8 ≤ n) : 8*(5*n+100) ≤ (2:ℕ)^(n/2+7) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 10
    · interval_cases n <;> decide
    · have hh := ih (n-2) (by omega) (by omega)
      rw [show n/2+7=(n-2)/2+7+1 by omega, pow_succ]
      omega

lemma stage_index_bound (n j : ℕ) (hn : 8 ≤ n) (hj : j < 8*n+8) :
    j+1 ≤ (2:ℕ)^(n+8) := by
  have hx := Nat.mul_le_mul_left 4 (two_linear_le_pow (m:=n) (by omega))
  have hh : 4*2^n = (2:ℕ)^(n+2) := by rw [pow_add]; norm_num; omega
  rw [hh] at hx
  exact (show j+1 ≤ 4*(2*(n+1)) by omega).trans (hx.trans (pow_two_mono (by omega)))

end MSE3720724

-- Quantitative supply and size bounds for each large level.

namespace MSE3720724

open Finset

private lemma four_mul_pow_two (a : ℕ) : 4*(2:ℕ)^a = 2^(a+2) := by
  calc
    4*(2:ℕ)^a = 2^a*4 := Nat.mul_comm 4 _
    _ = _ := (pow_add (2:ℕ) a 2).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma high_switch_exists (j : ℕ) (hj : 64 ≤ j) (F : Finset ℕ)
    (hF : F.card ≤ 2^(3*(j/8)+60)) :
    ∃ w : Switch j, w.used ⊆ evenPrimePool (2^(5*(j/8)+100)) ∧
      Disjoint F w.used ∧ w.used.card ≤ 2^(2*(j/8)+49) ∧
      psum w.left ≤ 2^(7*(j/8)+149) := by
  classical
  let n := j/8
  let t := 3*n-20
  let L := n+20
  let Q : ℕ := 2^(n+100)
  let D : ℕ := 2^(n/2+7)
  let X : ℕ := 2^(5*n+100)
  let R : ℕ := 2^(3*n+55)
  let P := evenPrimePool X
  have hn : 8 ≤ n := by dsimp [n]; omega
  have hjl : 8*n ≤ j := by dsimp [n]; omega
  have hju : j < 8*n+8 := by dsimp [n]; omega
  have htl : t+L=4*n := by dsimp [t,L]; omega
  have ht0 : 2 ≤ 2*t := by dsimp [t]; omega
  have hX : 2^t*(Q*2^L) = X := by
    change (2:ℕ)^t*(2^(n+100)*2^L) = 2^(5*n+100)
    rw [← pow_add, ← pow_add, show t+(n+100+L)=5*n+100 by omega]
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hH : 64*D^2 ≤ 2^L := by
    dsimp [D,L]
    rw [← pow_mul, show (64:ℕ)=2^6 by decide, ← pow_add]
    apply pow_two_mono
    omega
  have hE : (j-2*t+1)*2^(j-2*t) ≤ R := by
    have hc : j-2*t ≤ 2*n+47 := by dsimp [t]; omega
    have hf : j-2*t+1 ≤ 2^(n+8) := (show j-2*t+1 ≤ j+1 by omega).trans
      (stage_index_bound n j hn hju)
    calc
      _ ≤ 2^(n+8)*2^(2*n+47) := Nat.mul_le_mul hf (pow_two_mono hc)
      _ = R := by
        change (2:ℕ)^(n+8)*2^(2*n+47) = 2^(3*n+55)
        rw [← pow_add, show n+8+(2*n+47)=3*n+55 by omega]
  have hpCount : 2*X ≤ D*(P.card+1) := by
    let M := 5*n+100
    have hlo : X ≤ (2*M)*Nat.primeCounting' X := lower_pi_power M (by dsimp [M]; omega)
    have hcount : Nat.primeCounting' X ≤ 2*(P.card+1) := by
      dsimp [P]
      rw [card_evenPrimePool]
      omega
    have hd : 8*M ≤ D := density_two_power n hn
    calc
      2*X ≤ 2*((2*M)*Nat.primeCounting' X) := Nat.mul_le_mul_left 2 hlo
      _ ≤ 2*((2*M)*(2*(P.card+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
      _ = (8*M)*(P.card+1) := by ring
      _ ≤ D*(P.card+1) := Nat.mul_le_mul_right _ hd
  have hSupply (G : Finset ℕ) (hG : G.card ≤ 4*R) :
      X ≤ D*(P \ (F∪G)).card := by
    have hu := card_union_le F G
    have hf : F.card ≤ 2^(3*n+60) := hF
    have hg : 4*R ≤ 2^(3*n+60) := by
      have he : 4*R = (2:ℕ)^(3*n+57) := four_mul_pow_two (3*n+55)
      exact he.le.trans (pow_two_mono (a := 3*n+57) (b := 3*n+60) (by omega))
    have ht : (F∪G).card+1 ≤ 2^(3*n+62) := by
      have hp : 2^(3*n+62) = (2:ℕ)^(3*n+60)*4 := pow_add (2:ℕ) (3*n+60) 2
      rw [hp]
      have hpos : 0 < (2:ℕ)^(3*n+60) := by positivity
      omega
    have hsmall : D*((F∪G).card+1) ≤ X := by
      have hd : D ≤ 2^(n+7) := pow_two_mono (by omega)
      calc
        _ ≤ 2^(n+7)*2^(3*n+62) := Nat.mul_le_mul hd ht
        _ ≤ X := by
          rw [← pow_add]
          apply pow_two_mono
          omega
    have hP : P.card ≤ (P \ (F∪G)).card+(F∪G).card := by
      refine (card_le_card (show P ⊆ (P \ (F∪G)) ∪ (F∪G) by
        intro p hp
        by_cases hh : p ∈ F ∪ G
        · exact mem_union_right _ hh
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hh⟩))).trans (card_union_le _ _)
    have hmul := hpCount.trans (Nat.mul_le_mul_left D (Nat.add_le_add_right hP 1))
    have he : D*((P \ (F∪G)).card+(F∪G).card+1) =
        D*(P \ (F∪G)).card + D*((F∪G).card+1) := by ring
    rw [he] at hmul
    omega
  let J : TaggedSwitch → Prop := fun w ↦ 2*t ≤ w.1 ∧ w.1 ≤ j ∧
    switchUsed w ⊆ P \ F
  have hPick (G : Finset ℕ) (hG : G.card ≤ 4*R) :
      ∃ w : TaggedSwitch, J w ∧ (switchUsed w).card ≤ 4 ∧ Disjoint G (switchUsed w) := by
    have hpool : ∀ p ∈ P \ (F∪G), p < 2^t*(Q*2^L) ∧ p.Prime ∧ Odd p := by
      rw [hX]
      exact fun p hp ↦ evenPrimePool_data (mem_sdiff.mp hp).1
    obtain ⟨w, hw, hv, hsub, hcard⟩ := rect_switch hQ hD hH hpool (by rw [hX]; exact hSupply G hG)
    have hs : switchUsed w ⊆ P \ F := by
      intro p hp
      have hp' := mem_sdiff.mp (hsub hp)
      exact mem_sdiff.mpr ⟨hp'.1, fun h ↦ hp'.2 (mem_union_left _ h)⟩
    refine ⟨w, ⟨hw, by omega, hs⟩, hcard, ?_⟩
    exact disjoint_left.mpr (fun p hp hwp ↦ (mem_sdiff.mp (hsub hwp)).2 (mem_union_right _ hp))
  obtain ⟨S, hS, hSj, hSd⟩ := pick_many_switches hPick
  obtain ⟨w, hw, hwc⟩ := common_level_switch ht0 (fun w hw ↦ (hSj w hw).1.1 |> fun h ↦
    ⟨h,(hSj w hw).1.2.1⟩) (by rw [hS]; exact hE) (fun w hw ↦ (hSj w hw).2) hSd
  have hsub : w.used ⊆ P \ F := by
    intro p hp
    obtain ⟨u, hu, hup⟩ := mem_biUnion.mp (hw hp)
    exact (hSj u hu).1.2.2 hup
  have hcard : w.used.card ≤ 2^(2*n+49) := by
    refine hwc.trans ?_
    rw [show (4:ℕ)=2^2 by decide, ← pow_add]
    exact pow_two_mono (by dsimp [t]; omega)
  refine ⟨w, hsub.trans sdiff_subset, disjoint_left.mpr ?_, hcard, ?_⟩
  · exact fun p hp hw ↦ (mem_sdiff.mp (hsub hw)).2 hp
  · have hsum := psum_bound (s := w.left) (X := X)
      (fun p hp ↦ (evenPrimePool_data (mem_sdiff.mp (hsub (w.left_subset hp))).1).1.le)
    have hc := (card_le_card w.left_subset).trans hcard
    calc
      _ ≤ w.left.card*X := hsum
      _ ≤ 2^(2*n+49)*X := Nat.mul_le_mul_right _ hc
      _ = _ := by
        change (2:ℕ)^(2*n+49)*2^(5*n+100) = 2^(7*n+149)
        rw [← pow_add, show 2*n+49+(5*n+100)=7*n+149 by omega]

end MSE3720724

-- Finite starting data, with primality checked by Lucas certificates.

namespace MSE3720724


-- Sources of the individual prime checks used in the certificates below.
-- Prime 10111
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 10369
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 10607
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 10739
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 10937
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 11003
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 12373
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos141.erdos_141.R1.H1.lean (proof of this lemma)
-- Prime 12697
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 12983
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 13451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 13577
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 14009
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 14621
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 15497
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 15889
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/OeisA38771.conjecture2.R1.H1.R1.H2.lean (proof of this lemma)
-- Prime 16607
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 18773
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean (proof of this lemma)
-- Prime 18919
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a333820.R1.H1.lean (proof of this lemma)
-- Prime 25117
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/OeisA218656.conjecture_3.R1.H1.lean (proof of this lemma)
-- Prime 26861
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/OeisA218656.conjecture_3.R1.H1.lean (proof of this lemma)
-- Prime 27883
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean (proof of this lemma)
-- Prime 43691
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3.R2.H1.lean (proof of this lemma)
-- Prime 65777
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.lean (proof of this lemma)
-- Prime 2796203
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3.R2.H1.lean (proof of this lemma)
private abbrev factPair (p : ℕ) (k : ℕ := 1) (h : p.Prime := by norm_num) : Nat.Primes × ℕ := (⟨p,h⟩,k)

private theorem cert {n : ℕ} (a : ZMod n) (L : List (Nat.Primes × ℕ))
    (hf : (L.map fun x => x.1.val ^ x.2).prod = n-1 := by decide)
    (ha : a ^ (n-1) = 1 := by reduce_mod_char)
    (ht : ∀ x ∈ L, a ^ ((n-1)/x.1.val) ≠ 1 := by
      simp [List.forall_mem_cons, factPair]
      repeat' apply And.intro
      all_goals reduce_mod_char <;> decide) : n.Prime := by
  refine lucas_primality n a ha fun q hq hd => ?_
  rw [← hf] at hd
  clear hf
  induction L with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · have he := (x.1.property.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)
      rw [← he]
      exact ht x (by simp)
    · exact ih (fun y hy => ht y (by simp [hy])) h

def seedData : List (ℕ × ℕ) := [
  (101, 103),
  (109, 113),
  (131, 139),
  (151, 167),
  (149, 181),
  (127, 191),
  (179, 307),
  (163, 419),
  (107, 619),
  (157, 1181),
  (173, 2221),
  (193, 4289),
  (137, 8329),
  (223, 16607),
  (269, 33037),
  (241, 65777),
  (239, 131311),
  (367, 262511),
  (233, 524521),
  (271, 1048847),
  (197, 2097349),
  (199, 4194503)]

def lowData : List (ℕ × ℕ × ℕ × ℕ) := [
  (443, 449, 461, 467),
  (311, 317, 347, 353),
  (761, 773, 797, 809),
  (337, 349, 409, 421),
  (787, 811, 859, 883),
  (433, 457, 577, 601),
  (499, 547, 643, 691),
  (593, 641, 881, 929),
  (733, 829, 1021, 1117),
  (521, 617, 1097, 1193),
  (661, 853, 1237, 1429),
  (379, 571, 1531, 1723),
  (607, 991, 1759, 2143),
  (373, 757, 2677, 3061),
  (599, 1367, 2903, 3671),
  (263, 1031, 4871, 5639),
  (1373, 2909, 5981, 7517),
  (251, 1787, 9467, 11003),
  (1721, 4793, 10937, 14009),
  (487, 3559, 18919, 21991),
  (2287, 8431, 20719, 26863),
  (683, 6827, 37547, 43691),
  (1289, 13577, 38153, 50441),
  (1163, 13451, 74891, 87179),
  (3533, 28109, 77261, 101837),
  (541, 25117, 147997, 172573),
  (1361, 50513, 148817, 197969),
  (1669, 50821, 296581, 345733),
  (1597, 99901, 296509, 394813),
  (503, 98807, 590327, 688631),
  (2659, 199267, 592483, 789091),
  (1013, 197621, 1180661, 1377269),
  (523, 393739, 1180171, 1573387),
  (631, 393847, 2359927, 2753143),
  (4201, 790633, 2363497, 3149929),
  (1447, 787879, 4720039, 5506471),
  (1297, 1574161, 4719889, 6292753),
  (1699, 1574563, 9438883, 11011747),
  (2789, 3148517, 9439973, 12585701),
  (1861, 3147589, 18876229, 22021957),
  (9103, 6300559, 18883471, 25174927),
  (3631, 6295087, 37752367, 44043823),
  (5801, 12588713, 37754537, 50337449),
  (3917, 12586829, 75501389, 88084301),
  (9587, 25175411, 75507059, 100672883),
  (1789, 25167613, 150996733, 176162557),
  (4129, 50335777, 150999073, 201330721),
  (3761, 50335409, 301993649, 352325297),
  (7433, 100670729, 301997321, 402660617),
  (5471, 100668767, 603985247, 704648543),
  (9811, 201336403, 603989587, 805316179),
  (4649, 201331241, 1207964201, 1409290793),
  (9157, 402662341, 1207968709, 1610621893),
  (2039, 402655223, 2415921143, 2818574327),
  (5039, 805311407, 2415924143, 3221230511),
  (2161, 805308529, 4831840369, 5637146737),
  (6863, 1610619599, 4831845071, 6442457807),
  (3217, 1610615953, 9663679633, 11274292369),
  (6131, 3221231603, 9663682547, 12884908019),
  (2689, 3221228161, 19327355521, 22548580993),
  (4027, 6442454971, 19327356859, 25769807803),
  (479, 6442451423, 38654706143, 45097157087)]

set_option maxHeartbeats 6000000 in
theorem seedAllPrime : ∀ a ∈ seedData, a.1.Prime ∧ a.2.Prime := by
  intro a ha
  simp only [seedData, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 19 2, factPair 23]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 3, factPair 2753]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 4, factPair 4111]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2, factPair 3 2, factPair 5, factPair 1459]⟩
  · exact ⟨by norm_num,
      cert 7 [factPair 2, factPair 5, factPair 26251 1 (cert 2 [factPair 2, factPair 3, factPair 5 4, factPair 7])]⟩
  · exact ⟨by norm_num,
      cert 22 [factPair 2 3, factPair 3 2, factPair 5, factPair 31, factPair 47]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 23, factPair 151 2]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 3, factPair 11, factPair 15889 1 (cert 21 [factPair 2 4, factPair 3, factPair 331])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 13, factPair 29, factPair 5563]⟩

set_option maxHeartbeats 6000000 in
theorem lowAllPrime : ∀ a ∈ lowData, a.1.Prime ∧ a.2.1.Prime ∧ a.2.2.1.Prime ∧ a.2.2.2.Prime := by
  intro a ha
  simp only [lowData, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨by norm_num, by norm_num, by norm_num,
      cert 2 [factPair 2, factPair 5501]⟩
  · exact ⟨by norm_num, by norm_num,
      cert 3 [factPair 2 3, factPair 1367],
      cert 3 [factPair 2 3, factPair 17, factPair 103]⟩
  · exact ⟨by norm_num, by norm_num,
      cert 3 [factPair 2, factPair 3 2, factPair 1051],
      cert 3 [factPair 2, factPair 3, factPair 5, factPair 733]⟩
  · exact ⟨by norm_num, by norm_num,
      cert 3 [factPair 2, factPair 3 2, factPair 1151],
      cert 5 [factPair 2, factPair 3, factPair 11 2, factPair 37]⟩
  · exact ⟨by norm_num, by norm_num,
      cert 2 [factPair 2, factPair 18773 1 (cert 2 [factPair 2 2, factPair 13, factPair 19 2])],
      cert 6 [factPair 2, factPair 5, factPair 17, factPair 257]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 3, factPair 1697],
      cert 3 [factPair 2 3, factPair 19, factPair 251],
      cert 6 [factPair 2 3, factPair 5, factPair 13, factPair 97]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2, factPair 5 2, factPair 269],
      cert 2 [factPair 2, factPair 5, factPair 7489],
      cert 2 [factPair 2, factPair 7, factPair 13, factPair 479]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 7027],
      cert 2 [factPair 2 2, factPair 5, factPair 3863],
      cert 5 [factPair 2 2, factPair 7, factPair 3637]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2 2, factPair 3, factPair 7, factPair 13, factPair 23],
      cert 2 [factPair 2 2, factPair 3 2, factPair 4111],
      cert 5 [factPair 2 2, factPair 3, factPair 73, factPair 197]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 4, factPair 7, factPair 11, factPair 41],
      cert 3 [factPair 2 4, factPair 71, factPair 131],
      cert 3 [factPair 2 4, factPair 12373 1 (cert 2 [factPair 2 2, factPair 3, factPair 1031])]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 3, factPair 5, factPair 7, factPair 11 2],
      cert 2 [factPair 2 2, factPair 3, factPair 5, factPair 4943],
      cert 2 [factPair 2 2, factPair 3, factPair 47, factPair 613]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 3 3, factPair 5 2, factPair 37],
      cert 6 [factPair 2 2, factPair 3, factPair 24709 1 (cert 2 [factPair 2 2, factPair 3, factPair 29, factPair 71])],
      cert 2 [factPair 2 2, factPair 3 2, factPair 11, factPair 997]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 127, factPair 389],
      cert 5 [factPair 2, factPair 11, factPair 26833 1 (cert 5 [factPair 2 4, factPair 3, factPair 13, factPair 43])],
      cert 13 [factPair 2, factPair 5, factPair 68863 1 (cert 3 [factPair 2, factPair 3, factPair 23, factPair 499])]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2, factPair 3, factPair 33211 1 (cert 2 [factPair 2, factPair 3 4, factPair 5, factPair 41])],
      cert 5 [factPair 2, factPair 3, factPair 11, factPair 47, factPair 191],
      cert 18 [factPair 2, factPair 3, factPair 5, factPair 29, factPair 907]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 5, factPair 41, factPair 241],
      cert 2 [factPair 2 2, factPair 5, factPair 13, factPair 19, factPair 239],
      cert 2 [factPair 2 2, factPair 29, factPair 31, factPair 383]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2, factPair 3, factPair 137, factPair 479],
      cert 3 [factPair 2, factPair 3 4, factPair 5, factPair 31, factPair 47],
      cert 3 [factPair 2, factPair 3, factPair 262231 1 (cert 12 [factPair 2, factPair 3, factPair 5, factPair 8741])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 3, factPair 41, factPair 1601],
      cert 5 [factPair 2, factPair 3 2, factPair 43, factPair 3049],
      cert 3 [factPair 2, factPair 3, factPair 7, factPair 65551 1 (cert 6 [factPair 2, factPair 3, factPair 5 2, factPair 19, factPair 23])]⟩
  · exact ⟨by norm_num,
      cert 10 [factPair 2 3, factPair 3 2, factPair 79, factPair 139],
      cert 5 [factPair 2 3, factPair 3, factPair 98479 1 (cert 3 [factPair 2, factPair 3 2, factPair 5471])],
      cert 11 [factPair 2 3, factPair 3 4, factPair 4861]⟩
  · exact ⟨by norm_num,
      cert 6 [factPair 2, factPair 3 2, factPair 7, factPair 13 2, factPair 37],
      cert 3 [factPair 2, factPair 3, factPair 786673 1 (cert 5 [factPair 2 4, factPair 3 4, factPair 607])],
      cert 19 [factPair 2, factPair 3 2, factPair 5, factPair 17, factPair 59, factPair 61]⟩
  · exact ⟨by norm_num,
      cert 11 [factPair 2 4, factPair 3, factPair 5, factPair 7, factPair 937],
      cert 7 [factPair 2 4, factPair 3 2, factPair 73, factPair 449],
      cert 7 [factPair 2 4, factPair 3, factPair 31, factPair 4229]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2, factPair 3, factPair 11, factPair 23857 1 (cert 5 [factPair 2 4, factPair 3, factPair 7, factPair 71])],
      cert 2 [factPair 2, factPair 3, factPair 71, factPair 22157 1 (cert 2 [factPair 2 2, factPair 29, factPair 191])],
      cert 2 [factPair 2, factPair 3, factPair 1835291 1 (cert 2 [factPair 2, factPair 5, factPair 223, factPair 823])]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 7, factPair 23, factPair 4889],
      cert 2 [factPair 2 2, factPair 2359993 1 (cert 5 [factPair 2 3, factPair 3, factPair 107, factPair 919])],
      cert 2 [factPair 2 2, factPair 5 2, factPair 127, factPair 991]⟩
  · exact ⟨by norm_num,
      cert 6 [factPair 2 2, factPair 3 2, factPair 87433 1 (cert 5 [factPair 2 3, factPair 3, factPair 3643])],
      cert 2 [factPair 2 2, factPair 3, factPair 7, factPair 224717 1 (cert 2 [factPair 2 2, factPair 56179 1 (cert 3 [factPair 2, factPair 3 2, factPair 3121])])],
      cert 6 [factPair 2 2, factPair 3 4, factPair 11, factPair 37, factPair 167]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2, factPair 3 3, factPair 11, factPair 10607 1 (cert 5 [factPair 2, factPair 5303])],
      cert 3 [factPair 2, factPair 3, factPair 5, factPair 629449 1 (cert 11 [factPair 2 3, factPair 3, factPair 26227 1 (cert 3 [factPair 2, factPair 3 2, factPair 31, factPair 47])])],
      cert 6 [factPair 2, factPair 3 2, factPair 7 2, factPair 17, factPair 23, factPair 73]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 3 2, factPair 7, factPair 47, factPair 1063],
      cert 5 [factPair 2, factPair 3, factPair 43, factPair 131, factPair 1117],
      cert 3 [factPair 2, factPair 3 2, factPair 2446879 1 (cert 6 [factPair 2, factPair 3, factPair 7, factPair 17, factPair 23, factPair 149])]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 3, factPair 59, factPair 149, factPair 179],
      cert 3 [factPair 2 3, factPair 47, factPair 100411 1 (cert 2 [factPair 2, factPair 3, factPair 5, factPair 3347])],
      cert 3 [factPair 2 3, factPair 7, factPair 199, factPair 4517]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2 2, factPair 3146707 1 (cert 2 [factPair 2, factPair 3 2, factPair 59, factPair 2963])],
      cert 2 [factPair 2 2, factPair 18875347 1 (cert 2 [factPair 2, factPair 3, factPair 7, factPair 29, factPair 15497 1 (cert 3 [factPair 2 3, factPair 13, factPair 149])])],
      cert 2 [factPair 2 2, factPair 5 2, factPair 139, factPair 6337]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2, factPair 5, factPair 13, factPair 31, factPair 6247],
      cert 2 [factPair 2, factPair 11, factPair 331, factPair 10369 1 (cert 13 [factPair 2 7, factPair 3 4])],
      cert 2 [factPair 2, factPair 50336441 1 (cert 3 [factPair 2 3, factPair 5, factPair 7, factPair 11, factPair 59, factPair 277])]⟩
  · exact ⟨by norm_num,
      cert 6 [factPair 2 2, factPair 3, factPair 23, factPair 67, factPair 1361],
      cert 2 [factPair 2 2, factPair 3, factPair 12583061 1 (cert 3 [factPair 2 2, factPair 5, factPair 7, factPair 17 2, factPair 311])],
      cert 2 [factPair 2 2, factPair 3, factPair 1367, factPair 10739 1 (cert 6 [factPair 2, factPair 7, factPair 13, factPair 59])]⟩
  · exact ⟨by norm_num,
      cert 10 [factPair 2 5, factPair 3 3, factPair 17, factPair 23, factPair 149],
      cert 10 [factPair 2 5, factPair 3, factPair 7, factPair 37, factPair 6073],
      cert 19 [factPair 2 5, factPair 3 2, factPair 5, factPair 139813 1 (cert 5 [factPair 2 2, factPair 3, factPair 61, factPair 191])]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 4, factPair 19, factPair 23 2, factPair 313],
      cert 3 [factPair 2 4, factPair 11, factPair 1715873 1 (cert 3 [factPair 2 5, factPair 29, factPair 43 2])],
      cert 3 [factPair 2 4, factPair 1069, factPair 20599 1 (cert 3 [factPair 2, factPair 3, factPair 3433])]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 3, factPair 12583841 1 (cert 3 [factPair 2 5, factPair 5, factPair 78649 1 (cert 11 [factPair 2 3, factPair 3, factPair 29, factPair 113])])],
      cert 3 [factPair 2 3, factPair 5, factPair 137, factPair 55109 1 (cert 2 [factPair 2 2, factPair 23, factPair 599])],
      cert 3 [factPair 2 3, factPair 19, factPair 2649083 1 (cert 2 [factPair 2, factPair 131, factPair 10111 1 (cert 12 [factPair 2, factPair 3, factPair 5, factPair 337])])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 11, factPair 4575853 1 (cert 2 [factPair 2 2, factPair 3 4, factPair 29, factPair 487])],
      cert 5 [factPair 2, factPair 1039, factPair 290657 1 (cert 3 [factPair 2 5, factPair 31, factPair 293])],
      cert 5 [factPair 2, factPair 13 2, factPair 769, factPair 2711]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2, factPair 3, factPair 127, factPair 264221 1 (cert 3 [factPair 2 2, factPair 5, factPair 11, factPair 1201])],
      cert 11 [factPair 2, factPair 3 2, factPair 33554977 1 (cert 5 [factPair 2 5, factPair 3, factPair 7, factPair 13, factPair 23, factPair 167])],
      cert 2 [factPair 2, factPair 3, factPair 19, factPair 41, factPair 172297 1 (cert 5 [factPair 2 3, factPair 3 2, factPair 2393])]⟩
  · exact ⟨by norm_num,
      cert 3 [factPair 2 3, factPair 5, factPair 11, factPair 457571 1 (cert 2 [factPair 2, factPair 5, factPair 45757 1 (cert 2 [factPair 2 2, factPair 3 2, factPair 31, factPair 41])])],
      cert 3 [factPair 2 3, factPair 5 2, factPair 6039821 1 (cert 3 [factPair 2 2, factPair 5, factPair 301991 1 (cert 14 [factPair 2, factPair 5, factPair 13, factPair 23, factPair 101])])],
      cert 3 [factPair 2 3, factPair 7, factPair 13, factPair 89, factPair 21751 1 (cert 3 [factPair 2, factPair 3, factPair 5 3, factPair 29])]⟩
  · exact ⟨by norm_num,
      cert 14 [factPair 2 2, factPair 3 4, factPair 5, factPair 17, factPair 14621 1 (cert 2 [factPair 2 2, factPair 5, factPair 17, factPair 43])],
      cert 7 [factPair 2 2, factPair 3, factPair 839, factPair 119981 1 (cert 2 [factPair 2 2, factPair 5, factPair 7, factPair 857])],
      cert 2 [factPair 2 2, factPair 3 2, factPair 11, factPair 4067227 1 (cert 2 [factPair 2, factPair 3 3, factPair 109, factPair 691])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 103, factPair 233, factPair 8389],
      cert 5 [factPair 2, factPair 37, factPair 32647583 1 (cert 10 [factPair 2, factPair 11, factPair 17, factPair 87293 1 (cert 2 [factPair 2 2, factPair 139, factPair 157])])],
      cert 5 [factPair 2, factPair 1409287163 1 (cert 2 [factPair 2, factPair 79, factPair 8919539 1 (cert 2 [factPair 2, factPair 23, factPair 97, factPair 1999])])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 4027, factPair 99989 1 (cert 2 [factPair 2 2, factPair 7, factPair 3571])],
      cert 5 [factPair 2, factPair 3407, factPair 354553 1 (cert 7 [factPair 2 3, factPair 3, factPair 11, factPair 17, factPair 79])],
      cert 7 [factPair 2, factPair 5, factPair 322123051 1 (cert 10 [factPair 2, factPair 3 2, factPair 5 2, factPair 23, factPair 31123 1 (cert 3 [factPair 2, factPair 3 2, factPair 7, factPair 13, factPair 19])])]⟩
  · exact ⟨by norm_num,
      cert 19 [factPair 2 4, factPair 3, factPair 47, factPair 269, factPair 1327],
      cert 7 [factPair 2 4, factPair 3 2, factPair 17, factPair 23, factPair 85817 1 (cert 3 [factPair 2 3, factPair 17, factPair 631])],
      cert 7 [factPair 2 4, factPair 3, factPair 13, factPair 9033889 1 (cert 11 [factPair 2 5, factPair 3, factPair 139, factPair 677])]⟩
  · exact ⟨by norm_num,
      cert 7 [factPair 2, factPair 7, factPair 197, factPair 583981 1 (cert 2 [factPair 2 2, factPair 3, factPair 5, factPair 9733])],
      cert 7 [factPair 2, factPair 5, factPair 13, factPair 31, factPair 43, factPair 27883 1 (cert 3 [factPair 2, factPair 3 2, factPair 1549])],
      cert 5 [factPair 2, factPair 3221228903 1 (cert 5 [factPair 2, factPair 1610614451 1 (cert 2 [factPair 2, factPair 5 2, factPair 43, factPair 59, factPair 12697 1 (cert 7 [factPair 2 3, factPair 3, factPair 23 2])])])]⟩
  · exact ⟨by norm_num,
      cert 13 [factPair 2 4, factPair 3 2, factPair 11, factPair 569, factPair 1787],
      cert 5 [factPair 2 4, factPair 3, factPair 23, factPair 1013, factPair 8641],
      cert 11 [factPair 2 4, factPair 3 3, factPair 457, factPair 57107 1 (cert 2 [factPair 2, factPair 7, factPair 4079])]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2, factPair 1610615801 1 (cert 6 [factPair 2 3, factPair 5 2, factPair 8053079 1 (cert 11 [factPair 2, factPair 11, factPair 389, factPair 941])])],
      cert 2 [factPair 2, factPair 7, factPair 8861, factPair 77899 1 (cert 14 [factPair 2, factPair 3, factPair 12983 1 (cert 5 [factPair 2, factPair 6491])])],
      cert 2 [factPair 2, factPair 6442454009 1 (cert 3 [factPair 2 3, factPair 23 2, factPair 53, factPair 28723 1 (cert 2 [factPair 2, factPair 3, factPair 4787])])]⟩
  · exact ⟨by norm_num,
      cert 11 [factPair 2 7, factPair 3 2, factPair 5, factPair 79, factPair 7079],
      cert 13 [factPair 2 7, factPair 3, factPair 5, factPair 11, factPair 37, factPair 24733 1 (cert 2 [factPair 2 2, factPair 3 3, factPair 229])],
      cert 5 [factPair 2 7, factPair 3 2, factPair 7, factPair 2796203 1 (cert 5 [factPair 2, factPair 23, factPair 89, factPair 683])]⟩
  · exact ⟨by norm_num,
      cert 2 [factPair 2, factPair 3 2, factPair 5, factPair 7, factPair 47, factPair 217577 1 (cert 3 [factPair 2 3, factPair 27197 1 (cert 2 [factPair 2 2, factPair 13, factPair 523])])],
      cert 2 [factPair 2, factPair 3, factPair 389, factPair 8280787 1 (cert 2 [factPair 2, factPair 3, factPair 139, factPair 9929])],
      cert 2 [factPair 2, factPair 3 3, factPair 547, factPair 872429 1 (cert 2 [factPair 2 2, factPair 218107 1 (cert 2 [factPair 2, factPair 3 3, factPair 7, factPair 577])])]⟩
  · exact ⟨by norm_num,
      cert 5 [factPair 2, factPair 11, factPair 79, factPair 3706819 1 (cert 2 [factPair 2, factPair 3, factPair 23, factPair 26861 1 (cert 2 [factPair 2 2, factPair 5, factPair 17, factPair 79])])],
      cert 5 [factPair 2, factPair 13, factPair 19, factPair 149, factPair 525157 1 (cert 2 [factPair 2 2, factPair 3, factPair 107, factPair 409])],
      cert 5 [factPair 2, factPair 83, factPair 5099, factPair 53279 1 (cert 7 [factPair 2, factPair 17, factPair 1567])]⟩

end MSE3720724

-- Check the supports and arithmetic of the starting data.

namespace MSE3720724

open Finset

def seedAt (i : Fin 22) : ℕ × ℕ :=
  seedData.get ⟨i, i.isLt⟩

def lowAt (i : Fin 62) : ℕ × ℕ × ℕ × ℕ :=
  lowData.get ⟨i, i.isLt⟩

def seedSupport (i : Fin 22) : Finset ℕ := {(seedAt i).1, (seedAt i).2}
def lowSupport (i : Fin 62) : Finset ℕ :=
  {(lowAt i).1, (lowAt i).2.1, (lowAt i).2.2.1, (lowAt i).2.2.2}

def addBase : Finset ℕ := {3,5,7}
def addSupport : Finset ℕ := addBase ∪ Finset.univ.biUnion seedSupport
def lowPool : Finset ℕ := Finset.univ.biUnion lowSupport
def reserve : Finset ℕ := addSupport ∪ lowPool

lemma seedAt_prime (i : Fin 22) : (seedAt i).1.Prime ∧ (seedAt i).2.Prime :=
  seedAllPrime _ (List.get_mem ..)

lemma lowAt_prime (i : Fin 62) :
    (lowAt i).1.Prime ∧ (lowAt i).2.1.Prime ∧ (lowAt i).2.2.1.Prime ∧ (lowAt i).2.2.2.Prime :=
  lowAllPrime _ (List.get_mem ..)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem seedAt_arithmetic : ∀ i : Fin 22, 2 < (seedAt i).1 ∧ 2 < (seedAt i).2 ∧
    (seedAt i).2 = (seedAt i).1 + 2^(i.val+1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lowAt_arithmetic : ∀ i : Fin 62,
    let (a,b,c,d) := lowAt i
    2 < a ∧ a < b ∧ b < c ∧ c < d ∧ a+d=b+c ∧
      ((b:ℤ)-a)*((c:ℤ)-a)=(2:ℤ)^(i.val+2)*27 ∧
      a < 2^36 ∧ b < 2^36 ∧ c < 2^36 ∧ d < 2^36 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem seedSupport_disjoint : ∀ i j : Fin 22, i ≠ j → Disjoint (seedSupport i) (seedSupport j) :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lowSupport_disjoint : ∀ i j : Fin 62, i ≠ j → Disjoint (lowSupport i) (lowSupport j) :=
  by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem disjoint_addBase_seed : Disjoint addBase (Finset.univ.biUnion seedSupport) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem disjoint_add_low : Disjoint addSupport lowPool := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem reserve_card : reserve.card ≤ 295 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem seed_sum_bound : ∑ i : Fin 22, (seedAt i).1 ≤ 2^22 := by decide +kernel

theorem seedSupport_data {i : Fin 22} {p : ℕ} (hp : p ∈ seedSupport i) : p.Prime ∧ Odd p := by
  simp only [seedSupport, mem_insert, mem_singleton] at hp
  obtain ⟨h1,h2⟩ := seedAt_prime i
  obtain ⟨ha,hb,_⟩ := seedAt_arithmetic i
  rcases hp with rfl | rfl
  · exact ⟨h1, h1.odd_of_ne_two ha.ne'⟩
  · exact ⟨h2, h2.odd_of_ne_two hb.ne'⟩

theorem low_switch_exists (i : Fin 62) :
    ∃ w : Switch (i.val+2), w.used = lowSupport i := by
  rcases h : lowAt i with ⟨a,b,c,d⟩
  have hpr := lowAt_prime i
  rw [h] at hpr
  rcases hpr with ⟨hpa,hpb,hpc,hpd⟩
  have hd := lowAt_arithmetic i
  rw [h] at hd
  rcases hd with ⟨ha,hb,hc,hd,he,hv,_⟩
  have hoa : Odd a := hpa.odd_of_ne_two ha.ne'
  have hob : Odd b := hpb.odd_of_ne_two (ha.trans hb).ne'
  have hoc : Odd c := hpc.odd_of_ne_two ((ha.trans hb).trans hc).ne'
  have hod : Odd d := hpd.odd_of_ne_two (((ha.trans hb).trans hc).trans hd).ne'
  simpa [lowSupport, h] using Switch.of_rectangle (a := a) (b := b) (c := c) (d := d)
    (j := i.val+2) he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨hpa, hoa⟩ ⟨hpb, hob⟩ ⟨hpc, hoc⟩ ⟨hpd, hod⟩
    ⟨27, by decide, hv⟩

noncomputable def lowSwitch (i : Fin 62) : Switch (i.val+2) :=
  (low_switch_exists i).choose

theorem lowSwitch_used (i : Fin 62) : (lowSwitch i).used = lowSupport i :=
  (low_switch_exists i).choose_spec

theorem lowSupport_bound (i : Fin 62) : ∀ p ∈ lowSupport i, p < 2^36 := by
  intro p hp
  simp only [lowSupport, mem_insert, mem_singleton] at hp
  rcases h : lowAt i with ⟨a,b,c,d⟩
  have hd := lowAt_arithmetic i
  rw [h] at hp hd
  rcases hd with ⟨_,_,_,_,_,_,ha,hb,hc,hd⟩
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lowSupport_card : ∀ i : Fin 62, (lowSupport i).card ≤ 4 := by decide +kernel

end MSE3720724

-- Assemble one disjoint switch per level.

namespace MSE3720724

open Finset

structure SwitchFamily (S : Finset TaggedSwitch) (k : ℕ) : Prop where
  count : S.card ≤ k
  coverage : ∀ j, 2 ≤ j → j < k → ∃ w ∈ S, w.1 = j
  levels : ∀ w ∈ S, 2 ≤ w.1 ∧ w.1 < k
  pairwise : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (switchUsed a) (switchUsed b)
  bounds : ∀ w ∈ S, (switchUsed w).card ≤ 2^(2*(w.1/8)+49) ∧
    psum (switchLeft w) ≤ 2^(7*(w.1/8)+149)
  avoid : ∀ w ∈ S, Disjoint addSupport (switchUsed w)
  pool : ∀ w ∈ S, switchUsed w ⊆ lowPool ∨ ∃ X, switchUsed w ⊆ evenPrimePool X

noncomputable def lowTag (i : Fin 62) : TaggedSwitch := ⟨i.val+2,lowSwitch i⟩

theorem lowTag_used (i : Fin 62) : switchUsed (lowTag i) = lowSupport i := lowSwitch_used i

set_option maxRecDepth 10000 in
theorem low_family : ∃ S, SwitchFamily S 64 := by
  classical
  let S := Finset.univ.image lowTag
  have hsub (i : Fin 62) : switchUsed (lowTag i) ⊆ lowPool := by
    rw [lowTag_used]
    exact fun p hp ↦ mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := card_image_le (s := (Finset.univ : Finset (Fin 62))) (f := lowTag)
    simp at h
    exact h.trans (by decide)
  · intro j hj hj'
    let i : Fin 62 := ⟨j-2,by omega⟩
    refine ⟨lowTag i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    change j-2+2=j
    omega
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    change 2 ≤ i.val+2 ∧ i.val+2 < 64
    have := i.isLt
    omega
  · intro w hw v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [lowTag_used,lowTag_used]
    exact lowSupport_disjoint i j (fun h ↦ hne (congrArg lowTag h))
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    have hc : (switchUsed (lowTag i)).card ≤ 4 := by rw [lowTag_used]; exact lowSupport_card i
    have hs : psum (switchLeft (lowTag i)) ≤ 4*2^36 := by
      have hb : ∀ p ∈ switchLeft (lowTag i), p ≤ 2^36 := by
        intro p hp
        have hp' : p ∈ switchUsed (lowTag i) := (lowSwitch i).left_subset hp
        rw [lowTag_used] at hp'
        exact (lowSupport_bound i p hp').le
      exact (psum_bound hb).trans (Nat.mul_le_mul_right _
        ((card_le_card (lowSwitch i).left_subset).trans hc))
    exact ⟨hc.trans (pow_two_mono (a:=2) (by omega)),
      hs.trans (pow_two_mono (a:=38) (by omega))⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact disjoint_add_low.mono_right (hsub i)
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact Or.inl (hsub i)

theorem extend_family {S : Finset TaggedSwitch} {k : ℕ} (hk : 64 ≤ k)
    (hS : SwitchFamily S k) : ∃ T, SwitchFamily T (k+1) := by
  classical
  let n := k/8
  let U := S.biUnion switchUsed
  have hn : 8 ≤ n := by dsimp [n]; omega
  have hk' : k < 8*n+8 := by dsimp [n]; omega
  have hc : U.card ≤ 2^(3*n+57) := by
    have hb (w : TaggedSwitch) (hw : w ∈ S) : (switchUsed w).card ≤ 2^(2*n+49) := by
      apply (hS.bounds w hw).1.trans
      apply pow_two_mono
      have h := (hS.levels w hw).2
      dsimp [n]
      omega
    calc
      U.card ≤ ∑ w ∈ S, (switchUsed w).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, (2:ℕ)^(2*n+49) := sum_le_sum hb
      _ = S.card*2^(2*n+49) := by simp
      _ ≤ 2^(n+8)*2^(2*n+49) := Nat.mul_le_mul_right _
        (hS.count.trans (Nat.le_succ k |>.trans (stage_index_bound n k hn hk')))
      _ = _ := by rw [← pow_add, show n+8+(2*n+49)=3*n+57 by omega]
  have hF : (reserve∪U).card ≤ 2^(3*n+60) := by
    have he := card_union_le reserve U
    have hr := reserve_card
    have hp : 295 ≤ (2:ℕ)^(3*n+57) := (show 295 ≤ (2:ℕ)^9 by decide).trans
      (pow_two_mono (by omega))
    rw [show 3*n+60=3*n+57+3 by omega,pow_add]
    norm_num
    omega
  obtain ⟨w,hw,hd,hC,hW⟩ := high_switch_exists k hk (reserve∪U) hF
  let v : TaggedSwitch := ⟨k,w⟩
  have hv : v ∉ S := by
    intro h
    have := (hS.levels v h).2
    exact (lt_irrefl k this)
  have hdu : Disjoint U (switchUsed v) := hd.mono_left subset_union_right
  refine ⟨insert v S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hv]
    exact hS.count
  · intro j hj hj'
    by_cases h : j=k
    · exact ⟨v,mem_insert_self ..,h.symm⟩
    · obtain ⟨u,hu,hu'⟩ := hS.coverage j hj (by omega)
      exact ⟨u,mem_insert_of_mem hu,hu'⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · change 2 ≤ k ∧ k < k+1
      omega
    · exact ⟨(hS.levels u hu).1, (hS.levels u hu).2.trans (Nat.lt_succ_self k)⟩
  · intro a ha b hb h
    rcases mem_insert.mp ha with ha' | ha'
    · subst a
      rcases mem_insert.mp hb with hb' | hb'
      · exact (h hb'.symm).elim
      · exact (hdu.mono_left (fun p hp ↦ mem_biUnion.mpr ⟨b,hb',hp⟩)).symm
    · rcases mem_insert.mp hb with hb' | hb'
      · subst b
        exact hdu.mono_left (fun p hp ↦ mem_biUnion.mpr ⟨a,ha',hp⟩)
      · exact hS.pairwise a ha' b hb' h
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨hC,hW⟩
    · exact hS.bounds u hu
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hd.mono_left (subset_union_left.trans subset_union_left)
    · exact hS.avoid u hu
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact Or.inr ⟨_,hw⟩
    · exact hS.pool u hu

theorem family_exists (k : ℕ) (hk : 64 ≤ k) : ∃ S, SwitchFamily S k := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k=64+n := ⟨k-64,by omega⟩
  clear hk
  induction n with
  | zero => exact low_family
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih
    exact extend_family (k := 64+n) (Nat.le_add_right 64 n) hS

end MSE3720724

-- Fill the remaining sum with a fixed cardinality modulo four.

namespace MSE3720724

open Finset

def seedStock : Finset ℕ := Finset.univ.biUnion seedSupport
def seedTotal : ℕ := ∑ i : Fin 22, (seedAt i).1

lemma seedStock_subset : seedStock ⊆ addSupport := subset_union_right
lemma addSupport_reserve : addSupport ⊆ reserve := subset_union_left

lemma addBase_data {p : ℕ} (hp : p ∈ addBase) : p.Prime ∧ Odd p := by
  simp only [addBase, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

lemma seedStock_data {p : ℕ} (hp : p ∈ seedStock) : p.Prime ∧ Odd p := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact seedSupport_data hi

lemma seedTotal_even : Even seedTotal := by decide +kernel
lemma seedTotal_small : seedTotal ≤ 2^22 := seed_sum_bound

lemma bits_nat (m u : ℕ) (hu : u < 2^m) :
    ∃ A ⊆ range m, (∑ i ∈ A, (2:ℕ)^i) = u := by
  induction m generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    exact ⟨∅,empty_subset _,by simp [this]⟩
  | succ m ih =>
    by_cases h : u < 2^m
    · obtain ⟨A,hA,hU⟩ := ih u h
      exact ⟨A, hA.trans (range_mono (by omega)), hU⟩
    · have hlt : u-2^m < 2^m := by rw [pow_succ] at hu; omega
      obtain ⟨A,hA,hU⟩ := ih (u-2^m) hlt
      have hm : m ∉ A := fun hh ↦ by have := mem_range.mp (hA hh); omega
      refine ⟨insert m A, ?_, ?_⟩
      · rw [range_add_one]
        exact insert_subset_insert m hA
      · rw [sum_insert hm, hU]
        omega

def CanFill (F : Finset ℕ) (w : ℕ) : Prop :=
  ∀ u ≤ w, ∃ S ⊆ F, psum S = seedTotal+2*u ∧ S.card % 4 = 2

theorem seed_canFill : CanFill seedStock (2^22-1) := by
  classical
  intro u hu
  obtain ⟨A,hA,hAu⟩ := bits_nat 22 u (by omega)
  let f (i : Fin 22) : ℕ := if i.val ∈ A then (seedAt i).2 else (seedAt i).1
  have hf (i : Fin 22) : f i ∈ seedSupport i := by
    dsimp [f]
    split <;> simp [seedSupport]
  have hi : Function.Injective f := by
    intro i j h
    by_contra hh
    exact disjoint_left.mp (seedSupport_disjoint i j hh) (hf i) (h ▸ hf j)
  let S := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hf i⟩
  · have he (i : Fin 22) : f i = (seedAt i).1 + if i.val ∈ A then 2^(i.val+1) else 0 := by
      dsimp [f]
      split <;> simp [*, (seedAt_arithmetic i).2.2]
    have hh : (∑ i : Fin 22, if i.val ∈ A then (2:ℕ)^i.val else 0) = u := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ∈ A then (2:ℕ)^i else 0) 22]
      rw [← sum_filter]
      rwa [show (range 22).filter (fun i ↦ i ∈ A) = A by
        ext a
        exact mem_filter.trans (and_iff_right_of_imp (fun ha ↦ hA ha))]
    rw [psum, sum_image hi.injOn, sum_congr rfl (fun i _ ↦ he i), sum_add_distrib]
    change seedTotal + (∑ i : Fin 22, if i.val ∈ A then 2^(i.val+1) else 0) = seedTotal+2*u
    have hf' (i : Fin 22) : (if i.val ∈ A then (2:ℕ)^(i.val+1) else 0) =
         (if i.val ∈ A then (2:ℕ)^i.val else 0)*2 := by
      split <;> simp [*, pow_succ]
    rw [sum_congr rfl (fun i _ ↦ hf' i), ← sum_mul, hh]
    omega
  · rw [show S.card = 22 by simp [S, card_image_of_injective, hi]]

lemma psum_mod_two {S : Finset ℕ} (h : ∀ p ∈ S, Odd p) : psum S % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [psum]
  | @insert a S ha ih =>
    have hp := Nat.odd_iff.mp (h a (mem_insert_self ..))
    have hs := ih (fun p hp ↦ h p (mem_insert_of_mem hp))
    simp only [psum, sum_insert ha, card_insert_of_notMem ha] at *
    omega

lemma fill_add_block {F B : Finset ℕ} {w b : ℕ} (hf : CanFill F w)
    (hd : Disjoint F B) (hB : B.card = 4) (hps : psum B = 2*b) (hb : b ≤ w+1) :
    CanFill (F ∪ B) (w+b) := by
  intro u hu
  by_cases h : u ≤ w
  · obtain ⟨S,hS,hT,hC⟩ := hf u h
    exact ⟨S,hS.trans subset_union_left,hT,hC⟩
  · obtain ⟨S,hS,hT,hC⟩ := hf (u-b) (by omega)
    have hSB := hd.mono_left hS
    refine ⟨S ∪ B, union_subset_union hS (Subset.rfl), ?_, ?_⟩
    · rw [psum_union hSB,hT,hps]
      omega
    · rw [card_union_of_disjoint hSB,hB]
      omega

lemma fill_add_window {x : ℕ} {F B : Finset ℕ} {w r : ℕ} (hf : CanFill F w)
    (hw : 32*x ≤ w) (hFD : Disjoint F B) (hB : B.card = 4*r)
    (hpr : ∀ p ∈ B, x ≤ p ∧ p < 16*x ∧ Odd p) :
    ∃ w' ≥ w+2*x*r, CanFill (F∪B) w' := by
  classical
  induction r generalizing F B w with
  | zero =>
    have hE : B = ∅ := card_eq_zero.mp (by simpa using hB)
    exact ⟨w,by simp,by simpa [hE] using hf⟩
  | succ r ih =>
    obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (s := B) (show 4 ≤ B.card by omega)
    let C := B \ A
    have hC : C ⊆ B := sdiff_subset
    have hAeven : psum A % 2 = 0 := by
      rw [psum_mod_two (fun p hp ↦ (hpr p (hA hp)).2.2),hAc]
    let b := psum A/2
    have hps : psum A = 2*b := by dsimp [b]; omega
    have hsmall : psum A ≤ 64*x := by
      have hu : psum A ≤ A.card*(16*x) := by
        change (∑ p ∈ A, p) ≤ _
        exact (sum_le_sum (fun p hp ↦ (hpr p (hA hp)).2.1.le)).trans (by simp [mul_comm])
      rw [hAc] at hu
      omega
    have hlarge : 4*x ≤ psum A := by
      have hsum : (∑ _ ∈ A, x) ≤ psum A := sum_le_sum (fun p hp ↦ (hpr p (hA hp)).1)
      simpa [hAc] using hsum
    have hg := fill_add_block hf (hFD.mono_right hA) hAc hps (by omega)
    have hDC : Disjoint (F∪A) C := disjoint_union_left.mpr
      ⟨hFD.mono_right hC, disjoint_left.mpr (fun p hp hc ↦ (mem_sdiff.mp hc).2 hp)⟩
    have hCcard : C.card = 4*r := by
      rw [show C.card = B.card-A.card from card_sdiff_of_subset hA, hB, hAc]
      omega
    obtain ⟨v,hv,hfill⟩ := ih hg (by omega) hDC hCcard (fun p hp ↦ hpr p (hC hp))
    refine ⟨v, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [union_assoc, union_comm A C, sdiff_union_of_subset hA] at hfill
      exact hfill

noncomputable def fillScale (j : ℕ) : ℕ := 2^(16+4*j)

lemma fillScale_succ (j : ℕ) : fillScale (j+1) = 16*fillScale j := by
  dsimp [fillScale]
  rw [show 16+4*(j+1)=16+4*j+4 by omega, pow_add]
  norm_num
  omega

def Eligible (p : ℕ) : Prop :=
  p ∈ seedStock ∨ ∃ x y, p ∈ oddPrimeWindow x y ∧ p ∉ reserve

lemma eligible_data {p : ℕ} (hp : Eligible p) : p.Prime ∧ Odd p := by
  rcases hp with hs | ⟨x,y,hw,_⟩
  · exact seedStock_data hs
  · exact (oddPrimeWindow_data hw).2.2

private lemma available_filler_stock (W B : Finset ℕ)
    (hW : 2047 ≤ W.card) (hB : B.card ≤ 295) : 1024 ≤ (W \ B).card := by
  have hc : W.card ≤ (W \ B).card+B.card := by
    have hsub : W ⊆ (W \ B)∪B := by
      intro p hp
      by_cases h : p ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  omega

set_option maxRecDepth 10000 in
lemma appendable (j : ℕ) :
    ∃ B ⊆ oddPrimeWindow (fillScale j) (16*fillScale j) \ reserve, B.card = 1024 := by
  let x := fillScale j
  let W := oddPrimeWindow x (16*x)
  have hW : 2047 ≤ W.card := by
    change 2047 ≤ (oddPrimeWindow (2^(16+4*j)) (16*2^(16+4*j))).card
    rw [show 16+4*j=2*(8+2*j) by omega]
    exact ample_odd_windows (8+2*j) (by omega)
  exact exists_subset_card_eq (available_filler_stock W reserve hW reserve_card)

set_option maxRecDepth 10000 in
lemma fill_pack (j : ℕ) : ∃ F : Finset ℕ, ∃ w ≥ 32*fillScale j,
    CanFill F w ∧ ∀ p ∈ F, Eligible p ∧ (p ∈ seedStock ∨ p < fillScale j) := by
  induction j with
  | zero =>
    exact ⟨seedStock,2^22-1,by norm_num [fillScale],seed_canFill,
      fun p hp ↦ ⟨Or.inl hp,Or.inl hp⟩⟩
  | succ j ih =>
    obtain ⟨F,w,hw,hF,hp⟩ := ih
    obtain ⟨B,hB,hBc⟩ := appendable j
    let x := fillScale j
    have hD : Disjoint F B := disjoint_left.mpr fun p hF' hB' ↦ by
      have he := mem_sdiff.mp (hB hB')
      rcases (hp p hF').2 with hS | hx
      · exact he.2 (addSupport_reserve (seedStock_subset hS))
      · exact (Nat.not_le.mpr hx) (oddPrimeWindow_data he.1).1
    have hpr (p : ℕ) (hp : p ∈ B) : x ≤ p ∧ p < 16*x ∧ Odd p := by
      obtain ⟨h1,h2,_,h4⟩ := oddPrimeWindow_data (mem_sdiff.mp (hB hp)).1
      exact ⟨h1,h2,h4⟩
    obtain ⟨w',hw',hf⟩ := fill_add_window hF hw hD (show B.card = 4*256 from hBc) hpr
    refine ⟨F∪B,w', ?_,hf,?_⟩
    · rw [fillScale_succ]
      change 32*(16*x) ≤ w'
      omega
    · intro p hp'
      rw [fillScale_succ]
      rcases mem_union.mp hp' with hF' | hB'
      · obtain ⟨he,he'⟩ := hp p hF'
        exact ⟨he, he'.elim Or.inl (fun h ↦ Or.inr (by omega))⟩
      · have h := mem_sdiff.mp (hB hB')
        exact ⟨Or.inr ⟨x,16*x,h.1,h.2⟩,Or.inr (hpr p hB').2.1⟩

theorem fill_even {T : ℕ} (he : Even T) (hl : seedTotal ≤ T) :
    ∃ S : Finset ℕ, psum S = T ∧ S.card % 4 = 2 ∧ ∀ p ∈ S, Eligible p := by
  let u := (T-seedTotal)/2
  have hu : seedTotal+2*u = T := by
    have h1 := Nat.even_iff.mp he
    have h2 := Nat.even_iff.mp seedTotal_even
    dsimp [u]
    omega
  obtain ⟨F,w,hw,hF,hp⟩ := fill_pack T
  have hu' : u ≤ w := by
    have hh : T < 2^T := T.lt_two_pow_self
    have hh' : 2^T ≤ fillScale T := by
      dsimp [fillScale]
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
    omega
  obtain ⟨S,hS,hT,hC⟩ := hF u hu'
  exact ⟨S,hT.trans hu,hC,fun p hp' ↦ (hp p (hS hp')).1⟩

end MSE3720724

-- Lift the product congruence one bit at a time.

namespace MSE3720724

open Finset

lemma control_next {l : ℕ} {a b : ℤ} (h : (2:ℤ)^l ∣ a)
    (hf : ∃ c : ℤ, Odd c ∧ b-a=(2:ℤ)^l*c) :
    (2:ℤ)^(l+1) ∣ a ∨ (2:ℤ)^(l+1) ∣ b := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨c,hc,hc'⟩ := hf
  have hb : b = (2:ℤ)^l*(x+c) := by
    rw [mul_add]
    omega
  have hc2 := Int.odd_iff.mp hc
  by_cases he : x % 2 = 0
  · left
    refine ⟨x/2,?_⟩
    rw [hx, pow_succ, mul_assoc, show 2*(x/2)=x by omega]
  · right
    refine ⟨(x+c)/2,?_⟩
    rw [hb, pow_succ, mul_assoc, show 2*((x+c)/2)=x+c by omega]

noncomputable def familyUsed (S : Finset TaggedSwitch) : Finset ℕ := S.biUnion switchUsed
noncomputable def familyLeft (S : Finset TaggedSwitch) : Finset ℕ := S.biUnion switchLeft

lemma familyLeft_subset (S : Finset TaggedSwitch) : familyLeft S ⊆ familyUsed S := by
  intro p hp
  obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨w,hw,w.2.left_subset hw'⟩

lemma familyUsed_primes {S : Finset TaggedSwitch} {p : ℕ} (hp : p ∈ familyUsed S) :
    p.Prime ∧ Odd p := by
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
  exact w.2.primes p hw

lemma choose_switches (n l : ℕ) (S : Finset TaggedSwitch) (F : Finset ℕ)
    (hcov : ∀ j, l ≤ j → j < l+n → ∃ w ∈ S, w.1=j)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (switchUsed u) (switchUsed v))
    (hF : Disjoint F (familyUsed S)) (ho : ∀ p ∈ F, Odd p)
    (hbase : (2:ℤ)^l ∣ (pprod (F ∪ familyLeft S):ℤ)+1) :
    ∃ T ⊆ F ∪ familyUsed S,
      psum T = psum (F ∪ familyLeft S) ∧ T.card = (F ∪ familyLeft S).card ∧
      (2:ℤ)^(l+n) ∣ (pprod T:ℤ)+1 := by
  classical
  induction n generalizing l S F with
  | zero => exact ⟨F∪familyLeft S,union_subset_union Subset.rfl (familyLeft_subset S),
      rfl,rfl,by simpa using hbase⟩
  | succ n ih =>
    obtain ⟨w,hw,hwl⟩ := hcov l le_rfl (by omega)
    let R := S.erase w
    let W := familyLeft R
    let V := familyUsed R
    let U := switchUsed w
    have hR : R ⊆ S := erase_subset ..
    have hV : V ⊆ familyUsed S := by
      intro p hp
      obtain ⟨g,hg,hpg⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨g,hR hg,hpg⟩
    have hU : U ⊆ familyUsed S := fun p hp ↦ mem_biUnion.mpr ⟨w,hw,hp⟩
    have hFU : Disjoint F U := hF.mono_right hU
    have hFV : Disjoint F V := hF.mono_right hV
    have hUV : Disjoint U V := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨g,hg,hpg⟩ := mem_biUnion.mp hp'
      exact disjoint_left.mp (hpair w hw g (hR hg) (mem_erase.mp hg).1.symm) hp hpg
    have hW : W ⊆ V := familyLeft_subset R
    have hleft : familyLeft S = w.2.left ∪ W := by
      unfold familyLeft
      nth_rw 1 [← insert_erase hw]
      rw [biUnion_insert]
      rfl
    have hEq : F ∪ familyLeft S = (F∪w.2.left)∪W := by rw [hleft,union_assoc]
    have hsum (g : Finset ℕ) (hg : g ⊆ U) :
        psum ((F∪g)∪W) = psum F + psum g + psum W := by
      rw [psum_union (disjoint_union_left.mpr ⟨hFV.mono_right hW, hUV.mono hg hW⟩),
        psum_union (hFU.mono_right hg)]
    have hcard (g : Finset ℕ) (hg : g ⊆ U) :
        ((F∪g)∪W).card = F.card + g.card + W.card := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hFV.mono_right hW,hUV.mono hg hW⟩),
        card_union_of_disjoint (hFU.mono_right hg)]
    have hprod (g : Finset ℕ) (hg : g ⊆ U) :
        (pprod ((F∪g)∪W):ℤ) = (pprod F:ℤ) * (pprod g:ℤ) * (pprod W:ℤ) := by
      rw [pprod_union (disjoint_union_left.mpr ⟨hFV.mono_right hW,hUV.mono hg hW⟩),
        pprod_union (hFU.mono_right hg)]
      push_cast
      rfl
    have hl := w.2.left_subset
    have hr := w.2.right_subset
    have hf : ∃ c : ℤ, Odd c ∧
        ((pprod ((F∪w.2.right)∪W):ℤ)+1)-((pprod ((F∪w.2.left)∪W):ℤ)+1) =
          (2:ℤ)^l*c := by
      obtain ⟨c,hc,hc'⟩ := w.2.flip
      have hf' := hc'.trans (congrArg (fun e : ℕ ↦ (2:ℤ)^e*c) hwl)
      have hf1 : Odd (pprod F:ℤ) := by exact_mod_cast pprod_odd ho
      have hw1 : Odd (pprod W:ℤ) := by
        exact_mod_cast pprod_odd (fun p hp ↦ (familyUsed_primes (hW hp)).2)
      refine ⟨(pprod F:ℤ)*(pprod W:ℤ)*c,(hf1.mul hw1).mul hc,?_⟩
      rw [hprod _ hl,hprod _ hr]
      linear_combination (pprod F:ℤ)*(pprod W:ℤ)*hf'
    rw [hEq] at hbase
    have next := control_next hbase hf
    have rec_case (g : Finset ℕ) (hg : g ⊆ U) (hs : psum g = psum w.2.left)
        (hc : g.card = w.2.left.card) (hb : (2:ℤ)^(l+1) ∣ (pprod ((F∪g)∪W):ℤ)+1) :
        ∃ T ⊆ F ∪ familyUsed S,
          psum T = psum (F ∪ familyLeft S) ∧ T.card = (F ∪ familyLeft S).card ∧
          (2:ℤ)^(l+(n+1)) ∣ (pprod T:ℤ)+1 := by
      have hcovR (j : ℕ) (hj : l+1 ≤ j) (hj' : j < l+1+n) :
          ∃ g ∈ R, g.1=j := by
        obtain ⟨r,hr,he⟩ := hcov j (by omega) (by omega)
        exact ⟨r,mem_erase.mpr ⟨fun h ↦ by rw [h,hwl] at he; omega,hr⟩,he⟩
      have hD : Disjoint (F∪g) V := disjoint_union_left.mpr ⟨hFV,hUV.mono_left hg⟩
      have hO : ∀ p ∈ F∪g, Odd p := fun p hp ↦ (mem_union.mp hp).elim
        (ho p) (fun hp' ↦ (w.2.primes p (hg hp')).2)
      obtain ⟨T,hT,hTs,hTc,hTd⟩ := ih (l+1) R (F∪g) hcovR
        (fun a ha b hb h ↦ hpair a (hR ha) b (hR hb) h) hD hO hb
      refine ⟨T,hT.trans ?_,?_,?_,?_⟩
      · rw [union_assoc]
        exact union_subset_union Subset.rfl (union_subset (hg.trans hU) hV)
      · rw [hTs,hEq,hsum _ hg,hsum _ hl,hs]
      · rw [hTc,hEq,hcard _ hg,hcard _ hl,hc]
      · rwa [show l+(n+1)=l+1+n by omega]
    exact next.elim (rec_case _ hl rfl rfl) (rec_case _ hr w.2.sum_eq w.2.card_eq)

end MSE3720724

-- Choose the starting residue and get distinct solutions.

namespace MSE3720724

open Finset
open OMA.S_mse_3720724 (sopf)

lemma family_left_data {S : Finset TaggedSwitch} {k : ℕ} (hk : 2560 ≤ k)
    (hS : SwitchFamily S k) :
    Even (familyLeft S).card ∧ Even (psum (familyLeft S)) ∧
      psum (familyLeft S) ≤ 2^(k-2) := by
  classical
  have hd : (S : Set TaggedSwitch).PairwiseDisjoint switchLeft := by
    intro a ha b hb hab
    exact (hS.pairwise a ha b hb hab).mono a.2.left_subset b.2.left_subset
  have he : Even (familyLeft S).card := by
    rw [familyLeft, card_biUnion hd, even_iff_two_dvd]
    exact dvd_sum (fun w _ ↦ w.2.even_card.two_dvd)
  have hop : ∀ p ∈ familyLeft S, Odd p :=
    fun _ hp ↦ (familyUsed_primes (familyLeft_subset S hp)).2
  have hpar := psum_mod_two hop
  refine ⟨he, Nat.even_iff.mpr (hpar.trans (Nat.even_iff.mp he)), ?_⟩
  let n := k/8
  have hn : 320 ≤ n := by dsimp [n]; omega
  have hn' : 8*n ≤ k ∧ k < 8*n+8 := by dsimp [n]; omega
  have hkb : k ≤ (2:ℕ)^(n/2+3) := by
    have hm := Nat.mul_le_mul_left 8 (two_linear_le_pow (m := n/2) (by omega))
    have hh : (2:ℕ)^(n/2+3) = 8*2^(n/2) := by
      rw [pow_add (2:ℕ) (n/2) 3]
      exact Nat.mul_comm _ 8
    rw [hh]
    omega
  change (∑ p ∈ S.biUnion switchLeft, p) ≤ _
  rw [sum_biUnion hd]
  calc
    (∑ w ∈ S, psum (switchLeft w)) ≤ ∑ _ ∈ S, (2:ℕ)^(7*n+149) := by
      apply sum_le_sum
      intro w hw
      have hs := (hS.levels w hw).2
      exact (hS.bounds w hw).2.trans (pow_two_mono (by dsimp [n]; omega))
    _ = S.card*2^(7*n+149) := by simp
    _ ≤ 2^(n/2+3)*2^(7*n+149) :=
      Nat.mul_le_mul_right _ (hS.count.trans hkb)
    _ ≤ _ := by rw [← pow_add]; exact pow_two_mono (by omega)

lemma base_choice (c : ℕ) (hc : Even c) :
    ∃ A ⊆ addBase, 1 ≤ A.card ∧ psum A ≤ 15 ∧ Odd (psum A) ∧
      (A.card+2+c)%4 = 1 := by
  have he := Nat.even_iff.mp hc
  by_cases hz : c % 4 = 0
  · refine ⟨addBase, Subset.rfl, by decide, by decide, by decide, ?_⟩
    have hd : addBase.card = 3 := by decide
    omega
  · refine ⟨{3}, by decide, by decide, by decide, by decide, ?_⟩
    rw [card_singleton]
    omega

set_option maxRecDepth 10000 in
lemma eligible_avoids_base {p : ℕ} (hp : Eligible p) (ha : p ∈ addBase) : False := by
  rcases hp with hs | ⟨x,y,hp,hnot⟩
  · exact disjoint_left.mp disjoint_addBase_seed ha hs
  · exact hnot (addSupport_reserve (mem_union_left (Finset.univ.biUnion seedSupport) ha))

lemma base_disjoint_family {S : Finset TaggedSwitch} {k : ℕ} (hS : SwitchFamily S k) :
    Disjoint addBase (familyUsed S) := by
  rw [disjoint_left]
  intro p hp hsu
  obtain ⟨w,hw,hwp⟩ := mem_biUnion.mp hsu
  exact disjoint_left.mp (hS.avoid w hw) (mem_union_left _ hp) hwp

set_option maxRecDepth 10000 in
lemma eligible_avoids_family {S : Finset TaggedSwitch} {k p : ℕ} (hS : SwitchFamily S k)
    (he : Eligible p) (hs : p ∈ familyUsed S) : False := by
  obtain ⟨w,hw,hwp⟩ := mem_biUnion.mp hs
  rcases he with hseed | ⟨x,y,hwin,hnot⟩
  · exact disjoint_left.mp (hS.avoid w hw) (seedStock_subset hseed) hwp
  · rcases hS.pool w hw with hsub | ⟨X,hsub⟩
    · exact hnot (mem_union_right addSupport (hsub hwp))
    · exact disjoint_left.mp (disjoint_prime_pools X x y) (hsub hwp) hwin

theorem solution_at_power (k : ℕ) (hk : 2560 ≤ k) :
    ∃ n ∈ {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ sopf n + 1 ∣ n + 1},
      sopf n + 1 = 2^k := by
  classical
  obtain ⟨S,hS⟩ := family_exists k (by omega)
  obtain ⟨hEven,hParity,hBound⟩ := family_left_data hk hS
  let L := familyLeft S
  let U := familyUsed S
  obtain ⟨A,hA,hAc,hAs,hAo,hCount⟩ := base_choice L.card hEven
  let R := 2^k-1-(psum A+psum L)
  have hp4 : 2^k = (2:ℕ)^(k-2)*4 := by
    have he : k = k-2+2 := by omega
    calc
      (2:ℕ)^k = 2^(k-2+2) := congrArg (fun j : ℕ ↦ (2:ℕ)^j) he
      _ = _ := pow_add (2:ℕ) (k-2) 2
  have hBig : 2^22+15+1 ≤ (2:ℕ)^(k-2) :=
    (show 2^22+15+1 ≤ (2:ℕ)^23 by decide).trans (pow_two_mono (by omega))
  have hEnough : seedTotal + (psum A+psum L) ≤ 2^k-1 := by
    have hsl : seedTotal ≤ 2^22 := seedTotal_small
    have hbl : psum L ≤ 2^(k-2) := hBound
    omega
  have hRe : Even R := by
    have ha := Nat.odd_iff.mp hAo
    have hl : psum L % 2 = 0 := Nat.even_iff.mp hParity
    apply Nat.even_iff.mpr
    dsimp [R]
    omega
  obtain ⟨E,hEs,hEc,hEp⟩ := fill_even hRe (show seedTotal ≤ R by dsimp [R]; omega)
  have hAE : Disjoint A E :=
    disjoint_left.mpr fun p ha he ↦ eligible_avoids_base (hEp p he) (hA ha)
  let F := A∪E
  have hFU : Disjoint F U := disjoint_union_left.mpr
    ⟨(base_disjoint_family hS).mono_left hA, disjoint_left.mpr
      (fun p he hs ↦ eligible_avoids_family hS (hEp p he) hs)⟩
  have hFL : Disjoint F L := hFU.mono_right (familyLeft_subset S)
  have hFp (p : ℕ) (hp : p ∈ F) : p.Prime ∧ Odd p :=
    (mem_union.mp hp).elim (fun ha ↦ addBase_data (hA ha)) (fun he ↦ eligible_data (hEp p he))
  have hSum : psum (F∪L) = 2^k-1 := by
    rw [psum_union hFL, show psum F = _ from psum_union hAE, hEs]
    dsimp [R]
    omega
  have hCard : (F∪L).card % 4 = 1 := by
    rw [card_union_of_disjoint hFL, show F.card = _ from card_union_of_disjoint hAE]
    omega
  have hBase : (2:ℤ)^2 ∣ (pprod (F∪L):ℤ)+1 := by
    have hM := pprod_mod_four (s := F∪L)
      (fun p hp ↦ (mem_union.mp hp).elim (fun hf ↦ (hFp p hf).2)
        (fun hl ↦ (familyUsed_primes (familyLeft_subset S hl)).2))
    change (pprod (F∪L):ℤ) % 4 = ((psum (F∪L):ℤ)+1-((F∪L).card:ℤ)) % 4 at hM
    have hSum' : (psum (F∪L):ℤ)+1 = (2:ℤ)^k := by
      exact_mod_cast (show psum (F∪L)+1 = (2:ℕ)^k by omega)
    rw [hSum'] at hM
    have hPow : (2:ℤ)^k % 4 = 0 := Int.emod_eq_zero_of_dvd (pow_dvd_pow (2:ℤ) (show 2 ≤ k by omega))
    have hCard' : ((F∪L).card:ℤ) % 4 = 1 := by exact_mod_cast hCard
    change 4 ∣ _
    exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hcov (j : ℕ) (hj : 2 ≤ j) (hj' : j < 2+(k-2)) :=
    hS.coverage j hj (show j < k by omega)
  obtain ⟨T,hT,hTs,hTc,hTd⟩ := choose_switches (k-2) 2 S F hcov hS.pairwise hFU
    (fun p hp ↦ (hFp p hp).2) hBase
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (mem_union.mp (hT hp)).elim (fun h ↦ (hFp p h).1) (fun h ↦ (familyUsed_primes h).1)
  have hTc' : 1 < T.card := by
    rw [hTc, show F∪familyLeft S = F∪L by rfl, card_union_of_disjoint hFL,
      show F.card = _ from card_union_of_disjoint hAE]
    omega
  obtain ⟨hGT,hNP⟩ := composite_prime_prod hPrime hTc'
  obtain ⟨hSF,hSopf⟩ := prime_prod_data hPrime
  change sopf (pprod T) = psum T at hSopf
  have hTarget : sopf (pprod T)+1 = 2^k := by
    rw [hSopf,hTs]
    change psum (F∪L)+1 = _
    omega
  have hDiv : (2:ℕ)^k ∣ pprod T+1 := by
    rw [show 2+(k-2)=k by omega] at hTd
    exact_mod_cast hTd
  exact ⟨pprod T, ⟨hGT,hNP,hSF,hTarget.symm ▸ hDiv⟩, hTarget⟩

end MSE3720724

theorem OMA.solution : type_of% @OMA.S_mse_3720724.main := by
  classical
  have h (m : ℕ) := MSE3720724.solution_at_power (m+2560) (by omega)
  choose f hf hs using h
  apply Set.infinite_of_injective_forall_mem (f := f) ?_ hf
  intro m n he
  have he' := congrArg (fun k ↦ OMA.S_mse_3720724.sopf k+1) he
  rw [hs m,hs n] at he'
  have hm := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he'
  omega

