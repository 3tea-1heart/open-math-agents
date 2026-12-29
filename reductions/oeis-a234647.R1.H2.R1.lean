import OMAReductions.R_oeis_a234647_R1

-- Reduction oeis-a234647.R1.H2.R1 of step oeis-a234647.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a234647_R1_H2_R1
open Finset ArithmeticFunction

/-
A weighted sieve for shifted strict partition counts

Write M = q(r) - 1, k = floor square root of r, Z = 2^(floor (2k/3))
and Y = 2^k. Let S consist of the prime indices from 100 through N for which M
has no odd prime divisor below Z. The partition involution excludes 2.

H1 is a lower estimate using only congruences at primes below Y.
Let L count distinct prime divisors in the interval from Z up to Y,
excluding Y. The weight W subtracts half the number of unordered pairs
of such prime divisors from L. The size bound gives L at most four,
so W is at least one whenever there is a hit.

H2 asks for a one-sided bound on a different sum, supported on products
of two prime powers at least Y. The normalized Mangoldt weight of a
prime power is the reciprocal of its exponent. The two factors are
unordered, including equal factors once. Each term J is at most one.

We prove that the number of surviving indices with M prime plus the
two weight sums is at least the size of S. Together the two estimates
force the number of prime values counted by index to be unbounded.
-/

def H1 : Prop :=
  let q (r : ℕ) := (Nat.Partition.distincts r).card
  let Z (r : ℕ) := 2^(2*r.sqrt/3)
  let Y (r : ℕ) := 2^r.sqrt
  let S (N : ℕ) := ((Icc 100 N).filter Nat.Prime).filter fun r =>
    ∀ d ∈ Ico 3 (Z r), d.Prime → ¬ d ∣ q r - 1
  let L (r : ℕ) := ((Ico (Z r) (Y r)).filter fun d => d.Prime ∧ d ∣ q r - 1).card
  let W (r : ℕ) := (L r : ℝ) * (5 - (L r : ℝ)) / 4
  ∀ K : ℝ, ∃ N : ℕ, K + 2 * (∑ r ∈ S N, W r) < (S N).card

def H2 : Prop :=
  let q (r : ℕ) := (Nat.Partition.distincts r).card
  let Z (r : ℕ) := 2^(2*r.sqrt/3)
  let Y (r : ℕ) := 2^r.sqrt
  let P (N : ℕ) := (Icc 100 N).filter Nat.Prime
  let S (N : ℕ) := (P N).filter fun r => ∀ d ∈ Ico 3 (Z r), d.Prime → ¬ d ∣ q r - 1
  let w (a : ℕ) := vonMangoldt a / Real.log a
  let J (r : ℕ) := ∑ d ∈ (q r - 1).divisorsAntidiagonal with Y r ≤ d.1 ∧ d.1 ≤ d.2,
    w d.1 * w d.2
  ∃ C : ℝ, ∀ N : ℕ, 2 * (∑ r ∈ P N, J r) ≤ (S N).card + C

lemma break_two {x y : ℕ} (large : 2 ≤ x) (sm : x < y^3)
    (free : ∀ p : ℕ, p.Prime → p ∣ x → y ≤ p) (comp : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ y ≤ a ∧ a ≤ b ∧ a*b=x := by
  have rough (n : ℕ) (dv : n ∣ x) (hn : 2 ≤ n) : y ≤ n := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact (free _ hp (h.trans dv)).trans (Nat.le_of_dvd (by omega) h)
  have good (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (eq : n*m=x) : n.Prime := by
    by_contra h
    obtain ⟨d,⟨c,e⟩,hd,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp h
    have hc : 2 ≤ c := by
      by_contra! bad
      interval_cases c <;> simp_all
    have hn' : n ∣ x := eq ▸ dvd_mul_right _ _
    have ym := rough m (by rw [←eq];exact dvd_mul_left _ _) hm
    have yd := rough d ((show d ∣ n from ⟨_,e⟩).trans hn') hd
    have yc := rough c ((show c ∣ n by rw [e];exact dvd_mul_left _ _).trans hn') hc
    have w := Nat.mul_le_mul (Nat.mul_le_mul yd yc) ym
    rw [←e,eq] at w
    exact sm.not_ge (by rw [pow_succ,sq];exact w)
  obtain ⟨a,⟨b,ab⟩,ha,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt large).mp comp
  have hb : 2 ≤ b := by
    by_contra! bad
    interval_cases b <;> simp_all
  have pa := good a b ha hb ab.symm
  have pb := good b a hb ha (by rw [mul_comm,←ab])
  rcases le_total a b with le|le
  · exact ⟨a,b,pa,pb,rough a ⟨b,ab⟩ ha,le,ab.symm⟩
  · exact ⟨b,a,pb,pa,rough b (by rw [ab];exact dvd_mul_left _ _) hb,le,by rw [mul_comm,←ab]⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3700 in
lemma partition_estimates :
    (∀ p : ℕ, p.Prime → 7 < p → Even (Nat.Partition.distincts p).card) ∧
    ∀ n : ℕ, 100 ≤ n → 2^(n.sqrt+1) ≤ (Nat.Partition.distincts n).card - 1 ∧
      (Nat.Partition.distincts n).card < (2^n.sqrt)^3 := by
  -- Work with sets of positive summands, so that the moves never use repeated parts.
  let rows (n : ℕ) := (Icc 1 n).powerset.filter fun s => s.sum id = n

  have in_rows {s : Finset ℕ} {n : ℕ} : s ∈ rows n ↔ (∀ t ∈ s, 0 < t) ∧ s.sum id = n := by
    simp only [rows,mem_filter,mem_powerset]
    refine ⟨fun h => ⟨fun t ht => (mem_Icc.mp (h.1 ht)).1,h.2⟩,?_⟩
    rintro ⟨pos,rfl⟩
    refine ⟨?_,rfl⟩
    intro i hi
    exact mem_Icc.mpr ⟨pos i hi,single_le_sum (f := id) (fun j _ => Nat.zero_le _) hi⟩

  have of_parts (n : ℕ) : (Nat.Partition.distincts n).card = (rows n).card := by
    have nd (p : Nat.Partition n) (h : p ∈ Nat.Partition.distincts n) : p.parts.toFinset.val = p.parts := by
      rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (mem_filter.mp h).2]
    refine card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
    · intro p hp
      exact in_rows.mpr ⟨fun i hi => p.parts_pos (Multiset.mem_toFinset.mp hi),
        by rw [← sum_val,nd p hp,p.parts_sum]⟩
    · intro p hp q hq eq
      apply Nat.Partition.ext
      exact (nd p hp).symm.trans ((congrArg Finset.val eq).trans (nd q hq))
    · intro s hs
      obtain ⟨pos,sm⟩ := in_rows.mp hs
      let p : Nat.Partition n := ⟨s.val,fun {i} hi => pos i hi,(sum_val s).trans sm⟩
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,s.nodup⟩,val_toFinset _⟩

  -- Franklin's move removes the least part k and raises the top k consecutive parts by one.
  let move (s t : Finset ℕ) : Prop :=
    ∃ k x : ℕ, 0 < k ∧ k < x ∧ ∃ a : Finset ℕ, (∀ i ∈ a, k < i ∧ i < x) ∧
      s = insert k (a ∪ Ico x (x+k)) ∧ t = a ∪ Ico (x+1) (x+k+1)

  have move_sum {s t : Finset ℕ} (h : move s t) :
      s.sum id = t.sum id ∧ (∀ i ∈ s, 0 < i) ∧ (∀ i ∈ t, 0 < i) := by
    obtain ⟨k,x,hk,kx,a,ha,rfl,rfl⟩ := h
    have sep (r b : ℕ) (hr : x ≤ r) : Disjoint a (Ico r b) := by
      rw [disjoint_left]
      exact fun i hi he => (ha _ hi).2.not_ge (hr.trans (mem_Ico.mp he).1)
    have nk : k ∉ a ∪ Ico x (x+k) := by
      intro h
      exact (mem_union.mp h).elim (fun e => (lt_irrefl _ (ha _ e).1))
        (fun e => kx.not_ge (mem_Ico.mp e).1)
    refine ⟨?_,?_,?_⟩
    · rw [sum_insert nk,sum_union (sep _ _ le_rfl),sum_union (sep _ _ (by omega)),
          ← sum_Ico_add' id x (x+k) 1]
      simp only [id,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ico,mul_one]
      omega
    · intro i hi
      rcases mem_insert.mp hi with e|e
      · omega
      rcases mem_union.mp e with e|e
      · exact hk.trans (ha _ e).1
      · exact (hk.trans kx).trans_le (mem_Ico.mp e).1
    · intro i hi
      rcases mem_union.mp hi with e|e
      · exact hk.trans (ha _ e).1
      · exact (Nat.succ_pos _).trans_le (mem_Ico.mp e).1

  -- The minimum determines k on the left. On the right the gap at x locates the raised run.
  have endpoints {s t : Finset ℕ} (h : move s t) :
      ∃ k x : ℕ, 0 < k ∧ k < x ∧ k ∈ s ∧ x+k-1 ∈ s ∧ x+k ∈ t ∧ x ∉ t ∧
        (∀ i ∈ s, k ≤ i ∧ i < x+k) ∧ (∀ i ∈ t, k < i ∧ i ≤ x+k) ∧
        (∀ i, x ≤ i → i < x+k → i ∈ s) ∧ (∀ i, x < i → i ≤ x+k → i ∈ t) ∧
        (∀ i, k < i → i < x → (i ∈ s ↔ i ∈ t)) := by
    obtain ⟨k,x,hk,kx,a,ha,rfl,rfl⟩ := h
    refine ⟨k,x,hk,kx,mem_insert_self _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact mem_insert_of_mem (mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩))
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
    · intro h
      rcases mem_union.mp h with e|e
      · exact lt_irrefl _ (ha _ e).2
      · have := (mem_Ico.mp e).1
        omega
    · simp only [mem_insert,mem_union,mem_Ico]
      intro i hi
      rcases hi with e|e|e
      · omega
      · have := ha _ e
        omega
      · omega
    · simp only [mem_union,mem_Ico]
      intro i hi
      rcases hi with e|e
      · have := ha _ e
        omega
      · omega
    · exact fun i hi hj => mem_insert_of_mem (mem_union_right _ (mem_Ico.mpr ⟨hi,hj⟩))
    · exact fun i hi hj => mem_union_right _ (mem_Ico.mpr ⟨hi,by omega⟩)
    · intro i hi hj
      simp [hi.ne', hj.not_ge, show ¬x+1 ≤ i by omega]

  have no_chain {s t u : Finset ℕ} (h : move s t) (g : move t u) : False := by
    obtain ⟨k,x,hk,_,_,_,ma,gap,_,lt,_,_,_⟩ := endpoints h
    obtain ⟨l,y,_,_,ml,mb,_,_,le,_,all,_,_⟩ := endpoints g
    have := (lt _ ml).1
    have := (le _ ma).2
    have := (lt _ mb).2
    exact gap (all x (by omega) (by omega))

  have right_unique {s t u : Finset ℕ} (h : move s t) (g : move s u) : t = u := by
    obtain ⟨k,x,hk,_,mk,ma,_,gx,le,lt,_,top,mid⟩ := endpoints h
    obtain ⟨l,y,hl,_,ml,mb,_,gy,le',lt',_,top',mid'⟩ := endpoints g
    have := le _ ml
    have := le' _ mk
    have := le _ mb
    have := le' _ ma
    have e : k = l := by omega
    have f : x = y := by omega
    subst l
    subst y
    ext i
    by_cases lo : i ≤ k
    · exact iff_of_false (fun m => lo.not_gt (lt _ m).1) (fun m => lo.not_gt (lt' _ m).1)
    by_cases hi : x+k < i
    · exact iff_of_false (fun m => hi.not_ge (lt _ m).2) (fun m => hi.not_ge (lt' _ m).2)
    rcases lt_trichotomy i x with a|rfl|a
    · exact (mid _ (by omega) a).symm.trans (mid' _ (by omega) a)
    · exact iff_of_false gx gy
    · exact iff_of_true (top _ a (by omega)) (top' _ a (by omega))

  have left_unique {s t u : Finset ℕ} (h : move s t) (g : move u t) : s = u := by
    obtain ⟨k,x,hk,kx,mk,_,ma,gx,le,lt,up,top,mid⟩ := endpoints h
    obtain ⟨l,y,hl,ly,ml,_,mb,gy,le',lt',up',top',mid'⟩ := endpoints g
    have := (lt _ mb).2
    have := (lt' _ ma).2
    have e : x = y := by
      rcases lt_trichotomy x y with a|a|a
      · exact (gy (top _ a (by omega))).elim
      · exact a
      · exact (gx (top' _ a (by omega))).elim
    have f : k = l := by omega
    subst l
    subst y
    ext i
    by_cases lo : i < k
    · exact iff_of_false (fun m => lo.not_ge (le _ m).1) (fun m => lo.not_ge (le' _ m).1)
    by_cases hi : x+k ≤ i
    · exact iff_of_false (fun m => hi.not_gt (le _ m).2) (fun m => hi.not_gt (le' _ m).2)
    rcases eq_or_lt_of_le (le_of_not_gt lo) with rfl|a
    · exact iff_of_true mk ml
    by_cases low : i < x
    · exact (mid _ a low).trans (mid' _ a low).symm
    exact iff_of_true (up _ (by omega) (by omega)) (up' _ (by omega) (by omega))

  -- An unpaired staircase has twice its sum equal to 3k² plus or minus k.
  have stair_small {p k m : ℕ} (pr : p.Prime) (hk : 0 < k) (cases : m = k ∨ m = k+1)
      (su : (Ico m (m+k)).sum id = p) : p ≤ 7 := by
    have h := sum_range_add_sum_Ico id (show m ≤ m+k by omega)
    have t := sum_range_id_mul_two m
    have u := sum_range_id_mul_two (m+k)
    simp only [id] at h su
    rw [su] at h
    have mp : 0 < m := by omega
    have eq : 2*p = k*(2*m+(k-1)) := by
      have e : m+k-1 = (m-1) + k := by omega
      rw [e] at u
      nlinarith [Nat.sub_add_cancel hk, Nat.sub_add_cancel mp]
    by_cases few : k ≤ 2
    · interval_cases k <;> rcases cases with rfl|rfl <;> norm_num at eq <;> omega
    have prime : p ∣ k*(2*m+(k-1)) := by rw [← eq]; exact dvd_mul_left _ _
    have hk' : 3 ≤ k := by omega
    have hm' : 3 ≤ 2*m+(k-1) := by omega
    rcases pr.dvd_mul.mp prime with dv|dv
    · have := Nat.le_of_dvd hk dv
      nlinarith
    · have := Nat.le_of_dvd (by omega : 0 < 2*m+(k-1)) dv
      nlinarith

  -- Find the maximal top run by locating the last missing integer below the maximum.
  have peak {s : Finset ℕ} (ne : s.Nonempty) (pos : ∀ i ∈ s, 0 < i) :
      ∃ m x k : ℕ, 0 < k ∧ m ≤ x ∧ m ∈ s ∧
        (∀ i ∈ s, m ≤ i ∧ i < x+k) ∧ x-1 ∉ s ∧ (∀ i, x ≤ i → i < x+k → i ∈ s) := by
    let b := s.max' ne
    have hb : b ∈ s := max'_mem s ne
    let g := (range b).filter fun i => i ∉ s
    have ng : g.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (pos _ hb),fun h => (pos _ h).false⟩⟩
    let j := g.max' ng
    have hj : j < b ∧ j ∉ s := by
      simpa only [g,mem_filter,mem_range] using (max'_mem g ng)
    have top (i : ℕ) (lo : j < i) (hi : i ≤ b) : i ∈ s := by
      obtain rfl|h := hi.eq_or_lt
      · exact hb
      by_contra out
      have : i ∈ g := mem_filter.mpr ⟨mem_range.mpr h,out⟩
      exact lo.not_ge (le_max' g i this)
    refine ⟨s.min' ne,j+1,b-j,by omega,min'_le _ _ (top _ (by omega) (by omega)),
      min'_mem _ _,?_,by simpa using hj.2,?_⟩
    · intro i hi
      have : i ≤ b := le_max' _ _ hi
      exact ⟨min'_le _ _ hi,by omega⟩
    · exact fun i lo hi => top _ lo (by omega)

  -- The least part or the length of that run determines which direction to use.
  have covers {s : Finset ℕ} {p : ℕ} (pr : p.Prime) (large : 7 < p) (hs : s ∈ rows p) :
      ∃ t, move s t ∨ move t s := by
    obtain ⟨pos,su⟩ := in_rows.mp hs
    have ne : s.Nonempty := by
      by_contra! empty
      rw [empty,sum_empty] at su
      omega
    obtain ⟨m,x,k,hk,mx,ms,h,gap,top⟩ := peak ne pos
    have mp := pos _ ms
    have un : (m = k ∨ m = k+1) → x = m → False := by
      intro mk e
      subst x
      have eq : s = Ico m (m+k) := by
        ext i
        rw [mem_Ico]
        exact ⟨h _,fun q => top _ q.1 q.2⟩
      rw [eq] at su
      exact large.not_ge (stair_small pr hk mk su)
    by_cases first : m ≤ k
    · let y := x+k-m
      have my : m < y := by
        by_contra! bad
        apply un (.inl (by omega))
        omega
      let a := s.filter fun i => m < i ∧ i < y
      refine ⟨a ∪ Ico (y+1) (y+m+1),Or.inl ⟨m,y,mp,my,a,fun i hi => (mem_filter.mp hi).2,?_,rfl⟩⟩
      ext i
      simp only [a,mem_insert,mem_union,mem_filter,mem_Ico]
      constructor
      · intro hi
        have := h _ hi
        by_cases e : i = m
        · exact .inl e
        by_cases lo : i < y
        · exact .inr (.inl ⟨hi,by omega,lo⟩)
        exact .inr (.inr ⟨by omega,by omega⟩)
      · rintro (rfl|⟨hi,_⟩|hi)
        · exact ms
        · exact hi
        · exact top _ (by omega) (by omega)
    · have kx : k < x-1 := by
        by_contra! bad
        exact un (.inr (by omega)) (by omega)
      let a := s.filter fun i => i < x
      refine ⟨insert k (a ∪ Ico (x-1) (x-1+k)),Or.inr ⟨k,x-1,hk,kx,a,?_,rfl,?_⟩⟩
      · intro i hi
        obtain ⟨hi,l⟩ := mem_filter.mp hi
        have := h i hi
        have ne : i ≠ x-1 := fun e => gap (e ▸ hi)
        omega
      · ext i
        simp only [a,mem_union,mem_filter,mem_Ico]
        constructor
        · intro hi
          by_cases lo : i < x
          · exact .inl ⟨hi,lo⟩
          have := h i hi
          exact .inr ⟨by omega,by omega⟩
        · rintro (⟨hi,_⟩|hi)
          · exact hi
          · exact top _ (by omega) (by omega)

  -- The two orientations give a fixed-point-free involution modulo two.
  have rows_even {p : ℕ} (pr : p.Prime) (large : 7 < p) : Even (rows p).card := by
    choose f hf using fun s hs => covers pr large (s:=s) hs
    have good (s : Finset ℕ) (hs : s ∈ rows p) : f s hs ∈ rows p := by
      have ss := (in_rows.mp hs).2
      rcases hf s hs with h | h
      · exact in_rows.mpr ⟨(move_sum h).2.2,(move_sum h).1.symm.trans ss⟩
      · exact in_rows.mpr ⟨(move_sum h).2.1,(move_sum h).1.trans ss⟩
    have inv (s : Finset ℕ) (hs : s ∈ rows p) : f (f s hs) (good s hs) = s := by
      rcases hf s hs with h|h <;> rcases hf _ (good s hs) with g|g
      · exact (no_chain h g).elim
      · exact left_unique g h
      · exact right_unique g h
      · exact (no_chain g h).elim
    have fixed (s : Finset ℕ) (hs : s ∈ rows p) : f s hs ≠ s := by
      intro eq
      have k := hf s hs
      rw [eq] at k
      exact k.elim (fun h => no_chain h h) (fun h => no_chain h h)
    have z : ∑ _ ∈ rows p, (1 : ZMod 2) = 0 :=
      sum_involution f (by intros; decide) (fun s hs _ => fixed s hs) good inv
    rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at z
    exact even_iff_two_dvd.mpr z

  have prime_partition_parity {p : ℕ} (pr : p.Prime) (large : 7 < p) :
      Even (Nat.Partition.distincts p).card := by
    rw [of_parts]
    exact rows_even pr large


  -- Deleting parts 1 and 2 loses no information when the total is given.
  have trim_inj (n : ℕ) : Set.InjOn (fun s => s \ ({1,2} : Finset ℕ)) ↑(rows n) := by
    have defect (s : Finset ℕ) (hs : s ∈ rows n) :
        (if 1 ∈ s then 1 else 0) + (if 2 ∈ s then 2 else 0) +
        (s \ ({1,2} : Finset ℕ)).sum id = n := by
      have h := sum_inter_add_sum_sdiff s ({1,2} : Finset ℕ) id
      rw [inter_comm,← sum_ite_mem,(in_rows.mp hs).2] at h
      rw [sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)),sum_singleton] at h
      exact h
    intro s hs t ht same
    change s \ ({1,2} : Finset ℕ) = t \ {1,2} at same
    have a := defect s hs
    rw [same] at a
    have b := defect t ht
    ext i
    by_cases e : i = 1
    · subst i
      split_ifs at a b <;> first | omega | tauto
    by_cases f : i = 2
    · subst i
      split_ifs at a b <;> first | omega | tauto
    have q := Finset.ext_iff.mp same i
    simpa [e,f] using q

  -- Estimate the remaining generating product, using only the factors from 3 onwards.
  have trim_bound (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (le : x ≤ 1) :
      ((rows n).card : ℝ) * x ^ n ≤ Real.exp (∑ i ∈ Icc 3 n, x^i) := by
    let g := fun s => s \ ({1,2} : Finset ℕ)
    have sub : (rows n).image g ⊆ (Icc 3 n).powerset := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      apply mem_powerset.mpr
      intro i hi
      obtain ⟨ins,out⟩ := mem_sdiff.mp hi
      have w := mem_Icc.mp ((mem_powerset.mp (mem_filter.mp hs).1) ins)
      simp only [mem_insert,mem_singleton] at out
      exact mem_Icc.mpr ⟨by omega,w.2⟩
    calc
      _ ≤ ∑ s ∈ (rows n).image g, ∏ i ∈ s, x ^ i := by
        rw [← nsmul_eq_mul, ← sum_const, sum_image (show Set.InjOn g ↑(rows n) from trim_inj n)]
        apply sum_le_sum
        intro s hs
        have e : (g s).sum id ≤ n := by
          rw [← (in_rows.mp hs).2]
          exact sum_le_sum_of_subset sdiff_subset
        exact (pow_le_pow_of_le_one hx le e).trans_eq (prod_pow_eq_pow_sum (g s) id x).symm
      _ ≤ ∑ s ∈ (Icc 3 n).powerset, ∏ i ∈ s, x ^ i :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg (fun _ _ => pow_nonneg hx _))
      _ = ∏ i ∈ Icc 3 n, (x^i + 1) := (prod_add_one _).symm
      _ ≤ _ := by
        rw [Real.exp_sum]
        exact prod_le_prod (fun _ _ => by positivity) (fun i _ => Real.add_one_le_exp _)

  have exp_sum_bound (n k : ℕ) (hk : 0 < k) :
      (∑ i ∈ Icc 1 n, (Real.exp (-(k : ℝ)⁻¹)) ^ i) ≤ k := by
    let t := (k : ℝ)⁻¹
    let x := Real.exp (-t)
    have kr : (0 : ℝ) < k := by exact_mod_cast hk
    have tp : 0 < t := by unfold t; positivity
    have xp : 0 < x := Real.exp_pos _
    have sm : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have lt : x ≤ (k : ℝ) * (1-x) := by
      have b : x * (t + 1) ≤ 1 := by
        calc
          _ ≤ x * Real.exp t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) xp.le
          _ = 1 := by rw [show x = Real.exp (-t) from rfl,←Real.exp_add,neg_add_cancel,Real.exp_zero]
      have i : (k : ℝ) * t = 1 := mul_inv_cancel₀ kr.ne'
      nlinarith [mul_le_mul_of_nonneg_left b kr.le,congrArg (x * ·) i]
    have e : Icc 1 n = Ico 1 (n+1) := by ext; simp
    change (∑ i ∈ Icc 1 n, x ^ i) ≤ k
    rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [pow_add,pow_one,←mul_sum]
    apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
    rw [mul_left_comm,mul_neg_geom_sum]
    nlinarith [pow_nonneg xp.le n]


  -- The two omitted powers save at least three halves in the exponent.
  have tail_bound {n k : ℕ} (large : 100 ≤ n) (hk : 10 ≤ k) :
      (∑ i ∈ Icc 3 n, (Real.exp (-((k : ℝ)+1)⁻¹)) ^ i) ≤ k - (1/2 : ℝ) := by
    let x := Real.exp (-((k : ℝ)+1)⁻¹)
    have e : (∑ i ∈ Icc 1 n, x^i) ≤ (k:ℝ)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one,x] using exp_sum_bound n (k+1) (by omega)
    have split : x + x^2 + (∑ i ∈ Icc 3 n, x^i) = ∑ i ∈ Icc 1 n, x^i := by
      have b : Icc 1 n = Ico 1 (n+1) := by ext; simp
      have c : Icc 3 n = Ico 3 (n+1) := by ext; simp
      have d : Ico 1 3 = ({1,2} : Finset ℕ) := by decide
      rw [b,c,←sum_Ico_consecutive (fun i => x^i) (by decide : (1:ℕ) ≤ 3) (by omega),d]
      simp
    have kr : (10:ℝ) ≤ k := by exact_mod_cast hk
    have low : 9/10 ≤ x := by
      have h : ((k : ℝ)+1)⁻¹ ≤ 1/10 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact (show (9:ℝ)/10 ≤ -((k : ℝ)+1)⁻¹+1 by linarith).trans (Real.add_one_le_exp _)
    change (∑ i ∈ Icc 3 n, x^i) ≤ _
    nlinarith

  have small_exp : Real.exp (2+1/20) < 8 := by
    have h : Real.exp 2 < 15/2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos 1,Real.exp_one_lt_d9]
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/20))) (Real.exp_pos (1/20)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at b
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (1/20)]

  have cube_bound (n : ℕ) (large : 100 ≤ n) :
      (Nat.Partition.distincts n).card < (2^n.sqrt)^3 := by
    rw [of_parts]
    let k := n.sqrt
    have hk : 10 ≤ k := Nat.le_sqrt.mpr large
    have kr : (10:ℝ) ≤ k := by exact_mod_cast hk
    have nr : (n:ℝ) ≤ ((k:ℝ)+1)*((k:ℝ)+1) := by
      exact_mod_cast (Nat.lt_succ_sqrt n).le
    have a := (trim_bound n (Real.exp (-((k:ℝ)+1)⁻¹)) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
      (Real.exp_le_exp.mpr (tail_bound large hk))
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,←div_eq_mul_inv] at a
    have e : (n:ℝ)*((k:ℝ)+1)⁻¹ ≤ (k:ℝ)+1 := by
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr nr
    have h : ((rows n).card : ℝ) < ((2:ℝ)^k)^3 := by
      calc
        _ ≤ Real.exp (k - (1/2:ℝ)) * Real.exp ((n:ℝ)*((k:ℝ)+1)⁻¹) :=
          (div_le_iff₀ (Real.exp_pos _)).mp a
        _ ≤ (Real.exp (2+1/20))^k := by
          rw [←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
          linarith
        _ < (8:ℝ)^k := pow_lt_pow_left₀ small_exp (Real.exp_pos _).le (by omega)
        _ = _ := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    exact_mod_cast h

  -- Complete any subset of the first m positive parts with one larger summand.
  have lower_pow {n m : ℕ} (hm : (m+1)*m + 2*m < 2*n) :
      2^m ≤ (Nat.Partition.distincts n).card := by
    let b := (Icc 1 m).powerset
    have sz : b.card = 2^m := by simp [b,card_powerset,Nat.card_Icc]
    have sub (s : Finset ℕ) (hs : s ∈ b) : s ⊆ Icc 1 m := mem_powerset.mp hs
    have gap (s : Finset ℕ) (hs : s ∈ b) : s.sum id + m < n := by
      have w : s ⊆ range (m+1) := fun i hi => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Icc.mp (sub _ hs hi)).2)
      have le := sum_le_sum_of_subset (f := id) w
      have t := sum_range_id_mul_two (m+1)
      rw [Nat.add_sub_cancel] at t
      simp only [id] at le ⊢
      omega
    let f (s : Finset ℕ) := insert (n - s.sum id) s
    have old (s : Finset ℕ) (hs : s ∈ b) : (f s).filter (· ≤ m) = s := by
      ext i
      have g := gap _ hs
      simp only [f,mem_filter,mem_insert]
      refine ⟨fun h => ?_,fun hi => ⟨.inr hi,(mem_Icc.mp (sub _ hs hi)).2⟩⟩
      exact h.1.resolve_left (by omega)
    rw [of_parts,←sz]
    apply card_le_card_of_injOn f
    · intro s hs
      have g := gap _ hs
      apply in_rows.mpr
      constructor
      · intro i hi
        rcases mem_insert.mp hi with e|e
        · omega
        · exact (mem_Icc.mp (sub _ hs e)).1
      · have fresh : n - s.sum id ∉ s := fun h => by
          have := (mem_Icc.mp (sub _ hs h)).2
          omega
        unfold f
        rw [sum_insert fresh,id_eq]
        exact Nat.sub_add_cancel (show s.sum id ≤ n by omega)
    · intro s hs t ht e
      rw [← old s hs,← old t ht,e]

  have lower_shift (n : ℕ) (large : 100 ≤ n) :
      2^(n.sqrt+1) ≤ (Nat.Partition.distincts n).card - 1 := by
    have h : 10 ≤ n.sqrt := Nat.le_sqrt.mpr large
    have s := lower_pow (n := n) (m := n.sqrt+1+1) (by nlinarith [Nat.sqrt_le n])
    rw [pow_succ] at s
    have pos : 0 < 2^(n.sqrt+1) := by positivity
    omega
  exact ⟨fun _ hp h => prime_partition_parity hp h,
    fun n h => ⟨lower_shift n h,cube_bound n h⟩⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3000 in
theorem main : H1 → H2 → OMA.R_oeis_a234647_R1.H2 := by
  intro h1 h2
  let pairWeight (d : ℕ × ℕ) : ℝ :=
    (vonMangoldt d.1 / Real.log d.1) * (vonMangoldt d.2 / Real.log d.2)

  let pairs (m y : ℕ) :=
    m.divisorsAntidiagonal.filter (fun d => y ≤ d.1 ∧ d.1 ≤ d.2)

  have pairWeight_nonneg (d : ℕ × ℕ) : 0 ≤ pairWeight d :=
    mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _))
      (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _))

  -- Bound a pair's weight times log of the product by its two Mangoldt contributions.
  have pair_term (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
      pairWeight (a,b) * Real.log (↑(a*b : ℕ)) ≤ vonMangoldt a + vonMangoldt b := by
    have h : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
    have g : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
    have xa : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have xb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have wa : vonMangoldt a / Real.log a ≤ 1 := (div_le_one h).mpr vonMangoldt_le_log
    have wb : vonMangoldt b / Real.log b ≤ 1 := (div_le_one g).mpr vonMangoldt_le_log
    have pa : 0 ≤ vonMangoldt a / Real.log a := div_nonneg vonMangoldt_nonneg h.le
    have pb : 0 ≤ vonMangoldt b / Real.log b := div_nonneg vonMangoldt_nonneg g.le
    rw [Nat.cast_mul,Real.log_mul xa.ne' xb.ne',mul_add]
    apply add_le_add
    · apply (le_div_iff₀ h).mp
      exact mul_le_of_le_one_right pa wb
    · apply (le_div_iff₀ g).mp
      exact mul_le_of_le_one_left pb wa

  -- Charge disjoint divisors. On the diagonal charge the square itself for the second copy.
  have pair_sum_le {m y : ℕ} (hy : 1 < y) (hm : 1 < m) :
      ∑ d ∈ pairs m y, pairWeight d ≤ 1 := by
    let D := pairs m y
    let g (d : ℕ × ℕ) := if d.1=d.2 then m else d.2
    have h (d : ℕ × ℕ) (hd : d ∈ D) :
        1 < d.1 ∧ d.1 ≤ d.2 ∧ d.1*d.2 = m := by
      obtain ⟨a,b,c⟩ := mem_filter.mp hd
      exact ⟨hy.trans_le b,c,(Nat.mem_divisorsAntidiagonal.mp a).1⟩
    have eqfst (a b : ℕ × ℕ) (ha : a ∈ D) (hb : b ∈ D) (e : a.1=b.1) : a=b := by
      refine Prod.ext e (Nat.mul_left_cancel (show 0 < b.1 by have := (h _ hb).1; omega) ?_)
      rw [←e,(h _ ha).2.2,e,(h _ hb).2.2]
    have leftover (d : ℕ × ℕ) (hd : d ∈ D) :
        d.2 < m ∧ d.2 ≤ g d ∧ vonMangoldt (g d) = vonMangoldt d.2 := by
      obtain ⟨ha,ab,eq⟩ := h d hd
      have sm : d.2 < m := by nlinarith
      refine ⟨sm,?_⟩
      unfold g
      split
      · rename_i e
        refine ⟨sm.le,?_⟩
        rw [←eq,e,←sq,vonMangoldt_apply_pow (by decide)]
      · exact ⟨le_rfl,rfl⟩
    have bs : Set.InjOn Prod.fst ↑D := fun a ha b hb => eqfst _ _ ha hb
    have gs : Set.InjOn g ↑D := by
      intro a ha b hb eq
      have hb' := leftover _ hb
      have ha' := leftover _ ha
      have sa := h _ ha
      have sb := h _ hb
      simp only [g] at eq
      split_ifs at eq with x z
      · apply eqfst _ _ ha hb
        nlinarith
      · omega
      · omega
      · refine Prod.ext (Nat.mul_right_cancel (by omega : 0 < b.2) ?_) eq
        rw [←eq,sa.2.2,eq,sb.2.2]
    have sep : Disjoint (D.image Prod.fst) (D.image g) := by
      rw [disjoint_left]
      intro i ia ib
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ia
      obtain ⟨b,hb,eq⟩ := mem_image.mp ib
      obtain ⟨_,al,ax⟩ := h a ha
      obtain ⟨_,bl,bx⟩ := h b hb
      have w := leftover _ ha
      have u := leftover _ hb
      unfold g at eq
      split at eq
      · omega
      · rename_i ne
        have bad : b.1*b.2 < a.1*a.2 := by
          rw [←eq] at al ⊢
          exact (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne bl ne) (by omega)).trans_le
            (Nat.mul_le_mul_left _ al)
        exact (ne_of_lt bad) (bx.trans ax.symm)
    have sub : D.image Prod.fst ∪ D.image g ⊆ m.divisors := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        exact Nat.mem_divisors.mpr ⟨⟨a.2,(h _ ha).2.2.symm⟩,by omega⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
        unfold g
        split
        · exact dvd_refl _
        · exact ⟨b.1,by rw [mul_comm,(h _ hb).2.2]⟩
    apply le_of_mul_le_mul_right _ (Real.log_pos (by exact_mod_cast hm : (1:ℝ) < m))
    rw [one_mul,sum_mul]
    calc
      _ ≤ ∑ d ∈ D, (vonMangoldt d.1 + vonMangoldt (g d)) := by
        apply sum_le_sum
        intro d hd
        have x := h d hd
        have b := pair_term d.1 d.2 x.1 (x.1.trans_le x.2.1)
        rw [x.2.2] at b
        rw [(leftover _ hd).2.2]
        exact b
      _ = ∑ i ∈ D.image Prod.fst ∪ D.image g, vonMangoldt i := by
        rw [sum_add_distrib,sum_union sep,sum_image bs,sum_image gs]
      _ ≤ ∑ i ∈ m.divisors, vonMangoldt i :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
      _ = _ := vonMangoldt_sum

  let small (r : ℕ) := 2^(2*r.sqrt/3)
  let limY (r : ℕ) := 2^r.sqrt
  let band (N : ℕ) := (Icc 100 N).filter Nat.Prime
  let pool (q : ℕ → ℕ) (N : ℕ) := (band N).filter fun r =>
    ∀ d ∈ Ico 3 (small r), d.Prime → ¬ d ∣ q r - 1
  let mid (q : ℕ → ℕ) (r : ℕ) :=
    ((Ico (small r) (limY r)).filter fun d => d.Prime ∧ d ∣ q r - 1).card
  let largeWeight (q : ℕ → ℕ) (r : ℕ) : ℝ := ∑ d ∈ pairs (q r-1) (limY r), pairWeight d

  have limits {r : ℕ} (large : 100 ≤ r) : 2 < small r ∧ 1 < limY r := by
    have le : 10 ≤ r.sqrt := Nat.le_sqrt.mpr large
    unfold small limY
    exact ⟨lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega)),
      one_lt_pow₀ (by decide) (by omega)⟩

  let mediumWeight (q : ℕ → ℕ) (r : ℕ) : ℝ := (mid q r : ℝ) * (5 - (mid q r : ℝ)) / 4

  -- Five distinct primes in the middle range would give a product at least Y cubed.
  have bounded_mid {q : ℕ → ℕ} {r : ℕ} (large : 100 ≤ r)
      (lo : 2 ≤ q r - 1) (hi : q r - 1 < (limY r)^3) : mid q r ≤ 4 := by
    let T := (Ico (small r) (limY r)).filter fun d => d.Prime ∧ d ∣ q r - 1
    have sub : T ⊆ (q r - 1).primeFactors := by
      intro p hp
      obtain ⟨_,pr,dv⟩ := mem_filter.mp hp
      exact pr.mem_primeFactors dv (by omega)
    have div : (∏ p ∈ T, p) ∣ q r - 1 :=
      (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
    have a : small r ^ T.card ≤ ∏ p ∈ T, p := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1)
    have y : limY r ^ 3 ≤ small r ^ 5 := by
      have k : 10 ≤ r.sqrt := Nat.le_sqrt.mpr large
      unfold limY small
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have lt := (a.trans (Nat.le_of_dvd (by omega) div)).trans_lt (hi.trans_le y)
    change T.card ≤ 4
    by_contra! h
    have pos := (limits large).1
    exact lt.not_ge (Nat.pow_le_pow_right (by omega) h)

  -- For L from one through four, subtracting half the pair count still covers a hit.
  have weight_bounds {q : ℕ → ℕ} {r : ℕ} (bound : mid q r ≤ 4) :
      0 ≤ mediumWeight q r ∧ (0 < mid q r → 1 ≤ mediumWeight q r) := by
    unfold mediumWeight
    have x : (mid q r:ℝ) ≤ 4 := by exact_mod_cast bound
    constructor
    · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
    intro h
    have l : (1:ℝ) ≤ mid q r := by exact_mod_cast (show 1 ≤ mid q r from h)
    nlinarith

  have large_nonneg (q : ℕ → ℕ) (r : ℕ) : 0 ≤ largeWeight q r :=
    sum_nonneg fun _ _ => pairWeight_nonneg _

  -- For two large primes the normalized sum is exactly one, also for a square.
  have large_pair {q : ℕ → ℕ} {r a b : ℕ} (large : 100 ≤ r) (pa : a.Prime) (pb : b.Prime)
      (ya : limY r ≤ a) (ab : a ≤ b) (eq : a*b = q r-1) : largeWeight q r = 1 := by
    have z : 1 < q r-1 := by rw [←eq]; nlinarith [pa.two_le,pb.two_le]
    apply le_antisymm (pair_sum_le (limits large).2 z)
    have mem : (a,b) ∈ pairs (q r-1) (limY r) :=
      mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨eq,by omega⟩,ya,ab⟩
    have w (p : ℕ) (hp : p.Prime) : vonMangoldt p / Real.log p = 1 := by
      rw [vonMangoldt_apply_prime hp,div_self (Real.log_pos (by exact_mod_cast hp.one_lt)).ne']
    have e : pairWeight (a,b) = 1 := by
      change vonMangoldt a / Real.log a * (vonMangoldt b / Real.log b) = 1
      rw [w a pa,w b pb,one_mul]
    exact e.symm.le.trans (single_le_sum (f:=pairWeight) (fun _ _ => pairWeight_nonneg _) mem)

  -- A surviving composite either has a medium divisor or uses the two-prime bound.
  have charge {q : ℕ → ℕ} {r N : ℕ} (s : r ∈ pool q N) (even : Even (q r))
      (lower : 2 ≤ q r-1) (upper : q r-1 < (limY r)^3) (comp : ¬ (q r-1).Prime) :
      (1:ℝ) ≤ mediumWeight q r + largeWeight q r := by
    obtain ⟨mem,avoid⟩ := mem_filter.mp s
    have large : 100 ≤ r := (mem_Icc.mp (mem_filter.mp mem).1).1
    have cost := weight_bounds (bounded_mid large lower upper)
    by_cases pos : 0 < mid q r
    · have l := cost.2 pos
      exact l.trans (le_add_of_nonneg_right (large_nonneg q r))
    have free (p : ℕ) (pr : p.Prime) (div : p ∣ q r-1) : limY r ≤ p := by
      have odd : 3 ≤ p := by
        have := pr.two_le
        rw [Nat.even_iff] at even
        by_contra! h
        have e : p=2 := by omega
        rw [e] at div
        omega
      have lo : small r ≤ p := le_of_not_gt (fun h => avoid p (mem_Ico.mpr ⟨odd,h⟩) pr div)
      exact le_of_not_gt (fun h => pos (card_pos.mpr
        ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,h⟩,pr,div⟩⟩))
    obtain ⟨a,b,pa,pb,ya,ab,eq⟩ := break_two lower upper free comp
    rw [large_pair large pa pb ya ab eq]
    exact le_add_of_nonneg_left cost.1

  -- Sum the pointwise inequality. All pair weights off the filtered set are nonnegative.
  have count_bound (q : ℕ → ℕ)
      (par : ∀ r : ℕ, r.Prime → 7 < r → Even (q r))
      (lo : ∀ r : ℕ, 100 ≤ r → 2 ≤ q r-1)
      (hi : ∀ r : ℕ, 100 ≤ r → q r-1 < (limY r)^3) (N : ℕ) :
      ((pool q N).card : ℝ) ≤
        ((pool q N).filter fun r => (q r-1).Prime).card +
        (∑ r ∈ pool q N, mediumWeight q r) + ∑ r ∈ band N, largeWeight q r := by
    have h (r : ℕ) (hr : r ∈ pool q N) :
        (1:ℝ) ≤ (if (q r - 1).Prime then (1:ℝ) else 0) + mediumWeight q r + largeWeight q r := by
      obtain ⟨big,prime⟩ := mem_filter.mp (mem_filter.mp hr).1
      have bottom := (mem_Icc.mp big).1
      by_cases pp : (q r-1).Prime
      · rw [if_pos pp]
        linarith [large_nonneg q r, (weight_bounds (bounded_mid bottom (lo r bottom) (hi r bottom))).1]
      · rw [if_neg pp,zero_add]
        exact charge hr (par _ prime (by omega)) (lo _ bottom) (hi _ bottom) pp
    have all := sum_le_sum h
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,sum_boole] at all
    exact all.trans (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => large_nonneg _ _)))

  -- If only finitely many witnesses exist, the discrepancy in H1 is bounded above.
  have finish_count (q : ℕ → ℕ)
      (par : ∀ r : ℕ, r.Prime → 7 < r → Even (q r))
      (lo : ∀ r : ℕ, 100 ≤ r → 2 ≤ q r-1)
      (hi : ∀ r : ℕ, 100 ≤ r → q r-1 < (limY r)^3)
      (medium : ∀ K : ℝ, ∃ N : ℕ, K + 2 * (∑ r ∈ pool q N, mediumWeight q r) < (pool q N).card)
      (large : ∃ C : ℝ, ∀ N : ℕ, 2 * (∑ r ∈ band N, largeWeight q r) ≤ (pool q N).card + C) :
      Set.Infinite {r : ℕ | r.Prime ∧ (q r - 1).Prime} := by
    intro finite
    obtain ⟨C,hC⟩ := large
    obtain ⟨N,hN⟩ := medium (C + 2 * finite.toFinset.card)
    have bound := count_bound q par lo hi N
    have sub : ((pool q N).filter fun r => (q r - 1).Prime) ⊆ finite.toFinset := by
      intro r hr
      obtain ⟨m,prime⟩ := mem_filter.mp hr
      exact finite.mem_toFinset.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).2,prime⟩
    have le := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
    linarith [hC N]

  obtain ⟨parity,est⟩ := partition_estimates
  refine finish_count (fun n => (Nat.Partition.distincts n).card) parity ?_ ?_ h1 h2
  · intro r h
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r.sqrt+1 by omega)).trans (est r h).1
  · intro r h
    exact (Nat.sub_le _ _).trans_lt (est r h).2

end OMA.R_oeis_a234647_R1_H2_R1
