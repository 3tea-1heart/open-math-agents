import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H2_R1

-- Step g-ip-proximity-delta-minus-1.R2.H2.R1.H1: hypothesis H1 of reduction g-ip-proximity-delta-minus-1.R2.H2.R1
-- Credit: @djinyus
-- One equation: an atom a of the kernel monoid is an average of two-column circuits.
-- Write a as a list Lp of columns with positive entry and a list Ln of columns with
-- negative entry, both of total weight T. The residues modulo T of the differences of
-- partial sums are pairwise distinct, so |Lp| * |Ln| ≤ T.

open OMA.S_g_ip_proximity_delta_minus_1

theorem gip_sum_nonneg {ι : Type} (f : ι → ℤ) (L : List ι) (h : ∀ i ∈ L, 0 < f i) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons]; omega

theorem gip_sum_pos {ι : Type} (f : ι → ℤ) (L : List ι) (h : ∀ i ∈ L, 0 < f i) (hne : L ≠ []) :
    0 < (L.map f).sum := by
  cases L with
  | nil => exact absurd rfl hne
  | cons x l =>
    have h1 := h x (by simp)
    have h2 := gip_sum_nonneg f l (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons]; omega

theorem gip_interval {ι : Type} (f : ι → ℤ) (L : List ι) (h : ∀ i ∈ L, 0 < f i) (k' k : ℕ)
    (hk' : k' ≤ k) (hk : k ≤ L.length) :
    (0 ≤ ((L.take k).map f).sum - ((L.take k').map f).sum) ∧
    (k' < k → 0 < ((L.take k).map f).sum - ((L.take k').map f).sum) ∧
    (∃ I : List ι, I.Sublist L ∧
      (I.map f).sum = ((L.take k).map f).sum - ((L.take k').map f).sum) ∧
    (∃ C : List ι, C.Sublist L ∧
      (C.map f).sum = (L.map f).sum - (((L.take k).map f).sum - ((L.take k').map f).sum)) := by
  have e1 : L.take k' ++ (L.take k).drop k' = L.take k := by
    have := List.take_append_drop k' (L.take k)
    rwa [List.take_take, min_eq_left hk'] at this
  have e2 : L.take k ++ L.drop k = L := List.take_append_drop k L
  have s1 : ((L.take k).map f).sum =
      ((L.take k').map f).sum + (((L.take k).drop k').map f).sum := by
    rw [← List.sum_append, ← List.map_append, e1]
  have s2 : (L.map f).sum = ((L.take k).map f).sum + ((L.drop k).map f).sum := by
    rw [← List.sum_append, ← List.map_append, e2]
  have sub1 : ((L.take k).drop k').Sublist L :=
    (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have pos1 : ∀ i ∈ (L.take k).drop k', 0 < f i := fun i hi => h i (sub1.subset hi)
  refine ⟨?_, ?_, ⟨_, sub1, by omega⟩, ⟨L.take k' ++ L.drop k, ?_, ?_⟩⟩
  · have := gip_sum_nonneg f _ pos1; omega
  · intro hlt
    have hlen : ((L.take k).drop k').length = k - k' := by
      rw [List.length_drop, List.length_take, min_eq_left hk]
    have hne : (L.take k).drop k' ≠ [] := by
      intro h0
      rw [h0] at hlen
      simp at hlen
      omega
    have := gip_sum_pos f _ pos1 hne; omega
  · have : (L.take k' ++ L.drop k).Sublist (L.take k' ++ L.drop k') :=
      List.Sublist.append (List.Sublist.refl _) (List.drop_sublist_drop_left L hk')
    rwa [List.take_append_drop] at this
  · simp only [List.map_append, List.sum_append]; omega

theorem gip_bounds {ι : Type} (f : ι → ℤ) (L : List ι) (h : ∀ i ∈ L, 0 < f i) (k : ℕ)
    (hk : k < L.length) :
    0 ≤ ((L.take k).map f).sum ∧ ((L.take k).map f).sum < (L.map f).sum := by
  obtain ⟨_, b2, _, _⟩ := gip_interval f L h k L.length hk.le le_rfl
  have b2' := b2 hk
  rw [List.take_length] at b2'
  have c := gip_sum_nonneg f (L.take k) (fun i hi => h i ((List.take_sublist _ _).subset hi))
  exact ⟨c, by omega⟩

theorem gip_core {ι : Type} (f g : ι → ℤ) (Lp Ln : List ι) (T : ℤ)
    (hp : ∀ i ∈ Lp, 0 < f i) (hn : ∀ i ∈ Ln, 0 < g i)
    (hTp : (Lp.map f).sum = T) (hTn : (Ln.map g).sum = T)
    (prim : ∀ P N : List ι, P.Sublist Lp → N.Sublist Ln → (P.map f).sum = (N.map g).sum →
      (P.map f).sum = 0 ∨ (P.map f).sum = T)
    (k k' l l' : ℕ) (hkk : k' ≤ k) (hk : k < Lp.length) (hl : l < Ln.length)
    (hl' : l' < Ln.length) (m : ℤ)
    (hm : (((Lp.take k).map f).sum - ((Ln.take l).map g).sum) -
      (((Lp.take k').map f).sum - ((Ln.take l').map g).sum) = T * m) :
    k = k' ∧ l = l' := by
  obtain ⟨a1, a2, ⟨I, hI, hIs⟩, _⟩ := gip_interval f Lp hp k' k hkk hk.le
  obtain ⟨p1, p2⟩ := gip_bounds f Lp hp k hk
  obtain ⟨p3, p4⟩ := gip_bounds f Lp hp k' (by omega)
  obtain ⟨q1, q2⟩ := gip_bounds g Ln hn l hl
  obtain ⟨q3, q4⟩ := gip_bounds g Ln hn l' hl'
  rw [hTp] at p2 p4
  rw [hTn] at q2 q4
  have hT : 0 < T := by omega
  have hm1 : m < 2 := by nlinarith
  have hm2 : -2 < m := by nlinarith
  have hm3 : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases le_total l' l with hll | hll
  · obtain ⟨j1, j2, ⟨J, hJ, hJs⟩, _⟩ := gip_interval g Ln hn l' l hll hl.le
    rcases hm3 with rfl | rfl | rfl
    · exfalso; omega
    · have hprim := prim I J hI hJ (by omega)
      have hd : ((Lp.take k).map f).sum - ((Lp.take k').map f).sum = 0 := by omega
      constructor
      · by_contra hne
        have := a2 (by omega); omega
      · by_contra hne
        have := j2 (by omega); omega
    · exfalso; omega
  · obtain ⟨j1, j2, _, ⟨C, hC, hCs⟩⟩ := gip_interval g Ln hn l l' hll hl'.le
    rw [hTn] at hCs
    rcases hm3 with rfl | rfl | rfl
    · exfalso; omega
    · have hd : ((Lp.take k).map f).sum - ((Lp.take k').map f).sum = 0 := by omega
      constructor
      · by_contra hne
        have := a2 (by omega); omega
      · by_contra hne
        have := j2 (by omega); omega
    · exfalso
      have hprim := prim I C hI hC (by omega)
      omega

theorem gip_card {ι : Type} (f g : ι → ℤ) (Lp Ln : List ι) (T : ℤ)
    (hp : ∀ i ∈ Lp, 0 < f i) (hn : ∀ i ∈ Ln, 0 < g i)
    (hTp : (Lp.map f).sum = T) (hTn : (Ln.map g).sum = T)
    (prim : ∀ P N : List ι, P.Sublist Lp → N.Sublist Ln → (P.map f).sum = (N.map g).sum →
      (P.map f).sum = 0 ∨ (P.map f).sum = T) :
    (Lp.length : ℤ) * (Ln.length : ℤ) ≤ T := by
  by_cases h0 : Lp.length = 0
  · have := gip_sum_nonneg f Lp hp
    rw [h0]; simp; omega
  have hT : 0 < T := by
    have := gip_bounds f Lp hp 0 (by omega)
    omega
  have hmaps : ∀ x ∈ Finset.range Lp.length ×ˢ Finset.range Ln.length,
      ((((Lp.take x.1).map f).sum - ((Ln.take x.2).map g).sum) % T).toNat ∈
        Finset.range T.toNat := by
    intro x _
    have h1 := Int.emod_nonneg (((Lp.take x.1).map f).sum - ((Ln.take x.2).map g).sum) hT.ne'
    have h2 := Int.emod_lt_of_pos (((Lp.take x.1).map f).sum - ((Ln.take x.2).map g).sum) hT
    rw [Finset.mem_range]; omega
  have hinj : Set.InjOn
      (fun x : ℕ × ℕ => ((((Lp.take x.1).map f).sum - ((Ln.take x.2).map g).sum) % T).toNat)
      (Finset.range Lp.length ×ˢ Finset.range Ln.length : Finset (ℕ × ℕ)) := by
    rintro ⟨k, l⟩ hx ⟨k', l'⟩ hy hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hy
    have h1 := Int.emod_nonneg (((Lp.take k).map f).sum - ((Ln.take l).map g).sum) hT.ne'
    have h2 := Int.emod_nonneg (((Lp.take k').map f).sum - ((Ln.take l').map g).sum) hT.ne'
    have e : (((Lp.take k).map f).sum - ((Ln.take l).map g).sum) % T =
        (((Lp.take k').map f).sum - ((Ln.take l').map g).sum) % T := by
      simp only at hxy
      omega
    obtain ⟨m, hm⟩ := Int.ModEq.dvd (Eq.symm e)
    rcases le_total k' k with hkk | hkk
    · obtain ⟨r1, r2⟩ := gip_core f g Lp Ln T hp hn hTp hTn prim k k' l l' hkk hx.1 hx.2 hy.2 m hm
      rw [r1, r2]
    · obtain ⟨r1, r2⟩ := gip_core f g Lp Ln T hp hn hTp hTn prim k' k l' l hkk hy.1 hy.2 hx.2 (-m)
        (by rw [mul_neg, ← hm]; ring)
      rw [r1, r2]
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range] at hc
  have h3 : ((Lp.length * Ln.length : ℕ) : ℤ) ≤ (T.toNat : ℤ) := by exact_mod_cast hc
  rw [Int.toNat_of_nonneg hT.le] at h3
  push_cast at h3
  exact h3

theorem gip_sum_count {s : ℕ} (g : Fin s → ℤ) (L : List (Fin s)) :
    (L.map g).sum = ∑ j, g j * (L.count j : ℤ) := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have key : ∀ j, g j * ((x :: l).count j : ℤ) =
        g j * (l.count j : ℤ) + (if j = x then g x else 0) := by
      intro j
      by_cases hj : j = x
      · subst hj; simp [mul_add]
      · have hx : x ≠ j := fun h => hj h.symm
        simp [List.count_cons, hj, hx]
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

theorem gip_list {s : ℕ} (n : Fin s → ℕ) : ∃ L : List (Fin s), ∀ j, L.count j = n j := by
  refine ⟨(Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm n)).toList, fun j => ?_⟩
  rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  rfl

theorem gip_sum_lin {ι : Type} (L : List ι) (x y : ℤ) (g h : ι → ℤ) :
    (L.map fun j => x * g j + h j * y).sum = x * (L.map g).sum + (L.map h).sum * y := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem gip_sum_le {ι : Type} (L : List ι) (t : ι → ℤ) (M : ℤ) (h : ∀ i ∈ L, t i ≤ M) :
    (L.map t).sum ≤ (L.length : ℤ) * M := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h3 : ((l.length : ℤ) + 1) * M = (l.length : ℤ) * M + M := by ring
    omega

theorem gip_row {s : ℕ} (b c a : Fin s → ℤ) (hker : ∑ j, b j * a j = 0) (ha : ∀ j, 0 ≤ a j)
    (hne : a ≠ 0)
    (hat : ∀ y : Fin s → ℤ, (∑ j, b j * y j = 0) → (∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hsupp : ∀ j, a j ≠ 0 → b j ≠ 0) (hpos : 0 < ∑ j, c j * a j) :
    ∃ i j, ∑ k, c k * a k ≤ c i * (-b j) + c j * b i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ : ∃ m, ∑ k, c k * a k = m := ⟨_, rfl⟩
  rw [hm] at hcon hpos
  obtain ⟨Lp, hLp⟩ := gip_list (fun j => if 0 < b j then (a j).toNat else 0)
  obtain ⟨Ln, hLn⟩ := gip_list (fun j => if b j < 0 then (a j).toNat else 0)
  have hsplit : ∀ j, a j = (Lp.count j : ℤ) + (Ln.count j : ℤ) := by
    intro j
    rw [hLp, hLn]
    have h1 := ha j
    have h2 := hsupp j
    rcases lt_trichotomy (b j) 0 with h | h | h
    · have h' : ¬ 0 < b j := by omega
      simp only [if_pos h, if_neg h']; omega
    · have h3 : a j = 0 := by
        by_contra h3; exact h2 h3 h
      have h' : ¬ 0 < b j := by omega
      have h'' : ¬ b j < 0 := by omega
      simp only [if_neg h', if_neg h'']; omega
    · have h' : ¬ b j < 0 := by omega
      simp only [if_pos h, if_neg h']; omega
  have hmemp : ∀ i ∈ Lp, 0 < b i := by
    intro i hi
    have h1 := List.count_pos_iff.2 hi
    rw [hLp] at h1
    by_contra h
    simp only [if_neg h] at h1
    omega
  have hmemn : ∀ i ∈ Ln, 0 < -b i := by
    intro i hi
    have h1 := List.count_pos_iff.2 hi
    rw [hLn] at h1
    by_contra h
    have h' : ¬ b i < 0 := by omega
    simp only [if_neg h'] at h1
    omega
  obtain ⟨T, hT⟩ : ∃ T, (Lp.map b).sum = T := ⟨_, rfl⟩
  have eP := gip_sum_count b Lp
  have eN := gip_sum_count (fun j => -b j) Ln
  simp only [neg_mul, Finset.sum_neg_distrib] at eN
  have hkers : ∑ j, b j * a j =
      ∑ j, b j * (Lp.count j : ℤ) + ∑ j, b j * (Ln.count j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit j]; ring
  have hTn : (Ln.map fun j => -b j).sum = T := by omega
  have prim : ∀ P N : List (Fin s), P.Sublist Lp → N.Sublist Ln →
      (P.map b).sum = (N.map fun j => -b j).sum → (P.map b).sum = 0 ∨ (P.map b).sum = T := by
    intro P N hP hN hs
    have cP := fun j => hP.count_le j
    have cN := fun j => hN.count_le j
    have e1 := gip_sum_count b P
    have e2 := gip_sum_count (fun j => -b j) N
    simp only [neg_mul, Finset.sum_neg_distrib] at e2
    have hk : ∑ j, b j * ((P.count j : ℤ) + (N.count j : ℤ)) = 0 := by
      simp only [mul_add, Finset.sum_add_distrib]; omega
    have hb : ∀ j, 0 ≤ (P.count j : ℤ) + (N.count j : ℤ) ∧
        (P.count j : ℤ) + (N.count j : ℤ) ≤ a j := by
      intro j
      have h2 := hsplit j
      have h3 := cP j
      have h4 := cN j
      constructor <;> omega
    rcases hat (fun j => (P.count j : ℤ) + (N.count j : ℤ)) hk hb with hy | hy
    · left
      rw [e1]
      apply Finset.sum_eq_zero
      intro j _
      have h5 := congrFun hy j
      simp only [Pi.zero_apply] at h5
      have h6 : (P.count j : ℤ) = 0 := by omega
      rw [h6, mul_zero]
    · right
      rw [e1, ← hT, eP]
      apply Finset.sum_congr rfl
      intro j _
      have h5 : (P.count j : ℤ) + (N.count j : ℤ) = a j := congrFun hy j
      have h2 := hsplit j
      have h3 := cP j
      have h4 := cN j
      have h6 : (P.count j : ℤ) = (Lp.count j : ℤ) := by omega
      rw [h6]
  have hcard := gip_card b (fun j => -b j) Lp Ln T hmemp hmemn hT hTn prim
  have hTpos : 0 < T := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    simp only [Pi.zero_apply] at hj
    have h2 := hsplit j
    by_cases hc : Lp.count j = 0
    · have h3 : 0 < Ln.count j := by omega
      have hmem := List.count_pos_iff.1 h3
      have h4 := gip_sum_pos (fun j => -b j) Ln hmemn (List.ne_nil_of_mem hmem)
      rw [hTn] at h4; exact h4
    · have hmem := List.count_pos_iff.1 (Nat.pos_of_ne_zero hc)
      have h4 := gip_sum_pos b Lp hmemp (List.ne_nil_of_mem hmem)
      rw [hT] at h4; exact h4
  have hCA : m = (Lp.map c).sum + (Ln.map c).sum := by
    rw [← hm, gip_sum_count c Lp, gip_sum_count c Ln, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit j]; ring
  have hinner : ∀ i ∈ Lp, T * c i + b i * (Ln.map c).sum ≤ (Ln.length : ℤ) * (m - 1) := by
    intro i _
    have h1 := gip_sum_le Ln (fun j => c i * (-b j) + c j * b i) (m - 1)
      (fun j _ => by have := hcon i j; omega)
    have h2 := gip_sum_lin Ln (c i) (b i) (fun j => -b j) c
    rw [hTn] at h2
    linarith
  have houter := gip_sum_le Lp (fun i => T * c i + b i * (Ln.map c).sum)
    ((Ln.length : ℤ) * (m - 1)) hinner
  have h3 := gip_sum_lin Lp T ((Ln.map c).sum) c b
  rw [hT] at h3
  have h4 : (Lp.length : ℤ) * ((Ln.length : ℤ) * (m - 1)) ≤ T * (m - 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by omega)
  have h5 : T * m = T * (Lp.map c).sum + T * (Ln.map c).sum := by rw [hCA]; ring
  nlinarith

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H1 := by
  intro r s B c hr hex A a hA hpos
  obtain ⟨hker, hnn, hne, hat⟩ := hA
  have hunit : ∀ j, 0 < a j → (∀ i, B i j = 0) → a = Pi.single j 1 := by
    intro j hj hB
    have hk : ∀ i, ∑ k, B i k * (Pi.single j 1 : Fin s → ℤ) k = 0 := by
      intro i
      simp [Pi.single_apply, hB i]
    have hb : ∀ k, 0 ≤ (Pi.single j 1 : Fin s → ℤ) k ∧ (Pi.single j 1 : Fin s → ℤ) k ≤ a k := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · have := hnn k
        simp [hkj]; exact this
    rcases hat (Pi.single j 1) ⟨hk, hb⟩ with h | h
    · exact absurd (congrFun h j) (by simp)
    · exact h.symm
  have hdot : ∀ j, a = Pi.single j 1 → c ⬝ᵥ a = c j := by
    intro j h
    rw [h]
    simp [dotProduct, Pi.single_apply]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
      by_contra h
      push Not at h
      exact hne (funext fun j => le_antisymm (h j) (hnn j))
    have ha := hunit j hj (fun i => i.elim0)
    refine ⟨fun _ => j, ?_⟩
    rw [hdot j ha]
    have hmin : minor (Matrix.of (Fin.cons c fun i => B i)) (fun _ => j) = c j := by
      simp [minor, Matrix.det_fin_one]
    rw [hmin]
    exact le_abs_self _
  · obtain ⟨e, he⟩ := hex
    have hk0 : B 0 (e 0) ≠ 0 := by
      simpa [minor, Matrix.det_fin_one] using he
    by_cases hz : ∃ j, 0 < a j ∧ B 0 j = 0
    · obtain ⟨j, hj, hbj⟩ := hz
      have ha := hunit j hj (fun i => by rw [Fin.eq_zero i]; exact hbj)
      have hc : 0 < c j := by rw [← hdot j ha]; exact hpos
      refine ⟨![j, e 0], ?_⟩
      rw [hdot j ha]
      have hmin : minor (Matrix.of (Fin.cons c fun i => B i)) ![j, e 0] = c j * B 0 (e 0) := by
        simp [minor, Matrix.det_fin_two, hbj]
      rw [hmin, abs_mul, abs_of_pos hc]
      have := Int.one_le_abs hk0
      nlinarith
    · push Not at hz
      have hsupp : ∀ j, a j ≠ 0 → B 0 j ≠ 0 := fun j h1 =>
        hz j (lt_of_le_of_ne (hnn j) (Ne.symm h1))
      obtain ⟨i, j, hij⟩ := gip_row (B 0) c a (hker 0) hnn hne
        (fun y h1 h2 => hat y ⟨fun i => by rw [Fin.eq_zero i]; exact h1, h2⟩) hsupp hpos
      refine ⟨![i, j], ?_⟩
      have hmin : minor (Matrix.of (Fin.cons c fun i => B i)) ![i, j] =
          c i * B 0 j - c j * B 0 i := by
        simp [minor, Matrix.det_fin_two]
      rw [hmin]
      calc c ⬝ᵥ a = ∑ k, c k * a k := rfl
        _ ≤ c i * (-B 0 j) + c j * B 0 i := hij
        _ = -(c i * B 0 j - c j * B 0 i) := by ring
        _ ≤ |c i * B 0 j - c j * B 0 i| := neg_le_abs _
