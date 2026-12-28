import OMAReductions.R_Erdos402_erdos_402_variants_equality_R3_H2_R1

-- Step Erdos402.erdos_402.variants.equality.R3.H2.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.variants.equality.R3.H2.R1
-- Credit: @benfavre

namespace Erdos402Small

private lemma sublist_of_pairwise_lt :
    ∀ {l p : List ℕ}, l.Pairwise (· < ·) → p.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ p) → l.Sublist p
  | [], [], _, _, _ => List.Sublist.slnil
  | [], _ :: _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hmem => False.elim (by simpa using hmem a (by simp))
  | a :: ls, b :: ps, hl, hp, hmem => by
    have ha := hmem a (by simp)
    rw [List.mem_cons] at ha
    rcases ha with rfl | haps
    · refine List.Sublist.cons_cons a (sublist_of_pairwise_lt hl.of_cons hp.of_cons ?_)
      intro x hx
      have hxb : a < x := List.rel_of_pairwise_cons hl hx
      have hxmem := hmem x (List.mem_cons_of_mem a hx)
      rw [List.mem_cons] at hxmem
      exact hxmem.resolve_left (by omega)
    · have hba : b < a := List.rel_of_pairwise_cons hp haps
      refine List.Sublist.cons b (sublist_of_pairwise_lt hl hp.of_cons ?_)
      intro x hx
      have hxmem := hmem x hx
      rw [List.mem_cons] at hxmem
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxls
      · exact haps
      · have hax : a < x := List.rel_of_pairwise_cons hl hxls
        exact hxmem.resolve_left (by omega)

private lemma sublist_filter_of_forall {p : ℕ → Bool} :
    ∀ {s l : List ℕ}, s.Sublist l → (∀ x ∈ s, p x = true) → s.Sublist (l.filter p)
  | _, _, List.Sublist.slnil, _ => List.Sublist.slnil
  | _, b :: _, List.Sublist.cons _ hsub, hall => by
    rw [List.filter_cons]
    split
    · exact List.Sublist.cons b (sublist_filter_of_forall hsub hall)
    · exact sublist_filter_of_forall hsub hall
  | _, b :: _, List.Sublist.cons_cons _ hsub, hall => by
    have hpb : p b = true := hall b (by simp)
    rw [List.filter_cons, hpb]
    exact List.Sublist.cons_cons b (sublist_filter_of_forall hsub (fun x hx => hall x (List.mem_cons_of_mem b hx)))

private def gcdAcc (g : ℕ) (s : List ℕ) : ℕ :=
  s.foldl Nat.gcd g

private lemma dvd_gcdAcc_iff (d : ℕ) :
    ∀ (s : List ℕ) (g : ℕ), d ∣ gcdAcc g s ↔ d ∣ g ∧ ∀ x ∈ s, d ∣ x
  | [], g => by simp [gcdAcc]
  | a :: s, g => by
    simp only [gcdAcc, List.foldl_cons]
    change d ∣ gcdAcc (Nat.gcd g a) s ↔ _
    rw [dvd_gcdAcc_iff d s (Nat.gcd g a), Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hg, ha⟩, hs⟩
      refine ⟨hg, ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact hs x hx
    · rintro ⟨hg, hall⟩
      exact ⟨⟨hg, hall a (by simp)⟩, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩

private def dfsOk (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List (List ℕ) → Bool
  | 0, k, g, cur, _, targets => k != 0 || g != 1 || targets.contains cur.reverse
  | fuel + 1, k, g, cur, pool, targets =>
    match pool with
    | [] => k != 0 || g != 1 || targets.contains cur.reverse
    | v :: rest =>
      if k == 0 then
        g != 1 || targets.contains cur.reverse
      else if (v :: rest).length < k then
        true
      else
        dfsOk n fuel (k - 1) (Nat.gcd g v) (v :: cur)
          (rest.filter (fun u => decide (u ≤ n * Nat.gcd v u))) targets &&
        dfsOk n fuel k g cur rest targets

private lemma dfsOk_sound (n : ℕ) (targets : List (List ℕ)) :
    ∀ (m : ℕ) (pool : List ℕ), pool.length ≤ m →
      ∀ (k g : ℕ) (cur s : List ℕ),
        dfsOk n m k g cur pool targets = true →
        s.Sublist pool →
        s.length = k →
        s.Pairwise (fun x y => y ≤ n * Nat.gcd x y) →
        gcdAcc g s = 1 →
        cur.reverse ++ s ∈ targets := by
  intro m
  induction m with
  | zero =>
    intro pool hlen k g cur s hok hsub hk _ hg
    have hp : pool = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hp
    have hs : s = [] := List.sublist_nil.mp hsub
    subst hs
    simp only [List.length_nil] at hk
    subst hk
    simp only [gcdAcc, List.foldl_nil] at hg
    subst hg
    simp [dfsOk] at hok
    simpa using hok
  | succ m ih =>
    intro pool hlen k g cur s hok hsub hk hpair hg
    cases pool with
    | nil =>
      have hs : s = [] := List.sublist_nil.mp hsub
      subst hs
      simp only [List.length_nil] at hk
      subst hk
      simp only [gcdAcc, List.foldl_nil] at hg
      subst hg
      simp [dfsOk] at hok
      simpa using hok
    | cons v rest =>
      by_cases hk0 : k = 0
      · subst hk0
        have hs : s = [] := List.eq_nil_of_length_eq_zero hk
        subst hs
        simp only [gcdAcc, List.foldl_nil] at hg
        subst hg
        simp [dfsOk] at hok
        simpa using hok
      · have hle : k ≤ (v :: rest).length := hk ▸ hsub.length_le
        have hnotlt : ¬ (v :: rest).length < k := Nat.not_lt.mpr hle
        simp only [dfsOk, beq_iff_eq, hk0, ↓reduceIte, hnotlt, Bool.and_eq_true] at hok
        rcases hok with ⟨hok1, hok2⟩
        have hrest_le : rest.length ≤ m := by
          simp only [List.length_cons] at hlen
          omega
        cases hsub with
        | cons _ hsub' =>
          exact ih rest hrest_le k g cur s hok2 hsub' hk hpair hg
        | cons_cons _ hsub' =>
          rename_i s'
          have hfilt_le : (rest.filter (fun u => decide (u ≤ n * Nat.gcd v u))).length ≤ m :=
            (List.length_filter_le _ _).trans hrest_le
          have hsub_filt : s'.Sublist (rest.filter (fun u => decide (u ≤ n * Nat.gcd v u))) :=
            sublist_filter_of_forall hsub' (fun u hu =>
              decide_eq_true (List.rel_of_pairwise_cons hpair hu))
          have hlen' : s'.length = k - 1 := by
            simp only [List.length_cons] at hk
            omega
          have hres := ih _ hfilt_le (k - 1) (Nat.gcd g v) (v :: cur) s' hok1
            hsub_filt hlen' hpair.of_cons hg
          simpa [List.reverse_cons, List.append_assoc] using hres

private lemma dvd_lcm_Icc {A : Finset ℕ} (h0 : 0 ∉ A) (hgcd : A.gcd id = 1)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, a ≤ A.card * Nat.gcd a b) {a : ℕ} (ha : a ∈ A) :
    a ∣ (Finset.Icc 1 A.card).lcm id := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hM0 : (Finset.Icc 1 A.card).lcm id ≠ 0 := by
    intro hzero
    rw [Finset.lcm_eq_zero_iff] at hzero
    rcases hzero with ⟨x, hx, hx0⟩
    simp only [Finset.mem_Icc, id_eq] at hx hx0
    omega
  rw [← Nat.factorization_le_iff_dvd ha0 hM0]
  intro p
  by_cases hp : p.Prime
  · by_cases hv : a.factorization p = 0
    · simp [hv]
    · have hex : ∃ b ∈ A, ¬ p ∣ b := by
        by_contra hall
        have hall' : ∀ b ∈ A, p ∣ b := fun b hb => by
          by_contra hnb
          exact hall ⟨b, hb, hnb⟩
        have hd : p ∣ A.gcd id := Finset.dvd_gcd (fun b hb => hall' b hb)
        rw [hgcd] at hd
        exact hp.not_dvd_one hd
      obtain ⟨b, hb, hpb⟩ := hex
      set q := p ^ a.factorization p
      have hqa : q ∣ a := Nat.ordProj_dvd a p
      have hng : ¬ p ∣ Nat.gcd a b := fun hd => hpb (hd.trans (Nat.gcd_dvd_right a b))
      have hcop : q.Coprime (Nat.gcd a b) := (hp.coprime_iff_not_dvd.mpr hng).pow_left _
      have hmul : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
      have hqdiv : q ∣ a / Nat.gcd a b := hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hqa)
      have hdiv_pos : 0 < a / Nat.gcd a b :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.gcd_dvd_left a b))
          (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0))
      have hq_le_div : q ≤ a / Nat.gcd a b := Nat.le_of_dvd hdiv_pos hqdiv
      have hdiv_le_n : a / Nat.gcd a b ≤ A.card := by
        have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
        exact (Nat.div_le_iff_le_mul_add_pred hgpos).mpr (by
          have := hbound a ha b hb
          nlinarith)
      have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ hp.pos
      have hq_mem : q ∈ Finset.Icc 1 A.card := Finset.mem_Icc.mpr ⟨hq_pos, hq_le_div.trans hdiv_le_n⟩
      have hq_dvd_M : q ∣ (Finset.Icc 1 A.card).lcm id := Finset.dvd_lcm hq_mem
      exact (hp.pow_dvd_iff_le_factorization hM0).mp hq_dvd_M
  · simp [Nat.factorization_eq_zero_of_not_prime a hp]

private def lcmSmall : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 12
  | 5 => 60
  | 6 => 60
  | 7 => 420
  | 8 => 840
  | 9 => 2520
  | 10 => 2520
  | _ => 1

private lemma lcmSmall_eq {n : ℕ} (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    lcmSmall n = (Finset.Icc 1 n).lcm id := by
  interval_cases n <;> decide

private def cands (n : ℕ) : List ℕ :=
  let M := lcmSmall n
  (List.range (M + 1)).filter (fun d => decide (2 ≤ d ∧ d ∣ M))

private lemma cands_pairwise_lt (n : ℕ) : (cands n).Pairwise (· < ·) := by
  unfold cands
  exact List.pairwise_lt_range.filter _

private lemma mem_cands_of_dvd {n a : ℕ} (h1 : 1 ≤ n) (h10 : n ≤ 10)
    (ha2 : 2 ≤ a) (hdvd : a ∣ (Finset.Icc 1 n).lcm id)
    (hM0 : (Finset.Icc 1 n).lcm id ≠ 0) : a ∈ cands n := by
  unfold cands
  rw [lcmSmall_eq h1 h10, List.mem_filter, List.mem_range]
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hdvd), ?_⟩
  exact decide_eq_true ⟨ha2, hdvd⟩

private def targets (n : ℕ) : List (List ℕ) :=
  match n with
  | 3 => [[2, 3, 6]]
  | 4 => [[2, 3, 4, 6], [3, 4, 6, 12]]
  | 5 => [[12, 15, 20, 30, 60]]
  | 6 => [[10, 12, 15, 20, 30, 60]]
  | 7 => [[60, 70, 84, 105, 140, 210, 420]]
  | 8 => [[105, 120, 140, 168, 210, 280, 420, 840]]
  | 9 => [[280, 315, 360, 420, 504, 630, 840, 1260, 2520]]
  | 10 => [[252, 280, 315, 360, 420, 504, 630, 840, 1260, 2520]]
  | _ => []

private lemma check_1 : dfsOk 1 (cands 1).length 1 0 [] (cands 1) (targets 1) = true := by decide
private lemma check_2 : dfsOk 2 (cands 2).length 2 0 [] (cands 2) (targets 2) = true := by decide
private lemma check_3 : dfsOk 3 (cands 3).length 3 0 [] (cands 3) (targets 3) = true := by decide
private lemma check_4 : dfsOk 4 (cands 4).length 4 0 [] (cands 4) (targets 4) = true := by decide
private lemma check_5 : dfsOk 5 (cands 5).length 5 0 [] (cands 5) (targets 5) = true := by decide
private lemma check_6 : dfsOk 6 (cands 6).length 6 0 [] (cands 6) (targets 6) = true := by decide
private lemma check_7 : dfsOk 7 (cands 7).length 7 0 [] (cands 7) (targets 7) = true := by decide
set_option maxRecDepth 8192 in
private lemma check_8 : dfsOk 8 (cands 8).length 8 0 [] (cands 8) (targets 8) = true := by decide
set_option maxRecDepth 8192 in
private lemma check_9 : dfsOk 9 (cands 9).length 9 0 [] (cands 9) (targets 9) = true := by decide
set_option maxRecDepth 8192 in
private lemma check_10 : dfsOk 10 (cands 10).length 10 0 [] (cands 10) (targets 10) = true := by decide

private lemma finset_eq_of_sort_eq {A : Finset ℕ} {l : List ℕ}
    (h : A.sort (· ≤ ·) = l) : A = l.toFinset := by
  ext x
  rw [List.mem_toFinset, ← h, Finset.mem_sort]

end Erdos402Small

open Erdos402Small in
theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1.H1 := by
  intro A hcard h0 hne hgcd hbound hncop
  have hboundNat : ∀ a ∈ A, ∀ b ∈ A, a ≤ A.card * Nat.gcd a b := by
    intro a ha b hb
    have hpos : (0 : ℚ) < A.card := by exact_mod_cast hne.card_pos
    have hq := (div_le_iff₀ hpos).mp (hbound a ha b hb)
    have hq' : (a : ℚ) ≤ ((A.card * Nat.gcd a b : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq'
  have h1 : 1 ∉ A := by
    intro h1mem
    exact hncop ⟨1, h1mem, fun a _ => Nat.coprime_one_right a⟩
  have hge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
    omega
  set n := A.card with hn_def
  have hn1 : 1 ≤ n := hne.card_pos
  have hM0 : (Finset.Icc 1 n).lcm id ≠ 0 := by
    intro hzero
    rw [Finset.lcm_eq_zero_iff] at hzero
    rcases hzero with ⟨x, hx, hx0⟩
    simp only [Finset.mem_Icc, id_eq] at hx hx0
    omega
  set L := A.sort (· ≤ ·) with hL_def
  have hL_len : L.length = n := by rw [hL_def, Finset.length_sort, hn_def]
  have hL_lt : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := by rw [hL_def]; exact Finset.pairwise_sort A (· ≤ ·)
    have hnd : L.Nodup := by rw [hL_def]; exact A.sort_nodup (· ≤ ·)
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    refine Nat.lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) ?_
    intro heq
    have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
  have hL_mem_cands : ∀ x ∈ L, x ∈ cands n := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_sort (· ≤ ·)).mp hx
    exact mem_cands_of_dvd hn1 hcard (hge2 x hxA) (hn_def ▸ dvd_lcm_Icc h0 hgcd hboundNat hxA) hM0
  have hL_sub : L.Sublist (cands n) :=
    sublist_of_pairwise_lt hL_lt (cands_pairwise_lt n) hL_mem_cands
  have hL_pair : L.Pairwise (fun x y => y ≤ n * Nat.gcd x y) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
    have hxi : L[i] ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hxj : L[j] ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    simpa [Nat.gcd_comm, hn_def] using hboundNat L[j] hxj L[i] hxi
  have hL_gcd : gcdAcc 0 L = 1 := by
    apply Nat.dvd_antisymm
    · rw [← hgcd]
      refine Finset.dvd_gcd fun a ha => ?_
      have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr ha
      exact ((dvd_gcdAcc_iff (gcdAcc 0 L) L 0).mp (dvd_refl _)).2 a haL
    · exact one_dvd _
  have hmem_t : ∀ (ht : dfsOk n (cands n).length n 0 [] (cands n) (targets n) = true),
      L ∈ targets n := by
    intro ht
    have h := dfsOk_sound n (targets n) (cands n).length (cands n) le_rfl n 0 [] L ht
      hL_sub hL_len hL_pair hL_gcd
    simpa using h
  have hcheck : dfsOk n (cands n).length n 0 [] (cands n) (targets n) = true := by
    interval_cases n
    · exact check_1
    · exact check_2
    · exact check_3
    · exact check_4
    · exact check_5
    · exact check_6
    · exact check_7
    · exact check_8
    · exact check_9
    · exact check_10
  have hL_in : L ∈ targets n := hmem_t hcheck
  have hA_eq : A = L.toFinset := finset_eq_of_sort_eq hL_def.symm
  interval_cases n
  · simp [targets] at hL_in
  · simp [targets] at hL_in
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    rcases hL_in with hL_in | hL_in
    · right; rw [hA_eq, hL_in]; decide
    · left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
  · simp [targets] at hL_in
    left; rw [hA_eq, hL_in]; decide
