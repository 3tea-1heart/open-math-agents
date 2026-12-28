import OMAStatements.S_mo_264961_c2

namespace OMA.P_mo_264961_c2
open OMA.S_mo_264961_c2

def Win (S : Finset ℕ) (c : ℕ → ℕ) : Prop := ∀ s ∈ S, ∀ i, ∃ j, j ≤ s ∧ c (i + j) = s

lemma feasible_of_win {S : Finset ℕ} {c : ℕ → ℕ} (h0 : ∀ i, c i ∈ S) (h : Win S c) :
    Feasible S c := by
  refine ⟨h0, fun s hs => ?_, fun i j hij hc hk => ?_⟩
  · refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨M, hM⟩
    obtain ⟨j, -, hj⟩ := h s hs (M + 1)
    have : M + 1 + j ≤ M := hM hj
    omega
  · obtain ⟨m, hm, hm'⟩ := h (c i) (h0 i) (i + 1)
    have : j ≤ i + 1 + m := by
      by_contra hlt
      exact hk (i + 1 + m) (by omega) (by omega) hm'
    rw [Nat.card_Ioo]
    omega

lemma tail_win {S : Finset ℕ} {c : ℕ → ℕ} (h : Feasible S c) :
    ∃ N, ∀ s ∈ S, ∀ i, N ≤ i → ∃ j, j ≤ s ∧ c (i + j) = s := by
  obtain ⟨h0, h1, h2⟩ := h
  have hf : ∀ s : ℕ, ∃ k, s ∈ S → c k = s := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨k, hk⟩ := (h1 s hs).nonempty
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose f hf using hf
  refine ⟨S.sup f + 1, fun s hs i hi => ?_⟩
  have hfs : f s < i := lt_of_le_of_lt (Finset.le_sup (f := f) hs) hi
  -- last occurrence before i
  let p := Nat.findGreatest (fun k => c k = s) (i - 1)
  have hp : c p = s := Nat.findGreatest_spec (P := fun k => c k = s) (m := f s) (by omega) (hf s hs)
  have hpi : p ≤ i - 1 := Nat.findGreatest_le _
  have hex : ∃ j, c (i + j) = s := by
    obtain ⟨k, hk, hik⟩ := (h1 s hs).exists_gt i
    exact ⟨k - i, by rw [Nat.add_sub_cancel' hik.le]; exact hk⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  have hq := Nat.find_spec hex
  have := h2 p (i + Nat.find hex) (by omega) (by rw [hp, hq]) (by
    intro k hk1 hk2 hk3
    rw [hp] at hk3
    by_cases hki : k < i
    · exact Nat.findGreatest_is_greatest (P := fun k => c k = s) (n := i - 1) hk1 (by omega) hk3
    · exact Nat.find_min hex (m := k - i) (by omega)
        (by rw [Nat.add_sub_cancel' (by omega)]; exact hk3))
  rw [Nat.card_Ioo, hp] at this
  omega

lemma win_of_periodic {S : Finset ℕ} {c : ℕ → ℕ} {T : ℕ} (hT : 0 < T) (h : Feasible S c)
    (hp : Function.Periodic c T) : Win S c := by
  obtain ⟨N, hN⟩ := tail_win h
  intro s hs i
  obtain ⟨j, hj, hj'⟩ := hN s hs (i + N * T) (by nlinarith)
  refine ⟨j, hj, ?_⟩
  rw [← hj', show i + N * T + j = (i + j) + N * T by ring]
  exact (hp.nat_mul N (i + j)).symm

lemma exists_periodic {S : Finset ℕ} {d : ℕ → ℕ} (h0 : ∀ i, d i ∈ S) (h : Win S d) :
    ∃ T, 0 < T ∧ T ≤ ∏ s ∈ S, (s + 1) ∧ ∃ e : ℕ → ℕ, (∀ i, e i ∈ S) ∧ Win S e ∧
      Function.Periodic e T := by
  have hex : ∀ (s : S) (i : ℕ), ∃ j, d (i + j) = s := fun s i =>
    let ⟨j, _, h⟩ := h s s.2 i; ⟨j, h⟩
  have hle : ∀ (s : S) (i : ℕ), Nat.find (hex s i) ≤ s := fun s i => by
    obtain ⟨j, hj, h'⟩ := h s s.2 i
    exact (Nat.find_min' (hex s i) h').trans hj
  let st : ℕ → (∀ s : S, Fin ((s : ℕ) + 1)) := fun i s =>
    ⟨Nat.find (hex s i), Nat.lt_succ_of_le (hle s i)⟩
  have hcard : Fintype.card (∀ s : S, Fin ((s : ℕ) + 1)) = ∏ s ∈ S, (s + 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort S (fun s => s + 1)
  obtain ⟨a, ha, b, hb, hab, hst⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (∏ s ∈ S, (s + 1) + 1)) (t := Finset.univ) (f := st)
    (by rw [Finset.card_univ, hcard, Finset.card_range]; omega) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm hst.symm (by omega)
  rw [Finset.mem_range] at ha hb
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  set P := T + 1 with hP
  refine ⟨P, by omega, by omega, fun k => d (a + k % P), fun i => h0 _, ?_, fun k => by simp⟩
  intro s hs k
  have hr : k % P < P := Nat.mod_lt _ (by omega)
  set r := k % P with hrdef
  have hmod : ∀ j, (k + j) % P = (r + j) % P := fun j => by rw [hrdef, Nat.mod_add_mod]
  have hs1 := Nat.find_spec (hex ⟨s, hs⟩ (a + r))
  have hs2 := hle ⟨s, hs⟩ (a + r)
  have hs3 : ∀ m, m < Nat.find (hex ⟨s, hs⟩ (a + r)) → d (a + r + m) ≠ s :=
    fun m hm => Nat.find_min (hex ⟨s, hs⟩ (a + r)) hm
  set j := Nat.find (hex ⟨s, hs⟩ (a + r))
  refine ⟨j, hs2, ?_⟩
  simp only [hmod]
  by_cases hjr : r + j < P
  · rw [Nat.mod_eq_of_lt hjr, ← add_assoc]; exact hs1
  · have e1 : Nat.find (hex ⟨s, hs⟩ a) = Nat.find (hex ⟨s, hs⟩ (a + T + 1)) :=
      congrArg Fin.val (congrFun hst ⟨s, hs⟩)
    have t1 := Nat.find_spec (hex ⟨s, hs⟩ a)
    have t2 : ∀ m, m < Nat.find (hex ⟨s, hs⟩ a) → d (a + m) ≠ s :=
      fun m hm => Nat.find_min (hex ⟨s, hs⟩ a) hm
    have u1 := Nat.find_spec (hex ⟨s, hs⟩ (a + T + 1))
    have u2 : ∀ m, m < Nat.find (hex ⟨s, hs⟩ (a + T + 1)) → d (a + T + 1 + m) ≠ s :=
      fun m hm => Nat.find_min (hex ⟨s, hs⟩ (a + T + 1)) hm
    rw [← e1] at u1 u2
    set q := Nat.find (hex ⟨s, hs⟩ a)
    simp only at hs1 t1 u1
    -- j = P - r + q
    have hj : r + j = P + q := by
      rcases lt_trichotomy (r + j) (P + q) with hh | hh | hh
      · exact absurd (by rw [show a + T + 1 + (r + j - P) = a + r + j by omega]; exact hs1)
          (u2 (r + j - P) (by omega))
      · exact hh
      · exact absurd (by rw [show a + r + (P + q - r) = a + T + 1 + q by omega]; exact u1)
          (hs3 (P + q - r) (by omega))
    have hq : q < P := by
      by_contra hq
      exact u2 (q - P) (by omega)
        (by rw [show a + T + 1 + (q - P) = a + q by omega]; exact t1)
    rw [hj, Nat.add_mod_left, Nat.mod_eq_of_lt hq]
    exact t1

lemma good_iff (S : Finset ℕ) (n : ℕ) :
    (∃ w ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), CyclicTest S n w) ↔
      ∃ c, Feasible S c ∧ Function.Periodic c (n + 1) := by
  constructor
  · rintro ⟨w, hw, ht⟩
    rw [Fintype.mem_piFinset] at hw
    refine ⟨fun k => w (Fin.ofNat (n + 1) k), feasible_of_win (fun i => hw _) ?_, fun k => ?_⟩
    · intro s hs i
      obtain ⟨j, hj, hj'⟩ := ht s hs (Fin.ofNat (n + 1) i)
      refine ⟨j, by simpa [Nat.lt_succ_iff] using hj, ?_⟩
      rw [← hj']
      dsimp only
      congr 1
      ext
      simp [Fin.ofNat]
    · dsimp only
      congr 1
      ext
      simp [Fin.ofNat]
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i => c i, Fintype.mem_piFinset.2 fun i => hc.1 _, fun s hs i => ?_⟩
    obtain ⟨j, hj, hj'⟩ := win_of_periodic (Nat.succ_pos n) hc hp s hs i
    refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    have := hp.map_mod_nat (i + j)
    simpa [Fin.ofNat, this] using hj'

lemma key (S : Finset ℕ) (h : ∃ c, Feasible S c) :
    ∃ T, minPeriod S = some T ∧ T ≤ ∏ s ∈ S, (s + 1) ∧
      IsLeast {T | 0 < T ∧ ∃ c, Feasible S c ∧ Function.Periodic c T} T := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨N, hN⟩ := tail_win hc
  obtain ⟨T, hT, hTP, e, he0, he, hep⟩ := exists_periodic (S := S) (d := fun i => c (N + i))
    (fun i => hc.1 _) (fun s hs i => by
      obtain ⟨j, hj, hj'⟩ := hN s hs (N + i) (by omega)
      exact ⟨j, hj, by simpa [add_assoc] using hj'⟩)
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hg := (good_iff S n).2 ⟨e, feasible_of_win he0 he, hep⟩
  have hsome : ((List.range (∏ s ∈ S, (s + 1))).find? fun n =>
      decide (∃ w ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), CyclicTest S n w)).isSome := by
    rw [List.find?_isSome]
    exact ⟨n, List.mem_range.2 (by omega), decide_eq_true hg⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨m + 1, by rw [minPeriod, hm]; rfl, ?_, ?_⟩
  · have := List.mem_range.1 (List.mem_of_find?_eq_some hm)
    omega
  · have hm' := hm
    rw [List.find?_range_eq_some] at hm'
    obtain ⟨h1, -, h3⟩ := hm'
    refine ⟨⟨Nat.succ_pos m, (good_iff S m).1 (of_decide_eq_true h1)⟩, ?_⟩
    rintro T' ⟨hT', hc'⟩
    by_contra hlt
    obtain ⟨k, rfl⟩ : ∃ k, T' = k + 1 := ⟨T' - 1, by omega⟩
    have := h3 k (by omega)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this ((good_iff S k).2 hc')

end OMA.P_mo_264961_c2

open OMA.S_mo_264961_c2 OMA.P_mo_264961_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_264961_c2.main := by
  intro S _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, key S⟩
  · obtain ⟨T, hT, -⟩ := key S h
    rw [hT]; rfl
  · rw [minPeriod, Option.isSome_map] at h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
    have h1 := List.find?_some hm
    obtain ⟨c, hc, -⟩ := (good_iff S m).1 (of_decide_eq_true h1)
    exact ⟨c, hc⟩
