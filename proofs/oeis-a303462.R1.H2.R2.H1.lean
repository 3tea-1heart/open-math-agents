import OMAReductions.R_oeis_a303462_R1_H2_R2

/-!
# Suffix coverage for OEIS A303462 via greedy-orbit block lifting

Every finite base-10 digit word `w` occurs in arbitrarily long arithmetic progressions
(of spacing `spacing w.length`) inside the infinite digit stream `D` of A303462,
by strong induction on `w.length` using the self-similarity `D (2 * i) = D i` and
greediness of `a`. Applying this to the even-indexed digits of an odd-length padded
suffix representation of `m` forces some term `a n` with `a n % 10 ^ d = m`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

private def digitsMSB (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

private lemma digitsMSB_lt_ten (n : ℕ) : ∀ d ∈ digitsMSB n, d < 10 := by
  intro d hd
  rw [digitsMSB, List.mem_reverse] at hd
  exact Nat.digits_lt_base (by decide) hd

private lemma digitsMSB_ne_nil {n : ℕ} (hn : 0 < n) : digitsMSB n ≠ [] := by
  rw [digitsMSB, ne_eq, List.reverse_eq_nil_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)

private lemma list_getD_zero_eq_head {l : List ℕ} (hne : l ≠ []) :
    l.getD 0 0 = l.head hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => rfl

private lemma digitsMSB_head_ne_zero {n : ℕ} (hn : 0 < n) : (digitsMSB n).getD 0 0 ≠ 0 := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn)
  have hrev_ne : (Nat.digits 10 n).reverse ≠ [] := by
    simpa [List.reverse_eq_nil_iff] using hne
  rw [digitsMSB, list_getD_zero_eq_head hrev_ne, List.head_reverse]
  exact hlast

private lemma digitsMSB_ofDigits {l : List ℕ} (hne : l ≠ [])
    (hlt : ∀ d ∈ l, d < 10) (h0 : l.getD 0 0 ≠ 0) :
    digitsMSB (Nat.ofDigits 10 l.reverse) = l := by
  unfold digitsMSB
  rw [Nat.digits_ofDigits 10 (by decide) l.reverse]
  · exact List.reverse_reverse l
  · intro d hd
    exact hlt d (List.mem_reverse.mp hd)
  · intro _
    rw [List.getLast_reverse, ← list_getD_zero_eq_head hne]
    exact h0

private lemma ofDigits_pos {l : List ℕ} (hne : l ≠ [])
    (hlt : ∀ d ∈ l, d < 10) (h0 : l.getD 0 0 ≠ 0) :
    0 < Nat.ofDigits 10 l.reverse := by
  by_contra hz
  have h0' : Nat.ofDigits 10 l.reverse = 0 := by omega
  have hd := digitsMSB_ofDigits hne hlt h0
  rw [h0', digitsMSB, Nat.digits_zero, List.reverse_nil] at hd
  exact hne hd.symm

private lemma ofDigits_lt_pow (l : List ℕ) (hlt : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a < 10 := hlt a (List.mem_cons_self ..)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length :=
      ih fun d hd => hlt d (List.mem_cons_of_mem a hd)
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    omega

private lemma pow_le_ofDigits {l : List ℕ} (hne : l ≠ [])
    (hlast : l.getLast hne ≠ 0) :
    10 ^ (l.length - 1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits_singleton]
      have ha : a ≠ 0 := by simpa using hlast
      omega
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have htlast : (b :: t').getLast htne ≠ 0 := by
        simpa [List.getLast_cons htne] using hlast
      have hih := ih htne htlast
      simp only [Nat.ofDigits_cons, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      have hpow : 10 ^ (t'.length + 1) = 10 * 10 ^ t'.length := by rw [pow_succ']
      rw [hpow]
      omega

private lemma lt_of_digitsMSB_length_lt {x y : ℕ} (_hx : 0 < x) (hy : 0 < y)
    (hlen : (digitsMSB x).length < (digitsMSB y).length) : x < y := by
  have hx_lt : x < 10 ^ (Nat.digits 10 x).length := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 x]
    exact ofDigits_lt_pow _ fun d hd => Nat.digits_lt_base (by decide) hd
  have hy_ne : Nat.digits 10 y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hy)
  have hy_ge : 10 ^ ((Nat.digits 10 y).length - 1) ≤ y := by
    conv_rhs => rw [← Nat.ofDigits_digits 10 y]
    exact pow_le_ofDigits hy_ne (Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hy))
  have hlen' : (Nat.digits 10 x).length ≤ (Nat.digits 10 y).length - 1 := by
    simp only [digitsMSB, List.length_reverse] at hlen
    omega
  exact lt_of_lt_of_le hx_lt (le_trans (Nat.pow_le_pow_right (by decide) hlen') hy_ge)

private lemma le_digitsMSB_length_of_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    (digitsMSB x).length ≤ (digitsMSB y).length := by
  by_contra hlt
  push Not at hlt
  exact absurd (lt_of_digitsMSB_length_lt hy hx hlt) (not_lt.mpr hxy)

private def padDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, m => padDigits d (m / 10) ++ [m % 10]

private lemma padDigits_length (d m : ℕ) : (padDigits d m).length = d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => simp [padDigits, ih]

private lemma padDigits_lt_ten (d m : ℕ) : ∀ b ∈ padDigits d m, b < 10 := by
  induction d generalizing m with
  | zero => simp [padDigits]
  | succ d ih =>
    intro b hb
    simp only [padDigits, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih (m / 10) b hb
    · exact Nat.mod_lt m (by decide)

private lemma ofDigits_padDigits_reverse (d m : ℕ) (hm : m < 10 ^ d) :
    Nat.ofDigits 10 (padDigits d m).reverse = m := by
  induction d generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [padDigits]
    omega
  | succ d ih =>
    have hdiv : m / 10 < 10 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hm
    simp only [padDigits, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, ih (m / 10) hdiv]
    omega

private lemma ofDigits_append_mod (p s : List ℕ) (hs : ∀ b ∈ s, b < 10) :
    Nat.ofDigits 10 (p ++ s).reverse % 10 ^ s.length = Nat.ofDigits 10 s.reverse := by
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    simpa [List.length_reverse] using ofDigits_lt_pow s.reverse fun b hb => hs b (List.mem_reverse.mp hb))

private def repunit (i : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate (i + 1) 1)

private lemma digitsMSB_repunit (i : ℕ) : digitsMSB (repunit i) = List.replicate (i + 1) 1 := by
  have h1 : (List.replicate (i + 1) 1).reverse = List.replicate (i + 1) 1 := List.reverse_replicate
  unfold repunit
  conv_lhs => rw [← h1]
  refine digitsMSB_ofDigits (l := List.replicate (i + 1) 1)
    (List.ne_nil_of_length_pos (by simp))
    (fun d hd => by rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; decide)
    (by simp [List.replicate_succ])

private lemma extendable_nil : Extendable [] := by
  refine ⟨repunit, ⟨?_, ?_, ?_⟩, fun i hi => by simp at hi⟩
  · intro i j hij
    have h := congrArg (fun x => (digitsMSB x).length) hij
    simp only [digitsMSB_repunit, List.length_replicate] at h
    omega
  · intro i
    have h1 : (List.replicate (i + 1) 1).reverse = List.replicate (i + 1) 1 := List.reverse_replicate
    unfold repunit
    rw [← h1]
    exact ofDigits_pos (List.ne_nil_of_length_pos (by simp))
      (fun d hd => by rcases List.mem_replicate.mp hd with ⟨_, rfl⟩; decide)
      (by simp [List.replicate_succ])
  · intro N
    have hall : ∀ d ∈ digitStr repunit N, d = 1 := by
      intro d hd
      simp only [digitStr, List.mem_flatten, List.mem_map, List.mem_range] at hd
      rcases hd with ⟨l, ⟨i, _, rfl⟩, hdl⟩
      change d ∈ digitsMSB (repunit i) at hdl
      rw [digitsMSB_repunit, List.mem_replicate] at hdl
      exact hdl.2
    intro i hi
    have h1 : (digitStr repunit N).getD (2 * i) 0 = 1 := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hall _ (List.getElem_mem _)
    have h2 : (digitStr repunit N).getD i 0 = 1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hall _ (List.getElem_mem _)
    rw [h1, h2]

private lemma extendable_terms (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero => exact extendable_nil
  | succ k ih =>
    obtain ⟨f, hvf, hf⟩ := ih
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f k, f, hvf, fun i hi => ?_⟩
      rw [List.length_append, List.length_singleton, terms_length] at hi
      by_cases hik : i < k
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hik)]
        exact hf i (by rw [terms_length]; exact hik)
      · have heq : i = k := by omega
        subst heq
        rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
        rfl
    exact Nat.sInf_mem hne

private noncomputable def seq (i : ℕ) : ℕ := a (i + 1)

private lemma seq_eq_terms_getD {i k : ℕ} (hik : i < k) :
    seq i = (terms k).getD i 0 := by
  unfold seq
  have h := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by omega)
  simpa using h.symm

private lemma seq_pos (i : ℕ) : 0 < seq i := by
  obtain ⟨f, ⟨_, hpos, _⟩, hf⟩ := extendable_terms (i + 1)
  rw [seq_eq_terms_getD (Nat.lt_succ_self i), ← hf i (by rw [terms_length]; omega)]
  exact hpos i

private lemma seq_injective : Function.Injective seq := by
  intro i j hij
  obtain ⟨f, ⟨hinj, _, _⟩, hf⟩ := extendable_terms (max i j + 1)
  have hi : f i = seq i := by
    rw [hf i (by rw [terms_length]; omega), ← seq_eq_terms_getD (by omega)]
  have hj : f j = seq j := by
    rw [hf j (by rw [terms_length]; omega), ← seq_eq_terms_getD (by omega)]
  exact hinj (hi.trans (hij.trans hj.symm))

private lemma digitStr_succ (f : ℕ → ℕ) (k : ℕ) :
    digitStr f (k + 1) = digitStr f k ++ digitsMSB (f k) := by
  simp [digitStr, digitsMSB, List.range_succ, List.map_append, List.flatten_append]

private lemma digitStr_congr {f g : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, f i = g i) :
    digitStr f k = digitStr g k := by
  unfold digitStr
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [h i hi]

private noncomputable def L (k : ℕ) : ℕ := (digitStr seq k).length

private lemma L_zero : L 0 = 0 := rfl

private lemma L_succ (k : ℕ) : L (k + 1) = L k + (digitsMSB (seq k)).length := by
  unfold L
  rw [digitStr_succ, List.length_append]

private lemma L_lt_succ (k : ℕ) : L k < L (k + 1) := by
  rw [L_succ]
  have hne := digitsMSB_ne_nil (seq_pos k)
  have hpos : 0 < (digitsMSB (seq k)).length := List.length_pos_iff.mpr hne
  omega

private lemma L_strictMono : StrictMono L :=
  strictMono_nat_of_lt_succ L_lt_succ

private lemma le_L (k : ℕ) : k ≤ L k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := L_lt_succ k
    omega

private lemma digitStr_getD_eq {k n i : ℕ} (hkn : k ≤ n) (hi : i < L k) :
    (digitStr seq n).getD i 0 = (digitStr seq k).getD i 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [digitStr_succ, List.getD_append _ _ _ _ (lt_of_lt_of_le hi (L_strictMono.monotone hkn)), ih]

private noncomputable def D (i : ℕ) : ℕ := (digitStr seq (i + 1)).getD i 0

private lemma digitStr_getD_eq_D {k i : ℕ} (hi : i < L k) :
    (digitStr seq k).getD i 0 = D i := by
  unfold D
  rcases le_or_gt k (i + 1) with hle | hlt
  · exact (digitStr_getD_eq hle hi).symm
  · exact digitStr_getD_eq hlt.le (lt_of_lt_of_le (Nat.lt_succ_self i) (le_L (i + 1)))

private lemma D_of_term (k j : ℕ) (hj : j < (digitsMSB (seq k)).length) :
    D (L k + j) = (digitsMSB (seq k)).getD j 0 := by
  have hlt : L k + j < L (k + 1) := by rw [L_succ]; omega
  rw [← digitStr_getD_eq_D hlt, digitStr_succ,
    List.getD_append_right _ _ _ _ (Nat.le_add_right (L k) j)]
  simp [L]

private lemma D_lt_ten (i : ℕ) : D i < 10 := by
  have hlt : i < (digitStr seq (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (le_L (i + 1))
  unfold D
  rw [List.getD_eq_getElem _ _ hlt]
  have hmem := List.getElem_mem hlt
  simp only [digitStr, List.mem_flatten, List.mem_map, List.mem_range] at hmem
  rcases hmem with ⟨l, ⟨j, _, rfl⟩, hdl⟩
  exact digitsMSB_lt_ten (seq j) _ hdl

private lemma D_two_mul (i : ℕ) : D (2 * i) = D i := by
  obtain ⟨f, ⟨_, _, hss⟩, hf⟩ := extendable_terms (2 * i + 1)
  have heq : digitStr f (2 * i + 1) = digitStr seq (2 * i + 1) := by
    refine digitStr_congr fun j hj => ?_
    rw [hf j (by rw [terms_length]; exact hj), ← seq_eq_terms_getD hj]
  have hlt : 2 * i < L (2 * i + 1) := lt_of_lt_of_le (Nat.lt_succ_self (2 * i)) (le_L (2 * i + 1))
  have hss' := hss (2 * i + 1) i (by rw [heq]; exact hlt)
  rw [heq, digitStr_getD_eq_D hlt, digitStr_getD_eq_D (by omega)] at hss'
  exact hss'

private lemma D_half_ne_zero_of_even (k : ℕ) (heven : L k % 2 = 0) : D (L k / 2) ≠ 0 := by
  have h0 : 0 < (digitsMSB (seq k)).length := List.length_pos_iff.mpr (digitsMSB_ne_nil (seq_pos k))
  have hd := D_of_term k 0 h0
  rw [add_zero] at hd
  have h2 : 2 * (L k / 2) = L k := by omega
  rw [← D_two_mul (L k / 2), h2, hd]
  exact digitsMSB_head_ne_zero (seq_pos k)

private def extStream (P : List ℕ) (hP : 0 < P.length) : ℕ → ℕ
  | n =>
    if h : n < P.length then P.getD n 0
    else if n % 2 = 0 then extStream P hP (n / 2)
    else 1
termination_by n => n
decreasing_by omega

private lemma extStream_lt {P : List ℕ} {hP : 0 < P.length} {n : ℕ} (hn : n < P.length) :
    extStream P hP n = P.getD n 0 := by
  rw [extStream]
  simp [hn]

private lemma extStream_odd {P : List ℕ} {hP : 0 < P.length} {n : ℕ}
    (hge : P.length ≤ n) (hodd : n % 2 = 1) :
    extStream P hP n = 1 := by
  rw [extStream]
  have hnot : ¬ n < P.length := not_lt.mpr hge
  have hne : n % 2 ≠ 0 := by omega
  simp [hnot, hne]

private lemma extStream_lt_ten {P : List ℕ} (hP : 0 < P.length)
    (hPlt : ∀ d ∈ P, d < 10) : ∀ n : ℕ, extStream P hP n < 10 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [extStream]
    split_ifs with h1 h2
    · rw [List.getD_eq_getElem _ _ h1]
      exact hPlt _ (List.getElem_mem h1)
    · exact ih (n / 2) (by omega)
    · decide

private lemma extStream_two_mul {P : List ℕ} (hP : 0 < P.length) (hss : SelfSimilar P) :
    ∀ i : ℕ, extStream P hP (2 * i) = extStream P hP i := by
  intro i
  by_cases h : 2 * i < P.length
  · rw [extStream_lt h, extStream_lt (by omega)]
    exact hss i h
  · conv_lhs => rw [extStream]
    simp only [h, ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]

private def chunkStart (p M t : ℕ) : ℕ :=
  p + ∑ s ∈ Finset.range t, (2 * (M + s + 1))

private lemma chunkStart_zero (p M : ℕ) : chunkStart p M 0 = p := by
  simp [chunkStart]

private lemma chunkStart_succ (p M t : ℕ) :
    chunkStart p M (t + 1) = chunkStart p M t + 2 * (M + t + 1) := by
  simp only [chunkStart, Finset.sum_range_succ]
  omega

private lemma chunkStart_odd (p M t : ℕ) (hp : p % 2 = 1) : chunkStart p M t % 2 = 1 := by
  induction t with
  | zero => simpa [chunkStart_zero] using hp
  | succ t ih => rw [chunkStart_succ]; omega

private lemma chunkStart_ge (p M t : ℕ) : p ≤ chunkStart p M t := by
  simp [chunkStart]

private lemma extendable_of_odd_end (k : ℕ) (dx : List ℕ)
    (hne : dx ≠ []) (hlt : ∀ b ∈ dx, b < 10) (h0 : dx.getD 0 0 ≠ 0)
    (hodd : (L k + dx.length) % 2 = 1) (hbound : dx.length ≤ L k)
    (hself : ∀ j < dx.length, (L k + j) % 2 = 0 → dx.getD j 0 = D ((L k + j) / 2))
    (hfresh : Nat.ofDigits 10 dx.reverse ∉ terms k) :
    Extendable (terms k ++ [Nat.ofDigits 10 dx.reverse]) := by
  let x : ℕ := Nat.ofDigits 10 dx.reverse
  let P : List ℕ := digitStr seq k ++ dx
  have hPlen : P.length = L k + dx.length := by simp [P, L]
  have hPpos : 0 < P.length := by
    have : 0 < dx.length := List.length_pos_iff.mpr hne
    omega
  have hPlt : ∀ d ∈ P, d < 10 := by
    intro d hd
    simp only [P, List.mem_append] at hd
    rcases hd with hd | hd
    · simp only [digitStr, List.mem_flatten, List.mem_map, List.mem_range] at hd
      rcases hd with ⟨l, ⟨i, _, rfl⟩, hdl⟩
      exact digitsMSB_lt_ten (seq i) d hdl
    · exact hlt d hd
  have hPss : SelfSimilar P := by
    intro i hi
    rw [hPlen] at hi
    have hi_lt : i < L k := by omega
    have hrhs : P.getD i 0 = D i := by
      rw [List.getD_append _ _ _ _ (by simpa [L] using hi_lt), digitStr_getD_eq_D hi_lt]
    rw [hrhs]
    by_cases h2i : 2 * i < L k
    · rw [List.getD_append _ _ _ _ (by simpa [L] using h2i), digitStr_getD_eq_D h2i, D_two_mul]
    · have hj : 2 * i - L k < dx.length := by omega
      rw [List.getD_append_right _ _ _ _ (by simpa [L] using not_lt.mp h2i)]
      have hev : (L k + (2 * i - L k)) % 2 = 0 := by omega
      have hdiv : (L k + (2 * i - L k)) / 2 = i := by omega
      change dx.getD (2 * i - L k) 0 = D i
      rw [hself (2 * i - L k) hj hev, hdiv]
  let M : ℕ := P.length + (Finset.range k).sum (fun i => (digitsMSB (seq i)).length) + dx.length + 2
  let E : ℕ → ℕ := extStream P hPpos
  let chunk (t : ℕ) : List ℕ :=
    List.ofFn (fun j : Fin (2 * (M + t + 1)) => E (chunkStart P.length M t + j.val))
  have hchunk_len (t : ℕ) : (chunk t).length = 2 * (M + t + 1) := by
    simp only [chunk, List.length_ofFn]
  have hchunk_lt (t : ℕ) : ∀ d ∈ chunk t, d < 10 := by
    intro d hd
    simp only [chunk, List.mem_ofFn] at hd
    rcases hd with ⟨j, rfl⟩
    exact extStream_lt_ten hPpos hPlt _
  have hchunk_head (t : ℕ) : (chunk t).getD 0 0 ≠ 0 := by
    have hlen_pos : 0 < (chunk t).length := by rw [hchunk_len]; omega
    rw [List.getD_eq_getElem _ _ hlen_pos]
    have hval : (chunk t)[0] = E (chunkStart P.length M t) := by
      simp [chunk]
    rw [hval]
    have h1 : E (chunkStart P.length M t) = 1 :=
      extStream_odd (chunkStart_ge P.length M t) (chunkStart_odd P.length M t (by omega))
    rw [h1]
    decide
  let f : ℕ → ℕ := fun i =>
    if i < k then seq i
    else if i = k then x
    else Nat.ofDigits 10 (chunk (i - (k + 1))).reverse
  have hf_digits (i : ℕ) (hi : k + 1 ≤ i) : digitsMSB (f i) = chunk (i - (k + 1)) := by
    have h1 : ¬ i < k := by omega
    have h2 : i ≠ k := by omega
    simp only [f, h1, h2, ↓reduceIte]
    refine digitsMSB_ofDigits (List.ne_nil_of_length_pos (by rw [hchunk_len]; omega))
      (hchunk_lt _) (hchunk_head _)
  have hf_pos (i : ℕ) : 0 < f i := by
    by_cases h1 : i < k
    · simp only [f, h1, ↓reduceIte]
      exact seq_pos i
    · by_cases h2 : i = k
      · simp only [f, if_neg h1, if_pos h2]
        exact ofDigits_pos hne hlt h0
      · simp only [f, h1, h2, ↓reduceIte]
        exact ofDigits_pos (List.ne_nil_of_length_pos (by rw [hchunk_len]; omega))
          (hchunk_lt _) (hchunk_head _)
  have hf_len_lt_M (i : ℕ) (hi : i ≤ k) : (digitsMSB (f i)).length < M := by
    by_cases h1 : i < k
    · simp only [f, h1, ↓reduceIte]
      have hle : (digitsMSB (seq i)).length ≤
          (Finset.range k).sum (fun j => (digitsMSB (seq j)).length) :=
        Finset.single_le_sum (f := fun j => (digitsMSB (seq j)).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h1)
      omega
    · have heq : i = k := by omega
      subst i
      simp only [f, lt_irrefl, ↓reduceIte, x]
      rw [digitsMSB_ofDigits hne hlt h0]
      omega
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i < k
    · by_cases hj : j < k
      · simp only [f, hi, hj, ↓reduceIte] at hij
        exact seq_injective hij
      · by_cases hjk : j = k
        · subst j
          simp only [f, hi, lt_irrefl, ↓reduceIte, x] at hij
          exfalso
          apply hfresh
          rw [← hij, seq_eq_terms_getD hi]
          rw [List.getD_eq_getElem _ _ (by rw [terms_length]; exact hi)]
          exact List.getElem_mem _
        · exfalso
          have hj_ge : k + 1 ≤ j := by omega
          have hlen : (digitsMSB (f i)).length < (digitsMSB (f j)).length := by
            have hm := hf_len_lt_M i (by omega)
            rw [hf_digits j hj_ge, hchunk_len]
            omega
          exact ne_of_lt (lt_of_digitsMSB_length_lt (hf_pos i) (hf_pos j) hlen) hij
    · by_cases hik : i = k
      · subst i
        by_cases hj : j < k
        · simp only [f, hj, lt_irrefl, ↓reduceIte, x] at hij
          exfalso
          apply hfresh
          rw [hij, seq_eq_terms_getD hj]
          rw [List.getD_eq_getElem _ _ (by rw [terms_length]; exact hj)]
          exact List.getElem_mem _
        · by_cases hjk : j = k
          · exact hjk.symm
          · exfalso
            have hj_ge : k + 1 ≤ j := by omega
            have hlen : (digitsMSB (f k)).length < (digitsMSB (f j)).length := by
              have hm := hf_len_lt_M k le_rfl
              rw [hf_digits j hj_ge, hchunk_len]
              omega
            exact ne_of_lt (lt_of_digitsMSB_length_lt (hf_pos k) (hf_pos j) hlen) hij
      · have hi_ge : k + 1 ≤ i := by omega
        by_cases hj : j ≤ k
        · exfalso
          have hlen : (digitsMSB (f j)).length < (digitsMSB (f i)).length := by
            have hm := hf_len_lt_M j hj
            rw [hf_digits i hi_ge, hchunk_len]
            omega
          exact ne_of_gt (lt_of_digitsMSB_length_lt (hf_pos j) (hf_pos i) hlen) hij
        · have hj_ge : k + 1 ≤ j := by omega
          have hlen := congrArg (fun z => (digitsMSB z).length) hij
          rw [hf_digits i hi_ge, hf_digits j hj_ge, hchunk_len, hchunk_len] at hlen
          omega
  have hdigitStr_eq : ∀ t : ℕ, digitStr f (k + 1 + t) =
      List.ofFn (fun j : Fin (chunkStart P.length M t) => E j.val) := by
    intro t
    induction t with
    | zero =>
      rw [add_zero, chunkStart_zero]
      have hfk : digitStr f (k + 1) = P := by
        rw [digitStr_succ]
        have h1 : digitStr f k = digitStr seq k :=
          digitStr_congr fun i hi => by simp [f, hi]
        have h2 : digitsMSB (f k) = dx := by
          simp only [f, lt_irrefl, ↓reduceIte, x]
          exact digitsMSB_ofDigits hne hlt h0
        rw [h1, h2]
      rw [hfk]
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_ofFn, E]
      rw [extStream_lt hj1, List.getD_eq_getElem _ _ hj1]
    | succ t ih =>
      rw [show k + 1 + (t + 1) = (k + 1 + t) + 1 by omega, digitStr_succ, ih]
      rw [hf_digits (k + 1 + t) (by omega)]
      simp only [Nat.add_sub_cancel_left]
      refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn, hchunk_len,
        chunkStart_succ]) fun j hj1 hj2 => ?_
      simp only [List.getElem_ofFn]
      by_cases hjt : j < chunkStart P.length M t
      · rw [List.getElem_append_left (by simpa using hjt)]
        simp
      · rw [List.getElem_append_right (by simpa using not_lt.mp hjt)]
        simp only [chunk, List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
  have hss_f : ∀ N : ℕ, SelfSimilar (digitStr f N) := by
    intro N
    have hprefix : ∀ j < (digitStr f N).length, (digitStr f N).getD j 0 = E j := by
      have hsub_gen : ∀ m : ℕ, N ≤ m → ∃ rest : List ℕ, digitStr f m = digitStr f N ++ rest := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact ⟨[], by simp⟩
        | succ m _ ih =>
          rcases ih with ⟨rest, hrest⟩
          refine ⟨rest ++ digitsMSB (f m), ?_⟩
          rw [digitStr_succ, hrest, List.append_assoc]
      rcases hsub_gen (k + 1 + N) (by omega) with ⟨rest, hrest⟩
      intro j hj
      have hj2 : j < (digitStr f (k + 1 + N)).length := by rw [hrest, List.length_append]; omega
      rw [← List.getD_append _ _ _ _ hj, ← hrest, hdigitStr_eq N]
      rw [List.getD_eq_getElem _ _ (by simpa [hdigitStr_eq N] using hj2)]
      simp
    intro i hi
    rw [hprefix (2 * i) hi, hprefix i (by omega)]
    exact extStream_two_mul hPpos hPss i
  refine ⟨f, ⟨hf_inj, hf_pos, hss_f⟩, fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton, terms_length] at hi
  by_cases hik : i < k
  · simp only [f, hik, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hik)]
    exact seq_eq_terms_getD hik
  · have heq : i = k := by omega
    subst heq
    simp only [f, lt_irrefl, ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
    rfl

private lemma cand_mem_terms (k : ℕ) (dx : List ℕ)
    (hne : dx ≠ []) (hlt : ∀ b ∈ dx, b < 10) (h0 : dx.getD 0 0 ≠ 0)
    (hodd : (L k + dx.length) % 2 = 1) (hbound : dx.length ≤ L k)
    (hself : ∀ j < dx.length, (L k + j) % 2 = 0 → dx.getD j 0 = D ((L k + j) / 2))
    (hlen_lt : dx.length < (digitsMSB (seq k)).length) :
    ∃ j < k, digitsMSB (seq j) = dx := by
  let x : ℕ := Nat.ofDigits 10 dx.reverse
  have hdx : digitsMSB x = dx := digitsMSB_ofDigits hne hlt h0
  have hx_pos : 0 < x := ofDigits_pos hne hlt h0
  have hx_lt : x < seq k := lt_of_digitsMSB_length_lt hx_pos (seq_pos k) (by rw [hdx]; exact hlen_lt)
  have hmem : x ∈ terms k := by
    by_contra hnot
    have hext : Extendable (terms k ++ [x]) :=
      extendable_of_odd_end k dx hne hlt h0 hodd hbound hself hnot
    have hle : seq k ≤ x := by
      have hseq : seq k = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
        unfold seq a
        simp only [Nat.add_sub_cancel]
        rw [show terms (k + 1) = terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}] from rfl,
          List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
        rfl
      rw [hseq]
      exact Nat.sInf_le hext
    omega
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, hjx⟩
  have hjk : j < k := by rwa [terms_length] at hj
  refine ⟨j, hjk, ?_⟩
  have hseqj : seq j = x := by
    rw [seq_eq_terms_getD hjk, List.getD_eq_getElem _ _ hj, hjx]
  rw [hseqj, hdx]

private lemma two_pow_gt_linear (n : ℕ) (hn : 32 ≤ n) : n < 2 ^ (n / 4 - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h36 : n < 36
    · have : n / 4 - 1 = 7 := by omega
      rw [this]
      omega
    · have hprev : n - 4 < 2 ^ ((n - 4) / 4 - 1) := ih (n - 4) (by omega) (by omega)
      have hstep : n / 4 - 1 = ((n - 4) / 4 - 1) + 1 := by omega
      rw [hstep, pow_succ]
      omega

private lemma seq_len_le_half_L (k : ℕ) (hL : 32 ≤ L k) :
    (digitsMSB (seq k)).length ≤ L k / 2 := by
  classical
  set t : ℕ := L k / 4 - 1
  set len_x : ℕ := if (L k + (2 * t + 1)) % 2 = 1 then 2 * t + 1 else 2 * t + 2
  have hodd : (L k + len_x) % 2 = 1 := by
    dsimp [len_x]
    split_ifs <;> omega
  have hlen_le_half : len_x ≤ L k / 2 := by
    dsimp [len_x, t]
    split_ifs <;> omega
  have hlen_le : len_x ≤ L k := by omega
  have hlen_ge : 2 * t + 1 ≤ len_x := by
    dsimp [len_x]
    split_ifs <;> omega
  have hlen_pos : 0 < len_x := by omega
  let oddPos (i : Fin t) : ℕ := (if L k % 2 = 0 then 1 else 2) + 2 * i.val
  have hoddPos_lt (i : Fin t) : oddPos i < len_x := by
    dsimp [oddPos]
    split_ifs <;> omega
  have hoddPos_odd (i : Fin t) : (L k + oddPos i) % 2 = 1 := by
    dsimp [oddPos]
    split_ifs <;> omega
  have hoddPos_pos (i : Fin t) : 0 < oddPos i := by
    dsimp [oddPos]
    split_ifs <;> omega
  let mkList (v : Fin t → Bool) : List ℕ :=
    List.ofFn fun j : Fin len_x =>
      if (L k + j.val) % 2 = 0 then D ((L k + j.val) / 2)
      else if h0 : j.val = 0 then 1
      else
        let idx := (j.val - (if L k % 2 = 0 then 1 else 2)) / 2
        if hidx : idx < t then (if v ⟨idx, hidx⟩ then 2 else 1) else 1
  have hmk_len (v : Fin t → Bool) : (mkList v).length = len_x := by simp [mkList]
  have hmk_lt (v : Fin t → Bool) : ∀ b ∈ mkList v, b < 10 := by
    intro b hb
    simp only [mkList, List.mem_ofFn] at hb
    rcases hb with ⟨j, rfl⟩
    by_cases h1 : (L k + j.val) % 2 = 0
    · simp only [h1, ↓reduceIte]
      exact D_lt_ten _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val = 0
      · simp only [h2, ↓reduceDIte]; decide
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : (j.val - (if L k % 2 = 0 then 1 else 2)) / 2 < t
        · simp only [h3, ↓reduceDIte]
          cases v ⟨(j.val - (if L k % 2 = 0 then 1 else 2)) / 2, h3⟩ <;> decide
        · simp only [h3, ↓reduceDIte]; decide
  have hmk_head (v : Fin t → Bool) : (mkList v).getD 0 0 ≠ 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hmk_len]; exact hlen_pos)]
    simp only [mkList, List.getElem_ofFn]
    split_ifs with hev
    · rw [add_zero] at hev ⊢
      exact D_half_ne_zero_of_even k hev
    · decide
  have hmk_self (v : Fin t → Bool) :
      ∀ j < (mkList v).length, (L k + j) % 2 = 0 → (mkList v).getD j 0 = D ((L k + j) / 2) := by
    intro j hj hev
    rw [List.getD_eq_getElem _ _ hj]
    simp only [mkList, List.getElem_ofFn, hev, ↓reduceIte]
  have hmk_at_odd (v : Fin t → Bool) (i : Fin t) :
      (mkList v).getD (oddPos i) 0 = if v i then 2 else 1 := by
    have hlt := hoddPos_lt i
    rw [List.getD_eq_getElem _ _ (by rw [hmk_len]; exact hlt)]
    simp only [mkList, List.getElem_ofFn]
    have hnot_ev : ¬ (L k + oddPos i) % 2 = 0 := by have := hoddPos_odd i; omega
    have hnot_0 : ¬ oddPos i = 0 := Nat.ne_of_gt (hoddPos_pos i)
    simp only [hnot_ev, hnot_0, ↓reduceDIte, ↓reduceIte]
    have hidx_eq : (oddPos i - (if L k % 2 = 0 then 1 else 2)) / 2 = i.val := by
      dsimp [oddPos]
      split_ifs <;> omega
    simp only [hidx_eq, i.isLt, ↓reduceDIte]
  let val (v : Fin t → Bool) : ℕ := Nat.ofDigits 10 (mkList v).reverse
  have hmk_ne (v : Fin t → Bool) : mkList v ≠ [] :=
    List.ne_nil_of_length_pos (by rw [hmk_len]; exact hlen_pos)
  have hval_inj : Function.Injective val := by
    intro v1 v2 heq
    have hd1 := digitsMSB_ofDigits (hmk_ne v1) (hmk_lt v1) (hmk_head v1)
    have hd2 := digitsMSB_ofDigits (hmk_ne v2) (hmk_lt v2) (hmk_head v2)
    have hlist : mkList v1 = mkList v2 := by rw [← hd1, ← hd2]; exact congrArg digitsMSB heq
    funext i
    have hi := congrArg (fun l => l.getD (oddPos i) 0) hlist
    rw [hmk_at_odd v1 i, hmk_at_odd v2 i] at hi
    cases hv1 : v1 i <;> cases hv2 : v2 i <;> simp_all
  have hcard_lt : (terms k).toFinset.card < (Finset.univ.image val).card := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have h1 : (terms k).toFinset.card ≤ (terms k).length := List.toFinset_card_le _
    rw [terms_length] at h1
    have h2 : k ≤ L k := le_L k
    have h3 : L k < 2 ^ t := two_pow_gt_linear (L k) hL
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_image] at hy_img
  rcases hy_img with ⟨v, _, rfl⟩
  have hfresh : val v ∉ terms k := by simpa [List.mem_toFinset] using hy_not
  have hext : Extendable (terms k ++ [val v]) :=
    extendable_of_odd_end k (mkList v) (hmk_ne v)
      (hmk_lt v) (hmk_head v) (by rw [hmk_len]; exact hodd)
      (by rw [hmk_len]; exact hlen_le) (hmk_self v) hfresh
  have hle : seq k ≤ val v := by
    have hseq : seq k = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
      unfold seq a
      simp only [Nat.add_sub_cancel]
      rw [show terms (k + 1) = terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}] from rfl,
        List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
      rfl
    rw [hseq]
    exact Nat.sInf_le hext
  have hv_pos : 0 < val v := ofDigits_pos (hmk_ne v) (hmk_lt v) (hmk_head v)
  have hlen_le_v := le_digitsMSB_length_of_le (seq_pos k) hv_pos hle
  have hdv : digitsMSB (val v) = mkList v := digitsMSB_ofDigits (hmk_ne v) (hmk_lt v) (hmk_head v)
  rw [hdv, hmk_len] at hlen_le_v
  exact le_trans hlen_le_v hlen_le_half

private lemma exists_all_len_ge (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, B ≤ (digitsMSB (seq k)).length := by
  classical
  have hfin : (seq ⁻¹' (Finset.range (10 ^ B) : Set ℕ)).Finite :=
    (Finset.finite_toSet _).preimage seq_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun k hk => ?_⟩
  have hge : 10 ^ B ≤ seq k := by
    by_contra hlt
    push Not at hlt
    have hmem : k ∈ seq ⁻¹' (Finset.range (10 ^ B) : Set ℕ) := by
      simpa [Finset.mem_range] using hlt
    have := hM hmem
    omega
  have hlt_pow : seq k < 10 ^ (digitsMSB (seq k)).length := by
    have h1 := ofDigits_lt_pow (Nat.digits 10 (seq k)) (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits] at h1
    simpa [digitsMSB, List.length_reverse] using h1
  have hpow_lt : 10 ^ B < 10 ^ (digitsMSB (seq k)).length := lt_of_le_of_lt hge hlt_pow
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpow_lt)

private lemma exists_prefix_len_bound (K : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ j < K, (digitsMSB (seq j)).length < B := by
  refine ⟨1 + (Finset.range K).sum (fun j => (digitsMSB (seq j)).length), by omega, fun j hj => ?_⟩
  have hle : (digitsMSB (seq j)).length ≤ (Finset.range K).sum (fun i => (digitsMSB (seq i)).length) :=
    Finset.single_le_sum (f := fun i => (digitsMSB (seq i)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  omega

private lemma exists_bracket (x : ℕ) : ∃ k : ℕ, L k ≤ x ∧ x < L (k + 1) := by
  classical
  have hex : ∃ n : ℕ, x < L n := ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (le_L (x + 1))⟩
  let n := Nat.find hex
  have hn : x < L n := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this, L_zero] at hn
    omega
  refine ⟨n - 1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show n - 1 < n by omega) hlt
  · rwa [Nat.sub_add_cancel hn0]

private def spacing : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * spacing ((n + 3) / 2)

private lemma spacing_ge_two_mul : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ spacing n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [spacing]
    | n + 2 =>
      rw [spacing]
      have hc1 : 1 ≤ (n + 3) / 2 := by omega
      have hclt : (n + 3) / 2 < n + 2 := by omega
      have hih := ih ((n + 3) / 2) hclt hc1
      omega

private lemma spacing_even (n : ℕ) (hn : 1 ≤ n) : spacing n % 2 = 0 := by
  match n with
  | 0 => omega
  | 1 => simp [spacing]
  | n + 2 => simp [spacing]

private lemma place_copies_in_term
    (K B n S T k p0 : ℕ) (w : List ℕ)
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hw_len : w.length = n) (hw_lt : ∀ b ∈ w, b < 10)
    (hS_ge : 2 * n ≤ S) (hS_ev : S % 2 = 0) (hp0_ev : p0 % 2 = 0)
    (hB_pos : 1 ≤ B) (hB_pre : ∀ j < K, (digitsMSB (seq j)).length < B)
    (hLK_ge : 32 ≤ L K) (hKk : K ≤ k)
    (hLk_le_p0 : L k ≤ p0)
    (h_end_lt : p0 + (T - 1) * S + n + 2 < L (k + 1))
    (hB_lt : L k + B + 2 < L (k + 1))
    (hmatch : ∀ t < T, ∀ q : ℕ, 2 * q < n → D ((p0 + t * S + 2 * q) / 2) = w.getD (2 * q) 0) :
    ∃ r ≥ L K, ∀ t < T, ∀ i < n, D (r + t * S + i) = w.getD i 0 := by
  set end0 : ℕ := max (p0 + (T - 1) * S + n) (L k + B)
  set p' : ℕ := if end0 % 2 = 1 then end0 else end0 + 1
  have hp'_odd : p' % 2 = 1 := by dsimp [p']; split_ifs <;> omega
  have hp'_ge_end : end0 ≤ p' := by dsimp [p']; split_ifs <;> omega
  have hp'_le_end : p' ≤ end0 + 1 := by dsimp [p']; split_ifs <;> omega
  have hp'_lt : p' < L (k + 1) := by
    have hmax : end0 + 1 < L (k + 1) := by
      dsimp only [end0]
      rcases le_total (p0 + (T - 1) * S + n) (L k + B) with hm | hm
      · rw [max_eq_right hm]; omega
      · rw [max_eq_left hm]; omega
    omega
  set len_x : ℕ := p' - L k
  have hlen_ge_B : B ≤ len_x := by
    have : L k + B ≤ p' := le_trans (le_max_right _ _) hp'_ge_end
    omega
  have hlen_pos : 0 < len_x := by omega
  have hLk_p' : L k + len_x = p' := by
    have : L k ≤ p' := le_trans (by omega) hp'_ge_end
    omega
  have hlen_lt_seq : len_x < (digitsMSB (seq k)).length := by
    have := L_succ k
    omega
  have hLk_ge32 : 32 ≤ L k := le_trans hLK_ge (L_strictMono.monotone hKk)
  have hlen_le_Lk : len_x ≤ L k := by
    have hhalf := seq_len_le_half_L k hLk_ge32
    omega
  let dx : List ℕ :=
    List.ofFn fun j : Fin len_x =>
      if p0 ≤ L k + j.val ∧ L k + j.val < p0 + T * S ∧ (L k + j.val - p0) % S < n then
        w.getD ((L k + j.val - p0) % S) 0
      else if (L k + j.val) % 2 = 0 then D ((L k + j.val) / 2)
      else 1
  have hdx_len : dx.length = len_x := by simp [dx]
  have hdx_ne : dx ≠ [] := List.ne_nil_of_length_pos (by rw [hdx_len]; exact hlen_pos)
  have hdx_lt : ∀ b ∈ dx, b < 10 := by
    intro b hb
    simp only [dx, List.mem_ofFn] at hb
    rcases hb with ⟨j, rfl⟩
    split_ifs with h1 h2
    · rw [List.getD_eq_getElem _ _ (by rw [hw_len]; exact h1.2.2)]
      exact hw_lt _ (List.getElem_mem _)
    · exact D_lt_ten _
    · decide
  have hdx_self : ∀ j < dx.length, (L k + j) % 2 = 0 → dx.getD j 0 = D ((L k + j) / 2) := by
    intro j hj hev
    rw [List.getD_eq_getElem _ _ hj]
    simp only [dx, List.getElem_ofFn]
    split_ifs with h1
    · set off := L k + j - p0
      set t := off / S
      set r := off % S
      have ht : t < T := by
        dsimp [t, off]
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega
      have hr_lt : r < n := h1.2.2
      have hoff_eq : L k + j = p0 + t * S + r := by
        have hdiv : S * t + r = off := Nat.div_add_mod off S
        have : t * S + r = off := by rw [mul_comm]; exact hdiv
        omega
      have htS_ev : (t * S) % 2 = 0 := by
        rw [Nat.mul_mod, hS_ev]
        simp
      have hr_ev : r % 2 = 0 := by omega
      have hr_eq : r = 2 * (r / 2) := by omega
      have h2q : 2 * (r / 2) < n := by omega
      have hm := hmatch t ht (r / 2) h2q
      rw [← hr_eq, ← hoff_eq] at hm
      exact hm.symm
    · rfl
  have hdx_head : dx.getD 0 0 ≠ 0 := by
    by_cases hev : L k % 2 = 0
    · have hs := hdx_self 0 (by rw [hdx_len]; exact hlen_pos) (by simpa using hev)
      rw [add_zero] at hs
      rw [hs]
      exact D_half_ne_zero_of_even k hev
    · rw [List.getD_eq_getElem _ _ (by rw [hdx_len]; exact hlen_pos)]
      simp only [dx, List.getElem_ofFn, add_zero]
      have hnot_ge : ¬ p0 ≤ L k := by omega
      simp [hnot_ge, hev]
  obtain ⟨m, hmk, hdm⟩ := cand_mem_terms k dx hdx_ne hdx_lt hdx_head
    (by rw [hdx_len, hLk_p']; exact hp'_odd) (by rw [hdx_len]; exact hlen_le_Lk)
    hdx_self (by rw [hdx_len]; exact hlen_lt_seq)
  have hKm : K ≤ m := by
    by_contra hlt
    push Not at hlt
    have hltB := hB_pre m hlt
    rw [hdm, hdx_len] at hltB
    omega
  refine ⟨L m + (p0 - L k), le_trans (L_strictMono.monotone hKm) (Nat.le_add_right _ _), ?_⟩
  intro t ht i hi
  have hj_lt : (p0 - L k) + t * S + i < len_x := by
    have h1 : t ≤ T - 1 := by omega
    have h2 : t * S ≤ (T - 1) * S := Nat.mul_le_mul_right S h1
    have h3 : p0 + (T - 1) * S + n ≤ p' := le_trans (le_max_left _ _) hp'_ge_end
    omega
  have hD_eq : D (L m + (p0 - L k) + t * S + i) = dx.getD ((p0 - L k) + t * S + i) 0 := by
    rw [show L m + (p0 - L k) + t * S + i = L m + ((p0 - L k) + t * S + i) by omega]
    rw [D_of_term m _ (by rw [hdm, hdx_len]; exact hj_lt), hdm]
  rw [hD_eq, List.getD_eq_getElem _ _ (by rw [hdx_len]; exact hj_lt)]
  simp only [dx, List.getElem_ofFn]
  have hsub_eq : L k + ((p0 - L k) + t * S + i) - p0 = t * S + i := by omega
  have hmod : (t * S + i) % S = i := by
    rw [Nat.mul_add_mod_of_lt (by omega : i < S)]
  have hcond1 : p0 ≤ L k + ((p0 - L k) + t * S + i) := by omega
  have hcond2 : L k + ((p0 - L k) + t * S + i) < p0 + T * S := by
    have h1 : t + 1 ≤ T := ht
    have h2 : (t + 1) * S ≤ T * S := Nat.mul_le_mul_right S h1
    rw [add_mul, one_mul] at h2
    omega
  simp only [hcond1, hcond2, hsub_eq, hmod, hi, and_self, ↓reduceIte]

private lemma block_copies :
    ∀ n : ℕ, 1 ≤ n → ∀ w : List ℕ, w.length = n → (∀ b ∈ w, b < 10) →
      ∀ T N0 : ℕ, 1 ≤ T →
        ∃ r ≥ N0, ∀ t < T, ∀ i < n, D (r + t * spacing n + i) = w.getD i 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn w hw_len hw_lt T N0 hT
    by_cases hn1 : n = 1
    · subst hn1
      set b : ℕ := w.getD 0 0
      have hb : b < 10 := by
        dsimp only [b]
        rw [List.getD_eq_getElem _ _ (by rw [hw_len]; decide)]
        exact hw_lt _ (List.getElem_mem _)
      set K : ℕ := max N0 32
      have hLK_N0 : N0 ≤ L K := le_trans (le_max_left _ _) (le_L K)
      have hLK_32 : 32 ≤ L K := le_trans (le_max_right _ _) (le_L K)
      obtain ⟨B, hB_pos, hB_pre⟩ := exists_prefix_len_bound K
      obtain ⟨K2, hK2⟩ := exists_all_len_ge (B + 2 * T + 6)
      set k : ℕ := max K K2
      have hKk : K ≤ k := le_max_left _ _
      have hLk_32 : 32 ≤ L k := le_trans hLK_32 (L_strictMono.monotone hKk)
      have hlen_k : B + 2 * T + 6 ≤ (digitsMSB (seq k)).length := hK2 k (le_max_right _ _)
      set len0 : ℕ := B + 2 * T + 3
      set len_x : ℕ := if (L k + len0) % 2 = 1 then len0 else len0 + 1
      have hodd : (L k + len_x) % 2 = 1 := by dsimp [len_x]; split_ifs <;> omega
      have hlen_ge_B : B ≤ len_x := by dsimp [len_x, len0]; split_ifs <;> omega
      have hlen_ge_T : 2 * T + 3 ≤ len_x := by dsimp [len_x, len0]; split_ifs <;> omega
      have hlen_lt_k : len_x < (digitsMSB (seq k)).length := by
        dsimp [len_x, len0]; split_ifs <;> omega
      have hlen_le_Lk : len_x ≤ L k := le_trans (Nat.le_of_lt hlen_lt_k)
        (le_trans (seq_len_le_half_L k hLk_32) (Nat.div_le_self _ _))
      let dx : List ℕ :=
        List.ofFn fun j : Fin len_x =>
          if (L k + j.val) % 2 = 0 then D ((L k + j.val) / 2)
          else if j.val = 0 then 1
          else b
      have hdx_len : dx.length = len_x := by simp [dx]
      have hdx_ne : dx ≠ [] := List.ne_nil_of_length_pos (by rw [hdx_len]; omega)
      have hdx_lt : ∀ d ∈ dx, d < 10 := by
        intro d hd
        simp only [dx, List.mem_ofFn] at hd
        rcases hd with ⟨j, rfl⟩
        split_ifs
        · exact D_lt_ten _
        · decide
        · exact hb
      have hdx_head : dx.getD 0 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hdx_len]; omega)]
        simp only [dx, List.getElem_ofFn, add_zero]
        split_ifs with hev
        · exact D_half_ne_zero_of_even k hev
        · decide
      have hdx_self : ∀ j < dx.length, (L k + j) % 2 = 0 → dx.getD j 0 = D ((L k + j) / 2) := by
        intro j hj hev
        rw [List.getD_eq_getElem _ _ hj]
        simp only [dx, List.getElem_ofFn, hev, ↓reduceIte]
      obtain ⟨m, hmk, hdm⟩ := cand_mem_terms k dx hdx_ne hdx_lt hdx_head
        (by rw [hdx_len]; exact hodd) (by rw [hdx_len]; exact hlen_le_Lk)
        hdx_self (by rw [hdx_len]; exact hlen_lt_k)
      have hKm : K ≤ m := by
        by_contra hlt
        push Not at hlt
        have hltB := hB_pre m hlt
        rw [hdm, hdx_len] at hltB
        omega
      set off0 : ℕ := if L k % 2 = 0 then 1 else 2
      refine ⟨L m + off0, le_trans hLK_N0 (le_trans (L_strictMono.monotone hKm) (Nat.le_add_right _ _)), ?_⟩
      intro t ht i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [add_zero, spacing]
      have hj_lt : off0 + t * 2 < len_x := by dsimp [off0]; split_ifs <;> omega
      rw [show L m + off0 + t * 2 = L m + (off0 + t * 2) by omega]
      rw [D_of_term m _ (by rw [hdm, hdx_len]; exact hj_lt), hdm]
      rw [List.getD_eq_getElem _ _ (by rw [hdx_len]; exact hj_lt)]
      simp only [dx, List.getElem_ofFn]
      have hnot_ev : ¬ (L k + (off0 + t * 2)) % 2 = 0 := by dsimp [off0]; split_ifs <;> omega
      have hoff0_ne : off0 ≠ 0 := by
        show (if L k % 2 = 0 then 1 else 2) ≠ 0
        split_ifs <;> decide
      simp [hnot_ev, hoff0_ne, b]
    · have hn2 : 2 ≤ n := by omega
      set c : ℕ := (n + 1) / 2
      have hc1 : 1 ≤ c := by omega
      have hclt : c < n := by omega
      have hS_eq : spacing n = 2 * spacing c := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
        simp only [spacing, c, show n' + 2 + 1 = n' + 3 by omega]
      set S : ℕ := spacing n
      have hS_ge : 2 * n ≤ S := spacing_ge_two_mul n hn
      have hS_ev : S % 2 = 0 := spacing_even n hn
      let u : List ℕ := List.ofFn fun q : Fin c => w.getD (2 * q.val) 0
      have hu_len : u.length = c := by simp [u]
      have hu_lt : ∀ b ∈ u, b < 10 := by
        intro b hb
        simp only [u, List.mem_ofFn] at hb
        rcases hb with ⟨q, rfl⟩
        have h2q : 2 * q.val < n := by omega
        rw [List.getD_eq_getElem _ _ (by rw [hw_len]; exact h2q)]
        exact hw_lt _ (List.getElem_mem _)
      set K : ℕ := max N0 32
      have hLK_N0 : N0 ≤ L K := le_trans (le_max_left _ _) (le_L K)
      have hLK_32 : 32 ≤ L K := le_trans (le_max_right _ _) (le_L K)
      obtain ⟨B, hB_pos, hB_pre⟩ := exists_prefix_len_bound K
      set W : ℕ := B + (2 * T + 2) * S + n + 10
      obtain ⟨K2raw, hK2raw⟩ := exists_all_len_ge (2 * W)
      set K2 : ℕ := max K K2raw
      have hKK2 : K ≤ K2 := le_max_left _ _
      have hK2 : ∀ k ≥ K2, 2 * W ≤ (digitsMSB (seq k)).length :=
        fun k hk => hK2raw k (le_trans (le_max_right _ _) hk)
      obtain ⟨r0, hr0_ge, hr0_match⟩ := ih c hclt hc1 u hu_len hu_lt (2 * T + 2) (L K2 + 1) (by omega)
      let pos (t : ℕ) : ℕ := 2 * r0 + t * S
      have hpos_ev (t : ℕ) : pos t % 2 = 0 := by
        have htS : (t * S) % 2 = 0 := by rw [Nat.mul_mod, hS_ev]; simp
        dsimp only [pos]
        omega
      have hpos_match (t : ℕ) (ht : t < 2 * T + 2) (q : ℕ) (hq : 2 * q < n) :
          D ((pos t + 2 * q) / 2) = w.getD (2 * q) 0 := by
        have hqc : q < c := by omega
        have hdiv : (pos t + 2 * q) / 2 = r0 + t * spacing c + q := by
          dsimp only [pos]
          rw [show S = 2 * spacing c from hS_eq]
          rw [show 2 * r0 + t * (2 * spacing c) + 2 * q = 2 * (r0 + t * spacing c + q) by ring]
          exact Nat.mul_div_right _ (by decide)
        rw [hdiv]
        have hm := hr0_match t ht q hqc
        rw [hm, List.getD_eq_getElem _ _ (by rw [hu_len]; exact hqc)]
        simp [u]
      obtain ⟨k, hLk_le, hlt_Lk1⟩ := exists_bracket (pos 0)
      have hK2_le_k : K2 ≤ k := by
        have h1 : L K2 < L (k + 1) := lt_of_lt_of_le (by dsimp [pos]; omega) (Nat.le_of_lt hlt_Lk1)
        have h2 : K2 < k + 1 := L_strictMono.lt_iff_lt.mp h1
        omega
      have hKk : K ≤ k := le_trans hKK2 hK2_le_k
      by_cases hcase : pos (T - 1) + n + 2 < L (k + 1)
      · have hB_lt : L k + B + 2 < L (k + 1) := by
          have := hK2 k hK2_le_k
          rw [L_succ]
          omega
        obtain ⟨r, hr_ge, hr_ok⟩ := place_copies_in_term K B n S T k (pos 0) w
          hn hT hw_len hw_lt hS_ge hS_ev (hpos_ev 0) hB_pos hB_pre hLK_32 hKk hLk_le
          (by simpa [pos] using hcase) hB_lt
          (fun t ht q hq => by simpa [pos] using hpos_match t (by omega) q hq)
        exact ⟨r, le_trans hLK_N0 hr_ge, hr_ok⟩
      · push Not at hcase
        have hLk1_lt : L (k + 1) ≤ pos (T + 1) := by
          have h1 : pos (T - 1) + n + 2 ≤ pos (T + 1) := by
            dsimp [pos]
            have : (T - 1) * S + 2 * S = (T + 1) * S := by
              rw [← add_mul]
              congr 1
              omega
            omega
          exact le_trans hcase h1
        have hK2_le_k1 : K2 ≤ k + 1 := by omega
        have hlen_k1 : 2 * W ≤ (digitsMSB (seq (k + 1))).length := hK2 (k + 1) hK2_le_k1
        have h_end_lt : pos (T + 1) + (T - 1) * S + n + 2 < L (k + 2) := by
          have h1 : pos (T + 1) + (T - 1) * S = pos (2 * T) := by
            dsimp [pos]
            have : (T + 1) * S + (T - 1) * S = (2 * T) * S := by
              rw [← add_mul]
              congr 1
              omega
            omega
          rw [h1, L_succ (k + 1)]
          have h2 : pos 0 < L (k + 1) := hlt_Lk1
          have hTS : (2 * T) * S ≤ (2 * T + 2) * S := Nat.mul_le_mul_right S (by omega)
          dsimp only [pos] at h2 ⊢
          omega
        have hB_lt : L (k + 1) + B + 2 < L (k + 2) := by
          rw [L_succ (k + 1)]
          omega
        obtain ⟨r, hr_ge, hr_ok⟩ := place_copies_in_term K B n S T (k + 1) (pos (T + 1)) w
          hn hT hw_len hw_lt hS_ge hS_ev (hpos_ev (T + 1)) hB_pos hB_pre hLK_32 (by omega)
          hLk1_lt h_end_lt hB_lt
          (fun t ht q hq => by
            have hadd : pos (T + 1) + t * S = pos (T + 1 + t) := by
              dsimp [pos]; ring
            rw [hadd]
            exact hpos_match (T + 1 + t) (by omega) q hq)
        exact ⟨r, le_trans hLK_N0 hr_ge, hr_ok⟩

private lemma place_suffix_at_odd_end
    (d d' c k p' m : ℕ) (s : List ℕ)
    (hs_len : s.length = d') (hs_lt : ∀ b ∈ s, b < 10)
    (hd'_odd : d' = 2 * c - 1) (hc1 : 1 ≤ c)
    (hm_mod : ∀ pref : List ℕ, Nat.ofDigits 10 (pref ++ s).reverse % 10 ^ d = m)
    (hLk_32 : 32 ≤ L k)
    (h_room : L k + d' + 1 ≤ p') (hp'_lt : p' < L (k + 1)) (hp'_odd : p' % 2 = 1)
    (hmatch : ∀ q < c, D ((p' - d' + 2 * q) / 2) = s.getD (2 * q) 0) :
    ∃ n : ℕ, 1 ≤ n ∧ a n % 10 ^ d = m := by
  set len_x : ℕ := p' - L k
  set pref_len : ℕ := len_x - d'
  have hpref_pos : 1 ≤ pref_len := by omega
  have hlen_eq : pref_len + d' = len_x := by omega
  have hLk_p' : L k + len_x = p' := by omega
  have hlen_lt : len_x < (digitsMSB (seq k)).length := by
    have := L_succ k
    omega
  have hlen_le_Lk : len_x ≤ L k :=
    le_trans (Nat.le_of_lt hlen_lt) (le_trans (seq_len_le_half_L k hLk_32) (Nat.div_le_self _ _))
  let pref : List ℕ :=
    List.ofFn fun j : Fin pref_len =>
      if (L k + j.val) % 2 = 0 then D ((L k + j.val) / 2) else 1
  let dx : List ℕ := pref ++ s
  have hpref_len : pref.length = pref_len := by simp [pref]
  have hdx_len : dx.length = len_x := by simp [dx, hpref_len, hs_len, hlen_eq]
  have hdx_ne : dx ≠ [] := List.ne_nil_of_length_pos (by rw [hdx_len]; omega)
  have hdx_lt : ∀ b ∈ dx, b < 10 := by
    intro b hb
    simp only [dx, List.mem_append] at hb
    rcases hb with hb | hb
    · simp only [pref, List.mem_ofFn] at hb
      rcases hb with ⟨j, rfl⟩
      split_ifs
      · exact D_lt_ten _
      · decide
    · exact hs_lt b hb
  have hdx_head : dx.getD 0 0 ≠ 0 := by
    rw [List.getD_append _ _ _ _ (by rw [hpref_len]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [hpref_len]; omega)]
    simp only [pref, List.getElem_ofFn, add_zero]
    split_ifs with hev
    · exact D_half_ne_zero_of_even k hev
    · decide
  have hdx_self : ∀ j < dx.length, (L k + j) % 2 = 0 → dx.getD j 0 = D ((L k + j) / 2) := by
    intro j hj hev
    by_cases hjp : j < pref_len
    · rw [List.getD_append _ _ _ _ (by rw [hpref_len]; exact hjp)]
      rw [List.getD_eq_getElem _ _ (by rw [hpref_len]; exact hjp)]
      simp only [pref, List.getElem_ofFn, hev, ↓reduceIte]
    · rw [List.getD_append_right _ _ _ _ (by rw [hpref_len]; omega)]
      rw [hpref_len]
      set i : ℕ := j - pref_len
      have hi_lt : i < d' := by rw [hdx_len] at hj; omega
      have hstart : L k + pref_len = p' - d' := by omega
      have hstart_ev : (p' - d') % 2 = 0 := by omega
      have hi_ev : i % 2 = 0 := by omega
      have hq_lt : i / 2 < c := by omega
      have h2q : 2 * (i / 2) = i := by omega
      have hm := hmatch (i / 2) hq_lt
      rw [h2q] at hm
      have hpos_eq : p' - d' + i = L k + j := by omega
      rw [hpos_eq] at hm
      exact hm.symm
  obtain ⟨j, hjk, hdj⟩ := cand_mem_terms k dx hdx_ne hdx_lt hdx_head
    (by rw [hdx_len, hLk_p']; exact hp'_odd) (by rw [hdx_len]; exact hlen_le_Lk)
    hdx_self (by rw [hdx_len]; exact hlen_lt)
  have hseqj : seq j = Nat.ofDigits 10 dx.reverse := by
    have h1 : digitsMSB (seq j) = digitsMSB (Nat.ofDigits 10 dx.reverse) := by
      rw [hdj, digitsMSB_ofDigits hdx_ne hdx_lt hdx_head]
    have h2 : Nat.digits 10 (seq j) = Nat.digits 10 (Nat.ofDigits 10 dx.reverse) := by
      simpa [digitsMSB] using h1
    rw [← Nat.ofDigits_digits 10 (seq j), h2, Nat.ofDigits_digits]
  refine ⟨j + 1, by omega, ?_⟩
  change seq j % 10 ^ d = m
  rw [hseqj]
  exact hm_mod pref

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2.H1 := by
  intro d m hm_pos hm_lt
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    simp at hm_lt
    omega
  set d' : ℕ := if d % 2 = 1 then d else d + 1
  have hd'_odd_val : d' % 2 = 1 := by dsimp [d']; split_ifs <;> omega
  have hd_le : d ≤ d' := by dsimp [d']; split_ifs <;> omega
  set c : ℕ := (d' + 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hd'_eq : d' = 2 * c - 1 := by omega
  let s : List ℕ := (if d % 2 = 1 then [] else [1]) ++ padDigits d m
  have hs_len : s.length = d' := by
    dsimp [s, d']
    split_ifs <;> simp [padDigits_length]
  have hs_lt : ∀ b ∈ s, b < 10 := by
    intro b hb
    dsimp [s] at hb
    split_ifs at hb with hpar
    · simpa using padDigits_lt_ten d m b hb
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with rfl | hb
      · decide
      · exact padDigits_lt_ten d m b hb
  have hm_mod : ∀ pref : List ℕ, Nat.ofDigits 10 (pref ++ s).reverse % 10 ^ d = m := by
    intro pref
    have heq : pref ++ s = (pref ++ if d % 2 = 1 then [] else [1]) ++ padDigits d m := by
      simp [s, List.append_assoc]
    rw [heq]
    have hmod := ofDigits_append_mod (pref ++ if d % 2 = 1 then [] else [1])
      (padDigits d m) (padDigits_lt_ten d m)
    rw [padDigits_length, ofDigits_padDigits_reverse d m hm_lt] at hmod
    exact hmod
  let u : List ℕ := List.ofFn fun q : Fin c => s.getD (2 * q.val) 0
  have hu_len : u.length = c := by simp [u]
  have hu_lt : ∀ b ∈ u, b < 10 := by
    intro b hb
    simp only [u, List.mem_ofFn] at hb
    rcases hb with ⟨q, rfl⟩
    have h2q : 2 * q.val < d' := by omega
    rw [List.getD_eq_getElem _ _ (by rw [hs_len]; exact h2q)]
    exact hs_lt _ (List.getElem_mem _)
  set Su : ℕ := spacing c
  have hSu_ge : 2 * c ≤ Su := spacing_ge_two_mul c hc1
  have h2Su_ge : d' + 2 ≤ 2 * Su := by
    have : 2 * (2 * c) ≤ 2 * Su := Nat.mul_le_mul_left 2 hSu_ge
    omega
  obtain ⟨K2raw, hK2raw⟩ := exists_all_len_ge (4 * (d' + 2 * Su + 10))
  set K2 : ℕ := max 32 K2raw
  have hLK2_32 : 32 ≤ L K2 := le_trans (le_max_left _ _) (le_L K2)
  have hK2 : ∀ k ≥ K2, 4 * (d' + 2 * Su + 10) ≤ (digitsMSB (seq k)).length :=
    fun k hk => hK2raw k (le_trans (le_max_right _ _) hk)
  obtain ⟨r0, hr0_ge, hr0_match⟩ := block_copies c hc1 u hu_len hu_lt 2 (L K2 + 1) (by decide)
  set p0 : ℕ := 2 * (r0 + c) - 1
  set p1 : ℕ := p0 + 2 * Su
  have hp0_odd : p0 % 2 = 1 := by omega
  have hp1_odd : p1 % 2 = 1 := by omega
  have hp0_match : ∀ q < c, D ((p0 - d' + 2 * q) / 2) = s.getD (2 * q) 0 := by
    intro q hq
    have hdiv : (p0 - d' + 2 * q) / 2 = r0 + q := by omega
    rw [hdiv]
    have hm := hr0_match 0 (by decide) q hq
    simp only [zero_mul, add_zero] at hm
    rw [hm, List.getD_eq_getElem _ _ (by rw [hu_len]; exact hq)]
    simp [u]
  have hp1_match : ∀ q < c, D ((p1 - d' + 2 * q) / 2) = s.getD (2 * q) 0 := by
    intro q hq
    have hdiv : (p1 - d' + 2 * q) / 2 = r0 + Su + q := by omega
    rw [hdiv]
    have hm := hr0_match 1 (by decide) q hq
    simp only [one_mul] at hm
    rw [hm, List.getD_eq_getElem _ _ (by rw [hu_len]; exact hq)]
    simp [u]
  have hp0_pos : 1 ≤ p0 := by omega
  obtain ⟨k, hLk_le, hlt_Lk1⟩ := exists_bracket (p0 - 1)
  have hLk_lt_p0 : L k < p0 := by omega
  have hp0_le_Lk1 : p0 ≤ L (k + 1) := by omega
  have hK2_le_k : K2 ≤ k := by
    have h1 : L K2 < L (k + 1) := lt_of_lt_of_le (by omega) hp0_le_Lk1
    have h2 : K2 < k + 1 := L_strictMono.lt_iff_lt.mp h1
    omega
  have hLk_32 : 32 ≤ L k := le_trans hLK2_32 (L_strictMono.monotone hK2_le_k)
  by_cases hA : L k + d' + 1 ≤ p0 ∧ p0 < L (k + 1)
  · exact place_suffix_at_odd_end d d' c k p0 m s hs_len hs_lt hd'_eq hc1 hm_mod
      hLk_32 hA.1 hA.2 hp0_odd hp0_match
  · by_cases hB : p0 < L k + d' + 1
    · have hp1_room : L k + d' + 1 ≤ p1 := by omega
      have hp1_lt : p1 < L (k + 1) := by
        have := hK2 k hK2_le_k
        rw [L_succ]
        omega
      exact place_suffix_at_odd_end d d' c k p1 m s hs_len hs_lt hd'_eq hc1 hm_mod
        hLk_32 hp1_room hp1_lt hp1_odd hp1_match
    · have hp0_eq : p0 = L (k + 1) := by omega
      have hp1_room : L (k + 1) + d' + 1 ≤ p1 := by omega
      have hp1_lt : p1 < L (k + 2) := by
        have := hK2 (k + 1) (by omega)
        rw [L_succ (k + 1)]
        omega
      have hLk1_32 : 32 ≤ L (k + 1) := le_trans hLk_32 (L_strictMono.monotone (Nat.le_succ k))
      exact place_suffix_at_odd_end d d' c (k + 1) p1 m s hs_len hs_lt hd'_eq hc1 hm_mod
        hLk1_32 hp1_room hp1_lt hp1_odd hp1_match
