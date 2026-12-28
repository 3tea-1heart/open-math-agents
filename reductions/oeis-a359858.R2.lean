import OMAStatements.S_oeis_a359858

-- Credit: @bjquinn
/-!
# OEIS A359858. Matching earlier sums at strict descents

Scott R. Shannon's sequence, Lean statement credited to Sudharsan Rajendiran.
The reflection argument builds on @Ho2ru, desk #2697074, #2697137,
#2697158 and #2697270. The last of these describes a model walk only.
Here the two available sums come from actual chosen edges. Neither
hypothesis needs a word occurrence test or a prescribed dyadic scale.

Write R(i) = a(i) + a(i+1). For an offset m, take i ≤ j,k with
m < a(i), m < s = R(k), and a(i) + s = m + R(j), where R(j) < R(i).
Thus s < R(j). At i the word for R(j) is still absent. The partner
z = R(j) - a(i) = s - m is positive and smaller than the chosen successor.
It must have occurred, at some l ≤ i. At l the word for R(k) is absent too.
If m never occurs, a(l+1) < m, and in fact l < i. Hence s - R(l)
is in [1,m), and different lower sums s require different shortfalls.

H1 asks for a first lower sum at each positive offset. H2 asks for a new
one outside any nonempty finite family for which such shortfalls can be
assigned. For a fixed m, no expansion is needed beyond m distinct lower
sums. A single lower sum with no earlier sum in (s-m,s) can already make
the matching impossible. Both hypotheses are open.
-/

namespace OMA.R_oeis_a359858_R2
open OMA.S_oeis_a359858

/-- Every positive offset occurs in a strict descent of three actual edge sums. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ i j k : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < a k + a (k+1) ∧
    a i + (a k + a (k+1)) = m + (a j + a (j+1)) ∧ a j + a (j+1) < a i + a (i+1)

/-- Expansion for nonempty finite families admitting a matching of earlier shortfalls.
Only the sums of chosen edges and their order enter the matching test. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Set ℕ), 0 < m → S.Finite → S.Nonempty →
    (∃ d : S → ℕ, Function.Injective d ∧ ∀ s : S, 0 < d s ∧ d s < m ∧
      ∃ i j k l : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < s.val ∧ a k + a (k+1) = s.val ∧
        a i + s.val = m + (a j + a (j+1)) ∧ a j + a (j+1) < a i + a (i+1) ∧
        l < i ∧ a l + a (l+1) + d s = s.val) →
    ∃ i j k : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < a k + a (k+1) ∧
      a i + (a k + a (k+1)) = m + (a j + a (j+1)) ∧ a j + a (j+1) < a i + a (i+1) ∧
      a k + a (k+1) ∉ S

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a359858.R1.lean
-- @stjordanis (via LTS Wiki). Only the foundations needed below are copied.
private lemma digits_two_len_eq_of_bounds {x r : ℕ}
    (hlo : 2 ^ r ≤ x) (hhi : x < 2 ^ (r + 1)) :
    (Nat.digits 2 x).length = r + 1 := by
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ r := pow_pos (by norm_num) r
    omega
  rw [Nat.length_digits 2 x (by norm_num) hx0]
  congr 1
  exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi

/-- Exact ones' complement of a power of two: `onesComp (2 ^ r) = 2 ^ r - 1`. -/
theorem onesComp_two_pow (r : ℕ) : onesComp (2 ^ r) = 2 ^ r - 1 := by
  unfold onesComp
  have hpos : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hlen : (Nat.digits 2 (2 ^ r)).length = r + 1 :=
    digits_two_len_eq_of_bounds le_rfl (by rw [pow_succ]; omega)
  rw [hlen, pow_succ]
  omega

/-- Exact binary representation of `2 ^ r - 1` (`r ≥ 1`): `List.replicate r 1`. -/
theorem binStr_two_pow_sub_one (r : ℕ) (hr : 1 ≤ r) :
    binStr (2 ^ r - 1) = List.replicate r 1 := by
  have hdig : ∀ n : ℕ, Nat.digits 2 (2 ^ n - 1) = List.replicate n 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hpos : 2 ^ (k + 1) - 1 ≠ 0 := by
        have : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
        omega
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hpos)]
      have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
        omega
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
        omega
      rw [hmod, hdiv, ih, List.replicate_succ]
  unfold binStr
  have hne : 2 ^ r - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  rw [if_neg hne, hdig r, List.reverse_replicate]
private lemma infix_length_le {u v : List ℕ} (h : u <:+: v) : u.length ≤ v.length := by
  rcases h with ⟨a, b, hab⟩
  rw [← hab]
  simp only [List.length_append]
  omega

/-- The greedy candidate set for `next l` is unconditionally nonempty for every list `l`. -/
theorem next_candidate_nonempty (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l}.Nonempty := by
  set M := l.foldr max 0
  set K := max ((concatStr l).length + 1) (M + l.headD 0 + 2)
  have hK1 : 1 ≤ K := by omega
  have hpow_gt : M + l.headD 0 + 1 < 2 ^ K := by
    calc M + l.headD 0 + 1 < K := by omega
      _ < 2 ^ K := Nat.lt_two_pow_self
  refine ⟨2 ^ K - l.headD 0, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have hle : ∀ xs : List ℕ, ∀ y ∈ xs, y ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro y hy; cases hy
      | cons a t ih =>
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_max_left _ _
        · exact le_trans (ih y hy) (le_max_right _ _)
    have := hle l (2 ^ K - l.headD 0) hmem
    omega
  · intro hinf
    have hadd : l.headD 0 + (2 ^ K - l.headD 0) = 2 ^ K := by omega
    rw [hadd, onesComp_two_pow K, binStr_two_pow_sub_one K hK1] at hinf
    have hlen := infix_length_le hinf
    rw [List.length_replicate] at hlen
    omega

/-- Unconditional greedy step specification: `next l` is positive, not in `l`, and its
ones'-complement binary string avoids `concatStr l`. -/
theorem next_mem (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧
      ¬ binStr (onesComp (l.headD 0 + next l)) <:+: concatStr l :=
  Nat.sInf_mem (next_candidate_nonempty l)

/-- Minimality of `next l`: any valid candidate `m` satisfies `next l ≤ m`. -/
theorem next_le {l : List ℕ} {m : ℕ} (hm0 : 0 < m) (hm_not : m ∉ l)
    (hm_inf : ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l) :
    next l ≤ m :=
  Nat.sInf_le ⟨hm0, hm_not, hm_inf⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma terms_reverse_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

/-- `a 0 = 0` unconditionally. -/
theorem a_zero : a 0 = 0 := by
  rfl

/-- Exact step recurrence `a (k + 1) = next (terms k)`. -/
theorem a_succ (k : ℕ) : a (k + 1) = next (terms k) := by
  unfold a
  rw [terms_reverse_succ]
  have hlen : (terms k).reverse.length = k + 1 := by
    rw [List.length_reverse, terms_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  simp

private lemma terms_headD (k : ℕ) : (terms k).headD 0 = a k := by
  cases k with
  | zero => rfl
  | succ n =>
    rw [a_succ]
    rfl

private lemma terms_reverse_getD_eq {i n : ℕ} (hin : i ≤ n) :
    (terms n).reverse.getD i 0 = a i := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hin with rfl | hlt
    · rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rw [terms_reverse_succ, List.getD_eq_getElem?_getD]
      have hi_len : i < (terms m).reverse.length := by
        rw [List.length_reverse, terms_length]
        omega
      rw [List.getElem?_append_left hi_len, ← List.getD_eq_getElem?_getD]
      exact ih him

private lemma a_mem_terms {i n : ℕ} (hin : i ≤ n) : a i ∈ terms n := by
  have hi_len : i < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hget : (terms n).reverse[i] = a i := by
    have h := terms_reverse_getD_eq hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len] at h
    simpa using h
  rw [← List.mem_reverse, ← hget]
  exact List.getElem_mem hi_len

private lemma mem_terms_iff {x n : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a i = x := by
  constructor
  · intro hx
    rw [← List.mem_reverse] at hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    have hin : i ≤ n := by
      rw [List.length_reverse, terms_length] at hi
      omega
    refine ⟨i, hin, ?_⟩
    have h := terms_reverse_getD_eq hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
    simpa [hget] using h.symm
  · rintro ⟨i, hin, rfl⟩
    exact a_mem_terms hin

/-- Unconditional positivity: `1 ≤ a n` for all `n ≥ 1`. -/
theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [a_succ]
    exact (next_mem (terms k)).1

/-- Unconditional `Set.MapsTo` part of `Set.BijOn`. -/
theorem mapsTo_a : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  fun _ hn => a_pos hn

/-- Unconditional `Set.InjOn` part of `Set.BijOn` (and in fact full injectivity on `ℕ`). -/
theorem injective_a : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    cases j with
    | zero => omega
    | succ k =>
      have him : a i ∈ terms k := a_mem_terms (by omega)
      rw [hij, a_succ] at him
      exact (next_mem (terms k)).2.1 him
  · exact heq
  · exfalso
    cases i with
    | zero => omega
    | succ k =>
      have hjm : a j ∈ terms k := a_mem_terms (by omega)
      rw [← hij, a_succ] at hjm
      exact (next_mem (terms k)).2.1 hjm

/-- Unconditional prefix monotonicity of the concatenated history word `concatStr (terms k)`. -/
theorem concatStr_terms_prefix_mono {k K : ℕ} (hkK : k ≤ K) :
    concatStr (terms k) <+: concatStr (terms K) := by
  induction hkK with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    have hstep : concatStr (terms m) <+: concatStr (terms (m + 1)) := by
      unfold concatStr
      rw [terms_reverse_succ, List.flatMap_append]
      exact List.prefix_append _ _
    exact ih.trans hstep

/-! ### Two later chosen sums and their earlier shortfalls -/

/-- An edge chosen now produces a word missing even at any earlier stage. -/
lemma chosen_absent {i j : ℕ} (hij : i ≤ j) :
    ¬ binStr (onesComp (a j + a (j+1))) <:+: concatStr (terms i) := by
  have h := (next_mem (terms j)).2.2
  rw [terms_headD, ← a_succ] at h
  exact fun hs => h (hs.trans (concatStr_terms_prefix_mono hij).isInfix)

/-- If a sum is still available and its partner was passed over, the partner was used. -/
lemma forced_partner {i K v : ℕ} (hi : i ≤ K) (hv : 0 < v) (hlt : v < a (i+1))
    (hf : ¬ binStr (onesComp (a i + v)) <:+: concatStr (terms K)) :
    v ∈ terms i := by
  by_contra hu
  have hle : next (terms i) ≤ v := by
    refine next_le hv hu ?_
    rw [terms_headD]
    exact fun h => hf (h.trans (concatStr_terms_prefix_mono hi).isInfix)
  rw [← a_succ] at hle
  omega

/-- Two simultaneous missing words force an opportunity at a *derived* label.
The witness may be the current index if the reflected candidate equals the head. -/
theorem two_sum_transfer {i K s t m : ℕ} (hi : i ≤ K)
    (hs : ¬ binStr (onesComp s) <:+: concatStr (terms K))
    (ht : ¬ binStr (onesComp t) <:+: concatStr (terms K))
    (hbal : a i + s = m + t) (hsm : m < s) (hu : t < a i + a (i+1)) :
    ∃ k ≤ i, a k + m = s ∧
      ¬ binStr (onesComp (a k + m)) <:+: concatStr (terms k) := by
  have hf : ¬ binStr (onesComp (a i + (s - m))) <:+: concatStr (terms K) := by
    rwa [show a i + (s - m) = t by omega]
  obtain ⟨k, hk, h⟩ := mem_terms_iff.mp (forced_partner hi (by omega) (by omega) hf)
  have he : a k + m = s := by omega
  refine ⟨k, hk, he, ?_⟩
  rw [he]
  exact fun hsub => hs (hsub.trans (concatStr_terms_prefix_mono (hk.trans hi)).isInfix)

/-- A direct arithmetic obstruction involving only actual chosen edges.
If the two later sums differ by the earlier head minus m, a descent of the
upper sum past the earlier edge forces the lower sum minus m to have occurred. -/
theorem reflected_descent {i j k m : ℕ} (hj : i ≤ j) (hk : i ≤ k)
    (hbal : a i + (a k + a (k+1)) = m + (a j + a (j+1)))
    (hsm : m < a k + a (k+1)) (hu : a j + a (j+1) < a i + a (i+1)) :
    ∃ l ≤ i, a l + m = a k + a (k+1) ∧
      ¬ binStr (onesComp (a l + m)) <:+: concatStr (terms l) :=
  two_sum_transfer le_rfl (chosen_absent hk) (chosen_absent hj) hbal hsm hu

/-- A missing m forces a strictly earlier edge whose shortfall below s
is positive and less than m. The earlier endpoint is uniquely pinned by s. -/
theorem strict_shortfall {m i j k s : ℕ} (hm : 0 < m) (hmiss : ∀ n, a n ≠ m)
    (hj : i ≤ j) (hk : i ≤ k) (hmx : m < a i) (hsm : m < s) (he : a k + a (k+1) = s)
    (hbal : a i + s = m + (a j + a (j+1)))
    (hu : a j + a (j+1) < a i + a (i+1)) :
    ∃ l < i, a l + m = s ∧ a (l+1) < m := by
  subst s
  obtain ⟨l,hl,he',hf⟩ := reflected_descent hj hk hbal hsm hu
  have hsmall : a (l+1) < m := by
    by_contra h
    have hne := hmiss (l+1)
    obtain ⟨n,_,hn⟩ := mem_terms_iff.mp (forced_partner le_rfl hm (by omega) hf)
    exact hmiss n hn
  have hlt : l < i := by
    by_contra h
    have : l = i := by omega
    subst l
    omega
  exact ⟨l, hlt, he', hsmall⟩

/-- A family of distinct lower sums at offset m, if m is omitted, admits
a matching into the finite set of shortfalls from 1 to m-1. -/
theorem shortfall_matching {m : ℕ} (hm : 0 < m) (hmiss : ∀ n, a n ≠ m)
    (S : Set ℕ)
    (hw : ∀ s : S, ∃ i j k : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < s.val ∧
      a k + a (k+1) = s.val ∧ a i + s.val = m + (a j + a (j+1)) ∧
      a j + a (j+1) < a i + a (i+1)) :
    S.Finite ∧ ∃ d : S → ℕ, Function.Injective d ∧ ∀ s : S, 0 < d s ∧ d s < m ∧
      ∃ i j k l : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < s.val ∧ a k + a (k+1) = s.val ∧
        a i + s.val = m + (a j + a (j+1)) ∧ a j + a (j+1) < a i + a (i+1) ∧
        l < i ∧ a l + a (l+1) + d s = s.val := by
  choose i j k h using hw
  have hget : ∀ s : S, ∃ l < i s, a l + m = s.val ∧ a (l+1) < m := by
    intro s
    obtain ⟨hj,hk,hmx,hsm,he,hbal,hu⟩ := h s
    exact strict_shortfall hm hmiss hj hk hmx hsm he hbal hu
  choose l hl hsl using hget
  let d : S → ℕ := fun s => m - a (l s + 1)
  have hinj : Function.Injective d := by
    intro s t he
    have hs := hsl s
    have ht := hsl t
    unfold d at he
    have hleq : l s + 1 = l t + 1 := injective_a (by omega)
    have heq := Nat.succ.inj hleq
    apply Subtype.ext
    rw [← hs.1, ← ht.1, heq]
  have hb : ∀ s, 0 < d s ∧ d s < m := by
    intro s
    have := a_pos (n := l s + 1) (by omega)
    have := (hsl s).2
    unfold d
    omega
  have hfinite : S.Finite := by
    let f : S → Fin m := fun s => ⟨d s, (hb s).2⟩
    have hf : Function.Injective f := fun _ _ he => hinj (congrArg Fin.val he)
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf)
  refine ⟨hfinite, d, hinj, fun s => ⟨(hb s).1,(hb s).2, i s, j s, k s, l s, ?_⟩⟩
  obtain ⟨hj,hk,hmx,hsm,he,hbal,hu⟩ := h s
  refine ⟨hj,hk,hmx,hsm,he,hbal,hu,hl s,?_⟩
  have := hsl s
  unfold d
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359858.main := by
  intro h1 h2
  refine ⟨mapsTo_a, injective_a.injOn, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra hnot
  have hmiss : ∀ n, a n ≠ m := by
    intro n he
    cases n with
    | zero => rw [a_zero] at he; omega
    | succ n => exact hnot ⟨n+1, Nat.succ_pos n, he⟩
  let S : Set ℕ := {s | ∃ i j k : ℕ, i ≤ j ∧ i ≤ k ∧ m < a i ∧ m < s ∧
    a k + a (k+1) = s ∧ a i + s = m + (a j + a (j+1)) ∧
    a j + a (j+1) < a i + a (i+1)}
  have hne : S.Nonempty := by
    obtain ⟨i,j,k,hj,hk,hx,hs,hb,hu⟩ := h1 m hm
    exact ⟨_,i,j,k,hj,hk,hx,hs,rfl,hb,hu⟩
  obtain ⟨hfin,hmatch⟩ := shortfall_matching hm hmiss S (fun s => s.property)
  obtain ⟨i,j,k,hj,hk,hx,hs,hb,hu,hout⟩ := h2 m S hm hfin hne hmatch
  exact hout ⟨i,j,k,hj,hk,hx,hs,rfl,hb,hu⟩

end OMA.R_oeis_a359858_R2
