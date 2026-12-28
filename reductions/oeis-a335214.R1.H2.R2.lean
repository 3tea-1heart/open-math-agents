import OMAReductions.R_oeis_a335214_R1

-- Reduction oeis-a335214.R1.H2.R2 of step oeis-a335214.R1.H2
-- Credit: @bjquinn
-- Source: https://oeis.org/A335214 (Eric Angelini and Jean-Marc Falcoz)
-- Written with Codex (GPT-6).

/-!
# Decimal windows and prime factors of omitted labels

Use Sudharsan Rajendiran's formalization and @kaitsbox37-pixel's reduction.
H1 asks for finite decimal words near a nonzero cursor, with a bounded drop
and room for any fixed scale factor. H2 asks to remove a single prime from
a restriction on which labels are known to occur.

The link uses a decimal word which visits every residue from every starting
state. It works without a coprimality assumption on 10. One of its prefixes
gives x = u + J L z with z in any prescribed class, u smaller than z, and
the observed successor at least x/J. Every s z with s dividing L was
therefore already used. In particular L can be a factorial.

We formalize the CRT obstruction of @wzwzwz9394 (desk note #2393314).
Together the arguments give a finite product D such that every label at
least 10 coprime to D occurs. H2 strips these factors by induction.

The single parent import does not export the local extension proof.
LexAppend and LexBridge below reuse the necessary supporting lemmas of
@billylubanski in reductions/oeis-a335214.R1.H2.R1.H2.R1.lean, including
digit-string arguments adapted there from @DTitovAI. See note #3219947.
-/

namespace OMA.R_oeis_a335214_R1_H2_R2

open OMA.S_oeis_a335214

/-- Any fixed decimal word is visible shortly after a nonzero read start,
at some edge with bounded relative drop and plenty of room in the left label. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∃ J : ℕ, 0 < J ∧ ∀ W : List ℕ, (∀ d ∈ W, d < 10) →
      ∀ A : ℕ, ∃ i s : ℕ, 0 < s ∧ a i ≤ J * a (i+1) ∧
        A * ((s+1)*10^W.length) ≤ a i ∧
        digitStr (rem a) i ++ (dig s ++ W) <+: digitStr a (i+1)

/-- Remove a prime restriction on the set of labels known to occur, in the
presence of arbitrarily high simultaneous visits to every finite pattern
of multiples with the base in any prescribed residue class. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    (∀ m b L K : ℕ, b < m → 0 < L → ∃ z : ℕ, K < z ∧ z % m = b ∧
      ∀ s : ℕ, s ∣ L → ∃ j, a j = s*z) →
    ∀ D p : ℕ, 0 < D → p.Prime →
      (∀ v : ℕ, 10 ≤ v → Nat.Coprime v (p*D) → ∃ j, a j = v) →
      ∀ v : ℕ, 0 < v → Nat.Coprime v D → ∃ j, a j = v

namespace LexAppend
open OMA.S_oeis_a335214

-- The digit-string append and prefix arguments adapt @DTitovAI's proof of R1.H1.
private theorem str_succ (a : ℕ → ℕ) (n : ℕ) :
    digitStr a (n + 1) = digitStr a n ++ dig (a n) := by
  simp only [digitStr, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private theorem str_prefix (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    digitStr a n <+: digitStr a m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ m _ ih =>
    rw [str_succ]
    exact List.prefix_append_of_prefix ih

private theorem str_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    digitStr a n = digitStr b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [str_succ, str_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem rem_str_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i ≤ n, a i = b i) :
    digitStr (rem a) n = digitStr (rem b) n := by
  apply str_eq
  intro i hi
  unfold rem
  rw [h i (by omega), h (i + 1) (by omega)]

private theorem single {d : ℕ} (hd : d < 10) : dig d = [d] := by
  by_cases hz : d = 0
  · simp [dig, hz]
  rw [dig, if_neg hz, Nat.digits_eq_cons_digits_div (by decide) hz,
    Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd]
  simp

private theorem one_step (a : ℕ → ℕ) (n : ℕ)
    (hpos : ∀ i ≤ n, 0 < a i)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
    (hpref : digitStr (rem a) n <+: digitStr a n) (hbig : 10 ≤ a n) :
    ∃ b : ℕ → ℕ, ((∀ i ≤ n + 1, 0 < b i) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n + 1, b i = b j → i = j) ∧
      digitStr (rem b) (n + 1) <+: digitStr b (n + 1) ∧ 10 ≤ b (n + 1)) ∧
      ∀ i ≤ n, b i = a i := by
  obtain ⟨u, hu⟩ := hpref
  have hn : u ++ dig (a n) ≠ [] := by
    have hne : Nat.digits 10 (a n) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    simp [dig, show a n ≠ 0 by omega, hne]
  obtain ⟨d, r, hd⟩ := List.exists_cons_of_ne_nil hn
  have parts : digitStr a (n + 1) = digitStr (rem a) n ++ d :: r := by
    rw [str_succ, ← hu, List.append_assoc, hd]
  have hdigit : d < 10 := by
    have hm : d ∈ digitStr a (n + 1) := by rw [parts]; simp
    unfold digitStr at hm
    obtain ⟨i, hi, hdi⟩ := List.mem_flatMap.mp hm
    have hi' := List.mem_range.mp hi
    rw [dig, if_neg (hpos i (by omega)).ne'] at hdi
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hdi)
  let M := (Finset.range (n + 1)).sup a
  let v := d + (M + 1) * a n
  have large (i : ℕ) (hi : i ≤ n) : a i < v := by
    have h0 : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    have hmul := Nat.le_mul_of_pos_right (M + 1) (hpos n le_rfl)
    unfold v
    omega
  let b := fun i => if i = n + 1 then v else a i
  have eq (i : ℕ) (hi : i ≤ n) : b i = a i := if_neg (by omega)
  have last : b (n + 1) = v := if_pos rfl
  have hl := large n le_rfl
  have hrem : rem b n = d := by
    rw [rem, eq n le_rfl, last, max_eq_right hl.le, min_eq_left hl.le]
    unfold v
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, eq⟩
  · intro i hi
    by_cases h : i = n + 1
    · rw [h, last]; omega
    rw [eq i (by omega)]
    exact hpos i (by omega)
  · intro i hi j hj hij
    by_cases h : i = n + 1
    · by_contra hne
      rw [h, last, eq j (by omega)] at hij
      exact (large j (by omega)).ne hij.symm
    by_cases h' : j = n + 1
    · rw [h', last, eq i (by omega)] at hij
      exact False.elim ((large i (by omega)).ne hij)
    rw [eq i (by omega), eq j (by omega)] at hij
    exact hinj i (by omega) j (by omega) hij
  · rw [str_succ (rem b) n, rem_str_eq eq, hrem, single hdigit,
      str_eq (a := b) (b := a) (n := n + 1) (fun i hi => eq i (by omega)), parts]
    exact ⟨r, by simp [List.append_assoc]⟩
  · rw [last]; omega

theorem extend (a : ℕ → ℕ) (n : ℕ) (hpos : ∀ i ≤ n, 0 < a i)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
    (hpref : digitStr (rem a) n <+: digitStr a n) (hbig : 10 ≤ a n) :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ i ≤ n, f i = a i := by
  let P := fun m (g : ℕ → ℕ) => (∀ i ≤ m, 0 < g i) ∧
    (∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j) ∧
    digitStr (rem g) m <+: digitStr g m ∧ 10 ≤ g m
  let S := fun t : ℕ => {g : ℕ → ℕ // P (n + t) g}
  have step (k : ℕ) (x : S k) :
      ∃ b, P (n + (k + 1)) b ∧ ∀ i ≤ n + k, b i = x.val i :=
    one_step x.val (n + k) x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2
  let u : ∀ t, S t := Nat.rec (motive := S)
    ⟨a, hpos, hinj, hpref, hbig⟩
    (fun k x => ⟨(step k x).choose, (step k x).choose_spec.1⟩)
  have agree (t : ℕ) : ∀ i ≤ n + t, (u (t + 1)).val i = (u t).val i :=
    (step t (u t)).choose_spec.2
  let f : ℕ → ℕ := fun i => (u (i - n)).val i
  have agrees (j i : ℕ) (hi : i ≤ n + j) : f i = (u j).val i := by
    have h : i - n ≤ j := by omega
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (ih (by omega)).trans (agree j i (by omega)).symm
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun i hi => agrees 0 i (by omega)⟩
  · intro i
    rw [agrees i i (by omega)]
    exact (u i).property.1 i (by omega)
  · intro i j hij
    rw [agrees (i + j) i (by omega), agrees (i + j) j (by omega)] at hij
    exact (u (i + j)).property.2.1 i (by omega) j (by omega) hij
  · intro N M
    let t := N + M
    have pref : digitStr (rem f) (n + t) <+: digitStr f (n + t) := by
      rw [rem_str_eq (agrees t),
        str_eq (a := f) (b := (u t).val) (n := n + t) (fun i hi => agrees t i (by omega))]
      exact (u t).property.2.2.1
    exact List.prefix_or_prefix_of_prefix
      (str_prefix f (m := n + t) (by unfold t; omega))
      ((str_prefix (rem f) (by unfold t; omega)).trans pref)

end LexAppend

namespace LexBridge

lemma dig_small {x : ℕ} (hx : x < 10) : dig x = [x] := by
  by_cases h : x = 0
  · simp [dig, h]
  · simp [dig, h, Nat.digits_of_lt 10 x h hx]

lemma dig_len (x : ℕ) : (dig x).length = Nat.log 10 x + 1 := by
  by_cases h : x = 0
  · simp [dig, h]
  · simp [dig, h, Nat.length_digits 10 x (by decide) h]

lemma str_succ (a : ℕ → ℕ) (n : ℕ) :
    digitStr a (n+1) = digitStr a n ++ dig (a n) := by
  simp [digitStr, List.range_succ]

lemma rem_lt (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (i : ℕ) :
    rem a i < a i ∧ rem a i < a (i+1) := by
  have h := Nat.mod_lt (max (a i) (a (i+1))) (lt_min (hpos i) (hpos (i+1)))
  exact lt_min_iff.mp h

lemma consumed_le (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (n : ℕ) :
    (digitStr (rem a) n).length ≤ (digitStr a n).length := by
  induction n with
  | zero => simp [digitStr]
  | succ n ih =>
    rw [str_succ, str_succ a, List.length_append, List.length_append, dig_len, dig_len]
    exact Nat.add_le_add ih (Nat.add_le_add_right
      (Nat.log_mono_right (rem_lt a hpos n).1.le) 1)

lemma rem_prefix (a : ℕ → ℕ) (hv : Valid a) (n : ℕ) :
    digitStr (rem a) n <+: digitStr a n := by
  rcases hv.2.2 n n with h | h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le (consumed_le a hv.1 n))]
  · exact h

lemma str_matches {a b : ℕ → ℕ} {n : ℕ} (hab : ∀ i < n, a i = b i) :
    digitStr a n = digitStr b n := by
  exact List.flatMap_congr (fun i hi => congrArg dig (hab i (List.mem_range.mp hi)))

lemma rem_matches {a b : ℕ → ℕ} {n : ℕ} (hab : ∀ i ≤ n, a i = b i) :
    digitStr (rem a) n = digitStr (rem b) n := by
  apply str_matches
  intro i hi
  simp only [rem, hab i hi.le, hab (i+1) hi]

lemma prefixes_valid (a : ℕ → ℕ) (hp : ∀ i, 0 < a i) (hi : Function.Injective a)
    (he : ∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i) :
    Valid a := by
  refine ⟨hp, hi, ?_⟩
  intro n m
  obtain ⟨f, hf, heq⟩ := he (n+m+1)
  rw [← str_matches (a := f) (b := a) (n := n) (fun i h => heq i (by omega)),
      ← rem_matches (a := f) (b := a) (n := m) (fun i h => heq i (by omega))]
  exact hf.2.2 n m

lemma admissible (a : ℕ → ℕ) (hv : Valid a) (i y : ℕ)
    (hbig : 10 ≤ y) (fresh : ∀ j ≤ i, a j ≠ y)
    (ok : digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) <+:
      digitStr a (i+1)) :
    ∃ f : ℕ → ℕ, Valid f ∧ (∀ j < i+1, f j = a j) ∧ f (i+1) = y := by
  let b (j : ℕ) := if j ≤ i then a j else y
  have agree : ∀ j ≤ i, b j = a j := fun j hj => if_pos hj
  have last : b (i+1) = y := if_neg (by omega)
  have hp : ∀ j ≤ i+1, 0 < b j := by
    intro j hj
    by_cases h : j ≤ i
    · rw [agree j h]; exact hv.1 j
    · rw [show b j = y from if_neg h]; omega
  have hi : ∀ j ≤ i+1, ∀ k ≤ i+1, b j = b k → j = k := by
    intro j hj k hk h
    by_cases jm : j ≤ i <;> by_cases km : k ≤ i
    · rw [agree j jm, agree k km] at h
      exact hv.2.1 h
    · rw [agree j jm, show b k = y from if_neg km] at h
      exact (fresh j jm h).elim
    · rw [agree k km, show b j = y from if_neg jm] at h
      exact (fresh k km h.symm).elim
    · omega
  have hs : digitStr (rem b) (i+1) <+: digitStr b (i+1) := by
    rw [str_succ, rem_matches agree,
      str_matches (a:=b) (b:=a) (n:=i+1) (fun j hj => agree j (by omega))]
    simpa only [rem, last, agree i le_rfl] using ok
  obtain ⟨f,hf,hbf⟩ := LexAppend.extend b (i+1) hp hi hs (by rw [last]; exact hbig)
  exact ⟨f,hf,fun j hj => (hbf j hj.le).trans (agree j (by omega)),
    (hbf _ le_rfl).trans last⟩

lemma spent (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) (i y : ℕ)
    (hbig : 10 ≤ y) (hlt : y < a (i+1))
    (hp : dig (max (a i) y % min (a i) y) <+: dig (rem a i)) :
    ∃ j ≤ i, a j = y := by
  by_contra! fresh
  have h : digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) <+:
      digitStr a (i+1) := by
    apply List.IsPrefix.trans _ (rem_prefix a hv (i+1))
    rw [str_succ]
    obtain ⟨z,hz⟩ := hp
    exact ⟨z, by rw [List.append_assoc,hz]⟩
  obtain ⟨f,hf,hfa,hfy⟩ := admissible a hv i y hbig fresh h
  apply hlt.not_ge
  rw [ha (i+1)]
  exact Nat.sInf_le ⟨f,hf,hfa,hfy⟩

lemma delayed (a : ℕ → ℕ) (hv : Valid a) (m : ℕ) :
    ∃ K : ℕ, ∀ i ≥ K, m < a i := by
  exact Filter.eventually_atTop.1 (hv.2.1.nat_tendsto_atTop.eventually
    (Filter.eventually_gt_atTop m))

end LexBridge

theorem earlier (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    {i z q u : ℕ} (hq : 0 < q) (hu : 0 < u) (hz : 10 ≤ z)
    (small : u < z) (eq : a i = u + q*z) (drop : a i ≤ q * a (i+1))
    (read : digitStr (rem a) i ++ dig u <+: digitStr a (i+1)) :
    ∃ j < i, a j = z := by
  have lt : z < a i := by
    have := Nat.le_mul_of_pos_left z hq
    omega
  have succ : z < a (i+1) := by
    by_contra! hn
    have := Nat.mul_le_mul_left q hn
    omega
  have fit : max (a i) z % min (a i) z = u := by
    rw [max_eq_left lt.le, min_eq_right lt.le, eq, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt small]
  by_contra! miss
  have fresh : ∀ j ≤ i, a j ≠ z := by
    intro j hj
    rcases hj.eq_or_lt with h|h
    · subst j
      exact lt.ne'
    · exact miss j h
  obtain ⟨f,hf,hpre,hval⟩ := LexBridge.admissible a hv i z hz fresh (by rwa [fit])
  apply succ.not_ge
  rw [ha (i+1)]
  exact Nat.sInf_le (show z ∈ {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧
    (∀ j < i+1, f j = a j) ∧ f (i+1) = v} from ⟨f,hf,hpre,hval⟩)

theorem window (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    {i m b q u : ℕ} (hq : 0 < q) (hu : 0 < u) (hb : b < m)
    (wide : u + q * (10+u+b) ≤ a i)
    (drop : a i ≤ q * a (i+1))
    (read : digitStr (rem a) i ++ dig u <+: digitStr a (i+1))
    (cong : u + q*b ≡ a i [MOD q*m]) :
    ∃ j < i, a j % m = b ∧ a i = u + q*a j := by
  have ll : u + q*b ≤ a i := by
    have := Nat.mul_le_mul_left q (show b ≤ 10+u+b by omega)
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ll).mp cong
  have eq : a i = u + q * (b + m*k) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have big : 10+u+b ≤ b + m*k := by
    apply Nat.le_of_mul_le_mul_left _ hq
    omega
  obtain ⟨j,hj,hval⟩ := earlier a ha hv hq hu (by omega : 10 ≤ b+m*k)
    (by omega) eq drop read
  exact ⟨j,hj,by rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
    by rw [hval, eq]⟩

/-- One read prefix forces all specified multiples of the same base. -/
theorem family (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    {i m b J L u : ℕ} (hJ : 0 < J) (hL : 0 < L) (hu : 0 < u) (hb : b < m)
    (wide : u + (J*L) * (10+u+b) ≤ a i)
    (drop : a i ≤ J * a (i+1))
    (read : digitStr (rem a) i ++ dig u <+: digitStr a (i+1))
    (cong : u + (J*L)*b ≡ a i [MOD (J*L)*m]) :
    ∃ z, 10 ≤ z ∧ z % m = b ∧ a i = u + (J*L)*z ∧
      ∀ s : ℕ, s ∣ L → ∃ j < i, a j = s*z := by
  have pos := Nat.mul_pos hJ hL
  have scaled : a i ≤ J*L*a (i+1) :=
    drop.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hL))
  obtain ⟨j,_,hz,eq⟩ := window a ha hv pos hu hb wide scaled read cong
  have big : 10+u+b ≤ a j := by
    apply Nat.le_of_mul_le_mul_left _ pos
    omega
  refine ⟨a j,by omega,hz,eq,?_⟩
  intro s hs
  obtain ⟨t,ht⟩ := hs
  have ps : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at ht; omega)
  have pt : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at ht; omega)
  have size := Nat.le_mul_of_pos_left (a j) ps
  apply earlier a ha hv (Nat.mul_pos hJ pt) hu (by omega) (by omega)
  · rw [eq,ht]
    ring
  · exact drop.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pt))

  · exact read

lemma after_block {M : ℕ} (hM : 0 < M) (v t : ℕ) :
    ∃ w : List ℕ, (∀ d ∈ w, d < 10) ∧
      Nat.ofDigits 10 w.reverse + 10^w.length*v ≡ t [MOD M] := by
  let k := (Nat.digits 10 M).length
  let a := 10^k*v
  let c := ((t + M) - a % M) % M
  let w := Nat.digits 10 c ++ List.replicate (k-(Nat.digits 10 c).length) 0
  have lt := Nat.mod_lt ((t + M) - a % M) hM
  have len : (Nat.digits 10 c).length ≤ k :=
    Nat.le_length_digits_le 10 _ _ lt.le
  have hw : w.length = k := by
    simp only [w,List.length_append,List.length_replicate]
    omega
  have ev : Nat.ofDigits 10 w = c := by

    simp only [w,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
  refine ⟨w.reverse,?_,?_⟩
  · intro d hd
    rw [List.mem_reverse] at hd
    rcases List.mem_append.mp hd with h | h
    · exact Nat.digits_lt_base (by decide) h
    · obtain ⟨_,e⟩ := List.mem_replicate.mp h
      omega
  · rw [List.reverse_reverse,List.length_reverse,hw,ev]
    have hh : c + a ≡ (t+M-a%M) + a%M [MOD M] :=
      (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
    have hh' := Nat.mod_lt a hM
    rw [Nat.sub_add_cancel (by omega : a % M ≤ t + M)] at hh
    exact hh.trans (by simp [Nat.ModEq])

lemma cover_list {M : ℕ} (hM : 0 < M) (l : List (ℕ × ℕ)) :
    ∃ w : List ℕ, (∀ d ∈ w, d < 10) ∧
    ∀ s t, (s,t) ∈ l → ∃ u : List ℕ, u <+: w ∧
      Nat.ofDigits 10 u.reverse + 10^u.length*s ≡ t [MOD M] := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨w,hw,h⟩ := ih
    obtain ⟨v,hv,he⟩ := after_block hM (Nat.ofDigits 10 w.reverse + 10^w.length*a.1) a.2
    refine ⟨w++v,?_,?_⟩
    · intro d hd
      exact (List.mem_append.mp hd).elim (hw d) (hv d)
    intro s t st
    rcases List.mem_cons.mp st with ha | ha
    · subst a
      refine ⟨w++v,⟨[], by simp⟩,?_⟩
      rw [List.reverse_append,Nat.ofDigits_append,List.length_reverse,List.length_append,pow_add]
      exact (show Nat.ofDigits 10 v.reverse + 10^v.length*Nat.ofDigits 10 w.reverse +
          10^w.length * 10^v.length*s = Nat.ofDigits 10 v.reverse +
          10^v.length * (Nat.ofDigits 10 w.reverse + 10^w.length*s) by ring) ▸ he
    · obtain ⟨u,hu,he⟩ := h s t ha
      exact ⟨u,hu.trans (List.prefix_append _ _),he⟩

lemma cover {M : ℕ} (hM : 0 < M) :
    ∃ w : List ℕ, (∀ d ∈ w, d < 10) ∧
    ∀ s t : ℕ, ∃ u : List ℕ, u <+: w ∧
      Nat.ofDigits 10 u.reverse + 10^u.length*s ≡ t [MOD M] := by
  obtain ⟨w,hw,h⟩ := cover_list hM ((List.range M).product (List.range M))
  refine ⟨w,hw,?_⟩
  intro s t
  obtain ⟨u,hu,he⟩ := h (s%M) (t%M) (by simp [Nat.mod_lt s hM,Nat.mod_lt t hM])
  exact ⟨u,hu,((Nat.ModEq.refl _).add ((Nat.mod_modEq s M).symm.mul_left _)).trans
    (he.trans (Nat.mod_modEq t M))⟩




lemma spelled (s : ℕ) (hs : 0 < s) (u : List ℕ) (h : ∀ d ∈ u, d < 10) :
    let v := Nat.ofDigits 10 u.reverse + 10^u.length*s
    0 < v ∧ dig v = dig s ++ u ∧ v < (s+1)*10^u.length := by
  have hu : ∀ d ∈ u.reverse, d < 10 := fun d hd => h d (List.mem_reverse.mp hd)
  let v := Nat.ofDigits 10 u.reverse + 10^u.length*s
  have hv : 0 < v := by unfold v; positivity
  have e : Nat.ofDigits 10 (u.reverse ++ Nat.digits 10 s) = v := by
    rw [Nat.ofDigits_append,List.length_reverse,Nat.ofDigits_digits]
  have hs' : Nat.digits 10 s ≠ [] := by
    intro hh
    have h' := Nat.ofDigits_digits 10 s
    rw [hh] at h'
    simp at h'
    omega
  refine ⟨hv,?_,?_⟩
  · have spell : Nat.digits 10 v = u.reverse ++ Nat.digits 10 s := by
      rw [← e]
      apply Nat.digits_ofDigits _ (by decide)
      · intro d hd
        exact (List.mem_append.mp hd).elim (hu d) (Nat.digits_lt_base (by decide))
      · intro hl
        rw [List.getLast_append_of_ne_nil hl hs']
        exact Nat.getLast_digit_ne_zero 10 hs.ne'
    change dig v = _
    simp [dig, hv.ne', hs.ne', spell]
  · have h' := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hu
    rw [List.length_reverse] at h'

    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s]
    omega

lemma solve_cong (x k M : ℕ) (hM : 0 < M) :
    ∃ t, t + k ≡ x [MOD M] := by
  have hh := Nat.mod_lt k hM
  refine ⟨x+M-k%M,?_⟩
  have he : x+M-k%M+k ≡ x+M-k%M+k%M [MOD M] :=
    (Nat.ModEq.refl _).add (Nat.mod_modEq _ _).symm
  rw [Nat.sub_add_cancel (by omega : k % M ≤ x + M)] at he
  exact he.trans (by simp [Nat.ModEq])

lemma size_bound {u K b d H x : ℕ} (hu : u < H)
    (hx : (1 + d*(12+K+b))*H ≤ x) :
    u + d*(10+u+b) ≤ x ∧ u + d*K < x := by
  have hH : 1 ≤ H := by omega
  have hmul : 12+K+b ≤ (12+K+b)*H := Nat.le_mul_of_pos_right _ hH
  have hh : 10+u+b ≤ (12+K+b)*H := by
    have := Nat.le_mul_of_pos_right (11+K+b) hH
    rw [show 12+K+b = 11+K+b+1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hx
  have := Nat.mul_le_mul_left d hh
  have := Nat.mul_le_mul_left d (show K ≤ (12+K+b)*H by omega)
  omega

theorem patterns (h : H1) (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (m b L K : ℕ) (hb : b < m) (hL : 0 < L) :
    ∃ z : ℕ, K < z ∧ z % m = b ∧ ∀ s : ℕ, s ∣ L → ∃ j, a j = s*z := by
  obtain ⟨J,hJ,visible⟩ := h a ha hv
  have hd := Nat.mul_pos hJ hL
  have hM := Nat.mul_pos hd (show 0 < m by omega)
  obtain ⟨W,hW,visit⟩ := cover hM
  obtain ⟨i,s,hs,hdrop,hsize,hread⟩ := visible W hW (1 + J*L*(12+K+b))
  obtain ⟨t,ht⟩ := solve_cong (a i) (J*L*b) _ hM
  obtain ⟨u,hu,hc⟩ := visit s t
  have ok : ∀ d ∈ u, d < 10 := fun d hmem => hW d (hu.mem hmem)
  let v := Nat.ofDigits 10 u.reverse + 10^u.length*s
  obtain ⟨hv0,hv1,hv2⟩ := spelled s hs u ok
  have bound := hv2.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 10) hu.length_le))
  obtain ⟨wide,large⟩ := size_bound bound hsize
  have pref : digitStr (rem a) i ++ dig v <+: digitStr a (i+1) := by
    apply List.IsPrefix.trans _ hread
    obtain ⟨z,hz⟩ := hu
    refine ⟨z,?_⟩
    rw [hv1,List.append_assoc,List.append_assoc,hz]
  obtain ⟨z,_,hz,eq,all⟩ := family a ha hv hJ hL hv0 hb wide hdrop pref
    ((hc.add_right _).trans ht)
  have gt : K < z := by
    by_contra! hle
    have := Nat.mul_le_mul_left (J*L) hle
    omega
  refine ⟨z,gt,hz,?_⟩
  intro j hj
  obtain ⟨i,_,hi⟩ := all j hj
  exact ⟨i,hi⟩

/-- Chinese-remainder obstruction of @wzwzwz9394, desk note #2393314.
If a new coprime omission can always be chosen, prescribe one for each digit. -/
lemma barricade (a : ℕ → ℕ)
    (miss : ∀ D : ℕ, 0 < D → ∃ m : ℕ, 10 ≤ m ∧ Nat.Coprime m D ∧ ∀ i, a i ≠ m)
    (k : ℕ) :
    ∃ D r : ℕ, 0 < D ∧ ∀ d : ℕ, d < k →
      ∃ m : ℕ, 10 ≤ m ∧ m ∣ D ∧ r ≡ d [MOD m] ∧ ∀ i, a i ≠ m := by
  induction k with
  | zero => exact ⟨1,0,by decide,fun d hd => by omega⟩
  | succ k ih =>
    obtain ⟨D,r,hD,hs⟩ := ih
    obtain ⟨m,hm,hc,hn⟩ := miss D hD
    obtain ⟨t,ht,hr⟩ := Nat.chineseRemainder hc k r
    refine ⟨m*D,t,Nat.mul_pos (by omega) hD,?_⟩
    intro d hd
    by_cases e : d = k
    · subst d
      exact ⟨m,hm,dvd_mul_right _ _,ht,hn⟩
    obtain ⟨b,hb,bd,br,bn⟩ := hs d (by omega)
    exact ⟨b,hb,bd.trans (dvd_mul_left _ _),(hr.of_dvd bd).trans br,bn⟩

lemma first_digit (x : ℕ) : ∃ d : ℕ, d < 10 ∧ dig d <+: dig x := by
  have ne : dig x ≠ [] := by
    intro he
    have := LexBridge.dig_len x
    rw [he,List.length_nil] at this
    omega
  cases h : dig x with
  | nil => exact (ne h).elim
  | cons d u =>
    have hd : d < 10 := by
      have mem : d ∈ dig x := by rw [h]; simp
      by_cases z : x = 0
      · simp [dig,z] at mem
        omega
      · simp only [dig,if_neg z,List.mem_reverse] at mem
        exact Nat.digits_lt_base (by decide) mem
    exact ⟨d,hd,by rw [LexBridge.dig_small hd]; exact ⟨u,rfl⟩⟩

theorem support (h : H1) (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) :
    ∃ D : ℕ, 0 < D ∧ ∀ v : ℕ, 10 ≤ v → Nat.Coprime v D → ∃ j, a j = v := by
  by_contra! miss
  obtain ⟨D,r,hD,hblock⟩ := barricade a miss 10
  obtain ⟨k,hk⟩ := LexBridge.delayed a hv D
  obtain ⟨z,hz,hzr,all⟩ :=
    patterns h a ha hv D (r%D) 1 (max D ((Finset.range k).sup a)) (Nat.mod_lt _ hD) (by decide)
  obtain ⟨i,hi⟩ := all 1 (dvd_refl _)
  rw [one_mul] at hi
  have li : k ≤ i := by
    by_contra! hlt
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
    omega
  obtain ⟨d,hd,hpre⟩ := first_digit (rem a i)
  obtain ⟨m,hm,hmd,hr,hn⟩ := hblock d hd
  have lm := Nat.le_of_dvd hD hmd
  have prev : m < a i := by omega
  have post := hk (i+1) (by omega)
  have eq : a i % m = d := by
    have con : z ≡ r [MOD D] := hzr
    rw [hi]
    have he : z % m = d % m := (con.of_dvd hmd).trans hr
    exact he.trans (Nat.mod_eq_of_lt (by omega : d < m))
  obtain ⟨j,_,e⟩ := LexBridge.spent a ha hv i m hm (by omega)
    (by rwa [max_eq_left prev.le,min_eq_right prev.le,eq])
  exact hn j e

lemma remove_factors (h : H1) (t : H2) (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (D : ℕ) (hD : 0 < D)
    (known : ∀ v : ℕ, 10 ≤ v → Nat.Coprime v D → ∃ j, a j = v) :
    ∀ m : ℕ, 0 < m → ∃ j, a j = m := by
  have transfer := t a ha hv (patterns h a ha hv)
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    by_cases h1 : D = 1
    · subst D
      intro m hm
      exact transfer 1 2 (by decide) Nat.prime_two
        (fun v hv' _ => known v hv' (Nat.coprime_one_right _)) m hm (Nat.coprime_one_right _)
    obtain ⟨p,hp,d,he⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0 < d := Nat.pos_of_ne_zero (fun z => by rw [he,z,Nat.mul_zero] at hD; omega)
    have lt : d < D := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    rw [he] at known
    exact ih d lt hd (fun v hv' => transfer d p hd hp known v (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a335214_R1.H2 := by
  intro h t a ha he m hm K
  have pos : ∀ i : ℕ, 0 < a i := by
    intro i
    obtain ⟨f,hf,e⟩ := he (i+1)
    rw [← e i (by omega)]
    exact hf.1 i
  have inj : Function.Injective a := by
    intro i j hij
    obtain ⟨f,hf,e⟩ := he (i+j+1)
    exact hf.2.1 (by rw [e i (by omega),e j (by omega),hij])
  have hv := LexBridge.prefixes_valid a pos inj he
  obtain ⟨D,hD,known⟩ := support h a ha hv
  obtain ⟨j,hj⟩ := remove_factors h t a ha hv D hD known m hm
  exact ⟨K+j+1,by omega,Or.inl ⟨j,by omega,hj⟩⟩

end OMA.R_oeis_a335214_R1_H2_R2
