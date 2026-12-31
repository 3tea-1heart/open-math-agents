import OMAReductions.R_oeis_a301743_R1
import Mathlib.Tactic

/-!
# A301743. Disjunctive digits and one terminal pattern

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The guarded cut mechanism and first-nonzero split are adapted from
@bjquinn, PR 385781, following @brennanmceachran and @qxy2003.

The first condition ignores the locations of all term boundaries.
The second tests a single terminal pattern and asks for actual terms
on deletion. There is no rate or global density assumption.
-/

namespace OMA.R_oeis_a301743_R1_H2_R3
open OMA.S_oeis_a301743

theorem take_inside {T D L w U : List ℕ}
    (h1 : L ++ w <+: U) (h2 : T ++ D <+: U)
    (low : T.length ≤ L.length) (high : (L ++ w).length ≤ (T ++ D).length) :
    w <:+: D := by
  have h : L ++ w <+: T ++ D := by
    rcases List.prefix_or_prefix_of_prefix h1 h2 with hh|hh
    · exact hh
    · rw [hh.eq_of_length (le_antisymm hh.length_le high)]
  obtain ⟨v,hv⟩ := h
  rw [List.append_assoc] at hv
  rcases List.append_eq_append_iff.mp hv with ⟨z,hz,h⟩|⟨z,_,h⟩
  · have : z = [] := List.length_eq_zero_iff.mp (by
      rw [hz,List.length_append] at low;omega)
    subst z
    exact ⟨[],v,by simpa using h⟩
  · exact ⟨z,v,by rw [h,List.append_assoc]⟩

theorem inside_term {a : ℕ → ℕ} (inj : Function.Injective a)
    (all : ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 10) (hn : w ≠ []) (N : ℕ) :
    ∃ i ≥ N, w <:+: (Nat.digits 10 (a i)).reverse := by
  classical
  let len := w.length + w.length
  let g := Function.invFun a
  let M := N + (Finset.range (10^len)).sup g + 1
  have late (i : ℕ) (hi : M ≤ i) : len ≤ (Nat.digits 10 (a i)).reverse.length := by
    have h : 10^len ≤ a i := by
      by_contra! h
      have e : g (a i) ≤ (Finset.range (10^len)).sup g :=
        Finset.le_sup (Finset.mem_range.mpr h)
      rw [show g (a i) = i from Function.leftInverse_invFun inj i] at e
      unfold M at hi
      omega
    rw [List.length_reverse]
    exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr h).le
  have step (n : ℕ) : digitStr a (n+1) =
      digitStr a n ++ (Nat.digits 10 (a n)).reverse := by simp [digitStr,List.range_succ]
  have pref {i j : ℕ} (h : i ≤ j) : digitStr a i <+: digitStr a j := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ j _ ih => exact ih.trans ⟨_,(step j).symm⟩
  let pad := List.replicate (digitStr a M).length 1
  obtain ⟨n,l,r,he⟩ := all (pad ++ w ++ w) (by
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hd|hd)|hd
    · rw [(List.mem_replicate.mp hd).2];decide
    · exact hw d hd
    · exact hw d hd)
  let L := l ++ pad
  have word : L ++ w ++ w <+: digitStr a n :=
    ⟨r, by simpa only [L,List.append_assoc] using he⟩
  have lh : (digitStr a M).length ≤ L.length := by simp [L,pad]
  have hw0 : 0 < w.length := List.length_pos_iff.mpr hn
  have hex : ∃ j, (L ++ w).length ≤ (digitStr a j).length :=
    ⟨n, ((List.prefix_append (L ++ w) w).trans word).length_le⟩
  have hmin := Nat.find_spec hex
  have hle := Nat.find_min' hex (show (L ++ w).length ≤ (digitStr a n).length from
    ((List.prefix_append (L ++ w) w).trans word).length_le)
  cases hidx : Nat.find hex with
  | zero =>
    rw [hidx] at hmin
    simp only [digitStr,List.range_zero,List.flatMap_nil,List.length_nil,List.length_append] at hmin
    omega
  | succ i =>
    rw [hidx] at hmin hle
    have hM : M ≤ i := by
      by_contra! h
      have := (pref (show i+1 ≤ M from h)).length_le
      rw [List.length_append] at hmin
      omega
    have hleft : (digitStr a i).length < (L ++ w).length :=
      lt_of_not_ge (Nat.find_min hex (show i < Nat.find hex by omega))
    have hright := late i hM
    have hpre := pref hle
    rw [step i] at hpre hmin
    refine ⟨i,by unfold M at hM;omega,?_⟩
    rcases le_or_gt (digitStr a i).length L.length with h|h
    · exact take_inside ((List.prefix_append (L ++ w) w).trans word) hpre h hmin
    · apply take_inside word hpre hleft.le
      simp only [List.length_append]
      unfold len at hright
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385781
theorem after_zeros (l : List ℕ) :
    (∀ d ∈ l, d = 0) ∨ ∃ z d u, l = z ++ d :: u ∧ (∀ t ∈ z, t = 0) ∧ d ≠ 0 := by
  induction l with
  | nil => left; simp
  | cons h t ih =>
    by_cases hh : h = 0
    · rcases ih with ht|⟨z,d,u,he,hz,hd⟩
      · left; simp [hh]; exact ht
      · right; exact ⟨h::z,d,u,by simp [he],by simp [hh]; exact hz,hd⟩
    · exact Or.inr ⟨[],h,t,rfl,by simp,hh⟩

/-- Peeling retains the terminal pattern, so the rule need not be
known for terms outside this one suffix class. -/
theorem peel_marked {a : ℕ → ℕ} (w : List ℕ)
    (shift : ∀ i p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
      (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
      (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ j, (Nat.digits 10 (a j)).reverse = e :: u)
    (e : ℕ) (he : e ≠ 0) (v l : List ℕ) (i : ℕ)
    (hit : (Nat.digits 10 (a i)).reverse = l ++ e :: (v ++ w)) :
    ∃ j, (Nat.digits 10 (a j)).reverse = e :: (v ++ w) := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l i with
  | h n ih =>
    cases l with
    | nil => exact ⟨i,hit⟩
    | cons d tail =>
      have endw : (Nat.digits 10 (a i)).reverse = (d::tail ++ e::v) ++ w := by
        rw [hit];simp
      rcases after_zeros tail with hz|⟨z,b,u,hz,zero,hb⟩
      · exact shift i _ d tail e (v ++ w) endw hit hz he
      · subst tail
        obtain ⟨j,hj⟩ := shift i _ d z b (u ++ e::(v ++ w)) endw
          (by rw [hit];simp) zero hb
        exact ih (b::u).length (by simp at hn ⊢;omega) (b::u) j hj rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385781
-- Adapted from the proof of main through the local ancestors lemma.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem guarded_cut {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {n m d : ℕ} {u : List ℕ} (h : 12 ≤ n) (hm : 0 < m) (hd : d ≠ 0)
    (he : (Nat.digits 10 (a n)).reverse = (Nat.digits 10 m).reverse ++ d :: u) :
    ∃ i < n, a i = m := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i+1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n+1) = digitStr a n ++ digits (a n) := by
    simp [digitStr,digits,List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_,(step a (n+k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n, a i=f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step,step f,ih (fun i hi => h i (by omega)),h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t,r) (fun _ z => (z.2,z.1+z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0<t) (hr : 0<r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i≤n,0<a i)
      (inj : ∀ i≤n, ∀ j≤n, a i = a j → i=j)
      (fresh : ∀ i≤n, a i<r)
      (sync : digitStr (sums a) n = digitStr a (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i≤n, f i = a i) ∧ f (n+1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i<n then a i else u (i-n)
    have after (k : ℕ) : f (n+k) = u k := by simp [f]
    have before (i : ℕ) (hi : i≤n) : f i=a i := by
      rcases lt_or_eq_of_le hi with h|rfl
      · simp [f,h]
      · simp [f,u,fib]
    have h0 := pos n le_rfl
    have hr : 0<r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k+1)<u k+u (k+1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i≤n) (hj : n<j) : f i<f j := by
      rw [before i hi, show j=n+(j-n) by omega,after]
      exact (fresh i hi).trans_le (up.monotone (show 1≤j-n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i≤n <;> by_cases hj : j≤n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i-n)=u (j-n) := by simpa [f,show ¬i<n by omega,show ¬j<n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0<f i := by
      by_cases h : i≤n
      · rw [before i h]; exact pos i h
      · simp only [f,if_neg (show ¬i<n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n+k) = digitStr f (n+k+2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero,step f (n+1),after]
        have left := agree (a := sums f) (f := sums a) (n:=n) (fun i h => by
          simp [sums,before i (by omega),before (i+1) (by omega)])
        rw [left,sync,agree (a:=f) (f:=a) (n:=n+1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n+k)+1) = digitStr f ((n+k+2)+1)
        rw [step (sums f) (n+k),step f (n+k+2),ih]
        congr 2
        change f (n+k)+f (n+(k+1)) = f (n+(k+2))
        rw [after,after,after]
    refine ⟨f,⟨fp,fi,?_⟩,before,after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n+(N+M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n+(N+M)+2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0<v) : ∃ h t, digits v = h::t ∧ h≠0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz,(digits v).tail,(List.cons_head_tail nz).symm,h⟩
  have cancel {A B P : List ℕ} : compat (P++A) (P++B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d::x) (e::y)) : d=e := by
    rcases hc with ⟨t,h⟩|⟨t,h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0::t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0::t) := by
    refine ⟨hf.2.2 n m,?_,?_⟩
    · intro t ht
      obtain ⟨h,r,hr,hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n+1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0<sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h,r,hr,hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m+1)) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i=n then m else a i
  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i<n, a i≠m)
      (large : ∀ i<n, a i<r) (hmr : m<r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i<n, f i=a i) ∧ f n=m := by
    let b := put a n m
    have pre (i : ℕ) (h : i<n) : b i = a i := by simp [b,put,h.ne]
    have atn : b n=m := by simp [b,put]
    have pos (i : ℕ) (h : i≤n) : 0<b i := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i≤n) : b i<r := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i≤n) (j : ℕ) (hj : j≤n) (e : b i=b j) : i=j := by
      rcases lt_or_eq_of_le hi with hi|rfl <;> rcases lt_or_eq_of_le hj with hj|rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f,hf,hpre,_⟩ := extend b n r pos inj fresh sync
    exact ⟨f,hf,fun i hi => (hpre i hi.le).trans (pre i hi),(hpre n le_rfl).trans atn⟩

  -- Numeric dominance alone needs a tie condition on lengths.
  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n+1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0::v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits,List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1<10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1<10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0::v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  -- A proper cut either preserves a strict length gap or creates one.
  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n+1) ++ digits x ++ digits s := by
    obtain ⟨hs,hi,hl⟩ := hs
    obtain ⟨u,hu,hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h|h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h,h⟩
    | cons d v =>
      obtain ⟨s,he⟩ := normal (u := (d::v) ++ digits (a n+x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h|h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append,List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l|l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s,fun i h => lt_by_len (hshort i h),lt_by_len hxs,Or.inl ⟨hshort,hxs⟩,?_⟩
      rw [hs,hu,he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨s,hlt,hx',_,he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n+1) x s hx (fun i h => miss i (by omega)) (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n+1) x i = a i := by
      simp [put,show i ≠ n+1 by omega]
    have hq : put a (n+1) x (n+1) = x := by simp [put]
    have l : digitStr (sums (put a (n+1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums,hp i (by omega),hp (i+1) (by omega)])
    have m : digitStr (put a (n+1) x) (n+1) = digitStr a (n+1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n,step (put _ _ _) (n+1),l,m,hq,show sums (put a (n+1) x) n = a n + x by
      simp only [sums,hp n le_rfl,hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n+1) ≤ x := by
    obtain ⟨f,hf,he,hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n+1)]
    exact Nat.sInf_le ⟨f,hf,he,hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n+1)) := by
    have hle : a (n+1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[],by simp,by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc,h0,_⟩ := valid_cuts a hv (n+1+1) n
    rw [step a (n+1),hs.1] at hc h0
    have hpre : digits (a (n+1)) <+: digits r := by
      rcases cancel.mp hc with h|⟨u,hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil,List.append_nil] at hu
        rw [hu]
    obtain ⟨u,hu⟩ := hpre
    refine ⟨u,hu.symm,fun v he => h0 v ?_⟩
    rw [← hu,he,List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n+1) s := by
    obtain ⟨s,hlt,hx,hl,he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s,?_,?_,?_⟩
    · rw [step (sums a) n,step a (n+1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl,hl'⟩|h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h|rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  -- Check the seed with the kernel, including all smaller positive candidates.
  let seed (i : ℕ) := [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f,hf,hpre,_⟩ := extend seed 11 9100 (fun i hi => pos ⟨i,by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i,by omega⟩ ⟨j,by omega⟩ e))
      (fun i hi => gt ⟨i,by omega⟩) sync
    exact ⟨f,hf,hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc,h0,h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t,ht⟩|⟨t,ht⟩
    · left
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n+1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f,hf,hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f,hf,fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm,hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h'|rfl
        · simp [put,h'.ne,ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n+1) = digitStr a (n+1) := agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums,he i (by omega),he (i+1) (by omega)])
        rw [hp,hq]
        exact fits_ok a hv _ _
      obtain ⟨i,hi⟩ := rejected ⟨n,by omega⟩ ⟨a n,low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums,h i (by omega),h (i+1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i,by omega⟩
    refine ⟨?_,fun i hi => lt_by_len (ht i hi),Or.inl ht⟩
    rw [sh,th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100,first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r,hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n+1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n+1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨r,hr⟩ := safe_forever ha hv n h
    exact ⟨r,hr,actual_cut ha hv hr,fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  change digits (a n) = digits m ++ d :: u at he
  cases n with
  | zero => omega
  | succ n =>
      obtain ⟨r,hs,⟨w,hw,_⟩,hl⟩ := queue_rule ha hv n (by omega)
      have hc : cut r m := by
        refine ⟨d :: (u ++ w),?_,by simp [hd]⟩
        rw [hw,he,List.append_assoc,List.cons_append]
      by_contra hno
      have hb := (hl m hm hc (fun i hi h' => hno ⟨i,by omega,h'⟩)).1
      have ht := len_mono hb
      rw [he,List.length_append,List.length_cons] at ht
      omega

/-- Every finite decimal word occurs in the raw stream. The occurrence
can straddle any number of term boundaries. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n

/-- In one terminal class only, deleting through the first nonzero digit
and any following zeroes returns another whole term whenever a nonzero
digit remains. No ordering is imposed on the returned index. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∃ w : List ℕ, w ≠ [] ∧ (∀ t ∈ w, t < 10) ∧
      ∀ i p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
        (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
        (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ j, (Nat.digits 10 (a j)).reverse = e :: u

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1.H2 := by
  intro words local_shift a ha hv m N hm _ miss
  obtain ⟨w,_,hw,shift⟩ := local_shift a ha hv
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let H := (Finset.range 12).sup (fun i => (D (a i)).length)
  let z := List.replicate H 1
  let tail := 1 :: (z ++ w)
  let target := D m ++ tail
  have valid (x : ℕ) (t : ℕ) (ht : t ∈ D x) : t < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (by simpa [D] using ht : t ∈ Nat.digits 10 x)
  have legal : ∀ t ∈ target ++ [1], t < 10 := by
    intro t ht
    simp only [target,tail,z,List.mem_append,List.mem_cons] at ht
    rcases ht with (h|h|h|h)|h
    · exact valid m _ h
    · omega
    · rw [(List.mem_replicate.mp h).2];decide
    · exact hw _ h
    · simp at h; omega
  obtain ⟨i,hi,l,v,hv'⟩ :=
    inside_term hv.2.1 (words a ha hv) _ legal (by simp) 12
  have ht : D (a i) = (l ++ target) ++ 1::v := by
    change _ = D (a i) at hv'
    rw [←hv'];simp
  have norm : ∃ b, 0 < b ∧ D b = l ++ target := by
    let L := l ++ target
    have hne : L ≠ [] := by simp [L,target,tail]
    have hd : ∀ t ∈ L, t < 10 := fun t h => valid (a i) t (by rw [ht];exact List.mem_append_left _ h)
    have lead : ∀ u, L ≠ 0::u := by
      intro u eq
      have hn : Nat.digits 10 (a i) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (hv.1 i).ne'
      have hx := Nat.getLast_digit_ne_zero 10 (hv.1 i).ne'
      rw [List.getLast_eq_head_reverse hn] at hx
      have bad : (Nat.digits 10 (a i)).reverse = 0 :: (u ++ 1::v) := by
        change D (a i) = _
        rw [ht,show l ++ target = 0::u from eq];rfl
      simp [bad] at hx
    have eq : D (Nat.ofDigits 10 L.reverse) = L := by
      unfold D
      rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using hd) ?_, List.reverse_reverse]
      have aux (A : List ℕ) (g : ∀ t, A ≠ 0::t) (hn : A.reverse ≠ []) :
          A.reverse.getLast hn ≠ 0 := by
        cases A with
        | nil => simp at hn
        | cons d t =>
          have hnz : d ≠ 0 := fun h => g t (by rw [h])
          rw [List.getLast_eq_head_reverse hn]
          simpa using hnz
      exact aux L lead
    refine ⟨_,?_,eq⟩
    by_contra! h
    have hh : Nat.ofDigits 10 L.reverse = 0 := by omega
    rw [hh] at eq
    exact hne (by simpa [D] using eq.symm)
  obtain ⟨b,hb,hbe⟩ := norm
  rw [←hbe] at ht
  obtain ⟨s,_,hs⟩ := guarded_cut ha hv hi hb (by decide : (1:ℕ) ≠ 0) ht
  have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have nz := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse hn] at nz
  have dw : D m ≠ [] := fun eq => hn (List.reverse_eq_nil_iff.mp eq)
  let e := (D m).head dw
  let u := (D m).tail
  have hm' : D m = e::u := (List.cons_head_tail dw).symm
  have start : D (a s) = l ++ e :: ((u ++ 1::z) ++ w) := by
    rw [hs,hbe]
    simp [target,tail,hm']
  obtain ⟨j,hj⟩ := peel_marked w shift e nz (u ++ 1::z) l s start
  have hj' : D (a j) = D m ++ 1 :: (z ++ w) := by
    rw [hm'];simp only [D] at hj ⊢
    rw [hj];simp
  have late : 12 ≤ j := by
    by_contra! h
    have le : (D (a j)).length ≤ H :=
      Finset.le_sup (f:=fun i => (D (a i)).length) (Finset.mem_range.mpr h)
    rw [hj'] at le
    simp only [z,List.length_append,List.length_cons,List.length_replicate] at le
    omega
  obtain ⟨q,_,hq⟩ := guarded_cut ha hv late hm (by decide : (1:ℕ) ≠ 0) hj'
  exact ⟨q,le_of_not_gt (fun h => miss q h hq),a,hv,fun _ _ => rfl,hq⟩

end OMA.R_oeis_a301743_R1_H2_R3
