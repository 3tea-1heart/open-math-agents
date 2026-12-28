import OMAStatements.S_oeis_a330005

/-!
# A two-copy criterion for OEIS A330005
Reduction by @bjquinn. The question is due to Eric Angelini and Jean-Marc
Falcoz. The formal statement is by @K0-3A, with the counting convention
discussed by @OriRune (#476517) and @aleksandralekseev78140-star (#493575).
The starting point is @bobjones523's marker argument (#3211961) and restart
analysis (#3212137, #3212168).

Write X for the prefix before the first m, and U for a prefix before
another m. H1 seeks different last letters and excludes suffixes Y m T Y
of U for T a prefix of X m X. Both Y and T can be empty. This allows the
predecessor of the later m to have occurred before another m. H2 concerns
a different question, when a counted square of half-width |X|+1 can end U.
It asks for an overlap in that case, so no such square can lengthen the
new chain at the decisive position. Both statements remain open.

The proof derives the continuation m X m X (m+1) after U. At a restart
with no marker in the copied letters, a first change requires a counted
square spanning the boundary. Its two halves force the suffix Y m T Y.
Checking all earlier endpoints accounts for chains, even when the final
square itself lies inside the new word. The last crossing has primitive
root m X, since m occurs exactly once there.
-/
namespace OMA.R_oeis_a330005_R2

open OMA.S_oeis_a330005 List

def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → a (n+1) = m → m ∉ terms n →
    ∃ j : ℕ, a (j+1) = m ∧ (terms j).getLast? ≠ (terms n).getLast? ∧
      ∀ y t : List ℕ, t <+: terms n ++ [m] ++ terms n →
        ¬ (y ++ [m] ++ t ++ y) <:+ terms j

def H2 : Prop :=
  ∀ m n j : ℕ, 2 ≤ m → a (n+1) = m → m ∉ terms n →
    a (j+1) = m → (terms j).getLast? ≠ (terms n).getLast? →
    EndsWithSquare (terms j) (n+1) →
    ∃ y t : List ℕ, t <+: terms n ++ [m] ++ terms n ∧
      (y ++ [m] ++ t ++ y) <:+ terms j

variable {u v x y : List ℕ} {m d k : ℕ}

lemma blocked_suffix (hm : m ∉ x) :
    x <:+ (u ++ [m]) ++ y ↔ x <:+ y := by
  refine ⟨fun h => ?_, fun h => h.trans (suffix_append _ _)⟩
  rw [suffix_iff_eq_drop] at h ⊢
  by_cases hxy : x.length ≤ y.length
  · conv => lhs; rw [h]
    have e : ((u ++ [m]) ++ y).length - x.length =
        (u ++ [m]).length + (y.length - x.length) := by simp; omega
    rw [e, drop_append]
    simp
  · exfalso
    apply hm
    rw [h, append_assoc, singleton_append, drop_append_of_le_length]
    · simp
    · simp; omega

lemma rt_in (u v : List ℕ) (h : d ≤ v.length) :
    (u ++ v).rtake d = v.rtake d := by
  have e : (u ++ v).length - d = u.length + (v.length - d) := by simp; omega
  rw [rtake, e, drop_append]
  simp [rtake]

lemma keep_square (u : List ℕ) (hm : m ∉ v) (h : 2*d ≤ v.length) :
    EndsWithSquare ((u ++ [m]) ++ v) d ↔ EndsWithSquare v d := by
  have h' : 2*d ≤ ((u ++ [m]) ++ v).length := by simp; omega
  have ht : m ∉ v.rtake d := fun he => hm (List.mem_of_mem_drop he)
  unfold EndsWithSquare
  rw [rt_in _ _ (show d ≤ v.length by omega),
    rdrop_append_of_le_length _ (show d ≤ v.length by omega),
    rdrop_append_of_le_length _ h, blocked_suffix ht, blocked_suffix ht]
  simp only [h,h']

lemma chain_succ (w : List ℕ) :
    EndsWithChain w d (k+1) ↔
    EndsWithSquare w d ∧ EndsWithChain (w.rdrop (2*d)) d k := by
  have e (i : ℕ) : w.rdrop (2*d*(i+1)) = (w.rdrop (2*d)).rdrop (2*d*i) := by
    simp only [rdrop, length_take, take_take, Nat.mul_succ, min_eq_left (Nat.sub_le _ _)]
    congr 1
    omega
  constructor
  · intro hc
    refine ⟨by simpa [rdrop] using hc 0 (by omega), fun i hi => ?_⟩
    rw [← e]
    exact hc (i+1) (by omega)
  · rintro ⟨hs,hc⟩ (_|i) hi
    · simpa [rdrop]
    · rw [e]
      exact hc i (by omega)

lemma chain_fit (hc : EndsWithChain v d k) : 2*d*k ≤ v.length := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    obtain ⟨hs,ht⟩ := chain_succ v |>.mp hc
    have w := ih ht
    have f := hs.2.1
    simp only [rdrop,length_take] at w
    rw [Nat.mul_succ]
    omega

lemma keep_chain (u : List ℕ) (hm : m ∉ v)
    (hc : EndsWithChain v d k) : EndsWithChain ((u ++ [m]) ++ v) d k := by
  induction k generalizing v with
  | zero => intro i hi; omega
  | succ k ih =>
    obtain ⟨hs,ht⟩ := chain_succ v |>.mp hc
    rw [chain_succ, keep_square u hm hs.2.1, rdrop_append_of_le_length _ hs.2.1]
    exact ⟨hs, ih (fun he => hm (mem_of_mem_take he)) ht⟩

lemma strip_chain (hm : m ∉ v)
    (clean : ∀ t ≤ v.length, ∀ e, EndsWithSquare ((u ++ [m]) ++ v.take t) e → 2*e ≤ t)
    (hc : EndsWithChain ((u ++ [m]) ++ v) d k) : EndsWithChain v d k := by
  induction k generalizing v with
  | zero => intro i hi; omega
  | succ k ih =>
    obtain ⟨hs,ht⟩ := chain_succ _ |>.mp hc
    have f := clean v.length le_rfl d (by simpa using hs)
    rw [rdrop_append_of_le_length _ f] at ht
    refine (chain_succ v).mpr ⟨(keep_square u hm f).mp hs, ih (fun he => hm (mem_of_mem_take he)) ?_ ht⟩
    intro t h e he
    simp only [rdrop, length_take] at h
    simp only [rdrop, take_take, min_eq_left (show t ≤ v.length-2*d by omega)] at he
    exact clean t (by omega) e he

lemma pair_iff : (d,k) ∈ ((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2) ↔ 1 ≤ k ∧ EndsWithChain v d k := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.2.1,h.2⟩, ?_⟩
  rintro ⟨hk,hc⟩
  have hs := hc 0 hk
  simp only [Nat.mul_zero,rdrop,Nat.sub_zero,take_length] at hs
  have bd := hs.2.1
  have hd := hs.1
  have f := (Nat.le_mul_of_pos_left k (show 0 < 2*d by omega)).trans (chain_fit hc)
  exact ⟨⟨⟨hd,by omega⟩,hk,f⟩,hc⟩

lemma subset (u : List ℕ) (hm : m ∉ v) :
    ((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2) ⊆ ((Finset.Icc 1 ((u ++ [m]) ++ v).length ×ˢ Finset.Icc 1 ((u ++ [m]) ++ v).length).filter
      fun p : ℕ × ℕ => EndsWithChain ((u ++ [m]) ++ v) p.1 p.2) := by
  rintro ⟨d,k⟩ hp
  obtain ⟨hk,hc⟩ := pair_iff.mp hp
  exact pair_iff.mpr ⟨hk,keep_chain u hm hc⟩

lemma same (hm : m ∉ v)
    (clean : ∀ t ≤ v.length, ∀ e, EndsWithSquare ((u ++ [m]) ++ v.take t) e → 2*e ≤ t) :
    OMA.S_oeis_a330005.next ((u ++ [m]) ++ v) = OMA.S_oeis_a330005.next v := by
  have he : ((Finset.Icc 1 ((u ++ [m]) ++ v).length ×ˢ Finset.Icc 1 ((u ++ [m]) ++ v).length).filter
      fun p : ℕ × ℕ => EndsWithChain ((u ++ [m]) ++ v) p.1 p.2) = ((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2) := by
    refine Finset.Subset.antisymm ?_ (subset _ hm)
    rintro ⟨d,k⟩ hp
    obtain ⟨hk,hc⟩ := pair_iff.mp hp
    exact pair_iff.mpr ⟨hk,strip_chain hm clean hc⟩
  exact congrArg Finset.card he

lemma extra (hm : m ∉ v) (hc : EndsWithSquare ((u ++ [m]) ++ v) d) (h : v.length < 2*d) :
    OMA.S_oeis_a330005.next v < OMA.S_oeis_a330005.next ((u ++ [m]) ++ v) := by
  apply Finset.card_lt_card (s := ((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2)) (t := ((Finset.Icc 1 ((u ++ [m]) ++ v).length ×ˢ Finset.Icc 1 ((u ++ [m]) ++ v).length).filter
      fun p : ℕ × ℕ => EndsWithChain ((u ++ [m]) ++ v) p.1 p.2))
  refine ⟨subset _ hm,fun hsub => ?_⟩
  have hd : (d,1) ∈ ((Finset.Icc 1 ((u ++ [m]) ++ v).length ×ˢ Finset.Icc 1 ((u ++ [m]) ++ v).length).filter
      fun p : ℕ × ℕ => EndsWithChain ((u ++ [m]) ++ v) p.1 p.2) :=
    pair_iff.mpr ⟨le_rfl, (chain_succ _).mpr ⟨hc, fun _ hi => by omega⟩⟩
  have := chain_fit (pair_iff.mp (hsub hd)).2
  omega

lemma single (hm : m ∉ v)
    (clean : ∀ t < v.length, ∀ e, EndsWithSquare ((u ++ [m]) ++ v.take t) e → 2*e ≤ t)
    (hit : EndsWithSquare ((u ++ [m]) ++ v) d)
    (large : v.length < 2*d)
    (only : ∀ e, EndsWithSquare ((u ++ [m]) ++ v) e → v.length < 2*e → e = d)
    (stop : ¬ EndsWithSquare (((u ++ [m]) ++ v).rdrop (2*d)) d) :
    OMA.S_oeis_a330005.next ((u ++ [m]) ++ v) = OMA.S_oeis_a330005.next v + 1 := by
  have eqs : ((Finset.Icc 1 ((u ++ [m]) ++ v).length ×ˢ Finset.Icc 1 ((u ++ [m]) ++ v).length).filter
      fun p : ℕ × ℕ => EndsWithChain ((u ++ [m]) ++ v) p.1 p.2) = insert (d,1) (((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2)) := by
    apply Finset.Subset.antisymm
    · rintro ⟨e,_|k⟩ hp
      · have := (pair_iff.mp hp).1; omega
      obtain ⟨hs,ht⟩ := (chain_succ _).mp (pair_iff.mp hp).2
      by_cases h : v.length < 2*e
      · obtain rfl := only e hs h
        cases k with
        | zero => exact Finset.mem_insert_self _ _
        | succ k => exact (stop ((chain_succ _).mp ht).1).elim
      apply Finset.mem_insert_of_mem
      have hl : 2*e ≤ v.length := by omega
      rw [rdrop_append_of_le_length _ hl] at ht
      refine pair_iff.mpr ⟨by omega, (chain_succ _).mpr
        ⟨(keep_square u hm hl).mp hs, strip_chain (fun he => hm (mem_of_mem_take he)) ?_ ht⟩⟩
      intro t h1 f hf
      have he := hs.1
      simp only [rdrop,length_take] at h1
      simp only [rdrop,take_take,min_eq_left (show t ≤ v.length-2*e by omega)] at hf
      exact clean t (by omega) f hf
    · refine Finset.insert_subset ?_ (subset _ hm)
      exact pair_iff.mpr ⟨le_rfl,(chain_succ _).mpr ⟨hit, fun _ hi => by omega⟩⟩
  have hn : (d,1) ∉ ((Finset.Icc 1 v.length ×ˢ Finset.Icc 1 v.length).filter
      fun p : ℕ × ℕ => EndsWithChain v p.1 p.2) := by
    intro h
    have := chain_fit (pair_iff.mp h).2
    omega
  exact (congrArg Finset.card eqs).trans (Finset.card_insert_of_notMem hn)

lemma terms_step (n : ℕ) :
    terms (n+1) = terms n ++ [OMA.S_oeis_a330005.next (terms n)] := by
  cases n with
  | zero => decide
  | succ => rfl

lemma terms_len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms_step]; simp [ih]

lemma truncate (i n : ℕ) (h : i ≤ n) : (terms n).take i = terms i := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases he : i = n+1
    · subst i; exact take_of_length_le (by rw [terms_len])
    rw [terms_step, take_append_of_le_length (by rw [terms_len]; omega)]
    exact ih (by omega)

/-- Exactly which marker returns copy the genuine initial segment? -/
theorem restart {N n : ℕ} (hu : terms N = u ++ [m]) (hm : m ∉ terms n) :
    terms (N+n) = (u ++ [m]) ++ terms n ↔
    ∀ i < n, ∀ d, EndsWithSquare ((u ++ [m]) ++ terms i) d → 2*d ≤ i := by
  induction n with
  | zero => simp [terms,hu]
  | succ n ih =>
    have hmn : m ∉ terms n := by
      rw [terms_step] at hm
      exact fun h => hm (mem_append_left _ h)
    constructor
    · intro eqn
      have eq0 : terms (N+n) = (u ++ [m]) ++ terms n := by
        rw [Nat.add_succ,terms_step,terms_step n,← append_assoc] at eqn
        exact (List.append_inj eqn (by rw [terms_len, length_append, ← hu, terms_len, terms_len])).1
      intro i hi d hs
      by_cases he : i = n
      · subst i
        by_contra! hlt
        have lt := extra hmn hs (by rw [terms_len]; exact hlt)
        rw [Nat.add_succ,terms_step,eq0,terms_step n] at eqn
        simp only [append_assoc,append_cancel_left_eq,cons.injEq] at eqn
        rw [append_assoc] at lt
        exact (ne_of_gt lt) eqn.1
      exact (ih hmn).mp eq0 i (by omega) d hs
    · intro good
      have eq0 := (ih hmn).mpr (fun i hi => good i (by omega))
      have eq1 := same (u:=u) hmn (by
        intro t ht
        rw [terms_len] at ht
        rw [truncate _ _ ht]
        exact good t (by omega))
      rw [Nat.add_succ,terms_step,eq0,eq1,terms_step n,append_assoc]

lemma split_suffix (h : x <:+ u ++ y) (hy : y.length ≤ x.length) :
    ∃ z, x = z ++ y := by
  refine ⟨u.drop ((u ++ y).length - x.length), ?_⟩
  have e := List.suffix_iff_eq_drop.mp h
  conv => lhs; rw [e]
  rw [drop_append_of_le_length (by simp; omega)]

lemma shape (hm : m ∉ v) (h : EndsWithSquare ((u ++ [m]) ++ v) d)
    (hc : v.length < 2*d) :
    ∃ y, (y ++ [m] ++ v ++ y) <:+ u ∧ d = y.length + 1 + v.length := by
  have hd : v.length < d := by
    by_contra! hs
    have ht : m ∉ v.rtake d := fun he => hm (mem_of_mem_drop he)
    have hf := h.2.2.1
    rw [rt_in _ _ hs,rdrop_append_of_le_length _ hs,blocked_suffix ht] at hf
    have hl := hf.length_le
    simp only [rtake, rdrop, length_take, length_drop] at hl
    omega
  let w := (u ++ [m]) ++ v
  have hh : 2*d ≤ w.length := h.2.1
  have e : w.rdrop d ++ w.rtake d = w := take_append_drop _ _
  have l : (w.rtake d).length = d := by simp only [rtake,length_drop]; omega
  have sub : w.rtake d <:+ u ++ ([m] ++ v) := by
    rw [← append_assoc]
    exact ⟨_,e⟩
  obtain ⟨y,hy⟩ := split_suffix sub (by rw [l]; simp; omega)
  have hs : w.rtake d <:+ w.rdrop d := h.2.2.1
  obtain ⟨r,hr⟩ := hs
  rw [← hr,hy] at e
  refine ⟨y,⟨r,?_⟩,?_⟩
  · apply_fun fun a : List ℕ => a.rdrop (1+v.length) at e
    have hrm (b : List ℕ) : (b ++ ([m] ++ v)).rdrop (1+v.length) = b := by
      simpa only [length_append,length_singleton] using
        (rdrop_append_length (l₁:=b) (l₂:=[m] ++ v))
    change (r ++ (y ++ ([m] ++ v)) ++ (y ++ ([m] ++ v))).rdrop _ =
      ((u ++ [m]) ++ v).rdrop _ at e
    rw [← append_assoc (r ++ (y ++ ([m] ++ v))),hrm,append_assoc u,hrm] at e
    simpa only [append_assoc] using e
  · rw [hy] at l
    simp only [length_append,length_singleton] at l
    omega

lemma one_marker (hm : m ∉ x) : ¬ IsProperPower ([m] ++ x) := by
  rintro ⟨j,hj,he⟩
  have hj' := (Finset.mem_Icc.mp hj).1
  apply_fun List.count m at he
  rw [count_flatten,map_replicate,sum_replicate,smul_eq_mul] at he
  have h1 : count m ([m] ++ x) = 1 := by simp [count_eq_zero_of_not_mem hm]
  rw [h1] at he
  have h2 : j ∣ 1 := ⟨_,he.symm⟩
  have := Nat.eq_one_of_dvd_one h2
  omega

lemma doubled {z : List ℕ} (hlen : z.length = d) (hd : 0 < d)
    (hp : ¬ IsProperPower z) (h : ¬ z <:+ u) :
    EndsWithSquare (u ++ z ++ z) d ∧ (u ++ z ++ z).rdrop (2*d) = u := by
  subst d
  have hr : (u ++ z ++ z).rdrop (2*z.length) = u := by
    rw [append_assoc]
    simpa only [length_append,two_mul] using (rdrop_append_length (l₁:=u) (l₂:=z ++ z))
  refine ⟨?_, hr⟩
  have ht : (u ++ z ++ z).rtake z.length = z := by
    rw [rt_in _ _ le_rfl]; simp [rtake]
  refine ⟨hd, by simp; omega, ?_⟩
  rw [ht,rdrop_append_length,hr]
  exact ⟨suffix_append _ _,hp,h⟩

lemma marker_unique (hv : m ∉ v) (hx : m ∉ x)
    (e : u ++ [m] ++ v = y ++ [m] ++ x) : u = y ∧ v = x := by
  have h1 : v <:+ x := (blocked_suffix (u:=y) hv).mp ⟨_,e⟩
  have h2 : x <:+ v := (blocked_suffix (u:=u) hx).mp ⟨_,e.symm⟩
  have ex := h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
  subst x
  simpa only [append_cancel_right_eq,and_true] using e

/-- Older copies matter only through suffixes Y m T Y with T an initial
segment of X m X. Y is arbitrary and may itself contain older markers. -/
lemma second (hx : m ∉ x) (hv : v <+: x)
    (diff : u.getLast? ≠ x.getLast?)
    (avoid : ∀ y t, t <+: x ++ [m] ++ x → ¬ (y ++ [m] ++ t ++ y) <:+ u)
    (hs : EndsWithSquare (u ++ [m] ++ x ++ [m] ++ v) d)
    (hd : v.length < 2*d) :
    v = x ∧ d = x.length + 1 := by
  have hvm : m ∉ v := fun h => hx (hv.mem h)
  obtain ⟨y,⟨a,he⟩,hl⟩ := shape hvm hs hd
  by_cases hy : m ∈ y
  · have sub : y <:+ u ++ [m] ++ x := by
      refine ⟨a ++ (y ++ [m] ++ v),?_⟩
      simpa only [append_assoc] using he
    have hylen : x.length < y.length := by
      by_contra! h
      have subx : y <:+ x := by
        rw [suffix_iff_eq_drop] at sub ⊢
        conv => lhs; rw [sub]
        have e : (u ++ [m] ++ x).length - y.length =
            (u ++ [m]).length + (x.length - y.length) := by simp; omega
        rw [e,drop_append]; simp
      exact hx (subx.mem hy)
    rw [append_assoc u] at sub
    obtain ⟨z,hz⟩ := split_suffix sub (by simp; omega)
    subst y
    have ht : x ++ [m] ++ v <+: x ++ [m] ++ x := by
      obtain ⟨b,rfl⟩ := hv
      exact ⟨b, append_assoc _ _ _⟩
    exfalso
    apply avoid z _ ht
    refine ⟨a,?_⟩
    have e : (a ++ (z ++ [m] ++ (x ++ [m] ++ v) ++ z)) ++ ([m] ++ x) =
        u ++ ([m] ++ x) := by simpa only [append_assoc] using he
    exact append_cancel_right e
  · have eq : (a ++ y) ++ [m] ++ (v ++ y) = u ++ [m] ++ x := by
      simpa only [append_assoc] using he
    obtain ⟨eu,ex⟩ := marker_unique (by simp [hvm,hy]) hx eq
    have yn : y = [] := by
      by_contra h
      apply diff
      rw [← eu,← ex,getLast?_append_of_ne_nil _ h,getLast?_append_of_ne_nil _ h]
    subst y
    simp at ex
    subst v
    exact ⟨rfl,by simp at hl; omega⟩

lemma no_first (hx : m ∉ x)
    (avoid : ∀ y t, t <+: x ++ [m] ++ x → ¬ (y ++ [m] ++ t ++ y) <:+ u)
    (hv : v <+: x) (hs : EndsWithSquare (u ++ [m] ++ v) d) : 2*d ≤ v.length := by
  by_contra! hd
  obtain ⟨y,hy,_⟩ := shape (fun h => hx (hv.mem h)) hs hd
  apply avoid y v _ hy
  exact hv.trans ⟨[m] ++ x, (append_assoc _ _ _).symm⟩

lemma pref {i n : ℕ} (h : i ≤ n) : terms i <+: terms n :=
  prefix_iff_eq_take.mpr (by rw [terms_len,truncate i n h])

lemma output (n : ℕ) : a (n+1) = OMA.S_oeis_a330005.next (terms n) := by
  unfold a
  rw [terms_step]
  simp

theorem force {m n j : ℕ}
    (hn : 0 < n) (first : a (n+1) = m) (hx : m ∉ terms n)
    (other : a (j+1) = m) (diff : (terms j).getLast? ≠ (terms n).getLast?)
    (avoid : ∀ y t, t <+: terms n ++ [m] ++ terms n → ¬ (y ++ [m] ++ t ++ y) <:+ terms j)
    (stop : ¬ EndsWithSquare (terms j) (n+1)) :
    a (j+1+n+1+n+1) = m+1 := by
  rw [output] at first other
  have h0 : terms (j+1) = terms j ++ [m] := by rw [terms_step,other]
  have h1 := (restart h0 hx).mpr (by
    intro i hi d hs
    simpa only [terms_len] using no_first hx avoid (pref hi.le) hs)
  have hm : terms (j+1+n+1) = terms j ++ [m] ++ terms n ++ [m] := by
    rw [terms_step,h1]
    have he := same (u:=terms j) hx (by
      intro t ht d hs
      have ft := no_first hx avoid (take_prefix t _) hs
      simpa only [length_take,min_eq_left ht] using ft)
    rw [he,first]
  have early (i : ℕ) (hi : i < n) (d : ℕ)
      (hs : EndsWithSquare (terms j ++ [m] ++ terms n ++ [m] ++ terms i) d) :
      2*d ≤ i := by
    by_contra! h
    have he := (second hx (pref hi.le) diff avoid hs (by rw [terms_len]; exact h)).1
    have hv := congrArg List.length he
    simp only [terms_len] at hv
    omega
  have h2 := (restart hm hx).mpr early
  rw [output,h2]
  have hprim := one_marker hx
  have hd := doubled (u:=terms j) (d:=n+1) (by simp [terms_len])
    (by omega) hprim (by
      rintro ⟨b,hb⟩
      apply diff
      have hn' : terms n ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [terms_len,length_nil] at this
        omega
      rw [← hb,← append_assoc,getLast?_append_of_ne_nil _ hn'])
  have hword : terms j ++ [m] ++ terms n ++ [m] ++ terms n =
      terms j ++ ([m] ++ terms n) ++ ([m] ++ terms n) := by simp only [append_assoc]
  have add := single (u:=terms j ++ [m] ++ terms n) (d:=n+1) hx
    (by
      intro t ht d hs
      rw [terms_len] at ht
      rw [truncate _ _ ht.le] at hs
      exact early t ht d hs)
    (by rw [hword]; exact hd.1)
    (by rw [terms_len]; omega)
    (fun _ hs h => by
      have he := (second hx (pref (le_refl n)) diff avoid hs h).2
      rwa [terms_len] at he)
    (by rw [hword,hd.2]; exact stop)
  exact add.trans (by rw [first])

lemma seen {b i : ℕ} (h : b ∈ terms i) : ∃ j < i, a (j+1) = b := by
  induction i with
  | zero => simp [terms] at h
  | succ i ih =>
    rw [terms_step,mem_append,mem_singleton] at h
    rcases h with h | h
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,by omega,he⟩
    · exact ⟨i,by omega,(output i).trans h.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330005.main := by
  intro h1 h2
  have all (b : ℕ) : ∃ n, a (n+1) = b := by
    induction b with
    | zero => exact ⟨0,rfl⟩
    | succ b ih =>
      by_cases hb : 2 ≤ b
      · let n := Nat.find ih
        have first : a (n+1) = b := Nat.find_spec ih
        have hx : b ∉ terms n := by
          intro h
          obtain ⟨j,hj,he⟩ := seen h
          exact Nat.find_min ih hj he
        have hn : 0 < n := by
          by_contra! h
          have hz : n = 0 := by omega
          rw [hz] at first
          change 0 = b at first
          omega
        obtain ⟨j,other,diff,avoid⟩ := h1 b n hb first hx
        have stop : ¬ EndsWithSquare (terms j) (n+1) := by
          intro h
          obtain ⟨y,t,ht,hy⟩ := h2 b n j hb first hx other diff h
          exact avoid y t ht hy
        exact ⟨_,force hn first hx other diff avoid stop⟩
      · interval_cases b
        · exact ⟨2,by decide⟩
        · exact ⟨7,by decide⟩
  intro b
  obtain ⟨n,hn⟩ := all b
  exact ⟨n+1,by omega,hn⟩

end OMA.R_oeis_a330005_R2
