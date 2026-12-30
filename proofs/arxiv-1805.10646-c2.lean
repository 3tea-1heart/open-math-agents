import OMAStatements.S_arxiv_1805_10646_c2

/-!
# P(3,n) = 4n - 2 over all alphabets

The construction that attains 4n - 2 is from the paper of Glen, Simpson and Smyth. The binary case of
the upper bound was proved in the merged proof of the former edition by @DrSubspace. The lemmas on that
construction and on palindromic factors, and the treatment of two branches with equal first letters,
are adapted from that proof. Three different first letters, and other letters in the second position,
are treated in the second half of this file.
-/

open OMA.S_arxiv_1805_10646_c2

namespace OMA.P_arxiv_1805_10646_c2

private abbrev zeros (n : ℕ) := List.replicate n false
private abbrev ones (n : ℕ) := List.replicate n true
private def block (a b c : ℕ) := zeros a ++ (ones b ++ zeros c)

/-- Every factor of a three-run word is a (possibly truncated) three-run word. -/
private lemma factor_block {w : List Bool} {a b c : ℕ} (hb : 0 < b)
    (h : w <:+: block a b c) :
    ∃ i j l, w = block i j l ∧ i ≤ a ∧ j ≤ b ∧ l ≤ c ∧
      (0 < i → 0 < l → j = b) ∧ (j = 0 → i = 0 ∨ l = 0) := by
  obtain ⟨pre, post, he⟩ := h
  have he' : ((block a b c).drop pre.length).take w.length = w := by
    rw [← he, List.append_assoc, List.drop_append_length, List.take_append_length]
  simp only [block, List.drop_append, List.take_append, List.drop_replicate,
    List.take_replicate, List.length_replicate] at he'
  exact ⟨_, _, _, he'.symm, by omega, by omega, by omega, by omega, by omega⟩

private lemma first_one (a b c : ℕ) : (block a (b+1) c).idxOf true = a := by
  induction a with
  | zero => simp [block, List.replicate_succ]
  | succ a ih =>
    change (false :: block a (b+1) c).idxOf true = a+1
    simp [ih]

private lemma symmetric_flanks {i j l : ℕ} (hj : 0 < j)
    (h : (block i j l).reverse = block i j l) : i = l := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hh : block l (b+1) i = block i (b+1) l := by
    simpa [block, List.append_assoc] using h
  have := congrArg (List.idxOf true) hh
  simpa [first_one] using this.symm

private abbrev Index (t : ℕ) := (Fin (t+2) ⊕ Fin (t+2)) ⊕ (Fin (t+1) ⊕ Fin (t+1))

private def encode {t : ℕ} : Index t → List Bool
  | .inl (.inl i) => zeros (i.val+1)
  | .inl (.inr i) => block i 1 i
  | .inr (.inl i) => block i 2 i
  | .inr (.inr i) => block i 3 i

private lemma encode_inj (t : ℕ) : Function.Injective (@encode t) := by
  rintro ((i|i)|(i|i)) ((h|h)|(h|h)) eqn <;>
    have h₁ := congrArg (List.count true) eqn <;>
    have h₂ := congrArg List.length eqn <;>
    simp [encode, block, List.count_replicate] at h₁ h₂ <;>
    simp_all <;> apply Fin.ext <;> omega

private def x (t : ℕ) := zeros (t+2)
private def y (t : ℕ) := ones 1 ++ zeros (t+1)
private def z (t : ℕ) := ones 2 ++ zeros t

private lemma paths (t : ℕ) : leafWords (x t) (y t) (z t) =
    [block (t+2) 1 (t+1), block (t+2) 2 t, block (t+1) 3 t] := by
  simp [leafWords,x,y,z,block,List.append_assoc]
  rfl

private lemma block_infix {i a b c : ℕ} (ha : i ≤ a) (hc : i ≤ c) :
    block i b i <:+: block a b c := by
  refine ⟨zeros (a-i), zeros (c-i), ?_⟩
  simp only [block, List.append_assoc]
  rw [← List.append_assoc (zeros _), ← List.replicate_add, show a-i+i=a by omega,
    ← List.replicate_add, show i+(c-i)=c by omega]

private lemma classify {p : List Bool} {t a b c : ℕ} (ha : a ≤ t+2) (hc : c ≤ t+1)
    (hb : 0 < b) (hb' : b ≤ 3) (hs : b = 1 ∨ c ≤ t)
    (hne : p ≠ []) (hp : p.reverse = p) (h : p <:+: block a b c) :
    p ∈ Set.range (@encode t) := by
  obtain ⟨i,j,l, rfl, hi,hj,hl, hm, he⟩ := factor_block hb h
  by_cases h0 : j = 0
  · subst j
    have hh : block i 0 l = zeros (i+l) := by simp [block]
    have hsum : 0 < i+l := by
      by_contra! h
      rw [hh, show i+l=0 by omega] at hne
      exact hne rfl
    refine ⟨.inl (.inl ⟨i+l-1, by rcases he rfl with h|h <;> omega⟩), ?_⟩
    simp only [encode, hh, show i+l-1+1=i+l by omega]
  have hil := symmetric_flanks (by omega : 0 < j) hp
  subst l
  have hlim : 1 < j → i ≤ t := by
    intro hj'
    by_cases hi0 : i = 0
    · omega
    · have := hm (by omega) (by omega)
      omega
  have : j ≤ 3 := by omega
  interval_cases j
  all_goals first
    | contradiction
    | exact ⟨.inl (.inr ⟨i, by omega⟩), rfl⟩
    | exact ⟨.inr (.inl ⟨i, by have := hlim (by decide); omega⟩), rfl⟩
    | exact ⟨.inr (.inr ⟨i, by have := hlim (by decide); omega⟩), rfl⟩

private lemma encoded_pal (t : ℕ) (q : Index t) :
    encode q ∈ treePalindromes (x t) (y t) (z t) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases q with ((i|i)|(i|i)) <;> simp [encode,block]
  · rcases q with ((i|i)|(i|i)) <;> simp [encode,block,List.append_assoc] <;> rfl
  · rw [paths]
    rcases q with ((i|i)|(i|i))
    · refine ⟨block (t+2) 1 (t+1), by simp, ?_⟩
      apply List.infix_append_of_infix_left
      apply List.infix_replicate_iff.mpr
      simp [encode]
      omega
    · exact ⟨_, List.mem_cons_self, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩
    · exact ⟨block (t+2) 2 t, by simp, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩
    · exact ⟨block (t+1) 3 t, by simp, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩

/-- The explicit construction of Glen, Simpson and Smyth attains the proposed maximum. -/
theorem attainable (n : ℕ) (hn : 2 ≤ n) :
    ∃ x y z : List Bool, x.length = n ∧ y.length = n ∧ z.length = n ∧
      (treePalindromes x y z).ncard = 4*n-2 := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  refine ⟨x t, y t, z t, by simp [x], by simp [y], by simp [z]; omega, ?_⟩
  have he : treePalindromes (x t) (y t) (z t) = Set.range (@encode t) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hn,hp,w,hw,hi⟩
      rw [paths] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl|rfl|rfl <;> apply classify (by omega) (by omega) (by decide)
        (by decide) (by omega) hn hp hi
    · rintro _ ⟨q,rfl⟩
      exact encoded_pal t q
  rw [he, Set.ncard_range_of_injective (encode_inj t)]
  simp [Index]
  omega

section general

variable {α : Type} [DecidableEq α]

/-- Distinct nonempty palindromic factors of a word. -/
def pals (w : List α) : Finset (List α) :=
  w.sublists.toFinset.filter fun p => p ≠ [] ∧ p.reverse = p ∧ p <:+: w

@[simp] private lemma mem_pals {p w : List α} :
    p ∈ pals w ↔ p ≠ [] ∧ p.reverse = p ∧ p <:+: w := by
  simp only [pals, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  exact ⟨And.right, fun h => ⟨h.2.2.sublist, h⟩⟩

private lemma reverse_pals (w : List α) : pals w.reverse = pals w := by
  ext p
  simp only [mem_pals]
  constructor <;> rintro ⟨hp,hr,hi⟩ <;> refine ⟨hp,hr,?_⟩
  · simpa [hr] using List.reverse_infix.mpr hi
  · simpa [hr] using List.reverse_infix.mpr hi

private lemma pals_mono {w v : List α} (h : w <:+: v) : pals w ⊆ pals v := by
  intro p hp
  obtain ⟨hne,hr,hi⟩ := mem_pals.mp hp
  exact mem_pals.mpr ⟨hne,hr,hi.trans h⟩

private lemma short_prefix {a : α} {u p q : List α}
    (h : p <:+ q) (hq : q <+: a::u) : p = q ∨ p <:+: u := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := hq
  cases s with
  | nil => exact Or.inl (by simpa using hs)
  | cons b bs =>
    rw [← hs] at ht
    exact Or.inr ⟨bs,t,by simpa using congrArg List.tail ht⟩

private lemma one_new (a : α) (w : List α) :
    (pals (a::w) \ pals w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have aux (p q : List α) (hp : p ∈ pals (a::w) \ pals w)
      (hq : q ∈ pals (a::w) \ pals w) (hlen : p.length ≤ q.length) : p = q := by
    have read (x : List α) (h : x ∈ pals (a::w) \ pals w) :
        x.reverse = x ∧ x <+: a::w ∧ ¬ x <:+: w := by
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨he,hr,hi⟩ := mem_pals.mp hp
      have hno : ¬ x <:+: w := fun hh => hn (mem_pals.mpr ⟨he,hr,hh⟩)
      exact ⟨hr, (List.infix_cons_iff.mp hi).resolve_right hno, hno⟩
    obtain ⟨hr,hpp,hn⟩ := read p hp
    obtain ⟨hs,hqq,_⟩ := read q hq
    have h := List.reverse_suffix.mpr (List.prefix_of_prefix_length_le hpp hqq hlen)
    rw [hr,hs] at h
    exact (short_prefix h hqq).resolve_right hn
  intro p hp q hq
  rcases le_total p.length q.length with h|h
  · exact aux p q hp hq h
  · exact (aux q p hq hp h).symm

private lemma diff_triangle (A B C : Finset (List α)) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  apply (Finset.card_le_card (t := (A \ B) ∪ (B \ C)) ?_).trans (Finset.card_union_le ..)
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  tauto

private lemma extension (u v : List α) :
    (pals (u++v) \ pals v).card ≤ u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have h := diff_triangle (pals (a::(u++v))) (pals (u++v)) (pals v)
    have h₁ := one_new a (u++v)
    simp only [List.cons_append, List.length_cons]
    omega

private lemma length_bound (w : List α) : (pals w).card ≤ w.length := by
  have h : pals ([] : List α) = ∅ := by ext p; simp; tauto
  simpa [h] using extension w []

/-- Palindromes on the path joining the leaves of two arms. -/
def pairPals (u v : List α) := pals (u.reverse ++ v)

private lemma pair_symm (u v : List α) : pairPals u v = pairPals v u := by
  unfold pairPals
  rw [← reverse_pals (u.reverse ++ v)]
  simp

private lemma tree_card (x y z : List α) :
    (treePalindromes x y z).ncard = (pairPals x y ∪ pairPals x z ∪ pairPals y z).card := by
  have h : treePalindromes x y z = (↑(pairPals x y ∪ pairPals x z ∪ pairPals y z) : Set _) := by
    ext p
    simp [treePalindromes,leafWords,pairPals]
    tauto
  rw [h, Set.ncard_coe_finset]

/-- If the new arm repeats a prefix from either existing arm, its associated path
has already contributed the treePalindromes from the common prefix. -/
private lemma shared_prefix {base other common u v : List α}
    (h : other = common ++ u) :
    (pairPals (common++v) base \ pairPals other base).card ≤ v.length := by
  subst other
  have hsub : pairPals common base ⊆ pairPals (common++u) base := by
    apply pals_mono
    simpa [List.append_assoc] using
      (List.infix_append_right (l₁ := u.reverse) (l₂ := common.reverse ++ base))
  have hdiff : pairPals (common++v) base \ pairPals (common++u) base ⊆
      pairPals (common++v) base \ pairPals common base := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨h₁,fun hc => h₂ (hsub hc)⟩
  apply (Finset.card_le_card hdiff).trans
  simpa [pairPals,List.append_assoc] using extension v.reverse (common.reverse++base)

/-- A common prefix with each of the other two arms saves one slot per letter. -/
theorem prefix_bound {x y z p q a b c d : List α}
    (hx : x = p ++ a) (hz : z = p ++ b) (hy : y = q ++ c) (hz' : z = q ++ d) :
    (treePalindromes x y z).ncard ≤ x.length + y.length + b.length + d.length := by
  have h₁ := shared_prefix (base := y) (v := b) hx
  have h₂ := shared_prefix (base := x) (v := d) hy
  rw [← hz, pair_symm z y] at h₁
  rw [← hz', pair_symm z x, pair_symm y x] at h₂
  have h₃ : (pairPals x y).card ≤ x.length+y.length := by
    simpa [pairPals] using length_bound (x.reverse++y)
  rw [tree_card]
  have hsub : pairPals x y ∪ pairPals x z ∪ pairPals y z ⊆
      pairPals x y ∪ (pairPals x z \ pairPals x y) ∪ (pairPals y z \ pairPals x y) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_sdiff] at *
    tauto
  have h₄ := Finset.card_le_card hsub
  have h₅ := Finset.card_union_le (pairPals x y) (pairPals x z \ pairPals x y)
  have h₆ := Finset.card_union_le (pairPals x y ∪ (pairPals x z \ pairPals x y)) (pairPals y z \ pairPals x y)
  omega

private lemma swap_first (x y z : List α) :
    (treePalindromes x y z).ncard = (treePalindromes y x z).ncard := by
  rw [tree_card, tree_card, pair_symm y x]
  congr 1
  ext p
  simp only [Finset.mem_union]
  tauto

private lemma swap_last (x y z : List α) :
    (treePalindromes x y z).ncard = (treePalindromes x z y).ncard := by
  rw [tree_card, tree_card, pair_symm z y]
  congr 1
  ext p
  simp only [Finset.mem_union]
  tauto

/-- Two shared prefix letters, counted across the two pairs, suffice for the conjectured bound. -/
theorem upper_of_prefixes {x y z p q a b c d : List α} {n : ℕ}
    (hxn : x.length = n) (hyn : y.length = n) (hzn : z.length = n)
    (hx : x = p ++ a) (hz : z = p ++ b) (hy : y = q ++ c) (hz' : z = q ++ d)
    (hshare : 2 ≤ p.length + q.length) :
    (treePalindromes x y z).ncard ≤ 4*n-2 := by
  have h := prefix_bound hx hz hy hz'
  have h₁ := congrArg List.length hz
  have h₂ := congrArg List.length hz'
  simp only [List.length_append] at h₁ h₂
  omega

private lemma own_pals (u v : List α) : pals u ⊆ pairPals u v := by
  rw [← reverse_pals u]
  exact pals_mono List.infix_append_left

private lemma new_on_pair (u v : List α) :
    (pairPals u v \ pals u).card ≤ v.length := by
  rw [pair_symm]
  simpa [pairPals] using extension v.reverse u

private lemma outside_both (u v : List α) :
    (pairPals u v \ (pals u ∪ pals v)).card + (pals v \ pals u).card ≤ v.length := by
  let A := pairPals u v \ (pals u ∪ pals v)
  let B := pals v \ pals u
  have hsub : A ∪ B ⊆ pairPals u v \ pals u := by
    intro p hp
    have hv : pals v ⊆ pairPals u v := by rw [pair_symm]; exact own_pals _ _
    simp only [A,B,Finset.mem_union,Finset.mem_sdiff] at hp ⊢
    rcases hp with h|h
    · tauto
    · exact ⟨hv h.1,h.2⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
  have := (Finset.card_le_card hsub).trans (new_on_pair u v)
  rwa [Finset.card_union_of_disjoint hd] at this

private lemma tree_via_crossing {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n) :
    (treePalindromes (a::u) w (a::v)).ncard ≤ 2*n + v.length +
      (pairPals (a::u) (a::v) \ (pals (a::u) ∪ pals (a::v))).card := by
  let U := a::u
  let V := a::v
  let A := pairPals U w
  let B := pairPals V w
  let C := pairPals U V
  have ha : A.card ≤ 2*n := by
    have h := length_bound (U.reverse++w)
    have hlen : (U.reverse++w).length = 2*n := by
      rw [List.length_append, List.length_reverse, show U.length=n from hu, hw, two_mul]
    rwa [hlen] at h
  have hb : (B \ A).card ≤ v.length :=
    shared_prefix (base := w) (other := U) (common := [a]) (u := u) (v := v) rfl
  have sub : C \ (B ∪ A) ⊆ C \ (pals U ∪ pals V) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_sdiff.mpr ⟨h₁,?_⟩
    intro h
    apply h₂
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (own_pals U w h)
    · exact Finset.mem_union_left _ (own_pals V w h)
  have hmono := Finset.card_le_card sub
  have hAB := Finset.card_sdiff_add_card B A
  have hABC := Finset.card_sdiff_add_card C (B ∪ A)
  have heq : (treePalindromes U w V).ncard = (C ∪ (B ∪ A)).card := by
    rw [tree_card, pair_symm w V]
    simp [A,B,C,Finset.union_comm,Finset.union_left_comm]
  change (treePalindromes U w V).ncard ≤ 2*n + v.length + (C \ (pals U ∪ pals V)).card
  rw [heq]
  omega

private lemma improved {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n) :
    (treePalindromes (a::u) w (a::v)).ncard + (pals (a::v) \ pals (a::u)).card ≤ 4*n-1 := by
  have h := tree_via_crossing hu hv hw
  have hc := outside_both (a::u) (a::v)
  simp only [List.length_cons] at hv hc
  omega

/-- Any violation forces the two same-initial-letter arms to have identical sets of
palindromic factors, even though the arms can start with different two-letter words. -/
theorem upper_of_distinct_factors {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n)
    (hne : ∃ p, (p ≠ [] ∧ p.reverse = p) ∧ ¬ (p <:+: a::u ↔ p <:+: a::v)) :
    (treePalindromes (a::u) w (a::v)).ncard ≤ 4*n-2 := by
  obtain ⟨p,⟨hp,hr⟩,hne⟩ := hne
  by_cases hi : p <:+: a::u
  · have hni : ¬ p <:+: a::v := by tauto
    have hm : p ∈ pals (a::u) \ pals (a::v) := by simp [hp,hr,hi,hni]
    have hc := Finset.card_pos.mpr ⟨p,hm⟩
    have h := improved hv hu hw
    rw [swap_first (a::v) w (a::u), swap_last w (a::v) (a::u),
      ← swap_first (a::u) w (a::v)] at h
    omega
  · have hj : p <:+: a::v := by tauto
    have hm : p ∈ pals (a::v) \ pals (a::u) := by simp [hp,hr,hi,hj]
    have hc := Finset.card_pos.mpr ⟨p,hm⟩
    have h := improved hu hv hw
    omega

private def Rich (w : List α) := (pals w).card = w.length

private lemma rich_reverse {w : List α} : Rich w.reverse ↔ Rich w := by
  simp [Rich, reverse_pals]

private lemma rich_right {u v : List α} (h : Rich (u++v)) : Rich v := by
  have hcard := Finset.card_sdiff_add_card_eq_card (pals_mono (List.infix_append_right (l₁ := u) (l₂ := v)))
  have hdiff := extension u v
  have hb := length_bound v
  unfold Rich at *
  rw [List.length_append] at h
  omega

private lemma rich_left {u v : List α} (h : Rich (u++v)) : Rich u := by
  have h' := rich_reverse.mpr h
  rw [List.reverse_append] at h'
  exact rich_reverse.mp (rich_right h')

private lemma rich_factor {u w : List α} (hw : Rich w) (hu : u <:+: w) : Rich u := by
  obtain ⟨l,r,rfl⟩ := hu
  exact rich_left (rich_right (by simpa [List.append_assoc] using hw : Rich (l++(u++r))))

/-- If every letter of `pre` adds a palindrome to `v`, then a factor whose palindromes all lie in `v`
is itself, up to reversal, a factor of `v`. -/
private lemma orient_rel (pre v u : List α)
    (hr : (pals (pre++v)).card = (pals v).card + pre.length)
    (hu : u <:+: pre++v) (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  induction pre generalizing u with
  | nil => exact Or.inl (by simpa using hu)
  | cons a pre ih =>
    let t := pre++v
    have h1 : (pals (a::t)).card ≤ (pals t).card + 1 := by
      have : (pals (a::t) \ pals t).card ≤ 1 := one_new a t
      have := Finset.card_sdiff_add_card (pals (a::t)) (pals t)
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := pals (a::t)) (s₂ := pals t))
      omega
    have h2 : (pals t).card ≤ (pals v).card + pre.length := by
      have : (pals t \ pals v).card ≤ pre.length := extension pre v
      have := Finset.card_sdiff_add_card (pals t) (pals v)
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := pals t) (s₂ := pals v))
      omega
    have h3 : (pals (a::t)).card = (pals v).card + (pre.length + 1) := by simpa [t] using hr
    have hr' : (pals t).card = (pals v).card + pre.length := by omega
    have hh : u <:+: t ∨ u.reverse <:+: t := by
      rcases List.infix_cons_iff.mp hu with hp|hi
      · have larger : (pals t).card < (pals (a::t)).card := by omega
        obtain ⟨p,hw,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
        obtain ⟨hn,hrev,hin⟩ := mem_pals.mp hw
        have notin : ¬ p <:+: t := fun h => ht (mem_pals.mpr ⟨hn,hrev,h⟩)
        have pref : p <+: a::t := (List.infix_cons_iff.mp hin).resolve_right notin
        have big : u.length < p.length := by
          by_contra! h
          have hpu := List.prefix_of_prefix_length_le pref hp h
          exact ht (pals_mono (List.infix_append_right (l₁ := pre) (l₂ := v))
            (hc (mem_pals.mpr ⟨hn,hrev,hpu.isInfix⟩)))
        have hup := List.prefix_of_prefix_length_le hp pref big.le
        have hsu := List.reverse_suffix.mpr hup
        rw [hrev] at hsu
        refine Or.inr ((short_prefix hsu pref).resolve_left ?_)
        intro he
        have := congrArg List.length he
        simp at this
        omega
      · exact Or.inl hi
    rcases hh with h|h
    · exact ih u hr' h hc
    · have he := ih u.reverse hr' h (by simpa [reverse_pals] using hc)
      simpa [or_comm] using he

private lemma orient_trim (pre v u : List α) (hr : Rich (pre++v))
    (hu : u <:+: pre++v) (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  apply orient_rel pre v u _ hu hc
  have h := rich_right hr
  unfold Rich at h hr
  rw [hr, h, List.length_append]
  omega

/-- Within a rich word, containment of palindrome sets forces containment of a
factor in one of its two orientations. -/
theorem containment {w u v : List α} (hw : Rich w) (hu : u <:+: w) (hv : v <:+: w)
    (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  obtain ⟨l,r,rfl⟩ := hv
  rw [List.append_assoc] at hw hu
  have h := orient_trim l (v++r) u hw hu (hc.trans (pals_mono List.infix_append_left))
  have hr := rich_reverse.mpr (rich_right hw)
  rw [List.reverse_append] at hr
  have aux (s : List α) (hs : s <:+: v++r) (hp : pals s ⊆ pals v) :
      s <:+: v ∨ s.reverse <:+: v := by
    have hs' := List.reverse_infix.mpr hs
    rw [List.reverse_append] at hs'
    have ht := orient_trim r.reverse v.reverse s.reverse hr hs' (by simpa [reverse_pals] using hp)
    rcases ht with h|h
    · exact Or.inl (List.reverse_infix.mp h)
    · exact Or.inr (List.reverse_infix.mp h)
  rcases h with h|h
  · exact aux u h hc
  · have ht := aux u.reverse h (by simpa [reverse_pals] using hc)
    simpa [or_comm] using ht

/-- If every letter of one arm adds a palindrome to an arm of the same length with the same
palindromes, then the arms are equal or reverses of each other. -/
private lemma full_reverse {x y : List α} (hl : x.length = y.length) (hne : x ≠ y)
    (hc : pals x ⊆ pals y) (hf : (pairPals x y).card = (pals y).card + x.length) :
    x.reverse = y := by
  have h := orient_rel x.reverse y x.reverse (by simpa [pairPals] using hf)
    List.infix_append_left (by rw [reverse_pals]; exact hc)
  rcases h with h|h
  · exact h.eq_of_length (by simpa using hl)
  · rw [List.reverse_reverse] at h
    exact absurd (h.eq_of_length hl) hne

/-- In a rich word, the part between two consecutive occurrences of a letter is a palindrome. -/
private lemma complete_return {w u : List α} {a : α} (hw : Rich w)
    (hi : (a::(u++[a])) <:+: w) (ha : a ∉ u) : u.reverse = u := by
  have hr := rich_factor hw hi
  have hr' : Rich (u++[a]) := rich_right (u := [a]) hr
  have larger : (pals (u++[a])).card < (pals (a::(u++[a]))).card := by
    unfold Rich at hr hr'
    rw [hr, hr']
    simp
  obtain ⟨p,hp,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
  obtain ⟨hn,hrev,hin⟩ := mem_pals.mp hp
  have notin : ¬ p <:+: u++[a] := fun h => hq (mem_pals.mpr ⟨hn,hrev,h⟩)
  have pref : p <+: (a::u)++[a] := (List.infix_cons_iff.mp hin).resolve_right notin
  rcases List.prefix_concat_iff.mp pref with h|h
  · rw [h] at hrev
    simpa using hrev
  · exfalso
    cases p with
    | nil => exact hn rfl
    | cons b q =>
      obtain ⟨rfl, hqu⟩ := List.cons_prefix_cons.mp h
      cases q with
      | nil => exact notin ⟨u, [], by simp⟩
      | cons d q =>
        have hm : b ∈ d::q := by
          have h0 := congrArg List.head? hrev
          rw [List.reverse_cons, List.head?_append] at h0
          have h1 : (d::q).reverse.head? = some b := by
            cases h2 : (d::q).reverse with
            | nil => simp at h2
            | cons e r => rw [h2] at h0; simpa using h0
          have := List.mem_of_mem_head? (by rw [h1]; rfl : b ∈ (d::q).reverse.head?)
          simpa [or_comm] using this
        exact ha (hqu.subset hm)

private lemma all_eq {a : α} {t : List α} (h : a::t = t++[a]) : ∀ i ∈ t, i = a := by
  induction t with
  | nil => simp
  | cons d t ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    intro i hi
    rcases List.mem_cons.mp hi with h'|h'
    · exact h'
    · exact ih h i h'

private lemma union_three (A B C : Finset (List α)) :
    (A ∪ B ∪ C).card ≤ (A ∪ B).card + (C \ A).card := by
  have hs : C \ (A ∪ B) ⊆ C \ A := by
    intro p hp
    simp only [Finset.mem_sdiff,Finset.mem_union] at *
    tauto
  have h := Finset.card_sdiff_add_card C (A ∪ B)
  rw [Finset.union_comm C] at h
  have := Finset.card_le_card hs
  omega

private lemma critical_counts (E F G : Finset (List α)) (n : ℕ)
    (hbad : 4*n-2 < (E ∪ F ∪ G).card)
    (he : E.card ≤ 2*n) (hf : F.card ≤ 2*n) (hg : G.card ≤ 2*n)
    (hfe : (F \ E).card < n) (hef : (E \ F).card < n)
    (hge : (G \ E).card ≤ n) (_hgf : (G \ F).card ≤ n) (heg : (E \ G).card ≤ n) :
    E.card = 2*n ∧ F.card = 2*n ∧ G.card = 2*n ∧
      (E ∩ F).card ≤ n+1 ∧ (E ∩ G).card ≤ n := by
  have u := union_three E F G
  have v := union_three F E G
  rw [Finset.union_comm F E] at v
  have z := union_three E G F
  rw [show E ∪ G ∪ F = E ∪ F ∪ G by ac_rfl] at z
  have e := Finset.card_sdiff_add_card F E
  rw [Finset.union_comm F E] at e
  have f := Finset.card_sdiff_add_card E F
  have g := Finset.card_sdiff_add_card E G
  have uef := Finset.card_union_add_card_inter E F
  have ueg := Finset.card_union_add_card_inter E G
  omega

private lemma cross_diff (u v w : List α) :
    (pairPals u v \ pairPals u w).card ≤ v.length := by
  have hsub : pairPals u v \ pairPals u w ⊆ pairPals u v \ pals u := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨h₁,fun h => h₂ (own_pals _ _ h)⟩
  exact (Finset.card_le_card hsub).trans (new_on_pair u v)

private lemma bounded_pair (a b : List α) : (pairPals a b).card ≤ a.length+b.length := by
  simpa [pairPals] using length_bound (a.reverse++b)

private lemma common_near_center (a : α) (u w : List α) :
    (a::w) <:+: (a::u).reverse++w := by
  exact ⟨u.reverse,[],by simp [List.reverse_cons,List.append_assoc]⟩

private lemma extremal_structure {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n)
    (hbad : 4*n-2 < (treePalindromes (a::u) w (a::v)).ncard) :
    Rich ((a::u).reverse++w) ∧ Rich ((a::u).reverse++(a::v)) ∧
    pals (a::u) = pals (a::v) ∧ pals (a::u) ⊆ pals (a::w) ∧
    (pairPals (a::u) w ∩ pairPals (a::u) (a::v)).card ≤ n := by
  let U := a::u
  let V := a::v
  let E := pairPals U w
  let F := pairPals V w
  let G := pairPals U V
  have heq : (treePalindromes U w V).ncard = (E ∪ F ∪ G).card := by
    rw [tree_card,pair_symm w V]
    change (E ∪ G ∪ F).card = _
    congr 1
    ac_rfl
  have hbad' : 4*n-2 < (E ∪ F ∪ G).card := heq ▸ hbad
  have he : E.card ≤ 2*n := by simpa only [hu,hw,two_mul] using bounded_pair (a::u) w
  have hf : F.card ≤ 2*n := by simpa only [hv,hw,two_mul] using bounded_pair (a::v) w
  have hg : G.card ≤ 2*n := by simpa only [hu,hv,two_mul] using bounded_pair (a::u) (a::v)
  have hfe : (F \ E).card ≤ v.length :=
    shared_prefix (base := w) (other := U) (common := [a]) (u := u) (v := v) rfl
  have hef : (E \ F).card ≤ u.length :=
    shared_prefix (base := w) (other := V) (common := [a]) (u := v) (v := u) rfl
  have hgf : (G \ F).card ≤ n := by
    simpa only [← pair_symm U V, show U.length = n from hu] using cross_diff V U w
  obtain ⟨hE,hF,hG,hI,hJ⟩ := critical_counts E F G n hbad' he hf hg
    (by simp only [List.length_cons] at hv; omega)
    (by simp only [List.length_cons] at hu; omega) (hv ▸ cross_diff U V w) hgf (hw ▸ cross_diff U w V)
  have rE : Rich ((a::u).reverse++w) := by
    unfold Rich; rw [List.length_append,List.length_reverse,hu,hw,← two_mul]; exact hE
  have rG : Rich ((a::u).reverse++(a::v)) := by
    unfold Rich; rw [List.length_append,List.length_reverse,hu,hv,← two_mul]; exact hG
  have same : pals U = pals V := by
    ext p
    by_contra h
    have hn : p ≠ [] ∧ p.reverse = p := by
      by_cases hi : p ∈ pals U
      · exact ⟨(mem_pals.mp hi).1,(mem_pals.mp hi).2.1⟩
      · have hj : p ∈ pals V := by tauto
        exact ⟨(mem_pals.mp hj).1,(mem_pals.mp hj).2.1⟩
    have gap : ¬ (p <:+: U ↔ p <:+: V) := by simpa [hn.1,hn.2] using h
    exact (Nat.not_le_of_gt hbad) (upper_of_distinct_factors hu hv hw ⟨p,hn,gap⟩)
  let K := pals (a::w)
  have hk : K ⊆ E ∩ F := Finset.subset_inter
    (pals_mono (common_near_center a u w)) (pals_mono (common_near_center a v w))
  have rK := rich_factor rE (common_near_center a u w)
  have ck : K.card = n+1 := by simpa [K,Rich,hw] using rK
  have hk' : E ∩ F = K := Finset.eq_of_subset_of_card_le hk (by omega) |>.symm
  refine ⟨rE,rG,same,?_,hJ⟩
  change pals U ⊆ K
  rw [← hk']
  exact Finset.subset_inter (own_pals U w) (same ▸ own_pals V w)

private lemma swap_outer (x y z : List α) :
    (treePalindromes x y z).ncard = (treePalindromes z y x).ncard := by
  rw [swap_first x y z,swap_last y x z,← swap_first z y x]

private lemma hard_prefix {a b i j : α} (hab : a ≠ b) (hij : i ≠ j) (u v w : List α) (n : ℕ)
    (hu : (a::i::u).length = n) (hv : (a::j::v).length = n) (hw : (b::w).length = n)
    (bad : 4*n-2 < (treePalindromes (a::i::u) (b::w) (a::j::v)).ncard)
    (hp : (a::j::v) <+: a::b::w) : False := by
  let U := a::i::u
  let V := a::j::v
  let W := b::w
  obtain ⟨rE,rG,hS,hK,hI⟩ := extremal_structure hu hv hw bad
  have hjb : j = b := by
    have := (List.cons_prefix_cons.mp hp).2
    exact (List.cons_prefix_cons.mp this).1
  have neUV : U ≠ V := by simp [U,V,hij]
  have rev : U.reverse = V := by
    have hh := containment (u := U.reverse) (v := V) rG List.infix_append_left
      List.infix_append_right (by rw [reverse_pals]; exact hS.le)
    rcases hh with h|h
    · exact h.eq_of_length (by rw [List.length_reverse,show U.length = n from hu,hv])
    · simp only [List.reverse_reverse] at h
      exact False.elim (neUV (h.eq_of_length (hu.trans hv.symm)))
  by_cases hia : i = a
  · subst hia
    obtain ⟨t,ht⟩ := hp
    have hE : i::V <:+: U.reverse++W := by
      refine ⟨u.reverse,t,?_⟩
      have ht' : V ++ t = i::W := ht
      simp only [List.append_assoc,List.cons_append,ht']
      simp [U,List.reverse_cons,List.append_assoc]
    have hG : i::V <:+: U.reverse++V := common_near_center i (i::u) V
    have hsub : pals (i::V) ⊆ pairPals U W ∩ pairPals U V :=
      Finset.subset_inter (pals_mono hE) (pals_mono hG)
    have hlen := rich_factor rE hE
    change (pals (i::V)).card = (i::V).length at hlen
    rw [List.length_cons,show V.length=n from hv] at hlen
    have := (Finset.card_le_card hsub).trans hI
    omega
  · subst hjb
    have hmem : j ∈ u := by
      have h : j ∈ U := by
        rw [← List.mem_reverse, rev]
        simp [V]
      simp only [U, List.mem_cons] at h
      rcases h with h|h|h
      · exact absurd h.symm hab
      · exact absurd h.symm hij
      · exact h
    obtain ⟨s,r,hs,hns⟩ := List.eq_append_cons_of_mem hmem
    have hnot : j ∉ s.reverse++[i,a] := by
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hns, Ne.symm hij, Ne.symm hab⟩
    have p1 : (s.reverse++[i,a]).reverse = s.reverse++[i,a] := by
      apply complete_return rE _ hnot
      refine ⟨r.reverse, w, ?_⟩
      simp [hs, List.append_assoc]
    have p2 : (s.reverse++[i,a]++[a]).reverse = s.reverse++[i,a]++[a] := by
      apply complete_return (a := j) rG
      · refine ⟨r.reverse, v, ?_⟩
        simp [hs, List.append_assoc]
      · simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨hns, Ne.symm hij, Ne.symm hab⟩, Ne.symm hab⟩
    rw [List.reverse_append, p1] at p2
    exact hia (all_eq (a := a) (t := s.reverse++[i,a]) (by simpa using p2) i (by simp))

private lemma hard_case {a b i j : α} (hab : a ≠ b) (hij : i ≠ j) (u v w : List α) (n : ℕ)
    (hu : (a::i::u).length = n) (hv : (a::j::v).length = n) (hw : (b::w).length = n) :
    (treePalindromes (a::i::u) (b::w) (a::j::v)).ncard ≤ 4*n-2 := by
  by_contra! bad
  let U := a::i::u
  let V := a::j::v
  let W := b::w
  obtain ⟨rE,rG,hS,hK,hI⟩ := extremal_structure hu hv hw bad
  have neUV : U ≠ V := by simp [U,V,hij]
  have neUW : U ≠ W := by simp [U,W,hab]
  have neVW : V ≠ W := by simp [V,W,hab]
  have rev : U.reverse = V := by
    have hh := containment (u := U.reverse) (v := V) rG List.infix_append_left
      List.infix_append_right (by rw [reverse_pals]; exact hS.le)
    rcases hh with h|h
    · exact h.eq_of_length (by rw [List.length_reverse,show U.length = n from hu,hv])
    · simp only [List.reverse_reverse] at h
      exact False.elim (neUV (h.eq_of_length (hu.trans hv.symm)))
  have hh := containment (u := U.reverse) (v := a::W) rE List.infix_append_left
    (common_near_center a (i::u) W) (by rw [reverse_pals]; exact hK)
  simp only [List.reverse_reverse] at hh
  rw [rev] at hh
  rcases hh with h|h
  · rcases List.infix_cons_iff.mp h with h|h
    · exact hard_prefix hab hij u v w n hu hv hw bad h
    · exact neVW (h.eq_of_length (hv.trans hw.symm))
  · rcases List.infix_cons_iff.mp h with h|h
    · exact hard_prefix hab (Ne.symm hij) v u w n hv hu hw (by rw [swap_outer]; exact bad) h
    · exact neUW (h.eq_of_length (hu.trans hw.symm))

private lemma with_shared_head (a : α) (u v w : List α) {n : ℕ} (hn : 2 ≤ n)
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n) :
    (treePalindromes (a::u) w (a::v)).ncard ≤ 4*n-2 := by
  cases u with
  | nil => simp at hu; omega
  | cons i u =>
    cases v with
    | nil => simp at hv; omega
    | cons j v =>
      cases w with
      | nil => simp at hw; omega
      | cons b w =>
        by_cases h : a = b
        · subst b
          exact upper_of_prefixes hu hw hv (p := [a]) (q := [a])
            (a := i::u) (b := j::v) (c := w) (d := j::v) rfl rfl rfl rfl (by simp)
        by_cases h' : i = j
        · subst j
          exact upper_of_prefixes hu hw hv (p := [a,i]) (q := [])
            (a := u) (b := v) (c := b::w) (d := a::i::v) rfl rfl rfl rfl (by simp)
        exact hard_case h h' u v w n hu hv hw

/-! ### Three different first letters -/

/-- The palindromes that use both arms. -/
private def crossing (x y : List α) := pairPals x y \ (pals x ∪ pals y)

private lemma crossing_symm (x y : List α) : crossing x y = crossing y x := by
  unfold crossing
  rw [pair_symm, Finset.union_comm]

private lemma crossing_split {a : α} {x y p : List α} (hp : p ∈ crossing (a::x) y) :
    ∃ s t, p = s++t ∧ s <:+ (a::x).reverse ∧ t <+: y ∧ a ∈ s ∧ t ≠ [] ∧
      ((∀ c ∈ s, c ∈ t) ∨ (∀ c ∈ t, c ∈ s)) := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hn,hr,hi⟩ := mem_pals.mp h1
  simp only [Finset.mem_union, not_or] at h2
  have h3 : ¬ p <:+: (a::x).reverse := fun h => h2.1 (by
    rw [← reverse_pals]; exact mem_pals.mpr ⟨hn,hr,h⟩)
  have h4 : ¬ p <:+: y := fun h => h2.2 (mem_pals.mpr ⟨hn,hr,h⟩)
  rcases List.infix_append_iff.mp hi with h|h|⟨s,t,rfl,hs,ht⟩
  · exact absurd h h3
  · exact absurd h h4
  have hs0 : s ≠ [] := by
    rintro rfl
    exact h4 (by simpa using ht.isInfix)
  have ht0 : t ≠ [] := by
    rintro rfl
    exact h3 (by simpa using hs.isInfix)
  refine ⟨s,t,rfl,hs,ht,?_,ht0,?_⟩
  · rw [List.reverse_cons] at hs
    rcases List.suffix_concat_iff.mp hs with h|⟨r,rfl,_⟩
    · exact absurd h hs0
    · simp
  · rw [List.reverse_append] at hr
    have e1 : s <+: t.reverse++s.reverse := by rw [hr]; exact List.prefix_append _ _
    have e2 : t.reverse <+: t.reverse++s.reverse := List.prefix_append _ _
    rcases List.prefix_or_prefix_of_prefix e1 e2 with h|h
    · exact Or.inl fun c hc => by simpa using h.subset hc
    · exact Or.inr fun c hc => h.subset (by simpa using hc)

private lemma crossing_letters {a b : α} {x y p : List α}
    (hp : p ∈ crossing (a::x) (b::y)) : a ∈ b::y ∨ b ∈ a::x := by
  obtain ⟨s,t,-,hs,ht,ha,ht0,h⟩ := crossing_split hp
  have hb : b ∈ t := by
    cases t with
    | nil => exact absurd rfl ht0
    | cons d t => rw [(List.cons_prefix_cons.mp ht).1]; simp
  rcases h with h|h
  · exact Or.inl (ht.subset (h a ha))
  · exact Or.inr (List.mem_reverse.mp (hs.subset (h b hb)))

private lemma crossing_card (x y : List α) :
    (crossing x y).card + (pals x ∪ pals y).card = (pairPals x y).card := by
  unfold crossing
  apply Finset.card_sdiff_add_card_eq_card
  exact Finset.union_subset (own_pals x y) (by rw [pair_symm]; exact own_pals y x)

private lemma tree_bound (x y z : List α) :
    (treePalindromes x y z).ncard ≤ (pals x ∪ pals y ∪ pals z).card +
      (crossing x y).card + (crossing x z).card + (crossing y z).card := by
  rw [tree_card]
  have hs : pairPals x y ∪ pairPals x z ∪ pairPals y z ⊆
      (((pals x ∪ pals y ∪ pals z) ∪ crossing x y) ∪ crossing x z) ∪ crossing y z := by
    intro p hp
    simp only [crossing, Finset.mem_union, Finset.mem_sdiff] at *
    tauto
  have h0 := Finset.card_le_card hs
  have h1 := Finset.card_union_le (((pals x ∪ pals y ∪ pals z) ∪ crossing x y) ∪ crossing x z)
    (crossing y z)
  have h2 := Finset.card_union_le ((pals x ∪ pals y ∪ pals z) ∪ crossing x y) (crossing x z)
  have h3 := Finset.card_union_le (pals x ∪ pals y ∪ pals z) (crossing x y)
  omega

private lemma venn (X Y Z : Finset (List α)) :
    (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card ∧
    (X ∪ Z).card + (X ∩ Z).card = X.card + Z.card ∧
    (Y ∪ Z).card + (Y ∩ Z).card = Y.card + Z.card ∧
    (X ∪ Y ∪ Z).card + (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card =
      X.card + Y.card + Z.card + (X ∩ Y ∩ Z).card ∧
    (X ∩ Y).card + (X ∩ Z).card ≤ X.card + (X ∩ Y ∩ Z).card ∧
    (X ∩ Y).card + (Y ∩ Z).card ≤ Y.card + (X ∩ Y ∩ Z).card ∧
    (X ∩ Z).card + (Y ∩ Z).card ≤ Z.card + (X ∩ Y ∩ Z).card ∧
    (X ∩ Y ∩ Z).card ≤ (X ∩ Y).card ∧ (X ∩ Y ∩ Z).card ≤ (X ∩ Z).card ∧
    (X ∩ Y ∩ Z).card ≤ (Y ∩ Z).card := by
  have a1 := Finset.card_union_add_card_inter X Y
  have a2 := Finset.card_union_add_card_inter X Z
  have a3 := Finset.card_union_add_card_inter Y Z
  have a4 := Finset.card_union_add_card_inter (X ∪ Y) Z
  have a5 := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have a6 := Finset.card_union_add_card_inter (X ∩ Y) (X ∩ Z)
  have a7 := Finset.card_union_add_card_inter (X ∩ Y) (Y ∩ Z)
  have e4 : (X ∪ Y) ∩ Z = (X ∩ Z) ∪ (Y ∩ Z) := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have e5 : (X ∩ Z) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have e6 : (X ∩ Y) ∩ (X ∩ Z) = X ∩ Y ∩ Z := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have e7 : (X ∩ Y) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have s1 : ((X ∩ Y) ∪ (X ∩ Z)).card ≤ X.card :=
    Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  have s2 : ((X ∩ Y) ∪ (Y ∩ Z)).card ≤ Y.card :=
    Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  have s3 : ((X ∩ Z) ∪ (Y ∩ Z)).card ≤ Z.card :=
    Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  have t1 : (X ∩ Y ∩ Z).card ≤ (X ∩ Y).card := Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  have t2 : (X ∩ Y ∩ Z).card ≤ (X ∩ Z).card := Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  have t3 : (X ∩ Y ∩ Z).card ≤ (Y ∩ Z).card := Finset.card_le_card (by intro p; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  rw [e4] at a4
  rw [e5] at a5
  rw [e6] at a6
  rw [e7] at a7
  omega

private lemma eq_of_inter {X Y : Finset (List α)} (h1 : (X ∩ Y).card = X.card)
    (h2 : (X ∩ Y).card = Y.card) : X = Y := by
  have e1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := X) (s₂ := Y)) h1.ge
  have e2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := X) (s₂ := Y)) h2.ge
  exact e1.symm.trans e2

private lemma crossing_le (x y : List α) :
    (crossing x y).card + (pals x ∪ pals y).card ≤ (pals x).card + y.length := by
  rw [crossing_card]
  have h := new_on_pair x y
  have h' := Finset.card_sdiff_add_card_eq_card (own_pals x y)
  omega

private lemma crossing_le' (x y : List α) :
    (crossing x y).card + (pals x ∪ pals y).card ≤ (pals y).card + x.length := by
  rw [crossing_symm, Finset.union_comm]
  exact crossing_le y x

/-- One letter cannot occur in both other arms when all three leaf-to-leaf words are rich. -/
private lemma no_two {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x y z : List α}
    (r1 : Rich ((a::x).reverse++(b::y))) (r2 : Rich ((a::x).reverse++(c::z)))
    (r3 : Rich ((b::y).reverse++(c::z))) (hy : a ∈ b::y) (hz : a ∈ c::z) : False := by
  obtain ⟨s,s',hs,hns⟩ := List.eq_append_cons_of_mem hy
  obtain ⟨t,t',ht,hnt⟩ := List.eq_append_cons_of_mem hz
  have ps : s.reverse = s := by
    apply complete_return r1 _ hns
    refine ⟨x.reverse, s', ?_⟩
    rw [hs]; simp
  have pt : t.reverse = t := by
    apply complete_return r2 _ hnt
    refine ⟨x.reverse, t', ?_⟩
    rw [ht]; simp
  have pst : (s.reverse++t).reverse = s.reverse++t := by
    apply complete_return r3 (a := a)
    · refine ⟨s'.reverse, t', ?_⟩
      rw [hs, ht]; simp
    · simp [hns, hnt]
  rw [List.reverse_append, List.reverse_reverse, pt, ps] at pst
  cases s with
  | nil => simp at hs; exact hab hs.1.symm
  | cons d s =>
    cases t with
    | nil => simp at ht; exact hac ht.1.symm
    | cons e t =>
      simp only [List.cons_append, List.cons.injEq] at hs ht pst
      exact hbc (hs.1.trans (pst.1.symm.trans ht.1.symm))

/-- When the second arm avoids `a` and the third avoids `b`, the crossing palindromes on the two
paths through the first arm use different letters of that arm. -/
private lemma crossing_pair {a b c : α} {x y z : List α} (hab : a ≠ b)
    (hx : b ∈ a::x) (hy : a ∉ b::y) (hz : b ∉ c::z) (hcx : c ∉ a::x) :
    (crossing (a::x) (b::y)).card + (crossing (a::x) (c::z)).card ≤ (a::x).length := by
  obtain ⟨s,r,hs,hns⟩ := List.eq_append_cons_of_mem hx
  cases s with
  | nil => simp at hs; exact absurd hs.1 hab
  | cons d s =>
    have hd : a = d := by simp only [List.cons_append, List.cons.injEq] at hs; exact hs.1
    subst hd
    have h1 : crossing (a::x) (b::y) ⊆
        pals ((b::r).reverse ++ ((a::s).reverse++(b::y))) \ pals ((a::s).reverse++(b::y)) := by
      intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
      · have := hp'.1
        unfold pairPals at this
        rw [hs] at this
        simpa [List.append_assoc] using this
      · have hq : p ∈ crossing (a::s) (b::y) := by
          refine Finset.mem_sdiff.mpr ⟨h, fun h' => hp'.2 ?_⟩
          rcases Finset.mem_union.mp h' with h'|h'
          · refine Finset.mem_union_left _ (pals_mono ?_ h')
            rw [hs]; exact List.infix_append_left
          · exact Finset.mem_union_right _ h'
        rcases crossing_letters hq with h'|h'
        · exact hy h'
        · exact hns h'
    have h2 : crossing (a::x) (c::z) ⊆ pals ((a::s).reverse ++ (c::z)) \ pals (c::z) := by
      intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      obtain ⟨q,t,hpq,hq,ht,ha,ht0,h⟩ := crossing_split hp
      have hc : c ∈ t := by
        cases t with
        | nil => exact absurd rfl ht0
        | cons d t => rw [(List.cons_prefix_cons.mp ht).1]; simp
      have h' : ∀ d ∈ q, d ∈ t := h.resolve_right fun h =>
        hcx (List.mem_reverse.mp (hq.subset (h c hc)))
      have hbq : b ∉ q := fun hb => hz (ht.subset (h' b hb))
      have hqs : q <:+ (a::s).reverse := by
        have e1 : (a::s).reverse <:+ (a::x).reverse := by
          rw [hs, List.reverse_append]; exact List.suffix_append _ _
        rcases List.suffix_or_suffix_of_suffix hq e1 with h|h
        · exact h
        · have e2 : (b::(a::s).reverse) <:+ (a::x).reverse := by
            rw [hs]; exact ⟨r.reverse, by simp⟩
          rcases List.suffix_or_suffix_of_suffix hq e2 with h3|h3
          · rcases List.suffix_cons_iff.mp h3 with h4|h4
            · exact absurd (by rw [h4]; simp) hbq
            · exact h4
          · exact absurd (h3.subset (by simp)) hbq
      obtain ⟨hn,hr,_⟩ := mem_pals.mp hp'.1
      refine Finset.mem_sdiff.mpr ⟨mem_pals.mpr ⟨hn,hr,?_⟩, fun h => hp'.2 (Finset.mem_union_right _ h)⟩
      rw [hpq]
      obtain ⟨e,he⟩ := hqs
      obtain ⟨f,hf⟩ := ht
      exact ⟨e,f,by rw [← he, ← hf]; simp⟩
    have c1 := (Finset.card_le_card h1).trans (extension _ _)
    have c2 := (Finset.card_le_card h2).trans (extension _ _)
    have hl := congrArg List.length hs
    simp only [List.length_append, List.length_reverse, List.length_cons] at hl c1 c2 ⊢
    omega

private lemma single_mem {a : α} {x : List α} : [a] ∈ pals x ↔ a ∈ x := by
  rw [mem_pals]
  simp [List.singleton_infix_iff]

private lemma cyclic {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x y z : List α}
    {n : ℕ} (hn : 2 ≤ n) (hx : (a::x).length = n) (hy : (b::y).length = n)
    (hz : (c::z).length = n)
    (bad : 4*n-2 < (treePalindromes (a::x) (b::y) (c::z)).ncard)
    (h1 : b ∈ a::x) (h2 : c ∈ b::y) (h3 : a ∈ c::z)
    (h4 : a ∉ b::y) (h5 : b ∉ c::z) (h6 : c ∉ a::x) : False := by
  have k1 := crossing_pair hab h1 h4 h5 h6
  have k2 := crossing_pair (x := y) (y := z) (z := x) hbc h2 h5 h6 h4
  have k3 := crossing_pair (x := z) (y := x) (z := y) hac.symm h3 h6 h4 h5
  rw [crossing_symm (b::y) (a::x)] at k2
  rw [crossing_symm (c::z) (a::x), crossing_symm (c::z) (b::y)] at k3
  have hb := tree_bound (a::x) (b::y) (c::z)
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := venn (pals (a::x)) (pals (b::y)) (pals (c::z))
  have l1 := length_bound (a::x)
  have l2 := length_bound (b::y)
  have l3 := length_bound (c::z)
  have q1 := crossing_le (a::x) (b::y)
  have q2 := crossing_le (a::x) (c::z)
  have q3 := crossing_le (b::y) (c::z)
  have s1 : (pals (a::x) ∩ pals (b::y) ∩ pals (c::z)).card < (pals (a::x) ∩ pals (b::y)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr ⟨[b], ?_, ?_⟩
    · simp only [Finset.mem_inter, single_mem]; exact ⟨h1, by simp⟩
    · simp only [Finset.mem_inter, single_mem]; exact fun h => h5 h.2
  have s2 : (pals (a::x) ∩ pals (b::y) ∩ pals (c::z)).card < (pals (b::y) ∩ pals (c::z)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (by intro p; simp only [Finset.mem_inter]; tauto) |>.mpr
      ⟨[c], ?_, ?_⟩
    · simp only [Finset.mem_inter, single_mem]; exact ⟨h2, by simp⟩
    · simp only [Finset.mem_inter, single_mem]; exact fun h => h6 h.1.1
  have s3 : (pals (a::x) ∩ pals (b::y) ∩ pals (c::z)).card < (pals (a::x) ∩ pals (c::z)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (by intro p; simp only [Finset.mem_inter]; tauto) |>.mpr
      ⟨[a], ?_, ?_⟩
    · simp only [Finset.mem_inter, single_mem]; exact ⟨by simp, h3⟩
    · simp only [Finset.mem_inter, single_mem]; exact fun h => h4 h.1.2
  rw [hx] at k1 l1
  rw [hy] at k2 l2 q1
  rw [hz] at k3 l3 q2 q3
  omega

/-- The counting step: a tree with more than `4n - 2` palindromes has three rich leaf-to-leaf words, or
its arms have the same palindromes and two pairs of arms have `n` crossing palindromes each. -/
private lemma dichotomy (n X Y Z P Q R T A B C S : ℕ) (hS : S + P + Q + R = X + Y + Z + T)
    (hX : X ≤ n) (hY : Y ≤ n) (hZ : Z ≤ n)
    (r1 : P + Q ≤ X + T) (r2 : P + R ≤ Y + T) (r3 : Q + R ≤ Z + T)
    (t1 : T ≤ P) (t2 : T ≤ Q) (t3 : T ≤ R)
    (hb : 4*n ≤ S + A + B + C + 1)
    (a1 : A + Y ≤ n + P) (a2 : A + X ≤ n + P) (b1 : B + Z ≤ n + Q) (b2 : B + X ≤ n + Q)
    (c1 : C + Z ≤ n + R) (c2 : C + Y ≤ n + R)
    (hr : ¬ (X + Y + A = 2*n + P ∧ X + Z + B = 2*n + Q ∧ Y + Z + C = 2*n + R)) :
    P = X ∧ P = Y ∧ Q = X ∧ Q = Z ∧ ((A = n ∧ B = n) ∨ (A = n ∧ C = n) ∨ (B = n ∧ C = n)) := by
  have f1 : X ≤ T + 1 := by linarith
  have f2 : Y ≤ T + 1 := by linarith
  have f3 : Z ≤ T + 1 := by linarith
  have p1 : P ≤ X := by linarith
  have p2 : P ≤ Y := by linarith
  have p3 : Q ≤ X := by linarith
  have p4 : Q ≤ Z := by linarith
  have p5 : R ≤ Y := by linarith
  have p6 : R ≤ Z := by linarith
  have hr' : X = T ∧ Y = T ∧ Z = T := by
    by_contra h
    apply hr
    obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le t1
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le t2
    obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le t3
    obtain ⟨X, rfl⟩ := Nat.exists_eq_add_of_le (t1.trans p1)
    obtain ⟨Y, rfl⟩ := Nat.exists_eq_add_of_le (t1.trans p2)
    obtain ⟨Z, rfl⟩ := Nat.exists_eq_add_of_le (t2.trans p4)
    have x1 : X ≤ 1 := by omega
    have y1 : Y ≤ 1 := by omega
    have z1 : Z ≤ 1 := by omega
    have P1 : P ≤ 1 := by omega
    have Q1 : Q ≤ 1 := by omega
    have R1 : R ≤ 1 := by omega
    clear hr f1 f2 f3 p1 p2 p3 p4 p5 p6 t1 t2 t3
    refine ⟨?_, ?_, ?_⟩ <;> interval_cases X <;> interval_cases Y <;> interval_cases Z <;> omega
  obtain ⟨h1, h2, h3⟩ := hr'
  have P1 : P = T := le_antisymm (by linarith) t1
  have Q1 : Q = T := le_antisymm (by linarith) t2
  have R1 : R = T := le_antisymm (by linarith) t3
  refine ⟨P1.trans h1.symm, P1.trans h2.symm, Q1.trans h1.symm, Q1.trans h3.symm, ?_⟩
  have g1 : A ≤ n := by linarith
  have g2 : B ≤ n := by linarith
  have g3 : C ≤ n := by linarith
  have g4 : 4*n ≤ T + A + B + C + 1 := by linarith
  have g5 : T ≤ n := by linarith
  clear hr f1 f2 f3 p1 p2 p3 p4 p5 p6 t1 t2 t3 r1 r2 r3 h1 h2 h3 P1 Q1 R1 hS hX hY hZ hb a1 a2 b1 b2 c1 c2
  omega

private lemma distinct_heads {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : List α} {n : ℕ} (hn : 2 ≤ n) (hx : (a::x).length = n) (hy : (b::y).length = n)
    (hz : (c::z).length = n) :
    (treePalindromes (a::x) (b::y) (c::z)).ncard ≤ 4*n-2 := by
  by_contra! bad
  have bad' : 4*n ≤ (treePalindromes (a::x) (b::y) (c::z)).ncard + 1 := by omega
  have hn' : 1 < n := hn
  have hb := tree_bound (a::x) (b::y) (c::z)
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := venn (pals (a::x)) (pals (b::y)) (pals (c::z))
  have l1 := length_bound (a::x)
  have l2 := length_bound (b::y)
  have l3 := length_bound (c::z)
  have q1 := crossing_le (a::x) (b::y)
  have q2 := crossing_le (a::x) (c::z)
  have q3 := crossing_le (b::y) (c::z)
  have q1' := crossing_le' (a::x) (b::y)
  have q2' := crossing_le' (a::x) (c::z)
  have q3' := crossing_le' (b::y) (c::z)
  have e1 := crossing_card (a::x) (b::y)
  have e2 := crossing_card (a::x) (c::z)
  have e3 := crossing_card (b::y) (c::z)
  rw [hx] at l1 q1' q2'
  rw [hy] at l2 q1 q3'
  rw [hz] at l3 q2 q3
  by_cases hrich : (pairPals (a::x) (b::y)).card = 2*n ∧ (pairPals (a::x) (c::z)).card = 2*n ∧
      (pairPals (b::y) (c::z)).card = 2*n
  · obtain ⟨g1,g2,g3⟩ := hrich
    have r1 : Rich ((a::x).reverse++(b::y)) := by
      unfold Rich; rw [List.length_append,List.length_reverse,hx,hy,← two_mul]; exact g1
    have r2 : Rich ((a::x).reverse++(c::z)) := by
      unfold Rich; rw [List.length_append,List.length_reverse,hx,hz,← two_mul]; exact g2
    have r3 : Rich ((b::y).reverse++(c::z)) := by
      unfold Rich; rw [List.length_append,List.length_reverse,hy,hz,← two_mul]; exact g3
    have r1' : Rich ((b::y).reverse++(a::x)) := by
      have := rich_reverse.mpr r1
      rwa [List.reverse_append, List.reverse_reverse] at this
    have r2' : Rich ((c::z).reverse++(a::x)) := by
      have := rich_reverse.mpr r2
      rwa [List.reverse_append, List.reverse_reverse] at this
    have r3' : Rich ((c::z).reverse++(b::y)) := by
      have := rich_reverse.mpr r3
      rwa [List.reverse_append, List.reverse_reverse] at this
    have n1 : ¬ (a ∈ b::y ∧ a ∈ c::z) := fun h => no_two hab hac hbc r1 r2 r3 h.1 h.2
    have n2 : ¬ (b ∈ a::x ∧ b ∈ c::z) := fun h => no_two hab.symm hbc hac r1' r3 r2 h.1 h.2
    have n3 : ¬ (c ∈ a::x ∧ c ∈ b::y) := fun h =>
      no_two hac.symm hbc.symm hab r2' r3' r1 h.1 h.2
    have c1 : 0 < (crossing (a::x) (b::y)).card := by linarith
    have c2 : 0 < (crossing (a::x) (c::z)).card := by linarith
    have c3 : 0 < (crossing (b::y) (c::z)).card := by linarith
    obtain ⟨p1,hp1⟩ := Finset.card_pos.mp c1
    obtain ⟨p2,hp2⟩ := Finset.card_pos.mp c2
    obtain ⟨p3,hp3⟩ := Finset.card_pos.mp c3
    have m1 := crossing_letters hp1
    have m2 := crossing_letters hp2
    have m3 := crossing_letters hp3
    by_cases hay : a ∈ b::y
    · have o1 : a ∉ c::z := fun h => n1 ⟨hay,h⟩
      have o2 : c ∈ a::x := m2.resolve_left o1
      have o3 : c ∉ b::y := fun h => n3 ⟨o2,h⟩
      have o4 : b ∈ c::z := m3.resolve_right o3
      have o5 : b ∉ a::x := fun h => n2 ⟨h,o4⟩
      exact cyclic hac hab hbc.symm hn hx hz hy (by rw [← swap_last]; exact bad)
        o2 o4 hay o1 o3 o5
    · have o1 : b ∈ a::x := m1.resolve_left hay
      have o2 : b ∉ c::z := fun h => n2 ⟨o1,h⟩
      have o3 : c ∈ b::y := m3.resolve_left o2
      have o4 : c ∉ a::x := fun h => n3 ⟨h,o3⟩
      have o5 : a ∈ c::z := m2.resolve_right o4
      exact cyclic hab hac hbc hn hx hy hz bad o1 o3 o5 hay o2 o4
  · obtain ⟨w1,w2,w3,w4,w5⟩ := dichotomy n _ _ _ _ _ _ _ (crossing (a::x) (b::y)).card
      (crossing (a::x) (c::z)).card (crossing (b::y) (c::z)).card _ v4 l1 l2 l3 v5 v6 v7
      v8 v9 v10 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (fun h => hrich ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩)
    have exy := eq_of_inter w1 w2
    have exz := eq_of_inter w3 w4
    have full {s t : List α} (hs : s.length = n) (ht : t.length = n) (hst : s ≠ t)
        (he : pals s = pals t) (hc : (crossing s t).card = n) : s.reverse = t := by
      apply full_reverse (hs.trans ht.symm) hst he.le
      rw [← crossing_card, hc, he, Finset.union_self, hs]
      omega
    have nxy : a::x ≠ b::y := by simp [hab]
    have nxz : a::x ≠ c::z := by simp [hac]
    have nyz : b::y ≠ c::z := by simp [hbc]
    rcases w5 with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
    · exact nyz ((full hx hy nxy exy h).symm.trans (full hx hz nxz exz h'))
    · have u1 := full hx hy nxy exy h
      have u2 := full hy hz nyz (exy.symm.trans exz) h'
      rw [← u1, List.reverse_reverse] at u2
      exact nxz u2
    · have u1 := full hx hz nxz exz h
      have u2 := full hy hz nyz (exy.symm.trans exz) h'
      exact nxy (List.reverse_injective (u1.trans u2.symm))

theorem upper {x y z : List α} {n : ℕ} (hn : 2 ≤ n)
    (hx : x.length = n) (hy : y.length = n) (hz : z.length = n) :
    (treePalindromes x y z).ncard ≤ 4*n-2 := by
  cases x with
  | nil => simp at hx; omega
  | cons a x =>
    cases y with
    | nil => simp at hy; omega
    | cons b y =>
      cases z with
      | nil => simp at hz; omega
      | cons c z =>
        by_cases hac : a = c
        · subst c; exact with_shared_head a x z _ hn hx hz hy
        by_cases hab : a = b
        · subst b
          rw [swap_last]
          exact with_shared_head a x y _ hn hx hy hz
        by_cases hbc : b = c
        · subst c
          rw [swap_first]
          exact with_shared_head b y z _ hn hy hz hx
        exact distinct_heads hab hac hbc hn hx hy hz

end general

end OMA.P_arxiv_1805_10646_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_10646_c2.main := by
  intro n hn
  constructor
  · obtain ⟨x,y,z,hx,hy,hz,h⟩ := OMA.P_arxiv_1805_10646_c2.attainable n hn
    exact ⟨Bool,x,y,z,hx,hy,hz,h⟩
  · rintro m ⟨α,x,y,z,hx,hy,hz,rfl⟩
    classical
    exact OMA.P_arxiv_1805_10646_c2.upper hn hx hy hz
