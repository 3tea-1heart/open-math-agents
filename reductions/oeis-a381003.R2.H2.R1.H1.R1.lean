import OMAReductions.R_oeis_a381003_R2_H2_R1

-- Reduction oeis-a381003.R2.H2.R1.H1.R1 of step oeis-a381003.R2.H2.R1.H1
-- Credit: @Rahpaka

/-!
A381003. The label x - 2*f(x) is constant along each pair of endpoints.
Starting from any safe certificate, prune all labels not represented in
the prefix. This settles every forced value, including indirect ones.
An isolated hole is also settled if its new equation already holds between
two assigned endpoints.

For the remaining holes we require only a finite test on old labels.
Starting at equality, close under symmetry, composition and the endpoint
rule in parallel. At most (N+1)^2 rounds suffice. No search for a coloring
or a check of its parity is needed. The two cases differ in whether
filling m also assigns a previously linked hole.

Source: https://oeis.org/A381003 (second comment).
Safe-table approach due to @DTitovAI, see reduction oeis-a381003.R2.
-/

namespace OMA.R_oeis_a381003_R2_H2_R1_H1_R1

/-- Isolated hole. No old center links m to another hole and no
trial can immediately use an already assigned right endpoint. -/
def H1 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  let safe (N : ℕ) (f : ℕ → ℕ) :=
    f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
      ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
       f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)
  let cert (n : ℕ) (w : ℕ → ℕ) :=
    (∀ i ≤ n, w i ≤ i ∧ (0 < i → 0 < w i)) ∧
    ∃ f, safe (radius n) f ∧ ∀ i ≤ n, f i = w i
  ∀ m : ℕ, 1 < m → ∀ w : ℕ → ℕ,
    (∀ i < m, w i ≤ i ∧ (0 < i → 0 < w i)) →
    (∀ i < m, ∀ v, cert i v → (∀ j < i, w j = v j) → w i ≤ v i) →
    ∀ f : ℕ → ℕ, (∀ i < m, f i = w i) →
    (∀ x, 0 < f x → x + f x ≤ radius (m-1) ∧
      (∃ i < m, x + 2*w i = i + 2*f x) ∧
      ((x = f x ∨ 0 < f (x-f x)) ∧ f (x+f x) = f x + f (x-f x) ∨
       f x < x ∧ f (x-f x) = 0 ∧ f (x+f x) = 0)) →
    f m = 0 →
    (∀ x, 0 < f x → x - f x ≠ m) →
    (∀ t, 0 < t → t < m → f (m+t) ≠ t + w (m-t)) →
    let N := radius m
    ∃ t : ℕ, 0 < t ∧ t < m ∧
    (let grow (r : ℕ → ℕ → Prop) (x y : ℕ) :=
      r x y ∨ r y x ∨ (∃ z, r x z ∧ r z y) ∨
      ∃ i ≤ m, ∃ a d : ℕ, r a i ∧
        a + 2*(if i < m then w i else t) = i + 2*d ∧
        d ≤ a ∧ a+d ≤ N ∧ x = a-d ∧ y = a+d
     ∀ i < m, ∀ j < m, (grow^[((N+1)^2)]) Eq i j → i + 2*w j = j + 2*w i)

/-- Linked hole. At least one old center forces the new label
to propagate immediately to another unassigned index. -/
def H2 : Prop :=
  let radius (n : ℕ) :=
    let s := n+1
    2 * (8 * 3^(s+(4*s+4)) * ((4*s+6) * (3^s*n))) + n
  let safe (N : ℕ) (f : ℕ → ℕ) :=
    f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
      ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
       f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)
  let cert (n : ℕ) (w : ℕ → ℕ) :=
    (∀ i ≤ n, w i ≤ i ∧ (0 < i → 0 < w i)) ∧
    ∃ f, safe (radius n) f ∧ ∀ i ≤ n, f i = w i
  ∀ m : ℕ, 1 < m → ∀ w : ℕ → ℕ,
    (∀ i < m, w i ≤ i ∧ (0 < i → 0 < w i)) →
    (∀ i < m, ∀ v, cert i v → (∀ j < i, w j = v j) → w i ≤ v i) →
    ∀ f : ℕ → ℕ, (∀ i < m, f i = w i) →
    (∀ x, 0 < f x → x + f x ≤ radius (m-1) ∧
      (∃ i < m, x + 2*w i = i + 2*f x) ∧
      ((x = f x ∨ 0 < f (x-f x)) ∧ f (x+f x) = f x + f (x-f x) ∨
       f x < x ∧ f (x-f x) = 0 ∧ f (x+f x) = 0)) →
    f m = 0 →
    (∃ x, 0 < f x ∧ x - f x = m) →
    let N := radius m
    ∃ t : ℕ, 0 < t ∧ t < m ∧
    (let grow (r : ℕ → ℕ → Prop) (x y : ℕ) :=
      r x y ∨ r y x ∨ (∃ z, r x z ∧ r z y) ∨
      ∃ i ≤ m, ∃ a d : ℕ, r a i ∧
        a + 2*(if i < m then w i else t) = i + 2*d ∧
        d ≤ a ∧ a+d ≤ N ∧ x = a-d ∧ y = a+d
     ∀ i < m, ∀ j < m, (grow^[((N+1)^2)]) Eq i j → i + 2*w j = j + 2*w i)

/-- Even though relations are written on ℕ, each strict change adds a
pair in the finite square. Outside, only the diagonal is present. -/
lemma settle (N : ℕ) (r : ℕ → ℕ → ℕ → Prop)
    (inc : ∀ k x y, r k x y → r (k+1) x y)
    (loc : ∀ k x y, r k x y → x = y ∨ x ≤ N ∧ y ≤ N)
    (refl : ∀ k x, r k x x) :
    ∃ k ≤ (N+1)^2, ∀ x y, r (k+1) x y → r k x y := by
  classical
  let B := Finset.range (N+1) ×ˢ Finset.range (N+1)
  let S (k : ℕ) := B.filter fun p => r k p.1 p.2
  have size : B.card = (N+1)^2 := by simp [B, pow_two]
  by_contra! bad
  have lower (k : ℕ) (hk : k ≤ (N+1)^2+1) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨x,y,hp,hn⟩ := bad k (by omega)
      have xy := (loc _ _ _ hp).resolve_left (fun e => hn (by rw [e]; exact refl k y))
      have ss : S k ⊂ S (k+1) := by
        constructor
        · intro p h
          obtain ⟨b,a⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨b, inc _ _ _ a⟩
        · intro back
          have mem : (x,y) ∈ S (k+1) := by
            apply Finset.mem_filter.mpr
            exact ⟨by simp [B]; omega, hp⟩
          exact hn (Finset.mem_filter.mp (back mem)).2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ss))
  have upper : (S ((N+1)^2+1)).card ≤ B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have := lower ((N+1)^2+1) le_rfl
  omega

/-- Use the least member of a class as its color. -/
lemma paint (r : ℕ → ℕ → Prop) (hr : Equivalence r) :
    ∃ c : ℕ → ℕ, ∀ x y, c x = c y ↔ r x y := by
  classical
  have ex (x) : ∃ y, r x y := ⟨x, hr.refl _⟩
  let c (x) := Nat.find (ex x)
  have mem (x) : r x (c x) := Nat.find_spec (ex x)
  refine ⟨c, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact hr.trans (mem x) (hr.symm (show r y (c x) by rw [h]; exact mem y))
  · exact Nat.le_antisymm (Nat.find_min' (ex x) (hr.trans h (mem y)))
      (Nat.find_min' (ex y) (hr.trans (hr.symm h) (mem x)))

/-- A clash-free bounded round suffices. Parity follows from the
endpoint operation and never needs to be imposed on the trial. -/
lemma fromRounds (N m t : ℕ) (w : ℕ → ℕ) (ht : 0 < t) (lt : t < m) :
  let grow (r : ℕ → ℕ → Prop) (x y : ℕ) :=
      r x y ∨ r y x ∨ (∃ z, r x z ∧ r z y) ∨
      ∃ i ≤ m, ∃ a d : ℕ, r a i ∧
        a + 2*(if i < m then w i else t) = i + 2*d ∧
        d ≤ a ∧ a+d ≤ N ∧ x = a-d ∧ y = a+d
  (∀ i < m, ∀ j < m, (grow^[((N+1)^2)]) Eq i j → i + 2*w j = j + 2*w i) →
    ∃ t : ℕ, 0 < t ∧ t < m ∧ ∃ c : ℕ → ℕ,
      (∀ i < m, ∀ j < m, c i = c j → i + 2*w j = j + 2*w i) ∧
      (∀ i ≤ m, ∀ x, c x = c i → x % 2 = i % 2) ∧
      ∀ i ≤ m, ∀ x d : ℕ, c x = c i →
        x + 2*(if i < m then w i else t) = i + 2*d →
        d ≤ x → x+d ≤ N → c (x-d) = c (x+d) := by
  intro grow ok
  let r (k : ℕ) := (grow^[k]) Eq
  have step (k : ℕ) : r (k+1) = grow (r k) :=
    Function.iterate_succ_apply' grow k Eq
  have inc (k x y) (h : r k x y) : r (k+1) x y := by
    rw [step]
    exact Or.inl h
  have refl (k x) : r k x x := by
    induction k with
    | zero => exact Eq.refl x
    | succ k ih => exact inc k _ _ ih
  have inv (k x y) (h : r k x y) :
      (x = y ∨ x ≤ N ∧ y ≤ N) ∧ x % 2 = y % 2 := by
    induction k generalizing x y with
    | zero =>
      change x = y at h
      exact ⟨Or.inl h, congrArg (· % 2) h⟩
    | succ k ih =>
      rw [step] at h
      rcases h with h | h | ⟨z,u,v⟩ | ⟨i,_,a,d,_,_,hd,cap,rfl,rfl⟩
      · exact ih _ _ h
      · have := ih _ _ h
        omega
      · have hu := ih _ _ u
        have hv := ih _ _ v
        omega
      · omega
  obtain ⟨k,hk,back⟩ := settle N r inc (fun k x y h => (inv k x y h).1) refl
  have closed (x y) (h : grow (r k) x y) : r k x y :=
    back _ _ (by rw [step]; exact h)
  have equiv : Equivalence (r k) :=
    ⟨refl k, fun h => closed _ _ (.inr (.inl h)),
      fun u v => closed _ _ (.inr (.inr (.inl ⟨_,u,v⟩)))⟩
  obtain ⟨c,hc⟩ := paint (r k) equiv
  refine ⟨t,ht,lt,c,?_,?_,?_⟩
  · intro i hi j hj e
    apply ok i hi j hj
    have up (l : ℕ) (hl : k ≤ l) : r l i j := by
      induction l, hl using Nat.le_induction with
      | base => exact (hc _ _).mp e
      | succ l _ ih => exact inc l _ _ ih
    exact up _ hk
  · intro i _ x e
    exact (inv k x i ((hc _ _).mp e)).2
  · intro i hi a d e eq hd cap
    exact (hc _ _).mpr (closed _ _ (.inr (.inr (.inr
      ⟨i,hi,a,d,(hc _ _).mp e,eq,hd,cap,rfl,rfl⟩))))

/-- An assigned last position needs no search. Give holes a separate
color and shift all signed labels by 2*m+1. -/
lemma fromTable (N m : ℕ) (w g : ℕ → ℕ)
    (pre : ∀ i < m, g i = w i) (_zero : g 0 = 0)
    (pos : ∀ i < m, 0 < i → 0 < w i)
    (hm : 0 < g m) (lt : g m < m)
    (valid : ∀ x, 0 < g x → 2*g x ≤ x+2*m ∧
      ((x = g x ∨ 0 < g (x-g x)) ∧ g (x+g x) = g x + g (x-g x) ∨
       g x < x ∧ g (x-g x) = 0 ∧ g (x+g x) = 0)) :
    ∃ t : ℕ, 0 < t ∧ t < m ∧ ∃ c : ℕ → ℕ,
      (∀ i < m, ∀ j < m, c i = c j → i + 2*w j = j + 2*w i) ∧
      (∀ i ≤ m, ∀ x, c x = c i → x % 2 = i % 2) ∧
      ∀ i ≤ m, ∀ x d : ℕ, c x = c i →
        x + 2*(if i < m then w i else t) = i + 2*d →
        d ≤ x → x+d ≤ N → c (x-d) = c (x+d) := by
  let c (x : ℕ) := if x = 0 ∨ 0 < g x then x + 2*m + 1 - 2*g x else 0
  have bound (x) : 2*g x ≤ x+2*m := by
    by_cases h : 0 < g x
    · exact (valid x h).1
    · omega
  have seed (i) (hi : i ≤ m) : i = 0 ∨ 0 < g i := by
    rcases hi.eq_or_lt with rfl | h
    · exact Or.inr hm
    · by_cases z : i = 0
      · exact Or.inl z
      · rw [pre _ h]
        exact Or.inr (pos _ h (by omega))
  have eqn (i) (hi : i ≤ m) (x) (e : c x = c i) : x+2*g i = i+2*g x := by
    have bi := bound i
    have bx := bound x
    dsimp [c] at e
    rw [if_pos (seed i hi)] at e
    split at e <;> omega
  refine ⟨g m,hm,lt,c,?_,?_,?_⟩
  · intro i hi j hj e
    rw [← pre _ hi, ← pre _ hj]
    exact eqn j hj.le i e
  · intro i hi x e
    have := eqn i hi x e
    omega
  · intro i hi x d e h hd _
    have a : (if i < m then w i else g m) = g i := by
      split
      · exact (pre _ (by omega)).symm
      · rw [show i = m by omega]
    rw [a] at h
    have := eqn i hi x e
    have hx : d = g x := by omega
    subst d
    by_cases z : g x = 0
    · simp [z]
    have b := bound (x-g x)
    have b' := bound (x+g x)
    rcases (valid x (by omega)).2 with ⟨l,r⟩ | ⟨l,p,q⟩
    · dsimp only [c]
      rw [if_pos (show x-g x = 0 ∨ 0 < g (x-g x) by omega),
          if_pos (show x+g x = 0 ∨ 0 < g (x+g x) by omega)]
      omega
    · dsimp only [c]
      rw [if_neg (by omega), if_neg (by omega)]

/-- Prune entire classes of equal labels. The two endpoints of a
resolved edge are retained together or dropped together. -/
lemma prune (B m : ℕ) (hm : 1 < m) (w g : ℕ → ℕ)
    (small : ∀ i < m, w i ≤ i ∧ (0 < i → 0 < w i))
    (hb : m-1 ≤ B) (pre : ∀ i < m, g i = w i)
    (safe : ∀ i, i ≤ B → 0 < g i → i + g i ≤ B ∧
      ((i ≤ g i ∨ 0 < g (i-g i)) ∧ g (i+g i) = g i + g (i-g i) ∨
       g i < i ∧ g (i-g i) = 0 ∧ g (i+g i) = 0)) :
    ∃ f : ℕ → ℕ, (∀ i < m, f i = w i) ∧
      ∀ x, 0 < f x → x + f x ≤ B ∧
      (∃ i < m, x + 2*w i = i + 2*f x) ∧
      ((x = f x ∨ 0 < f (x-f x)) ∧ f (x+f x) = f x + f (x-f x) ∨
       f x < x ∧ f (x-f x) = 0 ∧ f (x+f x) = 0) := by
  classical
  let keep (x : ℕ) := x ≤ B ∧ ∃ i < m, x + 2*w i = i + 2*g x
  let f (x : ℕ) := if keep x then g x else 0
  have base (i) (hi : i < m) : keep i :=
    ⟨by omega, i, hi, by rw [pre _ hi]⟩
  refine ⟨f, fun i hi => (if_pos (base i hi)).trans (pre _ hi), ?_⟩
  intro x hx
  have k : keep x := by
    by_contra no
    simp [f, no] at hx
  have fx : f x = g x := if_pos k
  rw [fx] at hx ⊢
  obtain ⟨cap,edge⟩ := safe x k.1 hx
  refine ⟨cap,k.2,?_⟩
  have d : g x ≤ x := by
    by_cases h : x < m
    · rw [pre _ h]
      exact (small x h).1
    · obtain ⟨i,hi,e⟩ := k.2
      have := (small i hi).1
      omega
  rcases edge with ⟨l,r⟩ | ⟨l,p,q⟩
  · have linked : keep (x-g x) ↔ keep (x+g x) := by
      constructor <;> rintro ⟨_,i,hi,e⟩ <;> exact ⟨by omega,i,hi,by omega⟩
    by_cases yes : keep (x-g x)
    · left
      dsimp only [f]
      rw [if_pos yes, if_pos (linked.mp yes)]
      exact ⟨by omega,r⟩
    · have ne : x ≠ g x := fun e => yes (by rw [show x-g x = 0 by omega]; exact base 0 (by omega))
      exact Or.inr ⟨by omega, if_neg yes, if_neg (mt linked.mpr yes)⟩
  · right
    exact ⟨l, by simp [f,p], by simp [f,q]⟩

theorem main : H1 → H2 → OMA.R_oeis_a381003_R2_H2_R1.H1 := by
  classical
  intro isolated linked
  unfold OMA.R_oeis_a381003_R2_H2_R1.H1
  intro radius safe cert m hm w hw least
  have small (i) (hi : i < m) : w i ≤ i ∧ (0 < i → 0 < w i) :=
    hw.1 i (by omega)
  have pos (i) (hi : i < m) := (small i hi).2
  obtain ⟨g,hg,old⟩ := hw.2
  have hb : m-1 ≤ radius (m-1) := Nat.le_add_left _ _
  obtain ⟨f,pre,valid⟩ := prune (radius (m-1)) m hm w g small hb
    (fun i hi => old i (by omega)) hg.2
  have zero : f 0 = 0 :=
    (pre 0 (by omega)).trans (Nat.eq_zero_of_le_zero (small 0 (by omega)).1)
  have strip (x) (p : 0 < f x) : 2*f x < x+m := by
    obtain ⟨i,hi,e⟩ := (valid x p).2.1
    have := (small i hi).1
    omega
  by_cases filled : 0 < f m
  · -- The label comes from a strictly earlier index.
    have := strip m filled
    apply fromTable (radius m) m w f pre zero pos filled (by omega)
    exact fun x p => ⟨by have := strip x p; omega, (valid x p).2.2⟩
  have hole : f m = 0 := by omega
  by_cases attached : ∃ x, 0 < f x ∧ x - f x = m
  · obtain ⟨t,p,l,test⟩ := linked m hm w small least f pre valid hole attached
    exact fromRounds (radius m) m t w p l test
  have alone (x) (hx : 0 < f x) : x - f x ≠ m :=
    fun e => attached ⟨x,hx,e⟩
  by_cases hit : ∃ t, 0 < t ∧ t < m ∧ f (m+t) = t + w (m-t)
  · -- Neither endpoint of any old equation can be m.
    obtain ⟨t,pt,lt,e⟩ := hit
    have right (x) (p : 0 < f x) : x + f x ≠ m := by
      intro eq
      have hx : x < m := by omega
      have d : f x ≤ x := by rw [pre x hx]; exact (small x hx).1
      have filledLeft : x = f x ∨ 0 < f (x-f x) := by
        by_cases z : x = f x
        · exact Or.inl z
        · right
          rw [pre _ (by omega)]
          exact pos _ (by omega) (by omega)
      have edge := (valid x p).2.2
      rw [eq] at edge
      omega
    let u (x : ℕ) := if x = m then t else f x
    apply fromTable (radius m) m w u (fun i hi => by
      simp only [u, if_neg hi.ne, pre _ hi]) (by simp [u,zero,show 0 ≠ m by omega])
      pos (by simp [u,pt]) (by simp [u,lt])
    intro x p
    by_cases eq : x = m
    · subst x
      have lm : m-t < m := by omega
      have leftVal := pos _ lm (by omega)
      have high : m+t ≠ m := by omega
      have um : u m = t := if_pos rfl
      have ul : u (m-t) = w (m-t) := by rw [show u (m-t) = f (m-t) from if_neg lm.ne, pre _ lm]
      have ur : u (m+t) = t + w (m-t) := by rw [show u (m+t) = f (m+t) from if_neg high, e]
      rw [um,ul,ur]
      exact ⟨by omega, Or.inl ⟨Or.inr leftVal,rfl⟩⟩
    · have ux : u x = f x := if_neg eq
      rw [ux] at p ⊢
      have a : u (x-f x) = f (x-f x) := if_neg (alone x p)
      have b : u (x+f x) = f (x+f x) := if_neg (right x p)
      rw [a,b]
      exact ⟨by have := strip x p; omega, (valid x p).2.2⟩
  · have miss (t) (p : 0 < t) (l : t < m) : f (m+t) ≠ t + w (m-t) :=
      fun e => hit ⟨t,p,l,e⟩
    obtain ⟨t,p,l,test⟩ := isolated m hm w small least f pre valid hole alone miss
    exact fromRounds (radius m) m t w p l test

end OMA.R_oeis_a381003_R2_H2_R1_H1_R1
