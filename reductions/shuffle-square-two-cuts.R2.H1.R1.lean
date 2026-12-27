import OMAReductions.R_shuffle_square_two_cuts_R2

/-!
# Generic gap profiles and one locked zero

This reduces the price step of the two-cut shuffle-square problem.
The source is Conjecture 3 in section 6.3 of https://arxiv.org/abs/2503.22043.

The first hypothesis is a covering problem over the reals. Number the
gaps before, between and after the n ones by 0 through n. For each profile
choose cut gaps i and j, an order and a monotone walk (R,B) from (0,0) to
(n/2,n/2). At step k the two coordinates count the red and blue ones read.
The outer quantifiers in this choice matter. The walk and the order must
serve all prices. Within each price test the zeros in a cut gap get the
better of the available revenues. No lengths of cut pieces are chosen.
The profiles only need to be covered away from subset-sum ties.

The second hypothesis concerns an obstruction at integer scale. For a
fixed reading xyz, add one zero either side of y. If the upper tests pass
yet two tight tests demand opposite placements, a continuous split would
have to put half the zero at each site. The hypothesis asks for a repair
on the input words which give rise to these two interior sites. It allows
new cuts and new markings.

The proof of the reduction uses three signed levels of 2p+q. They turn
the upper tests into simultaneous choices, except possibly for one zero.
An option at either end of the word always has nonnegative revenue, so
the obstruction can only arise between the two interior joins. Scaling
and a binary perturbation transfer the cover to profiles with ties and
empty gaps. The concluding argument builds the actual set of red marks.
-/
namespace OMA.R_shuffle_square_two_cuts_R2_H1_R1

open Finset

/-- Cover the positive generic real profiles. The two cut gaps may send
their mass to the better of their possible positions separately for
each price. The order codes 0, 1, 2 represent CBA, BAC, ACB. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ g : ℕ → ℝ, (∀ i ≤ n, 0 < g i) →
    (∀ s t : Finset ℕ, s ⊆ range (n+1) → t ⊆ range (n+1) →
      ∑ i ∈ s, g i = ∑ i ∈ t, g i → s = t) →
    ∃ (i j : ℕ) (o : Fin 3) (R B : ℕ → ℕ),
      i ≤ j ∧ j ≤ n ∧ Monotone R ∧ Monotone B ∧
      (∀ k, R k + B k = k) ∧ R n = B n ∧
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        let u := fun k => max (p (R k)) (-p (B k))
        let v := fun k =>
          if o = 0 then
            if k < i then u (n-i+k)
            else if j < k then u (k-j)
            else if i = j then max (max (u 0) (u n)) (u (n-i))
            else if k = i then max (u n) (u (n-j))
            else if k = j then max (u 0) (u (n-i))
            else u (n-j+(k-i))
          else if o = 1 then
            if k < i then u (j-i+k)
            else if j < k then u k
            else if k = i then max (u 0) (u j)
            else if k = j then max (u (j-i)) (u j)
            else u (k-i)
          else
            if k < i then u k
            else if j < k then u (i+(k-j))
            else if k = j then max (u n) (u i)
            else if k = i then max (u i) (u (i+(n-j)))
            else u (i+(n-j)+(k-i))
        0 ≤ ∑ k ∈ range (n+1), g k * (v k : ℝ)

/-- Repair a single locked zero. The fixed pieces read xyz.
One additional zero can go after x or after xy. Opposite tight
prices force exactly half at each site. A repair can change the
cuts, permutation and marking. -/
def H2 : Prop :=
  ∀ W : List (Fin 2) → (ℕ → ℤ) → ℤ, (∀ p, W [] p = 0) →
    (∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0) →
  ∀ (x y z : List (Fin 2)) (R B : ℕ → ℕ), Monotone R → Monotone B →
    (∀ k, R k + B k = k) →
    let v := x ++ y ++ z
    let l := x.count 1
    let r := (x++y).count 1
    let u := fun (p : ℕ → ℤ) k => max (p (R k)) (-p (B k))
    let F := fun p => W v (u p)
    let unit := fun p : ℕ → ℤ => ∀ k, -1 ≤ p k ∧ p k ≤ 1
    R (v.count 1) = B (v.count 1) → Odd (v.count 0) →
    (∀ p, unit p → 0 ≤ F p + max (u p l) (u p r)) →
    (∃ p, unit p ∧ F p = 0 ∧ u p l = -1 ∧ u p r = 1) →
    (∃ q, unit q ∧ F q = 0 ∧ u q l = 1 ∧ u q r = -1) →
    ∀ w, (w = y ++ x ++ [0] ++ z ∨ w = x ++ [0] ++ z ++ y) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p, unit p → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card))

/-!
# Three price levels

The three signed level sets of 2p+q let us combine two price tests
while only invoking the given inequality at unit prices.
-/

lemma price_levels :
    ∃ f : Fin 3 → ℤ → ℤ,
      (∀ j, Monotone (f j)) ∧ (∀ j t, f j (-t) = -f j t) ∧
      (∀ j t, -1 ≤ f j t ∧ f j t ≤ 1) ∧
      ∀ t : ℤ, -3 ≤ t → t ≤ 3 → ∑ j, f j t = t := by
  let f := fun (j : Fin 3) (t : ℤ) =>
    if (j.val : ℤ) < t then (1:ℤ) else if t < -(j.val : ℤ) then -1 else 0
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j a b hab
    unfold f
    split_ifs <;> omega
  · intro j t
    unfold f
    split_ifs <;> omega
  · intro j t
    unfold f
    split_ifs <;> omega
  · intro t h₁ h₂
    interval_cases t <;> decide

section
variable (f : Fin 3 → ℤ → ℤ) (hm : ∀ j, Monotone (f j))
  (ho : ∀ j t, f j (-t) = -f j t)
  (ht : ∀ t : ℤ, -3 ≤ t → t ≤ 3 → ∑ j, f j t = t)
variable (M P : ((ℕ → ℤ) → ℤ) → Prop)
  (mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q))
  (pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q)

include hm ho mdef in
lemma point_menu (a b : ℕ) : M (fun p => max (p a) (-p b)) := by
  rw [mdef]
  constructor
  · intro p h
    have := h a
    have := h b
    omega
  · intro p q j
    rw [← ho]
    apply max_le
    · apply hm j
      omega
    · apply hm j
      omega

include hm mdef in
lemma max_menu {X Y : (ℕ → ℤ) → ℤ} (hx : M X) (hy : M Y) :
    M (fun p => max (X p) (Y p)) := by
  rw [mdef] at hx hy ⊢
  constructor
  · intro p h
    have := hx.1 p h
    have := hy.1 p h
    omega
  · intro p q j
    exact max_le ((hx.2 p q j).trans (hm j (by omega)))
      ((hy.2 p q j).trans (hm j (by omega)))

include ht mdef pdef in
lemma menu_payment {X : (ℕ → ℤ) → ℤ} (hx : M X) : P X := by
  rw [pdef]
  rw [mdef] at hx
  intro p q hp hq
  have := hx.1 p hp
  have := hx.1 q hq
  exact (sum_le_sum (s:=univ) (fun j _ => hx.2 p q j)).trans
    (le_of_eq (ht _ (by omega) (by omega)))

include pdef in
lemma payment_zero : P (fun _ => 0) := by
  rw [pdef]
  simp

include pdef in
lemma payment_add {X Y : (ℕ → ℤ) → ℤ} (hx : P X) (hy : P Y) :
    P (fun p => X p + Y p) := by
  rw [pdef] at hx hy ⊢
  intro p q hp hq
  rw [sum_add_distrib]
  have := hx p q hp hq
  have := hy p q hp hq
  omega

include pdef in
lemma payment_mul (n : ℕ) {X : (ℕ → ℤ) → ℤ} (hx : P X) :
    P (fun p => (n:ℤ)*X p) := by
  rw [pdef] at hx ⊢
  intro p q hp hq
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hx p q hp hq) (Int.natCast_nonneg n)).trans_eq (by ring)
end

section
variable (f : Fin 3 → ℤ → ℤ) (hm : ∀ j, Monotone (f j))
  (hf : ∀ j t, -1 ≤ f j t ∧ f j t ≤ 1)
  (ht : ∀ t : ℤ, -3 ≤ t → t ≤ 3 → ∑ j, f j t = t)
variable (M P : ((ℕ → ℤ) → ℤ) → Prop)
  (mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q))
  (pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q)

variable {X Y T : (ℕ → ℤ) → ℤ} {r : ℕ}

include hm ht hf mdef pdef in
lemma average (hT : P T) (hx : M X) (hy : M Y)
    (h : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
      0 ≤ T p + (r:ℤ)*max (X p) (Y p))
    {p q : ℕ → ℤ} (hp : ∀ i, -1 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, -1 ≤ q i ∧ q i ≤ 1) :
    0 ≤ 2*T p + T q + (r:ℤ)*max (2*X p+X q) (2*Y p+Y q) := by
  let L := fun j i => f j (2*p i+q i)
  have e : 0 ≤ ∑ j, (T (L j) + (r:ℤ)*max (X (L j)) (Y (L j))) :=
    sum_nonneg (fun j _ => h _ (fun i => hf j _))
  rw [sum_add_distrib,← mul_sum] at e
  apply e.trans
  apply add_le_add ((pdef T).mp hT _ _ hp hq)
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg r)
  rw [mdef] at hx hy
  let d := max (2*X p+X q) (2*Y p+Y q)
  have dx := hx.1 p hp
  have dy := hy.1 p hp
  have ex := hx.1 q hq
  have ey := hy.1 q hq
  have hc : ∑ j, f j d = d := ht _ (by unfold d; omega) (by unfold d; omega)
  apply le_trans _ hc.le
  apply sum_le_sum
  intro j _
  exact max_le ((hx.2 p q j).trans (hm j (le_max_left _ _)))
    ((hy.2 p q j).trans (hm j (le_max_right _ _)))

include hm ht hf mdef pdef in
lemma obstruct (hT : P T) (hx : M X) (hy : M Y)
    (h : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
      0 ≤ T p + max (X p) (Y p))
    {p q : ℕ → ℤ} (hp : ∀ i, -1 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, -1 ≤ q i ∧ q i ≤ 1)
    (h₁ : T p + X p < 0) (h₂ : T q + Y q < 0) :
    T p = 0 ∧ X p = -1 ∧ Y p = 1 := by
  have e := average f hm hf ht M P mdef pdef (r:=1) hT hx hy
    (by simpa using h) hp hq
  have dx := ((mdef X).mp hx).1 p hp
  have dy := ((mdef Y).mp hy).1 p hp
  have ex := ((mdef X).mp hx).1 q hq
  have ey := ((mdef Y).mp hy).1 q hq
  norm_num at e
  omega

include hm ht hf mdef pdef in
lemma one_choice (hT : P T) (hx : M X) (hy : M Y)
    (h : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
      0 ≤ T p + ((r:ℤ)+1)*max (X p) (Y p)) :
    let F := fun p => T p + (r:ℤ)*max (X p) (Y p)
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → 0 ≤ F p + X p) ∨
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → 0 ≤ F p + Y p) ∨
    (r = 0 ∧
      (∃ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) ∧ T p = 0 ∧ X p = -1 ∧ Y p = 1) ∧
      (∃ q : ℕ → ℤ, (∀ i, -1 ≤ q i ∧ q i ≤ 1) ∧ T q = 0 ∧ X q = 1 ∧ Y q = -1)) := by
  intro F
  by_cases a : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → 0 ≤ F p + X p
  · exact Or.inl a
  right
  by_cases b : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → 0 ≤ F p + Y p
  · exact Or.inl b
  right
  push Not at a b
  obtain ⟨p,hp,ap⟩ := a
  obtain ⟨q,hq,bq⟩ := b
  have hF : P F := payment_add f P pdef hT
    (payment_mul f P pdef r (menu_payment f ht M P mdef pdef (max_menu f hm M mdef hx hy)))
  have he (v : ℕ → ℤ) (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1) :
      0 ≤ F v + max (X v) (Y v) := by
    simpa only [F,add_mul,one_mul,add_assoc] using h v hv
  obtain ⟨fp,xp,yp⟩ := obstruct f hm hf ht M P mdef pdef hF hx hy he hp hq ap bq
  obtain ⟨fq,yq,xq⟩ := obstruct f hm hf ht M P mdef pdef hF hy hx
    (by simpa only [max_comm] using he) hq hp bq ap
  have e := average f hm hf ht M P mdef pdef (r:=r+1) hT hx hy
    (by simpa using h) hp hq
  unfold F at fp fq
  rw [xp,yp] at fp
  rw [xq,yq] at fq
  rw [xp,yp,xq,yq] at e
  norm_num at fp fq e
  exact ⟨by omega,⟨p,hp,by omega,xp,yp⟩,q,hq,by omega,xq,yq⟩
end

section
variable (f : Fin 3 → ℤ → ℤ) (hm : ∀ j, Monotone (f j))
  (hf : ∀ j t, -1 ≤ f j t ∧ f j t ≤ 1)
  (ht : ∀ t : ℤ, -3 ≤ t → t ≤ 3 → ∑ j, f j t = t)
variable (M P : ((ℕ → ℤ) → ℤ) → Prop)
  (mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q))
  (pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q)

variable {X Y T : (ℕ → ℤ) → ℤ}

include hm ht hf mdef pdef in
lemma round_supply (hT : P T) (hx : M X) (hy : M Y) (r : ℕ)
    (h : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
      0 ≤ T p + (r:ℤ)*max (X p) (Y p)) :
    ∃ i j : ℕ, let F := fun p => T p + (i:ℤ)*X p + (j:ℤ)*Y p
    (r = i+j ∧ (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ F p)) ∨
    (r = i+j+1 ∧
      (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ F p + max (X p) (Y p)) ∧
      (∃ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) ∧ F p = 0 ∧ X p = -1 ∧ Y p = 1) ∧
      (∃ q : ℕ → ℤ, (∀ k, -1 ≤ q k ∧ q k ≤ 1) ∧ F q = 0 ∧ X q = 1 ∧ Y q = -1)) := by
  induction r generalizing T with
  | zero =>
    exact ⟨0,0,Or.inl ⟨rfl,by simpa using h⟩⟩
  | succ r ih =>
    rcases one_choice f hm hf ht M P mdef pdef (r:=r) hT hx hy
        (by simpa using h) with ha|hb|⟨he,hp,hq⟩
    · have hp := payment_add f P pdef hT (menu_payment f ht M P mdef pdef hx)
      obtain ⟨i,j,hij⟩ := ih hp (by
        intro p ht
        have h' : 0 ≤ T p + (r:ℤ)*max (X p) (Y p) + X p := ha p ht
        omega)
      refine ⟨i+1,j,?_⟩
      have eq (p) : T p + ((i+1:ℕ):ℤ)*X p + (j:ℤ)*Y p =
          T p + X p + (i:ℤ)*X p + (j:ℤ)*Y p := by push_cast; ring
      simpa only [eq,Nat.add_right_comm i 1 j,Nat.succ_eq_add_one,Nat.add_left_inj] using hij
    · have hp := payment_add f P pdef hT (menu_payment f ht M P mdef pdef hy)
      obtain ⟨i,j,hij⟩ := ih hp (by
        intro p ht
        have h' : 0 ≤ T p + (r:ℤ)*max (X p) (Y p) + Y p := hb p ht
        omega)
      refine ⟨i,j+1,?_⟩
      have eq (p) : T p + (i:ℤ)*X p + ((j+1:ℕ):ℤ)*Y p =
          T p + Y p + (i:ℤ)*X p + (j:ℤ)*Y p := by push_cast; ring
      simpa only [eq,← Nat.add_assoc,Nat.succ_eq_add_one,Nat.add_left_inj] using hij
    · subst r
      exact ⟨0,0,Or.inr ⟨rfl,by simpa using h,by simpa using hp,by simpa using hq⟩⟩

include hm ht hf mdef pdef in
lemma safe_supply (hT : P T) (hx : M X) (hy : M Y)
    (hn : ∀ p, 0 ≤ X p) (r : ℕ)
    (h : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
      0 ≤ T p + (r:ℤ)*max (X p) (Y p)) :
    ∃ i j : ℕ, r = i+j ∧ ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ T p + (i:ℤ)*X p + (j:ℤ)*Y p := by
  obtain ⟨i,j,hij⟩ := round_supply f hm hf ht M P mdef pdef hT hx hy r h
  rcases hij with h|⟨_,_,⟨p,_,_,hp,_⟩,_⟩
  · exact ⟨i,j,h⟩
  · have := hn p
    omega
end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma weight_append (a b : List (Fin 2)) (p : ℕ → ℤ) :
    W (a ++ b) p = W a p + W b (fun i => p (a.count 1 + i)) := by
  induction b using List.reverseRecOn with
  | nil => simp [hn]
  | append_singleton b d ih =>
    rw [← List.append_assoc,hs,hs,ih,List.count_append]
    simp only [add_assoc]

lemma weight_repl (l : ℕ) (p : ℕ → ℤ) : W (List.replicate l 0) p = (l:ℤ)*p 0 := by
  induction l with
  | zero => simp [hn]
  | succ l ih =>
    rw [List.replicate_succ',hs,ih]
    simp [List.count_replicate,add_mul]

lemma weight_profile (w : List (Fin 2)) (n : ℕ) (hw : w.count 1 ≤ n) (p : ℕ → ℤ) :
    W w p = ∑ i ∈ range (n+1), W w (fun k => if i = k then 1 else 0) * p i := by
  induction w using List.reverseRecOn with
  | nil => simp [hn]
  | append_singleton w d ih =>
    have h : w.count 1 ≤ n := by rw [List.count_append] at hw; omega
    fin_cases d
    · simp only [Fin.zero_eta,hs,if_true,add_mul,sum_add_distrib,ih h]
      simp [show w.count 1 < n+1 by omega]
    · simpa [hs] using ih h

lemma weight_ext (w : List (Fin 2)) (p q : ℕ → ℤ)
    (h : ∀ k ≤ w.count 1, p k = q k) : W w p = W w q := by
  rw [weight_profile W hn hs w _ le_rfl p,weight_profile W hn hs w _ le_rfl q]
  exact sum_congr rfl fun i hi => by rw [h i (by simp at hi; omega)]

lemma weight_payments (P : ((ℕ → ℤ) → ℤ) → Prop)
    (pz : P fun _ => 0)
    (pa : ∀ {F G}, P F → P G → P (fun p => F p + G p))
    (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ k, P (fun p => U p k))
    (w : List (Fin 2)) : P (fun p => W w (U p)) := by
  induction w using List.reverseRecOn with
  | nil => simpa only [hn] using pz
  | append_singleton w d ih =>
    by_cases h : d = 0
    · simp only [hs,h,if_true]
      exact pa ih (hu (w.count 1))
    · simpa only [hs,h,if_false,add_zero] using ih

end

lemma places_append (w : List (Fin 2)) (x y : Fin 2) :
    (range (w++[x]).length).filter (fun i => (w++[x])[i]? = some y) =
      let s := (range w.length).filter (fun i => w[i]? = some y)
      if x = y then insert w.length s else s := by
  dsimp only
  ext i
  by_cases h : i < w.length
  · have hn : i ≠ w.length := by omega
    split <;> simp [h,hn,h.le]
  · have hx : w.length ≤ i := by omega
    by_cases e : i = w.length
    · subst i
      split <;> simp_all
    · have h' : ¬ i < (w ++ [x]).length := by simp; omega
      split <;> simp only [mem_filter,mem_range,h',h,mem_insert,e] <;> simp

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma realize_marks (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B)
    (ht : ∀ i, R i + B i = i) (w : List (Fin 2)) :
    let O := (range w.length).filter fun i => w[i]? = some 1
    let Z := (range w.length).filter fun i => w[i]? = some 0
    ∃ A : Finset ℕ, A ⊆ O ∧ A.card = R (w.count 1) ∧ (O \ A).card = B (w.count 1) ∧
      ∀ p : ℕ → ℤ, W w (fun k => max (p (R k)) (-p (B k))) =
        ∑ i ∈ Z, max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card) := by
  induction w using List.reverseRecOn with
  | nil =>
    have := ht 0
    exact ⟨∅,by simp,by simp; omega,by simp; omega,by intro p; simp [hn]⟩
  | append_singleton w d ih =>
    let O := (range w.length).filter fun i => w[i]? = some 1
    let Z := (range w.length).filter fun i => w[i]? = some 0
    obtain ⟨A,ha,hx,hy,hp⟩ := ih
    have mem {s : Finset ℕ} (h : s ⊆ O) {i : ℕ} (hi : i ∈ s) : i < w.length :=
      mem_range.mp (mem_filter.mp (h hi)).1
    have no : w.length ∉ A := fun e => (lt_irrefl _) (mem ha e)
    have ng : w.length ∉ O \ A := fun e => (lt_irrefl _) (mem sdiff_subset e)
    have ins {i : ℕ} (hi : i ∈ Z) (s : Finset ℕ) :
        ((insert w.length s).filter (· < i)).card = (s.filter (· < i)).card := by
      have hh := mem_range.mp (mem_filter.mp hi).1
      simp [Finset.filter_insert,not_lt_of_ge hh.le]
    have h₁ : R (w.count 1) ≤ R (w.count 1+1) := hr (Nat.le_succ _)
    have h₂ : B (w.count 1) ≤ B (w.count 1+1) := hb (Nat.le_succ _)
    have h₃ := ht (w.count 1+1)
    have h₄ := ht (w.count 1)
    fin_cases d
    · have zero : w.length ∉ Z := by simp [Z]
      simp only [Fin.zero_eta,places_append,if_true,if_neg (show (0:Fin 2) ≠ 1 by decide),
        List.count_append,show ([0] : List (Fin 2)).count 1 = 0 by decide,add_zero]
      refine ⟨A,ha,by simpa using hx,by simpa using hy,?_⟩
      intro p
      rw [hs,hp,sum_insert zero]
      rw [filter_true_of_mem (fun _ hi => mem ha hi),
        filter_true_of_mem (fun _ hi => mem sdiff_subset hi),hx,hy]
      simp [Z,add_comm]
    · simp only [show (⟨1,by decide⟩ : Fin 2) = 1 from rfl,places_append,if_true,if_neg (show (1:Fin 2) ≠ 0 by decide),
        List.count_append,show ([1] : List (Fin 2)).count 1 = 1 by decide]
      by_cases up : R (w.count 1+1) = R (w.count 1)+1
      · refine ⟨insert w.length A,insert_subset_insert _ ha,?_,?_,?_⟩
        · rw [card_insert_of_notMem no,hx,up]
        · rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem ng,hy]
          omega
        · intro p
          rw [hs,hp,insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem ng]
          simp only [if_neg (show (1:Fin 2) ≠ 0 by decide),add_zero]
          exact sum_congr rfl fun i hi => by rw [ins hi]
      · refine ⟨A,ha.trans (subset_insert _ _),?_,?_,?_⟩
        · rw [hx]; omega
        · rw [insert_sdiff_of_notMem _ no,card_insert_of_notMem ng,hy]
          omega
        · intro p
          rw [hs,hp,insert_sdiff_of_notMem _ no]
          simp only [if_neg (show (1:Fin 2) ≠ 0 by decide),add_zero]
          exact sum_congr rfl fun i hi => by rw [ins hi]
end

/-!
# Passing from generic real profiles to arbitrary integer profiles

Give gap k the additional weight 2^k after scaling by 2^(n+1).
This breaks every tie. A negative integer price test cannot be hidden
by the perturbation, since its total is less than the scale.
-/

lemma powers_lt (n : ℕ) {s : Finset ℕ} (h : s ⊆ range n) :
    ∑ i ∈ s, (2:ℤ)^i < 2^n := by
  have e : (∑ i ∈ range n, (2:ℤ)^i) + 1 = 2^n := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      omega
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (f:=fun i => (2:ℤ)^i) h (by intros; positivity))
  omega

lemma powers_unique (n : ℕ) (s t : Finset ℕ) (hs : s ⊆ range n) (ht : t ⊆ range n)
    (h : ∑ i ∈ s, (2:ℤ)^i = ∑ i ∈ t, (2:ℤ)^i) : s = t := by
  induction n generalizing s t with
  | zero => simp at hs ht; rw [hs,ht]
  | succ n ih =>
    have cut {u : Finset ℕ} (hu : u ⊆ range (n+1)) : u.erase n ⊆ range n := by
      intro i hi
      have ⟨hne,hm⟩ := mem_erase.mp hi
      have hlt := mem_range.mp (hu hm)
      exact mem_range.mpr (by omega)
    have a := cut hs
    have b := cut ht
    have h₁ := powers_lt n a
    have h₂ := powers_lt n b
    have e₁ : 0 ≤ ∑ i ∈ s.erase n, (2:ℤ)^i := by positivity
    have e₂ : 0 ≤ ∑ i ∈ t.erase n, (2:ℤ)^i := by positivity
    by_cases sn : n ∈ s
    · have he := add_sum_erase s (fun i => (2:ℤ)^i) sn
      by_cases tn : n ∈ t
      · have hf := add_sum_erase t (fun i => (2:ℤ)^i) tn
        have eq := ih _ _ a b (by omega)
        exact (insert_erase sn).symm.trans ((congrArg (insert n) eq).trans (insert_erase tn))
      · rw [erase_eq_of_notMem tn] at h₂
        omega
    · rw [erase_eq_of_notMem sn] at a h₁
      by_cases tn : n ∈ t
      · have hf := add_sum_erase t (fun i => (2:ℤ)^i) tn
        omega
      · rw [erase_eq_of_notMem tn] at b
        exact ih _ _ a b h

lemma adjust_weights (n : ℕ) (g : ℕ → ℤ) (hg : ∀ i, 0 ≤ g i) :
    ∃ v : ℕ → ℝ, (∀ i ≤ n, 0 < v i) ∧
      (∀ s t : Finset ℕ, s ⊆ range (n+1) → t ⊆ range (n+1) →
        ∑ i ∈ s, v i = ∑ i ∈ t, v i → s = t) ∧
      ∀ p : ℕ → ℤ, (∀ i, p i ≤ 1) →
        0 ≤ ∑ i ∈ range (n+1), v i * (p i : ℝ) →
        0 ≤ ∑ i ∈ range (n+1), g i * p i := by
  let d := (2:ℤ)^(n+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun i => ((d*g i + 2^i : ℤ) : ℝ),?_,?_,?_⟩
  · intro i _
    have := hg i
    positivity
  · intro s t hs ht h
    replace h : (∑ i ∈ s, (d*g i + 2^i)) = ∑ i ∈ t, (d*g i + 2^i) := by
      apply Int.cast_injective (α:=ℝ)
      simpa only [Int.cast_sum] using h
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
    have ea : (∑ i ∈ s, (2:ℤ)^i) < d := powers_lt (n+1) hs
    have eb : (∑ i ∈ t, (2:ℤ)^i) < d := powers_lt (n+1) ht
    have e1 : 0 ≤ ∑ i ∈ s, (2:ℤ)^i := by positivity
    have e2 : 0 ≤ ∑ i ∈ t, (2:ℤ)^i := by positivity
    have he (a b : ℤ) (lt : a < b) : d*a + d ≤ d*b :=
      by simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) hd.le
    rcases lt_trichotomy (∑ i ∈ s, g i) (∑ i ∈ t, g i) with h₁|h₁|h₁
    · have := he _ _ h₁
      omega
    · rw [h₁] at h
      exact powers_unique (n+1) s t hs ht (by omega)
    · have := he _ _ h₁
      omega
  · intro p hp h
    replace h : 0 ≤ ∑ i ∈ range (n+1), (d*g i + 2^i)*p i := by
      have hh : (0:ℝ) ≤ ((∑ i ∈ range (n+1), (d*g i + 2^i)*p i : ℤ) : ℝ) := by
        simpa only [Int.cast_sum,Int.cast_mul,Int.cast_add] using h
      exact_mod_cast hh
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at h
    have b : ∑ i ∈ range (n+1), (2:ℤ)^i * p i < d := by
      apply lt_of_le_of_lt _ (powers_lt _ (Subset.rfl : range (n+1) ⊆ _))
      exact sum_le_sum (fun i _ => mul_le_of_le_one_right (by positivity) (hp i))
    by_contra! hneg
    have a : d * (∑ i ∈ range (n+1), g i * p i) ≤ d * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hd.le
    omega

lemma cut_gap (w : List (Fin 2)) (i : ℕ) (hi : i ≤ w.count 1) :
    ∃ (a : List (Fin 2)) (s : ℕ) (b : List (Fin 2)),
      w = a ++ List.replicate s 0 ++ b ∧ a.count 1 = i ∧
      (a = [] ∨ ∃ l, a = l ++ [1]) ∧ (b = [] ∨ ∃ r, b = 1::r) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],0,[],rfl,by simp_all,Or.inl rfl,Or.inl rfl⟩
  | append_singleton w d ih =>
    by_cases h : i ≤ w.count 1
    · obtain ⟨a,s,b,e,ha,hl,hr⟩ := ih h
      rw [e]
      rcases hr with rfl|⟨r,rfl⟩
      · fin_cases d
        · exact ⟨a,s+1,[],by simp [List.replicate_succ',List.append_assoc],ha,hl,Or.inl rfl⟩
        · exact ⟨a,s,[1],by simp,ha,hl,Or.inr ⟨[],rfl⟩⟩
      · exact ⟨a,s,1::(r++[d]),by simp,ha,hl,Or.inr ⟨_,rfl⟩⟩
    · fin_cases d
      · simp at hi
        omega
      · exact ⟨w++[1],0,[],by simp,by simp at hi ⊢; omega,Or.inr ⟨_,rfl⟩,Or.inl rfl⟩

lemma two_gaps (w : List (Fin 2)) (i j : ℕ) (hi : i < j) (hj : j ≤ w.count 1) :
    ∃ (a b c : List (Fin 2)) (s t : ℕ),
      w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c ∧
      a.count 1 = i ∧ b.count 1 = j-i ∧ c.count 1 = w.count 1-j ∧
      (a = [] ∨ ∃ l, a = l ++ [1]) ∧ (∃ r, b = 1::r) ∧
      (∃ l, b = l ++ [1]) ∧ (c = [] ∨ ∃ r, c = 1::r) := by
  obtain ⟨a,s,v,e,ha,hl,hv⟩ := cut_gap w i (by omega)
  have size : w.count 1 = i + v.count 1 := by rw [e]; simp [ha,List.count_replicate]
  obtain ⟨b,t,c,f,hb,hb',hc⟩ := cut_gap v (j-i) (by omega)
  have size' : v.count 1 = b.count 1 + c.count 1 := by rw [f]; simp [List.count_replicate]
  have ne : b ≠ [] := by rintro rfl; simp at hb; omega
  refine ⟨a,b,c,s,t,by rw [e,f]; simp [List.append_assoc],ha,hb,by omega,hl,?_,
    hb'.resolve_left ne,hc⟩
  rcases hv with rfl|⟨r,rfl⟩
  · simp at size'
    omega
  cases b with
  | nil => contradiction
  | cons d b =>
    simp at f
    exact ⟨b,by rw [f.1]⟩

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma weight_last (a : List (Fin 2)) (ha : a = [] ∨ ∃ l, a = l ++ [1])
    (p q : ℕ → ℤ) (h : ∀ i < a.count 1, p i = q i) : W a p = W a q := by
  rcases ha with rfl|⟨l,rfl⟩
  · simp [hn]
  simp only [hs,if_neg (show (1:Fin 2) ≠ 0 by decide),add_zero]
  apply weight_ext W hn hs
  intro i hi
  exact h i (by simp; omega)

lemma weight_first (c : List (Fin 2)) (hc : c = [] ∨ ∃ r, c = 1::r)
    (p q : ℕ → ℤ) (h : ∀ i, 0 < i → i ≤ c.count 1 → p i = q i) :
    W c p = W c q := by
  rcases hc with rfl|⟨r,rfl⟩
  · simp [hn]
  have h₁ (p) : W ([1] ++ r) p = W r (fun i => p (1+i)) := by
    rw [weight_append W hn hs,show W [1] p = 0 by simpa [hn] using hs [] 1 p]
    simp
  change W ([1] ++ r) p = W ([1] ++ r) q
  rw [h₁,h₁]
  exact weight_ext W hn hs r _ _ (fun i hi => h _ (by omega) (by simp; omega))

lemma weight_inner (b : List (Fin 2)) (hb : ∃ r, b = 1::r) (hb' : ∃ l, b = l ++ [1])
    (p q : ℕ → ℤ) (h : ∀ i, 0 < i → i < b.count 1 → p i = q i) : W b p = W b q := by
  let r := fun i => if i = 0 then p i else q i
  calc W b p = W b r := weight_last W hn hs b (Or.inr hb') _ _ (by
        intro i hi
        unfold r
        split
        · rfl
        · exact h i (by omega) hi)
       _ = W b q := weight_first W hn hs b (Or.inr hb) _ _ (by
        intro i hi _
        simp [r,hi.ne'])

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma integral_profile (h : H1) (w : List (Fin 2)) (n : ℕ)
    (e : w.count 1 = n) (he : Even n) :
    ∃ (i j : ℕ) (o : Fin 3) (R B : ℕ → ℕ),
      i ≤ j ∧ j ≤ n ∧ Monotone R ∧ Monotone B ∧
      (∀ k, R k + B k = k) ∧ R n = B n ∧
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        let u := fun k => max (p (R k)) (-p (B k))
        let v := fun k =>
          if o = 0 then
            if k < i then u (n-i+k)
            else if j < k then u (k-j)
            else if i = j then max (max (u 0) (u n)) (u (n-i))
            else if k = i then max (u n) (u (n-j))
            else if k = j then max (u 0) (u (n-i))
            else u (n-j+(k-i))
          else if o = 1 then
            if k < i then u (j-i+k)
            else if j < k then u k
            else if k = i then max (u 0) (u j)
            else if k = j then max (u (j-i)) (u j)
            else u (k-i)
          else
            if k < i then u k
            else if j < k then u (i+(k-j))
            else if k = j then max (u n) (u i)
            else if k = i then max (u i) (u (i+(n-j)))
            else u (i+(n-j)+(k-i))
        0 ≤ W w v := by
  let g := fun i => W w (fun k => if i = k then 1 else 0)
  have hg (i) : 0 ≤ g i :=
    OMA.R_shuffle_square_two_cuts_R2.weights_nonneg W hn hs w _ (by intro k; split <;> decide)
  obtain ⟨z,hz,hg₀,hback⟩ := adjust_weights n g hg
  obtain ⟨i,j,o,R,B,hij,hj,hr,hb,ht,heq,hprice⟩ := h n he z hz hg₀
  refine ⟨i,j,o,R,B,hij,hj,hr,hb,ht,heq,?_⟩
  intro p hp u v
  have hbnd (k) : u k ≤ 1 := by
    have := hp (R k)
    have := hp (B k)
    unfold u
    omega
  rw [weight_profile W hn hs w n e.le]
  apply hback v _ (hprice p hp)
  intro k
  unfold v
  split_ifs <;> simp [hbnd]

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma weight_three (a b c : List (Fin 2)) (p : ℕ → ℤ) :
    W (a ++ b ++ c) p =
      W a p + W b (fun k => p (a.count 1+k)) +
      W c (fun k => p (a.count 1+b.count 1+k)) := by
  rw [weight_append W hn hs,weight_append W hn hs,List.count_append]

lemma weight_insert (a b : List (Fin 2)) (s : ℕ) (p : ℕ → ℤ) :
    W (a ++ List.replicate s 0 ++ b) p =
      W (a++b) p + (s:ℤ)*p (a.count 1) := by
  rw [weight_three W hn hs,weight_append W hn hs,weight_repl W hn hs]
  simp [List.count_replicate]
  ring

lemma weight_sites (x y z : List (Fin 2)) (s t : ℕ) (p : ℕ → ℤ) :
    W (x ++ List.replicate s 0 ++ y ++ List.replicate t 0 ++ z) p =
      W (x++y++z) p + (s:ℤ)*p (x.count 1) + (t:ℤ)*p ((x++y).count 1) := by
  rw [weight_insert W hn hs]
  simp only [List.append_assoc]
  rw [← List.append_assoc x (List.replicate s 0) (y ++ z), weight_insert W hn hs]
  simp [List.count_replicate]

lemma weight_ends (x : List (Fin 2)) (s t : ℕ) (p : ℕ → ℤ) :
    W (List.replicate s 0 ++ x ++ List.replicate t 0) p =
      W x p + (s:ℤ)*p 0 + (t:ℤ)*p (x.count 1) := by
  rw [weight_three W hn hs,weight_repl W hn hs,weight_repl W hn hs]
  simp [List.count_replicate,add_comm]

end

lemma order_three (a b c v : List (Fin 2))
    (h : v = c++b++a ∨ v = b++a++c ∨ v = a++c++b) :
    ∃ σ : Equiv.Perm (Fin 3), (List.ofFn fun i => ![a,b,c] (σ i)).flatten = v := by
  rcases h with rfl|rfl|rfl
  · refine ⟨Equiv.swap 0 2,?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change [c,b,a].flatten = _
    simp
  · refine ⟨Equiv.swap 0 1,?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change [b,a,c].flatten = _
    simp
  · refine ⟨Equiv.swap 1 2,?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change [a,c,b].flatten = _
    simp

lemma count_rotation (a b c v : List (Fin 2))
    (h : v = c++b++a ∨ v = b++a++c ∨ v = a++c++b) :
    v.count 1 = (a++b++c).count 1 := by
  rcases h with rfl|rfl|rfl <;> simp only [List.count_append] <;> omega

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (D : List (Fin 2) → Prop)
  (ddef : ∀ w, D w ↔
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)))
variable (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B) (ht : ∀ i, R i + B i = i)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))

include ddef hr hb ht hu in
lemma accept_order (w a b c v : List (Fin 2))
    (hw : w = a ++ b ++ c) (h : v = c++b++a ∨ v = b++a++c ∨ v = a++c++b)
    (he : R (w.count 1) = B (w.count 1))
    (hp : ∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → 0 ≤ W v (U p)) :
    D w := by
  obtain ⟨σ,eq⟩ := order_three a b c v h
  have hc : v.count 1 = w.count 1 := (count_rotation a b c v h).trans (by rw [hw])
  obtain ⟨A,ha,hx,hy,hprice⟩ := realize_marks W hn hs R B hr hb ht v
  rw [ddef]
  refine ⟨a,b,c,hw,σ,?_⟩
  rw [eq]
  refine ⟨A,ha,by rw [hx,hy,hc,he],?_⟩
  intro p h₁
  rw [← hprice p]
  simpa only [show U p = fun k => max (p (R k)) (-p (B k)) from funext (hu p)] using hp p h₁

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (R B : ℕ → ℕ)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))
include hu

lemma word_round (w : List (Fin 2)) :
    (∀ i j (r : ℕ), (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W w (U p) + (r:ℤ)*max (U p i) (U p j)) →
      ∃ s t : ℕ, let F := fun p => W w (U p) + (s:ℤ)*U p i + (t:ℤ)*U p j
        (r = s+t ∧ (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ F p)) ∨
        (r = s+t+1 ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ F p + max (U p i) (U p j)) ∧
          (∃ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) ∧ F p = 0 ∧ U p i = -1 ∧ U p j = 1) ∧
          (∃ q : ℕ → ℤ, (∀ k, -1 ≤ q k ∧ q k ≤ 1) ∧ F q = 0 ∧ U q i = 1 ∧ U q j = -1))) ∧
    (∀ i l j a b (r d : ℕ), R i = B i →
      (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        0 ≤ W w (U p) + (d:ℤ)*max (U p a) (U p b) +
          (r:ℤ)*max (max (U p i) (U p l)) (U p j)) →
      ∃ s t : ℕ, r = s+t ∧ ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        0 ≤ W w (U p) + (d:ℤ)*max (U p a) (U p b) +
          (s:ℤ)*max (U p i) (U p l) + (t:ℤ)*U p j) := by
  obtain ⟨f,hm,ho,hf,ht⟩ := price_levels
  let M := fun X : (ℕ → ℤ) → ℤ =>
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q)
  let P := fun T : (ℕ → ℤ) → ℤ => ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q
  have mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q) := fun _ => Iff.rfl
  have pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q := fun _ => Iff.rfl
  have hm₁ (i) : M (fun p => U p i) := by
    simp only [hu]
    exact point_menu f hm ho M mdef _ _
  have pay : P (fun p => W w (U p)) := weight_payments W hn hs P (payment_zero f P pdef)
    (fun hx hy => payment_add f P pdef hx hy) U
    (fun i => menu_payment f ht M P mdef pdef (hm₁ i)) w
  constructor
  · intro i j r h
    exact round_supply f hm hf ht M P mdef pdef pay (hm₁ i) (hm₁ j) r h
  · intro i l j a b r d eq h
    have pay' := payment_add f P pdef pay (payment_mul f P pdef d
      (menu_payment f ht M P mdef pdef (max_menu f hm M mdef (hm₁ a) (hm₁ b))))
    refine safe_supply f hm hf ht M P mdef pdef pay'
      (max_menu f hm M mdef (hm₁ i) (hm₁ l)) (hm₁ j) ?_ r h
    intro p
    rw [hu,eq]
    omega

lemma word_safe (w : List (Fin 2)) (i j a b : ℕ) (r d : ℕ) (eq : R i = B i)
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W w (U p) + (d:ℤ)*max (U p a) (U p b) + (r:ℤ)*max (U p i) (U p j)) :
    ∃ s t : ℕ, r = s+t ∧ ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W w (U p) + (d:ℤ)*max (U p a) (U p b) + (s:ℤ)*U p i + (t:ℤ)*U p j := by
  simpa only [max_self] using (word_round W hn hs R B U hu w).2 i i j a b r d eq
    (by simpa only [max_self] using h)
end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (D : List (Fin 2) → Prop)
  (ddef : ∀ w, D w ↔
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)))
variable (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B) (ht : ∀ i, R i + B i = i)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))

include ddef hr hb ht hu

lemma interior_finish (h₂ : H2) (w x y z : List (Fin 2)) (r : ℕ)
    (hw : w = y ++ x ++ List.replicate r 0 ++ z ∨
      w = x ++ List.replicate r 0 ++ z ++ y)
    (he : R (w.count 1) = B (w.count 1)) (h₀ : Even (w.count 0))
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W (x++y++z) (U p) + (r:ℤ)*max (U p (x.count 1)) (U p ((x++y).count 1))) :
    D w := by
  obtain ⟨s,t,offer⟩ := (word_round W hn hs R B U hu (x++y++z)).1 _ _ r h
  let a := x ++ List.replicate s 0
  let c := List.replicate t 0 ++ z
  have ha : a.count 1 = x.count 1 := by simp [a,List.count_replicate]
  have hb' : (a++y).count 1 = (x++y).count 1 := by simp [ha]
  have eq (p) : W (a++y++c) (U p) = W (x++y++z) (U p) +
      (s:ℤ)*U p (x.count 1) + (t:ℤ)*U p ((x++y).count 1) := by
    simpa only [a,c,List.append_assoc] using weight_sites W hn hs x y z s t (U p)
  rcases offer with ⟨e,good⟩|⟨e,test,pair₁,pair₂⟩
  · have step (p : ℕ → ℤ) (hp : ∀ k, -1 ≤ p k ∧ p k ≤ 1) :
        0 ≤ W (a++y++c) (U p) := by rw [eq]; exact good p hp
    rcases hw with hw|hw
    · exact accept_order W hn hs D ddef R B hr hb ht U hu w y a c _ (by
        rw [hw,e,List.replicate_add]
        simp only [a,c,List.append_assoc]) (Or.inr (Or.inl rfl)) he step
    · exact accept_order W hn hs D ddef R B hr hb ht U hu w a c y _ (by
        rw [hw,e,List.replicate_add]
        simp only [a,c,List.append_assoc]) (Or.inr (Or.inr rfl)) he step
  · have hspl : List.replicate r (0:Fin 2) =
        List.replicate s 0 ++ [0] ++ List.replicate t 0 := by
      rw [e, Nat.add_right_comm s t 1, List.replicate_add,List.replicate_succ']
    have ew : w = y ++ a ++ [0] ++ c ∨ w = a ++ [0] ++ c ++ y := by
      simpa only [hspl,a,c,List.append_assoc] using hw
    have e₁ : (a++y++c).count 1 = w.count 1 := by
      rcases ew with e'|e' <;> rw [e'] <;> simp <;> omega
    have e₀ : w.count 0 = (a++y++c).count 0 + 1 := by
      rcases ew with e'|e' <;> rw [e'] <;> simp <;> omega
    have odd : Odd ((a++y++c).count 0) := by
      rw [e₀] at h₀
      obtain ⟨k,hk⟩ := h₀
      exact ⟨k-1,by omega⟩
    rw [ddef]
    refine h₂ W hn hs a y c R B hr hb ht (by rw [e₁,he]) odd ?_ ?_ ?_ w ew
    · intro p hp
      have u : (fun k => max (p (R k)) (-p (B k))) = U p := (funext (hu p)).symm
      dsimp only
      rw [u,ha,hb',eq,← hu,← hu]
      exact test p hp
    · obtain ⟨p,hp,ef,el,er⟩ := pair₁
      refine ⟨p,hp,?_,?_,?_⟩
      · dsimp only
        rw [← funext (hu p),eq]; exact ef
      · dsimp only
        rw [ha,←hu]; exact el
      · dsimp only
        rw [hb',←hu]; exact er
    · obtain ⟨p,hp,ef,el,er⟩ := pair₂
      refine ⟨p,hp,?_,?_,?_⟩
      · dsimp only
        rw [← funext (hu p),eq]; exact ef
      · dsimp only
        rw [ha,←hu]; exact el
      · dsimp only
        rw [hb',←hu]; exact er

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (D : List (Fin 2) → Prop)
  (ddef : ∀ w, D w ↔
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)))
variable (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B) (ht : ∀ i, R i + B i = i)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))

include ddef hr hb ht hu

lemma settle_front (h₂ : H2) (w a b c : List (Fin 2)) (s t : ℕ)
    (hw : w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c)
    (he : R (w.count 1) = B (w.count 1)) (h₀ : Even (w.count 0))
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W (b++a++c) (U p) +
        (t:ℤ)*max (U p (b.count 1)) (U p ((b++a).count 1)) +
        (s:ℤ)*max (U p 0) (U p ((b++a).count 1))) :
    D w := by
  have z₀ : R 0 = B 0 := by have := ht 0; omega
  obtain ⟨i,j,e,hpay⟩ := word_safe W hn hs R B U hu (b++a++c) 0 _ _ _ s t z₀ h
  let x := List.replicate i (0:Fin 2) ++ b
  let y := a ++ List.replicate j (0:Fin 2)
  have ex : x.count 1 = b.count 1 := by simp [x,List.count_replicate]
  have ey : (x++y).count 1 = (b++a).count 1 := by simp [ex,y,List.count_replicate]
  refine interior_finish W hn hs D ddef R B hr hb ht U hu h₂ w x y c t (Or.inl ?_) he h₀ ?_
  · rw [hw,e,Nat.add_comm i j,List.replicate_add]
    simp only [x,y,List.append_assoc]
  · intro p hp
    have e₁ : W (x++y++c) (U p) = W (b++a++c) (U p) +
        (j:ℤ)*U p ((b++a).count 1) + (i:ℤ)*U p 0 := by
      have m := weight_ends W hn hs ((b++a) ++ List.replicate j 0 ++ c) i 0 (U p)
      rw [weight_insert W hn hs] at m
      simpa only [x,y,List.append_assoc,List.replicate_zero,List.append_nil,
        Nat.cast_zero,zero_mul,add_zero] using m
    rw [ex,ey,e₁]
    have := hpay p hp
    omega

lemma settle_back (h₂ : H2) (w a b c : List (Fin 2)) (s t : ℕ)
    (hw : w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c)
    (he : R (w.count 1) = B (w.count 1)) (h₀ : Even (w.count 0))
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W (a++c++b) (U p) +
        (s:ℤ)*max (U p (a.count 1)) (U p ((a++c).count 1)) +
        (t:ℤ)*max (U p (w.count 1)) (U p (a.count 1))) :
    D w := by
  obtain ⟨i,j,e,hpay⟩ := word_safe W hn hs R B U hu (a++c++b) _ _ _ _ t s he h
  let y := List.replicate j (0:Fin 2) ++ c
  let z := b ++ List.replicate i (0:Fin 2)
  have ey : (a++y).count 1 = (a++c).count 1 := by simp [y,List.count_replicate]
  refine interior_finish W hn hs D ddef R B hr hb ht U hu h₂ w a y z s (Or.inr ?_) he h₀ ?_
  · rw [hw,e,List.replicate_add]
    simp only [y,z,List.append_assoc]
  · intro p hp
    have e₁ : W (a++y++z) (U p) = W (a++c++b) (U p) +
        (j:ℤ)*U p (a.count 1) + (i:ℤ)*U p (w.count 1) := by
      have m := weight_ends W hn hs (a ++ List.replicate j 0 ++ (c++b)) 0 i (U p)
      have cnt : (a ++ List.replicate j (0:Fin 2) ++ (c++b)).count 1 = w.count 1 := by
        rw [hw]
        simp [List.count_replicate]
        omega
      rw [weight_insert W hn hs,cnt] at m
      simpa only [y,z,List.append_assoc,List.replicate_zero,List.nil_append,
        Nat.cast_zero,zero_mul,add_zero] using m
    rw [ey,e₁]
    have := hpay p hp
    omega

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (D : List (Fin 2) → Prop)
  (ddef : ∀ w, D w ↔
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)))
variable (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B) (ht : ∀ i, R i + B i = i)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))

include ddef hr hb ht hu

lemma settle_outer (w a b c : List (Fin 2)) (s t : ℕ)
    (hw : w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c)
    (he : R (w.count 1) = B (w.count 1))
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W (c++b++a) (U p) +
        (s:ℤ)*max (U p (w.count 1)) (U p (c.count 1)) +
        (t:ℤ)*max (U p 0) (U p ((c++b).count 1))) :
    D w := by
  have z₀ : R 0 = B 0 := by have := ht 0; omega
  obtain ⟨i,j,e,hpay⟩ := word_safe W hn hs R B U hu (c++b++a) 0 _ _ _ t s z₀ h
  let x := List.replicate i (0:Fin 2) ++ c
  let y := b ++ List.replicate j (0:Fin 2)
  have ex : x.count 1 = c.count 1 := by simp [x,List.count_replicate]
  have e₁ (p) : W (x++y++a) (U p) = W (c++b++a) (U p) +
      (j:ℤ)*U p ((c++b).count 1) + (i:ℤ)*U p 0 := by
    have m := weight_ends W hn hs ((c++b) ++ List.replicate j 0 ++ a) i 0 (U p)
    rw [weight_insert W hn hs] at m
    simpa only [x,y,List.append_assoc,List.replicate_zero,List.append_nil,
      Nat.cast_zero,zero_mul,add_zero] using m
  obtain ⟨u,v,f,h₂⟩ := word_safe W hn hs R B U hu (x++y++a)
    (w.count 1) (c.count 1) 0 0 s 0 he (by
      intro p hp
      rw [e₁]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      have := hpay p hp
      omega)
  let m := List.replicate v (0:Fin 2) ++ y
  let n := a ++ List.replicate u (0:Fin 2)
  refine accept_order W hn hs D ddef R B hr hb ht U hu w n m x
    (x++m++n) ?_ (Or.inl rfl) he ?_
  · rw [hw,e,f,Nat.add_comm i j,List.replicate_add,List.replicate_add]
    simp only [m,n,x,y,List.append_assoc]
  · intro p hp
    have cnt : (x ++ List.replicate v (0:Fin 2) ++ (y++a)).count 1 = w.count 1 := by
      rw [hw]
      simp [x,y,List.count_replicate]
      omega
    have h₃ := weight_ends W hn hs (x ++ List.replicate v 0 ++ (y++a)) 0 u (U p)
    rw [weight_insert W hn hs,cnt,ex] at h₃
    have h₄ : W (x++m++n) (U p) =
        W (x++y++a) (U p) + (v:ℤ)*U p (c.count 1) + (u:ℤ)*U p (w.count 1) := by
      simpa only [m,n,List.append_assoc,List.replicate_zero,List.nil_append,
        Nat.cast_zero,zero_mul,add_zero] using h₃
    rw [h₄]
    have h₅ := h₂ p hp
    simp only [Nat.cast_zero,zero_mul,add_zero] at h₅
    omega

lemma settle_single (w a c : List (Fin 2)) (s : ℕ)
    (hw : w = a ++ List.replicate s 0 ++ c)
    (he : R (w.count 1) = B (w.count 1))
    (h : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ W (c++a) (U p) + (s:ℤ)*max (max (U p 0) (U p (w.count 1))) (U p (c.count 1))) :
    D w := by
  have z₀ : R 0 = B 0 := by have := ht 0; omega
  obtain ⟨l,m,e,hpay⟩ := (word_round W hn hs R B U hu (c++a)).2
    0 (w.count 1) (c.count 1) 0 0 s 0 z₀ (by simpa using h)
  let v := c ++ List.replicate m (0:Fin 2) ++ a
  obtain ⟨i,j,f,h₂⟩ := word_safe W hn hs R B U hu v 0 (w.count 1) 0 0 l 0 z₀ (by
    intro p hp
    unfold v
    rw [weight_insert W hn hs]
    have h₃ := hpay p hp
    simp only [Nat.cast_zero,zero_mul,add_zero] at h₃ ⊢
    omega)
  let x := List.replicate i (0:Fin 2) ++ c
  let y := List.replicate m (0:Fin 2)
  let z := a ++ List.replicate j (0:Fin 2)
  refine accept_order W hn hs D ddef R B hr hb ht U hu w z y x (x++y++z) ?_ (Or.inl rfl) he ?_
  · rw [hw,e,f,show i+j+m = j+m+i by omega,List.replicate_add,List.replicate_add]
    simp only [x,y,z,List.append_assoc]
  · intro p hp
    have cnt : v.count 1 = w.count 1 := by
      rw [hw]
      simp [v,List.count_replicate,add_comm]
    have h₃ := h₂ p hp
    have h₄ := weight_ends W hn hs v i j (U p)
    rw [cnt] at h₄
    have h₅ : 0 ≤ W (List.replicate i 0 ++ v ++ List.replicate j 0) (U p) := by
      rw [h₄]
      simpa using h₃
    simpa only [x,y,z,v,List.append_assoc] using h₅

end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

lemma weight_move (w a b c : List (Fin 2)) (s t i j : ℕ)
    (hw : w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c)
    (ha : a.count 1 = i) (hb : b.count 1 = j-i) (hij : i ≤ j)
    (hl : a = [] ∨ ∃ l, a = l ++ [1])
    (hm : b = [] ∨ (∃ r, b = 1::r) ∧ (∃ l, b = l ++ [1]))
    (hr : c = [] ∨ ∃ r, c = 1::r)
    (u v : ℕ → ℤ) (x y z : ℕ)
    (pl : ∀ k < i, v k = u (x+k))
    (pm : ∀ k, 0 < k → k < j-i → v (i+k) = u (y+k))
    (pr : ∀ k, 0 < k → k ≤ c.count 1 → v (j+k) = u (z+k)) :
    W w v = W a (fun k => u (x+k)) + W b (fun k => u (y+k)) +
      W c (fun k => u (z+k)) + (s:ℤ)*v i + (t:ℤ)*v j := by
  have em : W b (fun k => v (i+k)) = W b (fun k => u (y+k)) := by
    rcases hm with rfl|⟨h₁,h₂⟩
    · simp [hn]
    · exact weight_inner W hn hs b h₁ h₂ _ _ (by simpa only [hb] using pm)
  rw [hw,weight_sites W hn hs,weight_three W hn hs,List.count_append,ha,hb,
    Nat.add_sub_of_le hij,weight_last W hn hs a hl v (fun k => u (x+k)) (by simpa only [ha] using pl),
    em,weight_first W hn hs c hr _ _ pr]

end

lemma locate (w : List (Fin 2)) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.count 1) :
    ∃ (a b c : List (Fin 2)) (s t : ℕ),
      w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c ∧
      a.count 1 = i ∧ b.count 1 = j-i ∧ c.count 1 = w.count 1-j ∧
      (a = [] ∨ ∃ l, a = l ++ [1]) ∧ (b = [] ∨ (∃ r, b = 1::r) ∧ (∃ l, b = l ++ [1])) ∧
      (c = [] ∨ ∃ r, c = 1::r) ∧ (i = j → b = [] ∧ t = 0) := by
  rcases hij.eq_or_lt with rfl|lt
  · obtain ⟨a,s,c,hw,ha,hl,hr⟩ := cut_gap w i hj
    have e : w.count 1 = i + c.count 1 := by rw [hw]; simp [ha,List.count_replicate]
    exact ⟨a,[],c,s,0,by simpa using hw,ha,by simp,by omega,hl,Or.inl rfl,hr,by simp⟩
  · obtain ⟨a,b,c,s,t,hw,ha,hb,hc,hl,hm,hm',hr⟩ := two_gaps w i j lt hj
    exact ⟨a,b,c,s,t,hw,ha,hb,hc,hl,Or.inr ⟨hm,hm'⟩,hr,fun h => (lt.ne h).elim⟩

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs

set_option maxHeartbeats 2400000 in
lemma read_profile (w : List (Fin 2)) (i j : ℕ) (o : Fin 3)
    (U : (ℕ → ℤ) → ℕ → ℤ) (hij : i ≤ j) (hj : j ≤ w.count 1)
    (h :
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        let u := U p
        let v := fun k =>
          if o = 0 then
            if k < i then u (w.count 1-i+k)
            else if j < k then u (k-j)
            else if i = j then max (max (u 0) (u (w.count 1))) (u (w.count 1-i))
            else if k = i then max (u (w.count 1)) (u (w.count 1-j))
            else if k = j then max (u 0) (u (w.count 1-i))
            else u (w.count 1-j+(k-i))
          else if o = 1 then
            if k < i then u (j-i+k)
            else if j < k then u k
            else if k = i then max (u 0) (u j)
            else if k = j then max (u (j-i)) (u j)
            else u (k-i)
          else
            if k < i then u k
            else if j < k then u (i+(k-j))
            else if k = j then max (u (w.count 1)) (u i)
            else if k = i then max (u i) (u (i+(w.count 1-j)))
            else u (i+(w.count 1-j)+(k-i))
        0 ≤ W w v) :
    ∃ (a b c : List (Fin 2)) (s t : ℕ),
      w = a ++ List.replicate s 0 ++ b ++ List.replicate t 0 ++ c ∧
      a.count 1 = i ∧ b.count 1 = j-i ∧ c.count 1 = w.count 1-j ∧
      (i = j → b = [] ∧ t = 0) ∧
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        let u := U p
        let n := w.count 1
        let x := if o = 0 then n-i else if o = 1 then j-i else 0
        let y := if o = 0 then n-j else if o = 1 then 0 else i+(n-j)
        let z := if o = 0 then 0 else if o = 1 then j else i
        let l := if o = 0 then
            if i = j then max (max (u 0) (u n)) (u (n-i)) else max (u n) (u (n-j))
          else if o = 1 then max (u 0) (u j)
          else if i = j then max (u n) (u i) else max (u i) (u (i+(n-j)))
        let r := if o = 0 then
            if i = j then max (max (u 0) (u n)) (u (n-i)) else max (u 0) (u (n-i))
          else if o = 1 then
            if i = j then max (u 0) (u j) else max (u (j-i)) (u j)
          else max (u n) (u i)
        0 ≤ W a (fun k => u (x+k)) + W b (fun k => u (y+k)) +
          W c (fun k => u (z+k)) + (s:ℤ)*l + (t:ℤ)*r := by
  obtain ⟨a,b,c,s,t,hw,ha,hb,hc,hl,hm,hr,hd⟩ := locate w i j hij hj
  refine ⟨a,b,c,s,t,hw,ha,hb,hc,hd,?_⟩
  intro p hp u n x y z l r
  let v := fun k =>
        if o = 0 then
          if k < i then u (n-i+k)
          else if j < k then u (k-j)
          else if i = j then max (max (u 0) (u (n))) (u (n-i))
          else if k = i then max (u (n)) (u (n-j))
          else if k = j then max (u 0) (u (n-i))
          else u (n-j+(k-i))
        else if o = 1 then
          if k < i then u (j-i+k)
          else if j < k then u k
          else if k = i then max (u 0) (u j)
          else if k = j then max (u (j-i)) (u j)
          else u (k-i)
        else
          if k < i then u k
          else if j < k then u (i+(k-j))
          else if k = j then max (u (n)) (u i)
          else if k = i then max (u i) (u (i+(n-j)))
          else u (i+(n-j)+(k-i))
  have pl (k) (hk : k < i) : v k = u (x+k) := by
    unfold v x
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have pm (k : ℕ) (hk : 0 < k) (hk' : k < j-i) : v (i+k) = u (y+k) := by
    unfold v y
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have pr (k : ℕ) (hk : 0 < k) (_ : k ≤ c.count 1) : v (j+k) = u (z+k) := by
    unfold v z
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have el : v i = l := by
    unfold v l
    split_ifs <;> first | rfl | omega
  have er : v j = r := by
    unfold v r
    split_ifs <;> first | rfl | omega
  have h₀ : 0 ≤ W w v := h p hp
  rw [weight_move W hn hs w a b c s t i j hw ha hb hij hl hm hr u v x y z pl pm pr,el,er] at h₀
  exact h₀
end

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)

include hn hs
variable (D : List (Fin 2) → Prop)
  (ddef : ∀ w, D w ↔
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)))
variable (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B) (ht : ∀ i, R i + B i = i)
  (U : (ℕ → ℤ) → ℕ → ℤ) (hu : ∀ p k, U p k = max (p (R k)) (-p (B k)))

include ddef hr hb ht hu

lemma apply_order (h₂ : H2) (w : List (Fin 2)) (i j : ℕ) (o : Fin 3)
    (hij : i ≤ j) (hj : j ≤ w.count 1)
    (he : R (w.count 1) = B (w.count 1)) (h₀ : Even (w.count 0))
    (h :
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        let u := U p
        let v := fun k =>
          if o = 0 then
            if k < i then u (w.count 1-i+k)
            else if j < k then u (k-j)
            else if i = j then max (max (u 0) (u (w.count 1))) (u (w.count 1-i))
            else if k = i then max (u (w.count 1)) (u (w.count 1-j))
            else if k = j then max (u 0) (u (w.count 1-i))
            else u (w.count 1-j+(k-i))
          else if o = 1 then
            if k < i then u (j-i+k)
            else if j < k then u k
            else if k = i then max (u 0) (u j)
            else if k = j then max (u (j-i)) (u j)
            else u (k-i)
          else
            if k < i then u k
            else if j < k then u (i+(k-j))
            else if k = j then max (u (w.count 1)) (u i)
            else if k = i then max (u i) (u (i+(w.count 1-j)))
            else u (i+(w.count 1-j)+(k-i))
        0 ≤ W w v) : D w := by
  obtain ⟨a,b,c,s,t,hw,ha,hb',hc,hd,hh⟩ :=
    read_profile W hn hs w i j o U hij hj h
  have e₂ : j-i+i = j := by omega
  have e₃ : w.count 1-j+(j-i) = w.count 1-i := by omega
  have one : (1:Fin 3) ≠ 0 := by decide
  have two : (2:Fin 3) ≠ 0 := by decide
  have three : (2:Fin 3) ≠ 1 := by decide
  rcases show o = 0 ∨ o = 1 ∨ o = 2 by fin_cases o <;> decide with rfl|rfl|rfl
  · by_cases eq : i = j
    · obtain ⟨rfl,rfl⟩ := hd eq
      subst j
      refine settle_single W hn hs D ddef R B hr hb ht U hu w a c s
        (by simpa using hw) he ?_
      intro p hp
      rw [weight_append W hn hs,hc]
      rw [add_comm (W c _)]
      simpa [hn] using hh p hp
    · refine settle_outer W hn hs D ddef R B hr hb ht U hu w a b c s t hw he ?_
      intro p hp
      rw [weight_three W hn hs,List.count_append,hc,hb',e₃]
      have h' := hh p hp
      simp only [if_true,if_neg eq,zero_add] at h'
      rw [show W c (fun k => U p k) = W c (U p) from rfl] at h'
      omega
  · refine settle_front W hn hs D ddef R B hr hb ht U hu h₂ w a b c s t hw he h₀ ?_
    intro p hp
    rw [weight_three W hn hs,List.count_append,ha,hb',e₂]
    have h' := hh p hp
    by_cases eq : i = j
    · have hzero := (hd eq).2
      simp only [if_neg one,if_true,zero_add,hzero,Nat.cast_zero,zero_mul,add_zero] at h' ⊢
      rw [show W b (fun k => U p k) = W b (U p) from rfl] at h'
      omega
    · simp only [if_neg one,if_true,if_neg eq,zero_add] at h'
      rw [show W b (fun k => U p k) = W b (U p) from rfl] at h'
      omega
  · by_cases eq : i = j
    · obtain ⟨rfl,rfl⟩ := hd eq
      subst j
      refine settle_back W hn hs D ddef R B hr hb ht U hu h₂ w a [] c 0 s
        (by simpa using hw) he h₀ ?_
      intro p hp
      rw [weight_three W hn hs,ha]
      simpa [hn] using hh p hp
    · refine settle_back W hn hs D ddef R B hr hb ht U hu h₂ w a b c s t hw he h₀ ?_
      intro p hp
      rw [weight_three W hn hs,List.count_append,ha,hc]
      have h' := hh p hp
      simp only [if_neg two,if_neg three,if_neg eq,zero_add] at h'
      rw [show W a (fun k => U p k) = W a (U p) from rfl] at h'
      omega

end

/-- A cover of generic profiles and repair of a locked zero suffice
for the price test with cuts between whole letters. -/
theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R2.H1 := by
  intro cover repair w he
  let D := fun w : List (Fin 2) =>
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let t := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (range t.length).filter fun i => t[i]? = some 1
        let Z := (range t.length).filter fun i => t[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          (∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ ∑ i ∈ Z,
            max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card))
  obtain ⟨W,hn,hs⟩ := OMA.R_shuffle_square_two_cuts_R2.weights_exist
  obtain ⟨i,j,o,R,B,hij,hj,hr,hb,ht,heq,hprice⟩ :=
    integral_profile W hn hs cover w _ rfl (he 1)
  exact apply_order W hn hs D (fun _ => Iff.rfl) R B hr hb ht
    (fun p k => max (p (R k)) (-p (B k))) (fun _ _ => rfl)
    repair w i j o hij hj heq (he 0) hprice

end OMA.R_shuffle_square_two_cuts_R2_H1_R1
