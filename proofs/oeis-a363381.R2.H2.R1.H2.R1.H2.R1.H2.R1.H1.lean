import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the mixed-coordinate and orbit criterion proposed by @KirAnRumyantsev1.
-- The two signs of the mismatch use the complementary coordinate bounds
-- of @PythonProgrammer77 in #411563. We integrate the signed difference
-- along the rotated displacement, obtaining an anti-invariant correction.
open OMA.S_oeis_a363381 Finset
namespace Quarter
noncomputable section
def Q (x : Cell) : Cell := (-x.2,x.1)
lemma Qadd (x y : Cell) : Q (x+y) = Q x + Q y := by ext <;> simp [Q,add_comm]
lemma Qneg (x : Cell) : Q (-x) = -Q x := rfl
lemma QQ (x : Cell) : Q (Q x) = -x := rfl
lemma Qcancel (x : Cell) : Q (-Q x) = x := by rw [Qneg,QQ,neg_neg]
def rot : Cell ≃ Cell := ⟨Q,fun x => -Q x,fun x => by change -Q (Q x) = x; rw [QQ,neg_neg],Qcancel⟩
def wt (u x : Cell) := (u.1-u.2)*x.1 + (u.1+u.2)*x.2
lemma wtadd (u x y : Cell) : wt u (x+y) = wt u x + wt u y := by
  simp only [wt,Prod.fst_add,Prod.snd_add]; ring
lemma wtpos {u : Cell} (ne : u ≠ 0) : 0 < wt u u ∧ 0 < wt u (Q u) := by
  have h : 0 < u.1^2 + u.2^2 := by
    by_cases h : u.1=0
    · have h' : u.2 ≠ 0 := fun l => ne (Prod.ext h l)
      nlinarith [sq_pos_of_ne_zero h']
    nlinarith [sq_pos_of_ne_zero h]
  simp only [wt,Q]
  constructor <;> linarith

/-- Solve d(x+p) = e(x) + e(x+2p) from the end of each line. -/
def integrate (p : Cell) (d : Cell → ℤ) : ℕ → Cell → ℤ
  | 0, _ => 0
  | n+1, x => d (x+p) - integrate p d n (x+p+p)

lemma stable (p : Cell) (d : Cell → ℤ) (w : Cell → ℤ) (B : ℤ)
    (up : ∀ x, w x < w (x+p)) (cut : ∀ x, B < w x → d x = 0)
    (m n : ℕ) (x) (hm : B ≤ w x + m) (hn : B ≤ w x + n) :
    integrate p d m x = integrate p d n x := by
  have zero (r : ℕ) (z) (h : B ≤ w z) : integrate p d r z = 0 := by
    induction r generalizing z with
    | zero => rfl
    | succ r ih =>
      rw [integrate,cut _ (lt_of_le_of_lt h (up z)),ih _ (by have := up z; have := up (z+p); omega)]
      simp
  induction m generalizing n x with
  | zero => rw [zero _ _ (by omega),zero _ _ (by omega)]
  | succ m ih =>
    cases n with
    | zero => rw [zero _ _ (by omega),zero _ _ (by omega)]
    | succ n =>
      have := up x
      have := up (x+p)
      rw [integrate,integrate,ih n _ (by omega) (by omega)]

lemma solve (u : Cell) (ne : u ≠ 0) (d : Cell → ℤ) (B : ℤ)
    (cut : ∀ x, B < wt u x → d x = 0)
    (cut' : ∀ x, B < wt u (-Q x) → d x = 0)
    (balance : ∀ z, d (z-u) + d (z+u) + d (Q z-u) + d (Q z+u) = 0) :
    ∃ e : Cell → ℤ, (∀ x, e x + e (x+Q u+Q u) = d (x+Q u)) ∧
      (∀ x, e (Q x) = -e x) ∧ (∀ x, B < wt u x → e x = 0) := by
  let p := Q u
  have pos := wtpos ne
  have up (x) : wt u x < wt u (x+p) := by rw [wtadd]; unfold p; omega
  let N := fun x => (B - wt u x).toNat
  let e := fun x => integrate p d (N x) x
  have eq (x) : e x + e (x+p+p) = d (x+p) := by
    unfold e
    rw [stable p d (wt u) B up cut (N x) (N (x+p+p)+N x+1) x (by unfold N; omega)
      (by unfold N; omega)]
    rw [integrate,stable p d (wt u) B up cut _ (N (x+p+p)) (x+p+p)
      (by unfold N; omega) (by unfold N; omega)]; ring
  have zero (x) (h : B < wt u x) : e x = 0 := by
    unfold e N
    rw [show (B-wt u x).toNat = 0 by omega]; rfl
  have aux (m : ℕ) (x) (h : B < wt u (-Q x)) : integrate p d m x = 0 := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      have step (z) : wt u (-Q z) < wt u (-Q (z+p)) := by
        rw [Qadd,neg_add,show Q p = -u from QQ u,neg_neg,wtadd]; omega
      rw [integrate,cut' _ (h.trans (step x)),ih _ ((h.trans (step x)).trans (step _))]
      simp
  refine ⟨e,eq,?_,zero⟩
  suffices inv : ∀ m : ℕ, ∀ x, B < wt u x + m → e (Q x) = -e x by
    exact fun x => inv (N x+1) x (by unfold N; omega)
  intro m
  induction m with
  | zero =>
    intro x h
    have l : B < wt u x := by omega
    rw [zero _ l,neg_zero]
    exact aux _ _ (by rw [QQ,neg_neg]; exact l)
  | succ m ih =>
    intro x hx
    have v := ih (x+u+u) (by simp only [wtadd]; omega)
    have w := ih (x+p+p) (by have := up x; have := up (x+p); omega)
    have t := ih (x+p+p+u+u) (by have := up x; have := up (x+p); rw [wtadd,wtadd]; omega)
    have b := balance (x+p+u)
    rw [add_sub_cancel_right,
      show x+p+u+u = x+u+u+p by abel,
      show Q (x+p+u)-u = Q (x+p+p)+p by
        simp only [Qadd,show Q p = -u from QQ u,show Q u = p from rfl]; abel,
      show Q (x+p+u)+u = Q x+p by
        simp only [Qadd,show Q p = -u from QQ u,show Q u = p from rfl]; abel,
      ← eq,← eq,← eq,← eq] at b
    rw [show Q (x+u+u) = Q x+p+p by rw [Qadd,Qadd]] at v
    rw [show Q (x+p+p+u+u) = Q (x+p+p)+p+p by rw [Qadd,Qadd]] at t
    rw [show x+u+u+p+p = x+p+p+u+u by abel] at b
    linarith only [v,w,t,b]

def inBox (r : ℤ) (x : Cell) := -r ≤ x.1 ∧ x.1 ≤ r ∧ -r ≤ x.2 ∧ x.2 ≤ r
def size (u : Cell) := max |u.1| |u.2|
def small (u : Cell) := min |u.1| |u.2|

lemma absCases (a : ℤ) : (0 ≤ a ∧ |a| = a) ∨ (a ≤ 0 ∧ |a| = -a) := by
  rcases le_total 0 a with h|h
  · exact .inl ⟨h,abs_of_nonneg h⟩
  · exact .inr ⟨h,abs_of_nonpos h⟩

lemma bound (u : Cell) (ne : u ≠ 0) (d e : Cell → ℤ) (H B : ℤ)
    (box : ∀ z, d z ≠ 0 → inBox H z)
    (eq : ∀ x, e x + e (x+Q u+Q u) = d (x+Q u))
    (anti : ∀ x, e (Q x) = -e x)
    (cut : ∀ x, B < wt u x → e x = 0) :
    ∀ x, e x ≠ 0 → inBox (H-size u) x := by
  have up := (wtpos ne).2
  have along (m : ℕ) (x) (l : B < wt u x + m) (h : e x ≠ 0) :
      ∃ z, d z ≠ 0 ∧
        (0 ≤ u.1 → x.2+u.1 ≤ z.2) ∧ (u.1 ≤ 0 → z.2 ≤ x.2+u.1) ∧
        (0 ≤ u.2 → z.1 ≤ x.1-u.2) ∧ (u.2 ≤ 0 → x.1-u.2 ≤ z.1) := by
    induction m generalizing x with
    | zero => exact (h (cut x (by omega))).elim
    | succ m ih =>
      by_cases a : d (x+Q u) = 0
      · obtain ⟨z,hz,g⟩ := ih (x+Q u+Q u) (by rw [wtadd,wtadd]; omega)
          (by have := eq x; omega)
        refine ⟨z,hz,?_⟩
        simp only [Q,Prod.fst_add,Prod.snd_add] at g
        omega
      exact ⟨x+Q u,a,by simp [Q,sub_eq_add_neg]⟩
  have lim (x) (h : e x ≠ 0) :
      (0 ≤ u.1 → x.2+u.1 ≤ H) ∧ (u.1 ≤ 0 → -H ≤ x.2+u.1) ∧
      (0 ≤ u.2 → -H ≤ x.1-u.2) ∧ (u.2 ≤ 0 → x.1-u.2 ≤ H) := by
    obtain ⟨z,hz,g⟩ := along ((B-wt u x).toNat+1) x (by omega) h
    have := box z hz
    unfold inBox at this
    omega
  have both (x) (hx : e x ≠ 0) :
      -H+|u.1| ≤ x.2 ∧ x.2 ≤ H-|u.1| ∧ -H+|u.2| ≤ x.1 ∧ x.1 ≤ H-|u.2| := by
    obtain ⟨a,b,c,l⟩ := lim x hx
    obtain ⟨a',b',c',l'⟩ := lim (-x) (by rw [← QQ,anti,anti]; omega)
    simp only [Prod.fst_neg,Prod.snd_neg] at a' b' c' l'
    rcases absCases u.1 with h|h <;> rcases absCases u.2 with g|g <;>
      rw [h.2,g.2] <;> omega
  intro x hx
  have a := both x hx
  have b := both (Q x) (by rw [anti]; omega)
  simp only [Q] at b
  unfold inBox size
  omega

lemma finiteBox (f : Cell → ℤ) (r : ℤ) (h : ∀ x, f x ≠ 0 → inBox r x) :
    Function.HasFiniteSupport f := by
  refine ((Set.finite_Icc (-r) r).prod (Set.finite_Icc (-r) r)).subset ?_
  intro x hx
  obtain ⟨a,b,c,d⟩ := h x hx
  exact ⟨⟨a,b⟩,c,d⟩

lemma quarterSum (F : Cell → ℤ) (hF : Function.HasFiniteSupport F)
    (inv : ∀ x, F (Q x) = F x) : ∃ t : ℤ, ∑ᶠ x, F x = F 0 + 4*t := by
  let g := fun x : Cell => if 0 < x.1 ∧ 0 ≤ x.2 then F x else 0
  let b := fun x : Cell => if x = 0 then F x else 0
  have gb : Function.HasFiniteSupport b := by
    refine Set.Finite.subset hF ?_
    intro x h
    change b x ≠ 0 at h
    change F x ≠ 0
    intro e
    simp [b,e] at h
  have gg : Function.HasFiniteSupport g := by
    refine Set.Finite.subset hF ?_
    intro x h
    change g x ≠ 0 at h
    change F x ≠ 0
    intro e
    simp [g,e] at h
  let r := rot.trans rot
  let s := r.trans rot
  have P : F = fun x => b x + g x + g (rot x) + g (r x) + g (s x) := by
    funext x
    change F x = b x + g x + g (Q x) + g (Q (Q x)) + g (Q (Q (Q x)))
    simp only [b,g,inv]
    simp only [Q,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
    split_ifs <;> omega
  have rotg := gg.comp_of_injective rot.injective
  have rg := gg.comp_of_injective r.injective
  have sg := gg.comp_of_injective s.injective
  refine ⟨∑ᶠ x, g x,?_⟩
  conv_lhs => rw [P]
  erw [finsum_add_distrib (((gb.add gg).add rotg).add rg) sg,
    finsum_add_distrib ((gb.add gg).add rotg) rg,
    finsum_add_distrib (gb.add gg) rotg,finsum_add_distrib gb gg]
  have z : ∑ᶠ x, b x = F 0 := by
    rw [finsum_eq_single b 0 (fun x hx => by simp [b,hx])]; simp [b]
  simp only [Function.comp_apply,finsum_comp_equiv,z]
  ring

def f (S : Finset Cell) (x : Cell) : ℤ := if x ∈ S then 1 else 0
def delta (S : Finset Cell) (u x : Cell) := f S (x-u) - f S (Q (x-u))

lemma modFour (S : Finset Cell) (odd : Odd S.card) (u : Cell) (e : Cell → ℤ)
    (ef : Function.HasFiniteSupport e)
    (eq : ∀ x, e x + e (x+Q u+Q u) = delta S u (x+Q u))
    (anti : ∀ x, e (Q x) = -e x) (zero : e (u+Q u) = 0) :
    S.card % 4 = 1 ∧ (0 : Cell) ∈ S := by
  have sf : Function.HasFiniteSupport (f S) := by
    refine S.finite_toSet.subset ?_
    intro x h
    change f S x ≠ 0 at h
    by_contra l
    exact h (if_neg l)
  have ss : ∑ᶠ x, f S x = (S.card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset (s:=S) _ (by
      intro x hx
      by_contra h
      exact hx (if_neg h))]
    simp [f]
  have es : ∑ᶠ x, e x = 0 := by
    have j := finsum_comp_equiv rot (f:=e)
    change ∑ᶠ x, e (Q x) = _ at j
    simp only [anti,finsum_neg_distrib] at j
    omega
  let tr := Equiv.addRight (u+Q u)
  have inv (x) : f S (Q x) - e (tr (Q x)) = f S x - e (tr x) := by
    have l := eq (x+u-Q u)
    have j := anti (x+u-Q u)
    rw [show Q (x+u-Q u) = tr (Q x) by
      change _ = Q x + (u+Q u)
      rw [sub_eq_add_neg,Qadd,Qadd,Qneg,QQ]; abel] at j
    rw [show x+u-Q u+Q u+Q u = tr x by change _ = x+(u+Q u); abel,
      sub_add_cancel,delta,add_sub_cancel_right] at l
    omega
  have tf := ef.comp_of_injective tr.injective
  obtain ⟨t,ht⟩ := quarterSum _ (sf.sub tf) inv
  change (∑ᶠ x, (f S x - e (tr x))) = f S 0 - e (0+(u+Q u)) + 4*t at ht
  erw [finsum_sub_distrib sf tf,ss,zero_add,zero] at ht
  change (S.card : ℤ) - (∑ᶠ x, e (tr x)) = _ at ht
  rw [finsum_comp_equiv,es] at ht
  obtain ⟨k,hk⟩ := odd
  unfold f at ht
  split at ht <;> [exact ⟨by omega,by assumption⟩;omega]

lemma orient (u : Cell) :
    size u - small u ≤ |u.1+u.2| ∧ size u - small u ≤ |u.1-u.2| ∧
    (size u + small u = |u.1+u.2| ∨ size u + small u = |u.1-u.2|) := by
  unfold size small
  rcases absCases u.1 with a|a <;> rcases absCases u.2 with b|b <;>
    rw [a.2,b.2] <;> have := absCases (u.1+u.2) <;> have := absCases (u.1-u.2) <;> omega

lemma inside (r : ℤ) (x : Cell) (h : inBox r x) : |x.1| ≤ r ∧ |x.2| ≤ r :=
  ⟨abs_le.mpr ⟨h.1,h.2.1⟩,abs_le.mpr h.2.2⟩

lemma exposed (u : Cell) (d e : Cell → ℤ)
    (eq : ∀ x, e x + e (x+Q u+Q u) = d (x+Q u))
    (anti : ∀ x, e (Q x) = -e x)
    (g : Cell → ℤ) (add : ∀ x y, g (x+y) = g x + g y)
    (neg : ∀ x, g (-x) = -g x) (major : |g (Q u)| = size u)
    (limit : ∀ x, e x ≠ 0 → |g x| < 2*size u) (x : Cell) :
    ∃ z, d z = e x ∧ size u ≤ |g z| := by
  have pick : ∃ t, e t = e x ∧ size u ≤ |g (t+Q u)| ∧ 2*size u ≤ |g (t+Q u+Q u)| := by
    have test (t : Cell) (h : e t = e x)
        (sign : (0 ≤ g t ∧ 0 ≤ g (Q u)) ∨ (g t ≤ 0 ∧ g (Q u) ≤ 0)) :
        e t = e x ∧ size u ≤ |g (t+Q u)| ∧ 2*size u ≤ |g (t+Q u+Q u)| := by
      rw [add,add,add,← major]
      rcases sign with ⟨a,b⟩|⟨a,b⟩
      · rw [abs_of_nonneg b,abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos b,abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
    by_cases h : (0 ≤ g x ∧ 0 ≤ g (Q u)) ∨ (g x ≤ 0 ∧ g (Q u) ≤ 0)
    · exact ⟨x,test x rfl h⟩
    exact ⟨-x,test (-x) (by rw [← QQ,anti,anti,neg_neg]) (by rw [neg]; omega)⟩
  obtain ⟨t,h,a,b⟩ := pick
  have z : e (t+Q u+Q u) = 0 := by
    by_contra v
    exact (limit _ v).not_ge b
  exact ⟨t+Q u,by rw [← eq,z,add_zero,h],a⟩

def strips (u : Cell) (d : Cell → ℤ) (h : ℤ) :=
  (∀ z, 0 < d z → |z.1| + |u.1+u.2| ≤ h ∧ |z.2| + |u.1-u.2| ≤ h) ∧
  (∀ z, d z < 0 → |z.1| + |u.1-u.2| ≤ h ∧ |z.2| + |u.1+u.2| ≤ h)

lemma mixed (u : Cell) (h : ℤ) (d e : Cell → ℤ)
    (eq : ∀ x, e x + e (x+Q u+Q u) = d (x+Q u))
    (anti : ∀ x, e (Q x) = -e x)
    (bd : ∀ x, e x ≠ 0 → inBox (h-size u+small u-size u) x)
    (box : strips u d h) (exist : ∃ x, e x ≠ 0) : 2*size u + small u ≤ h := by
  by_contra! hsmall
  have lim (x) (hx : e x ≠ 0) : |x.1| < 2*size u ∧ |x.2| < 2*size u := by
    have := inside _ _ (bd x hx)
    have l : small u ≤ size u := (min_le_left _ _).trans (le_max_left _ _)
    omega
  obtain ⟨x,hx⟩ := exist
  obtain ⟨y,hy⟩ : ∃ y, 0 < e y := by
    by_cases a : 0 < e x
    · exact ⟨x,a⟩
    exact ⟨Q x,by rw [anti]; omega⟩
  have l := (orient u).2.2
  rcases le_total |u.1| |u.2| with g|g
  · have ext := exposed u d e eq anti Prod.fst (fun _ _ => rfl) (fun _ => rfl)
      (by simp [Q,size,max_eq_right g]) (fun x hx => (lim x hx).1)
    obtain ⟨z,hz,b⟩ := ext y
    obtain ⟨t,ht,c⟩ := ext (Q y)
    rw [anti] at ht
    have p := (box.1 z (by omega)).1
    have q := (box.2 t (by omega)).1
    omega
  · have ext := exposed u d e eq anti Prod.snd (fun _ _ => rfl) (fun _ => rfl)
      (by simp [Q,size,max_eq_left g]) (fun x hx => (lim x hx).2)
    obtain ⟨z,hz,b⟩ := ext y
    obtain ⟨t,ht,c⟩ := ext (Q y)
    rw [anti] at ht
    have p := (box.1 z (by omega)).2
    have q := (box.2 t (by omega)).2
    omega

lemma two (a b h : ℤ) (m : |a-b| ≤ h) (p : |-a-b| ≤ h) : |a| + |b| ≤ h := by
  rw [abs_le] at m p
  have := absCases a
  have := absCases b
  omega

lemma belt (S : Finset Cell) (u : Cell) (h : ℤ)
    (hd : Disjoint (S.image (fun z => z+u)) ((S.image Q).image (fun z => z-u)))
    (hc : ∀ z ∈ S.image (fun z => z+u) ∪ (S.image Q).image (fun z => z-u),
      -z ∈ S.image (fun z => z+u) ∪ (S.image Q).image (fun z => z-u))
    (hl : ∀ z ∈ S.image (fun z => z+u), |z.1| ≤ h ∧ |z.2| ≤ h)
    (hr : ∀ z ∈ (S.image Q).image (fun z => z-u), |z.1| ≤ h ∧ |z.2| ≤ h) :
    (∀ z, delta S u (-z) = delta S u z) ∧ strips u (delta S u) h := by
  let L := S.image (fun z => z+u)
  let R := (S.image Q).image (fun z => z-u)
  have link (z) : delta S u z = f L z - f R (-z) := by
    have l : z ∈ L ↔ z-u ∈ S := by
      exact ⟨fun hz => by obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; simpa,
        fun hz => mem_image.mpr ⟨z-u,hz,sub_add_cancel _ _⟩⟩
    have r : -z ∈ R ↔ Q (z-u) ∈ S := by
      constructor
      · intro hz
        obtain ⟨t,ht,eq⟩ := mem_image.mp hz
        obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
        change Q w - u = -z at eq
        have j : z-u = -Q w := by rw [show z = -(Q w-u) by rw [eq,neg_neg]]; abel
        rwa [j,Qcancel]
      intro hz
      exact mem_image.mpr ⟨_,mem_image_of_mem Q hz,by rw [QQ]; abel⟩
    simp only [delta,f,l,r]
  have even (z) : delta S u (-z) = delta S u z := by
    have sum (x) : f L x + f R x = f (L ∪ R) x := by
      have g : x ∈ L → x ∉ R := fun t => disjoint_left.mp hd t
      unfold f
      simp only [mem_union]
      split_ifs <;> first | omega | tauto
    have symm : -z ∈ L ∪ R ↔ z ∈ L ∪ R := ⟨fun t => by simpa only [neg_neg] using hc _ t,hc _⟩
    have e : f (L ∪ R) (-z) = f (L ∪ R) z := by simp [f,symm]
    rw [link,link,neg_neg]
    linarith only [e,sum z,sum (-z)]
  have P (z) (w : 0 < delta S u z) := by
    have t : z-u ∈ S := by
      by_contra l
      simp [delta,f,l] at w
      split at w <;> omega
    exact hr _ (mem_image_of_mem (fun z => z-u) (mem_image_of_mem Q t))
  have M (z) (w : delta S u z < 0) := by
    have t : Q (z-u) ∈ S := by
      by_contra l
      simp [delta,f,l] at w
      split at w <;> omega
    exact hl _ (mem_image_of_mem (fun z => z+u) t)
  refine ⟨even,?_,?_⟩
  · intro z hz
    obtain ⟨a,b⟩ := P z hz
    obtain ⟨c,d⟩ := P (-z) (by rwa [even])
    simp only [Q,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at a b c d
    constructor
    · exact two _ _ _ (by convert b using 2; ring) (by convert d using 2; ring)
    · exact two _ _ _ (by convert c using 2; ring) (by convert a using 2; ring)
  · intro z hz
    obtain ⟨a,b⟩ := M z hz
    obtain ⟨c,d⟩ := M (-z) (by rwa [even])
    simp only [Q,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at a b c d
    constructor
    · exact two _ _ _ (by convert b using 2; ring) (by convert d using 2; ring)
    · have l := two (-z.2) (-(u.1+u.2)) h (by convert a using 2; ring) (by convert c using 2; ring)
      simpa only [abs_neg] using l

lemma cancel (S : Finset Cell) (u : Cell) (even : ∀ z, delta S u (-z) = delta S u z) (z) :
    delta S u (z-u) + delta S u (z+u) + delta S u (Q z-u) + delta S u (Q z+u) = 0 := by
  rw [← even (z-u),← even (Q z-u),
    show -(z-u) = -z+u by abel,show -(Q z-u) = -Q z+u by abel]
  simp only [delta,add_sub_cancel_right,Qneg,QQ,neg_neg]
  ring

lemma nontriv (S : Finset Cell) (u : Cell) (e : Cell → ℤ)
    (eq : ∀ x, e x + e (x+Q u+Q u) = delta S u (x+Q u))
    (non : S.image (fun z => -z) ≠ S.image Q) : ∃ x, e x ≠ 0 := by
  by_contra! h
  have inv (z) : Q z ∈ S ↔ z ∈ S := by
    have j := eq (z+u-Q u)
    rw [h,h,sub_add_cancel,delta,add_sub_cancel_right] at j
    unfold f at j
    split_ifs at j <;> first | omega | tauto
  apply non
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨Q z,(inv z).mpr hz,QQ z⟩
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨-Q z,(inv _).mp (by rwa [Qcancel]),neg_neg _⟩

end
end Quarter
open Quarter

theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro S u h ne odd _ _ _ hd hc hl hr non
  obtain ⟨even,g⟩ := belt S u h hd hc hl hr
  let d := delta S u
  let H := (h:ℤ)-size u+small u
  have box (z) (nz : d z ≠ 0) : inBox H z := by
    obtain ⟨a,b,_⟩ := orient u
    have j : |z.1| ≤ H ∧ |z.2| ≤ H := by
      unfold H
      rcases lt_or_gt_of_ne nz with l|l
      · obtain ⟨p,q⟩ := g.2 z l
        omega
      obtain ⟨p,q⟩ := g.1 z l
      omega
    exact ⟨(abs_le.mp j.1).1,(abs_le.mp j.1).2,abs_le.mp j.2⟩
  have support : (Function.support d).Finite := finiteBox d H box
  obtain ⟨b,hb⟩ := (support.image (wt u)).bddAbove
  obtain ⟨c,hc'⟩ := (support.image (fun z => wt u (-Q z))).bddAbove
  obtain ⟨e,eq,anti,cut⟩ := solve u ne d (max b c)
    (by intro z hz; by_contra t; exact hz.not_ge ((hb (Set.mem_image_of_mem _ (show z ∈ Function.support d from t))).trans (le_max_left _ _)))
    (by intro z hz; by_contra t; exact hz.not_ge ((hc' (Set.mem_image_of_mem _ (show z ∈ Function.support d from t))).trans (le_max_right _ _)))
    (cancel S u even)
  have bd := bound u ne d e H _ box eq anti cut
  have low := mixed u h d e eq anti bd g (nontriv S u e eq non)
  have bounds : |u.1|+2*|u.2| ≤ (h:ℤ) ∧ |u.2|+2*|u.1| ≤ (h:ℤ) := by
    unfold size small at low
    omega
  refine ⟨bounds,fun medium => modFour S odd u e (finiteBox _ _ bd) eq anti ?_⟩
  by_contra h0
  have j := inside _ _ (bd _ h0)
  have o := (orient u).2.2
  simp only [Prod.fst_add,Prod.snd_add,Q,← sub_eq_add_neg] at j
  change (h:ℤ) < 3*size u at medium
  unfold H at j
  rw [add_comm u.2 u.1] at j
  omega

