import OMAStatements.S_oeis_a105216

open OMA.S_oeis_a105216

private abbrev V := ℕ × ℕ
private def step (x : ℕ) (v : V) := (x*v.1+v.2,v.1)
private def E : V := (1,0)
private def act (l : List ℕ) (v : V) := l.foldr step v
private def K (l : List ℕ) := (act l E).1

private lemma left (x : ℕ) (l : List ℕ) (v : V) : act (x::l) v = step x (act l v) := rfl
private lemma append (l r : List ℕ) (v : V) : act (l++r) v = act l (act r v) :=
  List.foldr_append

private lemma positive {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : 0 < K l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    exact Nat.add_pos_left (Nat.mul_pos h.1 (ih h.2)) _

-- Multiplication by a continued-fraction digit preserves coprimality.
private lemma fraction {x : ℕ} {l : List ℕ} (h : ∀ y ∈ x::l, 0 < y) :
    (cfVal (x::l)).num.natAbs = K (x::l) ∧ (cfVal (x::l)).den = K l := by
  have rat (s : List ℕ) (hs : ∀ y ∈ s, 0 < y) :
      cfVal s = ((act s E).1:ℚ)/(act s E).2 ∧ (act s E).1.Coprime (act s E).2 := by
    induction s with
    | nil => simp [act,E,cfVal]
    | cons y s ih =>
      rw [List.forall_mem_cons] at hs
      obtain ⟨e,t⟩ := ih hs.2
      rw [show cfVal (y::s) = (y:ℚ)+(cfVal s)⁻¹ by cases s <;> simp [cfVal],e,inv_div,left]
      simp only [step]
      constructor
      · have hp : 0 < (act s E).1 := positive hs.2
        push_cast
        field_simp
      · rw [add_comm,mul_comm y]
        exact (Nat.coprime_add_mul_left_left _ _ _).mpr t.symm
  obtain ⟨e,t⟩ := rat _ h
  let v : ℚ := ⟨K (x::l),K l,(positive (List.forall_mem_cons.mp h).2).ne',t⟩
  have w : cfVal (x::l) = v := by rw [e,← Rat.num_div_den v]; simp only [v,K,Int.cast_natCast]; rfl
  rw [w]
  exact ⟨rfl,rfl⟩

-- Evaluate with a vector on each end. Reversing a word exchanges
-- the vectors since the matrix of each digit is symmetric.
private def B (u : V) (l : List ℕ) (v : V) :=
  u.1*(act l v).1 + u.2*(act l v).2

private lemma push (u : V) (x : ℕ) (l : List ℕ) (v : V) :
    B u (x::l) v = B (step x u) l v := by simp only [B,left,step]; ring

private lemma join (u : V) (l r : List ℕ) (v : V) :
    B u (l++r) v = B u l (act r v) := by rw [B,append]; rfl

private lemma rev (u : V) (l : List ℕ) (v : V) : B u l v = B v l.reverse u := by
  induction l generalizing u with
  | nil => simp [B,act,mul_comm]
  | cons x l ih =>
    rw [push,ih,List.reverse_cons,join]
    rfl

private lemma bK (l : List ℕ) : B E l E = K l := by simp [B,E,K]
private lemma symmK (l : List ℕ) : K l.reverse = K l := by rw [← bK,← rev,bK]

private lemma bounded {l : List ℕ} (h : ∀ x ∈ l, 0 < x) (v : V) (hv : v.2 ≤ v.1) :
    (act l v).2 ≤ (act l v).1 := by
  cases l with
  | nil => exact hv
  | cons x l =>
    have hx := h x (by simp)
    simp only [left,step]
    nlinarith

private lemma linear (l : List ℕ) (v : V) :
    act l v = ((act l E).1*v.1+(act l (0,1)).1*v.2,
      (act l E).2*v.1+(act l (0,1)).2*v.2) := by
  induction l with
  | nil => simp [E,act]
  | cons x l ih =>
    simp only [left,step]
    rw [ih]
    simp only [Prod.mk.injEq]
    constructor <;> first | trivial | ring

-- Moving m to the front by a single reversal gains the product
-- of two nonnegative differences. Equality is allowed.
private lemma flipBlock (m : ℕ) (l : List ℕ) (u v : V)
    (h : ∀ x ∈ l, 0 < x ∧ x < m) (p : u.2*v.1 ≤ u.1*v.2) :
    B u l (step m v) ≤ B (step m u) l.reverse v := by
  rw [rev (step m u),List.reverse_reverse]
  cases l with
  | nil => simp [B,act,step]; exact le_of_eq (by ring)
  | cons x l =>
    rw [List.forall_mem_cons] at h
    have b := bounded (l:=l) (fun y hy => (h.2 y hy).1) E (by decide)
    have t : x*(act l E).1 + (act l E).2 ≤ m*(act l E).1 + (act l (0,1)).1 := by
      have := Nat.mul_le_mul_right (act l E).1 h.1.2
      nlinarith
    rw [push,push]
    unfold B
    rw [linear l (step m v),linear l (step m u)]
    simp only [step]
    zify at p t ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr t)]

private def D (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (s+n) :: D s n

private lemma mem {s n x : ℕ} : x ∈ D s n ↔ s ≤ x ∧ x < s+n := by
  induction n with
  | zero => simp [D]
  | succ n ih => simp [D,ih]; omega

private lemma desc (s n : ℕ) : (D s n).Perm (List.range' s n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [D,List.range'_concat,one_mul]
    exact (ih.cons _).trans (List.perm_append_singleton _ _).symm

private def opt : List ℕ → List ℕ
  | [] => []
  | x::l => x::(opt l).reverse

private lemma perm (l) : (opt l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact ((List.reverse_perm _).trans ih).cons x

-- The two outer vectors stay ordered. After placing the largest
-- digit on the left, reverse the remaining problem and exchange ends.
private lemma bound (s n : ℕ) (hs : 0 < s) (l : List ℕ) (e : l.Perm (D s n))
    (u v : V) (hu : u.2*(s+n) ≤ u.1) (hv : v.2*(s+n) ≤ v.1)
    (p : u.2*v.1 ≤ u.1*v.2) : B u l v ≤ B u (opt (D s n)) v := by
  induction n generalizing l u v with
  | zero =>
    have w : l=[] := (List.Perm.nil_eq e.symm).symm
    subst l; exact le_rfl
  | succ n ih =>
    rw [D] at e ⊢
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (e.mem_iff.mpr List.mem_cons_self)
    have eq : (a++b).Perm (D s n) := (List.perm_cons _).mp (List.perm_middle.symm.trans e)
    have h (x) (hx : x ∈ a++b) : 0 < x ∧ x < s+n := by
      have := mem.mp (eq.mem_iff.mp hx)
      omega
    have hu' : u.2*(s+n+1) ≤ u.1 := hu
    have hv' : v.2*(s+n+1) ≤ v.1 := hv
    have t : u.2*(act b v).1 ≤ u.1*(act b v).2 := by
      cases b with
      | nil => exact p
      | cons y b =>
        have hy := (h y (by simp)).2
        have z := bounded (l:=b) (fun x hx => (h x (by simp [hx])).1) v (by nlinarith)
        simp only [left,step]
        calc
          _ ≤ u.2*((s+n+1)*(act b v).1) := Nat.mul_le_mul_left _ (by nlinarith)
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu'
    rw [join,left,opt,push]
    refine (flipBlock (s+n) a u (act b v) (fun x hx => h x (by simp [hx])) t).trans ?_
    rw [← join,rev,rev (step _ u) (opt _).reverse,List.reverse_reverse]
    have y : (a.reverse++b).reverse.Perm (D s n) :=
      (List.reverse_perm _).trans (((List.reverse_perm _).append_right b).trans eq)
    refine ih _ y _ _ (by nlinarith) ?_ ?_
    · simp only [step]; nlinarith
    · simp only [step]
      calc
        _ ≤ v.2*((s+n+1)*u.1) := Nat.mul_le_mul_left _ (by nlinarith)
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hv'

private lemma maxK {s n : ℕ} (hs : 0 < s) {l : List ℕ} (p : l.Perm (D s n)) :
    K l ≤ K (opt (D s n)) := by
  rw [← bK,← bK]
  exact bound s n hs l p E E (by simp [E]) (by simp [E]) (by decide)

private lemma peak (l : List ℕ) (f : List ℕ → ℕ) (m : ℕ)
    (hi : ∀ p, p.Perm l → f p ≤ m) (lo : ∃ p, p.Perm l ∧ f p = m) :
    (l.permutations.map f).foldr max 0 = m := by
  have t (s : List (List ℕ)) (a : ℕ) :
      (s.map f).foldr max 0 ≤ a ↔ ∀ y ∈ s, f y ≤ a := by
    induction s <;> simp_all
  refine le_antisymm ((t _ _).mpr fun y hy => hi y (List.mem_permutations.mp hy)) ?_
  obtain ⟨y,hy,rfl⟩ := lo
  exact (t _ _).mp le_rfl y (List.mem_permutations.mpr hy)

private lemma four (a b c d : ℕ) (l : List ℕ) :
    K (opt (a::b::c::d::l)) =
    a*K (opt (b::c::d::l)) + b*K (opt (d::l)) + K (opt l) := by
  have two (x y : ℕ) (p : List ℕ) : K (x::y::p) = x*K (y::p) + K p := rfl
  have t : (opt (b::c::d::l)).reverse = c::(b::opt (d::l)).reverse := by simp [opt]
  rw [opt,t,two,← t,symmK,symmK]
  conv_lhs => enter [2,1,2]; rw [opt]
  rw [two,symmK,← show opt (d::l) = d::(opt l).reverse by rfl]
  ring

-- The denominator ignores the first digit. Exchanging it with 1
-- can only increase the continuant of the remaining digits.
private lemma top (n : ℕ) : a (n+1) = K (opt (D 2 n)) := by
  have d : (1 :: D 2 n).Perm (List.range' 1 (n+1)) := (desc 2 n).cons 1
  have t (x : ℕ) (l : List ℕ) (p : (x::l).Perm (1::D 2 n)) :
      (cfVal (x::l)).den = K l := by
    refine (fraction (x:=x) (l:=l) ?_).2
    intro y hy
    rcases List.mem_cons.mp (p.mem_iff.mp hy) with rfl|h
    · decide
    · have := mem.mp h; omega
  apply peak
  · intro l h
    have p := h.trans d.symm
    cases l with
    | nil => exact False.elim (by have := p.length_eq; simp at this)
    | cons x l =>
      rw [t _ _ p]
      by_cases e : x=1
      · subst x
        exact maxK (by decide) ((List.perm_cons 1).mp p)
      have f := p.mem_iff.mpr (List.mem_cons_self (a:=1))
      obtain ⟨u,v,rfl⟩ := List.append_of_mem ((List.mem_cons.mp f).resolve_left (Ne.symm e))
      have h1 : 1 ≤ x := by
        have q := mem.mp ((List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self)).resolve_left e)
        omega
      have w : (u++x::v).Perm (D 2 n) := by
        apply (List.perm_cons 1).mp
        exact (List.perm_middle.cons 1).trans ((List.Perm.swap x 1 _).trans
          ((List.perm_middle.symm.cons x).trans p))
      refine le_trans ?_ (maxK (by decide) w)
      rw [← bK,← bK,join,join,rev,rev E u]
      simp only [B,left,step]
      gcongr
  · have p := (perm (D 2 n)).cons 1
    exact ⟨_,p.trans d,t _ _ p⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a105216.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [top (k+4),top (k+3),top (k+1),top k]
  simpa only [D,Nat.add_comm 2] using four (k+5) (k+4) (k+3) (k+2) (D 2 k)
