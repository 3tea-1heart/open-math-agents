import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Each cut is recovered from two ordinary decimal prefixes and a power
of ten. No digits of the rotated number have to be constructed.
The fifth powers occupy only a small part of each residue circle.
-/
open OMA.S_oeis_a352991 (concat)
open OMA.R_oeis_a352991_R1 (concat_snoc range'_snoc)
open OMA.R_oeis_a352991_R1_H2_R1 (concat_append)

private def scale (n : ℕ) : ℕ :=
  if n < 10 then 10 else if n < 100 then 100 else 1000

private theorem scale_eq {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 600) :
    10^(Nat.digits 10 n).length = scale n := by
  unfold scale
  split
  · have a := (Nat.lt_digits_length_iff (b:=10) (k:=0) (by decide) n).mpr lo
    have b := (Nat.digits_length_le_iff (b:=10) (k:=1) (by decide) n).mpr (by omega)
    rw [show (Nat.digits 10 n).length = 1 by omega]
    rfl
  split
  · have a := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) n).mpr (by omega)
    have b := (Nat.digits_length_le_iff (b:=10) (k:=2) (by decide) n).mpr (by omega)
    rw [show (Nat.digits 10 n).length = 2 by omega]
    rfl
  · have a := (Nat.lt_digits_length_iff (b:=10) (k:=2) (by decide) n).mpr (by omega)
    have b := (Nat.digits_length_le_iff (b:=10) (k:=3) (by decide) n).mpr (by omega)
    rw [show (Nat.digits 10 n).length = 3 by omega]
    rfl

private def num : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1) + scale (n+1)*num n

private def weight : ℕ → ℕ
  | 0 => 1
  | n+1 => scale (n+1)*weight n

private def size10 (xs : List ℕ) : ℕ :=
  10^(xs.reverse.flatMap (Nat.digits 10)).length

private theorem append_size (l L : List ℕ) : size10 (l++L) = size10 L * size10 l := by
  simp only [size10,List.reverse_append,List.flatMap_append,List.length_append,pow_add]

private theorem prefixes (m : ℕ) (hm : m ≤ 600) :
    concat (List.range' 1 m) = num m ∧ size10 (List.range' 1 m) = weight m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    rw [range'_snoc,concat_snoc,append_size,x,y,scale_eq (by omega) hm,num,weight]
    have h : size10 [m+1] = scale (m+1) := by
      simpa [size10] using scale_eq (by omega) hm
    rw [h]
    exact ⟨rfl,rfl⟩

private def cut (m r : ℕ) : ℕ := num r + weight r * num m - weight m * num r

private theorem cut_eq (m r : ℕ) (hr : r < m) (hm : m ≤ 600) :
    concat ((List.range' 1 m).rotate r) = cut m r := by
  have h : List.range' 1 m = List.range' 1 r ++ (List.range' 1 m).drop r := by
    have eq := (List.take_append_drop r (List.range' 1 m)).symm
    rw [List.take_range'_of_length_ge (by omega)] at eq
    exact eq
  have append (l L : List ℕ) : concat (l++L) = concat L + size10 L * concat l :=
    concat_append _ _
  obtain ⟨tm,wm⟩ := prefixes m hm
  obtain ⟨tr,wr⟩ := prefixes r (by omega)
  rw [List.rotate_eq_drop_append_take (by simp; omega),List.take_range'_of_length_ge (by omega)]
  unfold cut
  rw [← tm,← wm,← tr,← wr]
  have combine : concat (List.range' 1 m) =
      concat ((List.range' 1 m).drop r) + size10 ((List.range' 1 m).drop r) * concat (List.range' 1 r) :=
    (congrArg concat h).trans (append _ _)
  have sizes : size10 (List.range' 1 m) =
      size10 ((List.range' 1 m).drop r) * size10 (List.range' 1 r) :=
    (congrArg size10 h).trans (append_size _ _)
  rw [append,combine,sizes]
  refine Eq.symm (Nat.sub_eq_of_eq_add ?_)
  ring

private def dots (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => dots p i ||| (1 <<< (i^5 % p))

private theorem contains (p b i : ℕ) (h : b < i) :
    (dots p i).testBit (b^5 % p) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [dots,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : b=i
    · right; subst b; rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]; simp
    exact Or.inl (ih (by omega))

private def miss (p v : ℕ) : Bool := !(dots p p).testBit (v%p)

private theorem no_root {p v : ℕ} (hp : 0 < p) (h : miss p v = true)
    (b : ℕ) : v ≠ b^5 := by
  rintro rfl
  have z := contains p (b%p) p (Nat.mod_lt _ hp)
  rw [← Nat.pow_mod] at z
  simp [miss,z] at h

private def bad (v : ℕ) : Bool :=
  miss 11 v || miss 31 v || miss 41 v || miss 61 v || miss 71 v || miss 101 v || miss 131 v

private theorem excluded {v : ℕ} (b : ℕ) (h : bad v = true) : v ≠ b^5 := by
  simp only [bad,Bool.or_eq_true] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h <;> exact no_root (by decide) h b

private def wanted (r : ℕ) : Bool :=
  decide (r < 10) || decide (r % 100 ∈ ([0,1,7,24,25,32,43,49,51,57,68,75,76,93,99] : List ℕ))

private def scan (m : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (!wanted i || bad (cut m i)) && scan m i

private theorem tested (m n r : ℕ) (h : scan m n = true) (e : r < n) (w : wanted r = true) :
    bad (cut m r) = true := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases hi : r=i
    · subst i; simpa only [w,Bool.not_true,Bool.false_or] using h.1
    exact ih h.2 (by omega)

private def row (m : ℕ) : Bool := !decide (m%9 ∈ ([0,1,4,7,8] : List ℕ)) || scan m m

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part301 : ∀ i : Fin 20, row (301+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part321 : ∀ i : Fin 20, row (321+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part341 : ∀ i : Fin 20, row (341+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part361 : ∀ i : Fin 20, row (361+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part381 : ∀ i : Fin 20, row (381+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part401 : ∀ i : Fin 20, row (401+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part421 : ∀ i : Fin 20, row (421+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part441 : ∀ i : Fin 20, row (441+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part461 : ∀ i : Fin 20, row (461+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part481 : ∀ i : Fin 20, row (481+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part501 : ∀ i : Fin 20, row (501+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part521 : ∀ i : Fin 20, row (521+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part541 : ∀ i : Fin 20, row (541+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part561 : ∀ i : Fin 20, row (561+i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem part581 : ∀ i : Fin 20, row (581+i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem allRows (m : ℕ) (lo : 300 < m) (hi : m ≤ 600) : row m = true := by
  by_cases h301 : m < 321
  · have z : row (301+(m-301)) = true := part301 ⟨m-301,by omega⟩
    rwa [show 301+(m-301)=m by omega] at z
  by_cases h321 : m < 341
  · have z : row (321+(m-321)) = true := part321 ⟨m-321,by omega⟩
    rwa [show 321+(m-321)=m by omega] at z
  by_cases h341 : m < 361
  · have z : row (341+(m-341)) = true := part341 ⟨m-341,by omega⟩
    rwa [show 341+(m-341)=m by omega] at z
  by_cases h361 : m < 381
  · have z : row (361+(m-361)) = true := part361 ⟨m-361,by omega⟩
    rwa [show 361+(m-361)=m by omega] at z
  by_cases h381 : m < 401
  · have z : row (381+(m-381)) = true := part381 ⟨m-381,by omega⟩
    rwa [show 381+(m-381)=m by omega] at z
  by_cases h401 : m < 421
  · have z : row (401+(m-401)) = true := part401 ⟨m-401,by omega⟩
    rwa [show 401+(m-401)=m by omega] at z
  by_cases h421 : m < 441
  · have z : row (421+(m-421)) = true := part421 ⟨m-421,by omega⟩
    rwa [show 421+(m-421)=m by omega] at z
  by_cases h441 : m < 461
  · have z : row (441+(m-441)) = true := part441 ⟨m-441,by omega⟩
    rwa [show 441+(m-441)=m by omega] at z
  by_cases h461 : m < 481
  · have z : row (461+(m-461)) = true := part461 ⟨m-461,by omega⟩
    rwa [show 461+(m-461)=m by omega] at z
  by_cases h481 : m < 501
  · have z : row (481+(m-481)) = true := part481 ⟨m-481,by omega⟩
    rwa [show 481+(m-481)=m by omega] at z
  by_cases h501 : m < 521
  · have z : row (501+(m-501)) = true := part501 ⟨m-501,by omega⟩
    rwa [show 501+(m-501)=m by omega] at z
  by_cases h521 : m < 541
  · have z : row (521+(m-521)) = true := part521 ⟨m-521,by omega⟩
    rwa [show 521+(m-521)=m by omega] at z
  by_cases h541 : m < 561
  · have z : row (541+(m-541)) = true := part541 ⟨m-541,by omega⟩
    rwa [show 541+(m-541)=m by omega] at z
  by_cases h561 : m < 581
  · have z : row (561+(m-561)) = true := part561 ⟨m-561,by omega⟩
    rwa [show 561+(m-561)=m by omega] at z
  by_cases h581 : m < 601
  · have z : row (581+(m-581)) = true := part581 ⟨m-581,by omega⟩
    rwa [show 581+(m-581)=m by omega] at z
  omega

theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m r x b lo hi _ hr hx hm _ _ _ _ suffix
  have want : wanted r = true := by
    rw [wanted,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    by_cases h : r < 10
    · exact Or.inl h
    rw [if_neg (by omega : r ≠ 0)] at hx
    subst x
    exact Or.inr (suffix (by omega))
  have test := allRows m lo hi
  simp only [row,decide_eq_true hm,Bool.not_true,Bool.false_or] at test
  rw [cut_eq m r hr hi]
  exact excluded b (tested m m r test hr want)
