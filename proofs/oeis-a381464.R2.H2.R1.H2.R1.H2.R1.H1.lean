import OMAReductions.R_oeis_a381464_R2_H2_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
/-!
The forced indices v,q come from earlier positions i,j. Both positions are
below 600, even though q need not be. The putative equality identifies
a i * (i * a i)^2 with a j * (j * a j)^2. These values are distinct.
The kernel checks the OEIS forward recurrence on positions 2 through 599.
The finite state only tracks entries still needed up to 601. The recursive
partition needs no sorting assumption: preservation of membership is proved
and strict separation is checked on the resulting concrete list.

This uses the forced/free split in the R2 reductions by @MBimrose and
adapts my earlier forward-fill verification for A381464.
See https://oeis.org/A381464 for the sequence and algorithm.
-/

namespace SeedSource
open OMA.S_oeis_a381464

/-- A nonzero entry beyond the current index came from a previous recording step. -/
theorem source {n x : ℕ} (hx : n + 1 < x) (hf : st n x ≠ 0) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n + 1 ∧ a i = x ∧ st n x = i*x := by
  induction n with
  | zero =>
    simp [st, show x ≠ 1 by omega] at hf
  | succ n ih =>
    by_cases h : fill (st n) (n+2) (n+2) = x
    · refine ⟨n+2, by omega, le_rfl, ?_, ?_⟩
      · change step (st n) (n+2) (n+2) = x
        rw [step, h, Function.update_of_ne (show n+2 ≠ x by omega), h]
      · rw [st, step, h, Function.update_self]
    · have hs : st (n+1) x = st n x := by
        rw [st, step, Function.update_of_ne (Ne.symm h)]
        unfold fill
        split
        · rw [Function.update_of_ne (show x ≠ n+2 by omega)]
        · rfl
      rw [hs] at hf
      obtain ⟨i, hi, hi', ha, hv⟩ := ih (by omega) hf
      exact ⟨i, hi, by omega, ha, hs.trans hv⟩

/-- At the recorded index the value is larger than the index itself.
The next recording therefore leaves that value intact. -/
theorem forced {k : ℕ} (hk : 2 ≤ k) (hf : st (k-2) k ≠ 0) :
    ∃ i : ℕ, 2 ≤ i ∧ i < k ∧ a i = k ∧ a k = i*k := by
  obtain ⟨i, hi, hi', ha, hv⟩ := source (by omega : k-2+1 < k) hf
  refine ⟨i, hi, by omega, ha, ?_⟩
  have ht : k < i*k := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < i from hi)
      (show 0 < k by omega)
  have he : fill (st (k-2)) k k = i*k := by
    rw [fill, if_neg hf, hv]
  rw [a, show k-1 = k-2+1 by omega, st, show k-2+2 = k by omega, step, he,
    Function.update_of_ne ht.ne, he]

end SeedSource

namespace SeedChecks
open OMA.S_oeis_a381464

private def chosen (v : ℕ → ℕ) (k r : ℕ) : Prop :=
  k < r ∧ (v k = r ∨ (v k = 0 ∧
    ((r = k+1 ∧ v (k+1) = 0) ∨ (r = k+2 ∧ v (k+1) ≠ 0 ∧ v (k+2) = 0))))

private instance (v : ℕ → ℕ) (k r : ℕ) : Decidable (chosen v k r) := by
  unfold chosen
  infer_instance

private def push (v : ℕ → ℕ) (k r : ℕ) (i : ℕ) :=
  if i = r then k*r else if i = k then r else v i

private theorem advance {v : ℕ → ℕ} {k r : ℕ} (h : chosen v k r) :
    step v k = push v k r ∧ step v k k = r := by
  obtain ⟨lt,h⟩ := h
  have f : fill v k = Function.update v k r := by
    rcases h with eq | ⟨free,u⟩
    · have nz : v k ≠ 0 := by omega
      rw [fill, if_neg nz, ← eq, Function.update_eq_self]
    let S := {t : ℕ | 1 ≤ t ∧ v (k+t) = 0}
    have mk : r-k ∈ S := by
      change 1 ≤ r-k ∧ v (k+(r-k)) = 0
      rw [Nat.add_sub_of_le lt.le]
      rcases u with ⟨e,z⟩ | ⟨e,_,z⟩ <;> exact ⟨by omega,e.symm ▸ z⟩
    have lo : r-k ≤ sInf S := by
      have ok : 1 ≤ sInf S ∧ v (k+sInf S) = 0 := Nat.sInf_mem ⟨_,mk⟩
      rcases u with ⟨e,_⟩ | ⟨e,nz,_⟩
      · omega
      have ne : sInf S ≠ 1 := fun he => nz (he ▸ ok.2)
      omega
    have hi : sInf S ≤ r-k := Nat.sInf_le mk
    rw [fill, if_pos free]
    change Function.update v k (k+sInf S) = _
    rw [show k+sInf S = r by omega]
  have u : step v k = push v k r := by
    rw [step, f, Function.update_self]
    funext i
    by_cases ei : i = r
    · subst i
      simp [push]
    by_cases ek : i = k
    · subst i
      simp [push,ei]
    simp [push,ei,ek]
  exact ⟨u,by rw [u]; simp [push,lt.ne]⟩

/- The list stores the unprocessed positions up to 601, starting at k.
Only these can be queried when checking an offset of at most two. -/
private def get : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, j+1 => get xs j

private def put : ℕ → ℕ → List ℕ → List ℕ
  | 0, x, xs => x :: xs.tail
  | j+1, x, xs => get xs 0 :: put j x xs.tail

private theorem get_put (j x : ℕ) (xs : List ℕ) (i : ℕ) :
    get (put j x xs) i = if i=j then x else get xs i := by
  induction j generalizing xs i with
  | zero =>
    cases i with
    | zero => simp [put,get]
    | succ i => cases xs <;> simp [put,get]
  | succ j ih =>
    cases i with
    | zero => simp [put,get]
    | succ i =>
      rw [put,get,ih]
      cases xs <;> simp [get]

private def window (xs : List ℕ) (k i : ℕ) := get xs (i-k)

private def shift (xs : List ℕ) (k r : ℕ) :=
  if r ≤ 601 then put (r-(k+1)) (k*r) xs.tail else xs.tail

private def valid (xs : List ℕ) (k : ℕ) : Prop :=
  ∀ i, k ≤ i → i ≤ 601 → window xs k i = st (k-2) i

private theorem next_row {k r : ℕ} {xs : List ℕ} (lo : 2 ≤ k) (hi : k < 600)
    (h : valid xs k) (hc : chosen (window xs k) k r) :
    a k = r ∧ valid (shift xs k r) (k+1) := by
  have c : chosen (st (k-2)) k r := by
    unfold chosen at hc ⊢
    rw [h k le_rfl (by omega),h (k+1) (by omega) (by omega),h (k+2) (by omega) (by omega)] at hc
    exact hc
  obtain ⟨update,term⟩ := advance c
  have stp : st (k-1) = step (st (k-2)) k := by
    rw [show k-1 = k-2+1 by omega, st, show k-2+2 = k by omega]
  refine ⟨by rw [a,stp,term], ?_⟩
  intro i il iu
  have back : get xs.tail (i-(k+1)) = st (k-2) i := by
    rw [← h i (by omega) iu,window,show i-k=i-(k+1)+1 by omega]
    cases xs <;> simp [get]
  have kr := c.1
  change window _ _ _ = st (k+1-2) i
  rw [show k+1-2=k-1 by omega,stp,update,push,if_neg (show i ≠ k by omega)]
  unfold window shift
  split
  · rw [get_put,back]
    split <;> split <;> first | rfl | omega
  · rw [back,if_neg (by omega : i ≠ r)]

private theorem initial : valid [] 2 := by
  intro i h _
  simp [window,get,st,show i ≠ 1 by omega]

private def arrange : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
    let b := (xs[xs.length/2]?.getD (0,0)).1
    arrange n (xs.filter fun p => decide (p.1 < b)) ++
      (xs.filter fun p => decide (p.1 = b)) ++
      arrange n (xs.filter fun p => decide (b < p.1))

private theorem arrange_mem {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} (n : ℕ) (h : x ∈ xs) :
    x ∈ arrange n xs := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    have ne : xs.isEmpty = false := by cases xs <;> simp_all
    rw [arrange, ne, if_neg (by decide : (false : Bool) ≠ true)]
    let b := (xs[xs.length/2]?.getD (0,0)).1
    simp only [List.mem_append]
    rcases lt_trichotomy x.1 b with lt | eq | gt
    · exact .inl (.inl (ih (List.mem_filter.mpr ⟨h, decide_eq_true lt⟩)))
    · exact .inl (.inr (List.mem_filter.mpr ⟨h, decide_eq_true eq⟩))
    · exact .inr (ih (List.mem_filter.mpr ⟨h, decide_eq_true gt⟩))

private def cols : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | r::rs, k => (r * (k*r)^2, k) :: cols rs (k+1)

private def states : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | r::rs, k, v => decide (chosen (window v k) k r) && states rs (k+1) (shift v k r)

private def rs : List ℕ :=
  [ 3, 6, 5, 20, 18, 8, 56,
    10, 90, 12, 132, 14, 182, 16,
    240, 19, 108, 323, 100, 22, 462,
    24, 552, 26, 650, 28, 756, 30,
    870, 32, 992, 34, 1122, 36, 1260,
    38, 1406, 40, 1560, 42, 1722, 44,
    1892, 46, 2070, 48, 2256, 50, 2450,
    52, 2652, 54, 2862, 57, 448, 3135,
    59, 3422, 61, 3660, 63, 3906, 65,
    4160, 67, 4422, 69, 4692, 71, 4970,
    73, 5256, 75, 5550, 77, 5852, 79,
    6162, 81, 6480, 83, 6806, 85, 7140,
    87, 7482, 89, 7832, 900, 92, 8372,
    94, 8742, 96, 9120, 98, 9506, 101,
    2000, 9999, 103, 10506, 105, 10920, 107,
    11342, 1944, 110, 11990, 112, 12432, 114,
    12882, 116, 13340, 118, 13806, 120, 14280,
    122, 14762, 124, 15252, 126, 15750, 128,
    16256, 130, 16770, 133, 1584, 17423, 135,
    18090, 137, 18632, 139, 19182, 141, 19740,
    143, 20306, 145, 20880, 147, 21462, 149,
    22052, 151, 22650, 153, 23256, 155, 23870,
    157, 24492, 159, 25122, 161, 25760, 163,
    26406, 165, 27060, 167, 27722, 169, 28392,
    171, 29070, 173, 29756, 175, 30450, 177,
    31152, 179, 31862, 181, 32580, 2548, 184,
    33672, 186, 34410, 188, 35156, 190, 35910,
    192, 36672, 194, 37442, 196, 38220, 198,
    39006, 200, 39800, 202, 40602, 204, 41412,
    206, 42230, 208, 43056, 210, 43890, 212,
    44732, 214, 45582, 216, 46440, 218, 47306,
    220, 48180, 222, 49062, 224, 49952, 226,
    50850, 228, 51756, 230, 52670, 232, 53592,
    234, 54522, 236, 55460, 238, 56406, 241,
    3840, 57599, 243, 58806, 245, 59780, 247,
    60762, 249, 61752, 251, 62750, 253, 63756,
    255, 64770, 257, 65792, 259, 66822, 261,
    67860, 263, 68906, 265, 69960, 267, 71022,
    269, 72092, 271, 73170, 273, 74256, 275,
    75350, 277, 76452, 279, 77562, 281, 78680,
    283, 79806, 285, 80940, 287, 82082, 289,
    83232, 291, 84390, 293, 85556, 295, 86730,
    297, 87912, 299, 89102, 301, 90300, 303,
    91506, 305, 92720, 307, 93942, 309, 95172,
    311, 96410, 313, 97656, 315, 98910, 317,
    100172, 319, 101442, 321, 102720, 324, 6137,
    104328, 326, 105950, 328, 107256, 330, 108570,
    332, 109892, 334, 111222, 336, 112560, 338,
    113906, 340, 115260, 342, 116622, 344, 117992,
    346, 119370, 348, 120756, 350, 122150, 352,
    123552, 354, 124962, 356, 126380, 358, 127806,
    360, 129240, 362, 130682, 364, 132132, 366,
    133590, 368, 135056, 370, 136530, 372, 138012,
    374, 139502, 376, 141000, 378, 142506, 380,
    144020, 382, 145542, 384, 147072, 386, 148610,
    388, 150156, 390, 151710, 392, 153272, 394,
    154842, 396, 156420, 398, 158006, 400, 159600,
    402, 161202, 404, 162812, 406, 164430, 408,
    166056, 410, 167690, 412, 169332, 414, 170982,
    416, 172640, 418, 174306, 420, 175980, 422,
    177662, 424, 179352, 426, 181050, 428, 182756,
    430, 184470, 432, 186192, 434, 187922, 436,
    189660, 438, 191406, 440, 193160, 442, 194922,
    444, 196692, 446, 198470, 449, 25088, 200703,
    451, 202950, 453, 204756, 455, 206570, 457,
    208392, 459, 210222, 461, 212060, 10164, 464,
    214832, 466, 216690, 468, 218556, 470, 220430,
    472, 222312, 474, 224202, 476, 226100, 478,
    228006, 480, 229920, 482, 231842, 484, 233772,
    486, 235710, 488, 237656, 490, 239610, 492,
    241572, 494, 243542, 496, 245520, 498, 247506,
    500, 249500, 502, 251502, 504, 253512, 506,
    255530, 508, 257556, 510, 259590, 512, 261632,
    514, 263682, 516, 265740, 518, 267806, 520,
    269880, 522, 271962, 524, 274052, 526, 276150,
    528, 278256, 530, 280370, 532, 282492, 534,
    284622, 536, 286760, 538, 288906, 540, 291060,
    542, 293222, 544, 295392, 546, 297570, 548,
    299756, 550, 301950, 553, 13248, 304703, 555,
    307470, 557, 309692, 559, 311922, 561, 314160,
    563, 316406, 565, 318660, 567, 320922, 569,
    323192, 571, 325470, 573, 327756, 575, 330050,
    577, 332352, 579, 334662, 581, 336980, 583,
    339306, 585, 341640, 587, 343982, 589, 346332,
    591, 348690, 593, 351056, 595, 353430, 597,
    355812, 599, 358202 ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem evaluated : states rs 2 [] = true := by decide +kernel

private theorem locate (ys : List ℕ) (k : ℕ) (lo : 2 ≤ k) (hi : k+ys.length ≤ 600)
    (xs : List ℕ) (h : valid xs k) (ok : states ys k xs = true)
    (j : ℕ) (jl : k ≤ j) (ju : j < k+ys.length) :
    (a j * (j*a j)^2, j) ∈ cols ys k := by
  induction ys generalizing k xs with
  | nil => simp at ju; omega
  | cons r ys ih =>
    simp only [states, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [List.length_cons] at hi ju
    obtain ⟨ha,hn⟩ := next_row lo (by omega) h ok.1
    rw [cols,List.mem_cons]
    rcases jl.eq_or_lt with eq | lt
    · subst j
      exact .inl (by rw [ha])
    · exact .inr (ih (k+1) (by omega) (by omega) _ hn ok.2 (by omega) (by omega))

private def orderedBy (x y : ℕ × ℕ) : Prop := x.1 < y.1

private instance : DecidableRel orderedBy := fun x y => inferInstanceAs (Decidable (x.1 < y.1))

private instance : Trans orderedBy orderedBy orderedBy :=
  ⟨fun h u => Nat.lt_trans h u⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem ordered :
    (arrange 40 (cols rs 2)).IsChain orderedBy := by decide +kernel

theorem distinct (i j : ℕ) (li : 2 ≤ i) (hi : i < 600) (lj : 2 ≤ j) (hj : j < 600)
    (eq : a i * (i*a i)^2 = a j * (j*a j)^2) : i = j := by
  have len : rs.length = 598 := by decide +kernel
  have mem := locate rs 2 le_rfl (by omega) [] initial evaluated
  have u := arrange_mem 40 (mem i li (by omega))
  have v := arrange_mem 40 (mem j lj (by omega))
  let rel := fun (x y : ℕ × ℕ) => x.1 = y.1 → x.2 = y.2
  have all := ordered.pairwise
  have fwd : List.Pairwise rel (arrange 40 (cols rs 2)) :=
    all.imp fun {_ _} h bad => False.elim ((Nat.ne_of_lt h) bad)
  have rev : List.Pairwise (flip rel) (arrange 40 (cols rs 2)) :=
    all.imp fun {_ _} h bad => False.elim ((Nat.ne_of_lt h) bad.symm)
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) fwd rev u v eq

end SeedChecks

namespace SeedFinal
open OMA.S_oeis_a381464

theorem product_eq {v q r t d : ℕ} (hq : q = d*(t/r.gcd t)^2)
    (hv : v = d*(r/r.gcd t)^2) : v*t^2 = q*r^2 := by
  calc
    v*t^2 = v*((t/r.gcd t)*r.gcd t)^2 := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right r t)]
    _ = q*((r/r.gcd t)*r.gcd t)^2 := by
      rw [hq, hv, Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc d,
        Nat.mul_assoc d ((t/r.gcd t)^2), Nat.mul_left_comm ((r/r.gcd t)^2)]
    _ = q*r^2 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left r t)]

theorem seed {v q r t d : ℕ} (hv : v ≤ 600) (hv' : 2 ≤ v) (hrt : r < t)
    (hb : a v = t) (hf : st (v-2) v ≠ 0)
    (hq' : q = d*(t/r.gcd t)^2) (he : v = d*(r/r.gcd t)^2) :
    ∃ i : ℕ, 2 ≤ i ∧ i < 600 ∧ a i = v ∧ i*v = t ∧ r < 600*600 ∧
      a i * (i*a i)^2 = q*r^2 := by
  obtain ⟨i, hi, hiv, hai, hav⟩ := SeedSource.forced hv' hf
  have hi' : i < 600 := by omega
  have hit : i*v = t := hav.symm.trans hb
  have hr : r < 600*600 := by
    apply Nat.lt_trans hrt
    rw [← hit]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi' (by omega))
      (Nat.mul_le_mul_left 600 hv)
  have hx : a i * (i*a i)^2 = q*r^2 := by
    rw [hai, hit]
    exact product_eq hq' he
  exact ⟨i, hi, hi', hai, hit, hr, hx⟩

theorem pair
    (inj : ∀ i j : ℕ, 2 ≤ i → i < 600 → 2 ≤ j → j < 600 →
      a i * (i*a i)^2 = a j * (j*a j)^2 → i=j) :
  ∀ v q r t d : ℕ, 300 < v → v ≤ 600 → 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 →
    (st (v-2) v = 0 → a v < v + 3) →
    st (v-2) v ≠ 0 → st (q-2) q ≠ 0 →
    v ≠ d*(r/r.gcd t)^2 := by
  intro v q r t d _ hv hq hqr hrt hv' _ ha _ hb _ _ _ hq' _ hf hg he
  obtain ⟨i, hi, hi', hai, hit, hr, hx⟩ := seed hv hv' hrt hb hf hq' he
  obtain ⟨j, hj, hjq, haj, haq⟩ := SeedSource.forced hq hg
  have hjr : j*q = r := haq.symm.trans ha
  have hj' : j < 600 := by
    by_contra hn
    have hl : 600*600 ≤ j*q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hij := inj i j hi hi' hj hj' (by rw [haj, hjr, hx])
  subst j
  have hvq : v = q := hai.symm.trans haj
  rw [hvq] at hit
  exact hrt.ne (hjr.symm.trans hit)

end SeedFinal

theorem OMA.solution : OMA.R_oeis_a381464_R2_H2_R1_H2_R1_H2_R1.H1 := by
  exact SeedFinal.pair SeedChecks.distinct
