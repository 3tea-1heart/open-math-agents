import OMAStatements.S_oeis_a372916

-- Source: https://github.com/yxchen-leo/record-lattice-triangles (Apache-2.0)
-- Credit: Chen Yanxi (PALOMAR-2026-12-24-000316), formalizing record indices of lattice triangles.
-- Adapted for Lean v4.33.1 and OMA.S_oeis_a372916.main by @laurilehtinen (W2).
-- Original RayData/GridSpec coordinate defs match OMA.S_oeis_a372916 (AlfredMelson, Apache-2.0).

open scoped Classical

section
namespace A372916Box
def raw (n : ℕ) : List (List ℕ) :=
  ((List.range n).flatMap fun i =>
      let p := i + 1
      (List.range (n+1)).flatMap fun q =>
        let g := Nat.gcd p q
        let u := p / g
        let v := q / g
        let d := 2*n / g
        let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
        let b := (v*a+d) / u
        (List.range (n / max u v + 1)).filterMap fun k =>
          let x := a + k*u
          let y := b + k*v
          if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
            some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
          else none)
def table : List ℕ :=
  [0, 0, 2, 4, 9, 10, 25, 22, 38, 49, 56, 56,
   111, 71, 119, 141, 153, 126, 249, 166, 244, 299, 279, 244,
   463, 288, 361, 489, 517, 373, 677, 436, 626, 719, 620, 665,
   1078, 604, 811, 936, 1000, 749, 1444, 842, 1221, 1384, 1173, 1016,
   1871, 1261, 1393, 1597, 1566, 1259, 2328, 1566, 2145, 2065, 1790, 1596,
   2898, 1662, 2111, 3006, 2507, 2017, 3392, 2048, 2688, 3023, 3137, 2296,
   4471, 2388, 2920, 3583, 3497, 3387, 4409, 2842, 4027, 4462, 3575, 3160,
   6210, 3435, 4021, 4644, 5043, 3587, 6523, 4362, 5067, 5401, 4805, 4509,
   7511, 4242, 5985, 7088, 5980, 4602, 7510, 4838, 6512, 7986]
def rayCount (n : ℕ) := (raw n).toFinset.card
def recordList : List ℕ :=
  [0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,72,84,90,96,105]
def StrictRecord (n : ℕ) : Prop := ∀ i < n, rayCount i < rayCount n
end A372916Box
end

namespace OMA.S_oeis_a372916
def RecordConjectures : Prop :=
  IsRecord 5 ∧ priorRecordCount 5 = 4 ∧
    (∀ n, IsRecord n → ((¬ 2 ∣ n ∧ ¬ 3 ∣ n) ↔ n = 5)) ∧
    (∀ n, IsRecord n → 32 ≤ priorRecordCount n → 6 ∣ n)
def StrictComparison : Prop :=
  ∀ n, 106 ≤ n → ¬ 6 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m
end OMA.S_oeis_a372916

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
variable {n : ℕ}
theorem side_identity {p q r : GridPoint n} (ha : twiceArea p q r = 2*n) :
    let x := squaredLength p q
    let y := squaredLength p r
    let z := squaredLength q r
    2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2 := by
  let x := squaredLength p q
  let y := squaredLength p r
  let z := squaredLength q r
  have h : 2*(x*y+x*z+y*z) = x^2+y^2+z^2+4*(twiceArea p q r)^2 := by
    apply Int.ofNat_inj.mp
    simp only [x,y,z,squaredLength,twiceArea, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Int.natAbs_sq]
    ring
  rw [ha] at h
  change 2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2
  nlinarith only [h]
theorem even_of_square {x : ℕ} (h : 2 ∣ x^2) : 2 ∣ x :=
  Nat.prime_two.dvd_of_dvd_pow h
theorem iso_factors {t b : ℕ} (hn : 0 < n)
    (h : 4*t*b = b^2+16*n^2) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i*j = n^2 ∧ b = 4*i ∧ t = i+j := by
  have hb : 2 ∣ b^2 := by
    rw [mul_assoc] at h
    omega
  obtain ⟨c,rfl⟩ := even_of_square hb
  have hc : 2*t*c = c^2+4*n^2 := by nlinarith only [h]
  have hcc : 2 ∣ c^2 := by
    rw [mul_assoc] at hc
    omega
  obtain ⟨i,rfl⟩ := even_of_square hcc
  have hi : i*t = i^2+n^2 := by nlinarith only [hc]
  have hn2 : 0 < n^2 := by positivity
  have hit : i < t := by
    by_contra! he
    nlinarith only [hi,hn2,Nat.mul_le_mul_left i he]
  have hi0 : 0 < i := by
    by_contra! hz
    rw [show i = 0 by omega] at hi
    simp at hi
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hit.le
  refine ⟨i,j,hi0,by omega,?_,by omega,hj⟩
  rw [hj] at hi
  nlinarith only [hi]
theorem not_three_times_square (n : ℕ) (hn : 0 < n) (i : ℕ) :
    n^2 ≠ 3*i^2 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro h
    have hi : 0 < i := by
      by_contra! he
      rw [show i = 0 by omega] at h
      simp at h
      omega
    have lt : i < n := by
      by_contra! he
      nlinarith only [h,Nat.pow_le_pow_left he 2,show 0 < i^2 by positivity]
    have hd : 3 ∣ n^2 := ⟨i^2,h⟩
    obtain ⟨k,hk⟩ := Nat.prime_three.dvd_of_dvd_pow hd
    apply ih i lt hi k
    rw [hk] at h
    nlinarith only [h]
theorem unequal_base {t b : ℕ} (hn : 0 < n) (h : 4*t*b = b^2+16*n^2) : b ≠ t := by
  obtain ⟨i,j,_,_,hij,hb,ht⟩ := iso_factors hn h
  intro he
  have hj : j = 3*i := by omega
  apply not_three_times_square n hn i
  rw [← hij,hj]
  ring
theorem no_equilateral {p q r : GridPoint n} (hn : 0 < n)
    (ha : twiceArea p q r = 2*n)
    (he : squaredLength p q = squaredLength p r) :
    squaredLength q r ≠ squaredLength p q := by
  apply unequal_base hn
  have h := side_identity ha
  dsimp only at h
  rw [← he] at h
  nlinarith only [h]
theorem divisor_cap (hn : 0 < n) : (n^2).divisors.card ≤ 2*n-1 := by
  let f (i : ℕ) := n^2/i
  have h : (n^2).divisors ⊆ Finset.Icc 1 n ∪ (Finset.Ico 1 n).image f := by
    intro i hi
    obtain ⟨hd,hn'⟩ := Nat.mem_divisors.mp hi
    have hi' : 0 < i := Nat.pos_of_dvd_of_pos hd (by positivity)
    rw [Finset.mem_union]
    by_cases hl : i ≤ n
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hi',hl⟩)
    right
    refine Finset.mem_image.mpr ⟨n^2/i, Finset.mem_Ico.mpr ⟨?_,?_⟩,Nat.div_div_self hd hn'⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hi'
    · rw [Nat.div_lt_iff_lt_mul hi']
      nlinarith only [Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hl) hn]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  apply (Nat.add_le_add_left (Finset.card_image_le) _).trans
  rw [Nat.card_Icc,Nat.card_Ico]
  omega
end LatticeTriangles
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
variable {n i : ℕ}
def classes (n : ℕ) : Finset (List ℕ) :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  (triples.filter fun s => 0 < n ∧ twiceArea s.1 s.2.1 s.2.2 = 2*n).image
    fun s => triangleSignature s.1 s.2.1 s.2.2
def isosceles (n : ℕ) : Finset (List ℕ) :=
  (classes n).filter fun l => ¬ l.Nodup
def isoSides (n i : ℕ) : List ℕ :=
  let t := i + n^2/i
  [t,t,4*i].mergeSort (· ≤ ·)
def normDivisors (n : ℕ) : Finset ℕ :=
  (n^2).divisors.filter fun i => ∃ x y : ℕ, i = x^2 + y^2
theorem cancel_square {t a : ℕ} (ha : 0 < a)
    (h : ∃ x y : ℕ, a^2*t = x^2+y^2) :
    ∃ x y : ℕ, t = x^2+y^2 := by
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro p hp hp3
  have ht := (Nat.mem_primeFactors.mp hp).2.2
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hd : t ∣ a^2*t := dvd_mul_left _ _
  have hh := h p (Nat.primeFactors_mono hd (by positivity) hp) hp3
  rw [padicValNat.mul (show a^2 ≠ 0 by positivity) ht, padicValNat.pow] at hh
  simpa [Nat.even_add] using hh
theorem split_norm (hi : i ∈ normDivisors n) :
    ∃ a b x y : ℕ, 0 < a ∧ 0 < b ∧
      i = a^2*(x^2+y^2) ∧ n = a*b*(x^2+y^2) := by
  obtain ⟨hid,hs⟩ := Finset.mem_filter.mp hi
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hid
  have hip := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  have hn' : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
  let g := i.gcd n
  let a := i/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hip
  have e : g*a = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left i n)
  have f : g*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right i n)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hip (Nat.gcd_dvd_left i n)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn' (Nat.gcd_dvd_right i n)) hg
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have h1 : g*a ∣ g*(g*b^2) := by
    rw [e,← mul_assoc,← pow_two,← mul_pow,f]
    exact hd
  have h2 : a ∣ g*b^2 := Nat.dvd_of_mul_dvd_mul_left hg h1
  obtain ⟨t,ht⟩ := (hc.pow_right 2).dvd_of_dvd_mul_right h2
  have h3 : i = a^2*t := by rw [← e,ht]; ring
  have h4 : n = a*b*t := by rw [← f,ht]; ring
  rw [h3] at hs
  obtain ⟨x,y,hxy⟩ := cancel_square ha hs
  exact ⟨a,b,x,y,ha,hb,hxy ▸ h3,hxy ▸ h4⟩
end LatticeTriangles
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
variable {n i : ℕ}
theorem span {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℕ) :
    a*x+b*y ≤ a*b*(x^2+y^2) := by
  have hx : x ≤ x^2 := by nlinarith
  have hy : y ≤ y^2 := by nlinarith
  rw [mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul (by nlinarith) hx)
    (Nat.mul_le_mul (by nlinarith) hy)
theorem half_span {a b x y : ℕ} (hb : 0 < b) (hj : 1 < b^2*(x^2+y^2)) :
    2*(a*x) ≤ a*b*(x^2+y^2) := by
  suffices h : 2*x ≤ b*(x^2+y^2) by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left a h
  have h : x^2+y^2 ≤ b*(x^2+y^2) := by
    simpa using Nat.mul_le_mul_right (x^2+y^2) hb
  by_cases hx : x = 1
  · subst x
    by_cases hy : y = 0
    · subst y
      norm_num at hj ⊢
      by_contra! h'
      rw [show b = 1 by omega] at hj
      omega
    have : 0 < y^2 := pow_pos (Nat.pos_of_ne_zero hy) _
    omega
  have : 2*x ≤ x^2 := by
    rcases show x = 0 ∨ 2 ≤ x by omega with h0|h0
    · simp [h0]
    · nlinarith
  omega
theorem place {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : n = a*b*(x^2+y^2)) (hj : 1 < b^2*(x^2+y^2)) :
    ∃ p q r : GridPoint n, twiceArea p q r = 2*n ∧
      squaredLength p q = a^2*(x^2+y^2)+b^2*(x^2+y^2) ∧
      squaredLength p r = a^2*(x^2+y^2)+b^2*(x^2+y^2) ∧
      squaredLength q r = 4*(a^2*(x^2+y^2)) := by
  let h := max (a*x) (b*y)
  have hx : 2*(a*x) ≤ n := hn.symm ▸ half_span hb hj
  have hy : 2*(a*y) ≤ n := by
    rw [hn,add_comm (x^2)]
    exact half_span hb (by rw [add_comm (y^2)]; exact hj)
  have h₁ : a*x+b*y ≤ n := hn.symm ▸ span ha hb x y
  have h₂ : a*y+b*x ≤ n := by rw [hn,add_comm (x^2)]; exact span ha hb y x
  have h₃ : a*x ≤ h := le_max_left _ _
  have h₄ : b*y ≤ h := le_max_right _ _
  have hh : h+a*x ≤ n := by unfold h; omega
  let p : GridPoint n := (⟨h-b*y,by omega⟩,⟨a*y+b*x,by omega⟩)
  let q : GridPoint n := (⟨h-a*x,by omega⟩,⟨0,by omega⟩)
  let r : GridPoint n := (⟨h+a*x,by omega⟩,⟨2*(a*y),by omega⟩)
  refine ⟨p,q,r,?_,?_,?_,?_⟩
  · unfold twiceArea
    dsimp only [p,q,r]
    rw [Int.ofNat_sub h₄,Int.ofNat_sub h₃]
    have e : (↑h - ↑(a*x) - (↑h - ↑(b*y))) * ((↑(2*(a*y)) : ℤ) - ↑(a*y+b*x)) -
        ((↑(0:ℕ) : ℤ) - ↑(a*y+b*x)) * (↑(h+a*x) - (↑h - ↑(b*y))) = (↑(2*n) : ℤ) := by
      rw [hn]
      push_cast
      ring
    rw [e, Int.natAbs_natCast]
  all_goals
    apply Int.ofNat_inj.mp
    simp only [squaredLength,p,q,r, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq,
      Int.ofNat_sub h₄,Int.ofNat_sub h₃]
    push_cast
    ring
theorem realize_norm (hi : i ∈ normDivisors n) (hne : i ≠ n^2) :
    isoSides n i ∈ isosceles n := by
  obtain ⟨a,b,x,y,ha,hb,hi',hn⟩ := split_norm hi
  have hne0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).2
  have hp : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hne0
  have hi0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hi).1).1
    (show 0 < n^2 by positivity)
  have hm : n^2 = i*(b^2*(x^2+y^2)) := by rw [hn,hi']; ring
  have hj : 1 < b^2*(x^2+y^2) := by
    by_contra! h
    rcases show b^2*(x^2+y^2) = 0 ∨ b^2*(x^2+y^2) = 1 by omega with h|h
    · rw [h,mul_zero] at hm
      exact hne0 hm
    · rw [h,mul_one] at hm
      exact hne hm.symm
  obtain ⟨p,q,r,harea,hx,hy,hz⟩ := place ha hb hn hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,q,r),?_,?_⟩,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,harea⟩
  · change triangleSignature p q r = isoSides n i
    dsimp only [isoSides, triangleSignature]
    rw [Nat.div_eq_of_eq_mul_right hi0 hm,hi',hx,hy,hz]
  · unfold isoSides
    dsimp only
    rw [(List.mergeSort_perm _ _).nodup_iff]
    simp
end LatticeTriangles
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
variable {n : ℕ}
theorem sorted {l r : List ℕ} (h : l.Perm r) :
    l.mergeSort (· ≤ ·) = r.mergeSort (· ≤ ·) := by
  have hs (v : List ℕ) : (v.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by simp; omega) (by simp; omega) v
  apply List.Perm.eq_of_pairwise' (hs l) (hs r)
  exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
theorem length_facts (p q : GridPoint n) :
    squaredLength p q ≤ 2*n^2 ∧ ∃ x y : ℕ, squaredLength p q = x^2+y^2 := by
  unfold squaredLength
  refine ⟨?_,_,_,rfl⟩
  have h₁ : ((p.1.val:ℤ)-q.1.val).natAbs ≤ n := by omega
  have h₂ : ((p.2.val:ℤ)-q.2.val).natAbs ≤ n := by omega
  rw [two_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_left h₁ 2) (Nat.pow_le_pow_left h₂ 2)
theorem to_divisor {t b : ℕ} (hn : 0 < n) (h : 4*t*b = b^2+16*n^2)
    (hf : b ≤ 2*n^2 ∧ ∃ x y : ℕ, b = x^2+y^2) :
    ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = [t,t,b].mergeSort (· ≤ ·) := by
  obtain ⟨i,j,hi,_,hij,hb,ht⟩ := iso_factors hn h
  have hd : i ∈ (n^2).divisors := Nat.mem_divisors.mpr ⟨⟨j,hij.symm⟩,by positivity⟩
  have hh : 0 < n^2 := by positivity
  obtain ⟨hb',hs⟩ := hf
  have hnorm : ∃ x y : ℕ, i = x^2+y^2 := by
    apply cancel_square (show 0 < 2 by decide)
    rw [show 2^2*i = b by omega]
    exact hs
  refine ⟨i,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hd,hnorm⟩⟩,?_⟩
  dsimp only [isoSides]
  rw [Nat.div_eq_of_eq_mul_right hi hij.symm,← hb,← ht]
theorem iso_param {l : List ℕ} (hl : l ∈ isosceles n) :
    ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = l := by
  obtain ⟨hm,hdup⟩ := Finset.mem_filter.mp hl
  obtain ⟨⟨p,q,r⟩,hp,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hn,ha⟩ := (Finset.mem_filter.mp hp).2
  change 0 < n at hn
  change twiceArea p q r = 2*n at ha
  let x := squaredLength p q
  let y := squaredLength p r
  let z := squaredLength q r
  change ¬ ([x,y,z].mergeSort (· ≤ ·)).Nodup at hdup
  rw [(List.mergeSort_perm _ _).nodup_iff] at hdup
  change ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = [x,y,z].mergeSort (· ≤ ·)
  have h : 2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2 := side_identity ha
  by_cases he : x = y
  · rw [← he] at h ⊢
    exact to_divisor hn (by nlinarith only [h]) (length_facts q r)
  by_cases hf : x = z
  · rw [← hf] at h ⊢
    rw [sorted (List.Perm.cons x (List.Perm.swap x y []))]
    exact to_divisor hn (by nlinarith only [h]) (length_facts p r)
  have hg : y = z := by
    by_contra hne
    exact hdup (by simp [he,hf,hne])
  rw [← hg] at h ⊢
  have hp : [x,y,y].Perm [y,y,x] :=
    (List.Perm.swap y x [y]).trans (List.Perm.cons y (List.Perm.swap y x []))
  rw [sorted hp]
  exact to_divisor hn (by nlinarith only [h]) (length_facts p q)
theorem iso_injective (n : ℕ) : Function.Injective (isoSides n) := by
  intro i j h
  let u := i + n^2/i
  let v := j + n^2/j
  have hp : [u,u,4*i].Perm [v,v,4*j] := by
    apply (List.mergeSort_perm _ _).symm.trans
    rw [show ([u,u,4*i].mergeSort (· ≤ ·)) = [v,v,4*j].mergeSort (· ≤ ·) from h]
    exact List.mergeSort_perm _ _
  have h1 := hp.count_eq u
  have huv : u = v := by
    by_contra hne
    by_cases he : 4*i = u <;> by_cases hf : 4*j = u <;>
      simp [he,hf,Ne.symm hne] at h1
  have h2 := hp.sum_eq
  simp only [List.sum_cons,List.sum_nil] at h2
  omega
theorem iso_image (n : ℕ) :
    isosceles n = ((normDivisors n).erase (n^2)).image (isoSides n) := by
  ext l
  constructor
  · intro h
    exact Finset.mem_image.mpr (iso_param h)
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact realize_norm hmem hne
theorem iso_count (hn : 0 < n) : (isosceles n).card + 1 = (normDivisors n).card := by
  have h : n^2 ∈ normDivisors n :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by positivity⟩,n,0,by simp⟩
  rw [iso_image,Finset.card_image_of_injective _ (iso_injective n)]
  exact Finset.card_erase_add_one h
theorem iso_bound (hn : 0 < n) :
    (isosceles n).card + 1 ≤ (n^2).divisors.card ∧ (n^2).divisors.card ≤ 2*n-1 := by
  rw [iso_count hn]
  exact ⟨Finset.card_filter_le _ _, divisor_cap hn⟩
end LatticeTriangles
end

section
namespace LatticeTriangles
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
variable {m n p : ℕ}
def indicator : ArithmeticFunction ℕ :=
  ⟨fun k => if k ≠ 0 ∧ ∃ x y : ℕ, k = x^2 + y^2 then 1 else 0, by simp⟩
theorem indicator_eq (k : ℕ) :
    indicator k = if k ≠ 0 ∧ ∃ x y : ℕ, k = x^2 + y^2 then 1 else 0 := rfl
theorem norm_factor (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n)
    (h : ∃ x y : ℕ, m*n = x^2+y^2) : ∃ x y : ℕ, m = x^2+y^2 := by
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq hq3
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  let _ : Fact q.Prime := ⟨hp⟩
  have he : ¬ q ∣ n := by
    intro hdn
    exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd hdn)
  have hh := h q (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hd n,mul_ne_zero hm hn⟩) hq3
  rw [padicValNat.mul hm hn, padicValNat.eq_zero_of_not_dvd he,add_zero] at hh
  exact hh
theorem indicator_mul : indicator.IsMultiplicative := by
  constructor
  · rw [indicator_eq,if_pos ⟨one_ne_zero,1,0,by norm_num⟩]
  intro m n hc
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have h : (∃ x y : ℕ, m*n = x^2+y^2) ↔
      (∃ x y : ℕ, m = x^2+y^2) ∧ ∃ x y : ℕ, n = x^2+y^2 := by
    constructor
    · intro h
      exact ⟨norm_factor hm hn hc h, norm_factor hn hm hc.symm (mul_comm m n ▸ h)⟩
    · rintro ⟨⟨x,y,hx⟩,⟨z,w,hz⟩⟩
      exact Nat.sq_add_sq_mul hx hz
  simp only [indicator_eq,hm,hn,mul_ne_zero hm hn, ne_eq, not_false_eq_true, true_and,h]
  split_ifs <;> simp_all
theorem prime_indicator (hp : p.Prime) (k : ℕ) :
    indicator (p^k) = if p%4 = 3 then (if Even k then 1 else 0) else 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hk : k = 0
  · simp [hk,indicator_mul.1]
  rw [indicator_eq,if_congr (show (p^k ≠ 0 ∧ ∃ x y : ℕ, p^k = x^2+y^2) ↔
      (p%4 = 3 → Even k) by
    rw [and_iff_right (pow_ne_zero _ hp.ne_zero),Nat.eq_sq_add_sq_iff,
      Nat.primeFactors_prime_pow hk hp]
    simp [padicValNat.pow,padicValNat_self]) rfl rfl]
  by_cases h : p%4 = 3 <;> simp [h]
theorem prime_count (hp : p.Prime) (e : ℕ) :
    (ζ * indicator) (p^(2*e)) = if p%4 = 3 then e+1 else 2*e+1 := by
  rw [zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  simp_rw [prime_indicator hp]
  by_cases h : p%4 = 3
  · simp only [h, ite_true]
    induction e with
    | zero => decide
    | succ e ih =>
       rw [show 2*(e+1)+1 = 2*e+1+1+1 by omega,sum_range_succ,sum_range_succ,ih]
       simp [Nat.even_add]
  · simp [h]
def normFactor (p e : ℕ) : ℕ := if p%4 = 3 then e+1 else 2*e+1
theorem norm_product (hn : 0 < n) :
    (normDivisors n).card = ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by
  have h : (normDivisors n).card = (ζ * indicator) (n^2) := by
    rw [zeta_mul_apply,normDivisors,← Nat.cast_id (Finset.card _),← sum_boole]
    refine sum_congr rfl fun k hk => ?_
    simp only [indicator_eq,and_iff_right (Nat.pos_of_mem_divisors hk).ne']
  rw [h,(isMultiplicative_zeta.mul indicator_mul).multiplicative_factorization _
    (by positivity : n^2 ≠ 0)]
  refine prod_congr ((n^2).support_factorization.trans (Nat.primeFactors_pow n (by decide : 2 ≠ 0)))
    fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact prime_count pp _
theorem iso_product (hn : 0 < n) :
    (isosceles n).card + 1 = ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) :=
  (iso_count hn).trans (norm_product hn)
end LatticeTriangles
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916 Finset
variable {n : ℕ}
theorem divisor_lower (hn : 0 < n) : n.divisors.card ≤ (isosceles n).card + 1 := by
  rw [iso_count hn]
  have h : n.divisors.image (fun k => k^2) ⊆ normDivisors n := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨pow_dvd_pow_of_dvd (Nat.mem_divisors.mp hk).1 2,by positivity⟩,k,0,by simp⟩
  have hi : Function.Injective (fun k : ℕ => k^2) :=
    fun _ _ h => (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h
  simpa only [card_image_of_injective _ hi] using card_le_card h
theorem divisor_equality (hn : 0 < n) :
    (isosceles n).card + 1 = (n^2).divisors.card ↔
      ∀ p ∈ n.primeFactors, p%4 ≠ 3 := by
  rw [iso_count hn]
  constructor
  · intro he p hp heq
    have h : normDivisors n = (n^2).divisors :=
      eq_of_subset_of_card_le (filter_subset _ _) he.ge
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ∈ normDivisors n := by
      rw [h]
      exact Nat.mem_divisors.mpr ⟨dvd_pow hpd (by decide : 2 ≠ 0),by positivity⟩
    have hv := Nat.eq_sq_add_sq_iff.mp (mem_filter.mp hp2).2 p
      (Nat.mem_primeFactors.mpr ⟨hp',dvd_refl _,hp'.ne_zero⟩) heq
    let _ : Fact p.Prime := ⟨hp'⟩
    rw [padicValNat_self] at hv
    simp at hv
  · intro h
    apply congrArg Finset.card
    apply filter_true_of_mem
    intro i hi
    rw [Nat.eq_sq_add_sq_iff]
    intro p hp he
    have hp' := Nat.primeFactors_mono (Nat.mem_divisors.mp hi).1
      (by positivity : n^2 ≠ 0) hp
    rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)] at hp'
    exact (h p hp' he).elim
def oriented (n : ℕ) : ℕ :=
  (classes n).card + ((classes n).filter fun l => l.Nodup).card
theorem grid_card (n : ℕ) : (classes n).card = triangleCount n := by
  unfold classes triangleCount
  apply congrArg Finset.card
  apply Finset.ext
  intro l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
theorem exact_orientation (n : ℕ) :
    oriented n + (isosceles n).card = 2*triangleCount n := by
  rw [← grid_card n]
  unfold oriented
  unfold isosceles
  rw [add_assoc,card_filter_add_card_filter_not,two_mul]
theorem count_with_product (hn : 0 < n) :
    2*triangleCount n + 1 = oriented n +
      ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by
  rw [← exact_orientation n,add_assoc,iso_product hn]
end LatticeTriangles
end

section
namespace LatticeTriangles.Marks
open Finset OMA.S_oeis_a372916
abbrev Label := ℕ × ℕ × ℕ
def charged (l : Label) : Prop := l.2.1 ≤ l.1 ∧ l.2.2 < l.1
def signature (l : Label) := [l.1,l.2.1,l.2.2].mergeSort (· ≤ ·)
def down : List ℕ → Label
  | [a,b,c] => (c,b,a)
  | _ => (0,0,0)
def up : List ℕ → Label
  | [a,b,c] => (c,a,b)
  | _ => (0,0,0)
def orientedLabels (n : ℕ) : Finset Label :=
  (classes n).image down ∪ ((classes n).filter fun l => l.Nodup).image up
variable {n a b c : ℕ} {l : List ℕ}
theorem sorted_sides (l : List ℕ) : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l
theorem sort_iff (h : a ≤ b) (h' : b ≤ c) :
    l.mergeSort (· ≤ ·) = [a,b,c] ↔ l.Perm [a,b,c] := by
  constructor
  · intro e
    rw [← e]
    exact (List.mergeSort_perm _ _).symm
  · intro e
    apply List.Perm.eq_of_pairwise' (sorted_sides l) (by simp [h,h',h.trans h'])
    exact (List.mergeSort_perm _ _).trans e
theorem class_list (hl : l ∈ classes n) :
    ∃ a b c, l = [a,b,c] ∧ a ≤ b ∧ b ≤ c ∧ a < c := by
  obtain ⟨⟨p,q,r⟩,hp,rfl⟩ := mem_image.mp hl
  obtain ⟨hn,ha⟩ := (mem_filter.mp hp).2
  let t := [squaredLength p q,squaredLength p r,squaredLength q r]
  have hlen : (t.mergeSort (· ≤ ·)).length = 3 := (List.mergeSort_perm _ _).length_eq
  have hs := sorted_sides t
  have he : (t.mergeSort (· ≤ ·)).Perm t := List.mergeSort_perm _ _
  change ∃ a b c, t.mergeSort (· ≤ ·) = [a,b,c] ∧ _
  generalize t.mergeSort (· ≤ ·) = s at *
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, s = [a,b,c] := by
    match s with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
  simp at hs
  refine ⟨a,b,c,rfl,by omega,by omega,?_⟩
  by_contra! h
  have same (x : ℕ) (hx : x ∈ t) : x = a := by
    have hh := he.mem_iff.mpr hx
    simp at hh
    omega
  have h₁ := same (squaredLength p q) (by simp [t])
  have h₂ := same (squaredLength p r) (by simp [t])
  have h₃ := same (squaredLength q r) (by simp [t])
  exact no_equilateral hn ha (h₁.trans h₂.symm) (h₃.trans h₁.symm)
theorem down_signature (hl : l ∈ classes n) :
    signature (down l) = l ∧ charged (down l) := by
  obtain ⟨a,b,c,rfl,h,h',h''⟩ := class_list hl
  refine ⟨(sort_iff h h').mpr ?_,h',h''⟩
  exact List.reverse_perm [a,b,c]
theorem up_signature (hl : l ∈ (classes n).filter fun r => r.Nodup) :
    signature (up l) = l ∧ charged (up l) := by
  obtain ⟨hm,hnd⟩ := mem_filter.mp hl
  obtain ⟨a,b,c,rfl,h,h',h''⟩ := class_list hm
  simp at hnd
  refine ⟨(sort_iff h h').mpr ?_,h''.le,by dsimp [up]; omega⟩
  exact List.perm_append_comm (l₁ := [c]) (l₂ := [a,b])
theorem card_orientedLabels (n : ℕ) : (orientedLabels n).card = oriented n := by
  have hd : Set.InjOn down (classes n : Set (List ℕ)) :=
    fun l hl r hr eq => (down_signature hl).1.symm.trans
      ((congrArg signature eq).trans (down_signature hr).1)
  have hu : Set.InjOn up (↑((classes n).filter fun r => r.Nodup) : Set (List ℕ)) :=
    fun l hl r hr eq => (up_signature hl).1.symm.trans
      ((congrArg signature eq).trans (up_signature hr).1)
  have hdu : Disjoint ((classes n).image down)
      (((classes n).filter fun l => l.Nodup).image up) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    obtain ⟨r,hr,e⟩ := mem_image.mp ht'
    have h : r = l := (up_signature hr).1.symm.trans
      ((congrArg signature e).trans (down_signature hl).1)
    subst r
    have hn := (mem_filter.mp hr).2
    obtain ⟨a,b,c,rfl,_,_,_⟩ := class_list hl
    simp [up,down] at e
    simp [e.1] at hn
  rw [orientedLabels,card_union_of_disjoint hdu,card_image_of_injOn hd,
    card_image_of_injOn hu,oriented]
theorem label_iff {t : Label} :
    t ∈ orientedLabels n ↔ signature t ∈ classes n ∧ charged t := by
  rw [orientedLabels,mem_union]
  constructor
  · rintro (hd|hu)
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
      exact ⟨(down_signature hl).1.symm ▸ hl,(down_signature hl).2⟩
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
      exact ⟨(up_signature hl).1.symm ▸ (mem_filter.mp hl).1,(up_signature hl).2⟩
  · rcases t with ⟨s,y,z⟩
    rintro ⟨h,hy,hz⟩
    dsimp only at hy hz
    by_cases h' : z ≤ y
    · have he : signature (s,y,z) = [z,y,s] :=
        (sort_iff h' hy).mpr (List.reverse_perm [z,y,s])
      exact Or.inl (mem_image.mpr ⟨_,he ▸ h,rfl⟩)
    · have he : signature (s,y,z) = [y,z,s] :=
        (sort_iff (by omega : y ≤ z) hz.le).mpr (List.perm_append_comm (l₁ := [s]) (l₂ := [y,z]))
      apply Or.inr
      refine mem_image.mpr ⟨[y,z,s],mem_filter.mpr ⟨he ▸ h,?_⟩,rfl⟩
      simp
      omega
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset OMA.S_oeis_a372916
variable {n a b c s t u : ℕ}
def Realizes (n a b c : ℕ) : Prop :=
  ∃ p q r : GridPoint n, twiceArea p q r = 2*n ∧
    squaredLength p q = a ∧ squaredLength p r = b ∧ squaredLength q r = c
theorem length_comm (p q : GridPoint n) : squaredLength p q = squaredLength q p := by
  unfold squaredLength
  have diff (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by omega
  rw [diff p.1.val q.1.val,diff p.2.val q.2.val]
theorem Realizes.left (h : Realizes n a b c) : Realizes n b a c := by
  obtain ⟨p,q,r,hd,rfl,rfl,rfl⟩ := h
  refine ⟨p,r,q,?_,rfl,rfl,length_comm _ _⟩
  unfold twiceArea at *
  rw [← hd,← Int.natAbs_neg]
  congr 1
  ring
theorem Realizes.right (h : Realizes n a b c) : Realizes n a c b := by
  obtain ⟨p,q,r,hd,rfl,rfl,rfl⟩ := h
  refine ⟨q,p,r,?_,length_comm _ _,rfl,rfl⟩
  unfold twiceArea at *
  rw [← hd,← Int.natAbs_neg]
  congr 1
  ring
theorem Realizes.tail (h : Realizes n a b c) (p : [b,c].Perm [t,u]) :
    Realizes n a t u := by
  have ht : t ∈ [b,c] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · have eq := p.cons_inv
    simp at eq
    exact eq ▸ h
  · have ps : [t,b].Perm [b,t] := List.Perm.swap _ _ _
    have eq := (ps.trans p).cons_inv
    simp at eq
    exact eq ▸ h.right
theorem Realizes.permute (h : Realizes n a b c) (p : [a,b,c].Perm [s,t,u]) :
    Realizes n s t u := by
  have hs : s ∈ [a,b,c] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact h.tail p.cons_inv
  · have ps : [s,a,c].Perm [a,s,c] := List.Perm.swap _ _ _
    exact h.left.tail (ps.trans p).cons_inv
  · have ps : [s,a,b].Perm [a,b,s] :=
      List.perm_append_comm (l₁ := [s]) (l₂ := [a,b])
    exact h.right.left.tail (ps.trans p).cons_inv
theorem signature_iff (hn : 0 < n) :
    signature (s,t,u) ∈ classes n ↔ Realizes n s t u := by
  constructor
  · intro hs
    obtain ⟨⟨p,q,r⟩,h,e⟩ := mem_image.mp hs
    have h₀ : Realizes n (squaredLength p q) (squaredLength p r) (squaredLength q r) :=
      ⟨p,q,r,(mem_filter.mp h).2.2,rfl,rfl,rfl⟩
    apply h₀.permute
    change (triangleSignature p q r) = signature (s,t,u) at e
    have h₁ : (triangleSignature p q r).Perm
        [squaredLength p q,squaredLength p r,squaredLength q r] := List.mergeSort_perm _ _
    rw [e] at h₁
    exact h₁.symm.trans (List.mergeSort_perm _ _)
  · rintro ⟨p,q,r,ha,rfl,rfl,rfl⟩
    exact mem_image.mpr ⟨(p,q,r),mem_filter.mpr ⟨mem_univ _,hn,ha⟩,rfl⟩
theorem realized_iff (hn : 0 < n) :
    (s,t,u) ∈ orientedLabels n ↔ Realizes n s t u ∧ t ≤ s ∧ u < s := by
  rw [label_iff,signature_iff hn]; rfl
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles
theorem short_coefficients {s t r a b : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hrv : 2*r ≤ s) (hrw : 2*r ≤ t)
    (h : a^2*s + 2*a*b*r + b^2*t ≤ s) :
    a = 0 ∨ ((a = 1 ∨ a = -1) ∧ (b = 0 ∨ (b = -a ∧ t = 2*r))) := by
  have disc : 3*s*t ≤ 4*(s*t-r^2) := by
    nlinarith [mul_le_mul hrv hrw (by omega) (by omega)]
  have aux : a^2*(s*t-r^2) + (a*r+b*t)^2 ≤ s*t := by
    nlinarith only [mul_le_mul_of_nonneg_right h ht.le]
  have ha : a^2 < 4 := by
    by_contra! bad
    have hp : 0 < s*t := mul_pos hs ht
    have hdisc : 0 ≤ s*t-r^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right bad hdisc, aux, disc, hp, sq_nonneg (a*r+b*t)]
  by_cases h0 : a = 0
  · exact Or.inl h0
  have ha' : a = 1 ∨ a = -1 := by
    by_contra! hu
    have hx : a ≤ -2 ∨ 2 ≤ a := by omega
    rcases hx with hx | hx <;> nlinarith
  refine Or.inr ⟨ha', ?_⟩
  by_cases hb : b = 0
  · exact Or.inl hb
  have hab : 2*a*b*r + b^2*t ≤ 0 := by
    rcases ha' with ha' | ha' <;> subst a <;> nlinarith
  have hbb : b^2*t ≤ b^2*(2*r) := by
    have hm : 0 ≤ (b^2+a*b)*(2*r) := by
      apply mul_nonneg _ (by omega)
      rcases ha' with ha' | ha' <;> rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with hb'|hb' <;>
        subst a <;> nlinarith
    nlinarith only [hm,hab]
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have htr : t = 2*r := le_antisymm (le_of_mul_le_mul_left hbb hb2) hrw
  have hz : (b^2 + a*b)*t ≤ 0 := by
    rw [htr]
    nlinarith only [hab, show b^2*t = b^2*(2*r) by rw [htr]]
  have hp : b^2 + a*b ≤ 0 := by
    by_contra! hp
    exact (not_lt.mpr hz) (mul_pos hp ht)
  refine Or.inr ⟨?_,htr⟩
  rcases ha' with ha' | ha' <;> subst a
  · have : -1 ≤ b ∧ b ≤ 0 := by constructor <;> by_contra! hk <;> nlinarith
    omega
  · have : 0 ≤ b ∧ b ≤ 1 := by constructor <;> by_contra! hk <;> nlinarith
    omega
theorem projection_interval {s t r : ℤ} (ht : 0 < t)
    (h₁ : t ≤ s) (h₂ : s+t-2*r ≤ s) (hp : 0 < s+t-2*r) :
    0 < r ∧ r < s := by omega
theorem thin_lengths {n s t r : ℤ} (hn : 3 ≤ n)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r) (hrv : 2*r ≤ s)
    (hd : s*t-r^2 = 4*n^2) (hl : n^2 < t)
    (hxy : ∃ x y : ℤ, s = x^2+y^2) : s = 1 ∨ s = 2 ∨ s = 4 := by
  have hr2 : 4*r^2 ≤ s*t := by
    nlinarith [mul_le_mul hrv (show 2*r ≤ t by omega) (by omega) (by omega)]
  have h5 : s ≤ 5 := by
    by_contra! h
    have sub : 6*n^2 ≤ s*t := mul_le_mul (by omega) hl.le (sq_nonneg _) hs.le
    nlinarith only [hd,hr2,sub,show 0 < n^2 by positivity]
  have h4 : s ≤ 4 := by
    by_contra! h
    have : s = 5 := by omega
    subst s
    have hx : r ≤ 2 := by omega
    nlinarith
  obtain ⟨x,y,hxy⟩ := hxy
  have hx : 0 ≤ x^2 := sq_nonneg _
  have hy : 0 ≤ y^2 := sq_nonneg _
  have check (u : ℤ) (hu : u^2 ≤ 3) : u^2 ≤ 1 := by
    by_contra! bad
    by_cases hu' : u ≤ -2
    · nlinarith
    by_cases hu'' : u ≥ 2
    · nlinarith
    have : u = -1 ∨ u = 0 ∨ u = 1 := by omega
    rcases this with h|h|h <;> subst u <;> norm_num at bad
  by_cases h : s = 3
  · have hx' := check x (by omega)
    have hy' := check y (by omega)
    omega
  · omega
end LatticeTriangles
end

section
namespace LatticeTriangles
theorem left_bound {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : a*y-b*x ≤ 2*n)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) : a-n ≤ x := by
  by_contra! he
  have hx : 1 ≤ -x := by omega
  have hx2 : 0 < x^2 := by nlinarith
  have hp : 0 < a*x+b*y := by nlinarith [sq_nonneg y]
  have ha' : 1 ≤ a := by
    by_contra! h
    have hai : a = 0 := by omega
    have hx' : n+1 ≤ -x := by omega
    have hsq : (n+1)^2 ≤ x^2 := by nlinarith
    have hbsq : b^2 ≤ n^2 := by nlinarith
    nlinarith [sq_nonneg (b-y)]
  have hi : n ≤ a*(-x) := by
    have h : n-a+1 ≤ -x := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ n-a by omega),
      mul_le_mul_of_nonneg_left h ha]
  have hh : 2*n*b ≤ (a^2+b^2)*(-x) := by
    nlinarith [mul_le_mul_of_nonneg_right hi hb,
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ -x by omega)]
  nlinarith [mul_pos (show 0 < a by omega) hp, mul_le_mul_of_nonneg_right hd hb]
theorem box_of_longest {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : |a*y-b*x| ≤ 2*n)
    (h₁ : x^2+y^2 ≤ a^2+b^2)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) :
    a-n ≤ x ∧ x ≤ n ∧ b-n ≤ y ∧ y ≤ n := by
  obtain ⟨hm,hp⟩ := abs_le.mp hd
  refine ⟨left_bound hn ha hb hA hB hp h₂, ?_, ?_, ?_⟩
  · have h := left_bound (x := a-x) (y := b-y) hn ha hb hA hB
      (by nlinarith) (by nlinarith)
    omega
  · exact left_bound (x := y) (y := x) hn hb ha hB hA (by nlinarith) (by nlinarith)
  · have h := left_bound (x := b-y) (y := a-x) hn hb ha hB hA
      (by nlinarith) (by nlinarith)
    omega
end LatticeTriangles
end

section
namespace LatticeTriangles.Marks
open OMA.S_oeis_a372916
abbrev Vec := ℤ × ℤ
def det (v w : Vec) : ℤ := v.1*w.2 - v.2*w.1
def inner (v w : Vec) : ℤ := v.1*w.1 + v.2*w.2
def size (v : Vec) : ℤ := v.1^2 + v.2^2
def len (v : Vec) : ℕ := v.1.natAbs^2 + v.2.natAbs^2
def key (v w : Vec) : Label := (len v,len w,len (v-w))
def box (n : ℕ) (v : Vec) : Prop := |v.1| ≤ n ∧ |v.2| ≤ n
def Normal (D : ℕ) (v w : Vec) : Prop :=
  det v w = D ∧ 0 ≤ inner v w ∧ inner v w < size v
def Available (n : ℕ) (l : Label) : Prop :=
  ∃ v w : Vec, Normal (2*n) v w ∧ box n v ∧ key v w = l
variable {D n : ℕ} {v w x y : Vec}
theorem cast_len (v : Vec) : (len v:ℤ) = size v := by
  simp [len,size,sq_abs]
theorem size_nonneg (v : Vec) : 0 ≤ size v := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem size_pos (hv : v ≠ 0) : 0 < size v := by
  by_contra! h
  apply hv
  unfold size at h
  ext <;> dsimp <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
theorem size_sub (v w : Vec) : size (v-w) = size v + size w - 2*inner v w := by
  simp only [size,inner,Prod.fst_sub,Prod.snd_sub]
  ring
theorem size_gram (v w : Vec) :
    size v * size w = inner v w ^ 2 + det v w ^ 2 := by
  unfold size inner det
  ring
theorem left_ne (h : det v w ≠ 0) : v ≠ 0 := by
  rintro rfl
  simp [det] at h
theorem right_ne (h : det v w ≠ 0) : w ≠ 0 := by
  rintro rfl
  simp [det] at h
theorem sub_ne (h : det v w ≠ 0) : v-w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  exact h (by unfold det; ring)
theorem key_iff : key v w = key x y ↔
    size v = size x ∧ size w = size y ∧ inner v w = inner x y := by
  simp only [key,Prod.mk.injEq]
  have h₁ := cast_len v
  have h₂ := cast_len w
  have h₃ := cast_len x
  have h₄ := cast_len y
  have h₅ := cast_len (v-w)
  have h₆ := cast_len (x-y)
  rw [size_sub] at h₅ h₆
  omega
theorem key_at_det (hv : v ≠ 0) (hd : det v w = det x y) :
    key v w = key x y ↔ size v = size x ∧ inner v w = inner x y := by
  rw [key_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    refine ⟨h.1,?_,h.2⟩
    apply mul_left_cancel₀ (size_pos hv).ne'
    rw [size_gram,h.1,h.2,hd,size_gram]
theorem charged_iff : charged (key v w) ↔ size w ≤ size v ∧ size (v-w) < size v := by
  simp only [charged,key]
  have := cast_len v
  have := cast_len w
  have := cast_len (v-w)
  omega
theorem normal_of_longest (hd : det v w = D) (hD : 0 < D)
    (h : charged (key v w)) : Normal D v w := by
  have hne : det v w ≠ 0 := by omega
  obtain ⟨h₁,h₂⟩ := charged_iff.mp h
  have h₃ := size_pos (sub_ne hne)
  rw [size_sub] at h₂ h₃
  have hi := projection_interval (size_pos (right_ne hne)) h₁ h₂.le h₃
  exact ⟨hd,hi.1.le,hi.2⟩
theorem flip_axes (v w : Vec) :
    det v.swap w.swap = -det v w ∧ key v.swap w.swap = key v w := by
  refine ⟨by simp [det],key_iff.mpr ?_⟩
  simp only [size,inner,Prod.fst_swap,Prod.snd_swap]
  exact ⟨add_comm _ _,add_comm _ _,add_comm _ _⟩
theorem orient {l : Label} (h : (det v w).natAbs = 2*n)
    (hb : box n v) (he : key v w = l) (hc : charged l) (hn : 0 < n) :
    Available n l := by
  by_cases dp : 0 ≤ det v w
  · exact ⟨v,w,normal_of_longest (by omega) (by omega) (he.symm ▸ hc),hb,he⟩
  · obtain ⟨hd,hh⟩ := flip_axes v w
    have hh' := hh.trans he
    exact ⟨v.swap,w.swap,normal_of_longest (by omega) (by omega) (hh'.symm ▸ hc),
      ⟨hb.2,hb.1⟩,hh'⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
def times (k : ℤ) (x : Vec) : Vec := (k*x.1,k*x.2)
def content (x : Vec) : ℕ := Int.gcd x.1 x.2
def mate (x : Vec) : Vec := (-Int.gcdB x.1 x.2,Int.gcdA x.1 x.2)
def part (x : Vec) : Vec := (x.1 / content x,x.2 / content x)
variable {x y z w : Vec} {g d : ℕ} {a b : ℤ}
theorem det_times (a : ℤ) (x y : Vec) : det (times a x) y = a * det x y := by
  unfold det times
  dsimp
  ring
theorem inner_times (a : ℤ) (x y : Vec) : inner (times a x) y = a * inner x y := by
  unfold inner times
  dsimp
  ring
theorem size_times (a : ℤ) (x : Vec) : size (times a x) = a^2 * size x := by
  unfold size times
  dsimp
  ring
theorem times_inj (ha : a ≠ 0) : Function.Injective (times a) := by
  intro x y h
  have he := Prod.mk.inj h
  exact Prod.ext (mul_left_cancel₀ ha he.1) (mul_left_cancel₀ ha he.2)
theorem content_pos (hx : x ≠ 0) : 0 < content x := by
  rw [Nat.pos_iff_ne_zero,content,Ne,Int.gcd_eq_zero_iff]
  exact fun h => hx (Prod.ext h.1 h.2)
theorem primitive_ne (hx : content x = 1) : x ≠ 0 := by
  rintro rfl
  simp [content] at hx
theorem content_times (g : ℕ) (x : Vec) : content (times g x) = g * content x := by
  simp only [content,times,Int.gcd_mul_left,Int.natAbs_natCast]
theorem content_part (x : Vec) : times (content x) (part x) = x := by
  apply Prod.ext
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
theorem part_primitive (hx : x ≠ 0) : content (part x) = 1 := by
  apply Nat.eq_of_mul_eq_mul_left (content_pos hx)
  rw [← content_times,content_part,mul_one]
theorem det_mate (x : Vec) : det x (mate x) = content x := by
  simp only [mate,det,content,mul_neg,sub_neg_eq_add,Int.gcd_eq_gcd_ab]
theorem coordinates (hx : content x = 1) (y : Vec) :
    y = times (det y (mate x)) x + times (det x y) (mate x) := by
  have h : det x (mate x) = 1 := by rw [det_mate,hx,Nat.cast_one]
  have aux (v : Vec) :
      times (det x v) y = times (det y v) x + times (det x y) v := by
    ext <;> simp only [times,det,Prod.fst_add,Prod.snd_add] <;> ring
  simpa only [h,times,one_mul,Prod.mk.eta] using aux (mate x)
theorem det_coordinates (x y : Vec) (a b : ℤ) :
    det x (times a x + times b y) = b * det x y := by
  simp only [times,det,Prod.fst_add,Prod.snd_add]
  ring
theorem inner_coordinates (x y : Vec) (a b : ℤ) :
    inner x (times a x + times b y) = a*size x + b*inner x y := by
  simp only [times,inner,size,Prod.fst_add,Prod.snd_add]
  ring
theorem content_dvd (h : det x y = d) : content x ∣ d := by
  have e := det_times (content x) (part x) y
  rw [content_part,h] at e
  have he : (content x:ℤ) ∣ d := ⟨_,e⟩
  exact_mod_cast he
theorem reduced_det (hg : 0 < g) (h : det (times g x) y = d) :
    det x y = (↑(d/g):ℤ) := by
  rw [det_times] at h
  have hd : (g:ℤ) ∣ d := ⟨_,h.symm⟩
  have hd' : g ∣ d := by exact_mod_cast hd
  apply mul_left_cancel₀ (by positivity : (g:ℤ) ≠ 0)
  rw [h,← Nat.cast_mul,Nat.mul_div_cancel' hd']
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
variable {x y : Vec} {d g : ℕ} {k m s t : ℤ}
theorem half_open (hs : 0 < s) :
    0 ≤ k*s + t ∧ k*s + t < m*s ↔ 0 ≤ k + t/s ∧ k + t/s < m := by
  have e : k*s+t = (k+t/s)*s+t%s := by
    have h := Int.emod_add_mul_ediv t s
    rw [add_mul,mul_comm (t/s)]
    omega
  rw [e]
  have hlo := Int.emod_nonneg t hs.ne'
  have hup := Int.emod_lt_of_pos t hs
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra! h
      have hx := mul_le_mul_of_nonneg_right (show k+t/s ≤ -1 by omega) hs.le
      linarith
    · by_contra! h
      linarith only [h₂,hlo,mul_le_mul_of_nonneg_right h hs.le]
  · rintro ⟨h₁,h₂⟩
    exact ⟨add_nonneg (mul_nonneg h₁ hs.le) hlo, by
      have hx := mul_le_mul_of_nonneg_right (show k+t/s+1 ≤ m by omega) hs.le
      linarith⟩
def offset (x : Vec) (m : ℤ) : ℤ := m * inner x (mate x) / size x
def partner (x : Vec) (m i : ℤ) : Vec :=
  times (i - offset x m) x + times m (mate x)
theorem partner_det (hx : content x = 1) (m i : ℤ) :
    det x (partner x m i) = m := by
  rw [partner,det_coordinates,det_mate,hx,Nat.cast_one,mul_one]
theorem partner_inj (hx : content x = 1) (m : ℤ) :
    Function.Injective (partner x m) := by
  intro i j h
  have hh := congrArg (inner x) h
  simp only [partner,inner_coordinates] at hh
  have hh' := mul_right_cancel₀ (size_pos (primitive_ne hx)).ne' (add_right_cancel hh)
  exact sub_left_inj.mp hh'
theorem partner_all (hx : content x = 1) (h : det x y = m) :
    ∃ i : ℤ, partner x m i = y := by
  refine ⟨det y (mate x) + offset x m,?_⟩
  have e := coordinates hx y
  rw [h] at e
  rw [partner,add_sub_cancel_right]
  exact e.symm
theorem partner_range (hx : content x = 1) (hg : 0 < g) (hd : g ∣ d) (i : ℤ) :
    Normal d (times g x) (partner x (↑(d/g):ℤ) i) ↔ 0 ≤ i ∧ i < g := by
  have hg' : (0:ℤ) < g := by exact_mod_cast hg
  rw [Normal,det_times,partner_det hx,← Nat.cast_mul,Nat.mul_div_cancel' hd,
    and_iff_right rfl,inner_times,size_times,sq,mul_assoc,
    mul_nonneg_iff_of_pos_left hg',mul_lt_mul_iff_right₀ hg',partner,inner_coordinates,
    half_open (size_pos (primitive_ne hx))]
  simp [offset]
noncomputable def partners (d : ℕ) (v : Vec) : Finset Vec :=
  if content v ∣ d then
    (Ico (0:ℤ) (content v)).image (partner (part v) (↑(d/content v):ℤ))
  else ∅
theorem mem_partners (hd : 0 < d) :
    y ∈ partners d x ↔ Normal d x y := by
  rw [partners]
  by_cases hx : x = 0
  · subst x
    simp [Normal,content,Nat.ne_of_gt hd,det,inner,size]
  have hp := part_primitive hx
  have hg := content_pos hx
  by_cases hf : content x ∣ d
  · rw [if_pos hf,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := (partner_range hp hg hf i).mpr (mem_Ico.mp hi)
      rwa [content_part] at h
    · intro h
      have hdet : det (times (content x) (part x)) y = d := by rw [content_part,h.1]
      obtain ⟨i,hi⟩ := partner_all hp (reduced_det hg hdet)
      refine ⟨i,mem_Ico.mpr ((partner_range hp hg hf i).mp ?_),hi⟩
      rwa [hi,content_part]
  · simp only [if_neg hf,notMem_empty, false_iff]
    exact fun h => hf (content_dvd h.1)
theorem partners_card (hx : x ≠ 0) (d : ℕ) :
    (partners d x).card = if content x ∣ d then content x else 0 := by
  rw [partners]
  split
  · rw [card_image_of_injective _ (partner_inj (part_primitive hx) _),Int.card_Ico]
    simp
  · rfl
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open OMA.S_oeis_a372916
variable {n : ℕ} {v w : Vec} {l : Label}
def edge (p q : GridPoint n) : Vec :=
  ((q.1.val:ℤ)-p.1.val,(q.2.val:ℤ)-p.2.val)
theorem edge_box (p q : GridPoint n) : box n (edge p q) := by
  simp only [box,edge,abs_le]
  omega
theorem edge_len (p q : GridPoint n) : len (edge p q) = squaredLength p q := by
  rw [length_comm]
  rfl
theorem edge_key (p q r : GridPoint n) : key (edge p q) (edge p r) =
    (squaredLength p q,squaredLength p r,squaredLength q r) := by
  have h : edge p q - edge p r = edge r q := by
    ext <;> simp [edge]
  rw [key,h,edge_len,edge_len,edge_len,length_comm r q]
theorem available_of_label (hn : 0 < n) (h : l ∈ orientedLabels n) : Available n l := by
  rcases l with ⟨s,t,u⟩
  obtain ⟨⟨p,q,r,ha,rfl,rfl,rfl⟩,ht,hu⟩ := (realized_iff hn).mp h
  exact orient (v := edge p q) (w := edge p r) ha (edge_box p q) (edge_key p q r) ⟨ht,hu⟩ hn
theorem reflect (v w : Vec) :
    ∃ a b : Vec, a = (|v.1|,|v.2|) ∧
      (det a b).natAbs = (det v w).natAbs ∧ key a b = key v w := by
  refine ⟨(|v.1|,|v.2|),(if 0 ≤ v.1 then w.1 else -w.1,
    if 0 ≤ v.2 then w.2 else -w.2),rfl,?_⟩
  rw [key_iff]
  have e (a : ℤ) : |a| = if 0 ≤ a then a else -a := by
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (lt_of_not_ge ‹_›)
  by_cases h₁ : 0 ≤ v.1 <;> by_cases h₂ : 0 ≤ v.2 <;> simp [e,h₁,h₂,det,inner,size]
  all_goals omega
theorem translate_axis {a x : ℤ} (ha : 0 ≤ a) (hb : a ≤ n) (hx : a-n ≤ x)
    (hy : x ≤ n) :
    ∃ p q r : Fin (n+1), (q.val:ℤ)-p.val = a ∧ (r.val:ℤ)-p.val = x := by
  let m := max 0 (-x)
  refine ⟨⟨m.toNat,by omega⟩,⟨(a+m).toNat,by omega⟩,⟨(x+m).toNat,by omega⟩,?_⟩
  dsimp [m]
  omega
theorem grid_of_frame (hn : 0 < n) (hd : (det v w).natAbs = 2*n)
    (hb : box n v) (hc : charged (key v w)) : key v w ∈ orientedLabels n := by
  obtain ⟨a,b,ha,he,hh⟩ := reflect v w
  rw [← hh] at hc ⊢
  obtain ⟨h₁,h₂⟩ := charged_iff.mp hc
  have hb' : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 ≤ n ∧ a.2 ≤ n := by
    rw [ha]
    exact ⟨abs_nonneg _,abs_nonneg _,hb⟩
  have hl : |det a b| ≤ 2*(n:ℤ) := by rw [abs_le]; omega
  obtain ⟨x₁,x₂,y₁,y₂⟩ := box_of_longest (by omega : 0 < (n:ℤ)) hb'.1 hb'.2.1
    hb'.2.2.1 hb'.2.2.2 hl h₁ h₂.le
  obtain ⟨p₁,q₁,r₁,u₁,v₁⟩ := translate_axis hb'.1 hb'.2.2.1 x₁ x₂
  obtain ⟨p₂,q₂,r₂,u₂,v₂⟩ := translate_axis hb'.2.1 hb'.2.2.2 y₁ y₂
  let p : GridPoint n := (p₁,p₂)
  let q : GridPoint n := (q₁,q₂)
  let r : GridPoint n := (r₁,r₂)
  have hp : edge p q = a := Prod.ext u₁ u₂
  have hq : edge p r = b := Prod.ext v₁ v₂
  have ht : twiceArea p q r = 2*n := by
    change (det (edge p q) (edge p r)).natAbs = _
    rw [hp,hq,he,hd]
  have e := edge_key p q r
  rw [hp,hq] at e
  rw [e] at hc ⊢
  exact (realized_iff hn).mpr ⟨⟨p,q,r,ht,rfl,rfl,rfl⟩,hc⟩
theorem edge_classification (hn : 0 < n) :
    l ∈ orientedLabels n ↔ Available n l ∧ charged l := by
  constructor
  · exact fun h => ⟨available_of_label hn h,(label_iff.mp h).2⟩
  · rintro ⟨⟨v,w,h,hb,rfl⟩,hc⟩
    exact grid_of_frame hn (by rw [h.1,Int.natAbs_natCast]) hb hc
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
variable {d n : ℕ} {p : Vec × Vec} {l : Label} {v : Vec}
abbrev Frame := Vec × Vec
def tag (p : Frame) : Label := key p.1 p.2
noncomputable def embedded (d : ℕ) (U : Finset Vec) : Finset Frame :=
  U.biUnion fun x => (partners d x).image (Prod.mk x)
theorem mem_embedded (hd : 0 < d) (U : Finset Vec) :
    p ∈ embedded d U ↔ p.1 ∈ U ∧ Normal d p.1 p.2 := by
  rcases p with ⟨x,y⟩
  simp [embedded,mem_partners hd]
theorem embedded_sum {U : Finset Vec} (hu : ∀ v ∈ U, v ≠ 0) (d : ℕ) :
    (embedded d U).card = ∑ x ∈ U, if content x ∣ d then content x else 0 := by
  rw [embedded,card_biUnion]
  · refine sum_congr rfl ?_
    intro v hv
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),partners_card (hu v hv)]
  · intro v _ w _ hne
    rw [Function.onFun,disjoint_left]
    intro x hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hw
    exact hne (Prod.mk.inj he).1.symm
theorem embedded_by_content {U : Finset Vec} (hu : ∀ v ∈ U, v ≠ 0) (hd : 0 < d) :
    (embedded d U).card =
      ∑ g ∈ d.divisors, g * (U.filter fun v => content v = g).card := by
  have h (v : Vec) : (∑ g ∈ d.divisors, if content v = g then g else 0) =
      if content v ∣ d then content v else 0 := by
    simp [Nat.mem_divisors,hd.ne',eq_comm]
  rw [embedded_sum hu]
  simp_rw [← h]
  rw [sum_comm]
  apply sum_congr rfl
  intro g hg
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
noncomputable def square (n : ℕ) : Finset Vec :=
  ((Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)).erase 0
theorem mem_square : v ∈ square n ↔ v ≠ 0 ∧ box n v := by
  rw [square,mem_erase,mem_product,mem_Icc,mem_Icc,box,abs_le,abs_le]
noncomputable def labels (n : ℕ) : Finset Label :=
  (embedded (2*n) (square n)).image tag
theorem mem_labels (hn : 0 < n) :
    l ∈ labels n ↔ Available n l := by
  rw [labels,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨hx,hh⟩ := (mem_embedded (by omega : 0 < 2*n) _).mp h
    exact ⟨x,y,hh,(mem_square.mp hx).2,rfl⟩
  · rintro ⟨x,y,h,hb,rfl⟩
    have hx : x ≠ 0 := left_ne (show det x y ≠ 0 by rw [h.1]; omega)
    exact ⟨(x,y),(mem_embedded (by omega : 0 < 2*n) _).mpr
      ⟨mem_square.mpr ⟨hx,hb⟩,h⟩,rfl⟩
noncomputable def defects (n : ℕ) : Finset Label :=
  (labels n).filter fun l => ¬ charged l
theorem charged_labels (hn : 0 < n) :
    (labels n).filter charged = orientedLabels n := by
  ext l
  rw [mem_filter,mem_labels hn,edge_classification hn]
theorem split_labels (hn : 0 < n) :
    (labels n).card = oriented n + (defects n).card := by
  rw [← card_orientedLabels,← charged_labels hn,defects,card_filter_add_card_filter_not]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
variable {d n : ℕ} {x y z : Vec}
def near (x y : Vec) : Vec :=
  if 2 * inner x y ≤ size x then y else x-y
def Reduced (d : ℕ) (x z : Vec) : Prop :=
  (det x z).natAbs = d ∧ 0 ≤ inner x z ∧ 2*inner x z ≤ size x ∧
    2*inner x z ≤ size z
theorem inner_sub (x y : Vec) : inner x (x-y) = size x - inner x y := by
  simp only [inner,size,Prod.fst_sub,Prod.snd_sub]
  ring
theorem det_sub (x y : Vec) : det x (x-y) = -det x y := by
  simp only [det,Prod.fst_sub,Prod.snd_sub]
  ring
theorem inner_flip (x y : Vec) : inner x y = inner y x := by
  unfold inner
  ring
theorem near_reduced (h : Normal d x y) (hc : ¬ charged (key x y)) :
    Reduced d x (near x y) := by
  obtain ⟨hd,ha,hb⟩ := h
  rw [charged_iff,size_sub] at hc
  unfold near
  split
  · rw [Reduced,hd,Int.natAbs_natCast]
    omega
  · rw [Reduced,inner_sub,det_sub,size_sub,hd]
    omega
theorem reduced_bound (h : Reduced d x z) :
    3 * size x * size z ≤ 4 * (d:ℤ)^2 := by
  obtain ⟨hd,ha,hb,hc⟩ := h
  have he : (det x z)^2 = (d:ℤ)^2 := by
    rw [← hd, Int.natCast_natAbs,sq_abs]
  have hi := mul_le_mul hb hc (by omega) (size_nonneg _)
  nlinarith only [size_gram x z,hi,he]
theorem both_nonzero (h : Reduced d x z) (hd : 0 < d) :
    x ≠ 0 ∧ z ≠ 0 :=
  ⟨left_ne (show det x z ≠ 0 by have := h.1; omega),
    right_ne (show det x z ≠ 0 by have := h.1; omega)⟩
theorem box_of_size (h : size x ≤ (n:ℤ)^2) : box n x := by
  unfold size at h
  rw [box,abs_le,abs_le]
  have hx := sq_nonneg x.1
  have hy := sq_nonneg x.2
  constructor <;> constructor <;> by_contra! h' <;> nlinarith
theorem defect_in_box (hd : 0 < d) (h : Normal d x y) (hc : ¬ charged (key x y)) :
    box (2*d) x := by
  have hr := near_reduced h hc
  have hz := size_pos (both_nonzero hr hd).2
  apply box_of_size
  push_cast
  have hstep := mul_le_mul_of_nonneg_left (show 1 ≤ size (near x y) by omega) (size_nonneg x)
  nlinarith only [hstep,size_nonneg x,reduced_bound hr]
theorem long_partner (hn : 3 ≤ n) (h : Reduced (2*n) x z) (hb : ¬ box n x) :
    size z = 1 ∨ size z = 2 ∨ size z = 4 := by
  have hl := lt_of_not_ge (mt box_of_size hb)
  have hlarge : (9:ℤ) < size x := by nlinarith only [hl,show (3:ℤ) ≤ n by omega]
  have hshort : size z ≤ size x := by
    have hr := reduced_bound h
    push_cast at hr
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left hh.le (size_nonneg x)
    nlinarith
  have hd : size z * size x - inner x z ^ 2 = 4*(n:ℤ)^2 := by
    have he : det x z ^ 2 = (↑(2*n):ℤ)^2 := by
      rw [← h.1, Int.natCast_natAbs,sq_abs]
    push_cast at he
    nlinarith only [size_gram x z,he]
  exact thin_lengths (by omega : 3 ≤ (n:ℤ)) (size_pos (both_nonzero h (by omega)).2)
    hshort h.2.1 h.2.2.2 hd hl ⟨z.1,z.2,rfl⟩
noncomputable def freeFrames (d : ℕ) : Finset Frame :=
  (embedded d (square (2*d))).filter fun p => ¬ charged (tag p)
theorem mem_free (hd : 0 < d) :
    (x,y) ∈ freeFrames d ↔ Normal d x y ∧ ¬ charged (key x y) := by
  rw [freeFrames,mem_filter,mem_embedded hd,mem_square]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨h,hc⟩
    have hx := left_ne (show det x y ≠ 0 by rw [h.1]; omega)
    exact ⟨⟨⟨hx,defect_in_box hd h hc⟩,h⟩,hc⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
variable {n : ℕ} {x y z : Vec} {l : Label}
theorem small_fits (hn : 3 ≤ n) (h : Reduced (2*n) x z)
    (hz : size z = 2 ∨ size z = 4) : box n x := by
  rcases z with ⟨a,b⟩
  have ha : -2 ≤ a ∧ a ≤ 2 := by
    simp only [size] at hz
    rcases hz with hz|hz <;> constructor <;> by_contra! h' <;> nlinarith [sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    simp only [size] at hz
    rcases hz with hz|hz <;> constructor <;> by_contra! h' <;> nlinarith [sq_nonneg a]
  obtain ⟨hd,hr,_,h₂⟩ := h
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  rw [box,abs_le,abs_le]
  interval_cases a <;> interval_cases b <;>
    norm_num [size] at hz <;> simp [size,inner,det] at hd hr h₂ <;> omega
def missing (n : ℕ) : Label := ((2*n)^2,1,(2*n)^2+1)
theorem unfit_key (hn : 3 ≤ n) (h : Normal (2*n) x y)
    (hc : ¬ charged (key x y)) (hb : ¬ box n x) : key x y = missing n := by
  have hr := near_reduced h hc
  have hu : size (near x y) = 1 :=
    (long_partner hn hr hb).resolve_right (fun hh => hb (small_fits hn hr hh))
  obtain ⟨_,h₁,_,h₂⟩ := hr
  have hi : inner x (near x y) = 0 := by omega
  have he : near x y = y := by
    unfold near at hi ⊢
    split
    · rfl
    · rw [if_neg (by assumption),inner_sub] at hi
      have := h.2.2
      omega
  rw [he] at hi hu
  have hs := size_gram x y
  rw [hi,hu,h.1,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add] at hs
  have hc₁ := cast_len x
  have hc₂ := cast_len y
  have hc₃ := cast_len (x-y)
  rw [size_sub,hi,hu] at hc₃
  unfold key missing
  simp only [Prod.mk.injEq]
  have hp : len x = (2*n)^2 := by exact_mod_cast hc₁.trans hs
  omega
theorem missing_mem (hn : 3 ≤ n) :
    missing n ∈ (freeFrames (2*n)).image tag := by
  let v : Vec := ((2*n:ℕ),0)
  let w : Vec := (0,1)
  have e : key v w = missing n := by
    simp [key,len,v,w,missing,Int.natAbs_mul]
  refine mem_image.mpr ⟨(v,w),(mem_free (by omega)).mpr ⟨?_,?_⟩,e⟩
  · simp only [v,w,Normal,det,inner,size]
    simp
    positivity
  · rw [e]
    simp [charged,missing]
theorem missing_not_mem (hn : 3 ≤ n) : missing n ∉ labels n := by
  intro h
  obtain ⟨x,y,_,hb,he⟩ := (mem_labels (by omega)).mp h
  have hx : x.1.natAbs ≤ n := by have := abs_le.mp hb.1; omega
  have hy : x.2.natAbs ≤ n := by have := abs_le.mp hb.2; omega
  have hs : len x = (2*n)^2 := congrArg Prod.fst he
  have ht : len x ≤ n^2+n^2 := Nat.add_le_add
    (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
  nlinarith
theorem missing_insert (hn : 3 ≤ n) :
    (freeFrames (2*n)).image tag = insert (missing n) (defects n) := by
  ext l
  rw [mem_insert,defects,mem_filter,mem_labels (by omega : 0 < n)]
  constructor
  · rintro hl
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hl
    obtain ⟨h,hc⟩ := (mem_free (by omega)).mp h
    by_cases hb : box n x
    · exact Or.inr ⟨⟨x,y,h,hb,rfl⟩,hc⟩
    · exact Or.inl (unfit_key hn h hc hb)
  · rintro (rfl|⟨⟨x,y,h,_,rfl⟩,hc⟩)
    · exact missing_mem hn
    · exact mem_image.mpr ⟨(x,y),(mem_free (by omega)).mpr ⟨h,hc⟩,rfl⟩
noncomputable def freeLabels (d : ℕ) : Finset Label := (freeFrames d).image tag
theorem exact_label_count (hn : 3 ≤ n) :
    (labels n).card + 1 = oriented n + (freeLabels (2*n)).card := by
  have h : missing n ∉ defects n :=
    fun hm => missing_not_mem hn (mem_filter.mp hm).1
  rw [split_labels (by omega : 0 < n),freeLabels,missing_insert hn,
    card_insert_of_notMem h,add_assoc]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
def comb (p : Frame) (a b : ℤ) : Vec := times a p.1 + times b p.2
def lattice (p : Frame) : Set Vec := {v | ∃ a b : ℤ, v = comb p a b}
def index (p : Frame) := det p.1 p.2
def cycle (p : Frame) : Frame := (p.2,-p.1)
def shear (p : Frame) (k : ℤ) : Frame := (p.1,p.2 + times k p.1)
variable {p q : Frame} {x y : Vec} {a b c e : ℤ}
theorem size_comb (p : Frame) (a b : ℤ) :
    size (comb p a b) = a^2*size p.1 + 2*a*b*inner p.1 p.2 + b^2*size p.2 := by
  simp only [size,comb,times,inner,Prod.fst_add,Prod.snd_add]
  ring
theorem index_comb (p : Frame) (a b c e : ℤ) :
    index (comb p a b,comb p c e) = (a*e-b*c)*index p := by
  simp only [index,comb,det,times,Prod.fst_add,Prod.snd_add]
  ring
theorem comb_assoc (p : Frame) (a b c e i j : ℤ) :
    comb (comb p a b,comb p c e) i j = comb p (i*a+j*c) (i*b+j*e) := by
  ext <;> simp only [comb,times,Prod.fst_add,Prod.snd_add] <;> ring
theorem lattice_left (p : Frame) : p.1 ∈ lattice p :=
  ⟨1,0,by simp [comb,times]⟩
theorem lattice_right (p : Frame) : p.2 ∈ lattice p :=
  ⟨0,1,by simp [comb,times]⟩
theorem lattice_combo (p : Frame) (a b : ℤ) : comb p a b ∈ lattice p :=
  ⟨a,b,rfl⟩
theorem lattice_sub (h₁ : q.1 ∈ lattice p) (h₂ : q.2 ∈ lattice p) :
    lattice q ⊆ lattice p := by
  obtain ⟨a,b,he⟩ := h₁
  obtain ⟨c,e,hf⟩ := h₂
  have hq : q = (comb p a b,comb p c e) := Prod.ext he hf
  subst q
  rintro x ⟨i,j,rfl⟩
  exact ⟨_,_,comb_assoc _ _ _ _ _ _ _⟩
theorem unit_det (hp : index p ≠ 0)
    (h : index (comb p a b,comb p c e) = index p) : a*e-b*c = 1 := by
  apply mul_right_cancel₀ hp
  rw [← index_comb,h,one_mul]
theorem lattice_eq (hp : index p ≠ 0) (hi : index q = index p)
    (h₁ : q.1 ∈ lattice p) (h₂ : q.2 ∈ lattice p) : lattice q = lattice p := by
  apply Set.Subset.antisymm (lattice_sub h₁ h₂)
  obtain ⟨a,b,he⟩ := h₁
  obtain ⟨c,e,hf⟩ := h₂
  have hq : q = (comb p a b,comb p c e) := Prod.ext he hf
  subst q
  have hu := unit_det hp hi
  apply lattice_sub
  · refine ⟨e,-b,?_⟩
    rw [comb_assoc,show e*a+ -b*c = 1 by linarith,show e*b+ -b*e = 0 by ring]
    simp [comb,times]
  · refine ⟨-c,a,?_⟩
    rw [comb_assoc,show -c*a+a*c = 0 by ring,show -c*b+a*e = 1 by linarith]
    simp [comb,times]
theorem cycle_index (p : Frame) : index (cycle p) = index p := by
  simp only [index,cycle,det,Prod.fst_neg,Prod.snd_neg]
  ring
theorem cycle_lattice (p : Frame) (hp : index p ≠ 0) :
    lattice (cycle p) = lattice p := by
  apply lattice_eq hp (cycle_index p) (lattice_right p)
  exact ⟨-1,0,by simp [cycle,comb,times]; rfl⟩
theorem cycle_size (p : Frame) : size (cycle p).2 = size p.1 := by
  simp [size,cycle]
theorem cycle_inner (p : Frame) : inner (cycle p).1 (cycle p).2 = -inner p.1 p.2 := by
  simp only [inner,cycle,Prod.fst_neg,Prod.snd_neg]
  ring
theorem cycle_four (p : Frame) : cycle (cycle (cycle (cycle p))) = p := by
  simp [cycle]
theorem shear_index (p : Frame) (k : ℤ) : index (shear p k) = index p := by
  simp only [index,shear,det,times,Prod.fst_add,Prod.snd_add]
  ring
theorem shear_lattice (p : Frame) (hp : index p ≠ 0) (k : ℤ) :
    lattice (shear p k) = lattice p := by
  apply lattice_eq hp (shear_index p k) (lattice_left p)
  exact ⟨k,1,by simp [shear,comb,times,add_comm]⟩
theorem shear_inner (p : Frame) (k : ℤ) :
    inner (shear p k).1 (shear p k).2 = inner p.1 p.2 + k * size p.1 := by
  simp only [inner,shear,times,size,Prod.fst_add,Prod.snd_add]
  ring
theorem shear_size (p : Frame) (k : ℤ) :
    size (shear p k).2 = size p.2 + 2*k*inner p.1 p.2 + k^2*size p.1 := by
  simp only [inner,shear,times,size,Prod.fst_add,Prod.snd_add]
  ring
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
variable {p : Frame} {d a b c : ℕ}
def triangular (a : ℕ) (b : ℤ) (c : ℕ) : Frame := ((a,0),(b,c))
theorem triangular_index (a c : ℕ) (b : ℤ) :
    index (triangular a b c) = (↑(a*c):ℤ) := by
  simp [triangular,index,det]
def height (p : Frame) : ℕ := Int.gcd p.1.2 p.2.2
theorem height_pos (hp : index p ≠ 0) : 0 < height p := by
  rw [Nat.pos_iff_ne_zero,height,Ne,Int.gcd_eq_zero_iff]
  rintro ⟨ha,hb⟩
  exact hp (by simp [index,det,ha,hb])
theorem horizontal (hd : 0 < d) (hp : index p = d) :
    ∃ a : ℕ, 0 < a ∧ a*height p = d ∧ ((a:ℤ),0) ∈ lattice p := by
  let g := height p
  have hg : 0 < g := height_pos (by rw [hp]; omega)
  obtain ⟨r,hr⟩ : (g:ℤ) ∣ p.1.2 := Int.gcd_dvd_left _ _
  obtain ⟨s,hs⟩ : (g:ℤ) ∣ p.2.2 := Int.gcd_dvd_right _ _
  let u := s*p.1.1-r*p.2.1
  have he : u * g = (d:ℤ) := by
    rw [← hp,index,det,hr,hs]
    unfold u
    ring
  have hu : 0 < u := by
    apply pos_of_mul_pos_left (b := (g:ℤ)) _ (by positivity)
    rw [he]
    omega
  have hv := Int.toNat_of_nonneg hu.le
  refine ⟨u.toNat,by omega,?_,s,-r,?_⟩
  · have eq : (u.toNat:ℤ)*g = d := by rw [hv,he]
    exact_mod_cast eq
  · ext <;> simp only [comb,times,Prod.fst_add,Prod.snd_add,hr,hs,hv,u] <;> ring
theorem vertical (p : Frame) : ∃ b : ℤ, (b,(height p:ℤ)) ∈ lattice p := by
  let r := Int.gcdA p.1.2 p.2.2
  let s := Int.gcdB p.1.2 p.2.2
  refine ⟨(comb p r s).1,r,s,Prod.ext rfl ?_⟩
  simp only [height,Int.gcd_eq_gcd_ab,comb,times,Prod.snd_add,r,s]
  ring
theorem triangular_reduce (ha : 0 < a) (hc : 0 < c) (u : ℤ) :
    ∃ b : ℕ, b < a ∧ lattice (triangular a b c) = lattice (triangular a u c) := by
  let p := triangular a u c
  have hp : index p ≠ 0 := by rw [triangular_index]; positivity
  have ha' : 0 < (a:ℤ) := by positivity
  have h₁ := Int.emod_nonneg u ha'.ne'
  have h₂ := Int.emod_lt_of_pos u ha'
  refine ⟨(u%a).toNat,by omega,?_⟩
  rw [← shear_lattice p hp (-(u/a))]
  have hv : ((u%a).toNat:ℤ) = u + -(u/a)*(a:ℤ) := by
    rw [Int.toNat_of_nonneg h₁,neg_mul]
    have := Int.emod_add_ediv_mul u a
    omega
  simp [shear,p,triangular,times,hv]
def rows (d : ℕ) : Finset (ℕ × ℕ) :=
  d.divisors.biUnion fun a => (range a).image (Prod.mk a)
def standard (d : ℕ) (r : ℕ × ℕ) : Frame :=
  triangular r.1 r.2 (d/r.1)
theorem mem_rows {r : ℕ × ℕ} :
    r ∈ rows d ↔ r.1 ∈ d.divisors ∧ r.2 < r.1 := by
  rcases r with ⟨a,b⟩
  simp [rows]
theorem card_rows (d : ℕ) : (rows d).card = ∑ i ∈ d.divisors, i := by
  rw [rows,card_biUnion]
  · refine sum_congr rfl ?_
    intro i _
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),card_range]
  · intro i _ j _ hne
    rw [Function.onFun,disjoint_left]
    intro x hi hj
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,he⟩ := mem_image.mp hj
    exact hne (Prod.mk.inj he).1.symm
theorem standard_index {r : ℕ × ℕ} (hr : r ∈ rows d) :
    index (standard d r) = d := by
  rw [standard,triangular_index,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_rows.mp hr).1)]
theorem triangular_basis (hd : 0 < d) (hp : index p = d) :
    ∃ r ∈ rows d, lattice (standard d r) = lattice p := by
  obtain ⟨a,ha,he,hx⟩ := horizontal hd hp
  obtain ⟨u,hy⟩ := vertical p
  have hne : index p ≠ 0 := by omega
  have hi : index (triangular a u (height p)) = index p := by
    rw [triangular_index,he,hp]
  have hl := lattice_eq hne hi hx hy
  obtain ⟨b,hb,hs⟩ := triangular_reduce ha (height_pos hne) u
  refine ⟨(a,b),mem_rows.mpr ⟨Nat.mem_divisors.mpr ⟨⟨height p,he.symm⟩,hd.ne'⟩,hb⟩,?_⟩
  change lattice (triangular a b (d/a)) = _
  rw [← he,Nat.mul_div_cancel_left _ ha,hs,hl]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
variable {d a b c i j : ℕ} {r t : ℕ × ℕ} {p : Frame}
theorem horizontal_period (hc : 0 < c)
    (h : ((i:ℤ),0) ∈ lattice (triangular a b c)) : a ∣ i := by
  obtain ⟨u,v,h⟩ := h
  have e := congrArg Prod.snd h
  have e' := congrArg Prod.fst h
  simp only [comb,times,triangular,Prod.fst_add,Prod.snd_add,mul_zero,zero_add] at e e'
  have hv := (mul_eq_zero.mp e.symm).resolve_right (by positivity)
  rw [hv,zero_mul,add_zero,mul_comm] at e'
  exact_mod_cast (show (a:ℤ) ∣ i from ⟨u,e'⟩)
theorem height_standard (hr : r ∈ rows d) : 0 < d/r.1 := by
  have h := Nat.mem_divisors.mp (mem_rows.mp hr).1
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1)
    (Nat.pos_of_mem_divisors (mem_rows.mp hr).1)
theorem standard_dvd (hr : r ∈ rows d)
    (he : lattice (standard d r) = lattice (standard d t)) :
    r.1 ∣ t.1 := by
  apply horizontal_period (b := r.2) (height_standard hr)
  change (standard d t).1 ∈ lattice (standard d r)
  rw [he]
  exact lattice_left _
theorem same_row (hc : 0 < c) (hb : b < a) (hj : j < a)
    (he : lattice (triangular a b c) = lattice (triangular a j c)) : b = j := by
  have h := lattice_right (triangular a j c)
  rw [← he] at h
  obtain ⟨u,v,h⟩ := h
  have e := congrArg Prod.snd h
  have e' := congrArg Prod.fst h
  simp only [comb,times,triangular,Prod.fst_add,Prod.snd_add,mul_zero,zero_add] at e e'
  have hv : v = 1 := by
    apply mul_right_cancel₀ (by positivity : (c:ℤ) ≠ 0)
    rw [← e,one_mul]
  rw [hv,one_mul] at e'
  have ha : 0 < (a:ℤ) := by omega
  have hu : u = 0 := by
    rcases lt_trichotomy u 0 with hu|hu|hu
    · have := mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) ha.le
      omega
    · exact hu
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) ha.le
      omega
  rw [hu,zero_mul] at e'
  omega
theorem standard_unique (hr : r ∈ rows d) (ht : t ∈ rows d)
    (he : lattice (standard d r) = lattice (standard d t)) : r = t := by
  have ha := Nat.dvd_antisymm (standard_dvd hr he) (standard_dvd ht he.symm)
  have h := (mem_rows.mp ht).2
  rw [standard,standard,← ha] at he
  rw [← ha] at h
  exact Prod.ext ha (same_row (height_standard hr) (mem_rows.mp hr).2 h he)
theorem unique_row (hd : 0 < d) (hp : index p = d) :
    ∃! r, r ∈ rows d ∧ lattice (standard d r) = lattice p := by
  obtain ⟨r,hr,he⟩ := triangular_basis hd hp
  exact ⟨r,⟨hr,he⟩,fun t ht => standard_unique ht.1 hr (ht.2.trans he.symm)⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
variable {d : ℕ} {p : Frame}
def Balanced (d : ℕ) (p : Frame) : Prop :=
  index p = d ∧
  -size p.1 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 < size p.1 ∧
  -size p.2 < 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.2
def center (p : Frame) : Frame :=
  if 2 * inner p.1 p.2 < size p.1 then p else shear p (-1)
def uncenter (p : Frame) : Frame :=
  if 0 ≤ inner p.1 p.2 then p else shear p 1
theorem balanced_cycle (h : Balanced d p) : Balanced d (cycle p) := by
  rw [Balanced,cycle_index,cycle_inner,cycle_size]
  change index p = d ∧ -size p.2 ≤ _ ∧ _ < size p.2 ∧ _
  unfold Balanced at h
  omega
theorem unequal_sizes (hd : 0 < d) (hp : index p = d)
    (he : size p.1 = size p.2) : 2 * |inner p.1 p.2| ≠ size p.1 := by
  intro h
  have hh := size_gram p.1 p.2
  change size p.1 * size p.2 = _ + index p ^ 2 at hh
  rw [hp,← he] at hh
  have hsq := congrArg (fun z : ℤ => z^2) h
  simp only [mul_pow,sq_abs] at hsq
  have eq : 4*(2*len p.1)*(2*len p.1) = (2*len p.1)^2+16*d^2 := by
    zify
    rw [cast_len]
    nlinarith only [hsq,hh]
  exact unequal_base hd eq rfl
theorem center_balanced (hd : 0 < d) (h : p ∈ freeFrames d) : Balanced d (center p) := by
  obtain ⟨⟨hi,hr,hs⟩,hc⟩ := (mem_free hd).mp (show (p.1,p.2) ∈ freeFrames d from h)
  change index p = d at hi
  rw [charged_iff,size_sub] at hc
  have ht := size_pos (right_ne (show det p.1 p.2 ≠ 0 by change index p ≠ 0; omega))
  rw [center]
  split
  · unfold Balanced
    omega
  · have hlt : size p.1 < size p.2 := by
      by_contra! hge
      exact unequal_sizes hd hi (by omega) (by rw [abs_of_nonneg hr]; omega)
    rw [Balanced,shear_index,shear_inner,shear_size]
    change index p = d ∧ -size p.1 ≤ _ ∧ _ < size p.1 ∧ _
    norm_num
    omega
theorem uncenter_free (hd : 0 < d) (h : Balanced d p) :
    uncenter p ∈ freeFrames d := by
  obtain ⟨hi,h₀,h₁,h₂,h₃⟩ := h
  have hs := size_pos (left_ne (show det p.1 p.2 ≠ 0 by change index p ≠ 0; omega))
  rw [uncenter]
  split
  · apply (mem_free hd).mpr
    rw [charged_iff,size_sub]
    exact ⟨⟨hi,by omega,by omega⟩,by omega⟩
  · have hi' := (shear_index p 1).trans hi
    apply (mem_free (x := (shear p 1).1) (y := (shear p 1).2) hd).mpr
    rw [charged_iff,Normal,shear_inner,shear_size]
    refine ⟨⟨hi',?_,?_⟩,?_⟩
    all_goals simp only [one_mul,mul_one,one_pow]
    all_goals try simp only [shear]
    all_goals omega
theorem shear_add (p : Frame) (a b : ℤ) : shear (shear p a) b = shear p (a+b) := by
  ext <;> simp [shear,times] <;> ring
theorem shear_zero (p : Frame) : shear p 0 = p := by ext <;> simp [shear,times]
theorem uncenter_center (hd : 0 < d) (h : p ∈ freeFrames d) :
    uncenter (center p) = p := by
  obtain ⟨⟨_,hr,hs⟩,_⟩ := (mem_free hd).mp (show (p.1,p.2) ∈ freeFrames d from h)
  rw [center]
  split
  · simp [uncenter,hr]
  · rw [uncenter,shear_inner,if_neg (by omega),shear_add,show (-1:ℤ)+1 = 0 by decide,
      shear_zero]
theorem center_uncenter (h : Balanced d p) : center (uncenter p) = p := by
  obtain ⟨_,h₁,h₂,_,_⟩ := h
  rw [uncenter]
  split
  · simp [center,h₂]
  · rw [center,shear_inner,if_neg (by change ¬ _ < size p.1; omega),shear_add,
      show (1:ℤ)+ -1 = 0 by decide,shear_zero]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open scoped Classical
def energy (p : Frame) : ℕ := len p.1 + len p.2
def Minimal (p : Frame) : Prop :=
  ∀ q, index q = index p → lattice q = lattice p → energy p ≤ energy q
variable {d : ℕ} {p : Frame}
theorem energy_cast (p : Frame) : (energy p : ℤ) = size p.1 + size p.2 := by
  rw [energy,Nat.cast_add,cast_len,cast_len]
theorem cycle_energy (p : Frame) : energy (cycle p) = energy p := by
  apply Int.ofNat_inj.mp
  rw [energy_cast,energy_cast,cycle_size,add_comm]
  rfl
theorem exists_minimal (p : Frame) :
    ∃ q, index q = index p ∧ lattice q = lattice p ∧ Minimal q := by
  let A (k : ℕ) : Prop := ∃ q, index q = index p ∧ lattice q = lattice p ∧ energy q = k
  have h : ∃ k, A k := ⟨energy p,p,rfl,rfl,rfl⟩
  obtain ⟨q,hi,hl,he⟩ := Nat.find_spec h
  refine ⟨q,hi,hl,?_⟩
  intro t ht ht'
  rw [he]
  exact Nat.find_min' h ⟨t,ht.trans hi,ht'.trans hl,rfl⟩
theorem minimal_cycle (hp : index p ≠ 0) (h : Minimal p) : Minimal (cycle p) := by
  intro q hi hl
  rw [cycle_energy]
  exact h q (hi.trans (cycle_index p)) (hl.trans (cycle_lattice p hp))
theorem minimal_left (hp : index p ≠ 0) (h : Minimal p) :
    -size p.1 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.1 := by
  have h₁ := Int.ofNat_le.mpr (h _ (shear_index p 1) (shear_lattice p hp 1))
  have h₂ := Int.ofNat_le.mpr (h _ (shear_index p (-1)) (shear_lattice p hp (-1)))
  rw [energy_cast,energy_cast,shear_size] at h₁ h₂
  have e (k : ℤ) : (shear p k).1 = p.1 := rfl
  rw [e] at h₁ h₂
  norm_num at h₁ h₂
  omega
theorem minimal_right (hp : index p ≠ 0) (h : Minimal p) :
    -size p.2 ≤ 2*inner p.1 p.2 ∧ 2*inner p.1 p.2 ≤ size p.2 := by
  have h' := minimal_left (show index (cycle p) ≠ 0 by rwa [cycle_index]) (minimal_cycle hp h)
  rw [cycle_inner] at h'
  change -size p.2 ≤ _ ∧ _ ≤ size p.2 at h'
  omega
theorem include_endpoint (hd : 0 < d) (hi : index p = d) (h : Minimal p)
    (he : 2*inner p.1 p.2 = size p.1) :
    Balanced d (shear p (-1)) := by
  have hne : index p ≠ 0 := by omega
  have hpos := size_pos (left_ne (show det p.1 p.2 ≠ 0 from hne))
  have hle := (minimal_right hne h).2
  have ht : size p.1 < size p.2 := by
    by_contra! h'
    exact unequal_sizes hd hi (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Balanced,shear_index,shear_inner,shear_size]
  change index p = d ∧ -size p.1 ≤ _ ∧ _ < size p.1 ∧ _
  norm_num
  omega
theorem choose_balanced (hd : 0 < d) (hi : index p = d) (h : Minimal p) :
    ∃ q, Balanced d q ∧ lattice q = lattice p := by
  have hne : index p ≠ 0 := by omega
  by_cases h₁ : 2*inner p.1 p.2 = size p.1
  · exact ⟨_,include_endpoint hd hi h h₁,shear_lattice p hne _⟩
  by_cases h₂ : 2*inner p.1 p.2 = -size p.2
  · have hc := (cycle_index p).trans hi
    have hs : 2*inner (cycle p).1 (cycle p).2 = size (cycle p).1 := by
      rw [cycle_inner]
      change _ = size p.2
      omega
    refine ⟨_,include_endpoint hd hc (minimal_cycle hne h) hs,?_⟩
    rw [shear_lattice _ (by omega),cycle_lattice _ hne]
  · have ha := minimal_left hne h
    have hb := minimal_right hne h
    exact ⟨p,by unfold Balanced; omega,rfl⟩
theorem exists_balanced (hd : 0 < d) (hi : index p = d) :
    ∃ q, Balanced d q ∧ lattice q = lattice p := by
  obtain ⟨q,hq,hl,hm⟩ := exists_minimal p
  obtain ⟨t,ht,he⟩ := choose_balanced hd (hq.trans hi) hm
  exact ⟨t,ht,he.trans hl⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
variable {d : ℕ} {p q : Frame} {a b c e : ℤ}
theorem column_gap {A B C : ℤ} (ha : 2 ≤ A) (hb : 2 ≤ B)
    (hd : A * B = C^2+1) : |C| < A+B-2 := by
  have h : 2*|C| < A+B := by
    by_contra! h'
    have he : (A+B)^2 ≤ (2*|C|)^2 := by
      exact pow_le_pow_left₀ (by omega) h' 2
    rw [mul_pow,sq_abs] at he
    nlinarith only [he,hd,sq_nonneg (A-B)]
  omega
theorem energy_bound {A B C s t r : ℤ}
    (ha : 2 ≤ A) (hb : 2 ≤ B) (hd : A * B = C^2+1)
    (hs : 0 < s) (ht : 0 < t) (hr : 2*|r| ≤ s) (hr' : 2*|r| ≤ t) :
    s+t < A*s + B*t + 2*C*r := by
  have ha' : 0 < A-1 := by omega
  have hb' : 0 < B-1 := by omega
  by_cases hz : r = 0
  · rw [hz]
    nlinarith only [mul_pos ha' hs,mul_pos hb' ht]
  have hc := mul_lt_mul_of_pos_right (column_gap ha hb hd) (abs_pos.mpr hz)
  have h₁ := mul_le_mul_of_nonneg_left hr ha'.le
  have h₂ := mul_le_mul_of_nonneg_left hr' hb'.le
  have h₃ : -(|C| * |r|) ≤ C*r := by rw [← abs_mul]; exact neg_abs_le _
  nlinarith only [hc,h₁,h₂,h₃]
theorem change_energy (hd : 0 < d) (hp : Balanced d p)
    (hu : a*e-b*c = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    energy p < energy (comb p a b,comb p c e) := by
  have hne : det p.1 p.2 ≠ 0 := by change index p ≠ 0; rw [hp.1]; omega
  have hs := size_pos (left_ne hne)
  have ht := size_pos (right_ne hne)
  have hA : 2 ≤ a^2 + c^2 := by
    have := sq_pos_of_ne_zero ha
    have := sq_pos_of_ne_zero hc
    omega
  have hB : 2 ≤ b^2 + e^2 := by
    have := sq_pos_of_ne_zero hb
    have := sq_pos_of_ne_zero he
    omega
  have hC : (a^2+c^2)*(b^2+e^2) = (a*b+c*e)^2+1 := by
    rw [← show (a*e-b*c)^2 = 1 by rw [hu,one_pow]]
    ring
  have hr : 2 * |inner p.1 p.2| ≤ size p.1 ∧
      2 * |inner p.1 p.2| ≤ size p.2 := by
    unfold Balanced at hp
    rw [abs_eq_max_neg]
    omega
  apply Int.ofNat_lt.mp
  rw [energy_cast,energy_cast]
  change _ < size (comb p a b) + size (comb p c e)
  rw [size_comb,size_comb]
  nlinarith only [energy_bound hA hB hC hs ht hr.1 hr.2]
def axis (p : Frame) (x : Vec) : Prop :=
  x = p.1 ∨ x = p.2 ∨ x = -p.1 ∨ x = -p.2
def Common (p q : Frame) : Prop := ∃ v, axis p v ∧ axis q v
theorem unit_factor {u v : ℤ} (h : u*v = 1 ∨ u*v = -1) :
    u = 1 ∨ u = -1 := by
  have hd : u.natAbs ∣ 1 := by
    have he : (u*v).natAbs = 1 := by omega
    rw [← he,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have := Nat.eq_one_of_dvd_one hd
  omega
theorem axis_comb (hu : a*e-b*c = 1) (hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0) :
    Common p (comb p a b,comb p c e) := by
  have one (i j : ℤ) (h : i*j = 1 ∨ i*j = -1) (v : Vec) :
      times i v = v ∨ times i v = -v := by
    rcases unit_factor h with h|h <;> rw [h] <;> simp [times]
    exact Or.inr rfl
  have h0 (v : Vec) : times 0 v = 0 := by ext <;> simp [times]
  rcases hz with ha|hb|hc|he
  · subst a
    refine ⟨comb p 0 b,?_,Or.inl rfl⟩
    rw [comb,h0,zero_add]
    unfold axis
    have h := one b c (by right; linarith) p.2
    tauto
  · subst b
    refine ⟨comb p a 0,?_,Or.inl rfl⟩
    rw [comb,h0,add_zero]
    unfold axis
    have h := one a e (by left; linarith) p.1
    tauto
  · subst c
    refine ⟨comb p 0 e,?_,Or.inr (Or.inl rfl)⟩
    rw [comb,h0,zero_add]
    unfold axis
    have h := one e a (by left; linarith) p.2
    tauto
  · subst e
    refine ⟨comb p c 0,?_,Or.inr (Or.inl rfl)⟩
    rw [comb,h0,add_zero]
    unfold axis
    have h := one c b (by right; linarith) p.1
    tauto
theorem common_of_le (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) (he : energy q ≤ energy p) : Common p q := by
  have hx := lattice_left q
  have hy := lattice_right q
  rw [hl] at hx hy
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,e,hy⟩ := hy
  have ht : q = (comb p a b,comb p c e) := Prod.ext hx hy
  subst q
  have hu := unit_det (show index p ≠ 0 by rw [hp.1]; omega) (hq.1.trans hp.1.symm)
  apply axis_comb hu
  by_contra! h
  exact (not_lt.mpr he) (change_energy hd hp hu h.1 h.2.1 h.2.2.1 h.2.2.2)
theorem balanced_common (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) : Common p q := by
  rcases le_total (energy q) (energy p) with h|h
  · exact common_of_le hd hp hq hl h
  · obtain ⟨v,ha,hb⟩ := common_of_le hd hq hp hl.symm h
    exact ⟨v,hb,ha⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
variable {d : ℕ} {p q : Frame} {v : Vec}
theorem shear_unique (hd : 0 < d) (hp : Balanced d p) {a : ℤ}
    (ht : Balanced d (shear p a)) : a = 0 := by
  have hs := size_pos (left_ne (show det p.1 p.2 ≠ 0 by
    change index p ≠ 0
    rw [hp.1]
    omega))
  obtain ⟨_,h₁,h₂,_,_⟩ := hp
  obtain ⟨_,h₃,h₄,_,_⟩ := ht
  rw [shear_inner] at h₃ h₄
  change -size p.1 ≤ _ at h₃
  change _ < size p.1 at h₄
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hs.le
    omega
  · exact ha
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hs.le
    omega
theorem same_first (hd : 0 < d) (hp : Balanced d p) (hq : Balanced d q)
    (hl : lattice q = lattice p) (he : q.1 = p.1) : q = p := by
  have hw := lattice_right q
  rw [hl] at hw
  obtain ⟨a,b,hw⟩ := hw
  have hb : b = 1 := by
    have hi : index (comb p 1 0,comb p a b) = index p := by
      rw [show comb p 1 0 = p.1 by simp [comb,times],← hw,← he]
      exact hq.1.trans hp.1.symm
    simpa using unit_det (show index p ≠ 0 by rw [hp.1]; omega) hi
  have eq : q = shear p a := by
    apply Prod.ext
    · exact he
    rw [hw,hb]
    simp [comb,shear,times,add_comm]
  subst q
  rw [shear_unique hd hp hq,shear_zero]
def orbit (p : Frame) : Finset Frame :=
  {p, cycle p,cycle (cycle p),cycle (cycle (cycle p))}
theorem orbit_cycle (p : Frame) : orbit (cycle p) = orbit p := by
  ext t
  simp only [orbit,mem_insert,mem_singleton,cycle_four]
  tauto
theorem self_mem (p : Frame) : p ∈ orbit p := mem_insert_self _ _
theorem orbit_at (hq : q ∈ orbit p) : orbit q = orbit p := by
  simp only [orbit,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> simp only [orbit_cycle]
theorem orbit_of_axis (h : axis p v) : ∃ t ∈ orbit p, t.1 = v := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨p,self_mem p,rfl⟩
  · exact ⟨cycle p,by simp [orbit],rfl⟩
  · exact ⟨cycle (cycle p),by simp [orbit],rfl⟩
  · exact ⟨cycle (cycle (cycle p)),by simp [orbit],rfl⟩
theorem orbit_data (hd : 0 < d) (hp : Balanced d p) (hq : q ∈ orbit p) :
    Balanced d q ∧ lattice q = lattice p := by
  have step {x : Frame} (h : Balanced d x ∧ lattice x = lattice p) :
      Balanced d (cycle x) ∧ lattice (cycle x) = lattice p :=
    ⟨balanced_cycle h.1,(cycle_lattice x (by rw [h.1.1]; omega)).trans h.2⟩
  have h : Balanced d p ∧ lattice p = lattice p := ⟨hp,rfl⟩
  simp only [orbit,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact h
  · exact step h
  · exact step (step h)
  · exact step (step (step h))
theorem balanced_orbit (hd : 0 < d) (hp : Balanced d p) :
    q ∈ orbit p ↔ Balanced d q ∧ lattice q = lattice p := by
  refine ⟨orbit_data hd hp,?_⟩
  rintro ⟨hq,hl⟩
  obtain ⟨x,hx,hy⟩ := balanced_common hd hp hq hl
  obtain ⟨u,hu,heu⟩ := orbit_of_axis hx
  obtain ⟨v,hv,hev⟩ := orbit_of_axis hy
  obtain ⟨hu',hlu⟩ := orbit_data hd hp hu
  obtain ⟨hv',hlv⟩ := orbit_data hd hq hv
  have e := same_first hd hu' hv' (hlv.trans (hl.trans hlu.symm)) (hev.trans heu.symm)
  rw [← orbit_at hu,← e,orbit_at hv]
  exact self_mem _
theorem cycle_inj : Function.Injective cycle := by
  intro p q h
  simpa only [cycle_four] using congrArg (fun v => cycle (cycle (cycle v))) h
theorem orbit_card (hi : index p ≠ 0) : (orbit p).card = 4 := by
  have h₁ : p ≠ cycle p := by
    intro he
    have h : p.1 = p.2 := congrArg Prod.fst he
    exact hi (by rw [index,h]; unfold det; ring)
  have h₂ : p ≠ cycle (cycle p) := by
    intro he
    have h : p.1 = -p.1 := congrArg Prod.fst he
    apply left_ne hi
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [Prod.fst_neg,Prod.snd_neg] at hx hy
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have h₃ : p ≠ cycle (cycle (cycle p)) := by
    intro he
    exact h₁ ((congrArg cycle he).trans (cycle_four p)).symm
  simp [orbit,cycle_inj.eq_iff,h₁,h₂,h₃]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
variable {d : ℕ} {p : Frame}
noncomputable def balancedSet (d : ℕ) : Finset Frame := (freeFrames d).image center
theorem mem_balanced (hd : 0 < d) : p ∈ balancedSet d ↔ Balanced d p := by
  rw [balancedSet,mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact center_balanced hd hq
  · intro h
    exact ⟨_,uncenter_free hd h,center_uncenter h⟩
theorem change_interval (hd : 0 < d) :
    (balancedSet d).card = (freeFrames d).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  exact (uncenter_center hd hp).symm.trans
    ((congrArg uncenter he).trans (uncenter_center hd hq))
theorem row_fiber (hd : 0 < d) {r : ℕ × ℕ} (hr : r ∈ rows d) :
    ((balancedSet d).filter fun p => lattice p = lattice (standard d r)).card = 4 := by
  obtain ⟨q,hq,hl⟩ := exists_balanced hd (standard_index hr)
  have e : ((balancedSet d).filter fun p => lattice p = lattice (standard d r)) = orbit q := by
    ext p
    rw [mem_filter,mem_balanced hd,balanced_orbit hd hq,hl]
  rw [e,orbit_card (by rw [hq.1]; omega)]
theorem basis_fiber (hd : 0 < d) (hp : p ∈ balancedSet d) :
    ((rows d).filter fun r => lattice p = lattice (standard d r)).card = 1 := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := unique_row hd ((mem_balanced hd).mp hp).1
  apply card_eq_one.mpr
  refine ⟨r,?_⟩
  ext t
  rw [mem_filter,mem_singleton]
  exact ⟨fun ht => hu t ⟨ht.1,ht.2.symm⟩,by rintro rfl; exact ⟨hr,he.symm⟩⟩
theorem free_count (hd : 0 < d) : (freeFrames d).card = 4 * ∑ a ∈ d.divisors, a := by
  have h (r : ℕ × ℕ) (hr : r ∈ rows d) :
      (∑ p ∈ balancedSet d, if lattice p = lattice (standard d r) then 1 else 0) = (4:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,row_fiber hd hr]
  have h' (p : Frame) (hp : p ∈ balancedSet d) :
      (∑ r ∈ rows d, if lattice p = lattice (standard d r) then 1 else 0) = (1:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,basis_fiber hd hp]
  have e := sum_congr (rfl : rows d = rows d) h
  rw [sum_comm,sum_congr rfl h',sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    change_interval hd,card_rows,mul_comm] at e
  exact e
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
abbrev GI := GaussianInt
def num (v : Vec) : GI := ⟨v.1,v.2⟩
def xy (a : GI) : Vec := (a.re,a.im)
def N (a : GI) : ℕ := a.norm.natAbs
def stretch (a : GI) (v : Vec) : Vec := xy (a * num v)
def scaleBy (a : GI) (p : Frame) : Frame := (stretch a p.1,stretch a p.2)
def Divides (a : GI) (p : Frame) : Prop := a ∣ num p.1 ∧ a ∣ num p.2
def scaleLabel (f : ℕ) (l : Label) : Label := (f*l.1,f*l.2.1,f*l.2.2)
variable {a b : GI} {p q : Frame} {d f : ℕ} {x y : Vec}
@[simp] theorem xy_num (x : Vec) : xy (num x) = x := rfl
@[simp] theorem num_xy (a : GI) : num (xy a) = a := rfl
@[simp] theorem num_zero : num 0 = 0 := rfl
@[simp] theorem xy_zero : xy 0 = 0 := rfl
@[simp] theorem num_stretch (a : GI) (x : Vec) : num (stretch a x) = a*num x := rfl
theorem num_inj : Function.Injective num :=
  Function.LeftInverse.injective xy_num
theorem N_len (v : Vec) : N (num v) = len v := by
  rw [N,GaussianInt.natAbs_norm_eq]
  simp [len,num,pow_two]
theorem N_cast (a : GI) : (N a:ℤ) = a.norm := GaussianInt.abs_natCast_norm a
theorem N_mul (a b : GI) : N (a*b) = N a * N b := by
  rw [N,Zsqrtd.norm_mul,Int.natAbs_mul]
  rfl
theorem N_star (a : GI) : N (star a) = N a := by rw [N,Zsqrtd.norm_conj]; rfl
theorem N_val (a : GI) : (N a:GI) = a * star a :=
  (GaussianInt.natCast_natAbs_norm a).trans (Zsqrtd.norm_eq_mul_conj a)
theorem N_unit : N a = 1 ↔ IsUnit a := Zsqrtd.norm_eq_one_iff
theorem N_pos : 0 < N a ↔ a ≠ 0 := by
  rw [N,Nat.pos_iff_ne_zero,Ne,Int.natAbs_eq_zero,GaussianInt.norm_eq_zero]
theorem size_num (x : Vec) : (num x).norm = size x :=
  (N_cast (num x)).symm.trans ((congrArg Nat.cast (N_len x)).trans (cast_len x))
theorem star_product (x y : Vec) :
    star (num x) * num y = (⟨inner x y,det x y⟩:GI) := by
  ext <;> simp [num,inner,det]
  ring
theorem ratio (hi : index p = index q) (he : tag p = tag q)
    (hp : index p ≠ 0) : num p.1 * num q.2 = num q.1 * num p.2 := by
  obtain ⟨hs,_,hr⟩ := key_iff.mp he
  have h : star (num p.1)*num p.2 = star (num q.1)*num q.2 := by
    unfold index at hi
    rw [star_product,star_product,hr,hi]
  have hx : num p.1 ≠ 0 := by
    rw [← num_zero,num_inj.ne_iff]
    exact left_ne hp
  have hn : 0 < N (num p.1) := N_pos.mpr hx
  have eq : N (num p.1) = N (num q.1) := by
    apply Int.ofNat_inj.mp
    rw [N_cast,N_cast,size_num,size_num,hs]
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N (num p.1):GI) ≠ 0)
  calc
    _ = (N (num q.1):GI) * (num p.1 * num q.2) := by rw [eq]
    _ = num p.1 * num q.1 * (star (num q.1) * num q.2) := by rw [N_val]; ring
    _ = _ := by rw [← h,N_val]; ring
theorem stretch_mul (a b : GI) (x : Vec) :
    stretch a (stretch b x) = stretch (a*b) x := by
  apply num_inj
  rw [num_stretch,num_stretch,num_stretch,mul_assoc]
theorem stretch_size (a : GI) (x : Vec) :
    size (stretch a x) = N a * size x := by
  rw [← size_num, num_stretch,Zsqrtd.norm_mul,N_cast,size_num]
theorem stretch_coordinates (a : GI) (x y : Vec) :
    inner (stretch a x) (stretch a y) = N a * inner x y ∧
    det (stretch a x) (stretch a y) = N a * det x y := by
  have h : star (num (stretch a x)) * num (stretch a y) =
      (N a:GI) * (star (num x) * num y) := by
    rw [num_stretch,num_stretch,star_mul,N_val]
    ring
  rw [star_product,star_product] at h
  exact ⟨by simpa using congrArg Zsqrtd.re h,by simpa using congrArg Zsqrtd.im h⟩
theorem scale_index (a : GI) (p : Frame) : index (scaleBy a p) = N a * index p :=
  (stretch_coordinates a p.1 p.2).2
theorem scale_inner (a : GI) (p : Frame) :
    inner (scaleBy a p).1 (scaleBy a p).2 = N a * inner p.1 p.2 :=
  (stretch_coordinates a p.1 p.2).1
theorem scale_tag (a : GI) (p : Frame) : tag (scaleBy a p) = scaleLabel (N a) (tag p) := by
  have hl (v : Vec) : len (stretch a v) = N a * len v := by
    rw [← N_len,num_stretch,N_mul,N_len]
  have h : stretch a p.1 - stretch a p.2 = stretch a (p.1-p.2) := by
    have hs (v w : Vec) : num (v-w) = num v - num w := rfl
    apply num_inj
    rw [hs,num_stretch,num_stretch,num_stretch,hs,mul_sub]
  simp only [tag,key,scaleBy,scaleLabel,h,hl]
theorem scale_mul (a b : GI) (p : Frame) :
    scaleBy a (scaleBy b p) = scaleBy (a*b) p := by
  simp only [scaleBy,stretch_mul]
theorem scale_one (p : Frame) : scaleBy 1 p = p := by
  simp [scaleBy,stretch]
theorem scale_inj (ha : a ≠ 0) : Function.Injective (scaleBy a) := by
  intro p q h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (num_inj (mul_left_cancel₀ ha (congrArg num h₁)))
    (num_inj (mul_left_cancel₀ ha (congrArg num h₂)))
theorem divides_iff : Divides a p ↔ ∃ q, p = scaleBy a q := by
  constructor
  · rintro ⟨⟨u,h⟩,⟨v,h'⟩⟩
    exact ⟨(xy u,xy v),Prod.ext (num_inj h) (num_inj h')⟩
  · rintro ⟨q,rfl⟩
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
theorem divides_index (h : Divides a p) (hi : index p = d) : N a ∣ d := by
  obtain ⟨q,rfl⟩ := divides_iff.mp h
  rw [scale_index] at hi
  exact_mod_cast (show (N a:ℤ) ∣ d from ⟨index q,hi.symm⟩)
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
variable {p : ℕ} {a b : GI}
theorem N_dvd (h : a ∣ b) : N a ∣ N b := by
  obtain ⟨k,rfl⟩ := h
  rw [N_mul]
  exact dvd_mul_right _ _
theorem prime_of_N (hp : (N a).Prime) : Prime a := by
  rw [← irreducible_iff_prime,irreducible_iff]
  refine ⟨mt N_unit.mpr hp.ne_one,?_⟩
  intro x y he
  rw [← N_unit,← N_unit]
  have he' : N x * N y = N a := (N_mul x y).symm.trans (congrArg N he.symm)
  have h := (Nat.dvd_prime hp).mp (show N x ∣ N a from ⟨N y,he'.symm⟩)
  rcases h with h|h
  · exact Or.inl h
  · rw [h] at he'
    exact Or.inr (Nat.eq_of_mul_eq_mul_left hp.pos (he'.trans (mul_one _).symm))
theorem star_dvd (h : a ∣ b) : star a ∣ star b := by
  obtain ⟨k,rfl⟩ := h
  rw [star_mul]
  exact dvd_mul_left _ _
theorem factor_norm (ha : Prime a) (h : a ∣ (N b:GI)) : a ∣ b ∨ star a ∣ b := by
  rw [N_val] at h
  rcases ha.dvd_or_dvd h with h|h
  · exact Or.inl h
  · exact Or.inr (by simpa using star_dvd h)
theorem rational_dvd {m : ℕ} (h : p ∣ m) : (p:GI) ∣ (m:GI) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul]
  exact dvd_mul_right _ _
def ramified : GI := ⟨1,1⟩
theorem ramified_norm : N ramified = 2 := by decide
theorem even_factor (h : 2 ∣ N a) : ramified ∣ a := by
  have h₂ : ramified ∣ (↑(2:ℕ):GI) := by
    rw [← ramified_norm,N_val]
    exact dvd_mul_right _ _
  have hp := prime_of_N (show (N ramified).Prime by rw [ramified_norm]; exact Nat.prime_two)
  rcases factor_norm hp (h₂.trans (rational_dvd h)) with ha|ha
  · exact ha
  · exact dvd_trans (show ramified ∣ star ramified from ⟨(⟨0,-1⟩ : GI),by decide⟩) ha
theorem inert_factor (hp : p.Prime) (h₃ : p % 4 = 3) (h : p ∣ N a) : (p:GI) ∣ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpi := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h₃
  rcases factor_norm hpi (rational_dvd h) with ha|ha
  · exact ha
  · simpa using ha
theorem inert_or_two (hp : p.Prime) (hs : p % 4 ≠ 1) : p = 2 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h|h
  · exact Or.inl h
  · omega
theorem primitive_norm (hc : IsCoprime a b) (hp : p.Prime)
    (ha : p ∣ N a) (hb : p ∣ N b) : p % 4 = 1 := by
  by_contra hs
  rcases inert_or_two hp hs with h|h
  · subst p
    have he := N_unit.mpr (hc.isUnit_of_dvd' (even_factor ha) (even_factor hb))
    rw [ramified_norm] at he
    omega
  · let _ : Fact p.Prime := ⟨hp⟩
    exact (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h).not_isUnit
      (hc.isUnit_of_dvd' (inert_factor hp h ha) (inert_factor hp h hb))
theorem split_prime_exists (hp : p.Prime) (hs : p % 4 = 1) : ∃ a : GI, N a = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,he⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  exact ⟨num (x,y),by rw [N_len]; simpa [len] using he⟩
noncomputable def above (p : ℕ) : GI := by
  classical
  exact if h : ∃ a : GI, N a = p then Classical.choose h else 1
theorem above_norm (hp : p.Prime) (hs : p % 4 = 1) : N (above p) = p := by
  have he := split_prime_exists hp hs
  rw [above,dif_pos he]
  exact Classical.choose_spec he
theorem split_factor (hp : p.Prime) (hs : p % 4 = 1) (h : p ∣ N b) :
    above p ∣ b ∨ star (above p) ∣ b := by
  have he := above_norm hp hs
  have h₁ : above p ∣ (p:GI) := by
    conv => rhs; rw [← he,N_val]
    exact dvd_mul_right _ _
  exact factor_norm (prime_of_N (he.symm ▸ hp)) (h₁.trans (rational_dvd h))
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
variable {p : ℕ} {a b : GI}
theorem norm_coords (a : GI) : N a = a.re.natAbs^2 + a.im.natAbs^2 := by
  exact N_len (xy a)
theorem not_conjugate (hp : p.Prime) (hs : p % 4 = 1) (he : N a = p) :
    ¬ a ∣ star a := by
  intro h
  have ht := N_dvd (dvd_add (dvd_refl a) h)
  rw [he,norm_coords] at ht
  have ha : (a + star a).re = 2*a.re := by simp [two_mul]
  have hb : (a + star a).im = 0 := by simp
  rw [ha,hb,Int.natAbs_mul,Int.natAbs_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
  have hu := hp.dvd_of_dvd_pow ht
  have hm := (hp.dvd_mul.mp hu).resolve_left (by
    change ¬p∣2
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    have := hp.two_le
    omega)
  rw [norm_coords] at he
  have hz : a.re.natAbs = 0 := by
    by_contra hh
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hm
    nlinarith [hp.two_le]
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have hh := hp.dvd_of_dvd_pow (show p ∣ a.im.natAbs ^ 2 by rw [he])
  have hl := Nat.le_of_dvd (show 0 < a.im.natAbs by
    by_contra! h'
    rw [show a.im.natAbs = 0 by omega] at he
    have := hp.two_le
    norm_num at he
    omega) hh
  nlinarith [hp.two_le]
theorem coprime_conjugate (hp : p.Prime) (hs : p % 4 = 1) (he : N a = p) :
    IsCoprime a (star a) :=
  (prime_of_N (he.symm ▸ hp)).coprime_iff_not_dvd.mpr (not_conjugate hp hs he)
theorem reduced_ratio (ha : a ≠ 0) (b : GI) :
    ∃ g x y : GI, g ≠ 0 ∧ a = g*x ∧ b = g*y ∧ IsCoprime x y := by
  obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right a b
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := fun h => ha (hx.trans (by change g*x = 0; rw [h,zero_mul]))
  refine ⟨g,x,y,hg,hx,hy,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
  apply mul_left_cancel₀ hg
  calc
    _ = g*x*EuclideanDomain.gcdA a b + g*y*EuclideanDomain.gcdB a b := by ring
    _ = _ := by rw [← show a = g*x from hx,← show b = g*y from hy,mul_one]
                exact (EuclideanDomain.gcd_eq_gcd_ab a b).symm
variable {r s : Frame}
theorem num_left_ne (hi : index r ≠ 0) : num r.1 ≠ 0 := by
  rw [← num_zero,num_inj.ne_iff]
  exact left_ne hi
theorem common_scale (hi : index r ≠ 0) (he : num r.1 * num s.2 = num s.1 * num r.2) :
    ∃ t a b, r = scaleBy a t ∧ s = scaleBy b t ∧ IsCoprime a b := by
  obtain ⟨g,x,y,hg,hx,hy,hc⟩ := reduced_ratio (num_left_ne hi) (num s.1)
  rw [hx,hy,mul_assoc,mul_assoc] at he
  have h := mul_left_cancel₀ hg he
  obtain ⟨v,hv⟩ := hc.dvd_of_dvd_mul_left (show x ∣ y * num r.2 by
    rw [← h]; exact dvd_mul_right _ _)
  have hn : x ≠ 0 := fun hz => num_left_ne hi (hx.trans (by rw [hz,mul_zero]))
  have hw : num s.2 = y*v := by
    apply mul_left_cancel₀ hn
    rw [h,hv]
    ring
  rw [mul_comm] at hx hy
  exact ⟨(xy g,xy v),x,y,Prod.ext (num_inj hx) (num_inj hv),
    Prod.ext (num_inj hy) (num_inj hw),hc⟩
theorem scalar_inj (hi : index r ≠ 0) : Function.Injective (fun a => scaleBy a r) := by
  intro a b he
  exact mul_right_cancel₀ (num_left_ne hi) (congrArg (num ∘ Prod.fst) he)
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles
open Real
noncomputable def discrepancy (x : ℝ) : ℝ :=
  ((9:ℕ):ℝ) * (((2:ℕ):ℝ)*x)^(1 / ((3:ℕ):ℝ)) * x * (((7:ℕ):ℝ)+((3:ℕ):ℝ)*log x)
theorem scale (x : ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧ max 5000000 x = 5000000 * r^2 := by
  let y := max 5000000 x / 5000000
  have h : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 5000000)).mpr (le_max_left _ _)
  have hr : (√y)^2 = y := sq_sqrt (zero_le_one.trans h)
  exact ⟨√y,by nlinarith [sqrt_nonneg y],by rw [hr]; unfold y; ring⟩
theorem log_scale {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (h : x ≤ 5000000 * r^2) : log x ≤ 16*r ∧ log (2*x) ≤ 17*r := by
  have hp : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have hlog : log 5000000 < 16 := by
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 5000000)
      (by norm_num : (5000000:ℝ) ≤ 2^23)
    rw [log_pow] at h₁
    norm_num at h₁
    linarith only [h₁,log_two_lt_d9]
  have hi := log_le_log hp h
  rw [log_mul (by norm_num) (by positivity),log_pow] at hi
  norm_num at hi
  rw [log_mul (by norm_num) hp.ne']
  constructor <;> linarith only [hr,hi,hlog,log_le_sub_one_of_pos hr',log_two_lt_d9]
theorem root_scale {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (h : x ≤ 5000000 * r^2) : (2*x)^(1/3:ℝ) ≤ 216*r := by
  have hr' : 0 < r := by linarith
  have hp : 0 ≤ 2*x := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  have h₀ : ((2*x)^(1/3:ℝ))^3 = 2*x := by
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  rw [h₀]
  nlinarith only [h,mul_le_mul_of_nonneg_right hr (sq_nonneg r),sq_nonneg r]
theorem uniform_errors {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x ≤ 106920/5000000 * (max 5000000 x)^2 ∧
    2*x*(1+log (2*x)) ≤ 36/5000000 * (max 5000000 x)^2 := by
  obtain ⟨r,hr,he⟩ := scale x
  have hp : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have hb : x ≤ 5000000*r^2 := (le_max_right _ _).trans_eq he
  obtain ⟨hl,hl'⟩ := log_scale hx hr hb
  have hu := root_scale hx hr hb
  have h₁ : 7+3*log x ≤ 55*r := by linarith
  have h₂ : 1+log (2*x) ≤ 18*r^2 := by nlinarith
  have h₃ := log_nonneg hx
  have h₄ := log_nonneg (by linarith : 1 ≤ 2*x)
  rw [he,discrepancy]
  simp only [Nat.cast_ofNat]
  constructor
  · calc
      _ ≤ 9*(216*r)*(5000000*r^2)*(55*r) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(5000000*r^2)*(18*r^2) := by gcongr
      _ = _ := by ring
theorem error_cutoff {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x + 2*x*(1+log (2*x)) ≤ (max 5000000 x)^2 / 40 ∧
    2*discrepancy x + 2*x*(1+log (2*x)) < 43/1000 * (max 5000000 x)^2 := by
  obtain ⟨h₁,h₂⟩ := uniform_errors hx
  have h : 0 < max 5000000 x := lt_max_of_lt_left (by norm_num)
  constructor <;> linarith only [h₁,h₂,sq_pos_of_pos h]
end LatticeTriangles
end

section
namespace LatticeTriangles.ErrorSum
open Real Finset
noncomputable def step (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + 3*x
  | e+2 => (1+x)^2 + x * step x (e+1)
noncomputable def cost (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | e+1 => cost x e + step x (e+1)
def coefficient (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 3 else 4
theorem step_next (x : ℝ) (e : ℕ) :
    step x (e+1) = step x e + coefficient (e+1) * x^(e+1) := by
  induction e with
  | zero => simp [step, coefficient]
  | succ e ih =>
    cases e with
    | zero => norm_num [step, coefficient]; ring
    | succ e =>
      have h : step x (e+1+1) = step x (e+1) + 4*x^(e+1+1) := by
        simpa [coefficient] using ih
      rw [step]
      conv => rhs; lhs; rw [step]
      simp only [coefficient, Nat.succ_ne_zero, Nat.succ_inj, ↓reduceIte]
      rw [h,pow_succ _ (e+1+1)]
      ring
theorem cost_sum (x : ℝ) (e : ℕ) :
    cost x e = ∑ j ∈ range (e+1), ((e:ℝ)+1-j)*coefficient j*x^j := by
  have he : ∀ k : ℕ, step x k = ∑ j ∈ range (k+1), coefficient j*x^j := by
    intro k
    induction k with
    | zero => simp [step, coefficient]
    | succ k ih => rw [step_next, ih, sum_range_succ _ (k+1)]
  induction e with
  | zero => simp [cost, coefficient]
  | succ e ih =>
    rw [cost, ih, he, sum_range_succ (fun j => coefficient j*x^j),
      add_assoc _ _ (coefficient (e+1)*x^(e+1)) |>.symm, ← sum_add_distrib,
      sum_range_succ _ (e+1)]
    congr 1
    · apply sum_congr rfl
      intro j _
      push_cast
      ring
    · push_cast
      ring
variable {x y : ℝ} {e : ℕ}
theorem step_bounds (hx : 0 ≤ x) (hu : x ≤ 9/20) (e : ℕ) :
    1 ≤ step x e ∧ step x e ≤ 4 := by
  induction e with
  | zero => norm_num [step]
  | succ k ih =>
    cases k with
    | zero => rw [step]; constructor <;> linarith
    | succ k =>
      rw [step]
      constructor
      · nlinarith [ih.1]
      · nlinarith [ih.2, mul_le_mul_of_nonneg_left ih.2 hx]
theorem cost_lower (hx : 0 ≤ x) (hu : x ≤ 9/20) (e : ℕ) :
    (e:ℝ)+1 ≤ cost x e := by
  induction e with
  | zero => simp [cost]
  | succ e ih =>
    rw [cost, Nat.cast_succ]
    linarith only [ih, (step_bounds hx hu (e+1)).1]
theorem cost_mono (hx : 0 ≤ x) (h : x ≤ y) (e : ℕ) : cost x e ≤ cost y e := by
  rw [cost_sum, cost_sum]
  apply sum_le_sum
  intro j hj
  have he : (j:ℝ) < e+1 := by exact_mod_cast (mem_range.mp hj)
  have hc : 0 ≤ coefficient j := by unfold coefficient; split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h j)
    (mul_nonneg (by linarith) hc)
theorem nonsplit (e : ℕ) : cost 0 e = (e:ℝ)+1 := by
  have h (k : ℕ) : step 0 k = 1 := by
    match k with
    | 0 | 1 | _+2 => simp [step]
  induction e with
  | zero => simp [cost]
  | succ e ih => rw [cost, ih, h, Nat.cast_succ]
end LatticeTriangles.ErrorSum
end

section
namespace LatticeTriangles.ErrorSum
open Real Finset
noncomputable def parameter (p : ℕ) : ℝ :=
  if p % 4 = 1 then 1 / √(p:ℝ) else 0
noncomputable def base (p : ℕ) : ℝ := (p:ℝ)^(1/3:ℝ)
noncomputable def margin (p : ℕ) : ℝ :=
  if p = 2 then 2 else if p = 3 then 145/100 else if p = 5 then 223/100
  else if p = 7 then 105/100 else if p = 13 then 121/100
  else if p = 17 then 107/100 else 1
theorem margin_one (p : ℕ) : 1 ≤ margin p := by
  unfold margin
  split_ifs <;> norm_num
theorem base_pos {p : ℕ} (hp : 0 < p) : 0 < base p := by
  unfold base
  positivity
theorem base_cube (p : ℕ) : base p ^ 3 = p := by
  unfold base
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ p)]
  norm_num
theorem base_ge {p : ℕ} {y : ℝ} (h : y^3 ≤ p) : y ≤ base p := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
  · unfold base
    positivity
  · rw [base_cube]; exact h
theorem parameter_nonneg (p : ℕ) : 0 ≤ parameter p := by
  unfold parameter
  split <;> positivity
theorem parameter_upper {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r)
    (h : 1 ≤ r^2*p) : parameter p ≤ r := by
  unfold parameter
  split
  · apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<p))).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, sq_sqrt (by positivity : (0:ℝ)≤p), one_pow]
  · exact hr
theorem bound_from_cubes {p : ℕ} {y : ℝ} (hp : 0 < p)
    (hu : parameter p ≤ y) (hy : y ≤ 9/20)
    (hc : ∀ j : ℕ, j ≤ 5 → cost y j ^ 3 ≤ (margin p)^3 * (p:ℝ)^j)
    (ht : (parameter p = 0 ∧ 7/6 ≤ base p) ∨ 5/3 ≤ base p)
    (e : ℕ) : cost (parameter p) e ≤ margin p * base p ^ e := by
  have hn := parameter_nonneg p
  have h₀ := base_pos hp
  have h₁ := margin_one p
  have low (j : ℕ) (hj : j ≤ 5) : cost (parameter p) j ≤ margin p * base p ^ j := by
    apply (cost_mono hn hu j).trans
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    · exact mul_nonneg (by linarith) (by positivity)
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 3, pow_mul, base_cube]
    exact hc j hj
  induction e with
  | zero => exact low _ (by decide)
  | succ j ih =>
    by_cases hj : j+1 ≤ 5
    · exact low _ hj
    have h5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h₀.le)
    rcases ht with ⟨he,ht⟩|ht
    · rw [he, nonsplit, nonsplit, Nat.cast_succ]
      nlinarith
    · have hb := cost_lower hn (hu.trans hy) j
      have hs := (step_bounds hn (hu.trans hy) (j+1)).2
      rw [cost]
      nlinarith
theorem nonsplit_large {p : ℕ} (hp : 8 ≤ p) (hx : p % 4 ≠ 1) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  have h₂ : 2 ≤ base p := base_ge (by exact_mod_cast (show 2^3 ≤ p by omega))
  have hm := margin_one p
  rw [parameter, if_neg hx, nonsplit]
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    nlinarith
theorem split_large {p : ℕ} (hp : 27 ≤ p) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  have h₃ : 3 ≤ base p := base_ge (by exact_mod_cast (show 3^3 ≤ p by omega))
  have hm := margin_one p
  have hn := parameter_nonneg p
  have hu : parameter p ≤ 1/3 := by
    apply parameter_upper (by omega) (by norm_num)
    have : (27:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  induction e with
  | zero => simpa [cost] using hm
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    cases j with
    | zero => simp only [cost, step]; linarith
    | succ j =>
      have hy : parameter p ≤ 9/20 := by linarith
      have hb := cost_lower hn hy (j+1)
      rw [Nat.cast_succ] at hb
      have hs := (step_bounds hn hy (j+1+1)).2
      rw [cost]
      nlinarith
theorem small_two (e : ℕ) : cost (parameter 2) e ≤ margin 2 * base 2 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩
theorem small_three (e : ℕ) : cost (parameter 3) e ≤ margin 3 * base 3 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩
theorem small_seven (e : ℕ) : cost (parameter 7) e ≤ margin 7 * base 7 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩
theorem small_five (e : ℕ) : cost (parameter 5) e ≤ margin 5 * base 5 ^ e := by
  apply bound_from_cubes (y := 4473/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))
theorem small_thirteen (e : ℕ) : cost (parameter 13) e ≤ margin 13 * base 13 ^ e := by
  apply bound_from_cubes (y := 2774/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))
theorem small_seventeen (e : ℕ) : cost (parameter 17) e ≤ margin 17 * base 17 ^ e := by
  apply bound_from_cubes (y := 2426/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))
theorem prime_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  by_cases h : 27 ≤ p
  · exact split_large h e
  by_cases ht : 8 ≤ p ∧ p % 4 ≠ 1
  · exact nonsplit_large ht.1 ht.2 e
  have hs : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 := by
    have hn : 2 ≤ p := hp.two_le
    have H : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 9 ∧ p ≠ 21 ∧ p ≠ 25 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intro he <;> subst p <;> revert hp <;> decide
    omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_two e
  · exact small_three e
  · exact small_five e
  · exact small_seven e
  · exact small_thirteen e
  · exact small_seventeen e
end LatticeTriangles.ErrorSum
end

section
namespace LatticeDivisors
def S (a : ℕ) := ∑ d ∈ (2*a).divisors, d
def Witness (n : ℕ) : Prop :=
  ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
    u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
    6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u)
end LatticeDivisors
end

section
namespace LatticeDivisors
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
abbrev Factors := List (ℕ × ℕ)
def product : Factors → ℕ
  | [] => 1
  | (p,e)::xs => p^e * product xs
def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geometric p e + p^(e+1)
def value : Factors → ℕ
  | [] => 1
  | (p,e)::xs => geometric p e * value xs
def valid : Factors → Bool
  | [] => true
  | (p,_)::xs => decide (Nat.Prime p) && decide (Nat.Coprime p (product xs)) && valid xs
theorem geometric_eq (p e : ℕ) :
    geometric p e = ∑ k ∈ Finset.range (e+1), p^k := by
  induction e with
  | zero => simp [geometric]
  | succ e ih => rw [geometric,ih,Finset.sum_range_succ _ (e+1)]
theorem sigma_value (xs : Factors) (hv : valid xs = true) :
    σ 1 (product xs) = value xs := by
  induction xs with
  | nil => simp [product,value]
  | cons a xs ih =>
    rcases a with ⟨p,e⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [product, isMultiplicative_sigma.map_mul_of_coprime (hv.1.2.pow_left e),
      sigma_one_apply_prime_pow hv.1.1, ih hv.2, value, geometric_eq]
theorem S_value {m : ℕ} {xs : Factors} (h : product xs = 2*m) (hv : valid xs = true) :
    S m = value xs := by
  unfold S
  rw [← sigma_one_apply, ← h]
  exact sigma_value xs hv
theorem S_prime_mul {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hs : 2*b < p) :
    S (b*p) = S b * (p+1) := by
  have hc : Nat.Coprime (2*b) p := by
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hs)).symm
  have hsp : σ 1 p = p+1 := by
    rw [sigma_one_apply,hp.divisors,Finset.sum_pair hp.ne_one.symm]
    omega
  unfold S
  rw [← mul_assoc, ← sigma_one_apply, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hc,hsp]
end LatticeDivisors
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {a b n p s v : ℕ}
def mass (n : ℕ) : ℝ := (σ 1 n : ℕ)
theorem mass_sum (n : ℕ) : mass n = ∑ d ∈ n.divisors, (d : ℝ) := by
  simp [mass,sigma_apply]
theorem mass_pos (hn : 0 < n) : 0 < mass n := by
  rw [mass_sum]
  exact sum_pos (fun i hi => by exact_mod_cast Nat.pos_of_mem_divisors hi)
    ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
theorem mass_mul (hc : a.Coprime b) : mass (a*b) = mass a * mass b := by
  simp only [mass,isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul]
theorem mass_one : mass 1 = 1 := by simp [mass]
theorem mass_pow (hp : p.Prime) (e : ℕ) :
    mass (p^e) = ∑ i ∈ range (e+1), (p:ℝ)^i := by
  rw [mass_sum,Nat.sum_divisors_prime_pow hp]
  simp
theorem next_mass (hp : p.Prime) (e : ℕ) :
    mass (p^(e+1)) = p * mass (p^e) + 1 := by
  rw [mass_pow hp,mass_pow hp,sum_range_succ' _ (e+1),mul_sum]
  simp [pow_succ,mul_comm]
theorem mass_geometric (hp : p.Prime) (e : ℕ) :
    mass (p^e) * ((p:ℝ)-1) = (p:ℝ)^(e+1)-1 := by
  induction e with
  | zero => simp [mass_one]
  | succ e ih =>
    rw [next_mass hp,pow_succ _ (e+1)]
    linear_combination (p:ℝ)*ih
theorem mass_pow_mono (hp : p.Prime) (e j : ℕ) :
    mass (p^e) ≤ mass (p^(e+j)) := by
  rw [mass_pow hp,mass_pow hp]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by positivity)
theorem ratio_prime (hp : p.Prime) {t : ℕ} (ht : 0 < t) (hc : p.Coprime t) (e : ℕ) :
    mass (p*(p^e*t)) / mass (p^e*t) = p + 1 / mass (p^e) := by
  rw [← mul_assoc,← pow_succ',mass_mul (hc.pow_left (e+1)),mass_mul (hc.pow_left e),
    next_mass hp]
  have hm := mass_pos ht
  have h := mass_pos (pow_pos hp.pos e)
  field_simp
theorem ratio_drops (hp : p.Prime) (hn : 0 < n) (hv : 0 < v) :
    mass (p*(n*v)) / mass (n*v) ≤ mass (p*n) / mass n ∧
      (p.Coprime v → mass (p*(n*v)) / mass (n*v) = mass (p*n) / mass n) := by
  obtain ⟨e,t,hpt,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨j,w,hpw,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv.ne' p hp.ne_one
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hw : 0 < w := Nat.pos_of_mul_pos_left hv
  have hc := hp.coprime_iff_not_dvd.mpr hpt
  have hd := hp.coprime_iff_not_dvd.mpr hpw
  rw [show p^e*t*(p^j*w) = p^(e+j)*(t*w) by rw [pow_add]; ring,
    ratio_prime hp (mul_pos ht hw) (hc.mul_right hd) (e+j),ratio_prime hp ht hc e]
  constructor
  · exact add_le_add le_rfl (one_div_le_one_div_of_le (mass_pos (pow_pos hp.pos e))
      (mass_pow_mono hp e j))
  · intro h
    have hj : j = 0 := by
      by_contra hj
      exact hp.coprime_iff_not_dvd.mp h (dvd_mul_of_dvd_left (dvd_pow_self _ hj) _)
    simp [hj]
theorem ratio_mul (hn : 0 < n) (hv : 0 < v) (hs : 0 < s) :
    mass (s*(n*v)) / mass (n*v) ≤ mass (s*n) / mass n ∧
      (s.Coprime v → mass (s*(n*v)) / mass (n*v) = mass (s*n) / mass n) := by
  induction s using Nat.recOnMul generalizing n with
  | zero => omega
  | one => simp [(mass_pos (mul_pos hn hv)).ne',(mass_pos hn).ne']
  | prime p hp => exact ratio_drops hp hn hv
  | mul i j hi hj =>
    have hi0 : 0 < i := Nat.pos_of_mul_pos_right hs
    have hj0 : 0 < j := Nat.pos_of_mul_pos_left hs
    have factor (x : ℕ) (hx : 0 < x) :
        mass (i*j*x) / mass x = (mass (i*(j*x)) / mass (j*x)) * (mass (j*x) / mass x) := by
      rw [mul_assoc,div_mul_div_cancel₀ (mass_pos (mul_pos hj0 hx)).ne']
    rw [factor _ (mul_pos hn hv),factor _ hn]
    have h₁ := hi (mul_pos hj0 hn) hi0
    rw [mul_assoc j n v] at h₁
    have h₂ := hj hn hj0
    constructor
    · exact mul_le_mul h₁.1 h₂.1
        (div_nonneg (mass_pos (mul_pos hj0 (mul_pos hn hv))).le (mass_pos (mul_pos hn hv)).le)
        (div_nonneg (mass_pos (mul_pos hi0 (mul_pos hj0 hn))).le (mass_pos (mul_pos hj0 hn)).le)
    · intro hc
      rw [h₁.2 hc.coprime_mul_right,h₂.2 hc.coprime_mul_left]
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {m n p : ℕ}
def splitPart (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then p else 1)^e
def core (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then 1 else p)^e
theorem split_mul (hm : 0 < m) (hn : 0 < n) :
    splitPart (m*n) = splitPart m * splitPart n := by
  rw [splitPart,Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun a => pow_zero _) (fun a i j => pow_add _ i j)
theorem core_mul (hm : 0 < m) (hn : 0 < n) : core (m*n) = core m * core n := by
  rw [core,Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun a => pow_zero _) (fun a i j => pow_add _ i j)
theorem at_prime (hp : p.Prime) :
    splitPart p = (if p % 4 = 1 then p else 1) ∧
    core p = (if p % 4 = 1 then 1 else p) := by
  simp [splitPart,core,hp.factorization,Finsupp.prod_single_index]
theorem at_power (hp : p.Prime) (e : ℕ) :
    splitPart (p^e) = (if p % 4 = 1 then p else 1)^e ∧
    core (p^e) = (if p % 4 = 1 then 1 else p)^e := by
  induction e with
  | zero => simp [splitPart,core]
  | succ e ih =>
    rw [pow_succ,split_mul (pow_pos hp.pos e) hp.pos,core_mul (pow_pos hp.pos e) hp.pos,
      ih.1, ih.2,(at_prime hp).1,(at_prime hp).2,pow_succ,pow_succ]
    exact ⟨rfl,rfl⟩
theorem parts (hn : 0 < n) : splitPart n * core n = n := by
  unfold splitPart core
  rw [← Finsupp.prod_mul]
  conv => rhs; rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  congr 1
  funext p e
  split <;> simp
theorem split_pos (hn : 0 < n) : 0 < splitPart n :=
  Nat.pos_of_mul_pos_right (show 0 < splitPart n * core n by rw [parts hn]; exact hn)
theorem core_pos (hn : 0 < n) : 0 < core n :=
  Nat.pos_of_mul_pos_left (show 0 < splitPart n * core n by rw [parts hn]; exact hn)
theorem split_dvd (hn : 0 < n) : splitPart n ∣ n := ⟨_,(parts hn).symm⟩
theorem core_dvd (hn : 0 < n) : core n ∣ n :=
  ⟨splitPart n,by rw [mul_comm,parts hn]⟩
theorem prime_away (hp : p.Prime) (n : ℕ) :
    (p % 4 = 1 → p.Coprime (core n)) ∧ (p % 4 ≠ 1 → p.Coprime (splitPart n)) := by
  constructor <;> intro h <;> simp only [core,splitPart,Finsupp.prod] <;>
    apply Nat.Coprime.prod_right <;> intro q hq <;> apply Nat.Coprime.pow_right <;> split
  all_goals try exact Nat.coprime_one_right _
  all_goals
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hq' := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
    rcases (Nat.dvd_prime hq').mp hd with e|e
    · exact hp.ne_one e
    · subst p; contradiction
theorem parts_coprime (n : ℕ) : (splitPart n).Coprime (core n) := by
  apply Nat.coprime_of_dvd'
  intro p hp h₁ h₂
  by_cases h : p % 4 = 1
  · exact (hp.coprime_iff_not_dvd.mp ((prime_away hp n).1 h) h₂).elim
  · exact (hp.coprime_iff_not_dvd.mp ((prime_away hp n).2 h) h₁).elim
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {m n p : ℕ} {A : ℕ → ℝ}
def AreaBounds (A : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 1 ≤ A n ∧ A n ≤ 11 / 7) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n
noncomputable def weightedSum (A : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ f ∈ s.divisors, ((s/f).totient : ℝ) * A f
noncomputable def average (A : ℕ → ℝ) (s : ℕ) : ℝ := weightedSum A s / s
theorem totient_total (s : ℕ) : (∑ f ∈ s.divisors, ((s/f).totient : ℝ)) = s := by
  norm_cast
  rw [Nat.sum_div_divisors _ Nat.totient,Nat.sum_totient]
theorem average_bounds (ha : AreaBounds A) (hn : 0 < n) :
    1 ≤ average A n ∧ average A n ≤ 11 / 7 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [average,le_div_iff₀ hn',div_le_iff₀ hn']
  constructor
  · rw [one_mul,← totient_total n,weightedSum]
    exact sum_le_sum fun i hi =>
      le_mul_of_one_le_right (by positivity) (ha.1 i (Nat.pos_of_mem_divisors hi)).1
  · rw [mul_comm,← totient_total n,sum_mul,weightedSum]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (ha.1 i (Nat.pos_of_mem_divisors hi)).2 (by positivity)
theorem average_formula (A : ℕ → ℝ) (hn : 0 < n) :
    average A n = ∑ f ∈ n.divisors, A f / f *
      ∏ p ∈ (n/f).primeFactors, (1 - (p:ℝ)⁻¹) := by
  rw [average,weightedSum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro f hf
  have hf₀ : (f:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hf).ne'
  have hn₀ : (n:ℝ) ≠ 0 := by positivity
  have tot (t : ℕ) : (t.totient:ℝ) = (t:ℝ) *
      ∏ p ∈ t.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have eq := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors t)
    push_cast at eq
    exact eq
  rw [tot,Nat.cast_div (Nat.dvd_of_mem_divisors hf) hf₀]
  field_simp
theorem factor_gcd {i j : ℕ} (hi : i ∣ m) (hc : j.Coprime m) :
    (i*j).gcd m = i := by
  obtain ⟨k,rfl⟩ := hi
  rw [Nat.gcd_mul_left,hc.coprime_mul_left_right.gcd_eq_one,mul_one]
theorem divisor_sum (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (F : ℕ → ℝ) :
    (∑ t ∈ (m*n).divisors, F t) =
      ∑ i ∈ m.divisors, ∑ j ∈ n.divisors, F (i*j) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun u => u.1*u.2) (fun d => (d.gcd m,d.gcd n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    rcases mem_product.mp h with ⟨hi,hj⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hi)
      (Nat.dvd_of_mem_divisors hj),(mul_pos hm hn).ne'⟩
  · intro d _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩⟩
  · rintro ⟨i,j⟩ h
    rcases mem_product.mp h with ⟨hi,hj⟩
    have hd := Nat.dvd_of_mem_divisors hi
    have he := Nat.dvd_of_mem_divisors hj
    exact Prod.ext (factor_gcd hd (hc.symm.coprime_dvd_left he))
      (by change (i*j).gcd n = j; rw [mul_comm,factor_gcd he (hc.coprime_dvd_left hd)])
  · intro d hd
    exact (hc.gcd_mul d).symm.trans (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd))
  · intro u _
    rfl
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {p t : ℕ} {A : ℕ → ℝ}
noncomputable def localSum (B : ℕ → ℝ) (p e : ℕ) : ℝ :=
  ∑ i ∈ range (e+1), ((p^(e-i)).totient:ℝ) * B i
theorem local_step (B : ℕ → ℝ) (hp : p.Prime) (e : ℕ) :
    localSum B p (e+1) = p * localSum B p e + (B (e+1) - B e) := by
  rw [localSum,localSum,sum_range_succ _ (e+1),sum_range_succ _ e,sum_range_succ _ e]
  have h : (∑ i ∈ range e, ((p^(e+1-i)).totient:ℝ) * B i) =
      p * ∑ i ∈ range e, ((p^(e-i)).totient:ℝ) * B i := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    have he : e+1-i = e-i+1 := by omega
    rw [he,pow_succ',Nat.totient_mul_of_prime_of_dvd hp (dvd_pow_self _ (by omega)),
      Nat.cast_mul,mul_assoc]
  rw [h]
  simp only [Nat.sub_self,Nat.add_sub_cancel_left,pow_zero,Nat.totient_one,
    Nat.cast_one,one_mul,pow_one,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  ring
theorem weighted_local (A : ℕ → ℝ) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    weightedSum A (p^e*t) =
      ∑ d ∈ t.divisors, ((t/d).totient:ℝ) * localSum (fun i => A (p^i*d)) p e := by
  rw [weightedSum,divisor_sum (pow_pos hp.pos e) ht (hc.pow_left e),
    Nat.sum_divisors_prime_pow hp,sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  rw [localSum,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hie : i ≤ e := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd' := Nat.dvd_of_mem_divisors hd
  have hpi : p^i ∣ p^e := pow_dvd_pow p hie
  have cp : (p^e / p^i).Coprime (t/d) :=
    Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hpi) (Nat.div_dvd_of_dvd hd') (hc.pow_left e)
  rw [← Nat.div_mul_div_comm hpi hd',Nat.totient_mul cp,Nat.cast_mul,
    Nat.div_eq_of_eq_mul_left (pow_pos hp.pos i)
      (show p^e = p^(e-i)*p^i by rw [← pow_add,Nat.sub_add_cancel hie])]
  ring
theorem increment (A : ℕ → ℝ) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) =
      ∑ d ∈ t.divisors, ((t/d).totient:ℝ) * (A (p^(e+1)*d) - A (p^e*d)) := by
  rw [weighted_local A hp ht hc,weighted_local A hp ht hc,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [local_step _ hp]
  ring
theorem increment_bounds (ha : AreaBounds A) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    0 ≤ weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) ∧
    weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) ≤ 4 / 7 * t := by
  rw [increment A hp ht hc e]
  constructor
  · refine sum_nonneg ?_
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (ha.2 _ _ (mul_pos (pow_pos hp.pos _) hd')
        (mul_dvd_mul (pow_dvd_pow p (Nat.le_succ e)) (dvd_refl d))))
  · rw [mul_comm,← totient_total t,sum_mul]
    refine sum_le_sum ?_
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [(ha.1 _ (mul_pos (pow_pos hp.pos e) hd')).1,
      (ha.1 _ (mul_pos (pow_pos hp.pos (e+1)) hd')).2]
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {A : ℕ → ℝ} {m n p t : ℕ}
noncomputable def reciprocal (n : ℕ) : ℝ := mass n / n
theorem reciprocal_pos (hn : 0 < n) : 0 < reciprocal n :=
  div_pos (mass_pos hn) (by positivity)
theorem reciprocal_mul (hc : m.Coprime n) :
    reciprocal (m*n) = reciprocal m * reciprocal n := by
  rw [reciprocal,reciprocal,reciprocal,Nat.cast_mul,mass_mul hc,div_mul_div_comm]
theorem reciprocal_sum (hn : 0 < n) :
    reciprocal n = ∑ d ∈ n.divisors, 1 / (d:ℝ) := by
  unfold reciprocal
  rw [mass_sum,← Nat.sum_div_divisors n (fun k => (k:ℝ)),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro d hd
  have hd₀ : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn₀ : (n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd₀]
  field_simp
theorem reciprocal_mono (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    reciprocal m ≤ reciprocal n := by
  rw [reciprocal_sum hm,reciprocal_sum hn]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans h,hn.ne'⟩)
    (fun _ _ _ => by positivity)
theorem average_change (ha : AreaBounds A) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    0 ≤ average A (p^(e+1)*t) - average A (p^e*t) ∧
    (p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t)) ≤ 4/7 := by
  have h (j : ℕ) : weightedSum A (p^j*t) = (p:ℝ)^j * t * average A (p^j*t) := by
    have := hp.pos
    unfold average
    push_cast
    field_simp
  obtain ⟨hl,hu⟩ := increment_bounds ha hp ht hc e
  have eq : weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) =
      (p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t)) * t := by
    rw [h (e+1),h e,pow_succ (p:ℝ)]
    ring
  rw [eq] at hl hu
  have ht' : (0:ℝ) < t := by positivity
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hl ht') (by positivity),
    le_of_mul_le_mul_right hu ht'⟩
theorem prime_limit (hp : p.Prime) (h5 : 5 ≤ p) (e : ℕ) :
    (4/7:ℝ) * p * mass (p^e) ≤ (p:ℝ)^(e+1) := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hm := mass_pos (pow_pos hp.pos e)
  calc
    _ ≤ ((p:ℝ)-1) * mass (p^e) := mul_le_mul_of_nonneg_right (by linarith) hm.le
    _ ≤ _ := by rw [mul_comm,mass_geometric hp]; linarith
theorem average_step (ha : AreaBounds A) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 0 < n) :
    average A n ≤ average A (p*n) ∧
    average A (p*n) / reciprocal (p*n) ≤ average A n / reciprocal n := by
  obtain ⟨e,t,hpt,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hc := hp.coprime_iff_not_dvd.mpr hpt
  have hp' := hp.pos
  obtain ⟨hl,hu⟩ := average_change ha hp ht hc e
  rw [← mul_assoc,← pow_succ']
  refine ⟨sub_nonneg.mp hl,?_⟩
  have hprod : ((p:ℝ) * mass (p^e)) * (average A (p^(e+1)*t) - average A (p^e*t))
      ≤ average A (p^e*t) := by
    have hm := mass_pos (pow_pos hp.pos e)
    apply le_trans _ (average_bounds ha hn).1
    have hd : (p:ℝ) * mass (p^e) ≤ (p:ℝ)^(e+1) * (7/4) := by
      linarith only [prime_limit hp h5 e]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hl
      _ = ((p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t))) * (7/4) := by ring
      _ ≤ 1 := by linarith only [hu]
  rw [div_le_div_iff₀ (reciprocal_pos (mul_pos (pow_pos hp.pos _) ht)) (reciprocal_pos hn),
    reciprocal_mul (hc.pow_left e),reciprocal_mul (hc.pow_left (e+1)),
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (reciprocal_pos ht).le
  rw [reciprocal, reciprocal, next_mass hp, Nat.cast_pow, Nat.cast_pow, pow_succ (p:ℝ)]
  field_simp
  linarith only [hprod]
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {A : ℕ → ℝ} {m n p : ℕ}
noncomputable def W (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  reciprocal (core n) * average A (splitPart n)
theorem W_pos (ha : AreaBounds A) (hn : 0 < n) : 0 < W A n :=
  mul_pos (reciprocal_pos (core_pos hn))
    (lt_of_lt_of_le zero_lt_one (average_bounds ha (split_pos hn)).1)
theorem normalized (A : ℕ → ℝ) (hn : 0 < n) :
    W A n / reciprocal n = average A (splitPart n) / reciprocal (splitPart n) := by
  have h : reciprocal n = reciprocal (splitPart n) * reciprocal (core n) :=
    (congrArg reciprocal (parts hn)).symm.trans (reciprocal_mul (parts_coprime n))
  have hc := reciprocal_pos (core_pos hn)
  have hs := reciprocal_pos (split_pos hn)
  rw [W,h]
  field_simp
theorem growth_prime (ha : AreaBounds A) (hp : p.Prime) (hn : 0 < n) :
    W A n ≤ W A (p*n) ∧ W A (p*n) / reciprocal (p*n) ≤ W A n / reciprocal n := by
  rw [normalized A (mul_pos hp.pos hn),normalized A hn]
  unfold W
  rw [split_mul hp.pos hn,core_mul hp.pos hn,(at_prime hp).1,(at_prime hp).2]
  by_cases h : p % 4 = 1
  · have h5 : 5 ≤ p := by have := hp.two_le; omega
    simp only [if_pos h,one_mul]
    have g := average_step ha hp h5 (split_pos hn)
    exact ⟨mul_le_mul_of_nonneg_left g.1 (reciprocal_pos (core_pos hn)).le,g.2⟩
  · simp only [if_neg h,one_mul]
    exact ⟨mul_le_mul_of_nonneg_right
      (reciprocal_mono (core_pos hn) (mul_pos hp.pos (core_pos hn)) (dvd_mul_left _ _))
      (zero_le_one.trans (average_bounds ha (split_pos hn)).1),le_rfl⟩
theorem growth_multi (ha : AreaBounds A) (hm : 0 < m) (hn : 0 < n) :
    W A n ≤ W A (m*n) ∧ W A (m*n) / reciprocal (m*n) ≤ W A n / reciprocal n := by
  induction m using Nat.recOnMul generalizing n with
  | zero => omega
  | one => simp
  | prime p hp => exact growth_prime ha hp hn
  | mul a b ia ib =>
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    have left := ia (Nat.pos_of_mul_pos_right hm) (mul_pos hb hn)
    have right := ib hb hn
    rw [mul_assoc]
    exact ⟨right.1.trans left.1,left.2.trans right.2⟩
theorem normalized_eq (A : ℕ → ℝ) (hm : 0 < m) (hn : 0 < n) (h : splitPart m = 1) :
    W A (m*n) / reciprocal (m*n) = W A n / reciprocal n := by
  rw [normalized A (mul_pos hm hn),normalized A hn,split_mul hm hn,h,one_mul]
theorem growth (ha : AreaBounds A) (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    1 ≤ W A n / W A m ∧ W A n / W A m ≤ reciprocal n / reciprocal m ∧
      (splitPart (n/m) = 1 → W A n / W A m = reciprocal n / reciprocal m) := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left _ hm,mul_comm m k]
  obtain ⟨h₁,h₂⟩ := growth_multi ha hk hm
  have hw := W_pos ha hm
  have hp := reciprocal_pos hm
  have hq := reciprocal_pos (mul_pos hk hm)
  rw [one_le_div hw,div_le_div_iff₀ hw hp,div_eq_div_iff hw.ne' hp.ne']
  rw [div_le_div_iff₀ hq hp] at h₂
  refine ⟨h₁,by simpa only [mul_comm (reciprocal (k*m))] using h₂,?_⟩
  intro heq
  have hu := normalized_eq A hk hm heq
  rw [div_eq_div_iff hq.ne' hp.ne'] at hu
  simpa only [mul_comm (reciprocal (k*m))] using hu
theorem W_even (ha : AreaBounds A) (hn : 0 < n) : 3 / 2 ≤ W A (2*n) := by
  have h₀ : 3 / 2 ≤ W A 2 := by
    rw [W,(at_prime Nat.prime_two).1,(at_prime Nat.prime_two).2]
    have h₂ : reciprocal 2 = 3/2 := by
      have h₁ : mass 2 = 3 := by
        have h := next_mass Nat.prime_two 0
        norm_num [mass_one] at h
        exact h
      norm_num [reciprocal,h₁]
    simp only [show 2%4 ≠ 1 by decide,ite_false,h₂]
    exact le_mul_of_one_le_right (by norm_num) (average_bounds ha (by decide : 0 < 1)).1
  rw [mul_comm 2 n]
  exact h₀.trans (growth_multi ha hn (by decide : 0 < 2)).1
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open LatticeDivisors
variable {A : ℕ → ℝ} {b x n s u k v : ℕ}
theorem reciprocal_step (hx : 0 < x) (hs : 0 < s) :
    reciprocal (s*x) / reciprocal x = (mass (s*x) / mass x) / s := by
  have := mass_pos hx
  rw [reciprocal,reciprocal,Nat.cast_mul]
  field_simp
theorem step_ratio (ha : AreaBounds A) (hx : 0 < x) (hv : 0 < v) (hs : 0 < s) :
    W A (s*(x*v)) / W A (x*v) ≤ (mass (s*x) / mass x) / s ∧
    (splitPart s = 1 → s.Coprime v →
      W A (s*(x*v)) / W A (x*v) = (mass (s*x) / mass x) / s) := by
  have hxv := mul_pos hx hv
  have h := (growth ha hxv (mul_pos hs hxv) (dvd_mul_left _ _)).2
  rw [Nat.mul_div_cancel _ hxv,reciprocal_step hxv hs] at h
  have r := ratio_mul hx hv hs
  constructor
  · exact h.1.trans (div_le_div_of_nonneg_right r.1 (by positivity))
  · intro h₁ h₂
    rw [h.2 h₁,r.2 h₂]
theorem exchange (ha : AreaBounds A) (hx : 0 < x) (hv : 0 < v)
    (hs : 0 < s) (hu : 0 < u) (hk : 0 < k) (hd : u ∣ k)
    (he : splitPart u = 1) (hc : u.Coprime v) :
    W A (s*(x*v)) * mass (u*x) * s ≤ W A (k*(x*v)) * mass (s*x) * u := by
  have hw := W_pos ha (mul_pos hx hv)
  have hm := mass_pos hx
  have hl := (step_ratio ha hx hv hs).1
  have hr := (step_ratio ha hx hv hu).2 he hc
  have hk' := (growth ha (mul_pos hu (mul_pos hx hv)) (mul_pos hk (mul_pos hx hv))
    (mul_dvd_mul hd (dvd_refl (x*v)))).1
  rw [one_le_div (W_pos ha (mul_pos hu (mul_pos hx hv)))] at hk'
  have hp : 0 < (mass (u*x) / mass x) / u := by
    have := mass_pos (mul_pos hu hx)
    positivity
  have hq : 0 < (mass (s*x) / mass x) / s := by
    have := mass_pos (mul_pos hs hx)
    positivity
  have h : W A (s*(x*v)) / W A (x*v) * ((mass (u*x) / mass x) / u) ≤
      W A (k*(x*v)) / W A (x*v) * ((mass (s*x) / mass x) / s) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hp.le
      _ = W A (u*(x*v)) / W A (x*v) * ((mass (s*x) / mass x) / s) := by rw [hr,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk' hw.le) hq.le
  field_simp at h
  linarith only [h]
theorem nonsplit_choices (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) : 0 < u ∧ splitPart u = 1 := by
  have h (e : ℕ) : splitPart (2^e) = 1 := by
    simp [(at_power Nat.prime_two e).1]
  have h₂ : splitPart 2 = 1 := by simpa using h 1
  have h₃ : splitPart 3 = 1 := by norm_num [(at_prime Nat.prime_three).1]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,h₂⟩
  · exact ⟨by decide,h₃⟩
  · exact ⟨by decide,h 2⟩
  · exact ⟨by decide,by
      change splitPart (2*3) = 1
      rw [split_mul (by decide) (by decide),h₂,h₃,mul_one]⟩
  · exact ⟨by decide,h 3⟩
  · exact ⟨by decide,h 4⟩
noncomputable def mainWeight (A : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := W A (2*n) / z
theorem S_eq (x : ℕ) : (S x : ℝ) = mass (2*x) := by rw [S,mass_sum,Nat.cast_sum]
theorem replacement (ha : AreaBounds A) {z : ℝ} (hz : 0 < z)
    (hb : 0 < b) (hs : 0 < s) (hv : 0 < v) (hk : 0 < k)
    (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) (hd : u ∣ k) (hc : u.Coprime (b*s*v)) :
    mainWeight A z (b*s*v) * S (b*u) * s ≤ mainWeight A z (b*k*v) * S (b*s) * u := by
  obtain ⟨hu',he⟩ := nonsplit_choices hu
  have h := exchange ha (show 0 < 2*b by omega) hv hs hu' hk hd he hc.coprime_mul_left_right
  rw [mainWeight,mainWeight,S_eq,S_eq,show 2*(b*s*v) = s*(2*b*v) by ring,
    show 2*(b*k*v) = k*(2*b*v) by ring,show 2*(b*u) = u*(2*b) by ring,
    show 2*(b*s) = s*(2*b) by ring]
  field_simp
  linarith only [h]
end LatticeTriangles.Weight
end

section
namespace OMA.R_oeis_a372916_R1_H2_R1
open A372916Box (rayCount)
open LatticeDivisors (S Witness)
abbrev clean (n : ℕ) := ∀ p ∈ n.primeFactors, p%4 ≠ 1
def D (n : ℕ) := if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
def J (p r : ℕ) :=
  (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
def C (p n : ℕ) := ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
def U (n : ℕ) := C 1 n - if D n = 1 then 0 else C (D n) n
def H (n : ℕ) := ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    2*rayCount n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*rayCount n + H n)
def H2 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n
def H3 : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*rayCount n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u
def H4 : Prop :=
  ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n → Witness n
def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ rayCount n < rayCount m
end OMA.R_oeis_a372916_R1_H2_R1
end

section
namespace OMA.R_oeis_a372916_R1
open OMA.S_oeis_a372916
variable {n : ℕ}
lemma sort_perm {l r : List ℕ} (h : l.Perm r) :
    l.mergeSort (· ≤ ·) = r.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) _ (List.pairwise_insertionSort _ _)
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.perm_insertionSort _ _).symm)
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l
  simpa using hp
lemma flip_length (a b : GridPoint n) : squaredLength a b = squaredLength b a := by
  unfold squaredLength
  rw [← neg_sub (b.1.val : ℤ) (a.1.val : ℤ), ← neg_sub (b.2.val : ℤ) (a.2.val : ℤ),
    Int.natAbs_neg, Int.natAbs_neg]
lemma flip (a b c : GridPoint n) :
    twiceArea a b c = twiceArea b a c ∧ triangleSignature a b c = triangleSignature b a c := by
  constructor
  · unfold twiceArea
    rw [← Int.natAbs_neg]
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length b a, sort_perm (List.Perm.refl _),
        sort_perm (List.Perm.cons _ (List.Perm.swap _ _ []))]
lemma rotate (a b c : GridPoint n) :
    twiceArea a b c = twiceArea c a b ∧ triangleSignature a b c = triangleSignature c a b := by
  constructor
  · unfold twiceArea
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length c a, flip_length c b, sort_perm (List.Perm.refl _)]
    exact (sort_perm (List.perm_append_comm (l₁ := [squaredLength a c, squaredLength b c])
        (l₂ := [squaredLength a b]))).symm
lemma gap (a b : ℕ) : ((a : ℤ) - b).natAbs = a.dist b := by
  rw [Nat.dist]
  omega
lemma anchored (a b c : GridPoint n)
    (he : (((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨
            (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val))) ∧
          (((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨
            (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val)))) :
    ∃ p q x y : ℕ, p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧
      twiceArea a b c = ((p : ℤ) * y - (q : ℤ) * x).natAbs ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let p := a.1.val.dist b.1.val
  let q := a.2.val.dist b.2.val
  let x := a.1.val.dist c.1.val
  let y := a.2.val.dist c.2.val
  refine ⟨p,q,x,y,?_,?_,?_,?_,?_,?_⟩
  · unfold p Nat.dist; omega
  · unfold q Nat.dist; omega
  · unfold x Nat.dist; omega
  · unfold y Nat.dist; omega
  · unfold twiceArea
    have hor : (((b.1.val : ℤ) - a.1.val = p ∧ (c.1.val : ℤ) - a.1.val = x) ∨
        ((b.1.val : ℤ) - a.1.val = -(p : ℤ) ∧ (c.1.val : ℤ) - a.1.val = -(x : ℤ))) := by
      unfold p x Nat.dist; omega
    have ver : (((b.2.val : ℤ) - a.2.val = q ∧ (c.2.val : ℤ) - a.2.val = y) ∨
        ((b.2.val : ℤ) - a.2.val = -(q : ℤ) ∧ (c.2.val : ℤ) - a.2.val = -(y : ℤ))) := by
      unfold q y Nat.dist; omega
    rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases ver with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
      rw [h₁,h₂,h₃,h₄]
    all_goals first | (rw [← Int.natAbs_neg]; congr 1; ring1) | (congr 1; ring1)
  · have h₁ : b.1.val.dist c.1.val = p.dist x := by unfold p x Nat.dist; omega
    have h₂ : b.2.val.dist c.2.val = q.dist y := by unfold q y Nat.dist; omega
    unfold triangleSignature squaredLength
    simp only [gap,h₁,h₂]
    exact sort_perm (List.Perm.refl _)
lemma oriented (a b c : GridPoint n) (hn : 0 < n) (ha : twiceArea a b c = 2*n) :
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let extreme (a b c : GridPoint n) :=
    ((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨ (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val)) ∧
    ((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨ (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val))
  have pick : ∃ i j k : GridPoint n, extreme i j k ∧ twiceArea i j k = 2*n ∧
      triangleSignature a b c = triangleSignature i j k := by
    have h : extreme a b c ∨ extreme b a c ∨ extreme c a b := by unfold extreme; omega
    rcases h with h | h | h
    · exact ⟨a,b,c,h,ha,rfl⟩
    · exact ⟨b,a,c,h,(flip a b c).1.symm.trans ha, (flip a b c).2⟩
    exact ⟨c,a,b,h,(rotate a b c).1.symm.trans ha, (rotate a b c).2⟩
  obtain ⟨i,j,k,h,ha',hs⟩ := pick
  obtain ⟨p,q,x,y,hp,hq,hx,hy,he,hs'⟩ := anchored i j k h
  rw [he, Int.natAbs_eq_iff] at ha'
  rcases ha' with hpos | hneg
  · have eq : p*y = q*x+2*n := by exact_mod_cast (sub_eq_iff_eq_add'.mp hpos)
    exact ⟨p,q,x,y,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
      hp,hq,hx,hy,eq,hs.trans hs'⟩
  have eq : x*q = y*p+2*n := by
    have h : (q : ℤ)*x = p*y + ↑(2*n) := by linarith
    rw [mul_comm x, mul_comm y]
    exact_mod_cast h
  refine ⟨x,y,p,q,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
    hx,hy,hp,hq,eq,?_⟩
  rw [hs,hs',Nat.dist_comm x p,Nat.dist_comm y q]
  exact (sort_perm (List.Perm.refl _)).symm.trans (sort_perm (List.Perm.swap _ _ _))
lemma line_iff (u v d x y : ℕ) (hu : 0 < u) (hcop : Nat.Coprime u v) :
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d) / u
    u*y = v*x+d ↔ ∃ k : ℕ, x = a + k*u ∧ y = b + k*v := by
  intro a b
  have hpos : 0 < (u : ℤ) := by exact_mod_cast hu
  have bez := Nat.gcd_eq_gcd_ab u v
  rw [hcop.gcd_eq_one, Nat.cast_one] at bez
  let z := -((d : ℤ) * Nat.gcdB u v)
  have ha : (a : ℤ) = z % u := Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
  have hb : u*b = v*a+d := by
    apply Nat.mul_div_cancel'
    rw [← Int.natCast_dvd_natCast]
    push_cast
    refine ⟨(d : ℤ) * Nat.gcdA u v - (v : ℤ) * (z / u), ?_⟩
    have hq := Int.emod_add_mul_ediv z u
    rw [← ha] at hq
    change (a : ℤ) + (u : ℤ) * (z / u) = -(↑d * Nat.gcdB u v) at hq
    linear_combination (v : ℤ) * hq + (d : ℤ) * bez
  constructor
  · intro he
    have hmod : x % u = a := by
      apply Int.natCast_inj.mp
      rw [ha, Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      refine ⟨(x : ℤ) * Nat.gcdA u v + (y : ℤ) * Nat.gcdB u v, ?_⟩
      have hh : (u : ℤ)*y = v*x+d := by exact_mod_cast he
      unfold z
      linear_combination (x : ℤ) * bez - (Nat.gcdB u v) * hh
    have hx : x = a + x/u*u := by rw [← hmod, mul_comm (x/u), Nat.mod_add_div]
    refine ⟨x/u,hx, Nat.mul_left_cancel hu ?_⟩
    rw [he, mul_add, hb]
    calc
      _ = v * (a + x/u*u) + d := congrArg (fun t => v*t+d) hx
      _ = _ := by ring
  rintro ⟨k,rfl,rfl⟩
  rw [mul_add, hb]
  ring
lemma ray_iff (p q x y n : ℕ) (hp : 0 < p) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    (x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n) ↔
    ∃ k : ℕ, k ≤ n / max u v ∧ g ∣ 2*n ∧ x ≤ n ∧ y ≤ n ∧ x = a + k*u ∧ y = b + k*v := by
  intro g u v d a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hpu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hqv : g*v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hpu; omega
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have he (hd : g ∣ 2*n) : p*y = q*x + 2*n ↔ u*y = v*x + d := by
    have hd' : g*d = 2*n := Nat.mul_div_cancel' hd
    have heq : g * (u*y) = g * (v*x+d) ↔ u*y = v*x+d :=
      ⟨Nat.mul_left_cancel hg, congrArg _⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc g v, hpu, hqv, hd'] at heq
    exact heq
  constructor
  · rintro ⟨hx,hy,heq⟩
    have hd : g ∣ 2*n := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (show g ∣ q from Nat.gcd_dvd_right p q) x)).mpr (heq ▸ dvd_mul_of_dvd_left
        (show g ∣ p from Nat.gcd_dvd_left p q) y)
    obtain ⟨k,h₁,h₂⟩ := (line_iff u v d x y hu hc).mp ((he hd).mp heq)
    refine ⟨k,?_,hd,hx,hy,h₁,h₂⟩
    apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact (Nat.le_add_left _ _).trans (h₂ ▸ hy : b + k*v ≤ n)
    rw [max_eq_left h]
    exact (Nat.le_add_left _ _).trans (h₁ ▸ hx : a + k*u ≤ n)
  rintro ⟨k,_,hd,hx,hy,h₁,h₂⟩
  exact ⟨hx,hy,(he hd).mpr ((line_iff u v d x y hu hc).mpr ⟨k,h₁,h₂⟩)⟩
def signatures : ℕ → Finset (List ℕ) := fun n : ℕ =>
    (((List.range n).flatMap fun i =>
      let p := i + 1
      (List.range (n+1)).flatMap fun q =>
        let g := Nat.gcd p q
        let u := p / g
        let v := q / g
        let d := 2*n / g
        let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
        let b := (v*a+d) / u
        (List.range (n / max u v + 1)).filterMap fun k =>
          let x := a + k*u
          let y := b + k*v
          if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
            some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
          else none).toFinset : Finset (List ℕ))
lemma mem_signatures (l : List ℕ) : l ∈ signatures n ↔
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
    l = [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  simp only [signatures, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    List.mem_filterMap, ite_eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, or_false, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl⟩
    refine ⟨i+1,q,_,_,Nat.succ_pos _,hi,hq,hx,hy,?_,hl.symm⟩
    exact ((ray_iff _ _ _ _ _ (Nat.succ_pos i)).mpr ⟨k,hk,hd,hx,hy,rfl,rfl⟩).2.2
  rintro ⟨_ | i,q,x,y,hp,hi,hq,hx,hy,he,hl⟩
  · omega
  obtain ⟨k,hk,hd,_,_,h₁,h₂⟩ := (ray_iff _ _ _ _ _ hp).mp ⟨hx,hy,he⟩
  subst x y
  exact ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl.symm⟩
theorem grid_eq_ray (n : ℕ) : triangleCount n = A372916Box.rayCount n := by
  change triangleCount n = (signatures n).card
  apply congrArg Finset.card
  ext l
  rw [mem_signatures]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨hn,ha⟩,rfl⟩
    exact oriented a b c hn ha
  rintro ⟨p,q,x,y,hp,hpn,hqn,hxn,hyn,he,rfl⟩
  let a : GridPoint n := (0,0)
  let b : GridPoint n := (⟨p,by omega⟩,⟨q,by omega⟩)
  let c : GridPoint n := (⟨x,by omega⟩,⟨y,by omega⟩)
  refine ⟨(a,b,c),⟨by omega,?_⟩,?_⟩
  · simp only [a,b,c,twiceArea,Fin.val_zero,Nat.cast_zero,sub_zero]
    apply Int.natAbs_eq_iff.mpr
    left
    apply sub_eq_iff_eq_add'.mpr
    exact_mod_cast he
  · simp only [a,b,c,triangleSignature,squaredLength,Fin.val_zero,Nat.cast_zero,zero_sub,
      Int.natAbs_neg,Int.natAbs_natCast,gap]
    exact sort_perm (List.Perm.refl _)
end OMA.R_oeis_a372916_R1
end

section
namespace A372916Box
inductive K where
  | tip
  | fork (l : K) (v : ℕ) (r : K)
noncomputable def pushK (x : ℕ) (tree : K) : K :=
  K.rec (motive := fun _ => K) (.fork .tip x .tip)
    (fun l a r il ir => Bool.rec (Bool.rec (.fork l a r) (.fork il a r) (Nat.ble (Nat.succ x) a))
                          (.fork l a ir) (Nat.ble (Nat.succ a) x)) tree
noncomputable def mass (tree : K) : ℕ :=
  K.rec (motive := fun _ => ℕ) 0 (fun _ _ _ bl br => Nat.succ (Nat.add bl br)) tree
def cp (a b : ℕ) := Nat.add (Nat.mul (Nat.add a b) (Nat.add a b)) a
def symK (a b c : ℕ) :=
  cp (cp (Nat.add a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul (Nat.add a b) c)))
    (Nat.mul a (Nat.mul b c))
def scramble (t : ℕ) : ℕ :=
  Nat.add t (Nat.mul (Nat.mul (Nat.mod t 1000003) 1000003)
    1000000000000000000000000000000000000000000000000000000000000)
def tag (a b c : ℕ) := scramble (symK a b c)
noncomputable def recordK (p q x y : ℕ) (s : K) : K :=
  let a := Nat.add (Nat.mul p p) (Nat.mul q q)
  let b := Nat.add (Nat.mul x x) (Nat.mul y y)
  let t := Nat.sub p x
  let z := Nat.add (Nat.sub q y) (Nat.sub y q)
  let c := Nat.add (Nat.mul t t) (Nat.mul z z)
  pushK (tag a b c) s
noncomputable def visit (p q u v a b : ℕ) (t : K) (g : ℕ) : K :=
  Nat.rec (motive := fun _ => K) t (fun i r =>
    let y := Nat.add b (Nat.mul i v)
    Bool.rec r (recordK p q (Nat.add a (Nat.mul i u)) y r) (Nat.ble y p)) g
noncomputable def block (n p q : ℕ) (s : K) : K :=
  let g := Nat.gcd p q
  let u := Nat.div p g
  let v := Nat.div q g
  let d := Nat.div (Nat.add n n) g
  let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
  let b := Nat.div (Nat.add (Nat.mul v a) d) u
  Bool.rec s (visit p q u v a b s g) (Nat.beq (Nat.mod (Nat.add n n) g) 0)
noncomputable def row (n p : ℕ) (s : K) : K :=
  Nat.rec (motive := fun _ => K) s
    (fun q t => block n p q t) p.succ
noncomputable def generateK (n : ℕ) : K :=
  Nat.rec (motive := fun _ => K) K.tip
    (fun i t => row n i.succ t) n
noncomputable def cnt (n : ℕ) := mass (generateK n)
def keys : K → Finset ℕ
  | .tip => ∅
  | .fork l a r => insert a (keys l ∪ keys r)
def ordered : K → Prop
  | .tip => True
  | .fork l a r => ordered l ∧ ordered r ∧
      (∀ b ∈ keys l, b < a) ∧ (∀ b ∈ keys r, a < b)
lemma mass_eq {t : K} (h : ordered t) : mass t = (keys t).card := by
  induction t with
  | tip => simp [mass, keys]
  | fork l a r il ir =>
    obtain ⟨hl, hr, h₁, h₂⟩ := h
    have ha : a ∉ keys l ∪ keys r := by
      simp only [Finset.mem_union]
      rintro (ha|ha)
      · exact lt_irrefl a (h₁ a ha)
      · exact lt_irrefl a (h₂ a ha)
    have hd : Disjoint (keys l) (keys r) := by
      apply Finset.disjoint_left.mpr
      exact fun b hbl hbr => (h₁ b hbl).asymm (h₂ b hbr)
    change mass l + mass r + 1 = (insert a (keys l ∪ keys r)).card
    rw [il hl, ir hr, Finset.card_insert_of_notMem ha, Finset.card_union_of_disjoint hd]
lemma push_ok (x : ℕ) (t : K) (h : ordered t) :
    ordered (pushK x t) ∧ keys (pushK x t) = insert x (keys t) := by
  induction t with
  | tip =>
    change ordered (.fork .tip x .tip) ∧ keys (.fork .tip x .tip) = _
    simp [ordered, keys]
  | fork l a r il ir =>
    obtain ⟨hl, hr, h₁, h₂⟩ := h
    have hu : pushK x (.fork l a r) =
        Bool.rec (motive := fun _ => K)
          (Bool.rec (motive := fun _ => K) (.fork l a r) (.fork (pushK x l) a r)
            (Nat.ble x.succ a)) (.fork l a (pushK x r)) (Nat.ble a.succ x) := rfl
    rw [hu]
    rcases lt_trichotomy a x with hax | hax | hax
    · have he : Nat.ble a.succ x = true := Nat.ble_eq.mpr hax
      rw [he]
      obtain ⟨hv,hk⟩ := ir hr
      change ordered (.fork l a (pushK x r)) ∧ keys (.fork l a (pushK x r)) = _
      simp only [ordered, keys, hv, hl, hk, true_and]
      refine ⟨⟨h₁, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert]
        rintro b (rfl|hb)
        · exact hax
        · exact h₂ b hb
      ext b
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · subst x
      have he : Nat.ble a.succ a = false := by simp [Bool.eq_false_iff, Nat.ble_eq]
      rw [he]
      change ordered (.fork l a r) ∧ keys (.fork l a r) = _
      exact ⟨⟨hl,hr,h₁,h₂⟩, by simp [keys]⟩
    · have he : Nat.ble a.succ x = false := by simp [Bool.eq_false_iff, Nat.ble_eq]; omega
      have hf : Nat.ble x.succ a = true := Nat.ble_eq.mpr hax
      rw [he,hf]
      obtain ⟨hv,hk⟩ := il hl
      change ordered (.fork (pushK x l) a r) ∧ keys (.fork (pushK x l) a r) = _
      simp only [ordered, keys, hv, hr, hk, true_and]
      refine ⟨⟨?_,h₂⟩, ?_⟩
      · simp only [Finset.mem_insert]
        rintro b (rfl|hb)
        · exact hax
        · exact h₁ b hb
      ext b
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
lemma cp_lt {a b c d : ℕ} (h : a+b < c+d) : cp a b < cp c d := by
  have hh : (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) := Nat.mul_self_le_mul_self h
  change (a+b)*(a+b)+a < (c+d)*(c+d)+c
  nlinarith
lemma cp_inj {a b c d : ℕ} (he : cp a b = cp c d) : a = c ∧ b = d := by
  have h : a+b = c+d := le_antisymm
    (le_of_not_gt fun h => (cp_lt h).ne he.symm)
    (le_of_not_gt fun h => (cp_lt h).ne he)
  change (a+b)*(a+b)+a = (c+d)*(c+d)+c at he
  rw [h] at he
  omega
lemma scramble_inj : Function.Injective scramble := by
  let M : ℕ := 1000000000000000000000000000000000000000000000000000000000000
  have hu (a : ℕ) : scramble a % 1000003 = a % 1000003 := by
    change (a + a % 1000003 * 1000003 * M) % 1000003 = a % 1000003
    rw [mul_right_comm, Nat.add_mul_mod_self_right]
  intro a b h
  have eq := (hu a).symm.trans ((congrArg (· % 1000003) h).trans (hu b))
  change a + a % 1000003 * 1000003 * M = b + b % 1000003 * 1000003 * M at h
  rw [eq] at h
  exact Nat.add_right_cancel h
lemma tag_eq {a b c d e f : ℕ} :
    tag a b c = tag d e f ↔
    a+b+c = d+e+f ∧ a*b+(a+b)*c = d*e+(d+e)*f ∧ a*(b*c) = d*(e*f) := by
  unfold tag symK
  rw [scramble_inj.eq_iff, add_assoc, add_assoc d e f]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := cp_inj h
    exact ⟨(cp_inj h₁).1, (cp_inj h₁).2, h₂⟩
  · rintro ⟨h₁,h₂,h₃⟩
    change cp (cp (a+(b+c)) (a*b+(a+b)*c)) (a*(b*c)) =
      cp (cp (d+(e+f)) (d*e+(d+e)*f)) (d*(e*f))
    rw [h₁,h₂,h₃]
lemma tag_swap (a b c : ℕ) : tag a b c = tag b a c := by
  rw [tag_eq]
  constructor
  · ring
  constructor <;> ring
lemma tag_last (a b c : ℕ) : tag a b c = tag a c b := by
  rw [tag_eq]
  constructor
  · ring
  constructor <;> ring
lemma tag_tail {a b c e f : ℕ} (h : tag a b c = tag a e f) :
    [a,b,c].Perm [a,e,f] := by
  obtain ⟨s,t,_⟩ := tag_eq.mp h
  have hbc : b+c = e+f := by omega
  have hp : b*c = e*f := by
    have te : a*(b+c)+b*c = a*(e+f)+e*f := by linear_combination t
    rw [hbc] at te
    exact Nat.add_left_cancel te
  have root : ((b : ℤ)-e)*(b-f) = 0 := by
    have hbc' : (b : ℤ)+c = e+(f : ℤ) := by exact_mod_cast hbc
    have hp' : (b : ℤ)*c = e*(f : ℤ) := by exact_mod_cast hp
    linear_combination b * hbc' - hp'
  rcases mul_eq_zero.mp root with he|hf
  · have : b = e := by omega
    have : c = f := by omega
    subst e f
    exact List.Perm.refl _
  · have : b = f := by omega
    have : c = e := by omega
    subst f e
    exact List.Perm.cons a (List.Perm.swap _ _ _)
lemma tag_perm {a b c d e f : ℕ} (h : tag a b c = tag d e f) :
    [a,b,c].Perm [d,e,f] := by
  obtain ⟨s,t,u⟩ := tag_eq.mp h
  have s' : (a : ℤ)+b+c = (d : ℤ)+e+f := by exact_mod_cast s
  have t' : (a : ℤ)*b+(a+b)*c = (d : ℤ)*e+(d+e)*f := by exact_mod_cast t
  have u' : (a : ℤ)*(b*c) = (d : ℤ)*(e*f) := by exact_mod_cast u
  have root : ((a : ℤ)-d)*(a-e)*(a-f) = 0 := by
    linear_combination (a:ℤ)^2 * s' - (a:ℤ) * t' + u'
  simp only [mul_eq_zero, sub_eq_zero, Nat.cast_inj] at root
  rcases root with (rfl|rfl)|rfl
  · exact tag_tail h
  · rw [tag_swap d] at h
    exact (tag_tail h).trans (List.Perm.swap _ _ _)
  · rw [tag_last d, tag_swap d] at h
    exact ((tag_tail h).trans (List.Perm.swap _ _ _)).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))
def triple (a b c : ℕ) := [a,b,c].insertionSort (· ≤ ·)
def label : List ℕ → ℕ
  | [a,b,c] => tag a b c
  | _ => 0
lemma label_triple (a b c : ℕ) : label (triple a b c) = tag a b c := by
  by_cases h₁ : a ≤ b <;> by_cases h₂ : a ≤ c <;> by_cases h₃ : b ≤ c <;>
    simp [triple, h₁, h₂, h₃, label]
  all_goals rw [tag_eq]; refine ⟨?_,?_,?_⟩ <;> ring
lemma triple_eq {a b c d e f : ℕ} (h : tag a b c = tag d e f) :
    triple a b c = triple d e f := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  exact (List.perm_insertionSort _ _).trans
    ((tag_perm h).trans (List.perm_insertionSort _ _).symm)
def sig (p q x y : ℕ) :=
  tag (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2)
lemma line_iff (u v d x y : ℕ) (hu : 0 < u) (hcop : Nat.Coprime u v) :
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d) / u
    u*y = v*x+d ↔ ∃ k : ℕ, x = a + k*u ∧ y = b + k*v := by
  intro a b
  have hpos : 0 < (u : ℤ) := by exact_mod_cast hu
  have bez := Nat.gcd_eq_gcd_ab u v
  rw [hcop.gcd_eq_one, Nat.cast_one] at bez
  let z := -((d : ℤ) * Nat.gcdB u v)
  have ha : (a : ℤ) = z % u := Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
  have hb : u*b = v*a+d := by
    apply Nat.mul_div_cancel'
    rw [← Int.natCast_dvd_natCast]
    push_cast
    refine ⟨(d : ℤ) * Nat.gcdA u v - (v : ℤ) * (z / u), ?_⟩
    have hq := Int.emod_add_mul_ediv z u
    rw [← ha] at hq
    change (a : ℤ) + (u : ℤ) * (z / u) = -(↑d * Nat.gcdB u v) at hq
    linear_combination (v : ℤ) * hq + (d : ℤ) * bez
  constructor
  · intro he
    have hmod : x % u = a := by
      apply Int.natCast_inj.mp
      rw [ha, Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      refine ⟨(x : ℤ) * Nat.gcdA u v + (y : ℤ) * Nat.gcdB u v, ?_⟩
      have hh : (u : ℤ)*y = v*x+d := by exact_mod_cast he
      unfold z
      linear_combination (x : ℤ) * bez - (Nat.gcdB u v) * hh
    have hx : x = a + x/u*u := by rw [← hmod, mul_comm (x/u), Nat.mod_add_div]
    refine ⟨x/u,hx, Nat.mul_left_cancel hu ?_⟩
    rw [he, mul_add, hb]
    calc
      _ = v * (a + x/u*u) + d := congrArg (fun t => v*t+d) hx
      _ = _ := by ring
  rintro ⟨k,rfl,rfl⟩
  rw [mul_add, hb]
  ring
lemma ray_iff (p q x y n : ℕ) (hp : 0 < p) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    (x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n) ↔
    ∃ k : ℕ, k ≤ n / max u v ∧ g ∣ 2*n ∧ x ≤ n ∧ y ≤ n ∧ x = a + k*u ∧ y = b + k*v := by
  intro g u v d a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hpu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hqv : g*v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hpu; omega
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have he (hd : g ∣ 2*n) : p*y = q*x + 2*n ↔ u*y = v*x + d := by
    have hd' : g*d = 2*n := Nat.mul_div_cancel' hd
    have heq : g * (u*y) = g * (v*x+d) ↔ u*y = v*x+d :=
      ⟨Nat.mul_left_cancel hg, congrArg _⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc g v, hpu, hqv, hd'] at heq
    exact heq
  constructor
  · rintro ⟨hx,hy,heq⟩
    have hd : g ∣ 2*n := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (show g ∣ q from Nat.gcd_dvd_right p q) x)).mpr (heq ▸ dvd_mul_of_dvd_left
        (show g ∣ p from Nat.gcd_dvd_left p q) y)
    obtain ⟨k,h₁,h₂⟩ := (line_iff u v d x y hu hc).mp ((he hd).mp heq)
    refine ⟨k,?_,hd,hx,hy,h₁,h₂⟩
    apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      exact (Nat.le_add_left _ _).trans (h₂ ▸ hy : b + k*v ≤ n)
    rw [max_eq_left h]
    exact (Nat.le_add_left _ _).trans (h₁ ▸ hx : a + k*u ≤ n)
  rintro ⟨k,_,hd,hx,hy,h₁,h₂⟩
  exact ⟨hx,hy,(he hd).mpr ((line_iff u v d x y hu hc).mpr ⟨k,h₁,h₂⟩)⟩
lemma mem_raw {n : ℕ} (l : List ℕ) : l ∈ (raw n).toFinset ↔
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
    l = [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  simp only [raw, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    List.mem_filterMap, ite_eq_iff, Option.some.injEq, reduceCtorEq,
    and_false, or_false, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl⟩
    refine ⟨i+1,q,_,_,Nat.succ_pos _,hi,hq,hx,hy,?_,hl.symm⟩
    exact ((ray_iff _ _ _ _ _ (Nat.succ_pos i)).mpr ⟨k,hk,hd,hx,hy,rfl,rfl⟩).2.2
  rintro ⟨_ | i,q,x,y,hp,hi,hq,hx,hy,he,hl⟩
  · omega
  obtain ⟨k,hk,hd,_,_,h₁,h₂⟩ := (ray_iff _ _ _ _ _ hp).mp ⟨hx,hy,he⟩
  subst x y
  exact ⟨i,hi,q,hq,k,hk,⟨hd,hx,hy⟩,hl.symm⟩
def covered (n z : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ ∃ q : ℕ, q ≤ p ∧ ∃ x y : ℕ,
    x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y
lemma pivot_sig {p q x y : ℕ} (hp : p ≤ x) (hq : q ≤ y) :
    sig p q x y = sig x y (x-p) (y-q) := by
  have ha : p.dist x = x-p := by unfold Nat.dist; omega
  have hb : q.dist y = y-q := by unfold Nat.dist; omega
  have hc : x.dist (x-p) = p := by unfold Nat.dist; omega
  have hd : y.dist (y-q) = q := by unfold Nat.dist; omega
  unfold sig
  rw [ha, hb, hc, hd, tag_swap, tag_last (x^2+y^2)]
lemma forward {n p q x y : ℕ} (_hn : 0 < n) (hp : 0 < p) (hpn : p ≤ n) (hxn : x ≤ n)
    (hwide : max q y ≤ max p x) (hd : p*y = q*x + 2*n) : covered n (sig p q x y) := by
  rcases lt_or_ge x p with hxp | hpx
  · exact ⟨p,hp,hpn,q,by omega,x,y,hxp,by omega,hd,rfl⟩
  have hqy : q ≤ y := by
    by_contra! h
    have e := Nat.mul_le_mul hpx h.le
    rw [mul_comm x q] at e
    omega
  refine ⟨x,by omega,hxn,y,by omega,x-p,y-q,by omega,by omega,?_,pivot_sig hpx hqy⟩
  rw [Nat.mul_sub, Nat.mul_sub, mul_comm y x, mul_comm x q, mul_comm y p]
  have he := Nat.mul_le_mul_left x hqy
  rw [mul_comm x q] at he
  have he' := Nat.mul_le_mul_right y hpx
  omega
lemma orient {n p q x y : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hpn : p ≤ n) (hqn : q ≤ n) (hxn : x ≤ n) (hyn : y ≤ n)
    (hd : p*y = q*x + 2*n) : covered n (sig p q x y) := by
  rcases le_total (max q y) (max p x) with h|h
  · exact forward hn hp hpn hxn h hd
  have hy : 0 < y := by
    by_contra! he
    rw [show y = 0 by omega, mul_zero] at hd
    omega
  have e : sig p q x y = sig y x q p := by
    unfold sig
    rw [add_comm (y^2), add_comm (q^2), Nat.dist_comm y q, Nat.dist_comm x p,
      add_comm ((q.dist y)^2), tag_swap]
  rw [e]
  exact forward hn hy hyn hqn (by omega) (by rw [mul_comm y p, mul_comm x q, hd])
lemma image_raw {n : ℕ} (hn : 0 < n) (z : ℕ) :
    z ∈ (raw n).toFinset.image label ↔ covered n z := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨p,q,x,y,hp,ha,hb,hc,hd,he,rfl⟩ := (mem_raw l).mp hl
    rw [show [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) =
          triple (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2) from rfl, label_triple]
    exact orient hn hp ha hb hc hd he
  · rintro ⟨p,hp,ha,q,hb,x,y,hc,hd,he,rfl⟩
    refine ⟨triple (p^2+q^2) (x^2+y^2) ((p.dist x)^2+(q.dist y)^2),?_,label_triple _ _ _⟩
    exact (mem_raw _).mpr ⟨p,q,x,y,hp,ha,by omega,by omega,by omega,he,rfl⟩
lemma label_inj (n : ℕ) : Set.InjOn label ↑(raw n).toFinset := by
  intro l hl m hm eq
  obtain ⟨p,q,x,y,_,_,_,_,_,_,rfl⟩ := (mem_raw l).mp hl
  obtain ⟨p',q',x',y',_,_,_,_,_,_,rfl⟩ := (mem_raw m).mp hm
  apply triple_eq
  exact (label_triple _ _ _).symm.trans (eq.trans (label_triple _ _ _))
def Spec (f : K → K) (P : ℕ → Prop) : Prop :=
  ∀ t, ordered t → ordered (f t) ∧ ∀ z, z ∈ keys (f t) ↔ z ∈ keys t ∨ P z
lemma spec_congr {f : K → K} {P Q : ℕ → Prop}
    (h : Spec f P) (e : ∀ z, P z ↔ Q z) : Spec f Q := by
  intro t ht
  obtain ⟨ho,he⟩ := h t ht
  exact ⟨ho, fun z => (he z).trans (or_congr_right (e z))⟩
lemma spec_loop (m : ℕ) (f : ℕ → K → K) (P : ℕ → ℕ → Prop)
    (h : ∀ i < m, Spec (f i) (P i)) :
    Spec (fun t => Nat.rec (motive := fun _ => K) t f m)
      (fun z => ∃ i < m, P i z) := by
  induction m with
  | zero =>
    intro t ht
    refine ⟨ht, fun z => ?_⟩
    simp
  | succ m ih =>
    intro t ht
    obtain ⟨ht',he⟩ := ih (fun i hi => h i (by omega)) t ht
    obtain ⟨hu,hv⟩ := h m (by omega) _ ht'
    refine ⟨hu, fun z => ?_⟩
    change z ∈ keys (f m (Nat.rec (motive := fun _ => K) t f m)) ↔ _
    rw [hv z, he z]
    constructor
    · rintro ((hz|⟨i,hi,hp⟩)|hz)
      · exact Or.inl hz
      · exact Or.inr ⟨i,by omega,hp⟩
      · exact Or.inr ⟨m,by omega,hz⟩
    · rintro (hz|⟨i,hi,hp⟩)
      · exact Or.inl (Or.inl hz)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · exact Or.inl (Or.inr ⟨i,hi',hp⟩)
      · exact Or.inr hp
lemma spec_test (b : Bool) {f : K → K} {P : ℕ → Prop} (h : Spec f P) :
    Spec (fun t => Bool.rec (motive := fun _ => K) t (f t) b)
      (fun z => b = true ∧ P z) := by
  cases b with
  | true => simpa [Spec] using h
  | false =>
    intro t ht
    refine ⟨ht, fun z => ?_⟩
    simp
def rtag (p q x y : ℕ) :=
  tag (p*p+q*q) (x*x+y*y) ((p-x)*(p-x)+(q-y+(y-q))*(q-y+(y-q)))
lemma spec_record (p q x y : ℕ) :
    Spec (recordK p q x y) (fun z => z = rtag p q x y) := by
  intro t ht
  obtain ⟨h,e⟩ := push_ok (rtag p q x y) t ht
  refine ⟨h, fun z => ?_⟩
  change z ∈ keys (pushK (rtag p q x y) t) ↔ _
  rw [e, Finset.mem_insert, or_comm]
lemma spec_visit (p q u v a b g : ℕ) :
    Spec (fun t => visit p q u v a b t g)
      (fun z => ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) := by
  refine spec_loop g (fun i t => Bool.rec (motive := fun _ => K)
      t (recordK p q (a+i*u) (b+i*v) t) (Nat.ble (b+i*v) p))
      (fun i z => b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) ?_
  intro i _
  exact spec_congr (spec_test _ (spec_record _ _ _ _)) (fun z => by rw [Nat.ble_eq])
lemma rtag_eq {p q x y : ℕ} (hx : x < p) :
    rtag p q x y = sig p q x y := by
  have e : Nat.dist p x = p-x := by unfold Nat.dist; omega
  unfold sig
  rw [e]
  simp only [rtag, Nat.dist, pow_two]
lemma spec_block0 (n p q : ℕ) :
    let g := Nat.gcd p q
    let u := p/g
    let v := q/g
    let d := 2*n/g
    let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
    let b := (v*a+d)/u
    Spec (block n p q) (fun z => g ∣ 2*n ∧
      ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) := by
  rw [two_mul]
  intro g u v d a b
  apply spec_congr (spec_test (Nat.beq ((n+n) % g) 0) (spec_visit p q u v a b g))
  intro z
  rw [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]
lemma spec_block {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) (q : ℕ) :
    Spec (block n p q) (fun z => ∃ x y : ℕ,
      x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y) := by
  let g := Nat.gcd p q
  let u := p/g
  let v := q/g
  let d := 2*n/g
  let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
  let b := (v*a+d)/u
  have hgu : g*u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hgu
    exact hp.ne hgu
  have ha : a < u := by
    have hu' : (0:ℤ) < u := by exact_mod_cast hu
    exact (Int.toNat_lt (Int.emod_nonneg _ hu'.ne')).mpr (Int.emod_lt_of_pos _ hu')
  apply spec_congr (spec_block0 n p q)
  intro z
  change (g ∣ 2*n ∧ ∃ i < g, b+i*v ≤ p ∧ z = rtag p q (a+i*u) (b+i*v)) ↔ _
  constructor
  · rintro ⟨hd,i,hi,hy,rfl⟩
    have hx : a+i*u < p := by
      have e := Nat.mul_le_mul_right u hi
      change (i+1)*u ≤ g*u at e
      rw [Nat.add_mul, one_mul, hgu] at e
      omega
    have hk : i ≤ n / max u v := by
      apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
      rcases le_total u v with h|h
      · rw [max_eq_right h]
        exact (Nat.le_add_left _ _).trans (hy.trans hpn)
      · rw [max_eq_left h]
        exact (Nat.le_add_left _ _).trans (hx.le.trans hpn)
    exact ⟨a+i*u,b+i*v,hx,hy,((ray_iff p q _ _ n hp).mpr
      ⟨i,hk,hd,hx.le.trans hpn,hy.trans hpn,rfl,rfl⟩).2.2,rtag_eq hx⟩
  · rintro ⟨x,y,hx,hy,he,rfl⟩
    obtain ⟨i,_,hd,_,_,ha',hb'⟩ := (ray_iff p q x y n hp).mp ⟨by omega,by omega,he⟩
    change x = a+i*u at ha'
    change y = b+i*v at hb'
    subst x y
    refine ⟨hd,i,?_,hy,(rtag_eq hx).symm⟩
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    rw [hgu]
    omega
lemma spec_row {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) :
    Spec (row n p) (fun z => ∃ q : ℕ, q ≤ p ∧ ∃ x y : ℕ,
      x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y) := by
  refine spec_congr (spec_loop p.succ (block n p)
    (fun q z => ∃ x y : ℕ, x < p ∧ y ≤ p ∧ p*y = q*x + 2*n ∧ z = sig p q x y)
    (fun q _ => spec_block hp hpn q)) ?_
  intro z
  simp only [Nat.lt_succ_iff]
lemma tree_semantics (n : ℕ) : ordered (generateK n) ∧
    ∀ z, z ∈ keys (generateK n) ↔ covered n z := by
  obtain ⟨ho,hk⟩ := spec_loop n (fun i => row n i.succ)
    (fun i z => ∃ q : ℕ, q ≤ i.succ ∧ ∃ x y : ℕ,
      x < i.succ ∧ y ≤ i.succ ∧ i.succ*y = q*x + 2*n ∧ z = sig i.succ q x y)
    (fun i hi => spec_row (Nat.succ_pos i) hi) .tip (by simp [ordered])
  refine ⟨ho, fun z => (hk z).trans ?_⟩
  simp only [keys, Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨i,hi,hw⟩
    exact ⟨i.succ, Nat.succ_pos i, hi, hw⟩
  · rintro ⟨_ | i,hp,hi,hw⟩
    · omega
    exact ⟨i,hi,hw⟩
theorem all_sizes {n : ℕ} (hn : 0 < n) : (raw n).toFinset.card = cnt n := by
  obtain ⟨ho,he⟩ := tree_semantics n
  have hs : (raw n).toFinset.image label = keys (generateK n) := by
    ext z
    exact (image_raw hn z).trans (he z).symm
  rw [← Finset.card_image_iff.mpr (label_inj n), hs]
  exact (mass_eq ho).symm
end A372916Box
end

section
namespace A372916Box
set_option maxRecDepth 100000 in
lemma countSmall : ∀ n : Fin 6, cnt n.val = table[n.val]?.getD 0 := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count6 : cnt 6 = table[6]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count7 : cnt 7 = table[7]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count8 : cnt 8 = table[8]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count9 : cnt 9 = table[9]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count10 : cnt 10 = table[10]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count11 : cnt 11 = table[11]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count12 : cnt 12 = table[12]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count13 : cnt 13 = table[13]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count14 : cnt 14 = table[14]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count15 : cnt 15 = table[15]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count16 : cnt 16 = table[16]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count17 : cnt 17 = table[17]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count18 : cnt 18 = table[18]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count19 : cnt 19 = table[19]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count20 : cnt 20 = table[20]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count21 : cnt 21 = table[21]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count22 : cnt 22 = table[22]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count23 : cnt 23 = table[23]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count24 : cnt 24 = table[24]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count25 : cnt 25 = table[25]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count26 : cnt 26 = table[26]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count27 : cnt 27 = table[27]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count28 : cnt 28 = table[28]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count29 : cnt 29 = table[29]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count30 : cnt 30 = table[30]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count31 : cnt 31 = table[31]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count32 : cnt 32 = table[32]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count33 : cnt 33 = table[33]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count34 : cnt 34 = table[34]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count35 : cnt 35 = table[35]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count36 : cnt 36 = table[36]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count37 : cnt 37 = table[37]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count38 : cnt 38 = table[38]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count39 : cnt 39 = table[39]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count40 : cnt 40 = table[40]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count41 : cnt 41 = table[41]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count42 : cnt 42 = table[42]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count43 : cnt 43 = table[43]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count44 : cnt 44 = table[44]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count45 : cnt 45 = table[45]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count46 : cnt 46 = table[46]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count47 : cnt 47 = table[47]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count48 : cnt 48 = table[48]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count49 : cnt 49 = table[49]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count50 : cnt 50 = table[50]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count51 : cnt 51 = table[51]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count52 : cnt 52 = table[52]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count53 : cnt 53 = table[53]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count54 : cnt 54 = table[54]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count55 : cnt 55 = table[55]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count56 : cnt 56 = table[56]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count57 : cnt 57 = table[57]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count58 : cnt 58 = table[58]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count59 : cnt 59 = table[59]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count60 : cnt 60 = table[60]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count61 : cnt 61 = table[61]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count62 : cnt 62 = table[62]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count63 : cnt 63 = table[63]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count64 : cnt 64 = table[64]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count65 : cnt 65 = table[65]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count66 : cnt 66 = table[66]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count67 : cnt 67 = table[67]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count68 : cnt 68 = table[68]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count69 : cnt 69 = table[69]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count70 : cnt 70 = table[70]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count71 : cnt 71 = table[71]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count72 : cnt 72 = table[72]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count73 : cnt 73 = table[73]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count74 : cnt 74 = table[74]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count75 : cnt 75 = table[75]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count76 : cnt 76 = table[76]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count77 : cnt 77 = table[77]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count78 : cnt 78 = table[78]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count79 : cnt 79 = table[79]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count80 : cnt 80 = table[80]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count81 : cnt 81 = table[81]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count82 : cnt 82 = table[82]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count83 : cnt 83 = table[83]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count84 : cnt 84 = table[84]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count85 : cnt 85 = table[85]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count86 : cnt 86 = table[86]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count87 : cnt 87 = table[87]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count88 : cnt 88 = table[88]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count89 : cnt 89 = table[89]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count90 : cnt 90 = table[90]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count91 : cnt 91 = table[91]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count92 : cnt 92 = table[92]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count93 : cnt 93 = table[93]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count94 : cnt 94 = table[94]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count95 : cnt 95 = table[95]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count96 : cnt 96 = table[96]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count97 : cnt 97 = table[97]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count98 : cnt 98 = table[98]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count99 : cnt 99 = table[99]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count100 : cnt 100 = table[100]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count101 : cnt 101 = table[101]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count102 : cnt 102 = table[102]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count103 : cnt 103 = table[103]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count104 : cnt 104 = table[104]?.getD 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
lemma count105 : cnt 105 = table[105]?.getD 0 := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem initial_table : ∀ n, n ≤ 105 → rayCount n = table[n]?.getD 0 := by
  intro n hhi
  by_cases zero : n = 0
  · subst n; decide +kernel
  unfold rayCount
  rw [all_sizes (show 0 < n by omega)]
  by_cases hlo : 6 ≤ n
  · interval_cases n
    · exact count6
    · exact count7
    · exact count8
    · exact count9
    · exact count10
    · exact count11
    · exact count12
    · exact count13
    · exact count14
    · exact count15
    · exact count16
    · exact count17
    · exact count18
    · exact count19
    · exact count20
    · exact count21
    · exact count22
    · exact count23
    · exact count24
    · exact count25
    · exact count26
    · exact count27
    · exact count28
    · exact count29
    · exact count30
    · exact count31
    · exact count32
    · exact count33
    · exact count34
    · exact count35
    · exact count36
    · exact count37
    · exact count38
    · exact count39
    · exact count40
    · exact count41
    · exact count42
    · exact count43
    · exact count44
    · exact count45
    · exact count46
    · exact count47
    · exact count48
    · exact count49
    · exact count50
    · exact count51
    · exact count52
    · exact count53
    · exact count54
    · exact count55
    · exact count56
    · exact count57
    · exact count58
    · exact count59
    · exact count60
    · exact count61
    · exact count62
    · exact count63
    · exact count64
    · exact count65
    · exact count66
    · exact count67
    · exact count68
    · exact count69
    · exact count70
    · exact count71
    · exact count72
    · exact count73
    · exact count74
    · exact count75
    · exact count76
    · exact count77
    · exact count78
    · exact count79
    · exact count80
    · exact count81
    · exact count82
    · exact count83
    · exact count84
    · exact count85
    · exact count86
    · exact count87
    · exact count88
    · exact count89
    · exact count90
    · exact count91
    · exact count92
    · exact count93
    · exact count94
    · exact count95
    · exact count96
    · exact count97
    · exact count98
    · exact count99
    · exact count100
    · exact count101
    · exact count102
    · exact count103
    · exact count104
    · exact count105
  · exact countSmall ⟨n,by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma checked_record_list :
    ∀ n : Fin 106, ((∀ i : Fin n.val,
       (table[i.val]?.getD 0) < (table[n.val]?.getD 0)) ↔ n.val ∈ recordList) := by
  decide +kernel
theorem initial_records (n : ℕ) (h : n ≤ 105) : StrictRecord n ↔ n ∈ recordList := by
  have hc : (∀ i : Fin n, (table[i.val]?.getD 0) < (table[n]?.getD 0)) ↔ n ∈ recordList :=
    checked_record_list ⟨n, by omega⟩
  rw [← hc]
  constructor
  · intro hr i
    have t := hr i.val i.isLt
    rw [initial_table _ (by omega), initial_table n h] at t
    exact t
  · intro hl i hi
    rw [initial_table i (by omega),initial_table n h]
    exact hl ⟨i,hi⟩
end A372916Box
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
variable {n : ℕ}
def origin (n : ℕ) : GridPoint n := (0, 0)
def endpoint (hn : 2 ≤ n) : GridPoint n := (⟨2, Nat.lt_succ_of_le hn⟩, 0)
def apex (j : Fin n) : GridPoint n := (j.succ, Fin.last n)
def family (hn : 2 ≤ n) (j : Fin n) : List ℕ :=
  triangleSignature (origin n) (endpoint hn) (apex j)
theorem determinant (hn : 2 ≤ n) (j : Fin n) :
    twiceArea (origin n) (endpoint hn) (apex j) = 2*n := by
  simp [origin, endpoint, apex, twiceArea, Int.natAbs_mul]
theorem family_sum (hn : 2 ≤ n) (j : Fin n) :
    ((family hn j).sum : ℤ) = 6 + 2 * (n:ℤ)^2 + 2 * (j.val:ℤ)^2 := by
  rw [family, triangleSignature, (List.mergeSort_perm _ _).sum_eq]
  simp only [origin, endpoint, apex, squaredLength, Fin.val_zero, Fin.val_succ, Fin.val_last,
    List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_pow, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Int.natAbs_sq]
  ring
theorem count_lower (hn : 2 ≤ n) : n ≤ triangleCount n := by
  have hi : Function.Injective (family hn) := by
    intro i j he
    have hsq := (family_sum hn i).symm.trans ((congrArg
      (fun t : List ℕ => (t.sum : ℤ)) he).trans (family_sum hn j))
    have hval : (i.val : ℤ)^2 = (j.val : ℤ)^2 := by omega
    exact Fin.ext ((Nat.pow_left_inj (n := 2) (Nat.succ_ne_zero 1)).mp (by exact_mod_cast hval))
  refine le_trans (le_of_eq (Finset.card_fin n).symm) (Finset.card_le_card_of_injOn (family hn) ?_ hi.injOn)
  exact fun j _ => Finset.mem_image.mpr ⟨(origin n, endpoint hn, apex j),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn,
      determinant hn j⟩, rfl⟩
theorem records_infinite : (Set.ofPred IsRecord).Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  classical
  let c := (Finset.range (a+1)).sup triangleCount
  have h : ∃ n, c < triangleCount n :=
    ⟨c + 2, lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
      (count_lower (Nat.le_add_left _ _))⟩
  exact ⟨Nat.find h, fun _ hj => lt_of_le_of_lt (le_of_not_gt (Nat.find_min h hj)) (Nat.find_spec h),
    lt_of_not_ge fun hle => not_le_of_gt (Nat.find_spec h)
      (Finset.le_sup (f := triangleCount) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))⟩
open scoped Classical
theorem nth_strictMono : StrictMono (Nat.nth IsRecord) :=
  Nat.nth_strictMono records_infinite
theorem nth_record (j : ℕ) : IsRecord (Nat.nth IsRecord j) :=
  Nat.nth_mem_of_infinite records_infinite j
theorem prior_eq_count (n : ℕ) : priorRecordCount n = Nat.count IsRecord n :=
  (Nat.count_eq_card_filter_range _ _).symm
theorem nth_rank (j : ℕ) : priorRecordCount (Nat.nth IsRecord j) = j :=
  (prior_eq_count _).trans (Nat.count_nth_of_infinite records_infinite _)
theorem nth_inverse {n : ℕ} (h : IsRecord n) :
    Nat.nth IsRecord (priorRecordCount n) = n :=
  (congrArg (Nat.nth IsRecord) (prior_eq_count n)).trans (Nat.nth_count h)
theorem coprime_six (n : ℕ) : n.Coprime 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n :=
  (Nat.coprime_mul_iff_right (m := 2) (n := 3)).trans
    (and_congr (Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd)
      (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd))
theorem indexed_iff : RecordConjectures ↔
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  constructor
  · rintro ⟨h5, h4, h6, h32⟩
    have he : Nat.nth IsRecord 4 = 5 :=
      (congrArg (Nat.nth IsRecord) h4.symm).trans (nth_inverse h5)
    exact ⟨he, fun j => (coprime_six _).trans ((h6 _ (nth_record j)).trans
      ⟨fun h => nth_strictMono.injective (h.trans he.symm),
       fun h => (congrArg (Nat.nth IsRecord) h).trans he⟩),
      fun j h => h32 _ (nth_record j) (h.trans_eq (nth_rank j).symm)⟩
  rintro ⟨he, h6, h32⟩
  refine ⟨he ▸ nth_record 4,
    (congrArg priorRecordCount he.symm).trans (nth_rank 4), ?_,
    fun n hn h => nth_inverse hn ▸ h32 (priorRecordCount n) h⟩
  intro n hn
  rw [← coprime_six, ← nth_inverse hn, h6, ← he,
    nth_strictMono.injective.eq_iff]
end LatticeTriangles
end

section
namespace OMA.R_oeis_a372916_R1
open OMA.S_oeis_a372916
open A372916Box (rayCount table)
theorem grid_records (i : ℕ) (hi : i ≤ 105) :
    IsRecord i ↔ i ∈ A372916Box.recordList := by
  rw [← A372916Box.initial_records i hi]
  simp only [IsRecord, grid_eq_ray, A372916Box.StrictRecord]
open scoped Classical
theorem grid_rank (i : ℕ) (hi : i ≤ 106) :
    priorRecordCount i = ((Finset.range i).filter (· ∈ A372916Box.recordList)).card := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun n hn => grid_records n
    (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.mem_range.mp hn) hi))
theorem grid_nth (i j : ℕ) (hi : i ≤ 105) (hm : i ∈ A372916Box.recordList)
    (hr : ((Finset.range i).filter (· ∈ A372916Box.recordList)).card = j) :
    Nat.nth IsRecord j = i :=
  (congrArg (Nat.nth IsRecord) ((grid_rank i (Nat.le_succ_of_le hi)).trans hr).symm).trans
    (LatticeTriangles.nth_inverse ((grid_records i hi).mpr hm))
theorem fifth : Nat.nth IsRecord 4 = 5 :=
  grid_nth _ _ (by decide) (by decide) (by decide)
theorem thirty_second : Nat.nth IsRecord 31 = 105 :=
  grid_nth _ _ (by decide) (by decide) (by decide +kernel)
theorem past_prefix {j : ℕ} : 32 ≤ j ↔ 106 ≤ Nat.nth IsRecord j :=
  (LatticeTriangles.nth_strictMono.lt_iff_lt (a := 31) (b := j)).symm.trans
    (Iff.of_eq (congrArg (· < Nat.nth IsRecord j) thirty_second))
theorem early_coprime : ∀ i ∈ A372916Box.recordList, Nat.Coprime i 6 ↔ i = 5 := by
  decide +kernel
theorem tail_iff : RecordConjectures ↔ ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  rw [LatticeTriangles.indexed_iff]
  refine ⟨fun h i hi hr => ?_, fun tail =>
    ⟨fifth, ?_, fun j hj => tail _ (past_prefix.mp hj) (LatticeTriangles.nth_record j)⟩⟩
  · exact LatticeTriangles.nth_inverse hr ▸ h.2.2 (priorRecordCount i)
      (past_prefix.mpr ((LatticeTriangles.nth_inverse hr).symm ▸ hi))
  intro j
  rcases le_or_gt (Nat.nth IsRecord j) 105 with hj | hj
  · rw [early_coprime _ ((grid_records _ hj).mp (LatticeTriangles.nth_record j)),
      ← fifth, LatticeTriangles.nth_strictMono.injective.eq_iff]
  exact iff_of_false (fun hc => (LatticeTriangles.coprime_six _ |>.mp hc).1
    (dvd_trans (by decide : 2 ∣ 6) (tail _ hj (LatticeTriangles.nth_record j))))
    (ne_of_gt (lt_of_lt_of_le (by decide : 4 < 32) (past_prefix.mpr hj)))
def H1 : Prop := ∀ n, 6 ≤ n → n ≤ 105 → rayCount n = table[n]?.getD 0
def H2 : Prop := ∀ n, 106 ≤ n → ¬ 6 ∣ n →
  ∃ k : ℕ, 6*k < n ∧ rayCount n ≤ rayCount (6*k)
theorem from_comparison (h : H2) : RecordConjectures :=
  tail_iff.mpr fun n hn hr => of_not_not fun hd =>
    match h n hn hd with
    | ⟨k, hk, hc⟩ => not_lt_of_ge hc
        ((grid_eq_ray n) ▸ (grid_eq_ray (6*k)) ▸ hr _ hk)
theorem assemble_records : H1 → H2 → RecordConjectures := fun _ => from_comparison
end OMA.R_oeis_a372916_R1
end

section
namespace OMA.R_oeis_a372916_R1_H2_R1
lemma scale_gain (b s v u k A B x y : ℝ)
    (hs : 0 ≤ s) (hu : 0 < u) (hB : 0 < B) (hx : 0 ≤ x)
    (hcost : 53*s*u*B ≤ 50*k^2*A) (hcomp : x*A*s ≤ y*B*u) :
    53*(b*s*v)^2*x ≤ 50*(b*k*v)^2*y := by
  have key : 53*s^2*x ≤ 50*k^2*y := by
    apply le_of_mul_le_mul_right _ (mul_pos hB hu)
    calc
      53*s^2*x*(B*u) = (53*s*u*B)*(x*s) := by ring
      _ ≤ (50*k^2*A)*(x*s) := mul_le_mul_of_nonneg_right hcost (mul_nonneg hx hs)
      _ = (x*A*s)*(50*k^2) := by ring
      _ ≤ (y*B*u)*(50*k^2) := mul_le_mul_of_nonneg_right hcomp (by positivity)
      _ = 50*k^2*y*(B*u) := by ring
  calc
    53*(b*s*v)^2*x = 53*s^2*x*(b*v)^2 := by ring
    _ ≤ 50*k^2*y*(b*v)^2 := mul_le_mul_of_nonneg_right key (sq_nonneg (b*v))
    _ = 50*(b*k*v)^2*y := by ring
lemma compare_counts (n m x y t r : ℝ)
    (hn : 0 < n) (hm : m ≤ n) (hn' : 5000000 ≤ n)
    (hx : 9/10 ≤ x)
    (h₁ : |2*t - n^2*x| ≤ (max 5000000 n)^2/40)
    (h₂ : |2*r - m^2*y| ≤ (max 5000000 m)^2/40)
    (hgain : 53*n^2*x ≤ 50*m^2*y) : t < r := by
  have hsq : (max 5000000 m)^2 ≤ n^2 := by
    have hmax := max_le hn' hm
    have hnon : (0 : ℝ) ≤ max 5000000 m := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 5000000) (le_max_left _ _)
    nlinarith
  rw [max_eq_right hn'] at h₁
  nlinarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, hgain, hsq,
    mul_le_mul_of_nonneg_left hx (sq_nonneg n), sq_pos_of_pos hn]
open A372916Box (rayCount)
open LatticeDivisors (S)
theorem finite_strict (h₁ : H1) (h₂ : H2)
    (n : ℕ) (hn : 106 ≤ n) (h : n ≤ 5000000) (hd : ¬ 6 ∣ n) : Earlier n := by
  obtain ⟨m,hm,hmn,hm6,hc,hU⟩ := h₂ n hn h hd
  have hT := (h₁ n (by omega)).1
  have hM := (h₁ m hm).2 hc
  exact ⟨m, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm, hmn, hm6, by omega⟩
theorem asymptotic_strict (h₃ : H3) (h₄ : H4)
    (n : ℕ) (h : 5000000 ≤ n) (hd : ¬ 6 ∣ n) : Earlier n := by
  obtain ⟨w,he,hcomp⟩ := h₃
  obtain ⟨b,s,v,u,k,hbs,hb,hs,hv,hk,hks,hu,huk,hun,hdiv,hS,hcost⟩ := h₄ n h hd
  have hu0 : 0 < u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    omega
  have hm : 3 ≤ b*k*v := by
    have hp : 0 < b*k*v := by positivity
    omega
  have hmn : b*k*v < n := by
    rw [hbs]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hks hb) hv
  obtain ⟨hw,hnerr⟩ := he n (by omega)
  have hmerr := (he _ hm).2
  rw [hbs] at hun
  have comp := hcomp b s v u k hb hs hv hk hu huk hun
  have gain : 53*(n:ℝ)^2 * w n ≤ 50*((b*k*v:ℕ):ℝ)^2 * w (b*k*v) := by
    rw [hbs] at hw ⊢
    push_cast
    refine scale_gain b s v u k (S (b*u)) (S (b*s)) _ _ (by positivity)
      (by exact_mod_cast hu0) (by exact_mod_cast hS) (by linarith) ?_ comp
    exact_mod_cast hcost
  have ht : (rayCount n : ℝ) < ↑(rayCount (b*k*v)) :=
    compare_counts n (b*k*v : ℕ) _ _ (rayCount n) (rayCount (b*k*v)) (by positivity)
      (by exact_mod_cast hmn.le) (by exact_mod_cast h) hw hnerr hmerr gain
  have ht' : rayCount n < rayCount (b*k*v) := by exact_mod_cast ht
  exact ⟨b*k*v, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm, hmn, hdiv, ht'⟩
theorem strict (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (n : ℕ) (hn : 106 ≤ n) (hd : ¬ 6 ∣ n) : Earlier n :=
  (le_total n 5000000).elim
    (fun h => finite_strict h₁ h₂ n hn h hd)
    (fun h => asymptotic_strict h₃ h₄ n h hd)
theorem weaken (h : ∀ n, 106 ≤ n → ¬ 6 ∣ n → Earlier n) : OMA.R_oeis_a372916_R1.H2 :=
  fun n hn hd =>
    match h n hn hd with
    | ⟨_, _, hm, ⟨k, hmk⟩, ht⟩ => ⟨k, hmk ▸ hm, hmk ▸ ht.le⟩
theorem main (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) : OMA.R_oeis_a372916_R1.H2 :=
  weaken (strict h₁ h₂ h₃ h₄)
end OMA.R_oeis_a372916_R1_H2_R1
end

section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Real
open LatticeDivisors
variable {A : ℕ → ℝ} {n : ℕ}
def Admissible (A : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 1 ≤ A n ∧ A n ≤ π / ((2:ℕ):ℝ)) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n
noncomputable def zetaTwo : ℝ := π^2/6
theorem zeta_bounds : 0 < zetaTwo ∧ zetaTwo < 5/3 := by
  have h := pi_lt_d4
  have h₀ := pi_pos
  unfold zetaTwo
  constructor
  · positivity
  · nlinarith
theorem Admissible.bounds (ha : Admissible A) : AreaBounds A := by
  exact ⟨fun d hd => ⟨(ha.1 d hd).1,le_trans (ha.1 d hd).2 (by norm_num; linarith only [pi_lt_d4])⟩,
    ha.2⟩
theorem average_range (ha : Admissible A) (hn : 0 < n) :
    1 ≤ average A n ∧ average A n ≤ π / ((2:ℕ):ℝ) := by
  refine ⟨(average_bounds ha.bounds hn).1,?_⟩
  rw [average,div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm,← totient_total n,
    sum_mul,weightedSum]
  exact sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_left (ha.1 d (Nat.pos_of_mem_divisors hd)).2 (by positivity)
theorem lower (ha : Admissible A) (hn : 0 < n) :
    9/10 < mainWeight A zetaTwo n := by
  rw [mainWeight,lt_div_iff₀ zeta_bounds.1]
  linarith only [zeta_bounds.2,W_even ha.bounds hn]
theorem gain (ha : Admissible A) (hn : 0 < n) (hw : Witness n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧
      53*(n:ℝ)^2*W A (2*n) ≤ 50*(m:ℝ)^2*W A (2*m) := by
  obtain ⟨b,s,v,u,k,rfl,hb,hs,hv,hk,hks,hu,hd,hc,h6,hB,hnum⟩ := hw
  have hm : 0 < b*k*v := mul_pos (mul_pos hb hk) hv
  refine ⟨b*k*v,hm,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hks hb) hv,h6,?_⟩
  have hr := replacement ha.bounds zero_lt_one hb hs hv hk hu hd hc
  simp only [mainWeight,div_one] at hr
  have hu₀ := (nonsplit_choices hu).1
  have hcost : 53*(s:ℝ)*u*S (b*s) ≤ 50*(k:ℝ)^2*S (b*u) := by exact_mod_cast hnum
  have hpn := W_pos ha.bounds (show 0 < 2*(b*s*v) by omega)
  push_cast
  exact OMA.R_oeis_a372916_R1_H2_R1.scale_gain _ _ _ _ _ _ _ _ _
    (by positivity) (by positivity) (by positivity) hpn.le hcost hr
end LatticeTriangles.Weight
end

section
namespace LatticeTriangles.Primitive
open Real Finset
def point (z : ℤ × ℤ) : ℝ × ℝ := (z.1,z.2)
def Gauge (q : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, max |x.1| |x.2| ≤ √((2:ℕ):ℝ) * q x) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ × ℝ, q (t*x.1,t*x.2) = t * q x) ∧
    ∀ x y, q x - q y ≤ √((2:ℕ):ℝ) * max |x.1 - y.1| |x.2 - y.2|
noncomputable def window (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  let b : ℤ := ⌊√((2:ℕ):ℝ) * R⌋₊
  ((Icc (-b) b) ×ˢ Icc (-b) b).filter fun z => q (point z) ≤ R
noncomputable def nonzeroPoints (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (window q R).erase (0,0)
noncomputable def latticeCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  ((nonzeroPoints q R).card:ℝ) / 4
noncomputable def primitiveCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  (((nonzeroPoints q R).filter fun z => Int.gcd z.1 z.2 = 1).card:ℝ) / 4
variable {q : ℝ × ℝ → ℝ} {R : ℝ} {z : ℤ × ℤ}
theorem at_zero (hq : Gauge q) : q (0,0) = 0 := by
  simpa using hq.2.1 0 le_rfl (0,0)
theorem mem_window (hq : Gauge q) :
    z ∈ window q R ↔ q (point z) ≤ R := by
  unfold window
  rw [mem_filter,and_iff_right_of_imp]
  intro h
  have hb := (hq.1 (point z)).trans (mul_le_mul_of_nonneg_left h (sqrt_nonneg _))
  have inside : ∀ i : ℤ, |(i:ℝ)| ≤ √2 * R →
      i ∈ Icc (-(⌊√2 * R⌋₊:ℤ)) (⌊√2 * R⌋₊:ℤ) := by
    intro i hi
    have hh : i.natAbs ≤ ⌊√2 * R⌋₊ := by
      apply Nat.le_floor
      simpa using hi
    rw [mem_Icc]
    omega
  exact mem_product.mpr ⟨inside _ (le_trans (le_max_left _ _) hb),
    inside _ (le_trans (le_max_right _ _) hb)⟩
theorem mem_nonzero (hq : Gauge q) :
    z ∈ nonzeroPoints q R ↔ z ≠ (0,0) ∧ q (point z) ≤ R := by
  rw [nonzeroPoints,mem_erase,mem_window hq]
theorem gcd_le {z : ℤ × ℤ} {k : ℕ} (hz : z ∈ nonzeroPoints q R) (hk : k ∣ z.1.gcd z.2) :
    k ≤ ⌊√2 * R⌋₊ := by
  rw [nonzeroPoints,mem_erase,window,mem_filter,mem_product,mem_Icc,mem_Icc] at hz
  simp only [Nat.cast_ofNat] at hz
  rcases z with ⟨x,y⟩
  change (x,y) ≠ (0,0) ∧ _ at hz
  have hx : k ∣ x.natAbs := hk.trans (Nat.gcd_dvd_left _ _)
  have hy : k ∣ y.natAbs := hk.trans (Nat.gcd_dvd_right _ _)
  have hxy : ¬ (x = 0 ∧ y = 0) := fun h => hz.1 (Prod.ext h.1 h.2)
  by_cases h : x = 0
  · have h' := Nat.le_of_dvd (show 0 < y.natAbs by omega) hy
    omega
  · have h' := Nat.le_of_dvd (show 0 < x.natAbs by omega) hx
    omega
theorem small_empty (R : ℝ) (h : √2 * R < 1) : latticeCount q R = 0 := by
  have he : nonzeroPoints q R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact (not_le_of_gt h) (Nat.floor_pos.mp (gcd_le hz (one_dvd _)))
  simp [latticeCount,he]
theorem multiple_count (hq : Gauge q) (R : ℝ) {i : ℕ} (hi : 0 < i) :
    (nonzeroPoints q (R/i)).card =
      ((nonzeroPoints q R).filter fun z => i ∣ z.1.gcd z.2).card := by
  let φ := fun z : ℤ × ℤ => ((i:ℤ)*z.1,(i:ℤ)*z.2)
  have hn : (i:ℤ) ≠ 0 := by positivity
  have hm (z : ℤ × ℤ) : z ∈ nonzeroPoints q (R/i) ↔ φ z ∈ nonzeroPoints q R := by
    rw [mem_nonzero hq,mem_nonzero hq]
    have hqz : q (point (φ z)) = (i:ℝ) * q (point z) := by
      simpa [φ,point] using hq.2.1 i (by positivity) (point z)
    rw [hqz,le_div_iff₀ (by positivity : 0 < (i:ℝ)),mul_comm]
    simp [φ,Prod.ext_iff,hi.ne']
  refine card_bij (fun z _ => φ z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(hm z).mp hz,
      Int.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
  · intro z _ w _ h
    apply Prod.ext
    · exact mul_left_cancel₀ hn (congrArg Prod.fst h)
    · exact mul_left_cancel₀ hn (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    have hx : (i:ℤ) ∣ x := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_left _ _))
    have hy : (i:ℤ) ∣ y := Int.natCast_dvd.mpr (hg.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨(s,t),(hm (s,t)).mpr hz,rfl⟩
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Primitive
open Real Set MeasureTheory
open scoped Pointwise
def region (q : ℝ × ℝ → ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {x | q x ≤ R}
noncomputable def area (q : ℝ × ℝ → ℝ) : ℝ :=
  volume.real (region q 1) / ((4:ℕ):ℝ)
variable {q : ℝ × ℝ → ℝ} {R : ℝ}
theorem region_finite (hq : Gauge q) (R : ℝ) :
    volume (region q R) ≠ ⊤ := by
  let s := Icc (-(√2 * R)) (√2 * R)
  have sub : region q R ⊆ s ×ˢ s := by
    intro x hx
    have h := le_trans (hq.1 x) (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _))
    exact ⟨abs_le.mp (le_trans (le_max_left _ _) h),abs_le.mp (le_trans (le_max_right _ _) h)⟩
  exact (measure_lt_top_mono sub ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume))).ne
theorem scale_region (hq : Gauge q) (hR : 0 < R) :
    region q R = R • region q 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨(R⁻¹*x.1,R⁻¹*x.2),?_,?_⟩
    · change q _ ≤ 1
      rw [hq.2.1 _ (inv_nonneg.mpr hR.le),inv_mul_le_iff₀ hR,mul_one]
      exact hx
    · apply Prod.ext <;> simp [mul_inv_cancel_left₀ hR.ne']
  · rintro ⟨y,hy,rfl⟩
    change q (R*y.1,R*y.2) ≤ R
    rw [hq.2.1 R hR.le]
    exact mul_le_of_le_one_right hR.le hy
theorem region_area (hq : Gauge q) (hR : 0 < R) :
    volume.real (region q R) = 4 * area q * R^2 := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [measureReal_def,scale_region hq hR,Measure.addHaar_smul_of_nonneg volume hR.le,
    Module.finrank_prod,Module.finrank_self,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    area,measureReal_def]
  norm_num
  ring
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Squares
open Real Finset Primitive
noncomputable def embed (x : ℝ × ℝ) : ℂ := Complex.measurableEquivRealProd.symm x
noncomputable def box (z : ℂ) : ℝ := max |z.re| |z.im|
noncomputable def gauge (U : Finset Circle) (x : ℝ × ℝ) : ℝ :=
  if h : U.Nonempty then U.inf' h (fun u => box (rotation u (embed x)))
  else box (embed x)
variable {U : Finset Circle}
theorem box_bounds (z : ℂ) : box z ≤ ‖z‖ ∧ ‖z‖ ≤ √2 * box z := by
  refine ⟨max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _),?_⟩
  have hn : 0 ≤ box z := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1 : z.re^2 ≤ (box z)^2 := by
    simpa [box] using pow_le_pow_left₀ (abs_nonneg z.re) (le_max_left |z.re| |z.im|) 2
  have h2 : z.im^2 ≤ (box z)^2 := by
    simpa [box] using pow_le_pow_left₀ (abs_nonneg z.im) (le_max_right |z.re| |z.im|) 2
  have hs : ‖z‖^2 ≤ (√2 * box z)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)
theorem box_sub (z w : ℂ) : box z - box w ≤ ‖z-w‖ := by
  apply sub_le_iff_le_add.mpr
  refine max_le ?_ ?_
  · have h := abs_sub_abs_le_abs_sub z.re w.re
    have hz := Complex.abs_re_le_norm (z-w)
    rw [Complex.sub_re] at hz
    have hw : |w.re| ≤ box w := le_max_left _ _
    linarith
  · have h := abs_sub_abs_le_abs_sub z.im w.im
    have hz := Complex.abs_im_le_norm (z-w)
    rw [Complex.sub_im] at hz
    have hw : |w.im| ≤ box w := le_max_right _ _
    linarith
theorem attained (h : U.Nonempty) (x : ℝ × ℝ) :
    ∃ u ∈ U, gauge U x = box (rotation u (embed x)) := by
  rw [gauge,dif_pos h]
  exact exists_mem_eq_inf' _ _
theorem gauge_le {u : Circle} (hu : u ∈ U) (x : ℝ × ℝ) :
    gauge U x ≤ box (rotation u (embed x)) := by
  rw [gauge,dif_pos (show U.Nonempty from ⟨u,hu⟩)]
  exact inf'_le _ hu
theorem bound (h : U.Nonempty) (x : ℝ × ℝ) : ‖embed x‖ ≤ √2 * gauge U x := by
  obtain ⟨u,_,he⟩ := attained h x
  rw [he]
  simpa only [LinearIsometryEquiv.norm_map] using
    (box_bounds (rotation u (embed x))).2
theorem scale (h : U.Nonempty) {t : ℝ} (ht : 0 ≤ t) (x : ℝ × ℝ) :
    gauge U (t*x.1,t*x.2) = t * gauge U x := by
  have he (u : Circle) : box (rotation u (embed (t*x.1,t*x.2))) =
      t * box (rotation u (embed x)) := by
    have h1 : embed (t*x.1,t*x.2) = t • embed x := by
      apply Complex.ext <;> simp [embed]
    rw [h1,map_smul,box,box,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,
      abs_mul,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]
  apply le_antisymm
  · obtain ⟨u,hu,hu'⟩ := attained h x
    rw [hu',← he]
    exact gauge_le hu _
  · obtain ⟨u,hu,hu'⟩ := attained h (t*x.1,t*x.2)
    rw [hu',he]
    exact mul_le_mul_of_nonneg_left (gauge_le hu x) ht
theorem valid (h : U.Nonempty) : Gauge (gauge U) := by
  refine ⟨fun x => (box_bounds (embed x)).1.trans (bound h x),
    fun _ ht x => scale h ht x,?_⟩
  intro x y
  obtain ⟨u,hu,he⟩ := attained h y
  rw [he]
  have hx := box_sub (rotation u (embed x)) (rotation u (embed y))
  rw [← map_sub,LinearIsometryEquiv.norm_map] at hx
  refine le_trans (b := ‖embed x - embed y‖) (by linarith only [gauge_le hu x,hx]) ?_
  simpa only [Nat.cast_ofNat,box,embed,Complex.measurableEquivRealProd_symm_apply,Complex.sub_re,Complex.sub_im]
    using (box_bounds (embed x - embed y)).2
end LatticeTriangles.Squares
end

section
namespace LatticeTriangles.Primitive
open Real Set MeasureTheory
def cell (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((z.1:ℝ)-1/2) (z.1+1/2:ℝ) ×ˢ Ico ((z.2:ℝ)-1/2) (z.2+1/2:ℝ)
def tiles (s : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ z ∈ s, cell z
theorem center {x : ℝ × ℝ} {z : ℤ × ℤ} :
    x ∈ cell z ↔ (⌊x.1+1/2⌋,⌊x.2+1/2⌋) = z := by
  rcases z with ⟨a,b⟩
  simp only [cell,mem_prod,mem_Ico,Prod.mk.injEq,Int.floor_eq_iff]
  constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
theorem near_center {x : ℝ × ℝ} {z : ℤ × ℤ} (h : x ∈ cell z) :
    max |x.1 - (point z).1| |x.2 - (point z).2| ≤ 1/2 := by
  rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  simp only [point,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
theorem cells_disjoint (s : Finset (ℤ × ℤ)) :
    (s:Set (ℤ × ℤ)).PairwiseDisjoint cell := by
  intro z _ w _ h
  exact disjoint_left.mpr fun _ hz hw => h ((center.mp hz).symm.trans (center.mp hw))
theorem cell_volume (z : ℤ × ℤ) : volume (cell z) = 1 := by
  unfold cell
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,volume_Ico,volume_Ico]
  ring_nf
  simp
theorem tiles_volume (s : Finset (ℤ × ℤ)) : volume (tiles s) = s.card := by
  rw [tiles, measure_biUnion_finset (cells_disjoint s)
    (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)]
  simp [cell_volume]
theorem tiles_area (s : Finset (ℤ × ℤ)) : volume.real (tiles s) = s.card := by
  rw [measureReal_def,tiles_volume,ENNReal.toReal_natCast]
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Primitive
open ArithmeticFunction Finset Real Filter
open scoped ArithmeticFunction.Moebius
open Weight
theorem inv_zeta_sum : HasSum (fun i : ℕ => (μ i:ℝ) / (i:ℝ)^2) (1 / zetaTwo) := by
  have hz : LSeries 1 2 = (zetaTwo : ℂ) := by
    change (∑' i : ℕ, LSeries.term 1 2 i) = _
    rw [show zetaTwo = _ from hasSum_zeta_two.tsum_eq.symm, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    by_cases hi : i = 0
    · simp [hi]
    simp [hi]
  have hp : 1 < (2:ℂ).re := by norm_num
  have he := LSeries_one_mul_Lseries_moebius hp
  rw [hz,mul_comm] at he
  have hz' : (zetaTwo:ℂ) ≠ 0 := by exact_mod_cast zeta_bounds.1.ne'
  have hv : LSeries (fun i => (μ i:ℂ)) 2 = ↑(1 / zetaTwo) := by
    rw [Complex.ofReal_div,Complex.ofReal_one,eq_div_iff hz']
    exact he
  rw [← Complex.hasSum_ofReal,← hv]
  have hs := (LSeriesSummable_moebius_iff.mpr hp).hasSum
  apply hs.congr
  intro t
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  simp [hi]
theorem mu_le (i : ℕ) : |(μ i:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := i))
theorem summand_le {i : ℕ} (hi : 0 < i) :
    |(μ (i+1):ℝ) / ((i:ℝ)+1)^2| ≤ 1/(i:ℝ) - 1/((i:ℝ)+1) := by
  rw [abs_div,abs_of_pos (by positivity : 0 < ((i:ℝ)+1)^2)]
  refine le_trans (div_le_div_of_nonneg_right (mu_le _) (by positivity)) ?_
  field_simp
  linarith
theorem zeta_tail {l : ℕ} (hl : 0 < l) :
    |(∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2) - 1 / zetaTwo| ≤ 1/(l:ℝ) := by
  let f := fun i : ℕ => (μ i:ℝ) / (i:ℝ)^2
  have hfin : ∀ m, l ≤ m →
      |(∑ i ∈ Icc 1 l, f i) - (∑ i ∈ Icc 1 m, f i)| ≤ 1/(l:ℝ) - 1/(m:ℝ) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),← sub_sub,Nat.cast_add,Nat.cast_one]
      have h : |f (m+1)| ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
        simpa [f] using summand_le (lt_of_lt_of_le hl hm)
      exact le_trans (abs_sub _ _) (by linarith only [ih,h])
  have ht : Tendsto (fun m : ℕ => ∑ i ∈ Icc 1 m, f i) atTop (nhds (1 / zetaTwo)) := by
    have hu := inv_zeta_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    apply hu.congr'
    filter_upwards with m
    change ∑ i ∈ range (m+1), f i = _
    have hh : Icc 1 m = Ico 1 (m+1) := by ext i; simp
    rw [hh,sum_Ico_eq_sub _ (by omega)]
    simp [f]
  refine le_of_tendsto ((tendsto_const_nhds.sub ht).abs) ?_
  filter_upwards [eventually_ge_atTop l] with m hm
  exact (hfin m hm).trans (sub_le_self _ (by positivity))
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Primitive
open Real
open Weight
def TileBounds (F : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ R, 0 < R → √((2:ℕ):ℝ) * R < 1 → F R = 0) ∧
    ∀ R, 1 ≤ √((2:ℕ):ℝ) * R →
      A * (R - √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ) ≤ F R ∧ F R ≤ A * (R + √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ)
variable {A R : ℝ} {F : ℝ → ℝ}
theorem sqrt_limits : 7/5 < √2 ∧ √2 < 99/70 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith
theorem tile_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A) (hR : 0 < R) :
    |F R - A * R^2| ≤ 3 * R := by
  simp only [TileBounds,Nat.cast_ofNat] at ht
  have ha0 : 0 ≤ A := by linarith [ha.1]
  have ha1 : A ≤ 11/7 := by linarith only [ha.2,pi_lt_d4]
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb := sqrt_limits
  rw [abs_le]
  by_cases hr : √2 * R < 1
  · rw [ht.1 _ hR hr]
    have hr1 : R ≤ 1 := by nlinarith [hb.1]
    have har : A * R ≤ 3 :=
      le_trans (mul_le_mul_of_nonneg_left hr1 ha0) (by linarith)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right har hR.le]
    · nlinarith [mul_nonneg ha0 (sq_nonneg R)]
  have hv : 7/10 ≤ R := by nlinarith [hb.2]
  obtain ⟨hl,hu⟩ := ht.2 _ (le_of_not_gt hr)
  have hw : A * √2 ≤ 11/7 * (99/70) :=
    mul_le_mul ha1 hb.2.le (sqrt_nonneg _) (by norm_num)
  have hf := mul_le_mul_of_nonneg_right hw hR.le
  constructor
  · linarith only [hl,hf,hv,ha0, show A * (R - √2/2)^2 =
        A * R^2 - A * √2 * R + A/2 by linear_combination A/4 * hs]
  · linarith only [hu,hf,hv,ha1, show A * (R + √2/2)^2 =
        A * R^2 + A * √2 * R + A/2 by linear_combination A/4 * hs]
theorem cutoff_scale (hR : 0 < R) {l : ℕ} (hl : 0 < l) (he : l = ⌊√2 * R⌋₊) :
    R ≤ √2 * (l:ℝ) ∧ log l ≤ 7/20 + log (max 1 R) := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl2 : (l:ℝ) ≤ √2 * R := he ▸ Nat.floor_le (by positivity)
  have hl3 : √2 * R < (l:ℝ) + 1 := by rw [he]; exact Nat.lt_floor_add_one _
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · have h := mul_le_mul_of_nonneg_left (show √2 * R ≤ 2 * (l:ℝ) by linarith) (sqrt_nonneg (2:ℝ))
    linarith only [h,show √2 * (√2 * R) = 2 * R by linear_combination R * hs]
  · have h₁ := log_le_log (by positivity) hl2
    rw [log_mul (by positivity) hR.ne',log_sqrt (by norm_num)] at h₁
    linarith only [h₁,log_two_lt_d9,log_le_log hR (le_max_right 1 R)]
end LatticeTriangles.Primitive
end

section
namespace LatticeDivisors
theorem prime_step {p j b v : ℕ}
    (hp : p.Prime) (h : 37 ≤ p)
    (hbj : (b = 3 ∧ j = 2) ∨ (b = 2 ∧ j = 3) ∨ (b = 1 ∧ j = 6))
    (hv : 0 < v) (hc : Nat.Coprime j (b*p*v)) : Witness (b*p*v) := by
  have hbj' : b*j = 6 := by rcases hbj with h|h|h <;> simp [h.1,h.2]
  have hb : 0 < b := by omega
  have hj : 0 < j := by omega
  have hk' : j ∣ p-p%j := Nat.dvd_sub_mod p
  have h1 : p%j < j := Nat.mod_lt p hj
  have h2 : p%j ≠ 0 := by
    intro hh
    have hd : j ∣ p := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hp).mp hd with hf|hf <;> omega
  set k := p-p%j
  have hks : k < p := by omega
  have hkp : 0 < k := by omega
  have hstep : p ≤ k+(j-1) := by omega
  have hcost₀ : S (b*p) = S b * (p+1) := S_prime_mul hp hb (by omega)
  refine ⟨b,p,v,j,k,rfl,hb,hp.pos,hv,hkp,hks,?_,hk',hc,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · apply dvd_mul_of_dvd_left
    rw [← hbj']
    exact Nat.mul_dvd_mul_left b hk'
  · rw [hcost₀]
    have : 0 < S b := by
      unfold S
      rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_pos_iff]
      omega
    exact Nat.mul_pos this (by omega)
  · have hS : S (b*j) = 28 := by rw [hbj']; decide +kernel
    have hsq : 37*p ≤ p*p := Nat.mul_le_mul_right p h
    rw [hcost₀,hS]
    rcases hbj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h1 : S 3 = 12 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+1 by omega) (show p ≤ k+1 by omega)
      nlinarith only [hh,hsq,hks,h]
    · have h1 : S 2 = 7 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+2 by omega) (show p ≤ k+2 by omega)
      nlinarith only [hh,hsq,hks,h]
    · have h1 : S 1 = 3 := by decide +kernel
      rw [h1]
      have hh := Nat.mul_le_mul (show p ≤ k+5 by omega) (show p ≤ k+5 by omega)
      nlinarith only [hh,hsq,hks,h]
end LatticeDivisors
end

section
namespace LatticeDivisors
def good (j q b s u k : ℕ) (a c : Factors) : Bool :=
  valid a && valid c && decide (
  product a = 2*(b*u) ∧ product c = 2*(b*s) ∧ q = b*s ∧
  0 < b ∧ 0 < s ∧ 0 < k ∧ k < s ∧
  u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ u ∣ j^4 ∧
  6 ∣ b*k ∧ 0 < value c ∧ 53*s*u*value c ≤ 50*k^2*value a)
def Smooth (ps : List ℕ) (v : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ v → p ∈ ps
def Covers (j q : ℕ) (ps : List ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 5000000 ≤ q*v → Nat.Coprime j (q*v) → Smooth ps v → Witness (q*v)
theorem pass {j q b s u k : ℕ} {a c : Factors} (ps : List ℕ)
    (h : good j q b s u k a c = true) : Covers j q ps := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hc⟩,hA,hC,hq,hb,hs,hk,hks,hu,huk,huj,hd,hpos,hcost⟩ := h
  intro v hv _ hcop _
  have hleft := S_value hA ha
  have hright := S_value hC hc
  refine ⟨b,s,v,u,k,by rw [hq],hb,hs,hv,hk,hks,hu,huk,
    (hcop.pow_left 4).of_dvd_left huj, dvd_mul_of_dvd_left hd v,?_,?_⟩
  · rwa [hright]
  · rwa [hright,hleft]
theorem terminal {j q : ℕ} (h : q < 5000000) : Covers j q [] := by
  intro v hv hq _ hsm
  have h1 : v ≠ 1 := by
    intro he
    subst v
    simp only [mul_one] at hq
    omega
  have := hsm (Nat.minFac v) (Nat.minFac_prime h1) (Nat.minFac_dvd v)
  simp at this
theorem branch {j q p : ℕ} {ps : List ℕ}
    (yes : Covers j (q*p) (p::ps)) (no : Covers j q ps) :
    Covers j q (p::ps) := by
  intro v hv hq hcop hsm
  by_cases hd : p ∣ v
  · obtain ⟨r,rfl⟩ := hd
    rw [← mul_assoc] at hq hcop ⊢
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro hh; simp [hh] at hv)
    apply yes r hr hq hcop
    intro t ht htr
    exact hsm t ht (dvd_mul_of_dvd_right htr _)
  · apply no v hv hq hcop
    intro t ht htv
    exact (List.mem_cons.mp (hsm t ht htv)).resolve_left (by intro e; exact hd (e ▸ htv))
inductive Certificate where
  | leaf (b s u k : ℕ) (a c : Factors)
  | split (left right : Certificate)
  | done
def verify (j : ℕ) : Certificate → ℕ → List ℕ → Bool
  | .leaf b s u k a c, q, _ => good j q b s u k a c
  | .done, q, ps => ps.isEmpty && decide (q < 5000000)
  | .split l r, q, p::ps => verify j l (q*p) (p::ps) && verify j r q ps
  | .split _ _, _, [] => false
theorem sound (j : ℕ) (c : Certificate) (q : ℕ) (ps : List ℕ)
    (hc : verify j c q ps = true) : Covers j q ps := by
  induction c generalizing q ps with
  | leaf b s u k a d => exact pass ps (show good j q b s u k a d = true from hc)
  | done =>
    cases ps with
    | nil =>
      simp only [verify,List.isEmpty_nil,Bool.true_and,decide_eq_true_eq] at hc
      exact terminal hc
    | cons => simp [verify] at hc
  | split l r ih il =>
    cases ps with
    | nil => simp [verify] at hc
    | cons p ps =>
      rw [verify,Bool.and_eq_true] at hc
      exact branch (ih _ _ hc.1) (il _ _ hc.2)
def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
def available (j : ℕ) : List ℕ := smallPrimes.filter fun p => decide (¬ p ∣ j)
theorem listed : ∀ p : Fin 37, p.val.Prime → p.val ∈ smallPrimes := by
  decide +kernel
theorem available_smooth {j q v : ℕ}
    (hc : Nat.Coprime j (q*v))
    (h : ∀ p, Nat.Prime p → p ∣ q*v → p < 37) :
    Smooth (available j) v := by
  intro p hp hd
  have hv : p ∣ q*v := dvd_mul_of_dvd_right hd _
  have hsmall := h p hp hv
  refine List.mem_filter.mpr ⟨listed ⟨p,hsmall⟩ hp,decide_eq_true ?_⟩
  intro hj
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hj hv)
end LatticeDivisors
end

section
namespace LatticeDivisors
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
def tree2 : Certificate :=
    (.split (.split (.split (.split (.leaf 3 81 4 80 [(2,3),(3,1)] [(2,1),(3,5)])
    (.split (.split (.leaf 45 45 4 44 [(2,3),(3,2),(5,1)] [(2,1),(3,4),(5,2)])
    (.split (.split (.leaf 315 63 2 62 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,2)])
    (.split (.leaf 945 33 4 32 [(2,3),(3,3),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(11,1)])
    (.split (.leaf 315 117 4 116 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(13,1)])
    (.split (.leaf 315 153 4 152 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(17,1)])
    (.split (.leaf 945 57 2 56 [(2,2),(3,3),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(19,1)])
    (.split (.leaf 945 69 2 68 [(2,2),(3,3),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(23,1)])
    (.split (.leaf 945 87 2 86 [(2,2),(3,3),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(29,1)])
    (.split (.leaf 945 93 2 92 [(2,2),(3,3),(5,1),(7,1)] [(2,1),(3,4),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 135 33 4 32 [(2,3),(3,3),(5,1)] [(2,1),(3,4),(5,1),(11,1)])
    (.split (.leaf 45 117 4 116 [(2,3),(3,2),(5,1)] [(2,1),(3,4),(5,1),(13,1)])
    (.split (.leaf 45 153 4 152 [(2,3),(3,2),(5,1)] [(2,1),(3,4),(5,1),(17,1)])
    (.split (.leaf 135 57 2 56 [(2,2),(3,3),(5,1)] [(2,1),(3,4),(5,1),(19,1)])
    (.split (.leaf 135 69 2 68 [(2,2),(3,3),(5,1)] [(2,1),(3,4),(5,1),(23,1)])
    (.split (.leaf 135 87 2 86 [(2,2),(3,3),(5,1)] [(2,1),(3,4),(5,1),(29,1)])
    (.split (.leaf 135 93 2 92 [(2,2),(3,3),(5,1)] [(2,1),(3,4),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 63 63 2 62 [(2,2),(3,2),(7,1)] [(2,1),(3,4),(7,2)])
    (.split (.leaf 189 33 4 32 [(2,3),(3,3),(7,1)] [(2,1),(3,4),(7,1),(11,1)])
    (.split (.leaf 63 117 4 116 [(2,3),(3,2),(7,1)] [(2,1),(3,4),(7,1),(13,1)])
    (.split (.leaf 63 153 4 152 [(2,3),(3,2),(7,1)] [(2,1),(3,4),(7,1),(17,1)])
    (.split (.leaf 189 57 2 56 [(2,2),(3,3),(7,1)] [(2,1),(3,4),(7,1),(19,1)])
    (.split (.leaf 189 69 2 68 [(2,2),(3,3),(7,1)] [(2,1),(3,4),(7,1),(23,1)])
    (.split (.leaf 189 87 2 86 [(2,2),(3,3),(7,1)] [(2,1),(3,4),(7,1),(29,1)])
    (.split (.leaf 189 93 2 92 [(2,2),(3,3),(7,1)] [(2,1),(3,4),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 27 33 4 32 [(2,3),(3,3)] [(2,1),(3,4),(11,1)])
    (.split (.leaf 9 117 4 116 [(2,3),(3,2)] [(2,1),(3,4),(13,1)])
    (.split (.leaf 9 153 4 152 [(2,3),(3,2)] [(2,1),(3,4),(17,1)])
    (.split (.leaf 27 57 2 56 [(2,2),(3,3)] [(2,1),(3,4),(19,1)])
    (.split (.leaf 27 69 2 68 [(2,2),(3,3)] [(2,1),(3,4),(23,1)])
    (.split (.leaf 27 87 2 86 [(2,2),(3,3)] [(2,1),(3,4),(29,1)])
    (.split (.leaf 27 93 2 92 [(2,2),(3,3)] [(2,1),(3,4),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 45 75 2 74 [(2,2),(3,2),(5,1)] [(2,1),(3,3),(5,3)])
    (.split (.split (.leaf 315 105 2 104 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,2),(7,2)])
    (.split (.leaf 315 165 4 164 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,2),(7,1),(11,1)])
    (.split (.leaf 945 65 4 64 [(2,3),(3,3),(5,1),(7,1)] [(2,1),(3,3),(5,2),(7,1),(13,1)])
    (.split (.leaf 945 85 4 84 [(2,3),(3,3),(5,1),(7,1)] [(2,1),(3,3),(5,2),(7,1),(17,1)])
    (.split (.leaf 1575 57 4 56 [(2,3),(3,2),(5,2),(7,1)] [(2,1),(3,3),(5,2),(7,1),(19,1)])
    (.split (.leaf 945 115 2 114 [(2,2),(3,3),(5,1),(7,1)] [(2,1),(3,3),(5,2),(7,1),(23,1)])
    (.split (.leaf 1575 87 2 86 [(2,2),(3,2),(5,2),(7,1)] [(2,1),(3,3),(5,2),(7,1),(29,1)])
    (.split (.leaf 1575 93 2 92 [(2,2),(3,2),(5,2),(7,1)] [(2,1),(3,3),(5,2),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 45 165 4 164 [(2,3),(3,2),(5,1)] [(2,1),(3,3),(5,2),(11,1)])
    (.split (.leaf 135 65 4 64 [(2,3),(3,3),(5,1)] [(2,1),(3,3),(5,2),(13,1)])
    (.split (.leaf 135 85 4 84 [(2,3),(3,3),(5,1)] [(2,1),(3,3),(5,2),(17,1)])
    (.split (.leaf 225 57 4 56 [(2,3),(3,2),(5,2)] [(2,1),(3,3),(5,2),(19,1)])
    (.split (.leaf 135 115 2 114 [(2,2),(3,3),(5,1)] [(2,1),(3,3),(5,2),(23,1)])
    (.split (.leaf 225 87 2 86 [(2,2),(3,2),(5,2)] [(2,1),(3,3),(5,2),(29,1)])
    (.split (.leaf 225 93 2 92 [(2,2),(3,2),(5,2)] [(2,1),(3,3),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 315 21 4 20 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,2)])
    (.split (.leaf 315 33 8 32 [(2,4),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(11,1)])
    (.split (.split (.leaf 4095 39 2 38 [(2,2),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,3),(5,1),(7,1),(13,2)])
    (.split (.leaf 945 221 4 220 [(2,3),(3,3),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 4095 57 4 56 [(2,3),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,3),(5,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 4095 69 4 68 [(2,3),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,3),(5,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 4095 87 2 86 [(2,2),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,3),(5,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 4095 93 2 92 [(2,2),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,3),(5,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 945 17 8 16 [(2,4),(3,3),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(17,1)])
    (.split (.leaf 315 57 4 56 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(19,1)])
    (.split (.leaf 315 69 4 68 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(23,1)])
    (.split (.leaf 315 87 2 86 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(29,1)])
    (.split (.leaf 315 93 2 92 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,3),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 45 33 8 32 [(2,4),(3,2),(5,1)] [(2,1),(3,3),(5,1),(11,1)])
    (.split (.split (.leaf 585 39 2 38 [(2,2),(3,2),(5,1),(13,1)] [(2,1),(3,3),(5,1),(13,2)])
    (.split (.leaf 135 221 4 220 [(2,3),(3,3),(5,1)] [(2,1),(3,3),(5,1),(13,1),(17,1)])
    (.split (.leaf 585 57 4 56 [(2,3),(3,2),(5,1),(13,1)] [(2,1),(3,3),(5,1),(13,1),(19,1)])
    (.split (.leaf 585 69 4 68 [(2,3),(3,2),(5,1),(13,1)] [(2,1),(3,3),(5,1),(13,1),(23,1)])
    (.split (.leaf 585 87 2 86 [(2,2),(3,2),(5,1),(13,1)] [(2,1),(3,3),(5,1),(13,1),(29,1)])
    (.split (.leaf 585 93 2 92 [(2,2),(3,2),(5,1),(13,1)] [(2,1),(3,3),(5,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 135 17 8 16 [(2,4),(3,3),(5,1)] [(2,1),(3,3),(5,1),(17,1)])
    (.split (.leaf 45 57 4 56 [(2,3),(3,2),(5,1)] [(2,1),(3,3),(5,1),(19,1)])
    (.split (.leaf 45 69 4 68 [(2,3),(3,2),(5,1)] [(2,1),(3,3),(5,1),(23,1)])
    (.split (.leaf 45 87 2 86 [(2,2),(3,2),(5,1)] [(2,1),(3,3),(5,1),(29,1)])
    (.split (.leaf 45 93 2 92 [(2,2),(3,2),(5,1)] [(2,1),(3,3),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 63 21 4 20 [(2,3),(3,2),(7,1)] [(2,1),(3,3),(7,2)])
    (.split (.leaf 63 33 8 32 [(2,4),(3,2),(7,1)] [(2,1),(3,3),(7,1),(11,1)])
    (.split (.split (.leaf 819 39 2 38 [(2,2),(3,2),(7,1),(13,1)] [(2,1),(3,3),(7,1),(13,2)])
    (.split (.leaf 189 221 4 220 [(2,3),(3,3),(7,1)] [(2,1),(3,3),(7,1),(13,1),(17,1)])
    (.split (.leaf 819 57 4 56 [(2,3),(3,2),(7,1),(13,1)] [(2,1),(3,3),(7,1),(13,1),(19,1)])
    (.split (.leaf 819 69 4 68 [(2,3),(3,2),(7,1),(13,1)] [(2,1),(3,3),(7,1),(13,1),(23,1)])
    (.split (.leaf 819 87 2 86 [(2,2),(3,2),(7,1),(13,1)] [(2,1),(3,3),(7,1),(13,1),(29,1)])
    (.split (.leaf 819 93 2 92 [(2,2),(3,2),(7,1),(13,1)] [(2,1),(3,3),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 189 17 8 16 [(2,4),(3,3),(7,1)] [(2,1),(3,3),(7,1),(17,1)])
    (.split (.leaf 63 57 4 56 [(2,3),(3,2),(7,1)] [(2,1),(3,3),(7,1),(19,1)])
    (.split (.leaf 63 69 4 68 [(2,3),(3,2),(7,1)] [(2,1),(3,3),(7,1),(23,1)])
    (.split (.leaf 63 87 2 86 [(2,2),(3,2),(7,1)] [(2,1),(3,3),(7,1),(29,1)])
    (.split (.leaf 63 93 2 92 [(2,2),(3,2),(7,1)] [(2,1),(3,3),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 9 33 8 32 [(2,4),(3,2)] [(2,1),(3,3),(11,1)])
    (.split (.split (.leaf 117 39 2 38 [(2,2),(3,2),(13,1)] [(2,1),(3,3),(13,2)])
    (.split (.leaf 27 221 4 220 [(2,3),(3,3)] [(2,1),(3,3),(13,1),(17,1)])
    (.split (.leaf 117 57 4 56 [(2,3),(3,2),(13,1)] [(2,1),(3,3),(13,1),(19,1)])
    (.split (.leaf 117 69 4 68 [(2,3),(3,2),(13,1)] [(2,1),(3,3),(13,1),(23,1)])
    (.split (.leaf 117 87 2 86 [(2,2),(3,2),(13,1)] [(2,1),(3,3),(13,1),(29,1)])
    (.split (.leaf 117 93 2 92 [(2,2),(3,2),(13,1)] [(2,1),(3,3),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 27 17 8 16 [(2,4),(3,3)] [(2,1),(3,3),(17,1)])
    (.split (.leaf 9 57 4 56 [(2,3),(3,2)] [(2,1),(3,3),(19,1)])
    (.split (.leaf 9 69 4 68 [(2,3),(3,2)] [(2,1),(3,3),(23,1)])
    (.split (.leaf 9 87 2 86 [(2,2),(3,2)] [(2,1),(3,3),(29,1)])
    (.split (.leaf 9 93 2 92 [(2,2),(3,2)] [(2,1),(3,3),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 45 25 4 24 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,3)])
    (.split (.split (.leaf 105 105 4 104 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,2)])
    (.split (.split (.leaf 3465 55 2 54 [(2,2),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,2)])
    (.split (.leaf 3465 65 4 64 [(2,3),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(13,1)])
    (.split (.leaf 3465 85 4 84 [(2,3),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(17,1)])
    (.split (.leaf 3465 95 4 92 [(2,3),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(19,1)])
    (.split (.leaf 3465 115 2 114 [(2,2),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(23,1)])
    (.split (.leaf 3465 145 2 144 [(2,2),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(29,1)])
    (.split (.leaf 3465 155 2 154 [(2,2),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,2),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.leaf 315 65 4 64 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(13,1)])
    (.split (.leaf 315 85 4 84 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(17,1)])
    (.split (.leaf 315 95 4 92 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(19,1)])
    (.split (.leaf 315 115 2 114 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(23,1)])
    (.split (.leaf 315 145 2 144 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(29,1)])
    (.split (.leaf 315 155 2 154 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,2),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 495 55 2 54 [(2,2),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,2)])
    (.split (.leaf 495 65 4 64 [(2,3),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(13,1)])
    (.split (.leaf 495 85 4 84 [(2,3),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(17,1)])
    (.split (.leaf 495 95 4 92 [(2,3),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(19,1)])
    (.split (.leaf 495 115 2 114 [(2,2),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(23,1)])
    (.split (.leaf 495 145 2 144 [(2,2),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(29,1)])
    (.split (.leaf 495 155 2 154 [(2,2),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,2),(11,1),(31,1)])
    .done)))))))
    (.split (.leaf 45 65 4 64 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,2),(13,1)])
    (.split (.leaf 45 85 4 84 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,2),(17,1)])
    (.split (.leaf 45 95 4 92 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,2),(19,1)])
    (.split (.leaf 45 115 2 114 [(2,2),(3,2),(5,1)] [(2,1),(3,2),(5,2),(23,1)])
    (.split (.leaf 45 145 2 144 [(2,2),(3,2),(5,1)] [(2,1),(3,2),(5,2),(29,1)])
    (.split (.leaf 45 155 2 154 [(2,2),(3,2),(5,1)] [(2,1),(3,2),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 45 49 8 48 [(2,4),(3,2),(5,1)] [(2,1),(3,2),(5,1),(7,2)])
    (.split (.split (.leaf 1155 33 4 32 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,2)])
    (.split (.split (.leaf 3465 169 2 168 [(2,2),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,2)])
    (.split (.leaf 3465 221 4 220 [(2,3),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 4095 209 4 208 [(2,3),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 15015 69 4 68 [(2,3),(3,1),(5,1),(7,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 45045 29 4 28 [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 15015 93 4 92 [(2,3),(3,1),(5,1),(7,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 3465 17 8 16 [(2,4),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(17,1)])
    (.split (.leaf 315 209 4 208 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(19,1)])
    (.split (.leaf 1155 69 4 68 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(23,1)])
    (.split (.leaf 3465 29 4 28 [(2,3),(3,2),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(29,1)])
    (.split (.leaf 1155 93 4 92 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,2),(5,1),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 315 169 2 168 [(2,2),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(13,2)])
    (.split (.leaf 315 221 4 220 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 315 247 4 244 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 1365 69 4 68 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 4095 29 4 28 [(2,3),(3,2),(5,1),(7,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 1365 93 4 92 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,2),(5,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 315 17 8 16 [(2,4),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(17,1)])
    (.split (.leaf 105 57 8 56 [(2,4),(3,1),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(19,1)])
    (.split (.leaf 105 69 4 68 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(23,1)])
    (.split (.leaf 315 29 4 28 [(2,3),(3,2),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(29,1)])
    (.split (.leaf 105 93 4 92 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,2),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 165 33 4 32 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,2)])
    (.split (.split (.leaf 495 169 2 168 [(2,2),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(13,2)])
    (.split (.leaf 495 221 4 220 [(2,3),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 585 209 4 208 [(2,3),(3,2),(5,1),(13,1)] [(2,1),(3,2),(5,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 2145 69 4 68 [(2,3),(3,1),(5,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 6435 29 4 28 [(2,3),(3,2),(5,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 2145 93 4 92 [(2,3),(3,1),(5,1),(11,1),(13,1)] [(2,1),(3,2),(5,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 495 17 8 16 [(2,4),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(17,1)])
    (.split (.leaf 45 209 4 208 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,1),(11,1),(19,1)])
    (.split (.leaf 165 69 4 68 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(23,1)])
    (.split (.leaf 495 29 4 28 [(2,3),(3,2),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(29,1)])
    (.split (.leaf 165 93 4 92 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,2),(5,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 45 169 2 168 [(2,2),(3,2),(5,1)] [(2,1),(3,2),(5,1),(13,2)])
    (.split (.leaf 45 221 4 220 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,1),(13,1),(17,1)])
    (.split (.leaf 45 247 4 244 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,1),(13,1),(19,1)])
    (.split (.leaf 195 69 4 68 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,2),(5,1),(13,1),(23,1)])
    (.split (.leaf 585 29 4 28 [(2,3),(3,2),(5,1),(13,1)] [(2,1),(3,2),(5,1),(13,1),(29,1)])
    (.split (.leaf 195 93 4 92 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,2),(5,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 45 17 8 16 [(2,4),(3,2),(5,1)] [(2,1),(3,2),(5,1),(17,1)])
    (.split (.leaf 15 57 8 56 [(2,4),(3,1),(5,1)] [(2,1),(3,2),(5,1),(19,1)])
    (.split (.leaf 15 69 4 68 [(2,3),(3,1),(5,1)] [(2,1),(3,2),(5,1),(23,1)])
    (.split (.leaf 45 29 4 28 [(2,3),(3,2),(5,1)] [(2,1),(3,2),(5,1),(29,1)])
    (.split (.leaf 15 93 4 92 [(2,3),(3,1),(5,1)] [(2,1),(3,2),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 9 49 8 48 [(2,4),(3,2)] [(2,1),(3,2),(7,2)])
    (.split (.split (.leaf 231 33 4 32 [(2,3),(3,1),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,2)])
    (.split (.split (.leaf 693 169 2 168 [(2,2),(3,2),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(13,2)])
    (.split (.leaf 693 221 4 220 [(2,3),(3,2),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 819 209 4 208 [(2,3),(3,2),(7,1),(13,1)] [(2,1),(3,2),(7,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 3003 69 4 68 [(2,3),(3,1),(7,1),(11,1),(13,1)] [(2,1),(3,2),(7,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 9009 29 4 28 [(2,3),(3,2),(7,1),(11,1),(13,1)] [(2,1),(3,2),(7,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 3003 93 4 92 [(2,3),(3,1),(7,1),(11,1),(13,1)] [(2,1),(3,2),(7,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 693 17 8 16 [(2,4),(3,2),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(17,1)])
    (.split (.leaf 63 209 4 208 [(2,3),(3,2),(7,1)] [(2,1),(3,2),(7,1),(11,1),(19,1)])
    (.split (.leaf 231 69 4 68 [(2,3),(3,1),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(23,1)])
    (.split (.leaf 693 29 4 28 [(2,3),(3,2),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(29,1)])
    (.split (.leaf 231 93 4 92 [(2,3),(3,1),(7,1),(11,1)] [(2,1),(3,2),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 63 169 2 168 [(2,2),(3,2),(7,1)] [(2,1),(3,2),(7,1),(13,2)])
    (.split (.leaf 63 221 4 220 [(2,3),(3,2),(7,1)] [(2,1),(3,2),(7,1),(13,1),(17,1)])
    (.split (.leaf 63 247 4 244 [(2,3),(3,2),(7,1)] [(2,1),(3,2),(7,1),(13,1),(19,1)])
    (.split (.leaf 273 69 4 68 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,2),(7,1),(13,1),(23,1)])
    (.split (.leaf 819 29 4 28 [(2,3),(3,2),(7,1),(13,1)] [(2,1),(3,2),(7,1),(13,1),(29,1)])
    (.split (.leaf 273 93 4 92 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,2),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 63 17 8 16 [(2,4),(3,2),(7,1)] [(2,1),(3,2),(7,1),(17,1)])
    (.split (.leaf 21 57 8 56 [(2,4),(3,1),(7,1)] [(2,1),(3,2),(7,1),(19,1)])
    (.split (.leaf 21 69 4 68 [(2,3),(3,1),(7,1)] [(2,1),(3,2),(7,1),(23,1)])
    (.split (.leaf 63 29 4 28 [(2,3),(3,2),(7,1)] [(2,1),(3,2),(7,1),(29,1)])
    (.split (.leaf 21 93 4 92 [(2,3),(3,1),(7,1)] [(2,1),(3,2),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 33 33 4 32 [(2,3),(3,1),(11,1)] [(2,1),(3,2),(11,2)])
    (.split (.split (.leaf 99 169 2 168 [(2,2),(3,2),(11,1)] [(2,1),(3,2),(11,1),(13,2)])
    (.split (.leaf 99 221 4 220 [(2,3),(3,2),(11,1)] [(2,1),(3,2),(11,1),(13,1),(17,1)])
    (.split (.leaf 117 209 4 208 [(2,3),(3,2),(13,1)] [(2,1),(3,2),(11,1),(13,1),(19,1)])
    (.split (.leaf 429 69 4 68 [(2,3),(3,1),(11,1),(13,1)] [(2,1),(3,2),(11,1),(13,1),(23,1)])
    (.split (.leaf 1287 29 4 28 [(2,3),(3,2),(11,1),(13,1)] [(2,1),(3,2),(11,1),(13,1),(29,1)])
    (.split (.leaf 429 93 4 92 [(2,3),(3,1),(11,1),(13,1)] [(2,1),(3,2),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 99 17 8 16 [(2,4),(3,2),(11,1)] [(2,1),(3,2),(11,1),(17,1)])
    (.split (.leaf 9 209 4 208 [(2,3),(3,2)] [(2,1),(3,2),(11,1),(19,1)])
    (.split (.leaf 33 69 4 68 [(2,3),(3,1),(11,1)] [(2,1),(3,2),(11,1),(23,1)])
    (.split (.leaf 99 29 4 28 [(2,3),(3,2),(11,1)] [(2,1),(3,2),(11,1),(29,1)])
    (.split (.leaf 33 93 4 92 [(2,3),(3,1),(11,1)] [(2,1),(3,2),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 9 169 2 168 [(2,2),(3,2)] [(2,1),(3,2),(13,2)])
    (.split (.leaf 9 221 4 220 [(2,3),(3,2)] [(2,1),(3,2),(13,1),(17,1)])
    (.split (.leaf 9 247 4 244 [(2,3),(3,2)] [(2,1),(3,2),(13,1),(19,1)])
    (.split (.leaf 39 69 4 68 [(2,3),(3,1),(13,1)] [(2,1),(3,2),(13,1),(23,1)])
    (.split (.leaf 117 29 4 28 [(2,3),(3,2),(13,1)] [(2,1),(3,2),(13,1),(29,1)])
    (.split (.leaf 39 93 4 92 [(2,3),(3,1),(13,1)] [(2,1),(3,2),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 9 17 8 16 [(2,4),(3,2)] [(2,1),(3,2),(17,1)])
    (.split (.leaf 3 57 8 56 [(2,4),(3,1)] [(2,1),(3,2),(19,1)])
    (.split (.leaf 3 69 4 68 [(2,3),(3,1)] [(2,1),(3,2),(23,1)])
    (.split (.leaf 9 29 4 28 [(2,3),(3,2)] [(2,1),(3,2),(29,1)])
    (.split (.leaf 3 93 4 92 [(2,3),(3,1)] [(2,1),(3,2),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 15 25 4 24 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,3)])
    (.split (.split (.leaf 75 49 8 48 [(2,4),(3,1),(5,2)] [(2,1),(3,1),(5,2),(7,2)])
    (.split (.split (.leaf 1155 55 2 54 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,2)])
    (.split (.leaf 1155 65 4 64 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(13,1)])
    (.split (.leaf 1155 85 4 84 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(17,1)])
    (.split (.leaf 1155 95 4 92 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(19,1)])
    (.split (.leaf 1155 115 2 114 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(23,1)])
    (.split (.leaf 1155 145 2 144 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(29,1)])
    (.split (.leaf 1155 155 2 154 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,2),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.leaf 105 65 4 64 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(13,1)])
    (.split (.leaf 105 85 4 84 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(17,1)])
    (.split (.leaf 105 95 4 92 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(19,1)])
    (.split (.leaf 105 115 2 114 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(23,1)])
    (.split (.leaf 105 145 2 144 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(29,1)])
    (.split (.leaf 105 155 2 154 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,2),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 165 55 2 54 [(2,2),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,2)])
    (.split (.leaf 165 65 4 64 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(13,1)])
    (.split (.leaf 165 85 4 84 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(17,1)])
    (.split (.leaf 165 95 4 92 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(19,1)])
    (.split (.leaf 165 115 2 114 [(2,2),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(23,1)])
    (.split (.leaf 165 145 2 144 [(2,2),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(29,1)])
    (.split (.leaf 165 155 2 154 [(2,2),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,2),(11,1),(31,1)])
    .done)))))))
    (.split (.leaf 15 65 4 64 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,2),(13,1)])
    (.split (.leaf 15 85 4 84 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,2),(17,1)])
    (.split (.leaf 15 95 4 92 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,2),(19,1)])
    (.split (.leaf 15 115 2 114 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,2),(23,1)])
    (.split (.leaf 15 145 2 144 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,2),(29,1)])
    (.split (.leaf 15 155 2 154 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 15 49 8 48 [(2,4),(3,1),(5,1)] [(2,1),(3,1),(5,1),(7,2)])
    (.split (.split (.leaf 105 121 4 120 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(11,2)])
    (.split (.split (.leaf 1155 169 2 168 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,2)])
    (.split (.leaf 1155 221 4 220 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 1365 209 4 208 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 1365 253 4 252 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 15015 29 4 28 [(2,3),(3,1),(5,1),(7,1),(11,1),(13,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 1365 341 4 340 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 1155 17 8 16 [(2,4),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(17,1)])
    (.split (.leaf 105 209 4 208 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(19,1)])
    (.split (.leaf 105 253 4 252 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(23,1)])
    (.split (.leaf 1155 29 4 28 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(29,1)])
    (.split (.leaf 105 341 4 340 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 105 169 2 168 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(13,2)])
    (.split (.leaf 105 221 4 220 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 105 247 4 244 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 105 299 4 296 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 1365 29 4 28 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,1),(3,1),(5,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 105 403 4 400 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 105 17 8 16 [(2,4),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(17,1)])
    (.split (.split (.leaf 105 361 2 360 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(19,2)])
    (.split (.leaf 105 437 4 436 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(19,1),(23,1)])
    (.split (.leaf 105 551 2 550 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(19,1),(29,1)])
    (.split (.leaf 105 589 2 588 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(19,1),(31,1)])
    .done))))
    (.split (.leaf 15 161 8 160 [(2,4),(3,1),(5,1)] [(2,1),(3,1),(5,1),(7,1),(23,1)])
    (.split (.leaf 105 29 4 28 [(2,3),(3,1),(5,1),(7,1)] [(2,1),(3,1),(5,1),(7,1),(29,1)])
    (.split (.leaf 15 217 8 216 [(2,4),(3,1),(5,1)] [(2,1),(3,1),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 15 121 4 120 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(11,2)])
    (.split (.split (.leaf 165 169 2 168 [(2,2),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,1),(11,1),(13,2)])
    (.split (.leaf 165 221 4 220 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 195 209 4 208 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,1),(5,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 195 253 4 252 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,1),(5,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 2145 29 4 28 [(2,3),(3,1),(5,1),(11,1),(13,1)] [(2,1),(3,1),(5,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 195 341 4 340 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,1),(5,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 165 17 8 16 [(2,4),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,1),(11,1),(17,1)])
    (.split (.leaf 15 209 4 208 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(11,1),(19,1)])
    (.split (.leaf 15 253 4 252 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(11,1),(23,1)])
    (.split (.leaf 165 29 4 28 [(2,3),(3,1),(5,1),(11,1)] [(2,1),(3,1),(5,1),(11,1),(29,1)])
    (.split (.leaf 15 341 4 340 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 15 169 2 168 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(13,2)])
    (.split (.leaf 15 221 4 220 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(13,1),(17,1)])
    (.split (.leaf 15 247 4 244 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(13,1),(19,1)])
    (.split (.leaf 15 299 4 296 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(13,1),(23,1)])
    (.split (.leaf 195 29 4 28 [(2,3),(3,1),(5,1),(13,1)] [(2,1),(3,1),(5,1),(13,1),(29,1)])
    (.split (.leaf 15 403 4 400 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 15 17 8 16 [(2,4),(3,1),(5,1)] [(2,1),(3,1),(5,1),(17,1)])
    (.split (.split (.leaf 15 361 2 360 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(19,2)])
    (.split (.leaf 15 437 4 436 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(19,1),(23,1)])
    (.split (.leaf 15 551 2 550 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(19,1),(29,1)])
    (.split (.leaf 15 589 2 588 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(19,1),(31,1)])
    .done))))
    (.split (.split (.leaf 345 23 2 22 [(2,2),(3,1),(5,1),(23,1)] [(2,1),(3,1),(5,1),(23,2)])
    (.split (.leaf 15 667 2 666 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(23,1),(29,1)])
    (.split (.leaf 15 713 2 712 [(2,2),(3,1),(5,1)] [(2,1),(3,1),(5,1),(23,1),(31,1)])
    .done)))
    (.split (.leaf 15 29 4 28 [(2,3),(3,1),(5,1)] [(2,1),(3,1),(5,1),(29,1)])
    (.split (.split (.leaf 465 31 2 30 [(2,2),(3,1),(5,1),(31,1)] [(2,1),(3,1),(5,1),(31,2)])
    .done)
    .done)))))))))
    (.split (.split (.leaf 3 49 8 48 [(2,4),(3,1)] [(2,1),(3,1),(7,2)])
    (.split (.split (.leaf 21 121 4 120 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(11,2)])
    (.split (.split (.leaf 231 169 2 168 [(2,2),(3,1),(7,1),(11,1)] [(2,1),(3,1),(7,1),(11,1),(13,2)])
    (.split (.leaf 231 221 4 220 [(2,3),(3,1),(7,1),(11,1)] [(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 273 209 4 208 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,1),(7,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 273 253 4 252 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,1),(7,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 3003 29 4 28 [(2,3),(3,1),(7,1),(11,1),(13,1)] [(2,1),(3,1),(7,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 273 341 4 340 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,1),(7,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 231 17 8 16 [(2,4),(3,1),(7,1),(11,1)] [(2,1),(3,1),(7,1),(11,1),(17,1)])
    (.split (.leaf 21 209 4 208 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(11,1),(19,1)])
    (.split (.leaf 21 253 4 252 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(11,1),(23,1)])
    (.split (.leaf 231 29 4 28 [(2,3),(3,1),(7,1),(11,1)] [(2,1),(3,1),(7,1),(11,1),(29,1)])
    (.split (.leaf 21 341 4 340 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 21 169 2 168 [(2,2),(3,1),(7,1)] [(2,1),(3,1),(7,1),(13,2)])
    (.split (.leaf 21 221 4 220 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 21 247 4 244 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 21 299 4 296 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 273 29 4 28 [(2,3),(3,1),(7,1),(13,1)] [(2,1),(3,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 21 403 4 400 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 21 17 8 16 [(2,4),(3,1),(7,1)] [(2,1),(3,1),(7,1),(17,1)])
    (.split (.split (.leaf 21 361 2 360 [(2,2),(3,1),(7,1)] [(2,1),(3,1),(7,1),(19,2)])
    (.split (.leaf 21 437 4 436 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(19,1),(23,1)])
    (.split (.leaf 21 551 2 550 [(2,2),(3,1),(7,1)] [(2,1),(3,1),(7,1),(19,1),(29,1)])
    (.split (.leaf 21 589 2 588 [(2,2),(3,1),(7,1)] [(2,1),(3,1),(7,1),(19,1),(31,1)])
    .done))))
    (.split (.leaf 3 161 8 160 [(2,4),(3,1)] [(2,1),(3,1),(7,1),(23,1)])
    (.split (.leaf 21 29 4 28 [(2,3),(3,1),(7,1)] [(2,1),(3,1),(7,1),(29,1)])
    (.split (.leaf 3 217 8 216 [(2,4),(3,1)] [(2,1),(3,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 3 121 4 120 [(2,3),(3,1)] [(2,1),(3,1),(11,2)])
    (.split (.split (.leaf 33 169 2 168 [(2,2),(3,1),(11,1)] [(2,1),(3,1),(11,1),(13,2)])
    (.split (.leaf 33 221 4 220 [(2,3),(3,1),(11,1)] [(2,1),(3,1),(11,1),(13,1),(17,1)])
    (.split (.leaf 39 209 4 208 [(2,3),(3,1),(13,1)] [(2,1),(3,1),(11,1),(13,1),(19,1)])
    (.split (.leaf 39 253 4 252 [(2,3),(3,1),(13,1)] [(2,1),(3,1),(11,1),(13,1),(23,1)])
    (.split (.leaf 429 29 4 28 [(2,3),(3,1),(11,1),(13,1)] [(2,1),(3,1),(11,1),(13,1),(29,1)])
    (.split (.leaf 39 341 4 340 [(2,3),(3,1),(13,1)] [(2,1),(3,1),(11,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 33 17 8 16 [(2,4),(3,1),(11,1)] [(2,1),(3,1),(11,1),(17,1)])
    (.split (.leaf 3 209 4 208 [(2,3),(3,1)] [(2,1),(3,1),(11,1),(19,1)])
    (.split (.leaf 3 253 4 252 [(2,3),(3,1)] [(2,1),(3,1),(11,1),(23,1)])
    (.split (.leaf 33 29 4 28 [(2,3),(3,1),(11,1)] [(2,1),(3,1),(11,1),(29,1)])
    (.split (.leaf 3 341 4 340 [(2,3),(3,1)] [(2,1),(3,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 3 169 2 168 [(2,2),(3,1)] [(2,1),(3,1),(13,2)])
    (.split (.leaf 3 221 4 220 [(2,3),(3,1)] [(2,1),(3,1),(13,1),(17,1)])
    (.split (.leaf 3 247 4 244 [(2,3),(3,1)] [(2,1),(3,1),(13,1),(19,1)])
    (.split (.leaf 3 299 4 296 [(2,3),(3,1)] [(2,1),(3,1),(13,1),(23,1)])
    (.split (.leaf 39 29 4 28 [(2,3),(3,1),(13,1)] [(2,1),(3,1),(13,1),(29,1)])
    (.split (.leaf 3 403 4 400 [(2,3),(3,1)] [(2,1),(3,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 3 17 8 16 [(2,4),(3,1)] [(2,1),(3,1),(17,1)])
    (.split (.split (.leaf 3 361 2 360 [(2,2),(3,1)] [(2,1),(3,1),(19,2)])
    (.split (.leaf 3 437 4 436 [(2,3),(3,1)] [(2,1),(3,1),(19,1),(23,1)])
    (.split (.leaf 3 551 2 550 [(2,2),(3,1)] [(2,1),(3,1),(19,1),(29,1)])
    (.split (.leaf 3 589 2 588 [(2,2),(3,1)] [(2,1),(3,1),(19,1),(31,1)])
    .done))))
    (.split (.split (.leaf 69 23 2 22 [(2,2),(3,1),(23,1)] [(2,1),(3,1),(23,2)])
    (.split (.leaf 3 667 2 666 [(2,2),(3,1)] [(2,1),(3,1),(23,1),(29,1)])
    (.split (.leaf 3 713 2 712 [(2,2),(3,1)] [(2,1),(3,1),(23,1),(31,1)])
    .done)))
    (.split (.leaf 3 29 4 28 [(2,3),(3,1)] [(2,1),(3,1),(29,1)])
    (.split (.split (.leaf 93 31 2 30 [(2,2),(3,1),(31,1)] [(2,1),(3,1),(31,2)])
    .done)
    .done))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem cover2 : Covers 2 3 (available 2) := by
  exact sound 2 tree2 _ _ (by decide +kernel)
end LatticeDivisors
end

section
namespace LatticeDivisors
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
def tree3 : Certificate :=
    (.split (.split (.split (.split (.split (.leaf 4 16 3 15 [(2,3),(3,1)] [(2,7)])
    (.split (.split (.leaf 20 40 3 39 [(2,3),(3,1),(5,1)] [(2,6),(5,2)])
    (.split (.split (.leaf 280 28 3 27 [(2,4),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,2)])
    (.split (.leaf 560 22 3 21 [(2,5),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(11,1)])
    (.split (.leaf 280 52 3 51 [(2,4),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(13,1)])
    (.split (.leaf 560 34 3 33 [(2,5),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(17,1)])
    (.split (.leaf 1120 19 3 18 [(2,6),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(19,1)])
    (.split (.leaf 1120 23 3 21 [(2,6),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(23,1)])
    (.split (.leaf 1120 29 3 27 [(2,6),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(29,1)])
    (.split (.leaf 1120 31 3 30 [(2,6),(3,1),(5,1),(7,1)] [(2,6),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 80 22 3 21 [(2,5),(3,1),(5,1)] [(2,6),(5,1),(11,1)])
    (.split (.leaf 40 52 3 51 [(2,4),(3,1),(5,1)] [(2,6),(5,1),(13,1)])
    (.split (.leaf 80 34 3 33 [(2,5),(3,1),(5,1)] [(2,6),(5,1),(17,1)])
    (.split (.leaf 160 19 3 18 [(2,6),(3,1),(5,1)] [(2,6),(5,1),(19,1)])
    (.split (.leaf 160 23 3 21 [(2,6),(3,1),(5,1)] [(2,6),(5,1),(23,1)])
    (.split (.leaf 160 29 3 27 [(2,6),(3,1),(5,1)] [(2,6),(5,1),(29,1)])
    (.split (.leaf 160 31 3 30 [(2,6),(3,1),(5,1)] [(2,6),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 56 28 3 27 [(2,4),(3,1),(7,1)] [(2,6),(7,2)])
    (.split (.leaf 112 22 3 21 [(2,5),(3,1),(7,1)] [(2,6),(7,1),(11,1)])
    (.split (.leaf 56 52 3 51 [(2,4),(3,1),(7,1)] [(2,6),(7,1),(13,1)])
    (.split (.leaf 112 34 3 33 [(2,5),(3,1),(7,1)] [(2,6),(7,1),(17,1)])
    (.split (.leaf 224 19 3 18 [(2,6),(3,1),(7,1)] [(2,6),(7,1),(19,1)])
    (.split (.leaf 224 23 3 21 [(2,6),(3,1),(7,1)] [(2,6),(7,1),(23,1)])
    (.split (.leaf 224 29 3 27 [(2,6),(3,1),(7,1)] [(2,6),(7,1),(29,1)])
    (.split (.leaf 224 31 3 30 [(2,6),(3,1),(7,1)] [(2,6),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 16 22 3 21 [(2,5),(3,1)] [(2,6),(11,1)])
    (.split (.leaf 8 52 3 51 [(2,4),(3,1)] [(2,6),(13,1)])
    (.split (.leaf 16 34 3 33 [(2,5),(3,1)] [(2,6),(17,1)])
    (.split (.leaf 32 19 3 18 [(2,6),(3,1)] [(2,6),(19,1)])
    (.split (.leaf 32 23 3 21 [(2,6),(3,1)] [(2,6),(23,1)])
    (.split (.leaf 32 29 3 27 [(2,6),(3,1)] [(2,6),(29,1)])
    (.split (.leaf 32 31 3 30 [(2,6),(3,1)] [(2,6),(31,1)])
    .done))))))))))
    (.split (.split (.leaf 10 40 3 39 [(2,2),(3,1),(5,1)] [(2,5),(5,2)])
    (.split (.split (.leaf 140 28 3 27 [(2,3),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,2)])
    (.split (.leaf 280 22 3 21 [(2,4),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(11,1)])
    (.split (.leaf 140 52 3 51 [(2,3),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(13,1)])
    (.split (.leaf 280 34 3 33 [(2,4),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(17,1)])
    (.split (.leaf 560 19 3 18 [(2,5),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(19,1)])
    (.split (.leaf 560 23 3 21 [(2,5),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(23,1)])
    (.split (.leaf 560 29 3 27 [(2,5),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(29,1)])
    (.split (.leaf 560 31 3 30 [(2,5),(3,1),(5,1),(7,1)] [(2,5),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 40 22 3 21 [(2,4),(3,1),(5,1)] [(2,5),(5,1),(11,1)])
    (.split (.leaf 20 52 3 51 [(2,3),(3,1),(5,1)] [(2,5),(5,1),(13,1)])
    (.split (.leaf 40 34 3 33 [(2,4),(3,1),(5,1)] [(2,5),(5,1),(17,1)])
    (.split (.leaf 80 19 3 18 [(2,5),(3,1),(5,1)] [(2,5),(5,1),(19,1)])
    (.split (.leaf 80 23 3 21 [(2,5),(3,1),(5,1)] [(2,5),(5,1),(23,1)])
    (.split (.leaf 80 29 3 27 [(2,5),(3,1),(5,1)] [(2,5),(5,1),(29,1)])
    (.split (.leaf 80 31 3 30 [(2,5),(3,1),(5,1)] [(2,5),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 28 28 3 27 [(2,3),(3,1),(7,1)] [(2,5),(7,2)])
    (.split (.leaf 56 22 3 21 [(2,4),(3,1),(7,1)] [(2,5),(7,1),(11,1)])
    (.split (.leaf 28 52 3 51 [(2,3),(3,1),(7,1)] [(2,5),(7,1),(13,1)])
    (.split (.leaf 56 34 3 33 [(2,4),(3,1),(7,1)] [(2,5),(7,1),(17,1)])
    (.split (.leaf 112 19 3 18 [(2,5),(3,1),(7,1)] [(2,5),(7,1),(19,1)])
    (.split (.leaf 112 23 3 21 [(2,5),(3,1),(7,1)] [(2,5),(7,1),(23,1)])
    (.split (.leaf 112 29 3 27 [(2,5),(3,1),(7,1)] [(2,5),(7,1),(29,1)])
    (.split (.leaf 112 31 3 30 [(2,5),(3,1),(7,1)] [(2,5),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 8 22 3 21 [(2,4),(3,1)] [(2,5),(11,1)])
    (.split (.leaf 4 52 3 51 [(2,3),(3,1)] [(2,5),(13,1)])
    (.split (.leaf 8 34 3 33 [(2,4),(3,1)] [(2,5),(17,1)])
    (.split (.leaf 16 19 3 18 [(2,5),(3,1)] [(2,5),(19,1)])
    (.split (.leaf 16 23 3 21 [(2,5),(3,1)] [(2,5),(23,1)])
    (.split (.leaf 16 29 3 27 [(2,5),(3,1)] [(2,5),(29,1)])
    (.split (.leaf 16 31 3 30 [(2,5),(3,1)] [(2,5),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 40 25 3 24 [(2,4),(3,1),(5,1)] [(2,4),(5,3)])
    (.split (.leaf 20 70 3 69 [(2,3),(3,1),(5,1)] [(2,4),(5,2),(7,1)])
    (.split (.leaf 100 22 3 21 [(2,3),(3,1),(5,2)] [(2,4),(5,2),(11,1)])
    (.split (.leaf 50 52 3 51 [(2,2),(3,1),(5,2)] [(2,4),(5,2),(13,1)])
    (.split (.leaf 100 34 3 33 [(2,3),(3,1),(5,2)] [(2,4),(5,2),(17,1)])
    (.split (.leaf 200 19 3 18 [(2,4),(3,1),(5,2)] [(2,4),(5,2),(19,1)])
    (.split (.leaf 200 23 3 21 [(2,4),(3,1),(5,2)] [(2,4),(5,2),(23,1)])
    (.split (.leaf 200 29 3 27 [(2,4),(3,1),(5,2)] [(2,4),(5,2),(29,1)])
    (.split (.leaf 200 31 3 30 [(2,4),(3,1),(5,2)] [(2,4),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 70 28 3 27 [(2,2),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,2)])
    (.split (.leaf 140 22 3 21 [(2,3),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(11,1)])
    (.split (.leaf 70 52 3 51 [(2,2),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(13,1)])
    (.split (.leaf 140 34 3 33 [(2,3),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(17,1)])
    (.split (.leaf 280 19 3 18 [(2,4),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(19,1)])
    (.split (.leaf 280 23 3 21 [(2,4),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(23,1)])
    (.split (.leaf 280 29 3 27 [(2,4),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(29,1)])
    (.split (.leaf 280 31 3 30 [(2,4),(3,1),(5,1),(7,1)] [(2,4),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 20 22 3 21 [(2,3),(3,1),(5,1)] [(2,4),(5,1),(11,1)])
    (.split (.leaf 10 52 3 51 [(2,2),(3,1),(5,1)] [(2,4),(5,1),(13,1)])
    (.split (.leaf 20 34 3 33 [(2,3),(3,1),(5,1)] [(2,4),(5,1),(17,1)])
    (.split (.leaf 40 19 3 18 [(2,4),(3,1),(5,1)] [(2,4),(5,1),(19,1)])
    (.split (.leaf 40 23 3 21 [(2,4),(3,1),(5,1)] [(2,4),(5,1),(23,1)])
    (.split (.leaf 40 29 3 27 [(2,4),(3,1),(5,1)] [(2,4),(5,1),(29,1)])
    (.split (.leaf 40 31 3 30 [(2,4),(3,1),(5,1)] [(2,4),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 14 28 3 27 [(2,2),(3,1),(7,1)] [(2,4),(7,2)])
    (.split (.leaf 28 22 3 21 [(2,3),(3,1),(7,1)] [(2,4),(7,1),(11,1)])
    (.split (.leaf 14 52 3 51 [(2,2),(3,1),(7,1)] [(2,4),(7,1),(13,1)])
    (.split (.leaf 28 34 3 33 [(2,3),(3,1),(7,1)] [(2,4),(7,1),(17,1)])
    (.split (.leaf 56 19 3 18 [(2,4),(3,1),(7,1)] [(2,4),(7,1),(19,1)])
    (.split (.leaf 56 23 3 21 [(2,4),(3,1),(7,1)] [(2,4),(7,1),(23,1)])
    (.split (.leaf 56 29 3 27 [(2,4),(3,1),(7,1)] [(2,4),(7,1),(29,1)])
    (.split (.leaf 56 31 3 30 [(2,4),(3,1),(7,1)] [(2,4),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 4 22 3 21 [(2,3),(3,1)] [(2,4),(11,1)])
    (.split (.leaf 2 52 3 51 [(2,2),(3,1)] [(2,4),(13,1)])
    (.split (.leaf 4 34 3 33 [(2,3),(3,1)] [(2,4),(17,1)])
    (.split (.leaf 8 19 3 18 [(2,4),(3,1)] [(2,4),(19,1)])
    (.split (.leaf 8 23 3 21 [(2,4),(3,1)] [(2,4),(23,1)])
    (.split (.leaf 8 29 3 27 [(2,4),(3,1)] [(2,4),(29,1)])
    (.split (.leaf 8 31 3 30 [(2,4),(3,1)] [(2,4),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 20 25 3 24 [(2,3),(3,1),(5,1)] [(2,3),(5,3)])
    (.split (.split (.leaf 140 35 3 33 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,2),(7,2)])
    (.split (.leaf 140 55 3 54 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,2),(7,1),(11,1)])
    (.split (.leaf 140 65 3 63 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,2),(7,1),(13,1)])
    (.split (.leaf 350 34 3 33 [(2,2),(3,1),(5,2),(7,1)] [(2,3),(5,2),(7,1),(17,1)])
    (.split (.leaf 700 19 3 18 [(2,3),(3,1),(5,2),(7,1)] [(2,3),(5,2),(7,1),(19,1)])
    (.split (.leaf 700 23 3 21 [(2,3),(3,1),(5,2),(7,1)] [(2,3),(5,2),(7,1),(23,1)])
    (.split (.leaf 700 29 3 27 [(2,3),(3,1),(5,2),(7,1)] [(2,3),(5,2),(7,1),(29,1)])
    (.split (.leaf 700 31 3 30 [(2,3),(3,1),(5,2),(7,1)] [(2,3),(5,2),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 20 55 3 54 [(2,3),(3,1),(5,1)] [(2,3),(5,2),(11,1)])
    (.split (.leaf 20 65 3 63 [(2,3),(3,1),(5,1)] [(2,3),(5,2),(13,1)])
    (.split (.leaf 50 34 3 33 [(2,2),(3,1),(5,2)] [(2,3),(5,2),(17,1)])
    (.split (.leaf 100 19 3 18 [(2,3),(3,1),(5,2)] [(2,3),(5,2),(19,1)])
    (.split (.leaf 100 23 3 21 [(2,3),(3,1),(5,2)] [(2,3),(5,2),(23,1)])
    (.split (.leaf 100 29 3 27 [(2,3),(3,1),(5,2)] [(2,3),(5,2),(29,1)])
    (.split (.leaf 100 31 3 30 [(2,3),(3,1),(5,2)] [(2,3),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 20 49 3 48 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(7,2)])
    (.split (.split (.leaf 770 22 3 21 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,2)])
    (.split (.leaf 140 143 3 141 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(11,1),(13,1)])
    (.split (.leaf 770 34 3 33 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,1),(17,1)])
    (.split (.leaf 1540 19 3 18 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,1),(19,1)])
    (.split (.leaf 1540 23 3 21 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,1),(23,1)])
    (.split (.leaf 1540 29 3 27 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,1),(29,1)])
    (.split (.leaf 1540 31 3 30 [(2,3),(3,1),(5,1),(7,1),(11,1)] [(2,3),(5,1),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 1820 13 3 12 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,2)])
    (.split (.leaf 910 34 3 33 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 1820 19 3 18 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 1820 23 3 21 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 1820 29 3 27 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 1820 31 3 30 [(2,3),(3,1),(5,1),(7,1),(13,1)] [(2,3),(5,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 70 34 3 33 [(2,2),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(17,1)])
    (.split (.leaf 140 19 3 18 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(19,1)])
    (.split (.leaf 140 23 3 21 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(23,1)])
    (.split (.leaf 140 29 3 27 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(29,1)])
    (.split (.leaf 140 31 3 30 [(2,3),(3,1),(5,1),(7,1)] [(2,3),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 110 22 3 21 [(2,2),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,2)])
    (.split (.leaf 20 143 3 141 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(11,1),(13,1)])
    (.split (.leaf 110 34 3 33 [(2,2),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,1),(17,1)])
    (.split (.leaf 220 19 3 18 [(2,3),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,1),(19,1)])
    (.split (.leaf 220 23 3 21 [(2,3),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,1),(23,1)])
    (.split (.leaf 220 29 3 27 [(2,3),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,1),(29,1)])
    (.split (.leaf 220 31 3 30 [(2,3),(3,1),(5,1),(11,1)] [(2,3),(5,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 260 13 3 12 [(2,3),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,2)])
    (.split (.leaf 130 34 3 33 [(2,2),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,1),(17,1)])
    (.split (.leaf 260 19 3 18 [(2,3),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,1),(19,1)])
    (.split (.leaf 260 23 3 21 [(2,3),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,1),(23,1)])
    (.split (.leaf 260 29 3 27 [(2,3),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,1),(29,1)])
    (.split (.leaf 260 31 3 30 [(2,3),(3,1),(5,1),(13,1)] [(2,3),(5,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 10 34 3 33 [(2,2),(3,1),(5,1)] [(2,3),(5,1),(17,1)])
    (.split (.leaf 20 19 3 18 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(19,1)])
    (.split (.leaf 20 23 3 21 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(23,1)])
    (.split (.leaf 20 29 3 27 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(29,1)])
    (.split (.leaf 20 31 3 30 [(2,3),(3,1),(5,1)] [(2,3),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 4 49 3 48 [(2,3),(3,1)] [(2,3),(7,2)])
    (.split (.split (.leaf 154 22 3 21 [(2,2),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,2)])
    (.split (.leaf 28 143 3 141 [(2,3),(3,1),(7,1)] [(2,3),(7,1),(11,1),(13,1)])
    (.split (.leaf 154 34 3 33 [(2,2),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,1),(17,1)])
    (.split (.leaf 308 19 3 18 [(2,3),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,1),(19,1)])
    (.split (.leaf 308 23 3 21 [(2,3),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,1),(23,1)])
    (.split (.leaf 308 29 3 27 [(2,3),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,1),(29,1)])
    (.split (.leaf 308 31 3 30 [(2,3),(3,1),(7,1),(11,1)] [(2,3),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 364 13 3 12 [(2,3),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,2)])
    (.split (.leaf 182 34 3 33 [(2,2),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,1),(17,1)])
    (.split (.leaf 364 19 3 18 [(2,3),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,1),(19,1)])
    (.split (.leaf 364 23 3 21 [(2,3),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,1),(23,1)])
    (.split (.leaf 364 29 3 27 [(2,3),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,1),(29,1)])
    (.split (.leaf 364 31 3 30 [(2,3),(3,1),(7,1),(13,1)] [(2,3),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 14 34 3 33 [(2,2),(3,1),(7,1)] [(2,3),(7,1),(17,1)])
    (.split (.leaf 28 19 3 18 [(2,3),(3,1),(7,1)] [(2,3),(7,1),(19,1)])
    (.split (.leaf 28 23 3 21 [(2,3),(3,1),(7,1)] [(2,3),(7,1),(23,1)])
    (.split (.leaf 28 29 3 27 [(2,3),(3,1),(7,1)] [(2,3),(7,1),(29,1)])
    (.split (.leaf 28 31 3 30 [(2,3),(3,1),(7,1)] [(2,3),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 22 22 3 21 [(2,2),(3,1),(11,1)] [(2,3),(11,2)])
    (.split (.leaf 4 143 3 141 [(2,3),(3,1)] [(2,3),(11,1),(13,1)])
    (.split (.leaf 22 34 3 33 [(2,2),(3,1),(11,1)] [(2,3),(11,1),(17,1)])
    (.split (.leaf 44 19 3 18 [(2,3),(3,1),(11,1)] [(2,3),(11,1),(19,1)])
    (.split (.leaf 44 23 3 21 [(2,3),(3,1),(11,1)] [(2,3),(11,1),(23,1)])
    (.split (.leaf 44 29 3 27 [(2,3),(3,1),(11,1)] [(2,3),(11,1),(29,1)])
    (.split (.leaf 44 31 3 30 [(2,3),(3,1),(11,1)] [(2,3),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 52 13 3 12 [(2,3),(3,1),(13,1)] [(2,3),(13,2)])
    (.split (.leaf 26 34 3 33 [(2,2),(3,1),(13,1)] [(2,3),(13,1),(17,1)])
    (.split (.leaf 52 19 3 18 [(2,3),(3,1),(13,1)] [(2,3),(13,1),(19,1)])
    (.split (.leaf 52 23 3 21 [(2,3),(3,1),(13,1)] [(2,3),(13,1),(23,1)])
    (.split (.leaf 52 29 3 27 [(2,3),(3,1),(13,1)] [(2,3),(13,1),(29,1)])
    (.split (.leaf 52 31 3 30 [(2,3),(3,1),(13,1)] [(2,3),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 2 34 3 33 [(2,2),(3,1)] [(2,3),(17,1)])
    (.split (.leaf 4 19 3 18 [(2,3),(3,1)] [(2,3),(19,1)])
    (.split (.leaf 4 23 3 21 [(2,3),(3,1)] [(2,3),(23,1)])
    (.split (.leaf 4 29 3 27 [(2,3),(3,1)] [(2,3),(29,1)])
    (.split (.leaf 4 31 3 30 [(2,3),(3,1)] [(2,3),(31,1)])
    .done))))))))))
    (.split (.split (.split (.leaf 10 25 3 24 [(2,2),(3,1),(5,1)] [(2,2),(5,3)])
    (.split (.split (.leaf 70 35 3 33 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,2),(7,2)])
    (.split (.leaf 70 55 3 54 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,2),(7,1),(11,1)])
    (.split (.leaf 70 65 3 63 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,2),(7,1),(13,1)])
    (.split (.leaf 70 85 3 84 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,2),(7,1),(17,1)])
    (.split (.leaf 350 19 3 18 [(2,2),(3,1),(5,2),(7,1)] [(2,2),(5,2),(7,1),(19,1)])
    (.split (.leaf 350 23 3 21 [(2,2),(3,1),(5,2),(7,1)] [(2,2),(5,2),(7,1),(23,1)])
    (.split (.leaf 350 29 3 27 [(2,2),(3,1),(5,2),(7,1)] [(2,2),(5,2),(7,1),(29,1)])
    (.split (.leaf 350 31 3 30 [(2,2),(3,1),(5,2),(7,1)] [(2,2),(5,2),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 10 55 3 54 [(2,2),(3,1),(5,1)] [(2,2),(5,2),(11,1)])
    (.split (.leaf 10 65 3 63 [(2,2),(3,1),(5,1)] [(2,2),(5,2),(13,1)])
    (.split (.leaf 10 85 3 84 [(2,2),(3,1),(5,1)] [(2,2),(5,2),(17,1)])
    (.split (.leaf 50 19 3 18 [(2,2),(3,1),(5,2)] [(2,2),(5,2),(19,1)])
    (.split (.leaf 50 23 3 21 [(2,2),(3,1),(5,2)] [(2,2),(5,2),(23,1)])
    (.split (.leaf 50 29 3 27 [(2,2),(3,1),(5,2)] [(2,2),(5,2),(29,1)])
    (.split (.leaf 50 31 3 30 [(2,2),(3,1),(5,2)] [(2,2),(5,2),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 10 49 3 48 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(7,2)])
    (.split (.split (.leaf 154 55 3 54 [(2,2),(3,1),(7,1),(11,1)] [(2,2),(5,1),(7,1),(11,2)])
    (.split (.leaf 70 143 3 141 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,1),(7,1),(11,1),(13,1)])
    (.split (.leaf 110 119 3 117 [(2,2),(3,1),(5,1),(11,1)] [(2,2),(5,1),(7,1),(11,1),(17,1)])
    (.split (.leaf 770 19 3 18 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,2),(5,1),(7,1),(11,1),(19,1)])
    (.split (.leaf 770 23 3 21 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,2),(5,1),(7,1),(11,1),(23,1)])
    (.split (.leaf 770 29 3 27 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,2),(5,1),(7,1),(11,1),(29,1)])
    (.split (.leaf 770 31 3 30 [(2,2),(3,1),(5,1),(7,1),(11,1)] [(2,2),(5,1),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 910 13 3 12 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,2),(5,1),(7,1),(13,2)])
    (.split (.leaf 130 119 3 117 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(7,1),(13,1),(17,1)])
    (.split (.leaf 910 19 3 18 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,2),(5,1),(7,1),(13,1),(19,1)])
    (.split (.leaf 910 23 3 21 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,2),(5,1),(7,1),(13,1),(23,1)])
    (.split (.leaf 910 29 3 27 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,2),(5,1),(7,1),(13,1),(29,1)])
    (.split (.leaf 910 31 3 30 [(2,2),(3,1),(5,1),(7,1),(13,1)] [(2,2),(5,1),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 10 119 3 117 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(7,1),(17,1)])
    (.split (.leaf 70 19 3 18 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,1),(7,1),(19,1)])
    (.split (.leaf 70 23 3 21 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,1),(7,1),(23,1)])
    (.split (.leaf 70 29 3 27 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,1),(7,1),(29,1)])
    (.split (.leaf 70 31 3 30 [(2,2),(3,1),(5,1),(7,1)] [(2,2),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 22 55 3 54 [(2,2),(3,1),(11,1)] [(2,2),(5,1),(11,2)])
    (.split (.leaf 10 143 3 141 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(11,1),(13,1)])
    (.split (.leaf 10 187 3 186 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(11,1),(17,1)])
    (.split (.leaf 110 19 3 18 [(2,2),(3,1),(5,1),(11,1)] [(2,2),(5,1),(11,1),(19,1)])
    (.split (.leaf 110 23 3 21 [(2,2),(3,1),(5,1),(11,1)] [(2,2),(5,1),(11,1),(23,1)])
    (.split (.leaf 110 29 3 27 [(2,2),(3,1),(5,1),(11,1)] [(2,2),(5,1),(11,1),(29,1)])
    (.split (.leaf 110 31 3 30 [(2,2),(3,1),(5,1),(11,1)] [(2,2),(5,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 130 13 3 12 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(13,2)])
    (.split (.leaf 10 221 3 219 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(13,1),(17,1)])
    (.split (.leaf 130 19 3 18 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(13,1),(19,1)])
    (.split (.leaf 130 23 3 21 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(13,1),(23,1)])
    (.split (.leaf 130 29 3 27 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(13,1),(29,1)])
    (.split (.leaf 130 31 3 30 [(2,2),(3,1),(5,1),(13,1)] [(2,2),(5,1),(13,1),(31,1)])
    .done))))))
    (.split (.split (.leaf 34 85 3 84 [(2,2),(3,1),(17,1)] [(2,2),(5,1),(17,2)])
    (.split (.leaf 170 19 3 18 [(2,2),(3,1),(5,1),(17,1)] [(2,2),(5,1),(17,1),(19,1)])
    (.split (.leaf 170 23 3 21 [(2,2),(3,1),(5,1),(17,1)] [(2,2),(5,1),(17,1),(23,1)])
    (.split (.leaf 170 29 3 27 [(2,2),(3,1),(5,1),(17,1)] [(2,2),(5,1),(17,1),(29,1)])
    (.split (.leaf 170 31 3 30 [(2,2),(3,1),(5,1),(17,1)] [(2,2),(5,1),(17,1),(31,1)])
    .done)))))
    (.split (.leaf 10 19 3 18 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(19,1)])
    (.split (.leaf 10 23 3 21 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(23,1)])
    (.split (.leaf 10 29 3 27 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(29,1)])
    (.split (.leaf 10 31 3 30 [(2,2),(3,1),(5,1)] [(2,2),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 2 49 3 48 [(2,2),(3,1)] [(2,2),(7,2)])
    (.split (.split (.leaf 22 77 3 75 [(2,2),(3,1),(11,1)] [(2,2),(7,1),(11,2)])
    (.split (.leaf 14 143 3 141 [(2,2),(3,1),(7,1)] [(2,2),(7,1),(11,1),(13,1)])
    (.split (.leaf 22 119 3 117 [(2,2),(3,1),(11,1)] [(2,2),(7,1),(11,1),(17,1)])
    (.split (.leaf 154 19 3 18 [(2,2),(3,1),(7,1),(11,1)] [(2,2),(7,1),(11,1),(19,1)])
    (.split (.leaf 154 23 3 21 [(2,2),(3,1),(7,1),(11,1)] [(2,2),(7,1),(11,1),(23,1)])
    (.split (.leaf 154 29 3 27 [(2,2),(3,1),(7,1),(11,1)] [(2,2),(7,1),(11,1),(29,1)])
    (.split (.leaf 154 31 3 30 [(2,2),(3,1),(7,1),(11,1)] [(2,2),(7,1),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 182 13 3 12 [(2,2),(3,1),(7,1),(13,1)] [(2,2),(7,1),(13,2)])
    (.split (.leaf 26 119 3 117 [(2,2),(3,1),(13,1)] [(2,2),(7,1),(13,1),(17,1)])
    (.split (.leaf 182 19 3 18 [(2,2),(3,1),(7,1),(13,1)] [(2,2),(7,1),(13,1),(19,1)])
    (.split (.leaf 182 23 3 21 [(2,2),(3,1),(7,1),(13,1)] [(2,2),(7,1),(13,1),(23,1)])
    (.split (.leaf 182 29 3 27 [(2,2),(3,1),(7,1),(13,1)] [(2,2),(7,1),(13,1),(29,1)])
    (.split (.leaf 182 31 3 30 [(2,2),(3,1),(7,1),(13,1)] [(2,2),(7,1),(13,1),(31,1)])
    .done))))))
    (.split (.leaf 2 119 3 117 [(2,2),(3,1)] [(2,2),(7,1),(17,1)])
    (.split (.leaf 14 19 3 18 [(2,2),(3,1),(7,1)] [(2,2),(7,1),(19,1)])
    (.split (.leaf 14 23 3 21 [(2,2),(3,1),(7,1)] [(2,2),(7,1),(23,1)])
    (.split (.leaf 14 29 3 27 [(2,2),(3,1),(7,1)] [(2,2),(7,1),(29,1)])
    (.split (.leaf 14 31 3 30 [(2,2),(3,1),(7,1)] [(2,2),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 2 121 3 120 [(2,2),(3,1)] [(2,2),(11,2)])
    (.split (.leaf 2 143 3 141 [(2,2),(3,1)] [(2,2),(11,1),(13,1)])
    (.split (.leaf 2 187 3 186 [(2,2),(3,1)] [(2,2),(11,1),(17,1)])
    (.split (.leaf 22 19 3 18 [(2,2),(3,1),(11,1)] [(2,2),(11,1),(19,1)])
    (.split (.leaf 22 23 3 21 [(2,2),(3,1),(11,1)] [(2,2),(11,1),(23,1)])
    (.split (.leaf 22 29 3 27 [(2,2),(3,1),(11,1)] [(2,2),(11,1),(29,1)])
    (.split (.leaf 22 31 3 30 [(2,2),(3,1),(11,1)] [(2,2),(11,1),(31,1)])
    .done)))))))
    (.split (.split (.leaf 26 13 3 12 [(2,2),(3,1),(13,1)] [(2,2),(13,2)])
    (.split (.leaf 2 221 3 219 [(2,2),(3,1)] [(2,2),(13,1),(17,1)])
    (.split (.leaf 26 19 3 18 [(2,2),(3,1),(13,1)] [(2,2),(13,1),(19,1)])
    (.split (.leaf 26 23 3 21 [(2,2),(3,1),(13,1)] [(2,2),(13,1),(23,1)])
    (.split (.leaf 26 29 3 27 [(2,2),(3,1),(13,1)] [(2,2),(13,1),(29,1)])
    (.split (.leaf 26 31 3 30 [(2,2),(3,1),(13,1)] [(2,2),(13,1),(31,1)])
    .done))))))
    (.split (.split (.leaf 2 289 3 288 [(2,2),(3,1)] [(2,2),(17,2)])
    (.split (.leaf 34 19 3 18 [(2,2),(3,1),(17,1)] [(2,2),(17,1),(19,1)])
    (.split (.leaf 34 23 3 21 [(2,2),(3,1),(17,1)] [(2,2),(17,1),(23,1)])
    (.split (.leaf 34 29 3 27 [(2,2),(3,1),(17,1)] [(2,2),(17,1),(29,1)])
    (.split (.leaf 34 31 3 30 [(2,2),(3,1),(17,1)] [(2,2),(17,1),(31,1)])
    .done)))))
    (.split (.leaf 2 19 3 18 [(2,2),(3,1)] [(2,2),(19,1)])
    (.split (.leaf 2 23 3 21 [(2,2),(3,1)] [(2,2),(23,1)])
    (.split (.leaf 2 29 3 27 [(2,2),(3,1)] [(2,2),(29,1)])
    (.split (.leaf 2 31 3 30 [(2,2),(3,1)] [(2,2),(31,1)])
    .done))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem cover3 : Covers 3 2 (available 3) := by
  exact sound 3 tree3 _ _ (by decide +kernel)
end LatticeDivisors
end

section
namespace LatticeDivisors
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
def tree6 : Certificate :=
    (.split (.split (.leaf 1 25 6 24 [(2,2),(3,1)] [(2,1),(5,2)])
    (.split (.split (.leaf 35 7 6 6 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(5,1),(7,2)])
    (.split (.leaf 7 55 6 54 [(2,2),(3,1),(7,1)] [(2,1),(5,1),(7,1),(11,1)])
    (.split (.leaf 35 13 6 12 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(5,1),(7,1),(13,1)])
    (.split (.leaf 7 85 6 84 [(2,2),(3,1),(7,1)] [(2,1),(5,1),(7,1),(17,1)])
    (.split (.leaf 35 19 6 18 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(5,1),(7,1),(19,1)])
    (.split (.leaf 7 115 6 114 [(2,2),(3,1),(7,1)] [(2,1),(5,1),(7,1),(23,1)])
    (.split (.leaf 7 145 6 144 [(2,2),(3,1),(7,1)] [(2,1),(5,1),(7,1),(29,1)])
    (.split (.leaf 35 31 6 30 [(2,2),(3,1),(5,1),(7,1)] [(2,1),(5,1),(7,1),(31,1)])
    .done))))))))
    (.split (.leaf 1 55 6 54 [(2,2),(3,1)] [(2,1),(5,1),(11,1)])
    (.split (.leaf 5 13 6 12 [(2,2),(3,1),(5,1)] [(2,1),(5,1),(13,1)])
    (.split (.leaf 1 85 6 84 [(2,2),(3,1)] [(2,1),(5,1),(17,1)])
    (.split (.leaf 5 19 6 18 [(2,2),(3,1),(5,1)] [(2,1),(5,1),(19,1)])
    (.split (.leaf 1 115 6 114 [(2,2),(3,1)] [(2,1),(5,1),(23,1)])
    (.split (.leaf 1 145 6 144 [(2,2),(3,1)] [(2,1),(5,1),(29,1)])
    (.split (.leaf 5 31 6 30 [(2,2),(3,1),(5,1)] [(2,1),(5,1),(31,1)])
    .done)))))))))
    (.split (.split (.leaf 7 7 6 6 [(2,2),(3,1),(7,1)] [(2,1),(7,2)])
    (.split (.leaf 1 77 6 72 [(2,2),(3,1)] [(2,1),(7,1),(11,1)])
    (.split (.leaf 7 13 6 12 [(2,2),(3,1),(7,1)] [(2,1),(7,1),(13,1)])
    (.split (.leaf 1 119 6 114 [(2,2),(3,1)] [(2,1),(7,1),(17,1)])
    (.split (.leaf 7 19 6 18 [(2,2),(3,1),(7,1)] [(2,1),(7,1),(19,1)])
    (.split (.leaf 1 161 6 156 [(2,2),(3,1)] [(2,1),(7,1),(23,1)])
    (.split (.leaf 1 203 6 198 [(2,2),(3,1)] [(2,1),(7,1),(29,1)])
    (.split (.leaf 7 31 6 30 [(2,2),(3,1),(7,1)] [(2,1),(7,1),(31,1)])
    .done))))))))
    (.split (.split (.leaf 1 121 6 120 [(2,2),(3,1)] [(2,1),(11,2)])
    (.split (.leaf 11 13 6 12 [(2,2),(3,1),(11,1)] [(2,1),(11,1),(13,1)])
    (.split (.leaf 1 187 6 186 [(2,2),(3,1)] [(2,1),(11,1),(17,1)])
    (.split (.leaf 11 19 6 18 [(2,2),(3,1),(11,1)] [(2,1),(11,1),(19,1)])
    (.split (.leaf 1 253 6 252 [(2,2),(3,1)] [(2,1),(11,1),(23,1)])
    (.split (.leaf 1 319 6 318 [(2,2),(3,1)] [(2,1),(11,1),(29,1)])
    (.split (.leaf 11 31 6 30 [(2,2),(3,1),(11,1)] [(2,1),(11,1),(31,1)])
    .done)))))))
    (.split (.leaf 1 13 6 12 [(2,2),(3,1)] [(2,1),(13,1)])
    (.split (.split (.leaf 1 289 6 288 [(2,2),(3,1)] [(2,1),(17,2)])
    (.split (.leaf 17 19 6 18 [(2,2),(3,1),(17,1)] [(2,1),(17,1),(19,1)])
    (.split (.leaf 1 391 6 390 [(2,2),(3,1)] [(2,1),(17,1),(23,1)])
    (.split (.leaf 1 493 6 492 [(2,2),(3,1)] [(2,1),(17,1),(29,1)])
    (.split (.leaf 17 31 6 30 [(2,2),(3,1),(17,1)] [(2,1),(17,1),(31,1)])
    .done)))))
    (.split (.leaf 1 19 6 18 [(2,2),(3,1)] [(2,1),(19,1)])
    (.split (.split (.leaf 1 529 6 528 [(2,2),(3,1)] [(2,1),(23,2)])
    (.split (.leaf 1 667 6 666 [(2,2),(3,1)] [(2,1),(23,1),(29,1)])
    (.split (.leaf 23 31 6 30 [(2,2),(3,1),(23,1)] [(2,1),(23,1),(31,1)])
    .done)))
    (.split (.split (.leaf 29 29 6 24 [(2,2),(3,1),(29,1)] [(2,1),(29,2)])
    (.split (.leaf 29 31 6 30 [(2,2),(3,1),(29,1)] [(2,1),(29,1),(31,1)])
    .done))
    (.split (.leaf 1 31 6 30 [(2,2),(3,1)] [(2,1),(31,1)])
    .done)))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem cover6 : Covers 6 1 (available 6) := by
  exact sound 6 tree6 _ _ (by decide +kernel)
end LatticeDivisors
end

section
namespace LatticeDivisors
lemma by_class {n b j : ℕ} (hn : 5000000 ≤ n)
    (hclass : (b = 3 ∧ j = 2) ∨ (b = 2 ∧ j = 3) ∨ (b = 1 ∧ j = 6))
    (hd : b ∣ n) (hc : Nat.Coprime j n) (cover : Covers j b (available j)) :
    Witness n := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 37 ≤ p
  · obtain ⟨p,hp,hpn,hpl⟩ := h
    have cop : Nat.Coprime b p := by
      exact (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    obtain ⟨v,rfl⟩ := cop.mul_dvd_of_dvd_of_dvd hd hpn
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro hv; rw [hv,mul_zero] at hn; omega)
    exact prime_step hp hpl hclass hv hc
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro hv; rw [hv,mul_zero] at hn; omega)
    apply cover v hv hn hc
    apply available_smooth hc
    intro p hp hpn
    exact lt_of_not_ge fun hbad => h ⟨p,hp,hpn,hbad⟩
theorem replacement (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) : Witness n := by
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  by_cases h2 : 2 ∣ n
  · exact by_class hn (Or.inr (Or.inl ⟨rfl,rfl⟩)) h2
      (p3.coprime_iff_not_dvd.mpr (by omega)) cover3
  have co2 := p2.coprime_iff_not_dvd.mpr h2
  by_cases h3 : 3 ∣ n
  · exact by_class hn (Or.inl ⟨rfl,rfl⟩) h3 co2 cover2
  · have co3 := p3.coprime_iff_not_dvd.mpr h3
    exact by_class hn (Or.inr (Or.inr ⟨rfl,rfl⟩)) (one_dvd _)
      (co2.mul_left co3) cover6
end LatticeDivisors
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
theorem finite_table : OMA.R_oeis_a372916_R1.H1 := by
  intro n _ hn
  exact A372916Box.initial_table n hn
theorem arithmetic : H4 := LatticeDivisors.replacement
theorem earlier_grid (n : ℕ) : Earlier n ↔
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by
  simp only [Earlier, OMA.R_oeis_a372916_R1.grid_eq_ray]
theorem strict_transfer (h : StrictComparison) : OMA.R_oeis_a372916_R1.H2 :=
  weaken fun n hn hd => (earlier_grid n).mpr (h n hn hd)
theorem original_of_strict (h : StrictComparison) : RecordConjectures :=
  OMA.R_oeis_a372916_R1.from_comparison (strict_transfer h)
open scoped Classical
theorem indexed_of_strict (h : StrictComparison) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) :=
  indexed_iff.mp (original_of_strict h)
theorem strict_conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) : StrictComparison :=
  fun n hn hd => (earlier_grid n).mp (strict h₁ h₂ h₃ arithmetic n hn hd)
theorem comparison (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.R_oeis_a372916_R1.H2 :=
  strict_transfer (strict_conditional h₁ h₂ h₃)
theorem conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.S_oeis_a372916.RecordConjectures :=
  original_of_strict (strict_conditional h₁ h₂ h₃)
theorem conditional_indexed (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) :=
  indexed_of_strict (strict_conditional h₁ h₂ h₃)
end LatticeTriangles
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
def DirectionEstimate : Prop :=
  ∀ n : ℕ, 3 ≤ n → oriented n + H n ≤ U n + 1 ∧
    (clean (n / D n) → U n + 1 ≤ oriented n + H n)
def correction (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, normFactor p (n.factorization p)
def PreciseSieve : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + correction n + H m < U m + correction m + H n
theorem corrected (hg : DirectionEstimate) (n : ℕ) (hn : 3 ≤ n) :
    2*triangleCount n + H n ≤ U n + correction n ∧
    (clean (n / D n) → 2*triangleCount n + H n = U n + correction n) := by
  have h : 2*triangleCount n + 1 = oriented n + correction n :=
    count_with_product (by omega)
  obtain ⟨h₁,h₂⟩ := hg n hn
  refine ⟨by omega,fun hc => ?_⟩
  have := h₂ hc
  omega
theorem correction_bounds (n : ℕ) (hn : 0 < n) :
    n.divisors.card ≤ correction n ∧ correction n ≤ (n^2).divisors.card := by
  unfold correction
  rw [← iso_product hn]
  exact ⟨divisor_lower hn,(iso_bound hn).1⟩
theorem original_geometry (hg : DirectionEstimate) : H1 := by
  intro n hn
  obtain ⟨hu,he⟩ := corrected hg n hn
  have hc : 1 ≤ correction n := by unfold correction; rw [← iso_product (show 0 < n by omega)]; omega
  have hb := (correction_bounds n (by omega)).2
  rw [← OMA.R_oeis_a372916_R1.grid_eq_ray]
  exact ⟨by omega, fun h => by specialize he h; omega⟩
theorem precise_of_old (hs : H2) : PreciseSieve := by
  intro n hn he hd
  obtain ⟨m,hm,hmn,hm6,hc,h⟩ := hs n hn he hd
  have := (correction_bounds n (by omega)).2
  exact ⟨m,hm,hmn,hm6,hc,by omega⟩
theorem precise_finite (hg : DirectionEstimate) (hs : PreciseSieve)
    (n : ℕ) (hn : 106 ≤ n) (he : n ≤ 5000000) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by
  obtain ⟨m,hm,hmn,hm6,hc,h⟩ := hs n hn he hd
  have := (corrected hg n (by omega)).1
  have eq := (corrected hg m hm).2 hc
  exact ⟨m,by omega,hmn,hm6,by omega⟩
theorem precise_strict (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    StrictComparison := by
  intro n hn hd
  rcases le_total n 5000000 with he|he
  · exact precise_finite hg hs n hn he hd
  · exact (earlier_grid n).mp (asymptotic_strict hu arithmetic n he hd)
theorem precise_records (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    RecordConjectures :=
  original_of_strict (precise_strict hg hs hu)
end LatticeTriangles
end

section
namespace LatticeTriangles
open Finset Real
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
variable {n : ℕ}
def adjusted (n : ℕ) : ℕ := oriented n + H n - 1
theorem H_lower (hn : 0 < n) : 2*n ≤ H n := by
  have h : 1 ∈ (2*n).divisors.filter clean :=
    mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),by simp [clean]⟩
  have hi := single_le_sum (f := fun d => 2*n / d) (fun i _ => Nat.zero_le _) h
  simpa only [H,Nat.div_one] using hi
theorem H_upper (hn : 0 < n) : (H n : ℝ) ≤ 2*n*(1+log (2*n)) := by
  have h := harmonic_le_one_add_log (2*n)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_mul,Nat.cast_ofNat] at h
  rw [H,Nat.cast_sum]
  calc
    _ = ∑ d ∈ (2*n).divisors.filter clean, 2*(n:ℝ)*(d:ℝ)⁻¹ := by
      refine sum_congr rfl ?_
      intro d hd
      have h₀ := (mem_filter.mp hd).1
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors h₀)
        (by exact_mod_cast (Nat.pos_of_mem_divisors h₀).ne'),Nat.cast_mul,
        Nat.cast_ofNat,div_eq_mul_inv]
    _ ≤ ∑ d ∈ Icc 1 (2*n), 2*(n:ℝ)*(d:ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have h₀ := (mem_filter.mp hd).1
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₀,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h₀)⟩
      · intro i _ _
        positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)
theorem adjusted_exact (hn : 0 < n) :
    2*triangleCount n + H n = adjusted n + correction n := by
  have h : 2*triangleCount n + 1 = oriented n + correction n := count_with_product hn
  have := H_lower hn
  unfold adjusted
  omega
theorem conversion (hn : 0 < n) :
    (adjusted n:ℝ) - 2*n*(1+log (2*n)) ≤ 2*triangleCount n ∧
    2*(triangleCount n:ℝ) ≤ adjusted n := by
  have he := adjusted_exact hn
  have hlo := H_lower hn
  have hi := (correction_bounds n hn).2.trans (divisor_cap hn)
  have hu : 2*triangleCount n ≤ adjusted n := by omega
  have h₁ : adjusted n ≤ 2*triangleCount n + H n := by omega
  have h₂ : (adjusted n:ℝ) ≤ 2*(triangleCount n:ℝ) + H n := by exact_mod_cast h₁
  exact ⟨by linarith only [h₂,H_upper hn],by exact_mod_cast hu⟩
end LatticeTriangles
end

section
namespace LatticeTriangles.Primitive
open Real Finset Weight
open scoped ArithmeticFunction.Moebius
noncomputable def estimate (F : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 ⌊√((2:ℕ):ℝ) * R⌋₊, (μ i:ℝ) * F (R / i)
variable {F : ℝ → ℝ} {A R : ℝ} {l : ℕ}
theorem partial_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A)
    (hR : 0 < R) (l : ℕ) :
    |(∑ i ∈ Icc 1 l, (μ i:ℝ) * F (R / i)) -
        A * R^2 * (∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2)| ≤ 3*R*(1+log l) := by
  rw [mul_sum,← sum_sub_distrib]
  have hh := harmonic_le_one_add_log l
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*R))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have h := tile_error ha ht (by positivity : 0 < R / i)
  rw [show (μ i:ℝ) * F (R / i) - A * R^2 * ((μ i:ℝ) / (i:ℝ)^2) =
    (μ i:ℝ) * (F (R / i) - A * (R / i)^2) by ring,abs_mul]
  calc
    _ ≤ 1 * (3 * (R / i)) := mul_le_mul (mu_le _) h (abs_nonneg _) zero_le_one
    _ = _ := by ring
theorem main_tail (ha : 1 ≤ A ∧ A ≤ π/2) (hR : 0 < R)
    (hl : 0 < l) (hs : R ≤ √2 * (l:ℝ)) :
    |A * R^2 * (∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2) -
      A * R^2 / zetaTwo| ≤ 5/2*R := by
  have ha0 : 0 ≤ A := by linarith [ha.1]
  have ha1 : A ≤ 11/7 := by linarith only [ha.2,pi_lt_d4]
  have ht : A * √2 ≤ 5/2 := le_trans
    (mul_le_mul ha1 sqrt_limits.2.le (sqrt_nonneg _) (by norm_num)) (by norm_num)
  rw [div_eq_mul_one_div (A*R^2) zetaTwo,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ A*R^2)]
  calc
    _ ≤ A * R^2 * (1 / l) := mul_le_mul_of_nonneg_left (zeta_tail hl) (by positivity)
    _ = A * (R / l) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < (l:ℝ))).mpr hs) ha0).trans ht) hR.le
theorem primitive_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A) (hR : 0 < R) :
    |estimate F R - A * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) := by
  let l := ⌊√2 * R⌋₊
  have hlog := log_nonneg (le_max_left 1 R)
  by_cases hl : 0 < l
  · obtain ⟨hs,hu⟩ := cutoff_scale hR hl (show l = ⌊√2 * R⌋₊ from rfl)
    refine le_trans (abs_sub_le _ (A*R^2*(∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2)) _) ?_
    refine le_trans (add_le_add (partial_error ha ht hR l) (main_tail ha hR hl hs)) ?_
    nlinarith [mul_le_mul_of_nonneg_left hu hR.le]
  · have hx : √2 * R < 1 := lt_of_not_ge fun h => hl (Nat.floor_pos.mpr h)
    have hr1 : R ≤ 1 := by nlinarith [sqrt_limits.1]
    have ha0 : 0 ≤ A := by linarith [ha.1]
    have ha1 : A ≤ 2 := by linarith only [ha.2,pi_lt_d4]
    have hz : 1 ≤ zetaTwo := by
      unfold zetaTwo
      nlinarith [pi_gt_three]
    have he : l = 0 := Nat.eq_zero_of_not_pos hl
    have he' : estimate F R = 0 := by
      simp only [estimate,Nat.cast_ofNat]
      rw [show ⌊√2 * R⌋₊ = 0 from he]
      simp
    rw [he',zero_sub,abs_neg,abs_of_nonneg (by have := zeta_bounds.1; positivity)]
    refine le_trans (div_le_self (by positivity) hz) ?_
    nlinarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg R),mul_nonneg hR.le hlog]
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Primitive
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {q : ℝ × ℝ → ℝ} {R : ℝ}
theorem indicator {z : ℤ × ℤ} (hz : z ∈ nonzeroPoints q R) :
    (∑ i ∈ Icc 1 ⌊√2 * R⌋₊, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) =
      if z.1.gcd z.2 = 1 then 1 else 0 := by
  have hn : z.1.gcd z.2 ≠ 0 := fun h => (mem_erase.mp hz).1 <|
    Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2
  have hf : (Icc 1 ⌊√2 * R⌋₊).filter (fun i => i ∣ z.1.gcd z.2) =
      (z.1.gcd z.2).divisors := by
    ext i
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn),
      gcd_le hz h.1⟩,h.1⟩⟩
  rw [← sum_filter,hf]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (z.1.gcd z.2))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply] using h
theorem inversion (hq : Gauge q) (R : ℝ) :
    primitiveCount q R = estimate (latticeCount q) R := by
  let T := nonzeroPoints q R
  let b := Icc 1 ⌊√2 * R⌋₊
  have h (i : ℕ) (hi : i ∈ b) :
      (μ i:ℝ) * latticeCount q (R/i) =
      (∑ z ∈ T, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) / 4 := by
    have hi' : 0 < i := (mem_Icc.mp hi).1
    rw [latticeCount,multiple_count hq R hi',← sum_filter,sum_const,nsmul_eq_mul]
    unfold T
    ring
  rw [estimate,Nat.cast_ofNat,sum_congr rfl h,← sum_div,sum_comm]
  have he : (∑ z ∈ T, ∑ i ∈ b, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) =
      (∑ z ∈ T, if z.1.gcd z.2 = 1 then (1:ℝ) else 0) :=
    sum_congr rfl fun _ hz => indicator hz
  rw [he,sum_boole]
  rfl
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Primitive
open Real Set MeasureTheory Weight
variable {q : ℝ × ℝ → ℝ} {R : ℝ}
theorem cover (hq : Gauge q) (R : ℝ) :
    region q (R - √2/2) ⊆ tiles (window q R) ∧
      tiles (window q R) ⊆ region q (R + √2/2) := by
  constructor
  · intro x hx
    let z : ℤ × ℤ := (⌊x.1+1/2⌋,⌊x.2+1/2⌋)
    have hz : x ∈ cell z := center.mpr rfl
    refine mem_iUnion₂.mpr ⟨z,(mem_window hq).mpr ?_,hz⟩
    have h := hq.2.2 (point z) x
    rw [abs_sub_comm (point z).1,abs_sub_comm (point z).2] at h
    have diff := le_trans h (mul_le_mul_of_nonneg_left (near_center hz) (sqrt_nonneg _))
    change q x ≤ R - √2/2 at hx
    linarith
  · intro x hx
    obtain ⟨z,hz,ht⟩ := mem_iUnion₂.mp hx
    have diff := le_trans (hq.2.2 x (point z))
      (mul_le_mul_of_nonneg_left (near_center ht) (sqrt_nonneg _))
    change q x ≤ R + √2/2
    linarith only [diff, (mem_window hq).mp hz]
theorem count_with_zero (hq : Gauge q) (hr : 0 ≤ R) :
    4 * latticeCount q R + 1 = volume.real (tiles (window q R)) := by
  have hor : ((0,0):ℤ × ℤ) ∈ window q R := by
    rw [mem_window hq]
    simpa [point,at_zero hq] using hr
  have he : (((window q R).erase (0,0)).card : ℝ) + 1 = (window q R).card := by
    exact_mod_cast Finset.card_erase_add_one hor
  rw [tiles_area,latticeCount,nonzeroPoints]
  linarith
theorem tiling (hq : Gauge q) : TileBounds (latticeCount q) (area q) := by
  simp only [TileBounds,Nat.cast_ofNat]
  refine ⟨fun R _ h => small_empty R h,?_⟩
  intro R hr
  have h₀ : 0 < R := pos_of_mul_pos_right (by linarith : 0 < √2 * R) (sqrt_nonneg _)
  have h := cover hq R
  have hc := count_with_zero hq h₀.le
  constructor
  · by_cases hm : 0 < R - √2/2
    · have hf : volume (tiles (window q R)) ≠ ⊤ := by rw [tiles_volume]; finiteness
      have ha := measureReal_mono h.1 hf
      rw [region_area hq hm] at ha
      linarith
    · have hb := mul_le_mul_of_nonneg_left hr (sqrt_nonneg (2:ℝ))
      have hs : R - √2/2 = 0 := by
        linarith [show √2 * (√2 * R) = 2 * R by
          linear_combination R * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [hs]
      have hp : 0 ≤ latticeCount q R := by unfold latticeCount; positivity
      linarith
  · have ha := measureReal_mono h.2 (region_finite hq _)
    rw [region_area hq (by positivity)] at ha
    linarith
theorem count_error (hq : Gauge q) (ha : 1 ≤ area q ∧ area q ≤ π/2) (hR : 0 < R) :
    |primitiveCount q R - area q * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) := by
  rw [inversion hq]
  exact primitive_error ha (tiling hq) hR
end LatticeTriangles.Primitive
end

section
namespace LatticeTriangles.Squares
open Real Set MeasureTheory Primitive Weight
noncomputable def frame (u : Circle) (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.measurableEquivRealProd (rotation u (embed x))
theorem frame_preserves (u : Circle) (s : Set (ℝ × ℝ)) :
    volume (frame u ⁻¹' s) = volume s := by
  let e := Complex.measurableEquivRealProd
  change volume (e.symm ⁻¹' (rotation u ⁻¹' (e ⁻¹' s))) = volume s
  have hp : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod
  rw [hp.symm.measure_preimage_equiv,
    (rotation u).measurePreserving.measure_preimage_emb (rotation u).toHomeomorph.measurableEmbedding,
    hp.measure_preimage_equiv]
theorem point_frame (u : Circle) (x : ℝ × ℝ) : embed (frame u x) = rotation u (embed x) := by
  exact Complex.measurableEquivRealProd.symm_apply_apply _
variable {U V : Finset Circle}
theorem frame_comparison (hu : U.Nonempty) (hv : V.Nonempty) (a : Circle)
    (h : ∀ u ∈ U, u*a ∈ V) :
    area (gauge U) ≤ area (gauge V) := by
  have sub : frame a ⁻¹' region (gauge U) 1 ⊆ region (gauge V) 1 := by
    intro x hx
    change gauge U (frame a x) ≤ 1 at hx
    obtain ⟨u,h₁,h₂⟩ := attained hu (frame a x)
    rw [h₂,point_frame,rotation_apply,rotation_apply,← mul_assoc] at hx
    have he := gauge_le (h _ h₁) x
    rw [rotation_apply,Circle.coe_mul] at he
    exact he.trans hx
  have hh := measureReal_mono sub (region_finite (valid hv) 1)
  rw [measureReal_def,frame_preserves] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4)
theorem lower_area (hu : U.Nonempty) : 1 ≤ area (gauge U) := by
  obtain ⟨u,ha⟩ := hu
  let S := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hs : volume.real S = 4 := by
    rw [measureReal_def]
    change ((volume.prod volume) S).toReal = _
    unfold S
    rw [Measure.prod_prod,volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have sub : frame u ⁻¹' S ⊆ region (gauge U) 1 := by
    intro x hx
    refine le_trans (gauge_le ha x) ?_
    exact max_le (abs_le.mpr hx.1) (abs_le.mpr hx.2)
  have h := measureReal_mono sub (region_finite (valid ⟨u,ha⟩) 1)
  rw [measureReal_def,frame_preserves,← measureReal_def,hs] at h
  simp only [area,Nat.cast_ofNat]
  linarith
theorem upper_area (hu : U.Nonempty) : area (gauge U) ≤ π/2 := by
  let B := Metric.closedBall (0:ℂ) (√2)
  have hs : volume.real B = 2 * π := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp
  have sub : region (gauge U) 1 ⊆ Complex.measurableEquivRealProd.symm ⁻¹' B := by
    intro x hx
    change embed x ∈ Metric.closedBall (0:ℂ) (√2)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (bound hu x).trans (mul_le_of_le_one_right (sqrt_nonneg _) hx)
  have hp := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv B
  have h := measureReal_mono sub (by rw [hp]; exact (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [measureReal_def _ (_ ⁻¹' B),hp,← measureReal_def,hs] at h
  simp only [area,Nat.cast_ofNat]
  linarith
theorem primitive_discrepancy (h : U.Nonempty) {R : ℝ} (hR : 0 < R) :
    |primitiveCount (gauge U) R - area (gauge U) * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) :=
  count_error (valid h) ⟨lower_area h,upper_area h⟩ hR
end LatticeTriangles.Squares
end

section
namespace LatticeTriangles.Squares
open Real Finset Primitive Weight
open scoped Classical
noncomputable def asComplex (z : ℤ × ℤ) : ℂ :=
  ⟨z.1, z.2⟩
def gaussianProd (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
theorem asComplex_mul (z w : ℤ × ℤ) :
    asComplex (gaussianProd z w) = asComplex z * asComplex w := by
  apply Complex.ext <;> simp [asComplex, gaussianProd, Complex.mul_re, Complex.mul_im]
noncomputable def shells (n : ℕ) : Finset (ℤ × ℤ) :=
  let J := Finset.Icc (-(n:ℤ)) (n:ℤ)
  (J ×ˢ J).filter fun z => z.1^2 + z.2^2 = (n:ℤ)
variable {n m : ℕ} {z w : ℤ × ℤ}
theorem mem_shells : z ∈ shells n ↔ z.1^2 + z.2^2 = (n:ℤ) := by
  simp only [shells, mem_filter, mem_product, mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
    rcases le_or_gt x 0 with h | h
    · have hx : x = 0 ∨ x ≤ -1 := by omega
      rcases hx with rfl | ht
      · norm_num
      · constructor <;> nlinarith
    · have ht : 1 ≤ x := h
      constructor <;> nlinarith
  obtain ⟨h₁,h₂⟩ := hb z.1
  obtain ⟨h₃,h₄⟩ := hb z.2
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
theorem split_shells (n : ℕ) : (shells (splitPart n)).Nonempty := by
  have h : ∃ a b : ℕ, splitPart n = a^2 + b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hmod
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (hprime.coprime_iff_not_dvd.mp ((prime_away hprime n).2 (by omega)) hd).elim
  obtain ⟨a,b,h⟩ := h
  refine ⟨(a,b), mem_shells.mpr ?_⟩
  simp [h]
theorem mul_mem_shells (hz : z ∈ shells n) (hw : w ∈ shells m) :
    gaussianProd z w ∈ shells (n*m) := by
  rw [mem_shells, Nat.cast_mul, ← mem_shells.mp hz, ← mem_shells.mp hw]
  simp only [gaussianProd]
  ring
theorem shell_norm (hz : z ∈ shells n) : ‖asComplex z‖^2 = (n:ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [asComplex,← pow_two]
  exact_mod_cast mem_shells.mp hz
noncomputable def unitDirection (x : ℂ) : Circle :=
  if hx : x = 0 then 1 else
    ⟨x / (‖x‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hx)⟩
theorem unitDirection_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitDirection (x*y) = unitDirection x * unitDirection y := by
  apply Circle.ext
  rw [Circle.coe_mul]
  simp [unitDirection, hx, hy, div_eq_mul_inv]
  ring
theorem shell_ne (hn : 0 < n) (hz : z ∈ shells n) : asComplex z ≠ 0 := by
  intro he
  have h := shell_norm hz
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact (Nat.cast_ne_zero.mpr hn.ne') h.symm
noncomputable def frames (n : ℕ) : Finset Circle :=
  (shells n).image (fun z => unitDirection (asComplex z))
theorem frames_nonempty (n : ℕ) : (frames (splitPart n)).Nonempty :=
  (split_shells n).image _
theorem frames_mul (hn : 0 < n) (hm : 0 < m)
    {u v : Circle} (hu : u ∈ frames n) (hv : v ∈ frames m) :
    u*v ∈ frames (n*m) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨gaussianProd z w,mul_mem_shells hz hw,?_⟩
  rw [asComplex_mul,unitDirection_mul (shell_ne hn hz) (shell_ne hm hw)]
noncomputable def splitArea (n : ℕ) : ℝ :=
  area (gauge (frames (splitPart n)))
theorem splitArea_admissible : Admissible splitArea := by
  refine ⟨fun n _ => ⟨lower_area (frames_nonempty n), upper_area (frames_nonempty n)⟩, ?_⟩
  rintro m _ hn ⟨k, rfl⟩
  have hm := Nat.pos_of_mul_pos_right hn
  have hk := Nat.pos_of_mul_pos_left hn
  obtain ⟨v,hv⟩ := frames_nonempty k
  apply frame_comparison (frames_nonempty m) (frames_nonempty (m*k)) v
  intro u hu
  rw [split_mul hm hk]
  exact frames_mul (split_pos hm) (split_pos hk) hu hv
end LatticeTriangles.Squares
end

section
namespace LatticeTriangles
open Weight
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
variable {A : ℕ → ℝ}
def MarkedEstimate (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    |(adjusted n:ℝ) - (n:ℝ)^2*mainWeight A zetaTwo n| ≤ discrepancy n
theorem grid_error (hM : MarkedEstimate A) (n : ℕ) (hn : 3 ≤ n) :
    |(2:ℝ)*triangleCount n - (n:ℝ)^2*mainWeight A zetaTwo n| ≤
      discrepancy n + 2*n*(1+Real.log (2*n)) := by
  obtain ⟨hc,hc'⟩ := conversion (show 0 < n by omega)
  obtain ⟨he,he'⟩ := abs_le.mp (hM n hn)
  rw [abs_le]
  constructor <;> linarith only [hc,hc',he,he']
theorem uniform_of_marked (ha : Admissible A) (hM : MarkedEstimate A) : H3 := by
  refine ⟨mainWeight A zetaTwo,?_,?_⟩
  · intro n hn
    refine ⟨(lower ha (by omega)).le,?_⟩
    rw [← OMA.R_oeis_a372916_R1.grid_eq_ray]
    exact (grid_error hM n hn).trans
      (error_cutoff (by exact_mod_cast (show 1 ≤ n by omega))).1
  · intro b s v u k hb hs hv hk hu hd hc
    exact replacement ha.bounds zeta_bounds.1 hb hs hv hk hu hd hc
theorem main_gain (ha : Admissible A) (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧
      53*(n:ℝ)^2*W A (2*n) ≤ 50*(m:ℝ)^2*W A (2*m) :=
  gain ha (by omega) (arithmetic n hn hd)
theorem large_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m :=
  (earlier_grid n).mp (asymptotic_strict (uniform_of_marked ha hM) arithmetic n hn hd)
theorem comparison_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : StrictComparison :=
  precise_strict hg hs (uniform_of_marked ha hM)
theorem records_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : RecordConjectures :=
  original_of_strict (comparison_of_marked ha hM hg hs)
end LatticeTriangles
end

section
namespace LatticeTriangles.Squares
open Real Finset Primitive Weight
open scoped Classical
variable {U : Finset Circle} {f n : ℕ}
theorem split_of_dvd (hf : f ∣ splitPart n) (hn : 0 < n) : splitPart f = f := by
  have hfp := Nat.pos_of_dvd_of_pos hf (split_pos hn)
  have hc : core f = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    by_cases e : p % 4 = 1
    · exact hp.coprime_iff_not_dvd.mp ((prime_away hp f).1 e) hd
    · exact hp.coprime_iff_not_dvd.mp ((prime_away hp n).2 e)
        (dvd_trans hd (dvd_trans (core_dvd hfp) hf))
  simpa [hc] using parts hfp
theorem area_of_dvd (hf : f ∣ splitPart n) (hn : 0 < n) :
    splitArea f = area (gauge (frames f)) := by
  rw [splitArea, split_of_dvd hf hn]
noncomputable def turn (U : Finset Circle) (a : Circle) : Finset Circle :=
  U.image (fun u => u*a)
theorem turn_nonempty (hu : U.Nonempty) (a : Circle) : (turn U a).Nonempty :=
  hu.image _
theorem turn_area (hu : U.Nonempty) (a : Circle) :
    area (gauge (turn U a)) = area (gauge U) := by
  have ha := turn_nonempty hu a
  apply le_antisymm
  · apply frame_comparison ha hu a⁻¹
    intro v hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    simpa using h
  · apply frame_comparison hu ha a
    intro u h
    exact mem_image_of_mem _ h
theorem turned_discrepancy (hf : f ∣ splitPart n) (hn : 0 < n)
    (a : Circle) {R : ℝ} (hr : 0 < R) :
    |primitiveCount (gauge (turn (frames f) a)) R - splitArea f * R^2 / zetaTwo| ≤
      R * (7+3*log (max 1 R)) := by
  have h : (frames f).Nonempty := by
    simpa only [split_of_dvd hf hn] using frames_nonempty f
  rw [area_of_dvd hf hn, ← turn_area h a]
  exact primitive_discrepancy (turn_nonempty h a) hr
end LatticeTriangles.Squares
namespace LatticeTriangles
open Squares OMA.S_oeis_a372916
theorem records_of_windows (hM : MarkedEstimate splitArea)
    (hg : DirectionEstimate) (hs : PreciseSieve) : RecordConjectures :=
  records_of_marked splitArea_admissible hM hg hs
end LatticeTriangles
end

section
namespace LatticeTriangles.Squares
open Real Finset Primitive Weight
variable {n f k g : ℕ}
noncomputable def radius (n f k g : ℕ) : ℝ :=
  n / ((g:ℝ) * √((f:ℝ)*k))
noncomputable def markedBlock (n f k g : ℕ) (a : Circle) : ℝ :=
  g * primitiveCount (gauge (turn (frames f) a)) (radius n f k g)
noncomputable def mainBlock (f k g : ℕ) : ℝ :=
  splitArea f / ((f:ℝ)*k*g*zetaTwo)
theorem scale_cancel (hn : 0 < n) (hf : 0 < f) (hk : 0 < k) (hg : 0 < g) :
    0 < radius n f k g ∧ radius n f k g ≤ n ∧
    g * radius n f k g = (n:ℝ) / √((f:ℝ)*k) := by
  have h₁ : (1:ℝ) ≤ f := by exact_mod_cast hf
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hs : (1:ℝ) ≤ √((f:ℝ)*k) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h₁ h₂)
  unfold radius
  refine ⟨by positivity, div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h₃ hs), ?_⟩
  field_simp
theorem area_cancel (n : ℕ) (hf : 0 < f) (hk : 0 < k) (hg : 0 < g) :
    g * (splitArea f * (radius n f k g)^2 / zetaTwo) =
      (n:ℝ)^2 * mainBlock f k g := by
  have hz := zeta_bounds.1
  rw [radius, div_pow, mul_pow, sq_sqrt (by positivity), mainBlock]
  field_simp
theorem weighted_primitive_error (hn : 0 < n) (hf : f ∣ splitPart (2*n))
    (hk : 0 < k) (hg : 0 < g) (a : Circle) :
    |markedBlock n f k g a - (n:ℝ)^2 * mainBlock f k g| ≤
      (n:ℝ) * (7+3*log n) / √((f:ℝ)*k) := by
  have h₂ : 0 < 2*n := by omega
  have hfp := Nat.pos_of_dvd_of_pos hf (split_pos h₂)
  obtain ⟨hR,hRn,he⟩ := scale_cancel hn hfp hk hg
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 (radius n f k g))) (max_le h1 hRn)
  rw [markedBlock, ← area_cancel n hfp hk hg, ← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (turned_discrepancy hf h₂ a hR)
    (by positivity : (0:ℝ) ≤ g)).trans ?_
  rw [← mul_assoc, he, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)) (by positivity)
structure WindowTerm where
  f : ℕ
  k : ℕ
  g : ℕ
  angle : Circle
  coeff : ℤ
namespace WindowTerm
variable (w : WindowTerm)
def Valid (n : ℕ) : Prop :=
  w.f ∣ splitPart (2*n) ∧ 0 < w.k ∧ 0 < w.g
noncomputable def count (n : ℕ) : ℝ :=
  w.coeff * markedBlock n w.f w.k w.g w.angle
noncomputable def center : ℝ :=
  w.coeff * mainBlock w.f w.k w.g
noncomputable def cost : ℝ :=
  |(w.coeff:ℝ)| / √((w.f:ℝ)*w.k)
theorem error (hn : 0 < n) (hw : w.Valid n) :
    |w.count n - (n:ℝ)^2 * w.center| ≤ w.cost * (n * (7+3*log n)) := by
  rw [count,center,mul_left_comm ((n:ℝ)^2) (w.coeff:ℝ),← mul_sub,abs_mul,cost,
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (weighted_primitive_error hn hw.1 hw.2.1 hw.2.2 w.angle) (abs_nonneg _)
end WindowTerm
theorem sum_error {ι : Type*} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤
      (∑ i ∈ s, (w i).cost) * (n * (7+3*log n)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (w i).error hn (hw i hi))
theorem global_error {ι : Type*} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n)
    (hc : (∑ i ∈ s, (w i).cost) ≤ 9 * (2*(n:ℝ))^(1/(3:ℝ))) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤ discrepancy n := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine (sum_error s w hn hw).trans ?_
  have h := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (n:ℝ) * (7+3*log n))
  simpa only [discrepancy, Nat.cast_ofNat, mul_assoc] using h
end LatticeTriangles.Squares
end

section
namespace LatticeTriangles.ErrorSum
open Real Finset
noncomputable def productBound (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, cost (parameter p) (d.factorization p)
theorem prime_range {p : ℕ} (hp : p.Prime) : parameter p ≤ 9 / 20 := by
  by_cases h : p % 4 = 1
  · have hp' := hp.two_le
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    exact parameter_upper hp.pos (by norm_num) (by linarith only [h5])
  · norm_num [parameter,h]
theorem margin_product (s : Finset ℕ) : (∏ p ∈ s, margin p) ≤ 9 := by
  let t : Finset ℕ := {2,3,5,7,13,17}
  have he : (∏ p ∈ t, margin p) = ∏ p ∈ s ∪ t, margin p := by
    refine prod_subset subset_union_right ?_
    intro p _ hp
    simp only [t,mem_insert,mem_singleton,not_or] at hp
    simp [margin,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2]
  calc
    _ ≤ ∏ p ∈ s ∪ t, margin p :=
      by
        rw [← prod_sdiff (subset_union_left (s₁ := s) (s₂ := t))]
        exact le_mul_of_one_le_left (prod_nonneg fun p _ => le_trans zero_le_one (margin_one p))
          (one_le_prod fun p _ => margin_one p)
    _ ≤ 9 := by rw [← he]; norm_num [t,margin,prod_insert]
theorem base_product {d : ℕ} (hd : 0 < d) :
    (∏ p ∈ d.primeFactors, base p ^ d.factorization p) = base d := by
  have hc : (∏ p ∈ d.primeFactors, base p ^ d.factorization p) ^ 3 = (d:ℝ) := by
    rw [← prod_pow]
    calc
      _ = ∏ p ∈ d.primeFactors, (p:ℝ) ^ d.factorization p := by
        apply prod_congr rfl
        intro p _
        rw [← pow_mul, mul_comm, pow_mul, base_cube]
      _ = (d:ℝ) := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  apply le_antisymm
  · exact base_ge hc.le
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    · exact prod_nonneg fun p hp =>
        pow_nonneg (base_pos (Nat.prime_of_mem_primeFactors hp).pos).le _
    · rw [base_cube,hc]
theorem product_bound {d : ℕ} (hd : 0 < d) : productBound d ≤ 9 * base d := by
  unfold productBound
  calc
    _ ≤ ∏ p ∈ d.primeFactors, margin p * base p ^ d.factorization p := by
      apply prod_le_prod
      · intro p hp
        exact le_trans (by positivity)
          (cost_lower (parameter_nonneg p) (prime_range (Nat.prime_of_mem_primeFactors hp)) _)
      · exact fun p hp => prime_bound (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ 9 * base d := by
      rw [prod_mul_distrib,base_product hd]
      exact mul_le_mul_of_nonneg_right (margin_product _) (base_pos hd).le
end LatticeTriangles.ErrorSum
namespace LatticeTriangles.Squares
open ErrorSum Weight
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1
theorem product_error {ι : Type*} {n : ℕ} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n)
    (hc : (∑ i ∈ s, (w i).cost) ≤ productBound (2*n)) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤ discrepancy n := by
  apply global_error s w hn hw
  have he := product_bound (d := 2*n) (by omega)
  simpa only [base,Nat.cast_mul,Nat.cast_ofNat] using hc.trans he
def HasExpansion (n : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → WindowTerm),
    (∀ i ∈ s, (w i).Valid n) ∧
    (∑ i ∈ s, (w i).count n) = (adjusted n:ℝ) ∧
    (∑ i ∈ s, (w i).center) = mainWeight splitArea zetaTwo n ∧
    (∑ i ∈ s, (w i).cost) ≤ productBound (2*n)
theorem marked_of_expansion (h : ∀ n, 3 ≤ n → HasExpansion n) :
    MarkedEstimate splitArea := by
  intro n hn
  obtain ⟨s,w,hw,hi,hm,hc⟩ := h n hn
  rw [← hi,← hm]
  exact product_error s w (by omega) hw hc
end LatticeTriangles.Squares
end

section
namespace LatticeTriangles.Inversion
open ArithmeticFunction Finset Real Weight ErrorSum
open scoped ArithmeticFunction.Moebius
variable {p m n : ℕ}
noncomputable def signed : ArithmeticFunction ℝ :=
  ⟨fun n => if core n = 1 then (μ n:ℝ) else 0, by simp⟩
noncomputable def radial : ArithmeticFunction ℝ :=
  ⟨fun n => if core n = 1 then 1 / √(n:ℝ) else 0, by simp⟩
noncomputable def unsigned : ArithmeticFunction ℝ :=
  ⟨fun n => |signed n| * radial n, by simp⟩
theorem signed_apply (n : ℕ) :
    signed n = if core n = 1 then (μ n:ℝ) else 0 := rfl
theorem radial_apply (n : ℕ) :
    radial n = if core n = 1 then 1 / √(n:ℝ) else 0 := rfl
theorem unsigned_apply (n : ℕ) : unsigned n = |signed n| * radial n := rfl
theorem unit_product {a b : ℕ} : a*b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro he
    exact ⟨Nat.eq_one_of_dvd_one ⟨b,he.symm⟩,
      Nat.eq_one_of_dvd_one ⟨a,by rw [mul_comm,he]⟩⟩
  · rintro ⟨rfl,rfl⟩
    rfl
theorem signed_mult : IsMultiplicative signed := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [signed_apply,core],?_⟩
  intro m n hm hn h
  rw [signed_apply,signed_apply,signed_apply,core_mul (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn),isMultiplicative_moebius.2 h,Int.cast_mul]
  simp only [unit_product]
  by_cases h₁ : core m = 1 <;> by_cases h₂ : core n = 1 <;> simp [h₁,h₂]
theorem radial_mult : IsMultiplicative radial := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [radial_apply,core],?_⟩
  intro m n hm hn _
  rw [radial_apply,radial_apply,radial_apply,core_mul (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn),Nat.cast_mul,Real.sqrt_mul (by positivity)]
  simp only [unit_product]
  by_cases h₁ : core m = 1 <;> by_cases h₂ : core n = 1 <;>
    simp [h₁,h₂,mul_comm]
theorem unsigned_mult : IsMultiplicative unsigned := by
  refine ⟨by rw [unsigned_apply,signed_mult.1,radial_mult.1]; norm_num,?_⟩
  intro m n h
  rw [unsigned_apply,unsigned_apply,unsigned_apply,signed_mult.2 h,radial_mult.2 h,
    abs_mul,mul_mul_mul_comm]
theorem signed_at (hp : p.Prime) :
    signed p = if p % 4 = 1 then -1 else 0 := by
  rw [signed_apply,(at_prime hp).2,moebius_apply_prime hp]
  split <;> simp [hp.ne_one]
theorem signed_vanish (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    signed (p^e) = 0 := by
  rw [signed_apply,moebius_apply_prime_pow hp (by omega),if_neg (by omega : e ≠ 1)]
  simp
theorem radial_at (hp : p.Prime) (e : ℕ) :
    radial (p^e) = parameter p ^ e := by
  have sq : √((p:ℝ)^e) = (√(p:ℝ))^e := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [radial_apply,(at_power hp e).2,Nat.cast_pow,sq,parameter]
  by_cases h : p % 4 = 1
  · simp [h]
  · cases e with
    | zero => simp
    | succ e => simp [h,hp.ne_one]
theorem unsigned_at (hp : p.Prime) : unsigned p = parameter p := by
  have h := radial_at hp 1
  rw [pow_one,pow_one] at h
  rw [unsigned_apply,signed_at hp,h,parameter]
  split <;> norm_num
theorem unsigned_vanish (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    unsigned (p^e) = 0 := by
  rw [unsigned_apply,signed_vanish hp he,abs_zero,zero_mul]
theorem convolution (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f*g) n = ∑ i ∈ n.divisors, f i * g (n/i) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j)]
theorem convolution_power (hp : p.Prime) (f g : ArithmeticFunction ℝ) (e : ℕ) :
    (f*g) (p^e) = ∑ j ∈ range (e+1), f (p^j) * g (p^(e-j)) := by
  rw [convolution,Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  rw [Nat.pow_div (by have := mem_range.mp hj; omega : j ≤ e) hp.pos]
theorem two_term (hp : p.Prime) {f : ArithmeticFunction ℝ}
    (h₁ : f 1 = 1) (h₂ : ∀ {i : ℕ}, 2 ≤ i → f (p^i) = 0)
    (g : ArithmeticFunction ℝ) (e : ℕ) :
    (f*g) (p^(e+1)) = g (p^(e+1)) + f p * g (p^e) := by
  rw [convolution_power hp,sum_range_succ',sum_range_succ']
  have hz : (∑ i ∈ range e, f (p^(i+1+1)) * g (p^(e+1-(i+1+1)))) = 0 := by
    exact sum_eq_zero fun i _ => by rw [h₂ (by omega),zero_mul]
  rw [hz,zero_add,pow_zero,h₁,one_mul,Nat.sub_zero,Nat.zero_add,pow_one,
    Nat.add_sub_cancel,add_comm]
end LatticeTriangles.Inversion
end

section
namespace LatticeTriangles.Inversion
open ArithmeticFunction Finset Real ErrorSum
open scoped ArithmeticFunction.zeta
variable {p d : ℕ}
noncomputable def allDiv : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ)
theorem allDiv_apply (hd : 0 < d) : allDiv d = 1 := by
  simp [allDiv, zeta_apply,hd.ne']
theorem allDiv_mult : IsMultiplicative allDiv :=
  isMultiplicative_zeta.natCast
theorem unrestricted_power (hp : p.Prime) (e : ℕ) :
    (allDiv * allDiv) (p^e) = (e:ℝ) + 1 := by
  rw [convolution_power hp]
  have hi : ∀ i : ℕ, allDiv (p^i) = 1 := fun i => allDiv_apply (pow_pos hp.pos i)
  simp [hi]
theorem first_power (hp : p.Prime) (e : ℕ) :
    (unsigned * radial) (p^(e+1)) = 2 * parameter p ^ (e+1) := by
  rw [two_term hp unsigned_mult.1 (unsigned_vanish hp),unsigned_at hp,
    radial_at hp,radial_at hp,pow_succ]
  ring
theorem both_power (hp : p.Prime) (e : ℕ) :
    (unsigned * (unsigned * radial)) (p^e) = coefficient e * parameter p ^ e := by
  cases e with
  | zero =>
    rw [pow_zero,(unsigned_mult.mul (unsigned_mult.mul radial_mult)).1]
    simp [coefficient]
  | succ e =>
    rw [two_term hp unsigned_mult.1 (unsigned_vanish hp),unsigned_at hp,first_power hp]
    cases e with
    | zero =>
      rw [pow_zero,(unsigned_mult.mul radial_mult).1]
      norm_num [coefficient]
      ring
    | succ e =>
      rw [first_power hp, pow_succ _ (e+1)]
      simp only [coefficient,Nat.succ_ne_zero,Nat.succ_inj,↓reduceIte]
      ring
noncomputable def absoluteSum : ArithmeticFunction ℝ :=
  (unsigned * (unsigned * radial)) * (allDiv * allDiv)
theorem absolute_mult : IsMultiplicative absoluteSum :=
  (unsigned_mult.mul (unsigned_mult.mul radial_mult)).mul (allDiv_mult.mul allDiv_mult)
theorem local_cost (hp : p.Prime) (e : ℕ) :
    absoluteSum (p^e) = cost (parameter p) e := by
  rw [absoluteSum,convolution_power hp,cost_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ e := by have := mem_range.mp hj; omega
  rw [both_power hp,unrestricted_power hp,Nat.cast_sub h]
  ring
theorem absolute_product (hd : 0 < d) : absoluteSum d = productBound d := by
  rw [absolute_mult.multiplicative_factorization _ hd.ne',Finsupp.prod,productBound]
  refine prod_congr rfl ?_
  intro p hp
  exact local_cost (Nat.prime_of_mem_primeFactors hp) _
theorem absolute_bound (hd : 0 < d) : absoluteSum d ≤ 9 * base d :=
  (absolute_product hd).le.trans (product_bound hd)
end LatticeTriangles.Inversion
end

section
namespace LatticeTriangles.Inversion
open Finset Real Weight ArithmeticFunction
variable {p n : ℕ}
noncomputable def linear : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ),by simp⟩
theorem linear_apply (n : ℕ) : linear n = (n:ℝ) := rfl
theorem linear_mult : IsMultiplicative linear :=
  ⟨by rw [linear_apply,Nat.cast_one],fun {_ _} _ => Nat.cast_mul _ _⟩
noncomputable def divisorMass : ArithmeticFunction ℝ := allDiv * linear
theorem divisorMass_mult : IsMultiplicative divisorMass := allDiv_mult.mul linear_mult
theorem divisorMass_apply (n : ℕ) : divisorMass n = mass n := by
  rw [divisorMass,mul_comm,convolution,mass_sum]
  apply sum_congr rfl
  intro i hi
  have hdiv := Nat.mem_divisors.mp hi
  rw [linear_apply,allDiv_apply (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2)
    hdiv.1) (Nat.pos_of_mem_divisors hi)),mul_one]
noncomputable def signedSum : ArithmeticFunction ℝ :=
  signed * (signed * divisorMass)
theorem signedSum_mult : IsMultiplicative signedSum :=
  signed_mult.mul (signed_mult.mul divisorMass_mult)
theorem first_signed (hp : p.Prime) (hs : p % 4 = 1) (e : ℕ) :
    (signed * divisorMass) (p^e) = (p:ℝ)^e := by
  cases e with
  | zero => rw [pow_zero,pow_zero,(signed_mult.mul divisorMass_mult).1]
  | succ e =>
    rw [two_term hp signed_mult.1 (signed_vanish hp), signed_at hp,
      if_pos hs,divisorMass_apply,divisorMass_apply,mass_pow hp,mass_pow hp,
      sum_range_succ _ (e+1)]
    ring
theorem signed_power (hp : p.Prime) (e : ℕ) :
    signedSum (p^e) = (splitPart (p^e)).totient * mass (core (p^e)) := by
  rw [(at_power hp e).1,(at_power hp e).2]
  cases e with
  | zero => simp only [pow_zero,signedSum_mult.1,Nat.totient_one,Nat.cast_one,mass_one,mul_one]
  | succ e =>
    rw [signedSum,two_term hp signed_mult.1 (signed_vanish hp),signed_at hp]
    by_cases h : p % 4 = 1
    · rw [if_pos h,if_pos h,if_pos h,one_pow,mass_one,mul_one,
        Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,
        Nat.cast_one,first_signed hp h,first_signed hp h,pow_succ]
      ring
    · rw [if_neg h,if_neg h,if_neg h,one_pow,Nat.totient_one,
        Nat.cast_one,one_mul,zero_mul,add_zero,two_term hp signed_mult.1 (signed_vanish hp),
        signed_at hp,if_neg h,zero_mul,add_zero,divisorMass_apply]
theorem signed_value (hn : 0 < n) :
    signedSum n = (splitPart n).totient * mass (core n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [core,splitPart,mass_one,signedSum_mult.1]
  | prime_pow p k hp _ => exact signed_power hp k
  | coprime a b ha hb hc ia ib =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [signedSum_mult.2 hc,ia ha',ib hb',split_mul ha' hb',core_mul ha' hb',
      Nat.totient_mul (hc.of_dvd (split_dvd ha') (split_dvd hb')),Nat.cast_mul,
      mass_mul (hc.of_dvd (core_dvd ha') (core_dvd hb')),mul_mul_mul_comm]
end LatticeTriangles.Inversion
end

section
namespace LatticeTriangles.Inversion
open Finset Weight Squares ArithmeticFunction
variable {d f : ℕ}
theorem split_unit (hf : 0 < f) : core f = 1 ↔ splitPart f = f := by
  constructor
  · intro h
    simpa only [h,mul_one] using parts hf
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hf
    simpa only [h,mul_one] using parts hf
theorem split_quotient (hd : 0 < d) (hf : f ∣ d) (h : core f = 1) :
    f ∣ splitPart d ∧ splitPart (d/f) = splitPart d / f ∧ core (d/f) = core d := by
  have h₁ := Nat.pos_of_dvd_of_pos hf hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hd hf) h₁
  have hs := split_mul h₁ h₂
  rw [Nat.mul_div_cancel' hf,(split_unit h₁).mp h] at hs
  have hc := core_mul h₁ h₂
  rw [Nat.mul_div_cancel' hf,h,one_mul] at hc
  exact ⟨⟨_,hs⟩, by rw [hs,Nat.mul_div_cancel_left _ h₁],hc.symm⟩
theorem split_divisors (hd : 0 < d) :
    d.divisors.filter (fun f => core f = 1) = (splitPart d).divisors := by
  ext f
  simp only [mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hf,_⟩,h⟩
    exact ⟨(split_quotient hd hf h).1,(split_pos hd).ne'⟩
  · rintro ⟨hf,_⟩
    exact ⟨⟨hf.trans (split_dvd hd),hd.ne'⟩,
      (split_unit (Nat.pos_of_dvd_of_pos hf (split_pos hd))).mpr (split_of_dvd hf hd)⟩
noncomputable def outer (A : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun f => if f ≠ 0 ∧ core f = 1 then A f else 0, by simp⟩
theorem outer_apply (A : ℕ → ℝ) (hf : 0 < f) :
    outer A f = if core f = 1 then A f else 0 := by
  simp [outer,hf.ne']
theorem restrict_sum (A : ℕ → ℝ) (g : ArithmeticFunction ℝ) (hd : 0 < d) :
    (outer A * g) d = ∑ f ∈ (splitPart d).divisors, A f * g (d/f) := by
  rw [convolution,← split_divisors hd,sum_filter]
  refine sum_congr rfl ?_
  intro f hf
  rw [outer_apply A (Nat.pos_of_mem_divisors hf),ite_mul,zero_mul]
theorem weighted_total (A : ℕ → ℝ) (hd : 0 < d) :
    (outer A * signedSum) d = mass (core d) * weightedSum A (splitPart d) := by
  rw [restrict_sum A _ hd,weightedSum,mul_sum]
  refine sum_congr rfl ?_
  intro f hf
  have hf' := Nat.dvd_of_mem_divisors hf
  have h₁ := Nat.pos_of_mem_divisors hf
  have hd' := hf'.trans (split_dvd hd)
  have h := split_quotient hd hd' ((split_unit h₁).mpr (split_of_dvd hf' hd))
  rw [signed_value (Nat.div_pos (Nat.le_of_dvd hd hd') h₁),h.2.1,h.2.2]
  ring
theorem weighted_center (A : ℕ → ℝ) (hd : 0 < d) :
    (outer A * signedSum) d / ((d:ℝ)*zetaTwo) = W A d / zetaTwo := by
  have h : (splitPart d:ℝ) * core d = d := by exact_mod_cast parts hd
  rw [weighted_total A hd,W,reciprocal,average,← h,div_mul_div_comm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end LatticeTriangles.Inversion
end

section
namespace LatticeTriangles.Marks
open Weight Inversion
def Regular (r : Frame) : Prop := ∀ a, Divides a r → splitPart (N a) = 1
variable {a b : GI} {r s : Frame} {p d : ℕ}
theorem divides_trans (h : a ∣ b) (hr : Divides b r) : Divides a r :=
  ⟨h.trans hr.1,h.trans hr.2⟩
theorem divides_self (a : GI) (r : Frame) : Divides a (scaleBy a r) :=
  divides_iff.mpr ⟨r,rfl⟩
theorem unscale_index (hd : 0 < d) (hi : index (scaleBy a r) = d) :
    0 < N a ∧ N a ∣ d ∧ index r = ↑(d / N a) ∧ 0 < d / N a := by
  have hf := divides_index (divides_self a r) hi
  have hn := Nat.pos_of_dvd_of_pos hf hd
  refine ⟨hn,hf,?_,Nat.div_pos (Nat.le_of_dvd hd hf) hn⟩
  rw [scale_index] at hi
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N a:ℤ) ≠ 0)
  rw [hi,← Nat.cast_mul,Nat.mul_div_cancel' hf]
theorem common_split (hc : IsCoprime a b) (ha : 0 < N a) (he : N a = N b) :
    core (N a) = 1 := by
  by_contra hn
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hn
  have hd := h.trans (core_dvd ha)
  have hs := primitive_norm hc hp hd (he ▸ hd)
  exact hp.coprime_iff_not_dvd.mp ((prime_away hp (N a)).1 hs) h
theorem regular_iff (hi : index r ≠ 0) :
    Regular r ↔ ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ¬Divides (above p) r ∧ ¬Divides (star (above p)) r := by
  constructor
  · intro h p hp hs
    have hv (a : GI) (ha : N a = p) : ¬Divides a r := by
      intro hd
      have := h a hd
      rw [ha,(at_prime hp).1,if_pos hs] at this
      exact hp.ne_one this
    exact ⟨hv _ (above_norm hp hs),hv _ ((N_star _).trans (above_norm hp hs))⟩
  · intro h a ha
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have he : 0 < N a := N_pos.mpr (fun hz => num_left_ne hi (zero_dvd_iff.mp (hz ▸ ha.1)))
    have hs : p % 4 = 1 := by
      by_contra h'
      exact hp.coprime_iff_not_dvd.mp ((prime_away hp (N a)).2 h') hd
    rcases split_factor hp hs (hd.trans (split_dvd he)) with hl|hl
    · exact (h p hp hs).1 (divides_trans hl ha)
    · exact (h p hp hs).2 (divides_trans hl ha)
theorem reduce_split (hd : 0 < d) (hi : index r = d) :
    ∃ a s, r = scaleBy a s ∧ core (N a) = 1 ∧ Regular s := by
  induction d using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases hr : Regular r
    · exact ⟨1,r,(scale_one _).symm,by rw [N_unit.mpr isUnit_one]; simp [core],hr⟩
    rw [regular_iff (hi ▸ (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0))] at hr
    push Not at hr
    obtain ⟨p,hp,hs,h⟩ := hr
    obtain ⟨a,ha,hc⟩ : ∃ a, N a = p ∧ Divides a r := by
      by_cases h' : Divides (above p) r
      · exact ⟨_,above_norm hp hs,h'⟩
      · exact ⟨_,(N_star _).trans (above_norm hp hs),h h'⟩
    obtain ⟨s,rfl⟩ := divides_iff.mp hc
    obtain ⟨hn,_,hi',hd'⟩ := unscale_index hd hi
    obtain ⟨b,t,rfl,hb,ht⟩ := ih _ (Nat.div_lt_self hd (ha.symm ▸ hp.one_lt)) hd' hi'
    refine ⟨a*b,t,scale_mul _ _ _,?_,ht⟩
    rw [N_mul,core_mul hn (unscale_index hd' hi').1,hb,ha,(at_prime hp).2,if_pos hs,one_mul]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Weight Inversion
def Rotates (r s : Frame) : Prop := ∃ a, N a = 1 ∧ s = scaleBy a r
variable {a b x y : GI} {r s t : Frame}
theorem unit_inverse (ha : N a = 1) : a * star a = 1 := by
  rw [← N_val,ha,Nat.cast_one]
theorem rotated_of_units (ha : N a = 1) (hb : N b = 1) (t : Frame) :
    Rotates (scaleBy a t) (scaleBy b t) := by
  refine ⟨b*star a,by rw [N_mul,N_star,ha,hb,mul_one],?_⟩
  rw [scale_mul,mul_assoc,mul_comm (star a),unit_inverse ha,mul_one]
theorem rotation_tag (h : Rotates r s) : tag r = tag s := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [scale_tag,ha]
  simp [scaleLabel]
theorem regular_unit (hr : Regular r) (ha : N a = 1) : Regular (scaleBy a r) := by
  intro b hb
  obtain ⟨t,ht⟩ := divides_iff.mp hb
  apply hr b
  rw [divides_iff]
  refine ⟨scaleBy (star a) t,?_⟩
  rw [scale_mul,mul_comm b,← scale_mul,← ht,scale_mul,mul_comm,unit_inverse ha,scale_one]
theorem cancel_ratio (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : index (scaleBy a r) = index (scaleBy b s))
    (hn : index (scaleBy a r) ≠ 0)
    (he : tag (scaleBy a r) = tag (scaleBy b s)) :
    num r.1 * num s.2 = num s.1 * num r.2 := by
  have h := ratio hi he hn
  change a*num r.1 * (b*num s.2) = b*num s.1 * (a*num r.2) at h
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  calc
    _ = a*num r.1 * (b*num s.2) := by ring
    _ = _ := by rw [h]; ring
theorem index_factors (hi : index (scaleBy a t) = index (scaleBy b t))
    (hn : index (scaleBy a t) ≠ 0) : N a = N b := by
  rw [scale_index,scale_index] at hi
  rw [scale_index] at hn
  exact Int.ofNat_inj.mp (mul_right_cancel₀ (right_ne_zero_of_mul hn) hi)
theorem separate_norms (ha : 0 < N a) (hb : 0 < N b) (h₁ : core (N a) = 1)
    (h₂ : core (N b) = 1) (hx : splitPart (N x) = 1) (hy : splitPart (N y) = 1)
    (hc : IsCoprime x y) (hn : 0 < N (a*x)) (he : N (a*x) = N (b*y)) :
    N a = N b ∧ N x = 1 ∧ N y = 1 := by
  have hm := hn
  rw [N_mul] at hn
  rw [he,N_mul] at hm
  have hx' := Nat.pos_of_mul_pos_left hn
  have hy' := Nat.pos_of_mul_pos_left hm
  rw [N_mul,N_mul] at he
  have h := congrArg splitPart he
  rw [split_mul ha hx',split_mul hb hy',(split_unit ha).mp h₁,(split_unit hb).mp h₂,
    hx,hy,mul_one,mul_one] at h
  rw [← h] at he
  have hxy := Nat.eq_of_mul_eq_mul_left ha he
  have hu := (split_unit hx').mp (common_split hc hx' hxy)
  exact ⟨h,hu.symm.trans hx,hxy.symm.trans (hu.symm.trans hx)⟩
theorem unique_regular (hr : Regular r) (hs : Regular s)
    (h₁ : core (N a) = 1) (h₂ : core (N b) = 1)
    (hi : index (scaleBy a r) = index (scaleBy b s))
    (hn : index (scaleBy a r) ≠ 0)
    (he : tag (scaleBy a r) = tag (scaleBy b s)) :
    N a = N b ∧ Rotates r s := by
  have ha := hn
  have hb := hn
  rw [scale_index] at ha
  rw [hi,scale_index] at hb
  have hp : 0 < N a := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul ha)
  have hq : 0 < N b := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul hb)
  obtain ⟨t,x,y,rfl,rfl,hc⟩ := common_scale (right_ne_zero_of_mul ha)
    (cancel_ratio (N_pos.mp hp) (N_pos.mp hq) hi hn he)
  rw [scale_mul,scale_mul] at hi
  rw [scale_mul] at hn
  have h := index_factors hi hn
  rw [scale_index] at hn
  have hax : 0 < N (a*x) := Nat.pos_of_ne_zero (by exact_mod_cast left_ne_zero_of_mul hn)
  obtain ⟨hf,hx,hy⟩ := separate_norms hp hq h₁ h₂ (hr x (divides_self x t))
    (hs y (divides_self y t)) hc hax h
  exact ⟨hf,rotated_of_units hx hy t⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion Squares
open scoped Classical
variable {a : GI} {r s : Frame} {d f : ℕ}
theorem shell_iff {v : Vec} : v ∈ shells f ↔ N (num v) = f := by
  rw [mem_shells,← Int.ofNat_inj,N_cast,size_num]
  rfl
theorem shell_of_dvd (hd : 0 < d) (hf : f ∣ splitPart d) : ∃ a, N a = f := by
  obtain ⟨v,h⟩ := split_shells f
  rw [split_of_dvd hf hd] at h
  exact ⟨_,shell_iff.mp h⟩
theorem shell_four : (shells 1).card = 4 := by decide
noncomputable def rotations (r : Frame) := (shells 1).image fun v => scaleBy (num v) r
theorem mem_rotations : s ∈ rotations r ↔ Rotates r s := by
  rw [rotations,mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨_,shell_iff.mp hv,he.symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨xy a,shell_iff.mpr ha,rfl⟩
theorem card_rotations (hi : index r ≠ 0) : (rotations r).card = 4 := by
  rw [rotations,card_image_of_injOn (fun _ _ _ _ h => num_inj (scalar_inj hi h)),shell_four]
def PreimageFamily (d : ℕ) (U : Finset Frame) (V : ℕ → Finset Frame) : Prop :=
  ∀ f, f ∣ splitPart d → ∀ r, r ∈ V f ↔ ∃ a, N a = f ∧ scaleBy a r ∈ U
abbrev Mark := Σ _ : ℕ, Frame
noncomputable def reduced (d : ℕ) (V : ℕ → Finset Frame) : Finset Mark :=
  (splitPart d).divisors.sigma (fun f => (V f).filter Regular)
def printLabel (x : Mark) := scaleLabel x.1 (tag x.2)
variable {V : ℕ → Finset Frame} {U : Finset Frame} {x : Mark}
theorem mem_reduced (hd : 0 < d) (hv : PreimageFamily d U V) :
    x ∈ reduced d V ↔ x.1 ∣ splitPart d ∧ Regular x.2 ∧
      ∃ a, N a = x.1 ∧ scaleBy a x.2 ∈ U := by
  simp only [reduced,mem_sigma,Nat.mem_divisors,mem_filter]
  constructor
  · rintro ⟨⟨h,_⟩,hx,hr⟩
    exact ⟨h,hr,(hv _ h _).mp hx⟩
  · rintro ⟨h,hr,he⟩
    exact ⟨⟨h,(split_pos hd).ne'⟩,(hv _ h _).mpr he,hr⟩
theorem reduction_image (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) :
    (reduced d V).image printLabel = U.image tag := by
  ext l
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,_,a,ha,h⟩ := (mem_reduced hd hv).mp hx
    exact ⟨_,h,by rw [scale_tag,ha]; rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨a,s,rfl,hc,hs⟩ := reduce_split hd (hu _ hr)
    have hf := (split_quotient hd (divides_index (divides_self a s) (hu _ hr)) hc).1
    exact ⟨⟨N a,s⟩,(mem_reduced hd hv).mpr ⟨hf,hs,a,rfl,hr⟩,(scale_tag _ _).symm⟩
theorem rotation_in_preimage (hd : 0 < d) (hv : PreimageFamily d U V)
    (hx : (⟨f,r⟩:Mark) ∈ reduced d V) (hs : Rotates r s) :
    (⟨f,s⟩:Mark) ∈ reduced d V ∧ printLabel ⟨f,s⟩ = printLabel ⟨f,r⟩ := by
  refine ⟨?_,congrArg (scaleLabel f) (rotation_tag hs).symm⟩
  obtain ⟨hf,hr,b,hb,h⟩ := (mem_reduced hd hv).mp hx
  obtain ⟨a,ha,rfl⟩ := hs
  refine (mem_reduced hd hv).mpr ⟨hf,regular_unit hr ha,b*star a,?_,?_⟩
  · rw [N_mul,N_star,ha,mul_one]
    exact hb
  · change scaleBy (b*star a) (scaleBy a r) ∈ U
    rw [scale_mul,mul_assoc,mul_comm (star a),unit_inverse ha,mul_one]
    exact h
theorem reduced_fiber (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) (hx : (⟨f,r⟩:Mark) ∈ reduced d V) :
    ((reduced d V).filter fun y => printLabel y = printLabel ⟨f,r⟩).card = 4 := by
  obtain ⟨hf,hr,a,ha,h⟩ := (mem_reduced hd hv).mp hx
  have hi : index (scaleBy a r) = d := hu _ h
  have hn : index (scaleBy a r) ≠ 0 := by rw [hi]; omega
  have hn' := hn
  rw [scale_index] at hn'
  change N a = f at ha
  have h₁ := (split_unit (Nat.pos_of_dvd_of_pos hf (split_pos hd))).mpr (split_of_dvd hf hd)
  have e : ((reduced d V).filter fun y => printLabel y = printLabel ⟨f,r⟩) =
      (rotations r).image (fun s => (⟨f,s⟩:Mark)) := by
    ext ⟨g,s⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hy,he⟩
      obtain ⟨hg,hs,b,hb,h'⟩ := (mem_reduced hd hv).mp hy
      change N b = g at hb
      have h₂ := (split_unit (Nat.pos_of_dvd_of_pos hg (split_pos hd))).mpr (split_of_dvd hg hd)
      obtain ⟨heq,hs'⟩ := unique_regular hr hs (by rw [ha]; exact h₁)
        (by rw [hb]; exact h₂) (hi.trans (hu _ h').symm) hn
        (by rw [scale_tag,scale_tag,ha,hb]; exact he.symm)
      rw [ha,hb] at heq
      exact ⟨s,mem_rotations.mpr hs',congrArg (fun v => (⟨v,s⟩:Mark)) heq⟩
    · rintro ⟨t,ht,hst⟩
      rw [← hst]
      exact rotation_in_preimage hd hv hx (mem_rotations.mp ht)
  rw [e,card_image_of_injOn,card_rotations (right_ne_zero_of_mul hn')]
  intro s _ t _ hst
  exact eq_of_heq (Sigma.mk.inj hst).2
theorem count_reduced (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) :
    ∑ f ∈ (splitPart d).divisors, ((V f).filter Regular).card =
      4 * (U.image tag).card := by
  have e := card_eq_sum_card_image printLabel (reduced d V)
  have h (l : Label) (hl : l ∈ (reduced d V).image printLabel) :
      ((reduced d V).filter fun x => printLabel x = l).card = 4 := by
    obtain ⟨⟨f,r⟩,hx,rfl⟩ := mem_image.mp hl
    exact reduced_fiber hd hu hv hx
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm,reduction_image hd hu hv,
    reduced,card_sigma] at e
  exact e
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable def upper (n : ℕ) : GI := ∏ p ∈ n.primeFactors, above p
noncomputable def lower (n : ℕ) : GI := ∏ p ∈ n.primeFactors, star (above p)
noncomputable def twist (u v : ℕ) : GI := upper u * lower v
def Good (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p % 4 = 1
variable {u v p q : ℕ} {a b : GI} {r : Frame}
theorem good_iff (hu : 0 < u) : Good u ↔ core u = 1 := by
  constructor
  · intro h
    unfold core Finsupp.prod
    apply prod_eq_one
    intro p hp
    simp only [if_pos (h p hp),one_pow]
  · intro h p hp
    have he := (split_unit hu).mp h
    have hh := Nat.mem_primeFactors.mp hp
    by_contra hs
    exact hh.1.coprime_iff_not_dvd.mp ((prime_away hh.1 u).2 hs) (by rw [he]; exact hh.2.1)
theorem signed_support (h : signed u ≠ 0) : Good u ∧ Squarefree u := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  rw [signed_apply] at h
  split at h
  next e =>
    exact ⟨(good_iff hu).mpr e,moebius_ne_zero_iff_squarefree.mp (by exact_mod_cast h)⟩
  next => contradiction
theorem prime_separation (hp : p.Prime) (hq : q.Prime)
    (ha : N a = p) (hb : N b = q) (h : p ≠ q) : IsCoprime a b := by
  apply (prime_of_N (ha.symm ▸ hp)).coprime_iff_not_dvd.mpr
  intro he
  have hd := N_dvd he
  rw [ha,hb] at hd
  exact h (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)
theorem norm_product (S : Finset ℕ) (f : ℕ → GI) :
    N (∏ i ∈ S, f i) = ∏ i ∈ S, N (f i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,N_unit.mpr isUnit_one]
  | @insert a S h ih => rw [prod_insert h,prod_insert h,N_mul,ih]
theorem norm_lift (h : signed u ≠ 0) (f : ℕ → GI)
    (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p) :
    N (∏ p ∈ u.primeFactors, f p) = u := by
  obtain ⟨hg,hs⟩ := signed_support h
  rw [norm_product]
  refine Eq.trans ?_ (Nat.prod_primeFactors_of_squarefree hs)
  exact prod_congr rfl fun p hp => hf p (Nat.prime_of_mem_primeFactors hp) (hg p hp)
theorem twist_norm (hu : signed u ≠ 0) (hv : signed v ≠ 0) : N (twist u v) = u*v := by
  rw [twist,N_mul,upper,lower,norm_lift hu above (fun _ => above_norm),norm_lift hv]
  intro p hp hs
  rw [N_star,above_norm hp hs]
theorem coprime_twists (hu : Good u) (hv : Good v) : IsCoprime (upper u) (lower v) := by
  apply IsCoprime.prod_left
  intro p hp
  apply IsCoprime.prod_right
  intro q hq
  have h₁ := Nat.prime_of_mem_primeFactors hp
  have h₂ := Nat.prime_of_mem_primeFactors hq
  have he := above_norm h₁ (hu p hp)
  by_cases h : p = q
  · subst q
    exact coprime_conjugate h₁ (hu p hp) he
  · exact prime_separation h₁ h₂ he ((N_star _).trans (above_norm h₂ (hv q hq))) h
theorem product_divides (hu : Good u) (f : ℕ → GI)
    (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p) :
    Divides (∏ p ∈ u.primeFactors,f p) r ↔ ∀ p ∈ u.primeFactors, Divides (f p) r := by
  refine ⟨fun h p hp => divides_trans (dvd_prod_of_mem f hp) h,?_⟩
  intro h
  have hc : (↑u.primeFactors : Set ℕ).Pairwise (Function.onFun IsCoprime f) := by
    intro p hp q hq hne
    have h₁ := Nat.prime_of_mem_primeFactors hp
    have h₂ := Nat.prime_of_mem_primeFactors hq
    exact prime_separation h₁ h₂ (hf p h₁ (hu p hp)) (hf q h₂ (hu q hq)) hne
  exact ⟨prod_dvd_of_coprime hc fun p hp => (h p hp).1,
    prod_dvd_of_coprime hc fun p hp => (h p hp).2⟩
theorem twist_divides (hu : Good u) (hv : Good v) :
    Divides (twist u v) r ↔ Divides (upper u) r ∧ Divides (lower v) r := by
  have hc := coprime_twists hu hv
  exact ⟨fun h => ⟨divides_trans (dvd_mul_right _ _) h,divides_trans (dvd_mul_left _ _) h⟩,
    fun ⟨h,h'⟩ => ⟨hc.mul_dvd h.1 h'.1,hc.mul_dvd h.2 h'.2⟩⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {d n u v : ℕ} {r : Frame}
noncomputable def forbidden (d : ℕ) (r : Frame) (f : ℕ → GI) : Finset ℕ :=
  d.primeFactors.filter (fun p => p % 4 = 1 ∧ Divides (f p) r)
noncomputable def radical (d : ℕ) (r : Frame) (f : ℕ → GI) :=
  ∏ p ∈ forbidden d r f, p
def Avoids (r : Frame) (f : ℕ → GI) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬Divides (f p) r
variable (f : ℕ → GI)
theorem radical_dvd (d : ℕ) (r : Frame) : radical d r f ∣ d :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
theorem radical_factors (d : ℕ) (r : Frame) :
    (radical d r f).primeFactors = forbidden d r f :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
theorem radical_one (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hr : index r = d) :
    radical d r f = 1 ↔ Avoids r f := by
  rw [radical,prod_eq_one_iff]
  constructor
  · intro h p hp hs hh
    have he := divides_index hh hr
    rw [hf p hp hs] at he
    exact hp.ne_one (h p (mem_filter.mpr ⟨hp.mem_primeFactors he hd.ne',hs,hh⟩))
  · intro h p hp
    obtain ⟨hm,hs,hh⟩ := mem_filter.mp hp
    exact (h p (Nat.prime_of_mem_primeFactors hm) hs hh).elim
theorem radical_support (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hu : u ∈ d.divisors) (hm : μ u ≠ 0) :
    u ∣ radical d r f ↔ core u = 1 ∧ Divides (∏ p ∈ u.primeFactors,f p) r := by
  have hn := Nat.pos_of_mem_divisors hu
  have hq := Nat.pos_of_dvd_of_pos (radical_dvd f d r) hd
  constructor
  · intro h
    have hsub := Nat.primeFactors_mono h hq.ne'
    rw [radical_factors] at hsub
    have hg : Good u := fun _ hp => (mem_filter.mp (hsub hp)).2.1
    exact ⟨(good_iff hn).mp hg,(product_divides hg f hf).mpr
      (fun _ hp => (mem_filter.mp (hsub hp)).2.2)⟩
  · rintro ⟨hc,h⟩
    have hg := (good_iff hn).mpr hc
    have hsub : u.primeFactors ⊆ forbidden d r f := by
      intro p hp
      exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hu) hd.ne' hp,
        hg p hp,(product_divides hg f hf).mp h p hp⟩
    have he := Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm)
    exact he ▸ (show ∏ p ∈ u.primeFactors, p ∣ radical d r f from
      prod_dvd_prod_of_subset _ _ id hsub)
theorem moebius_total (n : ℕ) :
    ∑ u ∈ n.divisors, (μ u:ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  change (↑μ * ↑ζ : ArithmeticFunction ℝ) n = (1 : ArithmeticFunction ℝ) n at h
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  simpa using h
noncomputable def summand (f : ℕ → GI) (r : Frame) (u : ℕ) : ℝ :=
  if Divides (∏ p ∈ u.primeFactors, f p) r then signed u else 0
theorem radical_sum (hf : ∀ p : ℕ, p.Prime → p % 4 = 1 → N (f p) = p)
    (hd : 0 < d) (hr : index r = d) :
    ∑ u ∈ d.divisors, summand f r u = if Avoids r f then 1 else 0 := by
  have h₁ (u : ℕ) (hu : u ∈ d.divisors) :
      summand f r u = if u ∣ radical d r f then (μ u:ℝ) else 0 := by
    rw [summand,signed_apply]
    by_cases hm : μ u = 0
    · simp [hm]
    simp only [radical_support f hf hd hu hm]
    by_cases hc : core u = 1 <;> simp [hc]
  rw [sum_congr rfl h₁,← sum_filter]
  have he : d.divisors.filter (fun u => u ∣ radical d r f) = (radical d r f).divisors := by
    have hq := radical_dvd f d r
    ext u
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(Nat.pos_of_dvd_of_pos hq hd).ne'⟩,
      fun h => ⟨⟨h.1.trans hq,hd.ne'⟩,h.1⟩⟩
  simp only [he,moebius_total,radical_one f hf hd hr]
noncomputable def upperTerm := summand above
noncomputable def lowerTerm := summand (fun p => star (above p))
theorem absence_product (hd : 0 < d) (hr : index r = d) :
    (∑ u ∈ d.divisors, upperTerm r u) * (∑ v ∈ d.divisors, lowerTerm r v) =
      if Regular r then 1 else 0 := by
  have he : Regular r ↔ Avoids r above ∧ Avoids r (fun p => star (above p)) := by
    rw [regular_iff (by rw [hr]; omega),Avoids,Avoids]
    exact ⟨fun h => ⟨fun p hp hs => (h p hp hs).1,fun p hp hs => (h p hp hs).2⟩,
      fun h p hp hs => ⟨h.1 p hp hs,h.2 p hp hs⟩⟩
  rw [upperTerm,lowerTerm,radical_sum _ (fun _ => above_norm) hd hr,
    radical_sum _ (fun _ hp hs => (N_star _).trans (above_norm hp hs)) hd hr]
  by_cases ha : Avoids r above <;> simp [he,ha]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion
open scoped Classical
variable {d u v : ℕ} {r : Frame} {F : Finset Frame}
noncomputable def probe (u v : ℕ) (r : Frame) : ℝ :=
  if Divides (twist u v) r then signed u * signed v else 0
theorem probe_product (u v : ℕ) (r : Frame) :
    probe u v r = upperTerm r u * lowerTerm r v := by
  by_cases hu : signed u = 0
  · simp [probe,hu,upperTerm,summand]
  by_cases hv : signed v = 0
  · simp [probe,hv,lowerTerm,summand]
  simp only [probe,twist_divides (signed_support hu).1 (signed_support hv).1,
    upperTerm,lowerTerm,summand,upper,lower]
  split_ifs <;> simp_all
theorem probe_index (hr : index r = d) (h : probe u v r ≠ 0) : u*v ∣ d := by
  rw [probe] at h
  split at h
  next h' =>
    have he := divides_index h' hr
    rwa [twist_norm (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)] at he
  next => contradiction
theorem probe_total (hd : 0 < d) (hr : index r = d) :
    (∑ u ∈ d.divisors, ∑ v ∈ (d/u).divisors, probe u v r) =
      if Regular r then 1 else 0 := by
  rw [← absence_product hd hr,sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  rw [mul_sum]
  simp only [← probe_product]
  have hf := Nat.dvd_of_mem_divisors hu
  apply sum_subset (Nat.divisors_subset_of_dvd hd.ne' (Nat.div_dvd_of_dvd hf))
  intro v _ hv
  by_contra hne
  have h := Nat.div_pos (Nat.le_of_dvd hd hf) (Nat.pos_of_mem_divisors hu)
  exact hv (Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hf).mpr (probe_index hr hne),h.ne'⟩)
theorem sum_probe (F : Finset Frame) (u v : ℕ) :
    ∑ r ∈ F, probe u v r = signed u *
      (signed v * (((F.filter (Divides (twist u v))).card):ℝ)) := by
  rw [show (∑ r ∈ F, probe u v r) =
    (∑ r ∈ F, if Divides (twist u v) r then signed u * signed v else 0) from rfl,
    ← sum_filter,sum_const,nsmul_eq_mul]
  ring
theorem regular_total (hd : 0 < d) (hf : ∀ r ∈ F, index r = d) :
    ((F.filter Regular).card:ℝ) =
      ∑ u ∈ d.divisors, signed u * ∑ v ∈ (d/u).divisors, signed v *
        (((F.filter (Divides (twist u v))).card):ℝ) := by
  have h : ((F.filter Regular).card:ℝ) = ∑ r ∈ F, if Regular r then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [h,sum_congr rfl (fun r hr => (probe_total hd (hf r hr)).symm),sum_comm]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun v _ => sum_probe F u v
theorem regular_weight (hd : 0 < d) (hf : ∀ r ∈ F, index r = d)
    (B : ℕ → ℕ → ℝ)
    (hb : ∀ u ∈ d.divisors, ∀ v ∈ (d/u).divisors,
      signed u ≠ 0 → signed v ≠ 0 →
        ((F.filter (Divides (twist u v))).card:ℝ) / 4 = B u v) :
    ((F.filter Regular).card:ℝ) / 4 =
      ∑ u ∈ d.divisors, signed u * ∑ v ∈ (d/u).divisors, signed v * B u v := by
  rw [regular_total hd hf,sum_div]
  refine sum_congr rfl ?_
  intro u hu
  rw [mul_div_assoc,sum_div]
  by_cases hm : signed u = 0
  · simp [hm]
  congr 1
  refine sum_congr rfl ?_
  intro v hv
  by_cases hn : signed v = 0
  · simp [hn]
  rw [mul_div_assoc,hb u hu v hv hm hn]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles
open Weight Finset
open OMA.R_oeis_a372916_R1_H2_R1
variable {n : ℕ}
theorem clean_core (n : ℕ) : clean (core n) := by
  intro p hp h
  have h' := Nat.mem_primeFactors.mp hp
  exact h'.1.coprime_iff_not_dvd.mp ((prime_away h'.1 n).1 h) h'.2.1
theorem split_one (hn : 0 < n) : clean n ↔ splitPart n = 1 := by
  constructor
  · intro h
    unfold splitPart
    exact prod_eq_one fun p hp => by
      have h₁ := h p hp
      simp only [if_neg h₁,one_pow]
  · intro h
    have he := parts hn
    rw [h,one_mul] at he
    simpa only [he] using clean_core n
theorem clean_divisors (hn : 0 < n) :
    n.divisors.filter clean = (core n).divisors := by
  ext d
  constructor
  · intro h
    obtain ⟨hd,hc⟩ := mem_filter.mp h
    have hd₀ := Nat.pos_of_mem_divisors hd
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
    have hk₀ : 0 < k := Nat.pos_of_mul_pos_left (show 0 < d*k by rw [← hk]; exact hn)
    have he := parts hd₀
    rw [(split_one hd₀).mp hc,one_mul] at he
    refine Nat.mem_divisors.mpr ⟨⟨core k,?_⟩,(core_pos hn).ne'⟩
    rw [hk,core_mul hd₀ hk₀,he]
  · intro h
    have hd := Nat.dvd_of_mem_divisors h
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (core_dvd hn),hn.ne'⟩,?_⟩
    exact fun p hp => clean_core n p (Nat.primeFactors_mono hd (core_pos hn).ne' hp)
theorem H_formula (hn : 0 < n) :
    (H n : ℝ) = 2*n*reciprocal (core (2*n)) ∧
      (H n : ℝ) = splitPart (2*n) * mass (core (2*n)) := by
  have hn' : 0 < 2*n := by omega
  have hc := core_pos hn'
  have e : (H n : ℝ) = 2*n*reciprocal (core (2*n)) := by
    rw [H,clean_divisors hn',Nat.cast_sum,reciprocal_sum hc,mul_sum]
    refine sum_congr rfl ?_
    intro d hd
    have hd' := (Nat.dvd_of_mem_divisors hd).trans (core_dvd hn')
    rw [Nat.cast_div hd' (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'),
      Nat.cast_mul,Nat.cast_ofNat,one_div,div_eq_mul_inv]
  refine ⟨e,?_⟩
  have ht : (2:ℝ)*n = splitPart (2*n)*(core (2*n):ℝ) := by
    exact_mod_cast (parts hn').symm
  rw [e,ht,reciprocal]
  field_simp
end LatticeTriangles
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion
open scoped Classical
variable {d f n : ℕ} {r : Frame} {a : GI} {F G : Finset Frame}
theorem quotient_pos (hd : 0 < d) (hf : f ∣ d) : 0 < d / f :=
  Nat.div_pos (Nat.le_of_dvd hd hf) (Nat.pos_of_dvd_of_pos hf hd)
theorem normal_scale (hd : 0 < d) (ha : N a ∣ d) :
    Normal d (scaleBy a r).1 (scaleBy a r).2 ↔ Normal (d/N a) r.1 r.2 := by
  have hp : (0:ℤ) < N a := by exact_mod_cast Nat.pos_of_dvd_of_pos ha hd
  have he : (d:ℤ) = (N a:ℤ)*↑(d/N a) := by rw [← Nat.cast_mul,Nat.mul_div_cancel' ha]
  change index (scaleBy a r) = d ∧ 0 ≤ inner (scaleBy a r).1 (scaleBy a r).2 ∧
    inner (scaleBy a r).1 (scaleBy a r).2 < size (stretch a r.1) ↔ _
  rw [scale_index,scale_inner,stretch_size,he,mul_right_inj' hp.ne',
    mul_nonneg_iff_of_pos_left hp,mul_lt_mul_iff_right₀ hp]
  rfl
theorem charge_scale (ha : 0 < N a) :
    charged (tag (scaleBy a r)) ↔ charged (tag r) := by
  rw [scale_tag]
  simp only [charged,scaleLabel,mul_le_mul_iff_right₀ ha,mul_lt_mul_iff_right₀ ha]
theorem free_iff (hd : 0 < d) :
    r ∈ freeFrames d ↔ Normal d r.1 r.2 ∧ ¬charged (tag r) := mem_free hd
theorem free_scale (hd : 0 < d) (ha : N a ∣ d) :
    scaleBy a r ∈ freeFrames d ↔ r ∈ freeFrames (d/N a) := by
  rw [free_iff hd,free_iff (quotient_pos hd ha),normal_scale hd ha,
    charge_scale (Nat.pos_of_dvd_of_pos ha hd)]
theorem free_preimage (hd : 0 < d) :
    PreimageFamily d (freeFrames d) (fun f => freeFrames (d/f)) := by
  intro f hf r
  have h := hf.trans (split_dvd hd)
  constructor
  · intro hr
    obtain ⟨a,ha⟩ := shell_of_dvd hd hf
    exact ⟨a,ha,(free_scale hd (ha.symm ▸ h)).mpr (by rw [ha];exact hr)⟩
  · rintro ⟨a,rfl,hr⟩
    exact (free_scale hd h).mp hr
theorem count_multiples (ha : 0 < N a) (h : ∀ r, scaleBy a r ∈ F ↔ r ∈ G) :
    (F.filter (Divides a)).card = G.card := by
  have he : F.filter (Divides a) = G.image (scaleBy a) := by
    ext r
    rw [mem_filter,mem_image,divides_iff]
    constructor
    · rintro ⟨hr,s,rfl⟩
      exact ⟨s,(h s).mp hr,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(h s).mpr hs,s,rfl⟩
  rw [he,card_image_of_injOn (scale_inj (N_pos.mp ha)).injOn]
theorem weighted_reduced (hd : 0 < d) (hu : ∀ r ∈ F, index r = d)
    {V : ℕ → Finset Frame} (hv : PreimageFamily d F V) :
    ((F.image tag).card:ℝ) = ∑ f ∈ (splitPart d).divisors, ((V f).filter Regular).card / (4:ℝ) := by
  rw [← sum_div,← Nat.cast_sum,count_reduced hd hu hv,Nat.cast_mul,Nat.cast_ofNat]
  ring
theorem free_regular (hd : 0 < d) :
    (((freeFrames d).filter Regular).card:ℝ) / 4 = signedSum d := by
  rw [signedSum,convolution]
  simp only [convolution]
  apply regular_weight hd (fun _ h => ((free_iff hd).mp h).1.1)
  intro u hu v hv h₁ h₂
  have ha : N (twist u v) ∣ d := by
    rw [twist_norm h₁ h₂]
    exact Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
  rw [count_multiples (Nat.pos_of_dvd_of_pos ha hd) (fun _ => free_scale hd ha),
    free_count (quotient_pos hd ha),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    divisorMass_apply,mass_sum,twist_norm h₁ h₂,Nat.div_div_eq_div_mul]
  ring
theorem free_formula (hd : 0 < d) :
    ((freeLabels d).card:ℝ) = splitPart d * mass (core d) := by
  have he := weighted_total (fun _ => 1) hd
  rw [restrict_sum _ _ hd,weightedSum] at he
  simp only [mul_one,one_mul,totient_total] at he
  rw [freeLabels,weighted_reduced hd (fun _ h => ((free_iff hd).mp h).1.1) (free_preimage hd),
    mul_comm,← he]
  exact sum_congr rfl fun _ hf =>
    free_regular (quotient_pos hd ((Nat.dvd_of_mem_divisors hf).trans (split_dvd hd)))
theorem free_correction (hn : 0 < n) :
    (freeLabels (2*n)).card = OMA.R_oeis_a372916_R1_H2_R1.H n := by
  have he := (free_formula (by omega : 0 < 2*n)).trans (H_formula hn).2.symm
  exact_mod_cast he
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Inversion
open Finset Real Weight Squares ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {d f u v g n : ℕ}
noncomputable def muSplit (u : ℕ) : ℤ :=
  if core u = 1 then μ u else 0
theorem cast_muSplit (u : ℕ) : (muSplit u:ℝ) = signed u := by
  simp only [muSplit, signed_apply]
  split <;> simp
theorem unsigned_value (u : ℕ) :
    unsigned u = |signed u| / √(u:ℝ) := by
  rw [unsigned_apply,radial_apply,signed_apply]
  split
  · ring
  · simp
abbrev Turns := ℕ → ℕ → Circle
noncomputable def term (θ : Turns) (f u v g : ℕ) : WindowTerm :=
  ⟨f,u*v,g,θ u v,muSplit u * muSplit v⟩
theorem term_valid (θ : Turns) (hf : f ∈ (splitPart (2*n)).divisors)
    (hu : u ∈ (2*n/f).divisors) (hv : v ∈ (2*n/f/u).divisors)
    (hg : g ∈ (2*n/f/u/v).divisors) : (term θ f u v g).Valid n :=
  ⟨Nat.dvd_of_mem_divisors hf,
    mul_pos (Nat.pos_of_mem_divisors hu) (Nat.pos_of_mem_divisors hv),
    Nat.pos_of_mem_divisors hg⟩
theorem term_cost (θ : Turns) (f u v g : ℕ) :
    (term θ f u v g).cost = 1 / √(f:ℝ) * (unsigned u * unsigned v) := by
  simp only [WindowTerm.cost,term,Int.cast_mul,cast_muSplit,Nat.cast_mul,abs_mul,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ f),
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ u),unsigned_value]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem factor_index (hd : 0 < d) (hf : f ∈ (splitPart d).divisors)
    (hu : u ∈ (d/f).divisors) (hv : v ∈ (d/f/u).divisors)
    (hg : g ∈ (d/f/u/v).divisors) :
    f*(u*(v*(g*(d/f/u/v/g)))) = d ∧ 0 < d/f/u/v/g := by
  constructor
  · rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
      Nat.mul_div_cancel' ((Nat.dvd_of_mem_divisors hf).trans (split_dvd hd))]
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
      (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)
theorem term_center (θ : Turns) (hd : 0 < d) (hf : f ∈ (splitPart d).divisors)
    (hu : u ∈ (d/f).divisors) (hv : v ∈ (d/f/u).divisors)
    (hg : g ∈ (d/f/u/v).divisors) :
    (term θ f u v g).center =
      splitArea f * (signed u * (signed v * (allDiv g * linear (d/f/u/v/g)))) /
        ((d:ℝ)*zetaTwo) := by
  obtain ⟨h,hq⟩ := factor_index hd hf hu hv hg
  have h₁ := Nat.pos_of_mem_divisors hf
  have h₂ := Nat.pos_of_mem_divisors hu
  have h₃ := Nat.pos_of_mem_divisors hv
  have h₄ := Nat.pos_of_mem_divisors hg
  have h₅ := zeta_bounds.1
  have e : (f:ℝ) * (u*(v*(g*((d/f/u/v/g:ℕ):ℝ)))) = d := by exact_mod_cast h
  simp only [WindowTerm.center,term,mainBlock,Int.cast_mul,cast_muSplit,Nat.cast_mul,
    allDiv_apply h₄,one_mul,linear_apply]
  rw [← e]
  field_simp
end LatticeTriangles.Inversion
end

section
namespace LatticeTriangles.Inversion
open Finset Real Weight Squares ErrorSum
variable {d n : ℕ}
noncomputable def total (θ : Turns) (d : ℕ) (F : WindowTerm → ℝ) : ℝ :=
  ∑ f ∈ (splitPart d).divisors, ∑ u ∈ (d/f).divisors,
    ∑ v ∈ (d/f/u).divisors, ∑ g ∈ (d/f/u/v).divisors, F (term θ f u v g)
theorem total_center (θ : Turns) (hd : 0 < d) :
    total θ d WindowTerm.center = W splitArea d / zetaTwo := by
  rw [total,← weighted_center splitArea hd,restrict_sum _ _ hd,signedSum,divisorMass]
  simp only [convolution,mul_sum,sum_div]
  refine sum_congr rfl fun f hf => sum_congr rfl fun u hu =>
    sum_congr rfl fun v hv => sum_congr rfl fun g hg => ?_
  exact term_center θ hd hf hu hv hg
theorem radial_outer : radial = outer (fun f => 1 / √(f:ℝ)) := by
  ext f
  by_cases h : f = 0
  · subst f
    simp
  · rw [outer_apply _ (Nat.pos_of_ne_zero h),radial_apply]
theorem absolute_order :
    absoluteSum = radial * (unsigned * (unsigned * (allDiv * allDiv))) := by
  unfold absoluteSum
  ac_rfl
theorem total_cost (θ : Turns) (hd : 0 < d) :
    total θ d WindowTerm.cost = productBound d := by
  rw [total,← absolute_product hd,absolute_order,radial_outer,restrict_sum _ _ hd]
  simp only [convolution,mul_sum]
  refine sum_congr rfl fun f hf => sum_congr rfl fun u hu =>
    sum_congr rfl fun v hv => sum_congr rfl fun g hg => ?_
  rw [term_cost,allDiv_apply (Nat.pos_of_mem_divisors hg),
    allDiv_apply (factor_index hd hf hu hv hg).2,one_mul,mul_one]
theorem total_error (θ : Turns) (hn : 0 < n) :
    |total θ (2*n) (fun w => w.count n) - (n:ℝ)^2 * total θ (2*n) WindowTerm.center| ≤
      total θ (2*n) WindowTerm.cost * (n * (7+3*log n)) := by
  simp only [total,mul_sum,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  exact WindowTerm.error _ hn (term_valid θ hf hu hv hg)
noncomputable def expanded (θ : Turns) (n : ℕ) : ℝ :=
  total θ (2*n) (fun w => w.count n)
theorem expansion_error (θ : Turns) (hn : 0 < n) :
    |expanded θ n - (n:ℝ)^2 * mainWeight splitArea zetaTwo n| ≤ discrepancy n := by
  have hd : 0 < 2*n := by omega
  have h := total_error θ hn
  rw [total_center θ hd,total_cost θ hd] at h
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_right (ErrorSum.product_bound hd)
    (by positivity : 0 ≤ (n:ℝ) * (7+3*log n))
  simpa only [ErrorSum.base,discrepancy,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using he
def MarkedIdentity : Prop :=
  ∀ n, 3 ≤ n → ∃ θ : Turns, (adjusted n:ℝ) = expanded θ n
theorem estimate_of_identity (h : MarkedIdentity) : MarkedEstimate splitArea := by
  intro n hn
  obtain ⟨θ,he⟩ := h n hn
  rw [he]
  exact expansion_error θ (by omega)
end LatticeTriangles.Inversion
namespace LatticeTriangles
open Inversion OMA.S_oeis_a372916
theorem records_of_identity (h : MarkedIdentity) (hg : DirectionEstimate)
    (hs : PreciseSieve) : RecordConjectures :=
  records_of_windows (estimate_of_identity h) hg hs
end LatticeTriangles
end

section
namespace LatticeTriangles.Marks
open Finset Primitive Real
open scoped Classical
variable {q : ℝ × ℝ → ℝ} {R : ℝ} {v : Vec} {g d f n : ℕ}
theorem scale_window (hq : Gauge q) (hg : 0 < g) :
    v ∈ nonzeroPoints q (R/g) ↔ times g v ∈ nonzeroPoints q R := by
  rw [mem_nonzero hq,mem_nonzero hq]
  have he : q (point (times g v)) = g * q (point v) := by
    simpa [times,point] using hq.2.1 g (by positivity) (point v)
  rw [he,le_div_iff₀ (by positivity : (0:ℝ)<g),mul_comm]
  simp [times,Prod.ext_iff,hg.ne']
theorem content_window (hq : Gauge q) (hg : 0 < g) :
    ((nonzeroPoints q R).filter fun v => content v = g).card =
      ((nonzeroPoints q (R/g)).filter fun v => Int.gcd v.1 v.2 = 1).card := by
  symm
  refine card_bij (fun v _ => times g v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    change content v = 1 at h₂
    exact mem_filter.mpr ⟨(scale_window hq hg).mp h₁,
      by rw [content_times,h₂,mul_one]⟩
  · exact fun _ _ _ _ e => times_inj (by positivity : (g:ℤ) ≠ 0) e
  · intro v hv
    obtain ⟨h₁,rfl⟩ := mem_filter.mp hv
    refine ⟨part v,mem_filter.mpr ⟨(scale_window hq hg).mpr ?_,?_⟩,content_part v⟩
    · rwa [content_part]
    · exact part_primitive (mem_nonzero hq |>.mp h₁).1
theorem embedded_window (hq : Gauge q) (R : ℝ) (hd : 0 < d) :
    ((embedded d (nonzeroPoints q R)).card:ℝ) / 4 =
      ∑ g ∈ d.divisors, (g:ℝ) * primitiveCount q (R/g) := by
  rw [embedded_by_content (fun v hv => ((mem_nonzero hq).mp hv).1) hd,
    Nat.cast_sum,sum_div]
  refine sum_congr rfl ?_
  intro g hg
  rw [Nat.cast_mul,content_window hq (Nat.pos_of_mem_divisors hg),primitiveCount,
    mul_div_assoc]
noncomputable def lifted (n f k : ℕ) (a : Circle) (d : ℕ) : Finset Frame :=
  embedded d (nonzeroPoints (Squares.gauge (Squares.turn (Squares.frames f) a))
    ((n:ℝ) / √((f:ℝ)*k)))
theorem lifted_count (hf : f ∣ Weight.splitPart (2*n)) (hn : 0 < n)
    (k : ℕ) (a : Circle) (hd : 0 < d) :
    ((lifted n f k a d).card:ℝ) / 4 =
      ∑ g ∈ d.divisors, Squares.markedBlock n f k g a := by
  have hw : (Squares.frames f).Nonempty := by
    simpa only [Squares.split_of_dvd hf (by omega)] using Squares.frames_nonempty f
  rw [lifted,embedded_window (Squares.valid (Squares.turn_nonempty hw a)) _ hd]
  refine sum_congr rfl ?_
  intro g _
  rw [Squares.markedBlock,Squares.radius]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Primitive Real Squares Weight
open scoped Classical
variable {a b : GI} {d n f : ℕ} {v : Vec} {r : Frame}
noncomputable def phase (a : GI) := unitDirection (asComplex (xy a))
theorem realize_mul (a b : GI) :
    asComplex (xy (a*b)) = asComplex (xy a) * asComplex (xy b) := by
  rw [← asComplex_mul]
  congr 1
  ext <;> simp [xy,gaussianProd]
  ring
theorem phase_mul (ha : 0 < N a) (hb : 0 < N b) :
    phase (a*b) = phase a * phase b := by
  rw [phase,realize_mul,unitDirection_mul (shell_ne ha (shell_iff.mpr rfl))
    (shell_ne hb (shell_iff.mpr rfl))]
  rfl
theorem realize_stretch (ha : 0 < N a) (v : Vec) :
    asComplex (stretch a v) =
      √(N a:ℝ) • rotation (phase a) (embed (point v)) := by
  have h : xy a ∈ shells (N a) := shell_iff.mpr rfl
  have ht := shell_ne ha h
  have hs : √(N a:ℝ) = ‖asComplex (xy a)‖ := by
    rw [← shell_norm h, Real.sqrt_sq (norm_nonneg _)]
  have he : embed (point v) = asComplex v := rfl
  have hn : (‖asComplex (xy a)‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
  rw [stretch,realize_mul,xy_num,hs,he,rotation_apply,Complex.real_smul]
  have hu : (phase a:ℂ) = asComplex (xy a) / ↑‖asComplex (xy a)‖ := by
    simp [phase,unitDirection,ht]
  rw [hu]
  field_simp
theorem realize_box (n : ℕ) (v : Vec) :
    Marks.box n v ↔ Squares.box (asComplex v) ≤ n := by
  rw [Marks.box,Squares.box,max_le_iff]
  simp only [asComplex]
  norm_cast
theorem stretch_box (ha : 0 < N a) :
    Marks.box n (stretch a v) ↔
      Squares.box (rotation (phase a) (embed (point v))) ≤ (n:ℝ) / √(N a:ℝ) := by
  have hp : 0 < √(N a:ℝ) := by positivity
  rw [realize_box,realize_stretch ha,le_div_iff₀ hp,Squares.box,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_nonneg hp.le,← mul_max_of_nonneg _ _ hp.le,mul_comm]
  rfl
theorem phase_iff {z : Circle} :
    z ∈ frames f ↔ ∃ a, N a = f ∧ phase a = z := by
  rw [frames,mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨num w,shell_iff.mp hw,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨xy a,shell_iff.mpr ha,rfl⟩
theorem rotated_box (hf : 0 < f) (hs : (frames f).Nonempty) (hb : 0 < N b) :
    gauge (turn (frames f) (phase b)) (point v) ≤ (n:ℝ) / √((f:ℝ)*N b) ↔
      ∃ a, N a = f ∧ Marks.box n (stretch (a*b) v) := by
  have h (a : GI) (ha : N a = f) :
      Marks.box n (stretch (a*b) v) ↔
        Squares.box (rotation (phase a * phase b) (embed (point v))) ≤
          (n:ℝ) / √((f:ℝ)*N b) := by
    have ha' : 0 < N a := by rw [ha]; exact hf
    rw [stretch_box (by rw [N_mul];exact mul_pos ha' hb),phase_mul ha' hb,
      N_mul,ha,Nat.cast_mul]
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := attained (turn_nonempty hs (phase b)) (point v)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,rfl⟩ := phase_iff.mp hu
    exact ⟨a,ha,(h a ha).mpr (he ▸ hx)⟩
  · rintro ⟨a,ha,hx⟩
    have hu := phase_iff.mpr (show ∃ c, N c = f ∧ phase c = phase a from ⟨a,ha,rfl⟩)
    exact (gauge_le (mem_image_of_mem (fun u => u*phase b) hu) _).trans ((h a ha).mp hx)
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Primitive Real Weight Squares
open scoped Classical
variable {a b : GI} {d n f : ℕ} {r : Frame}
noncomputable def window (n f : ℕ) := lifted n f 1 (phase 1) (2*n/f)
noncomputable def marked (n : ℕ) := embedded (2*n) (square n)
theorem normal_ne (hd : 0 < d) (hr : Normal d r.1 r.2) : r.1 ≠ 0 :=
  left_ne (by rw [hr.1]; omega : det r.1 r.2 ≠ 0)
theorem mem_marked (hn : 0 < n) :
    r ∈ marked n ↔ Marks.box n r.1 ∧ Normal (2*n) r.1 r.2 := by
  have hd : 0 < 2*n := by omega
  rw [marked,mem_embedded hd,mem_square]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨normal_ne hd h.2,h.1⟩,h.2⟩⟩
theorem mem_lifted (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    r ∈ lifted n f (N b) (phase b) (2*n/f/N b) ↔
      ∃ a, N a = f ∧ scaleBy a (scaleBy b r) ∈ marked n := by
  have hd : 0 < 2*n := by omega
  have h₁ := hf.trans (split_dvd hd)
  have h₂ := quotient_pos hd h₁
  have h₃ := quotient_pos h₂ hb
  have h₄ := Nat.pos_of_dvd_of_pos h₁ hd
  have h₅ := Nat.pos_of_dvd_of_pos hb h₂
  have hs : (frames f).Nonempty := by
    simpa only [split_of_dvd hf hd] using frames_nonempty f
  have hm (a : GI) (ha : N a = f) :
      scaleBy a (scaleBy b r) ∈ marked n ↔
      Marks.box n (stretch (a*b) r.1) ∧ Normal (2*n/f/N b) r.1 r.2 := by
    rw [mem_marked hn,normal_scale hd (ha.symm ▸ h₁),ha,normal_scale h₂ hb,scale_mul]
    rfl
  rw [lifted,mem_embedded h₃,mem_nonzero (valid (turn_nonempty hs _)),
    rotated_box h₄ hs h₅]
  constructor
  · rintro ⟨⟨_,a,ha,h⟩,hr⟩
    exact ⟨a,ha,(hm a ha).mpr ⟨h,hr⟩⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨hx,hr⟩ := (hm a ha).mp h
    exact ⟨⟨normal_ne h₃ hr,a,ha,hx⟩,hr⟩
theorem window_preimage (hn : 0 < n) : PreimageFamily (2*n) (marked n) (window n) := by
  intro f hf r
  have he : N 1 = 1 := N_unit.mpr isUnit_one
  simpa only [window,he,Nat.div_one,scale_one] using
    (mem_lifted (r := r) hn hf (show N 1 ∣ 2*n/f by rw [he];exact one_dvd _))
theorem window_index (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hr : r ∈ window n f) :
    index r = ↑(2*n/f) := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  exact ((mem_embedded hd _).mp hr).2.1
theorem window_scale (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    scaleBy b r ∈ window n f ↔ r ∈ lifted n f (N b) (phase b) (2*n/f/N b) := by
  rw [mem_lifted hn hf hb,window_preimage hn f hf]
theorem window_multiples (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    (((window n f).filter (Divides b)).card:ℝ) / 4 =
      ∑ g ∈ (2*n/f/N b).divisors, markedBlock n f (N b) g (phase b) := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  rw [count_multiples (Nat.pos_of_dvd_of_pos hb hd) (fun _ => window_scale hn hf hb),
    lifted_count hf hn _ _ (quotient_pos hd hb)]
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Primitive Real Weight Squares Inversion
open scoped Classical
variable {n f : ℕ}
noncomputable def directions : Turns := fun u v => phase (twist u v)
theorem adjusted_labels (hn : 3 ≤ n) : adjusted n = (labels n).card := by
  have h := exact_label_count hn
  rw [free_correction (by omega : 0 < n)] at h
  rw [adjusted,← h,Nat.add_sub_cancel]
theorem reduced_window_count (hn : 0 < n) (hf : f ∣ splitPart (2*n)) :
    (((window n f).filter Regular).card:ℝ) / 4 =
      ∑ u ∈ (2*n/f).divisors, ∑ v ∈ (2*n/f/u).divisors,
        ∑ g ∈ (2*n/f/u/v).divisors, (term directions f u v g).count n := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  let B := fun u v : ℕ =>
    ∑ g ∈ (2*n/f/u/v).divisors, markedBlock n f (u*v) g (directions u v)
  have hb : ∀ u ∈ (2*n/f).divisors, ∀ v ∈ (2*n/f/u).divisors,
      signed u ≠ 0 → signed v ≠ 0 →
        (((window n f).filter (Divides (twist u v))).card:ℝ) / 4 = B u v := by
    intro u hu v hv h₁ h₂
    have he := twist_norm h₁ h₂
    have h : N (twist u v) ∣ 2*n/f := by
      rw [he]
      exact Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
    rw [window_multiples hn hf h,he]
    simp only [B,directions,Nat.div_div_eq_div_mul,mul_assoc]
  rw [regular_weight hd (fun _ hx => window_index hn hf hx) B hb]
  simp only [B,mul_sum,WindowTerm.count,term,Int.cast_mul,cast_muSplit,mul_assoc]
theorem marked_expansion (hn : 0 < n) : ((labels n).card:ℝ) = expanded directions n := by
  have hd : 0 < 2*n := by omega
  change (((marked n).image tag).card:ℝ) = _
  rw [weighted_reduced hd (fun _ h => ((mem_marked hn).mp h).2.1) (window_preimage hn),
    expanded,total]
  exact sum_congr rfl fun _ hf => reduced_window_count hn (Nat.dvd_of_mem_divisors hf)
theorem grid_identity : MarkedIdentity := by
  intro n hn
  exact ⟨directions,by rw [adjusted_labels hn,marked_expansion (by omega)]⟩
theorem marked_estimate : MarkedEstimate splitArea := estimate_of_identity grid_identity
end LatticeTriangles.Marks
namespace LatticeTriangles
open OMA.S_oeis_a372916
theorem records_of_directions (hg : DirectionEstimate) (hs : PreciseSieve) :
    RecordConjectures :=
  records_of_identity Marks.grid_identity hg hs
end LatticeTriangles
end

section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
def measureSide (p x y : ℕ) : ℕ :=
  if p = 1 then max x y
  else if p = 5 then max (2*x+y) (x+2*y)
  else max (3*x+2*y) (2*x+3*y)
def edgeCost (p : ℕ) (v : Vec) := measureSide p v.1.natAbs v.2.natAbs
noncomputable def polygon (p n : ℕ) := (square n).filter (fun v => edgeCost p v ≤ n)
def quarter (p n : ℕ) := (((Icc 1 n) ×ˢ (range (n+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ n
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ n))
def orientVector (i : ℕ) (z : ℕ × ℕ) : Vec :=
  if i = 0 then (z.1,z.2)
  else if i = 1 then (-(z.2:ℤ),z.1)
  else if i = 2 then (-(z.1:ℤ),-(z.2:ℤ))
  else (z.2,-(z.1:ℤ))
variable {n g p x y i j : ℕ} {v : Vec} {z w : ℕ × ℕ}
theorem side_bounds (p x y : ℕ) : x ≤ measureSide p x y ∧ y ≤ measureSide p x y := by
  unfold measureSide
  split_ifs <;> omega
theorem side_swap (p x y : ℕ) : measureSide p y x = measureSide p x y := by
  unfold measureSide
  split_ifs <;> omega
theorem side_mul (p g x y : ℕ) : measureSide p (g*x) (g*y) = g * measureSide p x y := by
  unfold measureSide
  split_ifs <;> rw [mul_max_of_nonneg _ _ (Nat.zero_le g)] <;> congr 1 <;> ring
theorem mem_polygon : v ∈ polygon p n ↔ v ≠ 0 ∧ edgeCost p v ≤ n := by
  rw [polygon,mem_filter,mem_square]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have ⟨h₁,h₂⟩ := side_bounds p v.1.natAbs v.2.natAbs
  have he := h.2
  unfold edgeCost at he
  rw [box,abs_le,abs_le]
  omega
theorem mem_quarter :
    z ∈ quarter p n ↔ 0 < z.1 ∧ Nat.Coprime z.1 z.2 ∧ measureSide p z.1 z.2 ≤ n := by
  rw [quarter,mem_filter,mem_product,mem_Icc,mem_range]
  unfold measureSide
  by_cases h : p = 1
  · simp only [h,ite_true,true_or,and_true,max_le_iff]
    omega
  · simp only [h,ite_false,false_or]
    split <;> omega
theorem oriented_cost (p i : ℕ) (z : ℕ × ℕ) :
    edgeCost p (orientVector i z) = measureSide p z.1 z.2 := by
  unfold orientVector
  split_ifs <;> simp [edgeCost,side_swap p z.1 z.2]
theorem oriented_content (i : ℕ) (z : ℕ × ℕ) :
    content (orientVector i z) = Nat.gcd z.1 z.2 := by
  unfold orientVector
  split_ifs <;> simp [content,Int.gcd,Nat.gcd_comm z.2 z.1]
theorem oriented_inj (hi : i < 4) (hj : j < 4) (hz : 0 < z.1) (hw : 0 < w.1)
    (he : orientVector i z = orientVector j w) : i = j ∧ z = w := by
  unfold orientVector at he
  rw [Prod.ext_iff] at he
  simp only [Prod.ext_iff]
  split_ifs at he <;> simp only at he <;> omega
theorem oriented_cover (hv : v ≠ 0) :
    ∃ i < 4, ∃ z : ℕ × ℕ, 0 < z.1 ∧ orientVector i z = v := by
  obtain ⟨a,b⟩ := v
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    exact hv (Prod.ext he.1 he.2)
  rcases le_or_gt 0 b with hb | hb
  · by_cases ha : 0 < a
    · exact ⟨0,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
        simp only [orientVector,ite_true,Prod.mk.injEq];omega⟩
    · by_cases h' : 0 < b
      · exact ⟨1,by decide,(b.natAbs,a.natAbs),by dsimp;omega,by
          simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
      · exact ⟨2,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
          simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
  · by_cases ha : a < 0
    · exact ⟨2,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
        simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
    · exact ⟨3,by decide,(b.natAbs,a.natAbs),by dsimp;omega,by
        simp only [orientVector, Nat.reduceEqDiff, ite_false,Prod.mk.injEq];omega⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
variable {g p n : ℕ} {v : Vec}
theorem primitive_polygon (p n : ℕ) :
    ((polygon p n).filter (fun v => content v = 1)).card = 4 * J p n := by
  have h (i : ℕ) (z : ℕ × ℕ) (hz : 0 < z.1) :
      orientVector i z ∈ (polygon p n).filter (fun v => content v = 1) ↔ z ∈ quarter p n := by
    rw [mem_filter,mem_polygon,oriented_cost,oriented_content,mem_quarter]
    exact ⟨fun e => ⟨hz,e.2,e.1.2⟩,fun e =>
      ⟨⟨primitive_ne (by rw [oriented_content];exact e.2.1),e.2.2⟩,e.2.1⟩⟩
  have he : 4 * J p n = (range 4 ×ˢ quarter p n).card := by rw [card_product,card_range];rfl
  rw [he]
  symm
  refine card_bij (fun e _ => orientVector e.1 e.2) ?_ ?_ ?_
  · intro e he
    have hz := (mem_product.mp he).2
    exact (h _ _ (mem_quarter.mp hz).1).mpr hz
  · intro e he f hf heq
    obtain ⟨hi,hz⟩ := mem_product.mp he
    obtain ⟨hj,hw⟩ := mem_product.mp hf
    have h' := oriented_inj (mem_range.mp hi) (mem_range.mp hj)
      (mem_quarter.mp hz).1 (mem_quarter.mp hw).1 heq
    exact Prod.ext h'.1 h'.2
  · intro v hv
    obtain ⟨i,hi,z,hz,rfl⟩ := oriented_cover (mem_polygon.mp (mem_filter.mp hv).1).1
    exact ⟨(i,z),mem_product.mpr ⟨mem_range.mpr hi,(h _ _ hz).mp hv⟩,rfl⟩
theorem edge_scale (p g : ℕ) (v : Vec) :
    edgeCost p (times g v) = g * edgeCost p v := by
  simp only [edgeCost,times,Int.natAbs_mul,Int.natAbs_natCast,side_mul]
theorem polygon_times (hg : 0 < g) :
    times g v ∈ polygon p n ↔ v ∈ polygon p (n/g) := by
  rw [mem_polygon,mem_polygon,edge_scale,Nat.le_div_iff_mul_le hg,mul_comm]
  simp [times,Prod.ext_iff,hg.ne']
theorem content_polygon (p n : ℕ) (hg : 0 < g) :
    ((polygon p n).filter (fun v => content v = g)).card = 4 * J p (n/g) := by
  rw [← primitive_polygon]
  symm
  refine card_bij (fun v _ => times g v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(polygon_times hg).mpr hv,by rw [content_times,he,mul_one]⟩
  · exact fun _ _ _ _ e => times_inj (by positivity : (g:ℤ) ≠ 0) e
  · intro v hv
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hv
    refine ⟨part v,mem_filter.mpr ⟨(polygon_times hg).mp ?_,?_⟩,content_part v⟩
    · rwa [content_part]
    · exact part_primitive (mem_polygon.mp hmem).1
noncomputable def directed (p n : ℕ) := embedded (2*n/p) (polygon p n)
theorem directed_card (hn : 0 < n) (hp : p ∣ 2*n) : (directed p n).card = 4 * C p n := by
  have hd := quotient_pos (by omega : 0 < 2*n) hp
  rw [directed,embedded_by_content (fun _ hv => (mem_polygon.mp hv).1) hd,C,mul_sum]
  refine sum_congr rfl ?_
  intro g hg
  rw [content_polygon p n (Nat.pos_of_mem_divisors hg)]
  ring
theorem marked_card (hn : 0 < n) : (marked n).card = 4 * C 1 n := by
  have h : polygon 1 n = square n := by
    ext v
    simp only [polygon,mem_filter,and_iff_left_iff_imp]
    intro hv
    have h := (mem_square.mp hv).2
    rw [box,abs_le,abs_le] at h
    simp only [edgeCost,measureSide,ite_true,max_le_iff]
    omega
  simpa only [directed,Nat.div_one,h,marked] using directed_card hn (one_dvd (2*n))
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Sieve
open Finset Marks
def width (p : ℕ) := if p = 1 then 1 else if p = 5 then 2 else 3
def stride (p : ℕ) := if p = 1 then 1 else if p = 5 then 3 else 5
def periodSize (p : ℕ) := width p * stride p
def region (p n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (range (n+1))).filter fun z => measureSide p z.1 z.2 ≤ n
def total (p n : ℕ) := (region p n).card
variable {p n x y : ℕ} {z : ℕ × ℕ}
theorem mem_region : z ∈ region p n ↔ 0 < z.1 ∧ measureSide p z.1 z.2 ≤ n := by
  rw [region,mem_filter,mem_product,mem_Icc,mem_range]
  obtain ⟨h₁,h₂⟩ := side_bounds p z.1 z.2
  omega
theorem step (p x y : ℕ) :
    measureSide p (x+1) (y+1) = measureSide p x y + stride p := by
  unfold measureSide stride
  split_ifs <;> omega
theorem edge (p x : ℕ) : measureSide p x 0 = width p * x := by
  unfold measureSide width
  split_ifs <;> omega
theorem side_column (p x : ℕ) : measureSide p 1 (x+1) = width p*x + stride p := by
  rw [show 1 = 0 + 1 from rfl,step,side_swap,edge]
theorem width_pos (p : ℕ) : 0 < width p := by
  unfold width
  split_ifs <;> decide
theorem axis_count (p n : ℕ) :
    ((region p n).filter (fun z => z.2 = 0)).card = n / width p := by
  have he : ((region p n).filter (fun z => z.2 = 0)) =
      (Icc 1 (n/width p)).image (fun i => (i,0)) := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_region,mem_image]
    simp only [mem_Icc,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,rfl⟩
      rw [edge,mul_comm] at hy
      exact ⟨x,⟨hx,(Nat.le_div_iff_mul_le (width_pos p)).mpr hy⟩,rfl,rfl⟩
    · rintro ⟨i,⟨hi,h⟩,rfl,rfl⟩
      exact ⟨⟨hi,by rw [edge,mul_comm];exact (Nat.le_div_iff_mul_le (width_pos p)).mp h⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),Nat.card_Icc,Nat.add_sub_cancel]
theorem column_count (p n : ℕ) :
    (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 = 1).card =
      n / width p + 1 := by
  have he : (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 = 1) =
      (range (n/width p + 1)).image (fun i => (1,i+1)) := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_filter,mem_region,mem_image]
    simp only [mem_range,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_,h⟩,hy⟩,rfl⟩
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
      rw [side_column,Nat.add_le_add_iff_right,mul_comm,← Nat.le_div_iff_mul_le (width_pos p)] at h
      exact ⟨y,Nat.lt_succ_of_le h,rfl,rfl⟩
    · rintro ⟨i,hi,rfl,rfl⟩
      exact ⟨⟨⟨by decide,by rw [side_column,Nat.add_le_add_iff_right,mul_comm,
        ← Nat.le_div_iff_mul_le (width_pos p)];exact Nat.le_of_lt_succ hi⟩,by omega⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.succ.inj (Prod.mk.inj h).2),card_range]
theorem inner_count (p n : ℕ) :
    (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 ≠ 1).card =
      (region p n).card := by
  symm
  refine card_bij (fun z _ => (z.1+1,z.2+1)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_region.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_region.mpr
      ⟨by dsimp;omega,by dsimp;rw [step];omega⟩,by dsimp;omega⟩,by dsimp;omega⟩
  · intro z _ w _ he
    exact Prod.ext (Nat.succ.inj (Prod.mk.inj he).1) (Nat.succ.inj (Prod.mk.inj he).2)
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_region] at h
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.1.1.ne'
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.2
    rw [step] at h
    exact ⟨(x,y),mem_region.mpr ⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
theorem total_step (p n : ℕ) :
    total p (n+stride p) = total p n + (n+stride p) / width p + n / width p + 1 := by
  have h := card_filter_add_card_filter_not (s := region p (n+stride p)) (fun z => z.2 = 0)
  have h' := card_filter_add_card_filter_not
    (s := (region p (n+stride p)).filter fun z => z.2 ≠ 0) (fun z => z.1 = 1)
  rw [axis_count] at h
  rw [column_count,inner_count] at h'
  unfold total
  rw [← h,← h']
  ac_rfl
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
def Supported (p : ℕ) : Prop := p = 1 ∨ p = 5 ∨ p = 13
def bonus (p r : ℕ) :=
  if p = 13 ∧ (r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 11) then 3 else 0
def debit (p r : ℕ) :=
  if p = 1 then 0 else if p = 5 then (if r = 1 ∨ r = 4 then 2 else 0)
  else if r = 1 ∨ r = 13 then 2 else if r = 2 ∨ r = 12 then 6
  else if r = 4 ∨ r = 10 then 5 else if r = 7 then 11 else 0
def allowance (p : ℕ) := if p = 1 then 0 else if p = 5 then 2 else 12
def exactTotal (p n : ℕ) :=
  let q := periodSize p
  (n*n+n+bonus p (n%q)-debit p (n%q))/q
variable {p n : ℕ}
theorem periods (hp : Supported p) :
    0 < periodSize p ∧ periodSize p ≤ 15 ∧ allowance p ≤ 12 := by
  rcases hp with rfl|rfl|rfl <;> decide
theorem residue_bound (hp : Supported p) (r : ℕ) :
    bonus p r ≤ allowance p ∧ debit p r ≤ allowance p := by
  rcases hp with rfl|rfl|rfl <;> norm_num [bonus,debit,allowance] <;> split_ifs <;> decide
theorem total_period (hp : Supported p) (n : ℕ) :
    total p (n+periodSize p) = total p n + 2*n + periodSize p + 1 := by
  rcases hp with rfl|rfl|rfl
  · have h := total_step 1 n
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega
  · have h := total_step 5 n
    have h' := total_step 5 (n+3)
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega
  · have h := total_step 13 n
    have h' := total_step 13 (n+5)
    have h'' := total_step 13 (n+10)
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega
theorem first (hp : Supported p) (hn : n < periodSize p) :
    periodSize p * total p n + debit p n = n*n+n+bonus p n := by
  rcases hp with rfl|rfl|rfl
  · have : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show n < 1 from hn))
    subst n
    decide +kernel
  · change n < 6 at hn
    interval_cases n <;> decide +kernel
  · change n < 15 at hn
    interval_cases n <;> decide +kernel
theorem total_scaled (hp : Supported p) (n : ℕ) :
    periodSize p * total p n + debit p (n % periodSize p) =
      n*n+n+bonus p (n % periodSize p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < periodSize p
    · rw [Nat.mod_eq_of_lt h]
      exact first hp h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    have hk := ih k (Nat.lt_add_of_pos_right (periods hp).1)
    rw [total_period hp,Nat.add_mod_right]
    calc
      _ = periodSize p * total p k + debit p (k % periodSize p) +
          periodSize p * (2*k+periodSize p+1) := by ring
      _ = _ := by rw [hk];ring
theorem exact_value (hp : Supported p) (n : ℕ) : exactTotal p n = total p n := by
  simp only [exactTotal,← total_scaled hp n,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (periods hp).1]
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset Marks OMA.R_oeis_a372916_R1_H2_R1
def slot (t n : ℕ) := (t >>> (24*n)) % 16777216
def grouped (t n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, i =>
    if i ≤ n then
      let q := n/i
      let j := n/q
      (j+1-i) * slot t q + grouped t n fuel (j+1)
    else 0
def checkSlot (p t n : ℕ) : Bool :=
  decide (exactTotal p n = slot t n + grouped t n n 2 ∧
    (p = 1 → 1000*slot t n ≤ 630*n*n+1500*n))
def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => f i && scan f k (i+1)
def tableCheck (p t : ℕ) := scan (fun i => scan (checkSlot p t) 32 (32*i)) 32 0 &&
    checkSlot p t 1024
set_option maxHeartbeats 5000000 in
section
def bits1 : ℕ := 0x9bbe809b7e809b33809afd809a7e009a5e0099dec0999f40994b40990c4098b8409891409812c097dbc09787c09755c096d7c096b3c0963ec096000095be00957f80950b8094e20094880094560094050093c6c0934a4093214092be409289c092374091fb40917f8091618090ee0090b800907300903b008fd9008fb1008f36408ef9008ea8008e7e008e10008de7808d6d808d31808cf5808cb8c08c51408c28c08baf808b7f808b37808b00808a87c08a66c08a06c089cac0897b4089454088d10088b100884b00880f4087c940878dc0872ec08707c08690c08660c08611c085e4c08578c08551c084db8084a70084710084370083c90083a200832c8082fe8082b080827f00820a0081e600819600815bc0810e4080d4408075c08057c07fe3c07fabc07f5f407f25807ecb807ead807e44807e0b007dbe807d92807d1fc07cfbc07c9a407c61407c25407bec407b85c07b61c07af0007acc007a81007a488079d74079b1c07957c0791fc078e0c078aec07846c07828c077bfc07787c07745c07715c076bcc07697c076304075f8c075b540758940752ac07506c07498007460c07426c073f6c073888073690072fb0072d300728a0072534071e5c071c1c07176c071454070fd4070c7407064407048406fe6c06fb9c06f75c06f3fc06ee9c06ec5c06e5a006e24406de8406dbe406d53006d35006cca006c95006c5f006c32006bc7806ba4806b41806b19806ad3006a9f006a4c806a2a0069dc0069a780696180692d0068c78068af806846c068128067cf0067a200674f00672c8066d88066a880666380663a8065d30065b200654ac0651f4064ed4064ba4064538064318063cb0063a300636d00633a0062db8062bb80626a80623d8061fa0061d000616ac0614fc060eac060b8c06075c06048c06006c05fe5c05f8bc05f59c05f17c05eefc05e93c05e78c05e15405de3c05dafc05d7e405d24405d06405cb2405c8b405c49c05c18c05bb6805b96005b48005b1e005adf005ab3005a5b805a438059e98059b90059830059530059080058e88058880058580058180057fa00579a00577a0057230056f34056c3405693c05642c056234055c44055a040556940553a0054db8054c080547580544b80540d0053df005381405368405318c052f0c052b3405284c0523ac0521cc051c000519900516300513f0050e2c050c4c0507240504640501c404fee804f93004f75004f21004efd004ec0404e9c404e41804e26004de0004db3004d77004d4c404cffc04ce7c04c8e004c61404c25c04bf9404bbd404ba5404b52c04b26c04aec404ac9404a70c04a53c04a08c049dcc049aec04986c04935c0491ac048c34048a540486b40483fc047efc047d3c0478ec0476380473680470b8046b540469f4046514046274045ee4045c980458580456a8045154044efc044b740449740444f4044334043dec043b7c0438ac04360c0430cc042f4c042a9c04288c04251404227c041dac041bfc04189c04160c04130c041078040b50040a100404ec0402c403ff6403fce403f8d403f72403f20c03ef8403ecb403ead403e64c03e49c03df9003dd5003dab003d8a003d39c03d1f403ccf403caf403c7ac03c57c03c18c03bfec03bbfc03b98403b63c03b3cc03aee003adc003a94003a6d003a40003a190039da8039c2803980803959c0392840390a4038bd0038a38038568038388038108037ea40379dc03785c03740c03722c036f8c036d4c036890036700036390036138035e20035c2803577803563803518c034f7c034c64034a140347140345ac03410c033ecc033bbc0339ec0335b4033464032fd0032d88032b480329080324f8032378031fa0031de0031ae00318c00314400312c0030f50030d70030a7803089803042403030402fe9402fc6402f9dc02f7a802f42802f2b802ee5402ec2402e9a402e82402e43402e2cc02de7402dc4c02da0c02d7e402d43c02d2dc02ceec02cd5c02ca8c02c86c02c42802c30802bfa802bda802bad802b8bc02b48402b36402b01c02ae0402ab3c02a92c02a5dc02a47c02a0bc029f0c029c54029ab40296c00295800291c0028fb4028dd4028bcc0287b80286680282580280d8027e28027c780278e0027790027460027260026fd8026dd8026a78026978026580026388026118025f60025c40025b200257340255400252a8025118024d34024bec0248a40246c40244e4024334023fb4023e74023aa00239500236c80234e802311c022fd8022cd8022b200229100227300223d00222d0021f14021d38021ac80219480216780215400211f8021028020db8020c4802093002081002046c02029c0200bc01fefc01fb6001fa7001f6d801f57801f33801f17001ede001ecc001ea8001e8bc01e66401e4a401e18401e09401dd1401db9401d94401d78801d4c801d3a801d03401ceb401ccbc01cb7c01c81001c6f001c3d801c22801c06801bf0001bba001ba8001b72401b5d401b3f401b24c01af7c01ae6401abe401aa4401a81c01a67801a33001a270019f2c019dc4019b9c019a1c01978c0196840193cc019234019014018ed4018ba4018aa40187d40186840184d4018344018074017f6c017c4c017b0c01795c0177d00174b80173c8017158016fd0016dc8016c780169b80168f80165f00164700162780160f8015f18015e18015b1c0159a00157a80156880153940152bc01501c014eac014d1c014bdc0148f4014804014594014474014294014134013e58013d68013b28013a080138500136e801343c01337c0130b0012f4c012dcc012c6c012a3c0129540126940125540123a40122b4011ffc011f1c011c68011b100119b001186001161401153c0112e40111e4011024010eec010c4c010b8c01097c0108300106800105380102a401020400ffdc00fe9c00fcec00fba800f9c800f8f000f6b000f5a800f40000f30000f0d000f00000ed8800ec5000eb3000e9f800e78800e6c800e45c00e36c00e1d400e0e400de8000ddc000dbe000dac000d93000d80400d60c00d56c00d35c00d23400d0cc00cfac00cddc00cd3400caec00c9cc00c84c00c76c00c54c00c48c00c2ac00c1bc00c09c00bf8400bd5000bc9800ba6800b9a800b84000b72c00b50400b45400b2c400b1b400b09400af9400ad7800ace800aad000a9c800a86800a79000a5f000a55000a34400a24000a0f000a030009e80009dd8009bd8009ad80099d80098dc0097240096940094a00093d80092900091a0008ff0008f50008e00008d10008bcc008af00089100088900086b40085f40084bc0083d40082640081d4008004007f24007e34007d84007bbc007b2c0079680078880077980076d800751c00748c00730c00726c00714c007074006f0c006e7c006d2c006c58006b40006a700068cc00686c00670400664400653c0064700063300062b0006160006098005f90005ef0005d64005cec005b64005abc0059fc00593c0057bc00573c0055c00055300054580053a00052600051e80050c8005018004f28004e98004d30004cd0004b6c004abc0049d40049340048440047d400467c0045d40044fc00447c0043440042e40041980040f4004054003fb4003e70003e04003cfc003c7c003bac003b100039d80039780038880038100037500036c000359400354400341c00338c0032e4003254003174003114003024002f98002ee0002e80002d6c002d14002c04002b84002af4002a700029980029480028440027e400273c0026bc0025c00025780024b00024380023980023200022440022040021440020d0002040001fd0001f20001ed8001df8001d98001d08001cb8001be0001b98001ac4001a5c0019fc00199c0018d00018900017c80017780017000016ac0015ec0015ac00151c0014c00014480013f00013600013300012800012300011c000116c0010ec0010bc001018000fc8000f5c000f1c000e80000e50000dd8000d90000d40000cf8000c68000c38000bac000b7c000b24000ae4000a60000a380009d800099800095000091400089c00087c0008080007d00007880007580007080006e400067c00064c00060c0005e40005900005700005140004e80004b800049000043c0004240003d40003b40003840003600003180003000002d00002b000028800026800022c00021c0001e40001cc0001a800019000016800015800012c0001180001000000f00000cc0000c00000a000009000008000007400005c00005400004000003800002c00002400001800001400000c000008000004000002000000
def bits5 : ℕ := 0x19f4e019ea4019ddc019d4c019bf8019ba0019a4c0199a40198c401981c01973c0196d40195820194f201941201938a01923a0191da0190a2018ffc018f4c018ea4018d70018d00018c10018b8c018ab4018a0e0188c201885601874e0186c20185e60185460183fc0183ac0182780181e8018130018098017f94017f28017de0017d3e017c66017bf6017ad2017a660179200178800177e001773e01762a0175be01747a0173fa01733a0172a601716401710c01700c016f6c016e98016e08016cd2016c7e016b6e016ad0016a140169740168780168100166d20166520165800165080163e80163800162440161b801612801608c015f68015f00015dc6015d4e015c7e015bfa015ac2015a6201598a0158f001582201578601568a01563a0155040154700153a401530a01521a0151ca0150b201501a014f4e014ed6014da4014d44014c40014ba8014b08014a700149600149000147d00147700146a80146100144e201447e01438e0142fa0142520141ca0140b6014066013f4e013eba013e0a013d8a013c9e013c3a013b26013a920139de01396601386a01380a0136e20136500135b401353401340e0133ba01329401322c01316a0130d8012fb4012f54012e8c012e08012d48012cb8012bb0012b68012a640129ec0129360128a60127c20127620126420125b40125140124a401238601233601221801218c0120fc012084011f68011f0c011e04011d9c011ce0011c54011b78011b1c011a4c0119c001190601187a01176c01172c01161401158a0114d601145e0113820113260112460111c601110e01109e010f8a010f32010e1e010daa010d26010c9e010b8c010b30010a1e0109b601092601089e0107a201074e0106760105fe01054a0104da0103cc0103840102760101f20101400100c801001800ffc000fed000fe4c00fd9c00fd3000fc3c00fbf400faea00fa6600f9da00f95600f86600f81600f73600f6ce00f62000f59c00f49600f43e00f36e00f2fe00f25600f1de00f0f600f0b600efc600ef4600eeb600ee3600ed6e00ed1a00ec1800eb9800eaee00ea9e00e99e00e94800e86000e7e200e76200e6e200e60a00e5b600e4b800e45800e3c400e34600e24a00e20200e13a00e0ca00e02400dfa800deae00de6a00dd9600dd2e00dc8a00dc0e00db4a00dafa00da0200d99a00d90a00d8aa00d7b400d76400d68800d61400d5a400d52a00d43600d3e600d30600d2a600d20400d1a400d0b200d06a00cfae00cf3600ce9600ce2400cd5800cd1800cc2800cbb200cb1400ca9c00c9fc00c9bc00c8e000c86c00c7d000c77000c68400c63800c57000c4fc00c48000c41400c33c00c2f400c20a00c1ba00c12000c0ac00bfd800bf8c00bed400be6200bdea00bd7600bc9000bc5800bb8800bb1800ba8000ba1e00b96a00b92200b83e00b7da00b74400b6ec00b62c00b5e000b4fe00b49600b41e00b3ae00b2ce00b28e00b1c600b16e00b0da00b06a00af9e00af5600aec600ae5a00adda00ad6c00ac9000ac5800ab7c00ab2000aa9000aa2400a97800a93000a85600a7ea00a77200a72200a66200a61a00a54200a4e200a47200a41a00a34400a2fc00a22600a1d200a14600a0e600a03e009ffa009f52009eea009e5e009df6009d24009cf4009c34009bcc009b54009aec009a46009a060099560098f000986c00981c00974e00970a00963c0095ec00958000951a00944e00940e00935600930600929600923600916c009128009094009030008fac008f58008e90008e5c008d94008d3c008cb8008c54008bd4008b98008ad2008a720089f00089a00088ec0088b40087f00087900087300086d00086240085e40085400084f800847800841c00835c00831c0082880082380081ba00816a0080ac00807c007fbe007f62007ef6007e98007e04007dc8007d0c007cb0007c44007c04007b5c007b20007a66007a0a0079aa00794e0078b20078760077ce00778e0077160076ba0076040075d40075440074f000747800741e00736a00733a0072ae0072560071e00071880070fc0070c0007020006fd8006f64006f1c006e74006e40006da0006d4a006cfa006ca2006bf4006bbc006b0e006ace006a5c006a1400697c0069440068bc0068680067fc0067a60067160066ee0066440065f000658800653c0064b80064880063e000638e0063200062dc0062360061fe0061720061220060d200608a005ff6005fc2005f1e005ee6005e7a005e2a005d88005d52005cd2005c8a005c32005be2005b52005b26005a86005a380059d00059900059180058e400585800580c0057a40057640056e00056b00056140055c800557800552c00549200546a0053d00053980053380052ec0052540052240051c400517a0051160050ca00504600501e004f88004f48004ee6004e9c004e28004df8004d64004d24004cd0004c98004c06004bd6004b52004b0a004abe004a820049f20049c20049320048fa0048aa0048620047ea0047ba00474e00470a0046ae0046680045dc0045bc0045300044f40044980044580043ec0043c000434c0043080042ae0042760041ee0041c200414a0041120040ca00408600400e003fe2003f5c003f28003ee0003e9e003e1a003df2003d8a003d4a003cf4003cbc003c48003c28003ba6003b66003b12003ad2003a82003a580039d800399a0039460039160038980038740038040037c800378600374e0036d20036aa0036420036120035c200358600350c0034e400348400345400340a0033ce00335c00333c0032c400328a00324a00320e0031b200318a0031140030e0003098003070002ffc002fd8002f64002f2c002ef0002eb8002e56002e32002dce002da6002d5c002d28002cb8002c98002c40002c0a002bc2002b8a002b1c002b04002aa8002a74002a2c0029f60029a60029820029220028f60028b000288400282800280400279a00276600273600270200269a00267a0026120025ea0025a600257e0025180024f80024a80024780024360024040023b000239400233c00230c0022d00022a00022540022380021d60021a600216600213e0020e40020c400207400204c00201c001fec001f8e001f6e001f10001ef0001eb4001e86001e2a001e0e001dca001d9e001d6e001d42001ce8001cd0001c76001c4a001c10001bec001ba8001b8c001b34001b0a001ad2001ab2001a6a001a4e0019f80019ce0019a20019780019300019180018c40018a400186e0018460017fe0017e20017aa00178200174c0017260016d60016c200167200165200161e0015f60015ba0015a20015540015300015080014e800149c0014840014380014140013ec0013cc00138200136a00132a0013120012e20012be00128200126a0012320012100011e20011be00117800116800112c00110c0010e00010be00108a00107600103e00101e000ff2000fd6000f94000f80000f3e000f22000f02000ee2000ea2000e8c000e4c000e34000e10000df0000dbc000da8000d78000d5c000d34000d1c000ce0000cd0000c94000c78000c52000c36000c0e000bfa000bc0000ba4000b80000b68000b34000b24000aec000ad2000ab6000a9a000a64000a52000a26000a120009f00009d60009a200099200096a00095600093600091e0008ec0008e00008ae00089600087a00086200083e00082e0008060007f00007d20007c200079400078400075600074200072a0007140006f00006e40006b80006a800068c00067600064c00064000061e00060a0005f00005dc0005b80005ac00058c00057a00056200054e0005320005260005000004f00004d80004c80004a40004980004740004640004540004440004220004160003f40003e80003d40003c60003a600039c00038400037600036200035200033a0003320003140003080002f60002e80002d40002cc0002b00002a400029200028600026c00026400025000024400023600022a00021200020a0001f20001ea0001dc0001d00001ba0001b20001a200019800018c00018200016e00016a00015600014e00014200013a00012e00012800011600010e0001040000fc0000ee0000e80000d80000d20000ca0000c20000b40000b00000a200009e00009600009000008400008000007800007400006e00006800005e00005a00005000004c00004600004200003c00003a00003200003000002c00002800002200002000001a00001800001600001400001000000e00000a00000a000008000006000004000004000002000002000001000000000000
def bits13 : ℕ := 0xa62000a5dc00a58c00a55400a4cc00a4a800a42000a3dc00a38200a34000a2e800a2c000a23800a20000a1a600a16e00a0e800a0c000a04400a002009fbc009f78009efc009ed0009e70009e3c009de6009da2009d1e009cf2009c88009c50009bf8009bb8009b34009b14009a9a009a5e009a160099da0099720099460098c200988200982a0097fc00978800975c0096da00969a00965a0096180095a800957e0094fc0094ca00947e0094420093c200939e0093380092f80092a200926a0091ee0091cc00915e00911e0090d200909200902e009006008f86008f52008efe008ece008e5c008e30008db2008d7a008d40008d00008c8c008c64008be6008bb8008b66008b32008ab6008a8e008a360089f80089a60089680089040088e400886800882c0087da00879c00873c00871c0086ac00867000861e0085ec00857200854a0084e20084a60084660084280083bc00839800831e0082f60082a60082680081f00081c800816800812e0080ea0080b2008044008024007fb4007f78007f30007efe007ea0007e78007e08007dce007d86007d56007cf0007cc8007c52007c18007bd8007ba4007b2e007b0e007a98007a70007a240079e800797400794c0078fc0078c800787a0078420077d80077bc0077540077240076dc0076a20076480076220075ae0075760075360075080074960074760074040073ce0073960073660072f40072d000726600723e0071f40071ba00716200713e0070ea0070b2007068007030006fc4006fac006f3c006f04006ebc006e8c006e34006e10006db6006d84006d3a006d0c006c9e006c7a006c0c006be0006bac006b76006b08006ae4006a76006a4e006a160069de00697a00695a0069040068d400688c0068600067f40067d600676a0067360066f00066c000667a0066560065f60065c200657a00654e0064ec0064cc00646200642e0063f40063be00635e00633e0062e40062bc0062780062420061da0061b60061620061340060f00060c000606400604c005fec005fb8005f80005f4e005efe005ede005e76005e44005e00005de0005d7a005d56005cfa005cc8005c96005c62005c0a005bea005b84005b5c005b20005aec005a88005a6c005a1c0059f00059ae00597c0059180058fc0058a600587e00583c00580a0057bc00579c0057380057100056d40056ae00564c00562c0055d40055a60055780055460054e40054c400546a0054440054040053dc00537c0053600053140052e40052a400527800522600520c0051ac00517c00513e00510e0050ce0050b200505a00502e004fee004fc6004f68004f48004ef8004eca004e98004e6c004e14004df8004d9a004d7a004d3e004d0e004cba004c9a004c50004c22004bf2004bc4004b68004b54004b02004ad4004a98004a72004a2a004a0e0049b200498a00494e0049280048da0048ba0048600048360048060047d800477e0047660047160046f40046ba00468c00463c0046200045e80045be00458a00455e0045060044ee00449600447200443800440c0043c80043ac00435400432a0042fa0042da00428e00427000421a0041f60041c80041a400414e0041320040dc0040bc00408400405c00401a003ffe003fba003f90003f58003f30003edc003ec8003e7a003e50003e20003df6003db4003d9c003d54003d2c003cf6003cd6003c84003c68003c16003bf6003bca003ba0003b4e003b36003aec003acc003aa0003a78003a28003a0c0039d00039a80039720039520039020038ee00389e00387a00384600381e0037ec0037d400378400375e00372a00370a0036c20036aa00365c0036360036100035ea0035a600358e00354c0035300034fe0034d800348c0034720034360034160033e40033c40033780033640033180032f40032ca0032a400326a0032520032060031e20031b600319c00315a0031420030f80030d40030ae003088003048003030002fec002fd4002fa4002f7e002f36002f22002ee8002ec6002e96002e72002e2a002e18002de0002dbc002d8e002d6c002d34002d1c002cdc002cc0002c90002c72002c30002c1c002bdc002bba002b9a002b76002b30002b1c002ad6002abc002a90002a74002a38002a200029ea0029c800299c00297a0029400029300028ec0028ca0028a000288000284c0028380027f40027d40027a800278c00274a0027320026fa0026da0026ba00269e00266200264e00260c0025f60025cc0025ac00256c0025560025220025060024e20024c20024880024760024360024160023ec0023d40023a400239000235800233c0023120022f80022c20022ae0022700022520022320022120021d40021c400218600217000214a00212a0020ee0020da0020b400209600206e00205000201c00200c001fd0001fb6001f90001f72001f44001f30001ef4001edc001eba001ea2001e68001e54001e20001e04001de4001dcc001d92001d80001d46001d30001d10001cf2001cc2001cae001c82001c68001c42001c26001bee001be2001baa001b92001b6e001b54001b2a001b1a001aea001ad0001aac001a94001a5e001a4a001a1a001a060019ea0019ce00199e00198e00195800194400192800190c0018d80018c800189e00188400186200184c00181e0018120017de0017c40017a200178800176800175800172400170c0016ea0016d60016a40016940016680016520016380016200015ee0015de0015b40015a20015820015680015380015280015020014ee0014d00014b800148a00147c00144c00143400141c0014040013e00013d00013a000138c00136e00135e0013300013200012f20012dc0012c20012ac0012840012780012500012420012260012100011e40011d80011b400119e00118000116a00113e0011360011100010fc0010e00010ca0010aa00109c001074001064001048001036001012001002000fd8000fc4000fb2000f9c000f72000f66000f3c000f2c000f12000f02000eda000ece000eae000e9a000e80000e6c000e4a000e3e000e1c000e08000df0000dde000dc0000db4000d8c000d7a000d60000d50000d2c000d1e000cfe000cee000cda000cc6000ca0000c94000c6e000c60000c48000c34000c10000c04000be8000bd6000bc2000bb0000b8c000b82000b5e000b4c000b36000b2a000b10000b04000ae0000ad0000ab8000aaa000a8c000a80000a5e000a4e000a3c000a2a000a0e000a060009e40009d80009c40009b400099800098c00097600096600095000094000092000091a0008fa0008ee0008da0008ca0008b20008aa00088a00087e00086e00086000084200083600081800080a0007fa0007ec0007ce0007c60007ac0007a400079200078200076a00076000074a00073c00072a00071c0007000006f80006e00006d20006c00006b200069e00069600067e00067200066000065400063a00063200061800060e0006000005f20005d80005d00005b60005ae0005a000059200057e00057600056200055800054800054000052800052200050a0004fe0004f00004e40004d40004cc0004b40004aa00049a00049000047c00047400045e00045400044800043c00042600042000040e0004060003fa0003ee0003da0003d20003c20003ba0003ac0003a400039000038c00037800036e00036400035a00034c00034600033600032e00032200031c00030a0003020002f00002ea0002e00002d60002c60002c20002b00002aa0002a000029600028600028200027400026c00026200025a00024c00024600023800023000022600021e0002140002100002000001fa0001f00001e80001da0001d40001c60001c00001ba0001b40001a60001a200019400019000018800018200017600017200016800016200015a00015400014a00014800013c00013800013200012c0001240001200001140001100001080001020000f80000f40000ec0000e80000e20000dc0000d20000d00000c60000c40000c00000ba0000b20000ae0000a80000a400009e00009a00009200009000008800008400008000007e00007a00007800007000006e00006a00006600006000005c00005600005400005000004c00004600004600004000004000003e00003a00003600003400003000002e00002c00002a00002600002400002000001e00001c00001a00001800001800001400001400001200001000000e00000c00000a00000a00000a000008000006000006000004000004000004000002000002000002000001000001000000000000000000
theorem check1 : tableCheck 1 bits1 = true := by decide +kernel
theorem check5 : tableCheck 5 bits5 = true := by decide +kernel
theorem check13 : tableCheck 13 bits13 = true := by decide +kernel
end
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset Marks ArithmeticFunction OMA.R_oeis_a372916_R1_H2_R1
open scoped ArithmeticFunction.Moebius
variable {p n k : ℕ} {z w : ℕ × ℕ}
def dilate (k : ℕ) (z : ℕ × ℕ) := (k*z.1,k*z.2)
def common (z : ℕ × ℕ) := z.1.gcd z.2
theorem dilation (hk : 0 < k) :
    dilate k z ∈ region p n ↔ z ∈ region p (n/k) := by
  rw [mem_region,mem_region,dilate]
  simp only [side_mul,Nat.mul_pos_iff_of_pos_left hk,Nat.le_div_iff_mul_le hk,mul_comm k
    (measureSide p z.1 z.2)]
theorem gcd_dilate (k : ℕ) (z : ℕ × ℕ) : common (dilate k z) = k*common z :=
  Nat.gcd_mul_left _ _ _
theorem dilate_inj (hk : 0 < k) : Function.Injective (dilate k) := by
  intro v w h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk (Prod.mk.inj h).1)
    (Nat.eq_of_mul_eq_mul_left hk (Prod.mk.inj h).2)
theorem unscale (_hk : 0 < k) (h : k ∣ common z) :
    dilate k (z.1/k,z.2/k) = z :=
  Prod.ext (Nat.mul_div_cancel' (h.trans (Nat.gcd_dvd_left _ _)))
    (Nat.mul_div_cancel' (h.trans (Nat.gcd_dvd_right _ _)))
theorem common_range (h : z ∈ region p n) : common z ∈ Icc 1 n := by
  obtain ⟨hx,hy⟩ := mem_region.mp h
  exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hx,(Nat.le_of_dvd hx
    (Nat.gcd_dvd_left _ _)).trans ((side_bounds p _ _).1.trans hy)⟩
theorem common_count (hk : 0 < k) (p n : ℕ) :
    ((region p n).filter (fun z => common z = k)).card = J p (n/k) := by
  change _ = (quarter p (n/k)).card
  symm
  refine card_bij (fun z _ => dilate k z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hc,hy⟩ := mem_quarter.mp hz
    have h : common z = 1 := hc
    exact mem_filter.mpr ⟨(dilation hk).mpr (mem_region.mpr ⟨hx,hy⟩),
      by rw [gcd_dilate,h,mul_one]⟩
  · exact fun _ _ _ _ e => dilate_inj hk e
  · intro z hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    have he := unscale hk (dvd_of_eq hc.symm)
    have hw := mem_region.mp ((dilation hk).mp (he.symm ▸ h : dilate k (z.1/k,z.2/k) ∈ region p n))
    refine ⟨_,mem_quarter.mpr ⟨hw.1,?_,hw.2⟩,he⟩
    apply Nat.eq_of_mul_eq_mul_left hk
    change k*common _ = _
    rw [← gcd_dilate,he,hc,mul_one]
theorem total_sum (p n : ℕ) : total p n = ∑ i ∈ Icc 1 n, J p (n/i) := by
  have h : Set.MapsTo common ↑(region p n) ↑(Icc 1 n) := fun _ hx => common_range hx
  rw [total,card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun _ hi => common_count (mem_Icc.mp hi).1 p n
theorem multiple_count (hk : 0 < k) (p n : ℕ) :
    ((region p n).filter (fun z => k ∣ common z)).card = total p (n/k) := by
  symm
  refine card_bij (fun z _ => dilate k z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(dilation hk).mpr hz,by rw [gcd_dilate];exact dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => dilate_inj hk e
  · intro z hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    have he := unscale hk hc
    exact ⟨_,(dilation hk).mp (he.symm ▸ h : dilate k (z.1/k,z.2/k) ∈ region p n),he⟩
theorem primitive_id (hz : z ∈ region p n) :
    (∑ i ∈ Icc 1 n, if i ∣ common z then (μ i:ℝ) else 0) =
      if common z = 1 then 1 else 0 := by
  have h := mem_Icc.mp (common_range hz)
  have he : (Icc 1 n).filter (fun i => i ∣ common z) = (common z).divisors := by
    ext i
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun hi => ⟨hi.2,by omega⟩,fun hi =>
      ⟨⟨Nat.pos_of_dvd_of_pos hi.1 h.1,(Nat.le_of_dvd h.1 hi.1).trans h.2⟩,hi.1⟩⟩
  rw [← sum_filter,he,moebius_total]
theorem primitive_sum (p n : ℕ) :
    (J p n:ℝ) = ∑ i ∈ Icc 1 n, (μ i:ℝ) * total p (n/i) := by
  have he : quarter p n = (region p n).filter (fun z => common z = 1) := by
    ext z
    rw [mem_quarter,mem_filter,mem_region]
    unfold common Nat.Coprime
    tauto
  have h : (J p n:ℝ) = ∑ z ∈ region p n, if common z = 1 then (1:ℝ) else 0 := by
    rw [← sum_filter,← he,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [h,sum_congr rfl (fun _ hz => (primitive_id hz).symm),sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_count (mem_Icc.mp hi).1,mul_comm]
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset OMA.R_oeis_a372916_R1_H2_R1
variable {p n t k i : ℕ}
theorem group_eq (t n k i : ℕ) (hi : 0 < i) (hk : n+1 ≤ i+k) :
    grouped t n k i = ∑ a ∈ Ico i (n+1), slot t (n/a) := by
  induction k generalizing i with
  | zero => rw [grouped,Ico_eq_empty_of_le (by omega),sum_empty]
  | succ k ih =>
    rw [grouped]
    by_cases h : i ≤ n
    · let q := n/i
      let j := n/q
      have hq : 0 < q := Nat.div_pos h hi
      have hj : i ≤ j := (Nat.le_div_iff_mul_le hq).mpr
        (by rw [mul_comm];exact Nat.div_mul_le_self n i)
      have h₁ : j ≤ n := Nat.div_le_self _ _
      have he (a : ℕ) (ha : a ∈ Ico i (j+1)) : slot t (n/a) = slot t q := by
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        have h₂ : q ≤ n/a := (Nat.le_div_iff_mul_le (by omega)).mpr
          ((Nat.mul_le_mul_left q (show a ≤ j by omega)).trans (Nat.mul_div_le n q))
        rw [le_antisymm (Nat.div_le_div_left hl hi) h₂]
      rw [if_pos h]
      change (j+1-i)*slot t q + grouped t n k (j+1) = _
      rw [ih _ (by omega) (by omega),← sum_Ico_consecutive _ (by omega : i ≤ j+1)
        (by omega : j+1 ≤ n+1),sum_congr rfl he,sum_const,Nat.card_Ico,smul_eq_mul]
    · rw [if_neg h,Ico_eq_empty_of_le (by omega),sum_empty]
theorem scan_true {f : ℕ → Bool} (h : scan f k i = true) (hn : i ≤ n) (hu : n < i+k) :
    f n = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn with he|he
    · exact he ▸ h.1
    · exact ih h.2 he (by omega)
theorem checked (h : tableCheck p t = true) (hn : n ≤ 1024) :
    exactTotal p n = slot t n + grouped t n n 2 ∧
      (p = 1 → 1000*slot t n ≤ 630*n*n+1500*n) := by
  have he : checkSlot p t n = true := by
    rw [tableCheck,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn with rfl|hn
    · exact h.2
    · have hh := scan_true h.1 (Nat.zero_le (n/32)) (by omega)
      exact scan_true hh (by omega) (by omega)
  exact of_decide_eq_true he
theorem slot_correct (hp : Supported p) (hc : tableCheck p t = true) (hn : n ≤ 1024) :
    slot t n = J p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := (checked hc hn).1
    rw [exact_value hp,total_sum,group_eq t n n 2 (by decide) (by omega)] at h
    by_cases h0 : n = 0
    · subst n
      simp [J] at h ⊢
      exact h.symm
    have he (a : ℕ) (ha : a ∈ Ico 2 (n+1)) : slot t (n/a) = J p (n/a) := by
      have he := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (mem_Ico.mp ha).1
      exact ih _ he (by omega)
    rw [sum_congr rfl he,← Ico_add_one_right_eq_Icc,sum_eq_sum_Ico_succ_bot
      (by omega : 1 < n+1),Nat.div_one] at h
    exact (Nat.add_right_cancel h).symm
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Real Finset Primitive Weight OMA.R_oeis_a372916_R1_H2_R1
open scoped ArithmeticFunction.Moebius
variable {p n d : ℕ}
theorem quotient_interval (n : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < ((n/d:ℕ):ℝ)+1 := by
  have hp : (0:ℝ) < d := by positivity
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,by
    exact_mod_cast (show n < (n/d+1)*d by
      rw [add_mul,one_mul,mul_comm (n/d)]
      have := Nat.mod_add_div n d
      have := Nat.mod_lt n hd
      omega)⟩
theorem lattice_error (hp : Supported p) (n : ℕ) (hd : 0 < d) :
    |(periodSize p:ℝ) * total p (n/d) - ((n:ℝ)/d)^2| ≤ (n:ℝ)/d + allowance p := by
  let b := n/d
  let r := b % periodSize p
  have he : (periodSize p:ℝ) * total p b + debit p r = (b:ℝ)*b + b + bonus p r := by
    exact_mod_cast total_scaled hp b
  obtain ⟨hb,hc⟩ := residue_bound hp r
  have hb' : (bonus p r:ℝ) ≤ allowance p := by exact_mod_cast hb
  have hc' : (debit p r:ℝ) ≤ allowance p := by exact_mod_cast hc
  have hq : (b:ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < (b:ℝ)+1 := quotient_interval n hd
  have h₁ := pow_le_pow_left₀ (by positivity) hq.1 2
  have h₂ := mul_le_mul_of_nonneg_right hq.2.le (by positivity : (0:ℝ) ≤ (n:ℝ)/d)
  have h₃ := mul_le_mul_of_nonneg_left hq.2.le (by positivity : (0:ℝ) ≤ b)
  change |(periodSize p:ℝ) * total p b - ((n:ℝ)/d)^2| ≤ _
  rw [abs_le]
  constructor
  · linarith only [he,hc',h₂,h₃,Nat.cast_nonneg (α := ℝ) (bonus p r)]
  · linarith only [he,hb',h₁,hq.1,Nat.cast_nonneg (α := ℝ) (debit p r)]
theorem bounded_harmonic (hn : 0 < n) (hu : n ≤ 5000000) :
    (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹) ≤ 17 := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hl := log_le_log (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ 2^23 by exact_mod_cast hu.trans (by decide : 5000000 ≤ 2^23))
  rw [log_pow] at hl
  norm_num at hl
  linarith only [hl,h,log_two_lt_d9]
theorem polygon_error (hp : Supported p) (hn : 0 < n) (hu : n ≤ 5000000) :
    |(periodSize p:ℝ)* J p n - (n:ℝ)^2 * (1/zetaTwo)| ≤
      (18+(allowance p:ℝ))*n := by
  let M := ∑ i ∈ Icc 1 n, (μ i:ℝ)/(i:ℝ)^2
  have htail : |(n:ℝ)^2*M-(n:ℝ)^2*(1/zetaTwo)| ≤ (n:ℝ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left (zeta_tail hn) (sq_nonneg (n:ℝ))) ?_
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  refine le_trans (abs_sub_le _ ((n:ℝ)^2*M) _) ?_
  have hmain : |(periodSize p:ℝ)* J p n - (n:ℝ)^2*M| ≤
      ∑ i ∈ Icc 1 n, ((n:ℝ) * (i:ℝ)⁻¹ + allowance p) := by
    unfold M
    rw [primitive_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [show (periodSize p:ℝ)*((μ i:ℝ) * total p (n/i)) -
      (n:ℝ)^2*((μ i:ℝ)/(i:ℝ)^2) =
      (μ i:ℝ) * ((periodSize p:ℝ)*total p (n/i)-((n:ℝ)/i)^2) by ring,abs_mul]
    have he := mul_le_mul_of_nonneg_right (mu_le i)
      (abs_nonneg ((periodSize p:ℝ)*total p (n/i)-((n:ℝ)/i)^2))
    rw [one_mul] at he
    simpa only [div_eq_mul_inv] using he.trans (lattice_error hp n (mem_Icc.mp hi).1)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hmain
  have hh := mul_le_mul_of_nonneg_left (bounded_harmonic hn hu) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hh,hmain,htail]
theorem density :
    (607:ℝ)/1000 ≤ 1/zetaTwo ∧ 1/zetaTwo ≤ (609:ℝ)/1000 := by
  rw [le_div_iff₀ zeta_bounds.1,div_le_iff₀ zeta_bounds.1,zetaTwo]
  constructor <;> nlinarith only [pi_lt_d4,pi_gt_d4]
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open OMA.R_oeis_a372916_R1_H2_R1
variable {p n : ℕ}
def table (p : ℕ) := if p = 1 then bits1 else if p = 5 then bits5 else bits13
def upperJ (p n : ℕ) := if n ≤ 1024 then slot (table p) n
  else (609*n*n + 1000*(18+allowance p)*n)/(1000*periodSize p)
def lowerJ (p n : ℕ) := if n ≤ 1024 then slot (table p) n
  else (607*n*n - 1000*(18+allowance p)*n)/(1000*periodSize p)
theorem checked_table (hp : Supported p) : tableCheck p (table p) = true := by
  rcases hp with rfl|rfl|rfl
  · exact check1
  · exact check5
  · exact check13
theorem analytic (hp : Supported p) (hn : 0 < n) (hu : n ≤ 5000000) :
    1000 * periodSize p * J p n ≤ 609*n*n + 1000*(18+allowance p)*n ∧
      607*n*n ≤ 1000*periodSize p*J p n + 1000*(18+allowance p)*n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (polygon_error hp hn hu)
  have hl := mul_le_mul_of_nonneg_left density.1 (sq_nonneg (n:ℝ))
  have hh := mul_le_mul_of_nonneg_left density.2 (sq_nonneg (n:ℝ))
  have e : (1000:ℝ) * periodSize p * J p n ≤
      609*n*n + 1000*(18+(allowance p:ℝ))*n ∧
      (607:ℝ)*n*n ≤ 1000*periodSize p*J p n + 1000*(18+(allowance p:ℝ))*n := by
    constructor <;> linarith only [h₁,h₂,hl,hh]
  exact_mod_cast e
theorem boundsJ (hp : Supported p) (hu : n ≤ 5000000) :
    lowerJ p n ≤ J p n ∧ J p n ≤ upperJ p n := by
  by_cases h : n ≤ 1024
  · rw [lowerJ,upperJ,if_pos h,if_pos h,slot_correct hp (checked_table hp) h]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := analytic hp (by omega) hu
  have hq := (periods hp).1
  have hq' : 0 < 1000 * periodSize p := by positivity
  rw [lowerJ,upperJ,if_neg h,if_neg h,Nat.le_div_iff_mul_le hq',mul_comm (J p n)]
  exact ⟨Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.mpr h₂),h₁⟩
theorem square_envelope (hu : n ≤ 5000000) :
    1000*J 1 n ≤ 630*n*n+1500*n := by
  have hp : Supported 1 := Or.inl rfl
  by_cases h : n ≤ 1024
  · rw [← slot_correct hp (checked_table hp) h]
    exact (checked (checked_table hp) h).2 rfl
  have he := (analytic hp (by omega) hu).1
  norm_num [periodSize,allowance,width,stride] at he
  nlinarith
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset ArithmeticFunction OMA.R_oeis_a372916_R1_H2_R1
variable {a b d k n p : ℕ}
def mass (n : ℕ) := ∑ d ∈ n.divisors, d
def timesPair (z : ℕ × ℕ) := z.1*z.2
theorem all_products (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors = (a.divisors ×ˢ b.divisors).image timesPair := by
  ext d
  rw [Nat.mem_divisors,mem_image]
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,he⟩ := exists_dvd_and_dvd_of_dvd_mul h.1
    exact ⟨(x,y),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩⟩,he.symm⟩
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
      (mul_pos ha hb).ne'⟩
theorem mass_mul_le (ha : 0 < a) (hb : 0 < b) : mass (a*b) ≤ mass a * mass b := by
  rw [mass,all_products ha hb]
  refine le_trans (sum_image_le_of_nonneg (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)) ?_
  simp only [sum_product,timesPair,mass,sum_mul,mul_sum]
  rw [sum_comm]
theorem count_mul_le (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [all_products ha hb,← card_product]
  exact card_image_le
theorem mass_prime (hp : p.Prime) : mass p = p+1 := by
  rw [mass,hp.divisors,sum_pair hp.ne_one.symm,add_comm]
theorem count_prime (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors,card_pair hp.ne_one.symm]
theorem H_le (n : ℕ) : H n ≤ mass (2*n) := by
  unfold H mass
  conv => rhs;rw [← Nat.sum_div_divisors (2*n) (fun x => x)]
  exact sum_le_sum_of_subset (filter_subset _ _)
theorem divisors_square (hn : 0 < n) : (n^2).divisors.card ≤ 2*n := by
  let T := Icc 1 n
  have sub : (n^2).divisors ⊆ T ∪ T.image (fun x => n^2/x) := by
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    have hf := Nat.dvd_of_mem_divisors hd
    apply mem_union.mpr
    rcases le_or_gt d n with h|h
    · exact Or.inl (mem_Icc.mpr ⟨hd',h⟩)
    · have hl := Marks.quotient_pos (pow_pos hn 2) hf
      have hu : n^2/d ≤ n := by
        apply Nat.div_le_of_le_mul
        rw [pow_two]
        exact Nat.mul_le_mul_right _ h.le
      exact Or.inr (mem_image.mpr ⟨n^2/d,mem_Icc.mpr ⟨hl,hu⟩,Nat.div_div_self hf (by positivity)⟩)
  have he : T.card = n := by rw [show T = Icc 1 n from rfl,Nat.card_Icc,Nat.add_sub_cancel]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (by rw [he,two_mul])))
theorem square_piece (hn : n ≤ 5000000) (d : ℕ) :
    2000 * (d * J 1 (n/d)) ≤ 630 * n * (2*n/d) + 3000*n := by
  have h := square_envelope ((Nat.div_le_self n d).trans hn)
  have hl := Nat.mul_div_le n d
  have ht : 2*(n/d) ≤ 2*n/d := Nat.mul_div_le_mul_div_assoc 2 n d
  calc
    _ = 2*d*(1000*J 1 (n/d)) := by ring
    _ ≤ 2*d*(630*(n/d)*(n/d)+1500*(n/d)) := Nat.mul_le_mul_left _ h
    _ = 630*(d*(n/d))*(2*(n/d))+3000*(d*(n/d)) := by ring
    _ ≤ _ := by gcongr
theorem square_bound (hn : n ≤ 5000000) :
    2000 * C 1 n ≤ 630 * n * mass (2*n) + 3000*n*(2*n).divisors.card := by
  rw [C,Nat.div_one,mul_sum]
  refine le_trans (sum_le_sum fun d _ => square_piece hn d) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm _ (3000*n)]
  have h := Nat.sum_div_divisors (2*n) id
  simp only [id_eq] at h
  rw [h,mass]
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
def attachPrime (p : ℕ) : Factors → Factors
  | [] => [(p,1)]
  | (q,e)::xs => if p = q then (p,e+1)::xs else (p,1)::(q,e)::xs
def propose : ℕ → ℕ → ℕ → Factors
  | 0, _, _ => []
  | fuel+1, p, n =>
    if n ≤ 1 then []
    else if n < p*p then [(n,1)]
    else if n%p = 0 then attachPrime p (propose fuel p (n/p))
    else propose fuel (p+1) n
def factors (n : ℕ) := propose 96 2 n
def certified (n : ℕ) (xs : Factors) := valid xs && decide (product xs = n)
def blocks : Factors → List ℕ
  | [] => [1]
  | (p,e)::xs =>
      let a := (List.range (e+1)).map fun i => p^i
      (a ×ˢ blocks xs).map timesPair
def noSplits (xs : Factors) := xs.all (fun x => decide (x.1%4 ≠ 1))
variable {p n : ℕ} {xs : Factors}
theorem product_pos (hv : valid xs = true) : 0 < product xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact mul_pos (pow_pos hv.1.1.pos e) (ih hv.2)
theorem powers (hp : p.Prime) (e : ℕ) :
    ((List.range (e+1)).map (fun i => p^i)).toFinset = (p^e).divisors := by
  ext d
  simp only [List.mem_toFinset,List.mem_map,List.mem_range,Nat.lt_succ_iff,
    Nat.mem_divisors_prime_pow hp]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem products (a b : List ℕ) :
    ((a ×ˢ b).map timesPair).toFinset = (a.toFinset ×ˢ b.toFinset).image timesPair := by
  ext d
  simp only [List.mem_toFinset,List.mem_map,mem_image,Prod.exists,List.mem_product,mem_product]
theorem blocks_correct (hv : valid xs = true) :
    (blocks xs).toFinset = (product xs).divisors ∧
      (blocks xs).length = (product xs).divisors.card := by
  induction xs with
  | nil => simp [blocks,product]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hs,hc⟩ := ih hv.2
    have hp := hv.1.1
    constructor
    · simp only [blocks,products,powers hp,hs,product,
        all_products (pow_pos hp.pos e) (product_pos hv.2)]
    · simp only [blocks,List.length_map,List.length_product,List.length_range,hc,product,
        (hv.1.2.pow_left e).card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range]
theorem certified_good (h : certified n xs = true) :
    valid xs = true ∧ product xs = n := by
  simpa only [certified,Bool.and_eq_true,decide_eq_true_eq] using h
theorem certified_sum (h : certified n xs = true) (f : ℕ → ℕ) :
    ((blocks xs).map f).sum = ∑ d ∈ n.divisors, f d := by
  obtain ⟨hv,rfl⟩ := certified_good h
  obtain ⟨hs,hc⟩ := blocks_correct hv
  have hn : (blocks xs).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑(blocks xs) : Multiset ℕ))).mp
    exact (congrArg Finset.card hs).trans hc.symm
  rw [← hs,List.sum_toFinset f hn]
theorem certified_mass (h : certified n xs = true) : value xs = mass n := by
  obtain ⟨hv,rfl⟩ := certified_good h
  rw [← sigma_value xs hv,ArithmeticFunction.sigma_one_apply,mass]
theorem certified_count (h : certified n xs = true) : (blocks xs).length = n.divisors.card := by
  obtain ⟨hv,rfl⟩ := certified_good h
  exact (blocks_correct hv).2
theorem certified_clean (h : certified n xs = true) (hs : noSplits xs = true) : clean n := by
  obtain ⟨hv,rfl⟩ := certified_good h
  clear h
  induction xs with
  | nil => simp [clean,product]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    simp only [noSplits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    intro q hq
    have h' := Nat.mem_primeFactors.mp hq
    rcases h'.1.dvd_mul.mp h'.2.1 with hp|hp
    · have he := h'.1.dvd_of_dvd_pow hp
      have ht := ((Nat.dvd_prime hv.1.1).mp he).resolve_left h'.1.ne_one
      rw [ht]
      exact hs.1
    · exact ih hs.2 hv.2 q (h'.1.mem_primeFactors hp (product_pos hv.2).ne')
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
def divisorAxis (p : ℕ) : GI := if p = 5 then ⟨2,1⟩ else ⟨3,2⟩
def Chosen (p : ℕ) : Prop := p = 5 ∨ p = 13
variable {p n : ℕ} {a b : GI} {r : Frame} {v : Vec}
theorem axis_norm (hp : Chosen p) : N (divisorAxis p) = p := by
  rcases hp with rfl|rfl <;> decide
theorem chosen_prime (hp : Chosen p) : p.Prime ∧ p % 4 = 1 := by
  rcases hp with rfl|rfl <;> decide
theorem selection (n : ℕ) : D n ∣ n ∧ (D n = 1 ∨ Chosen (D n)) := by
  unfold D Chosen
  split_ifs <;> simp_all
theorem overlap_cost (hp : Chosen p) :
    box n (stretch (divisorAxis p) v) ∧ box n (stretch (star (divisorAxis p)) v) ↔
      edgeCost p v ≤ n := by
  obtain ⟨x,y⟩ := v
  rcases hp with rfl|rfl <;>
    norm_num [divisorAxis,box,stretch,xy,num,edgeCost,measureSide,max_le_iff,abs_le] <;> omega
theorem unit_box (ha : N a = 1) (v : Vec) :
    box n (stretch a v) ↔ box n v := by
  obtain ⟨x,y⟩ := a
  rw [norm_coords] at ha
  dsimp only at ha
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    have : x.natAbs ≤ 1 := by nlinarith
    omega
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    have : y.natAbs ≤ 1 := by nlinarith
    omega
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at ha
  all_goals simp [box,stretch,xy,num,and_comm]
theorem unit_marked (hn : 0 < n) (ha : N a = 1) :
    scaleBy a r ∈ marked n ↔ r ∈ marked n := by
  have hd : 0 < 2*n := by omega
  rw [mem_marked hn,mem_marked hn,normal_scale hd (by rw [ha];exact one_dvd _),
    ha,Nat.div_one]
  exact and_congr (unit_box ha _) Iff.rfl
theorem in_overlap (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    r ∈ directed p n ↔ scaleBy (divisorAxis p) r ∈ marked n ∧
      scaleBy (star (divisorAxis p)) r ∈ marked n := by
  have hd : 0 < 2*n := by omega
  have ha := axis_norm hp
  have hb := (N_star (divisorAxis p)).trans ha
  rw [directed,mem_embedded (quotient_pos hd hf),mem_polygon,
    mem_marked hn,mem_marked hn,normal_scale hd (ha.symm ▸ hf),
    normal_scale hd (hb.symm ▸ hf),ha,hb,← overlap_cost hp]
  exact ⟨fun h => ⟨⟨h.1.2.1,h.2⟩,⟨h.1.2.2,h.2⟩⟩,fun h =>
    ⟨⟨normal_ne (quotient_pos hd hf) h.1.2,h.1.1,h.2.1⟩,h.1.2⟩⟩
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors Marks OMA.R_oeis_a372916_R1_H2_R1
variable {p n m L : ℕ} {xs : Factors}
def sumC (f : ℕ → ℕ → ℕ) (p n : ℕ) (xs : Factors) : ℕ :=
  ((blocks xs).map fun g => g * f p (n/g)).sum
def bottom (n : ℕ) (a b : Factors) :=
  sumC lowerJ 1 n a - if D n = 1 then 0 else sumC upperJ (D n) n b
def top (n : ℕ) (a b : Factors) :=
  sumC upperJ 1 n a - if D n = 1 then 0 else sumC lowerJ (D n) n b
def checkedInputs (n : ℕ) (a b : Factors) :=
  certified (2*n) a && certified (2*n/D n) b
def acceptEarlier (m L : ℕ) : Bool :=
  let a := factors (2*m)
  let b := factors (2*m/D m)
  checkedInputs m a b && noSplits b &&
    decide (3 ≤ m ∧ m ≤ 5000000 ∧ 6 ∣ m ∧ L+value a ≤ bottom m a b)
def acceptLater (n L : ℕ) : Bool :=
  let a := factors (2*n)
  let b := factors (2*n/D n)
  checkedInputs n a b && decide (top n a b < L)
theorem inputs_ok {a b : Factors} (h : checkedInputs n a b = true) :
    certified (2*n) a = true ∧ certified (2*n/D n) b = true := by
  simpa only [checkedInputs,Bool.and_eq_true] using h
theorem evalC (hu : n ≤ 5000000) (hp : Supported p)
    (h : certified (2*n/p) xs = true) :
    sumC lowerJ p n xs ≤ C p n ∧ C p n ≤ sumC upperJ p n xs := by
  rw [sumC,sumC,certified_sum h,certified_sum h,C]
  constructor
  · exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _
      (boundsJ hp ((Nat.div_le_self n _).trans hu)).1
  · exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _
      (boundsJ hp ((Nat.div_le_self n _).trans hu)).2
theorem scores {a b : Factors} (hu : n ≤ 5000000) (h : checkedInputs n a b = true) :
    bottom n a b ≤ U n ∧ U n ≤ top n a b := by
  obtain ⟨ha,hb⟩ := inputs_ok h
  have h₁ := evalC hu (show Supported 1 from Or.inl rfl) (xs := a) (by rw [Nat.div_one];exact ha)
  have h₂ := evalC hu (show Supported (D n) from (selection n).2) hb
  rw [bottom,top,U]
  split <;> omega
theorem inputs_clean {a b : Factors} (hn : 0 < n)
    (h : checkedInputs n a b = true) (hs : noSplits b = true) : clean (n/D n) := by
  have hd := (selection n).1
  have h₂ := quotient_pos hn hd
  have he : 2*n / D n = 2 * (n/D n) := by rw [Nat.mul_div_assoc _ hd]
  have hc := certified_clean (inputs_ok h).2 hs
  rw [he] at hc
  exact fun _ hp => hc _ (Nat.primeFactors_mono (dvd_mul_left (n/D n) 2) (by positivity) hp)
theorem earlier_sound (h : acceptEarlier m L = true) :
    3 ≤ m ∧ 6 ∣ m ∧ clean (m/D m) ∧ L+H m ≤ U m := by
  simp only [acceptEarlier,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hs⟩,hm,hu,h₆,he⟩ := h
  rw [certified_mass (inputs_ok hc).1] at he
  have h' := (scores hu hc).1
  have h'' := H_le m
  exact ⟨hm,h₆,inputs_clean (by omega) hc hs,by omega⟩
theorem later_sound (hu : n ≤ 5000000) (h : acceptLater n L = true) : U n < L := by
  simp only [acceptLater,Bool.and_eq_true,decide_eq_true_eq] at h
  exact lt_of_le_of_lt (scores hu h.1).2 h.2
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors
variable {v r k p b a s c e : ℕ}
def Rough (k v : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ v → k ≤ p
theorem rough_one (h : Rough k v) (hp : 0 < v) (hv : v < k) : v = 1 := by
  by_contra hn
  have hl := h _ (Nat.minFac_prime hn) (Nat.minFac_dvd v)
  exact (not_le_of_gt hv) (hl.trans (Nat.le_of_dvd hp (Nat.minFac_dvd v)))
theorem rough_bounds (_hk : 1 < k) (hv : 0 < v) (h : Rough k v) (hr : v < k^(r+1)) :
    mass v * k^r ≤ v*(k+1)^r ∧ v.divisors.card ≤ 2^r := by
  induction r generalizing v with
  | zero =>
    rw [zero_add,pow_one] at hr
    rw [rough_one h hv hr]
    simp [mass]
  | succ r ih =>
    by_cases ht : v = 1
    · subst v
      simp only [mass,Nat.divisors_one,sum_singleton,one_mul,card_singleton]
      exact ⟨Nat.pow_le_pow_left (Nat.le_succ k) _,Nat.one_le_pow _ _ (by decide)⟩
    let p := v.minFac
    have hp : p.Prime := Nat.minFac_prime ht
    have hd : p ∣ v := Nat.minFac_dvd _
    have hkp := h _ hp hd
    obtain ⟨w,hw⟩ := hd
    have hw' : 0 < w := Nat.pos_of_mul_pos_left (by rw [← hw];exact hv : 0 < p*w)
    have hs : Rough k w := fun q hq hdiv => h q hq (hdiv.trans ⟨p,by rw [hw,mul_comm]⟩)
    have hl : w < k^(r+1) := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
      rw [pow_succ' k (r+1),hw] at hr
      exact lt_of_le_of_lt (Nat.mul_le_mul_right w hkp) hr
    obtain ⟨h₁,h₂⟩ := ih hw' hs hl
    rw [hw]
    constructor
    · calc
        _ ≤ (mass p * mass w)*k^(r+1) := Nat.mul_le_mul_right _ (mass_mul_le hp.pos hw')
        _ = ((p+1)*k)*(mass w*k^r) := by rw [mass_prime hp,pow_succ];ring
        _ ≤ (p*(k+1))*(w*(k+1)^r) := Nat.mul_le_mul (by nlinarith) h₁
        _ = _ := by rw [pow_succ];ring
    · rw [pow_succ']
      exact (count_mul_le hp.pos hw').trans (by rw [count_prime hp];exact Nat.mul_le_mul_left _ h₂)
theorem power_mass (hp : p.Prime) (e : ℕ) :
    mass (p^e) = geometric p e ∧ (p^e).divisors.card = e+1 := by
  constructor
  · rw [mass,Nat.sum_divisors_prime_pow hp,geometric_eq]
  · rw [Nat.divisors_prime_pow hp,card_map,card_range]
def Prefix (b p e s c : ℕ) : Prop :=
  ∃ a, 0 < a ∧ 2*b = a*p^e ∧ mass a ≤ s ∧ a.divisors.card ≤ c ∧
    (e = 0 ∨ p.Prime)
theorem prefix_start : Prefix 1 2 1 1 1 := by
  exact ⟨1,by decide,by decide,by simp [mass],by simp,Or.inr Nat.prime_two⟩
theorem prefix_take (hf : Prefix b p e s c) (hp : p.Prime) :
    Prefix (b*p) p (e+1) s c := by
  obtain ⟨a,ha,he,hm,hc,_⟩ := hf
  exact ⟨a,ha,by rw [← mul_assoc,he,pow_succ,mul_assoc],hm,hc,Or.inr hp⟩
theorem prefix_bounds (hf : Prefix b p e s c) :
    mass (2*b) ≤ s * geometric p e ∧ (2*b).divisors.card ≤ c*(e+1) := by
  obtain ⟨a,ha,he,hm,hc,hp⟩ := hf
  rw [he]
  rcases hp with rfl|hp
  · simpa [geometric] using And.intro hm hc
  obtain ⟨hs,ht⟩ := power_mass hp e
  exact ⟨(mass_mul_le ha (pow_pos hp.pos e)).trans (Nat.mul_le_mul hm hs.le),
    (count_mul_le ha (pow_pos hp.pos e)).trans (Nat.mul_le_mul hc ht.le)⟩
theorem prefix_next (hb : 0 < b) (hf : Prefix b p e s c) :
    Prefix b (p+1) 0 (s*geometric p e) (c*(e+1)) := by
  have h := prefix_bounds hf
  exact ⟨_,by exact mul_pos (by decide : 0 < 2) hb,by simp,h.1,h.2,Or.inl rfl⟩
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open Finset LatticeDivisors Marks OMA.R_oeis_a372916_R1_H2_R1
variable {n m L B s c e p b v r x y : ℕ}
theorem J_mono (p : ℕ) (h : x ≤ y) : J p x ≤ J p y := by
  change (quarter p x).card ≤ (quarter p y).card
  apply card_le_card
  intro z hz
  obtain ⟨hp,hc,hs⟩ := mem_quarter.mp hz
  exact mem_quarter.mpr ⟨hp,hc,hs.trans h⟩
def credit (m b : ℕ) :=
  if 5 ∣ b then lowerJ 5 m + 2*lowerJ 5 (m/2) else 0
theorem first_two (hn : 0 < n) (hd : 5 ∣ n) : J 5 n + 2 * J 5 (n/2) ≤ C 5 n := by
  have hp := quotient_pos hn hd
  have hq : 2*n/5 = 2*(n/5) := Nat.mul_div_assoc _ hd
  have hs : ({1,2} : Finset ℕ) ⊆ (2*n/5).divisors := by
    rw [hq]
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    constructor
    · rcases hi with rfl|rfl
      · exact one_dvd _
      · exact dvd_mul_right _ _
    · positivity
  have he := sum_le_sum_of_subset (f := fun g => g*J 5 (n/g)) hs
  rwa [sum_pair (by decide : (1:ℕ) ≠ 2),Nat.div_one,one_mul] at he
theorem credit_lower (hn : 0 < n) (hm : m < n) (hu : n ≤ 5000000)
    (hb : b ∣ n) :
    credit m b ≤ if D n = 1 then 0 else C (D n) n := by
  rw [credit]
  split
  next h =>
    have hd := h.trans hb
    rw [D,if_pos hd,if_neg (by decide : (5:ℕ) ≠ 1)]
    have hp : Supported 5 := Or.inr (Or.inl rfl)
    exact le_trans (Nat.add_le_add
      ((boundsJ hp (hm.le.trans hu)).1.trans (J_mono 5 hm.le))
      (Nat.mul_le_mul_left 2 ((boundsJ hp ((Nat.div_le_self m 2).trans (hm.le.trans hu))).1.trans
        (J_mono 5 (Nat.div_le_div_right hm.le))))) (first_two hn hd)
  next => exact Nat.zero_le _
def estimate (B b p r s c : ℕ) :=
  630*B*B*s*(p+1)^r + 3000*B*b*c*2^r*p^r
theorem estimate_sound (hb : 0 < b) (hp : 1 < p) (hv : 0 < v)
    (hm : mass (2*b) ≤ s) (hc : (2*b).divisors.card ≤ c)
    (h : Rough p v) (hr : v < p^(r+1)) (hB : b*v ≤ B) (hu : b*v ≤ 5000000) :
    C 1 (b*v) * (2000*b*p^r) ≤ estimate B b p r s c := by
  obtain ⟨h₁,h₂⟩ := rough_bounds hp hv h hr
  have hd : 0 < 2*b := by omega
  have hs : mass (2*(b*v))*p^r ≤ s*(v*(p+1)^r) := by
    rw [← mul_assoc]
    calc
      _ ≤ mass (2*b) * mass v * p^r := Nat.mul_le_mul_right _ (mass_mul_le hd hv)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul hm h₁
  have ht : (2*(b*v)).divisors.card ≤ c*2^r := by
    rw [← mul_assoc]
    exact (count_mul_le hd hv).trans (Nat.mul_le_mul hc h₂)
  have ht' : b*(mass (2*(b*v))*p^r) ≤ s*(B*(p+1)^r) := by
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [mul_left_comm b s,← mul_assoc b]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
  calc
    _ = (2000 * C 1 (b*v))*(b*p^r) := by ring
    _ ≤ (630*(b*v)*mass (2*(b*v))+3000*(b*v)*(2*(b*v)).divisors.card)*(b*p^r) :=
      Nat.mul_le_mul_right _ (square_bound hu)
    _ = 630*(b*v)*(b*(mass (2*(b*v))*p^r)) +
        3000*(b*v)*b*(2*(b*v)).divisors.card*p^r := by ring
    _ ≤ 630*B*(s*(B*(p+1)^r))+3000*B*b*(c*2^r)*p^r := by gcongr
    _ = _ := by rw [estimate];ring
def depth : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, p, u => if u < p then 0 else depth fuel p (u/p)+1
def prune (m B L b p s c : ℕ) : Bool :=
  let u := B/b
  let r := depth 24 p u
  decide (0 < L ∧ u < p^(r+1) ∧
    estimate (b*u) b p r s c < (L+credit m b)*(2000*b*p^r))
theorem prune_sound (hb : 0 < b) (hp : 1 < p) (hv : 0 < v)
    (hs : mass (2*b) ≤ s) (hc : (2*b).divisors.card ≤ c)
    (h : Rough p v) (hl : m < b*v) (hu : b*v ≤ B) (hB : B ≤ 5000000)
    (he : prune m B L b p s c = true) : U (b*v) < L := by
  simp only [prune,decide_eq_true_eq] at he
  have hq : v ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hu)
  have ht := estimate_sound hb hp hv hs hc h (hq.trans_lt he.2.1)
    (Nat.mul_le_mul_left b hq) (hu.trans hB)
  have hx := lt_of_mul_lt_mul_right (ht.trans_lt he.2.2) (Nat.zero_le _)
  have hy := credit_lower (mul_pos hb hv) hl (hu.trans hB) (dvd_mul_right b v)
  unfold U
  omega
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
def Eligible (n : ℕ) : Prop := 106 ≤ n ∧ ¬6 ∣ n ∧ n ≠ 189 ∧ n ≠ 315
def single (L b p v : ℕ) : Bool :=
  let n := b*v
  decide (n < 106 ∨ 6 ∣ n ∨ n = 189 ∨ n = 315 ∨ (v ≠ 1 ∧ v.minFac < p)) ||
    acceptLater n L
def tree (m B L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, b, p, e, s, c =>
    let lo := m/b
    let hi := B/b
    let s' := s * geometric p e
    let c' := c * (e+1)
    if 6 ∣ b ∨ hi ≤ lo then true
    else if hi < p then (decide (0 < lo) || single L b p 1)
    else if prune m B L b p s' c' then true
    else if hi = lo+1 then single L b p hi
    else (decide (¬ p.Prime) || tree m B L fuel (b*p) p (e+1) s c) &&
      tree m B L fuel b (p+1) 0 s' c'
variable {m B L b p v e s c k : ℕ}
theorem single_sound (h : single L b p v = true)
    (hn : Eligible (b*v)) (hu : b*v ≤ 5000000) (hr : Rough p v) : U (b*v) < L := by
  simp only [single,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h|h|h|h)|h
  · exact (not_lt_of_ge hn.1 h).elim
  · exact (hn.2.1 h).elim
  · exact (hn.2.2.1 h).elim
  · exact (hn.2.2.2 h).elim
  · exact (not_lt_of_ge (hr _ (Nat.minFac_prime h.1) (Nat.minFac_dvd v)) h.2).elim
  · exact later_sound hu h
theorem tree_sound (hB : B ≤ 5000000)
    (h : tree m B L k b p e s c = true) (hpre : Prefix b p e s c)
    (hb : 0 < b) (hp : 1 < p) (hv : 0 < v) (hr : Rough p v)
    (hn : Eligible (b*v)) (hl : m < b*v) (hu : b*v ≤ B) : U (b*v) < L := by
  induction k generalizing b p e s c v with
  | zero => simp [tree] at h
  | succ k ih =>
    have h₁ : m/b < v := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm];exact hl)
    have h₂ : v ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hu)
    have hd : ¬6 ∣ b := fun hd => hn.2.1 (dvd_mul_of_dvd_left hd _)
    have hx : ¬ (6 ∣ b ∨ B/b ≤ m/b) := not_or.mpr ⟨hd,not_le_of_gt (h₁.trans_le h₂)⟩
    rw [tree] at h
    simp only [if_neg hx] at h
    by_cases hq : B/b < p
    · have he := rough_one hr hv (h₂.trans_lt hq)
      subst v
      have hz : m/b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      simp only [if_pos hq,hz,lt_self_iff_false,decide_false,Bool.false_or] at h
      exact single_sound h hn (hu.trans hB) hr
    rw [if_neg hq] at h
    by_cases hp' : prune m B L b p (s*geometric p e) (c*(e+1)) = true
    · obtain ⟨hs,hc⟩ := prefix_bounds hpre
      exact prune_sound hb hp hv hs hc hr hl hu hB hp'
    rw [if_neg hp'] at h
    by_cases hh : B/b = m/b+1
    · rw [if_pos hh] at h
      have he : B/b = v := by omega
      rw [he] at h
      exact single_sound h hn (hu.trans hB) hr
    rw [if_neg hh,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases htake : p.Prime ∧ p ∣ v
    · obtain ⟨w,rfl⟩ := htake.2
      have hw : 0 < w := Nat.pos_of_mul_pos_left hv
      have hr' : Rough p w := fun q hq hdiv => hr _ hq (hdiv.trans (dvd_mul_left _ _))
      rw [← mul_assoc] at hn hl hu ⊢
      exact ih (h.1.resolve_left (not_not.mpr htake.1)) (prefix_take hpre htake.1)
        (mul_pos hb htake.1.pos) hp hw hr' hn hl hu
    · have hr' : Rough (p+1) v := by
        intro q hq hdiv
        exact lt_of_le_of_ne (hr _ hq hdiv) (by rintro rfl;exact htake ⟨hq,hdiv⟩)
      exact ih h.2 (prefix_next hb hpre) hb (by omega) hv hr' hn hl hu
def checkRow (m B L : ℕ) : Bool :=
  acceptEarlier m L && tree m B L 72 1 2 1 1 1
theorem row_sound (h : checkRow m B L = true) (hB : B ≤ 5000000)
    {n : ℕ} (hn : Eligible n) (hl : m < n) (hu : n ≤ B) :
    3 ≤ m ∧ 6 ∣ m ∧ clean (m/D m) ∧ U n + (n^2).divisors.card + H m < U m + H n := by
  rw [checkRow,Bool.and_eq_true] at h
  have he := earlier_sound h.1
  have hv : 0 < n := lt_of_lt_of_le (by decide : 0 < 106) hn.1
  have hq : Rough 2 n := fun _ hp _ => hp.two_le
  have ht := tree_sound hB h.2 prefix_start Nat.one_pos (by decide) hv hq
    (by simpa using hn) (by simpa using hl) (by simpa using hu)
  rw [one_mul] at ht
  have h' := (divisors_square hv).trans (H_lower hv)
  exact ⟨he.1,he.2.1,he.2.2.1,by omega⟩
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
open OMA.R_oeis_a372916_R1_H2_R1
def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
    U n + (n^2).divisors.card + H m < U m + H n
def Covers (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, Eligible n → lo < n → n ≤ hi → Earlier n
variable {lo B hi : ℕ}
theorem Covers.trans (left : Covers lo B) (right : Covers B hi) :
    Covers lo hi := by
  intro n hn hl hu
  rcases le_or_gt n B with hb|hb
  · exact left n hn hl hb
  · exact right n hn hb hu
def chain : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | start, last, [] => decide (start = last)
  | start, last, (bound,L)::xs =>
    decide (start < bound ∧ bound ≤ 5000000) && checkRow start bound L &&
      chain bound last xs
theorem chain_sound (rows : List (ℕ × ℕ)) (h : chain lo hi rows = true) :
    Covers lo hi := by
  induction rows generalizing lo with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    intro n _ hl hu
    omega
  | cons z xs ih =>
    obtain ⟨bound,L⟩ := z
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    refine Covers.trans ?_ (ih h.2)
    intro n hn hl hu
    obtain ⟨hm,ht⟩ := row_sound h.1.2 h.1.1.2 hn hl hu
    exact ⟨lo,hm,hl,ht⟩
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
variable {d n p : ℕ} {r s t : Frame} {a b : GI}
def Removable (n : ℕ) (a : GI) (r : Frame) : Prop :=
  ∃ t, r = scaleBy a t ∧ scaleBy (star a) t ∈ marked n
noncomputable def keep (n : ℕ) (a : GI) : Finset Frame :=
  (marked n).filter (fun r => ¬ Removable n a r)
theorem mem_keep : r ∈ keep n a ↔ r ∈ marked n ∧ ¬ Removable n a r := mem_filter
theorem marked_ne (hn : 0 < n) (h : r ∈ marked n) : index r ≠ 0 := by
  have hi : index r = ↑(2*n) := ((mem_marked hn).mp h).2.1
  rw [hi]
  omega
theorem removable_count (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    ((marked n).filter (Removable n (divisorAxis p))).card = 4 * C p n := by
  have he : (marked n).filter (Removable n (divisorAxis p)) =
      (directed p n).image (scaleBy (divisorAxis p)) := by
    ext r
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hr,t,rfl,h⟩
      exact ⟨t,(in_overlap hn hp hf).mpr ⟨hr,h⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨h,h'⟩ := (in_overlap hn hp hf).mp ht
      exact ⟨h,t,rfl,h'⟩
  have ha := N_pos.mp (show 0 < N (divisorAxis p) by rw [axis_norm hp];exact (chosen_prime hp).1.pos)
  rw [he,card_image_of_injective _ (scale_inj ha),directed_card hn hf]
theorem keep_count (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    (keep n (divisorAxis p)).card = 4 * (C 1 n - C p n) := by
  have he := card_filter_add_card_filter_not (s := marked n) (Removable n (divisorAxis p))
  rw [removable_count hn hp hf,marked_card hn] at he
  rw [keep,mul_tsub]
  omega
theorem unit_keep (hn : 0 < n) (hb : N b = 1) (hr : r ∈ keep n a) :
    scaleBy b r ∈ keep n a := by
  obtain ⟨hm,hd⟩ := mem_keep.mp hr
  refine mem_keep.mpr ⟨(unit_marked hn hb).mpr hm,?_⟩
  rintro ⟨t,he,ht⟩
  have hb' := (N_star b).trans hb
  apply hd
  refine ⟨scaleBy (star b) t,?_,?_⟩
  · rw [scale_mul,mul_comm a,← scale_mul,← he,scale_mul,mul_comm,unit_inverse hb,scale_one]
  · rw [scale_mul,mul_comm,← scale_mul]
    exact (unit_marked hn hb').mpr ht
theorem norm_pow (a : GI) (k : ℕ) : N (a^k) = N a ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,N_unit.mpr isUnit_one]
  | succ k ih => rw [pow_succ,N_mul,ih,pow_succ]
theorem terminate (ha : 1 < N a) (hb : b ≠ 0) : ¬ a^(N b) ∣ b := by
  intro h
  have ht := N_dvd h
  rw [norm_pow] at ht
  exact (not_lt_of_ge (Nat.le_of_dvd (N_pos.mpr hb) ht)) (Nat.lt_pow_self ha)
theorem keep_label (hc : IsCoprime a (star a)) (hr : r ∈ marked n)
    (k : ℕ) (hk : ¬ a^k ∣ num r.1) :
    ∃ s ∈ keep n a, tag s = tag r := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hk
    exact (hk (one_dvd _)).elim
  | succ k ih =>
    by_cases he : Removable n a r
    · obtain ⟨t,rfl,ht⟩ := he
      have hd : ¬a^k ∣ num (scaleBy (star a) t).1 := by
        intro hh
        have h' := (show IsCoprime (a^k) (star a) from hc.pow_left).dvd_of_dvd_mul_left
          (show a^k ∣ star a * num t.1 from hh)
        apply hk
        rw [pow_succ']
        exact mul_dvd_mul_left a h'
      obtain ⟨s,hs,he⟩ := ih ht hd
      exact ⟨s,hs,by rw [he,scale_tag,scale_tag,N_star]⟩
    · exact ⟨r,mem_keep.mpr ⟨hr,he⟩,rfl⟩
theorem keep_image (hn : 0 < n) (hp : Chosen p) :
    (keep n (divisorAxis p)).image tag = labels n := by
  have ha := axis_norm hp
  obtain ⟨h₁,h₂⟩ := chosen_prime hp
  ext l
  change _ ↔ l ∈ (marked n).image tag
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,(mem_keep.mp hr).1,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact keep_label (coprime_conjugate h₁ h₂ ha) hr _
      (terminate (by rw [ha];exact h₁.one_lt) (num_left_ne (marked_ne hn hr)))
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight Inversion OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
variable {p d n : ℕ} {x y a b : GI} {r s t : Frame}
theorem rational_factor_pair (hp : p.Prime) (ha : N a = p) (hx : N x = p) :
    a ∣ x ∨ star a ∣ x := by
  apply factor_norm (prime_of_N (ha.symm ▸ hp))
  rw [hx,← ha,N_val]
  exact dvd_mul_right _ _
theorem opposite_pair (hp : p.Prime) (ha : N a = p)
    (hx : N x = p) (hy : N y = p) (hc : IsCoprime x y) :
    a ∣ x ∧ star a ∣ y ∨ a ∣ y ∧ star a ∣ x := by
  rcases rational_factor_pair hp ha hx with h₁|h₁ <;>
    rcases rational_factor_pair hp ha hy with h₂|h₂
  · exact (hp.ne_one (ha.symm.trans (N_unit.mpr (hc.isUnit_of_dvd' h₁ h₂)))).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · have he := N_unit.mpr (hc.isUnit_of_dvd' h₁ h₂)
    rw [N_star,ha] at he
    exact (hp.ne_one he).elim
theorem equal_factor (ha : 0 < N a) (hx : N x = N a) (hd : a ∣ x) :
    ∃ u, N u = 1 ∧ x = a*u := by
  obtain ⟨u,rfl⟩ := hd
  rw [N_mul] at hx
  exact ⟨u,Nat.eq_of_mul_eq_mul_left ha (hx.trans (mul_one _).symm),rfl⟩
theorem remove_opposite (hn : 0 < n) (ha : 0 < N a)
    (hx : N x = N a) (hy : N y = N a)
    (hd : a ∣ x) (hf : star a ∣ y) (hs : scaleBy y t ∈ marked n) :
    Removable n a (scaleBy x t) := by
  obtain ⟨u,hu,rfl⟩ := equal_factor ha hx hd
  obtain ⟨v,hv,rfl⟩ := equal_factor ((N_star _).symm ▸ ha : 0 < N (star a))
    (hy.trans (N_star _).symm) hf
  refine ⟨scaleBy u t,(scale_mul a u t).symm,?_⟩
  rw [mul_comm,← scale_mul,unit_marked hn hv] at hs
  rw [scale_mul,mul_comm,← scale_mul,unit_marked hn hu]
  exact hs
theorem common_label (hd : 0 < d) (hr : index r = d) (hs : index s = d)
    (he : tag r = tag s) :
    ∃ t x y, r = scaleBy x t ∧ s = scaleBy y t ∧ IsCoprime x y ∧ N x = N y ∧
      N x ∣ splitPart d := by
  have hi : index r ≠ 0 := by rw [hr];omega
  obtain ⟨t,x,y,rfl,rfl,hc⟩ := common_scale hi (ratio (hr.trans hs.symm) he hi)
  have h := index_factors (hr.trans hs.symm) hi
  have hm := divides_index (divides_self x t) hr
  have hu := common_split hc (Nat.pos_of_dvd_of_pos hm hd) h
  exact ⟨t,x,y,rfl,rfl,hc,h,(split_quotient hd hm hu).1⟩
theorem no_split_pair (hn : 0 < n) (hc : splitPart (2*n) = 1)
    (hr : r ∈ marked n) (hs : s ∈ marked n) (he : tag r = tag s) : Rotates r s := by
  obtain ⟨t,x,y,rfl,rfl,_,h,hf⟩ := common_label (by omega : 0 < 2*n)
    ((mem_marked hn).mp hr).2.1 ((mem_marked hn).mp hs).2.1 he
  rw [hc] at hf
  have hx := Nat.eq_one_of_dvd_one hf
  exact rotated_of_units hx (h.symm.trans hx) t
theorem rigid_keep (hn : 0 < n) (hp : Chosen p) (hc : splitPart (2*n) = p)
    (hr : r ∈ keep n (divisorAxis p)) (hs : s ∈ keep n (divisorAxis p))
    (he : tag r = tag s) : Rotates r s := by
  obtain ⟨hr,hr'⟩ := mem_keep.mp hr
  obtain ⟨hs,hs'⟩ := mem_keep.mp hs
  obtain ⟨t,x,y,rfl,rfl,hxy,h,hf⟩ := common_label (by omega : 0 < 2*n)
    ((mem_marked hn).mp hr).2.1 ((mem_marked hn).mp hs).2.1 he
  rw [hc] at hf
  have h₁ := (chosen_prime hp).1
  have ha := axis_norm hp
  rcases (Nat.dvd_prime h₁).mp hf with hx|hx
  · exact rotated_of_units hx (h.symm.trans hx) t
  have hy := h.symm.trans hx
  have hpos : 0 < N (divisorAxis p) := by rw [ha];exact h₁.pos
  rcases opposite_pair h₁ ha hx hy hxy with ⟨hd,hf⟩|⟨hd,hf⟩
  · exact (hr' (remove_opposite hn hpos (hx.trans ha.symm) (hy.trans ha.symm) hd hf hs)).elim
  · exact (hs' (remove_opposite hn hpos (hy.trans ha.symm) (hx.trans ha.symm) hd hf hr)).elim
end LatticeTriangles.Marks
end

section
namespace LatticeTriangles.Marks
open Finset Weight OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
variable {n : ℕ} {F : Finset Frame}
def Rigid (F : Finset Frame) : Prop := ∀ r ∈ F, ∀ s ∈ F, tag r = tag s → Rotates r s
theorem label_bounds (hn : ∀ r ∈ F, index r ≠ 0)
    (hu : ∀ a : GI, N a = 1 → ∀ r ∈ F, scaleBy a r ∈ F) :
    4 * (F.image tag).card ≤ F.card ∧ (Rigid F → F.card ≤ 4 * (F.image tag).card) := by
  have h (l : Label) (hl : l ∈ F.image tag) :
      4 ≤ (F.filter fun r => tag r = l).card ∧
        (Rigid F → (F.filter fun r => tag r = l).card ≤ 4) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    rw [← card_rotations (hn r hr)]
    constructor
    · apply card_le_card
      intro s hs
      have he := mem_rotations.mp hs
      refine mem_filter.mpr ⟨?_,(rotation_tag he).symm⟩
      obtain ⟨a,ha,rfl⟩ := he
      exact hu a ha _ hr
    · intro hc
      apply card_le_card
      intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_rotations.mpr (hc _ hr _ hs he.symm)
  have e : 4 * (F.image tag).card = ∑ _ ∈ F.image tag, (4:ℕ) := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [e,card_eq_sum_card_image tag F]
  exact ⟨sum_le_sum fun l hl => (h l hl).1,fun hc => sum_le_sum fun l hl => (h l hl).2 hc⟩
theorem split_selected (hn : 0 < n) (hc : clean (n/D n)) :
    splitPart (2*n) = D n := by
  obtain ⟨hd,hp⟩ := selection n
  have h : splitPart (D n) = D n := by
    rcases hp with he|he
    · rw [he];simp [splitPart]
    · obtain ⟨h₁,h₂⟩ := chosen_prime he
      rw [(at_prime h₁).1,if_pos h₂]
  have he := split_mul (Nat.pos_of_dvd_of_pos hd hn) (quotient_pos hn hd)
  rw [Nat.mul_div_cancel' hd,h,(split_one (quotient_pos hn hd)).mp hc,mul_one] at he
  rw [split_mul (by decide) hn,(at_prime Nat.prime_two).1,he]
  norm_num
theorem bound_by_polygon (hn : 0 < n) :
    (labels n).card ≤ U n ∧ (clean (n/D n) → U n ≤ (labels n).card) := by
  obtain ⟨hd,hp⟩ := selection n
  rcases hp with he|he
  · have h := label_bounds (F := marked n) (fun _ => marked_ne hn)
      (fun _ ha _ hr => (unit_marked hn ha).mpr hr)
    have hi : (marked n).image tag = labels n := rfl
    rw [hi,marked_card hn] at h
    rw [U,if_pos he,Nat.sub_zero]
    refine ⟨by omega,fun hc => ?_⟩
    have h' := h.2 (fun _ hr _ hs => no_split_pair hn ((split_selected hn hc).trans he) hr hs)
    omega
  · have hf := hd.trans (dvd_mul_left n 2)
    have h := label_bounds (F := keep n (divisorAxis (D n)))
      (fun _ hr => marked_ne hn (mem_keep.mp hr).1)
      (fun _ ha _ hr => unit_keep hn ha hr)
    rw [keep_image hn he,keep_count hn he hf] at h
    rw [U,if_neg (chosen_prime he).1.ne_one]
    refine ⟨by omega,fun hc => ?_⟩
    have h' := h.2 (fun _ hr _ hs => rigid_keep hn he (split_selected hn hc) hr hs)
    omega
theorem direction_estimate : DirectionEstimate := by
  intro n hn
  have he := exact_label_count hn
  rw [free_correction (by omega : 0 < n)] at he
  obtain ⟨hu,hl⟩ := bound_by_polygon (by omega : 0 < n)
  exact ⟨by omega,fun hc => by have := hl hc; omega⟩
end LatticeTriangles.Marks
namespace LatticeTriangles
open OMA.S_oeis_a372916
theorem records_of_sieve (hs : PreciseSieve) : RecordConjectures :=
  records_of_directions Marks.direction_estimate hs
end LatticeTriangles
end

section
namespace LatticeTriangles.Sieve
open LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
variable {m n L : ℕ}
theorem exactH (hn : 0 < n) (hc : clean (n/D n)) :
    H n = D n * mass (2*n/D n) := by
  have hd := Marks.split_selected hn hc
  have hp := Weight.parts (show 0 < 2*n by omega)
  rw [hd] at hp
  have he : 2*n/D n = Weight.core (2*n) := calc
    2*n/D n = (D n * Weight.core (2*n))/D n := congrArg (· / D n) hp.symm
    _ = _ := Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (Marks.selection n).1 hn)
  have h := (H_formula hn).2
  rw [hd,Weight.mass_sum] at h
  rw [he,mass]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_sum]
  exact h
def refined (n L : ℕ) : Bool :=
  let a := factors (2*n)
  let b := factors (2*n/D n)
  let c := factors (n^2)
  checkedInputs n a b && noSplits b && certified (n^2) c &&
    decide (top n a b + (blocks c).length < L + D n * value b)
theorem short_comparison (hm : m < n) (hu : n ≤ 5000000)
    (h : (acceptEarlier m L && refined n L) = true) : Earlier n := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := earlier_sound h.1
  have hs := h.2
  simp only [refined,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hs⟩ := hs
  have ht := (scores hu ha).2
  have hn : 0 < n := by omega
  rw [certified_count hc,certified_mass (inputs_ok ha).2,
    ← exactH hn (inputs_clean hn ha hb)] at hs
  exact ⟨m,h₁,hm,h₂,h₃,by omega⟩
set_option maxHeartbeats 1600000 in
theorem at189 : Earlier 189 :=
  short_comparison (m := 180) (L := 55544) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 1600000 in
theorem at315 : Earlier 315 :=
  short_comparison (m := 312) (L := 155524) (by decide) (by decide) (by decide +kernel)
theorem finish (h : Covers 96 5000000) : H2 := by
  intro n hn hu hd
  by_cases h₁ : n = 189
  · subst n
    exact at189
  by_cases h₂ : n = 315
  · subst n
    exact at315
  exact h n ⟨hn,hd,h₁,h₂⟩ (by omega) hu
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from96 : Covers 96 132 :=
  chain_sound [
    (108, 15000),
    (120, 19912),
    (126, 23610),
    (132, 28160)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from132 : Covers 132 168 :=
  chain_sound [
    (144, 29176),
    (156, 36201),
    (162, 37618),
    (168, 41909)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from168 : Covers 168 210 :=
  chain_sound [
    (180, 51216),
    (192, 55544),
    (198, 60016),
    (210, 66192)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from210 : Covers 210 240 :=
  chain_sound [
    (216, 74330),
    (228, 82168),
    (234, 83708),
    (240, 85464)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from240 : Covers 240 312 :=
  chain_sound [
    (252, 95780),
    (276, 120492),
    (288, 121452),
    (312, 145565)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from312 : Covers 312 378 :=
  chain_sound [
    (324, 155524),
    (336, 179633),
    (360, 207428),
    (378, 229316)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from378 : Covers 378 456 :=
  chain_sound [
    (396, 258876),
    (420, 283396),
    (432, 318608),
    (456, 332980)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from456 : Covers 456 540 :=
  chain_sound [
    (462, 345596),
    (480, 379384),
    (504, 385220),
    (540, 497144)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from540 : Covers 540 630 :=
  chain_sound [
    (576, 511536),
    (588, 582969),
    (624, 614092),
    (630, 630752)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from630 : Covers 630 720 :=
  chain_sound [
    (648, 723552),
    (660, 741861),
    (672, 749828),
    (720, 834200)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from720 : Covers 720 840 :=
  chain_sound [
    (756, 930426),
    (792, 1107788),
    (828, 1169380),
    (840, 1181860)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from840 : Covers 840 924 :=
  chain_sound [
    (864, 1314546),
    (882, 1339748),
    (912, 1395177),
    (924, 1402100)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from924 : Covers 924 1116 :=
  chain_sound [
    (990, 1624556),
    (1008, 1703326),
    (1080, 2015740),
    (1116, 2086465)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1116 : Covers 1116 1260 :=
  chain_sound [
    (1134, 2100499),
    (1176, 2320103),
    (1188, 2512310),
    (1260, 2585429)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block00 : Covers 96 1260 :=
  from96
    |>.trans from132
    |>.trans from168
    |>.trans from210
    |>.trans from240
    |>.trans from312
    |>.trans from378
    |>.trans from456
    |>.trans from540
    |>.trans from630
    |>.trans from720
    |>.trans from840
    |>.trans from924
    |>.trans from1116
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1260 : Covers 1260 1440 :=
  chain_sound [
    (1344, 3068980),
    (1368, 3317157),
    (1386, 3334242),
    (1440, 3663784)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1440 : Covers 1440 1656 :=
  chain_sound [
    (1512, 3711851),
    (1584, 4543517),
    (1638, 4714272),
    (1656, 4736356)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1656 : Covers 1656 1848 :=
  chain_sound [
    (1680, 4847525),
    (1728, 5295587),
    (1764, 5336400),
    (1848, 5938224)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1848 : Covers 1848 2160 :=
  chain_sound [
    (1932, 6668456),
    (1980, 6741498),
    (2016, 7247330),
    (2160, 8073775)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2160 : Covers 2160 2352 :=
  chain_sound [
    (2184, 8468527),
    (2232, 8573744),
    (2268, 8676701),
    (2352, 9939391)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2352 : Covers 2352 2520 :=
  chain_sound [
    (2376, 10196781),
    (2484, 10675293),
    (2508, 10791717),
    (2520, 10897730)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2520 : Covers 2520 2772 :=
  chain_sound [
    (2646, 12671189),
    (2688, 12751176),
    (2736, 13277385),
    (2772, 13536297)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2772 : Covers 2772 3276 :=
  chain_sound [
    (3024, 15693626),
    (3168, 18442683),
    (3192, 18920632),
    (3276, 19090586)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3276 : Covers 3276 3696 :=
  chain_sound [
    (3360, 20217927),
    (3456, 21245021),
    (3528, 21295077),
    (3696, 24458902)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3696 : Covers 3696 4158 :=
  chain_sound [
    (3780, 26999157),
    (3960, 28269212),
    (4032, 29837944),
    (4158, 32301794)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4158 : Covers 4158 4536 :=
  chain_sound [
    (4320, 33678349),
    (4368, 34103228),
    (4410, 34811522),
    (4536, 35543359)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4536 : Covers 4536 5040 :=
  chain_sound [
    (4620, 41059101),
    (4752, 41409277),
    (4788, 43347794),
    (5040, 45068593)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from5040 : Covers 5040 5940 :=
  chain_sound [
    (5292, 51446904),
    (5544, 54632540),
    (5796, 64818785),
    (5940, 65544056)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from5940 : Covers 5940 6468 :=
  chain_sound [
    (6048, 66535127),
    (6336, 74286509),
    (6384, 76030221),
    (6468, 77654672)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block01 : Covers 1260 6468 :=
  from1260
    |>.trans from1440
    |>.trans from1656
    |>.trans from1848
    |>.trans from2160
    |>.trans from2352
    |>.trans from2520
    |>.trans from2772
    |>.trans from3276
    |>.trans from3696
    |>.trans from4158
    |>.trans from4536
    |>.trans from5040
    |>.trans from5940
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from6468 : Covers 6468 6930 :=
  chain_sound [
    (6552, 80088160),
    (6720, 83665828),
    (6804, 85245886),
    (6930, 89690321)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from6930 : Covers 6930 7812 :=
  chain_sound [
    (7056, 94172973),
    (7392, 99473317),
    (7560, 108757077),
    (7812, 116631298)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from7812 : Covers 7812 8820 :=
  chain_sound [
    (7920, 117636073),
    (8064, 121205382),
    (8316, 129353407),
    (8820, 144502607)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from8820 : Covers 8820 9576 :=
  chain_sound [
    (9072, 152371367),
    (9240, 166952049),
    (9504, 171095578),
    (9576, 174825959)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from9576 : Covers 9576 11088 :=
  chain_sound [
    (9828, 186213802),
    (10080, 186621158),
    (10584, 207046046),
    (11088, 225734936)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from11088 : Covers 11088 12474 :=
  chain_sound [
    (11592, 263284057),
    (11880, 270810110),
    (12096, 274905773),
    (12474, 298099852)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from12474 : Covers 12474 13440 :=
  chain_sound [
    (12768, 306032071),
    (12936, 313391133),
    (13104, 331171297),
    (13440, 340137082)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from13440 : Covers 13440 14784 :=
  chain_sound [
    (13608, 341997193),
    (13860, 370892090),
    (14364, 403626193),
    (14784, 416209639)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from14784 : Covers 14784 15840 :=
  chain_sound [
    (15048, 437036125),
    (15120, 439611942),
    (15624, 474461317),
    (15840, 486722326)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from15840 : Covers 15840 17388 :=
  chain_sound [
    (15876, 488397359),
    (16128, 495918573),
    (16632, 518210289),
    (17388, 597752743)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from17388 : Covers 17388 18480 :=
  chain_sound [
    (17556, 605189741),
    (17640, 611062544),
    (18144, 630498708),
    (18480, 673828358)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from18480 : Covers 18480 20160 :=
  chain_sound [
    (19008, 695958232),
    (19152, 702783467),
    (19404, 758035215),
    (20160, 781758699)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from20160 : Covers 20160 22176 :=
  chain_sound [
    (20790, 832337195),
    (21168, 870063465),
    (21672, 918781560),
    (22176, 928396043)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from22176 : Covers 22176 23940 :=
  chain_sound [
    (23184, 1061824271),
    (23688, 1101640644),
    (23760, 1107485280),
    (23940, 1119056444)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block02 : Covers 6468 23940 :=
  from6468
    |>.trans from6930
    |>.trans from7812
    |>.trans from8820
    |>.trans from9576
    |>.trans from11088
    |>.trans from12474
    |>.trans from13440
    |>.trans from14784
    |>.trans from15840
    |>.trans from17388
    |>.trans from18480
    |>.trans from20160
    |>.trans from22176
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from23940 : Covers 23940 25872 :=
  chain_sound [
    (24192, 1163013218),
    (24696, 1195576512),
    (24948, 1202432716),
    (25872, 1313193225)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from25872 : Covers 25872 27216 :=
  chain_sound [
    (26208, 1347591662),
    (26334, 1372443905),
    (26460, 1390363549),
    (27216, 1409840688)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from27216 : Covers 27216 30096 :=
  chain_sound [
    (27720, 1509147499),
    (28728, 1670466438),
    (29568, 1721765668),
    (30096, 1753672076)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from30096 : Covers 30096 32256 :=
  chain_sound [
    (30240, 1788600637),
    (31248, 1914755608),
    (31752, 1980739778),
    (32256, 2052021677)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from32256 : Covers 32256 35280 :=
  chain_sound [
    (33264, 2076117576),
    (34776, 2432042135),
    (35112, 2503118498),
    (35280, 2527344294)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from35280 : Covers 35280 38016 :=
  chain_sound [
    (36036, 2567320584),
    (36288, 2675975296),
    (36960, 2708426951),
    (38016, 2808927048)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from38016 : Covers 38016 41580 :=
  chain_sound [
    (38304, 2819298862),
    (38808, 3059652949),
    (40320, 3234605847),
    (41580, 3340764857)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from41580 : Covers 41580 46368 :=
  chain_sound [
    (43092, 3733179752),
    (44352, 3784252596),
    (45360, 4268510776),
    (46368, 4313056229)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from46368 : Covers 46368 47880 :=
  chain_sound [
    (46872, 4446484508),
    (47376, 4500962266),
    (47520, 4507824144),
    (47880, 4517582976)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from47880 : Covers 47880 52164 :=
  chain_sound [
    (49392, 4814178941),
    (49896, 4895047305),
    (51744, 5434072817),
    (52164, 5438706483)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from52164 : Covers 52164 55440 :=
  chain_sound [
    (52416, 5500540537),
    (52668, 5518600035),
    (54432, 5965502571),
    (55440, 6091474466)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from55440 : Covers 55440 60984 :=
  chain_sound [
    (57456, 6799126277),
    (58212, 7007904316),
    (60480, 7227224598),
    (60984, 7700167425)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from60984 : Covers 60984 63756 :=
  chain_sound [
    (62370, 7912909092),
    (62496, 7913580969),
    (63504, 7994950547),
    (63756, 8350087760)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from63756 : Covers 63756 70560 :=
  chain_sound [
    (66528, 8669236918),
    (69552, 9815836493),
    (70224, 10184323596),
    (70560, 10282798976)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block03 : Covers 23940 70560 :=
  from23940
    |>.trans from25872
    |>.trans from27216
    |>.trans from30096
    |>.trans from32256
    |>.trans from35280
    |>.trans from38016
    |>.trans from41580
    |>.trans from46368
    |>.trans from47880
    |>.trans from52164
    |>.trans from55440
    |>.trans from60984
    |>.trans from63756
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from70560 : Covers 70560 74844 :=
  chain_sound [
    (71820, 10363716434),
    (72072, 10760354194),
    (73920, 11073598981),
    (74844, 11297758052)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from74844 : Covers 74844 81144 :=
  chain_sound [
    (76608, 11873418078),
    (77616, 12298672275),
    (80640, 13159927452),
    (81144, 13395164815)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from81144 : Covers 81144 86184 :=
  chain_sound [
    (81648, 13542913814),
    (83160, 13617440281),
    (85932, 15449605438),
    (86184, 15583911919)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from86184 : Covers 86184 91476 :=
  chain_sound [
    (87780, 15655864161),
    (88704, 15789338246),
    (90720, 17124075559),
    (91476, 17413001781)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from91476 : Covers 91476 95634 :=
  chain_sound [
    (92736, 17678480943),
    (93744, 17871939588),
    (95256, 18311783011),
    (95634, 18552682587)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from95634 : Covers 95634 104328 :=
  chain_sound [
    (95760, 18678754916),
    (97020, 19595214549),
    (99792, 20206298879),
    (104328, 22106913314)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from104328 : Covers 104328 110880 :=
  chain_sound [
    (105336, 22752678023),
    (108108, 24676349646),
    (110124, 24740998820),
    (110880, 24974600041)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from110880 : Covers 110880 120960 :=
  chain_sound [
    (114912, 27443051686),
    (115920, 28282966267),
    (116424, 28474667294),
    (120960, 29898268857)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from120960 : Covers 120960 131670 :=
  chain_sound [
    (121968, 30901805544),
    (124740, 32189174530),
    (127512, 33950612600),
    (131670, 35858106059)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from131670 : Covers 131670 141120 :=
  chain_sound [
    (133056, 35945738349),
    (139104, 39454622523),
    (140448, 41097874918),
    (141120, 41492437258)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from141120 : Covers 141120 149688 :=
  chain_sound [
    (143640, 41671839541),
    (144144, 44525502605),
    (147840, 45049250605),
    (149688, 45337967516)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from149688 : Covers 149688 163548 :=
  chain_sound [
    (152460, 49115889176),
    (155232, 49437074048),
    (158004, 53098273030),
    (163548, 55132315361)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from163548 : Covers 163548 174636 :=
  chain_sound [
    (166320, 55659110812),
    (171864, 62871326531),
    (173880, 64461487986),
    (174636, 64705093893)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from174636 : Covers 174636 187488 :=
  chain_sound [
    (177408, 65679820080),
    (181440, 68621073946),
    (182952, 70009807296),
    (187488, 73129833433)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block04 : Covers 70560 187488 :=
  from70560
    |>.trans from74844
    |>.trans from81144
    |>.trans from86184
    |>.trans from91476
    |>.trans from95634
    |>.trans from104328
    |>.trans from110880
    |>.trans from120960
    |>.trans from131670
    |>.trans from141120
    |>.trans from149688
    |>.trans from163548
    |>.trans from174636
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from187488 : Covers 187488 199584 :=
  chain_sound [
    (190512, 73886002658),
    (191268, 75461058662),
    (194040, 80110565707),
    (199584, 83606745870)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from199584 : Covers 199584 220248 :=
  chain_sound [
    (208656, 89200084825),
    (210672, 92540208159),
    (216216, 100370295978),
    (220248, 102352109202)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from220248 : Covers 220248 232848 :=
  chain_sound [
    (221760, 103285691175),
    (229824, 110331692741),
    (231840, 113657320018),
    (232848, 114919228907)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from232848 : Covers 232848 243936 :=
  chain_sound [
    (238392, 121611783117),
    (241920, 122986440833),
    (243432, 123856344758),
    (243936, 125146806400)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from243936 : Covers 243936 263340 :=
  chain_sound [
    (249480, 129865492247),
    (255024, 140462812886),
    (260568, 145833715597),
    (263340, 146660324397)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from263340 : Covers 263340 278208 :=
  chain_sound [
    (266112, 154179382317),
    (271656, 158243018859),
    (274428, 159274961064),
    (278208, 160629870631)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from278208 : Covers 278208 285516 :=
  chain_sound [
    (280896, 165140391939),
    (282240, 166731102436),
    (284256, 167176380780),
    (285516, 168091733968)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from285516 : Covers 285516 291060 :=
  chain_sound [
    (286440, 168515664946),
    (287280, 170684901565),
    (288288, 181152857074),
    (291060, 181766669959)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from291060 : Covers 291060 316008 :=
  chain_sound [
    (299376, 186819358886),
    (304920, 199753612606),
    (310464, 204522941473),
    (316008, 213370612812)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from316008 : Covers 316008 343728 :=
  chain_sound [
    (327096, 228011289393),
    (330372, 230181683636),
    (332640, 230742687319),
    (343728, 253713552762)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from343728 : Covers 343728 362880 :=
  chain_sound [
    (347760, 262149812191),
    (349272, 263219670454),
    (354816, 271628807607),
    (362880, 274790673892)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from362880 : Covers 362880 382536 :=
  chain_sound [
    (365904, 280839913882),
    (368676, 297406580978),
    (374220, 298142088832),
    (382536, 306885431955)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from382536 : Covers 382536 421344 :=
  chain_sound [
    (388080, 331289275277),
    (399168, 340111716398),
    (417312, 358421764954),
    (421344, 373300516327)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from421344 : Covers 421344 457380 :=
  chain_sound [
    (432432, 404890985436),
    (440496, 416288847845),
    (443520, 420017756547),
    (457380, 442567443347)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block05 : Covers 187488 457380 :=
  from187488
    |>.trans from199584
    |>.trans from220248
    |>.trans from232848
    |>.trans from243936
    |>.trans from263340
    |>.trans from278208
    |>.trans from285516
    |>.trans from291060
    |>.trans from316008
    |>.trans from343728
    |>.trans from362880
    |>.trans from382536
    |>.trans from421344
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from457380 : Covers 457380 486864 :=
  chain_sound [
    (463680, 456937162494),
    (465696, 461847524177),
    (474012, 490573143253),
    (486864, 500805326762)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from486864 : Covers 486864 510048 :=
  chain_sound [
    (487872, 508904390484),
    (497952, 521774461478),
    (498960, 523571365230),
    (510048, 571348863474)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from510048 : Covers 510048 543312 :=
  chain_sound [
    (515592, 588253291214),
    (521136, 595502584149),
    (526680, 596373567228),
    (543312, 637707720587)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from543312 : Covers 543312 568512 :=
  chain_sound [
    (548856, 647669036387),
    (561792, 664230987914),
    (562464, 668556742863),
    (568512, 671001324896)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from568512 : Covers 568512 582120 :=
  chain_sound [
    (571032, 675296097651),
    (573804, 696806276200),
    (574560, 727603485917),
    (582120, 730881271604)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from582120 : Covers 582120 632016 :=
  chain_sound [
    (598752, 772676395006),
    (609840, 805731235091),
    (620928, 831819897732),
    (632016, 855557788943)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from632016 : Covers 632016 665280 :=
  chain_sound [
    (648648, 927197298924),
    (654192, 929796301074),
    (660744, 935941907183),
    (665280, 954076754330)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from665280 : Covers 665280 698544 :=
  chain_sound [
    (684684, 1019588792902),
    (687456, 1020531832266),
    (695520, 1057364024625),
    (698544, 1061906723935)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from698544 : Covers 698544 737352 :=
  chain_sound [
    (715176, 1104503011224),
    (730296, 1136013076794),
    (731808, 1136514354965),
    (737352, 1199567861932)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from737352 : Covers 737352 790020 :=
  chain_sound [
    (748440, 1232755549014),
    (765072, 1269155009803),
    (776160, 1347064201206),
    (790020, 1372054177461)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from790020 : Covers 790020 834372 :=
  chain_sound [
    (798336, 1424643609555),
    (814968, 1437113318770),
    (828828, 1471157020225),
    (834372, 1482657306545)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from834372 : Covers 834372 864864 :=
  chain_sound [
    (834624, 1485212503878),
    (842688, 1499624720206),
    (859320, 1626605991098),
    (864864, 1665560478671)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from864864 : Covers 864864 898128 :=
  chain_sound [
    (873180, 1679212012401),
    (887040, 1697116484460),
    (892584, 1773062468282),
    (898128, 1790946428901)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from898128 : Covers 898128 975744 :=
  chain_sound [
    (914760, 1800715984115),
    (931392, 1889599590222),
    (948024, 1970790302298),
    (975744, 2070684753207)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block06 : Covers 457380 975744 :=
  from457380
    |>.trans from486864
    |>.trans from510048
    |>.trans from543312
    |>.trans from568512
    |>.trans from582120
    |>.trans from632016
    |>.trans from665280
    |>.trans from698544
    |>.trans from737352
    |>.trans from790020
    |>.trans from834372
    |>.trans from864864
    |>.trans from898128
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from975744 : Covers 975744 1031184 :=
  chain_sound [
    (981288, 2091911867414),
    (997920, 2125902319226),
    (1020096, 2304794998176),
    (1031184, 2363119971560)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1031184 : Covers 1031184 1097712 :=
  chain_sound [
    (1047816, 2421228895436),
    (1053360, 2452996555902),
    (1086624, 2593323913830),
    (1097712, 2612040771508)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1097712 : Covers 1097712 1147608 :=
  chain_sound [
    (1106028, 2700589972624),
    (1122660, 2753551838843),
    (1142064, 2767028495950),
    (1147608, 2832906224094)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1147608 : Covers 1147608 1197504 :=
  chain_sound [
    (1158696, 3008283335429),
    (1164240, 3014134965171),
    (1191960, 3142121825231),
    (1197504, 3177429514106)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1197504 : Covers 1197504 1264032 :=
  chain_sound [
    (1211364, 3236674418103),
    (1219680, 3301705218362),
    (1241856, 3355155982450),
    (1264032, 3426688899889)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1264032 : Covers 1264032 1313928 :=
  chain_sound [
    (1275120, 3739492814201),
    (1297296, 3767682861945),
    (1302840, 3780574481695),
    (1313928, 3788933677810)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1313928 : Covers 1313928 1369368 :=
  chain_sound [
    (1321488, 3795882110998),
    (1330560, 3878986336360),
    (1358280, 4088398780079),
    (1369368, 4114853407055)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1369368 : Covers 1369368 1422036 :=
  chain_sound [
    (1374912, 4219569800269),
    (1391040, 4247347743972),
    (1397088, 4266236440642),
    (1422036, 4454404282107)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1422036 : Covers 1422036 1474704 :=
  chain_sound [
    (1430352, 4522149609991),
    (1460592, 4618589947931),
    (1463616, 4620544639693),
    (1474704, 4818540632774)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1474704 : Covers 1474704 1580040 :=
  chain_sound [
    (1496880, 5011940852921),
    (1530144, 5160612775862),
    (1552320, 5432611399099),
    (1580040, 5512262435693)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1580040 : Covers 1580040 1668744 :=
  chain_sound [
    (1629936, 5890823062588),
    (1646568, 5981027110242),
    (1657656, 5997372841601),
    (1668744, 6130082309515)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1668744 : Covers 1668744 1774080 :=
  chain_sound [
    (1685376, 6140164120559),
    (1718640, 6521016605226),
    (1746360, 6772189655255),
    (1774080, 7017203769558)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1774080 : Covers 1774080 1843380 :=
  chain_sound [
    (1785168, 7098573606284),
    (1823976, 7281041586525),
    (1829520, 7321686179775),
    (1843380, 7683035011354)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1843380 : Covers 1843380 1962576 :=
  chain_sound [
    (1862784, 7701695361103),
    (1896048, 7900718740132),
    (1912680, 8418430947175),
    (1962576, 8558238209346)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block07 : Covers 975744 1962576 :=
  from975744
    |>.trans from1031184
    |>.trans from1097712
    |>.trans from1147608
    |>.trans from1197504
    |>.trans from1264032
    |>.trans from1313928
    |>.trans from1369368
    |>.trans from1422036
    |>.trans from1474704
    |>.trans from1580040
    |>.trans from1668744
    |>.trans from1774080
    |>.trans from1843380
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from1962576 : Covers 1962576 2062368 :=
  chain_sound [
    (1982232, 8642589159056),
    (1995840, 8661975147369),
    (2040192, 9259127361799),
    (2062368, 9473309104878)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2062368 : Covers 2062368 2189880 :=
  chain_sound [
    (2095632, 9764083801343),
    (2106720, 9972378905029),
    (2173248, 10459385892909),
    (2189880, 10491549809213)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2189880 : Covers 2189880 2289672 :=
  chain_sound [
    (2195424, 10617306362320),
    (2212056, 10890430174874),
    (2245320, 11383651433926),
    (2289672, 11440210409026)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2289672 : Covers 2289672 2370060 :=
  chain_sound [
    (2295216, 11489625391252),
    (2317392, 12229754406802),
    (2328480, 12253401649124),
    (2370060, 12672541027038)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2370060 : Covers 2370060 2483712 :=
  chain_sound [
    (2395008, 12936620400572),
    (2406096, 12974919291785),
    (2422728, 13086061074679),
    (2483712, 13649515140357)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2483712 : Covers 2483712 2577960 :=
  chain_sound [
    (2511432, 13716337172032),
    (2528064, 13788025380936),
    (2550240, 15020311982596),
    (2577960, 15195103038027)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2577960 : Covers 2577960 2661120 :=
  chain_sound [
    (2605680, 15382374965360),
    (2627856, 15404392758480),
    (2642976, 15430968069076),
    (2661120, 15642237005447)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2661120 : Covers 2661120 2744280 :=
  chain_sound [
    (2677752, 16375035072412),
    (2716560, 16537303898049),
    (2738736, 16729332270523),
    (2744280, 17154605681381)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2744280 : Covers 2744280 2896740 :=
  chain_sound [
    (2794176, 17157118222827),
    (2844072, 17891440500472),
    (2869020, 18694685177919),
    (2896740, 18793801011089)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from2896740 : Covers 2896740 3060288 :=
  chain_sound [
    (2927232, 18830301411191),
    (2949408, 19315584156119),
    (2993760, 20210685718335),
    (3060288, 20812120557904)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3060288 : Covers 3060288 3160080 :=
  chain_sound [
    (3093552, 21820286813175),
    (3104640, 21980002494279),
    (3126816, 22098725795885),
    (3160080, 22208047330939)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3160080 : Covers 3160080 3315312 :=
  chain_sound [
    (3259872, 23950263920360),
    (3265416, 24117996091061),
    (3303720, 24531568281445),
    (3315312, 24643317135089)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3315312 : Covers 3315312 3437280 :=
  chain_sound [
    (3318084, 24920917124953),
    (3370752, 24996519347182),
    (3426192, 26114449221203),
    (3437280, 26156108176165)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3437280 : Covers 3437280 3609144 :=
  chain_sound [
    (3476088, 27310588237098),
    (3492720, 27830389163557),
    (3570336, 28528836919938),
    (3609144, 29360124471164)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block08 : Covers 1962576 3609144 :=
  from1962576
    |>.trans from2062368
    |>.trans from2189880
    |>.trans from2289672
    |>.trans from2370060
    |>.trans from2483712
    |>.trans from2577960
    |>.trans from2661120
    |>.trans from2744280
    |>.trans from2896740
    |>.trans from3060288
    |>.trans from3160080
    |>.trans from3315312
    |>.trans from3437280
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles.Sieve
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3609144 : Covers 3609144 3781008 :=
  chain_sound [
    (3634092, 29721564929053),
    (3659040, 30485550597645),
    (3686760, 30983471539983),
    (3781008, 31840795787379)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3781008 : Covers 3781008 3952872 :=
  chain_sound [
    (3792096, 31991745044460),
    (3825360, 33946851737334),
    (3908520, 34793644249558),
    (3952872, 34988083132641)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from3952872 : Covers 3952872 4124736 :=
  chain_sound [
    (3991680, 35636939921118),
    (4074840, 37118755546650),
    (4108104, 37997308383410),
    (4124736, 38962940117322)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4124736 : Covers 4124736 4346496 :=
  chain_sound [
    (4191264, 39216192169749),
    (4207896, 40212003668391),
    (4213440, 40429147730419),
    (4346496, 42012811812433)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4346496 : Covers 4346496 4404960 :=
  chain_sound [
    (4357584, 42054284179796),
    (4379760, 42224819464153),
    (4390848, 43161842655865),
    (4404960, 43739493812220)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4404960 : Covers 4404960 4590432 :=
  chain_sound [
    (4424112, 43752309072027),
    (4490640, 46276001244812),
    (4529448, 46508039534839),
    (4590432, 46791369904008)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4590432 : Covers 4590432 4845456 :=
  chain_sound [
    (4634784, 49314541974827),
    (4656960, 49409211369103),
    (4740120, 50901683585021),
    (4845456, 53482059577544)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem from4845456 : Covers 4845456 5000000 :=
  chain_sound [
    (4950792, 55486104071152),
    (4972968, 55794466264605),
    (5000000, 56601802276018)] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem block09 : Covers 3609144 5000000 :=
  from3609144
    |>.trans from3781008
    |>.trans from3952872
    |>.trans from4124736
    |>.trans from4346496
    |>.trans from4404960
    |>.trans from4590432
    |>.trans from4845456
end LatticeTriangles.Sieve
end

section
namespace LatticeTriangles
open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1_H2_R1
namespace Sieve
theorem all_intervals : Covers 96 5000000 :=
  block00
    |>.trans block01
    |>.trans block02
    |>.trans block03
    |>.trans block04
    |>.trans block05
    |>.trans block06
    |>.trans block07
    |>.trans block08
    |>.trans block09
end Sieve
theorem area_estimate : ∃ A : ℕ → ℝ, Weight.Admissible A ∧ MarkedEstimate A := by
  exact ⟨Squares.splitArea,Squares.splitArea_admissible,Marks.marked_estimate⟩
theorem geometry : H1 := by
  exact original_geometry Marks.direction_estimate
theorem finite_sieve : H2 := by
  exact Sieve.finish Sieve.all_intervals
theorem precise_sieve : PreciseSieve := by
  exact precise_of_old finite_sieve
theorem uniform_estimate : H3 := by
  exact uniform_of_marked Squares.splitArea_admissible Marks.marked_estimate
theorem strict_comparison : StrictComparison := by
  exact precise_strict Marks.direction_estimate precise_sieve uniform_estimate
theorem record_conjectures : RecordConjectures := by
  exact original_of_strict strict_comparison
theorem record_tail : ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  exact OMA.R_oeis_a372916_R1.tail_iff.mp record_conjectures
open scoped Classical
theorem indexed_records :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  exact indexed_iff.mp record_conjectures
end LatticeTriangles
end


theorem OMA.solution : type_of% @OMA.S_oeis_a372916.main :=
  LatticeTriangles.record_conjectures
