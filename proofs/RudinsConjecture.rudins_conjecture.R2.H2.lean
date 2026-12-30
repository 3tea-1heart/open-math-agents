import OMAReductions.R_RudinsConjecture_rudins_conjecture_R2

/-!
由整数 abc 的有限例外估计导出 Rudin 界。
改编自 Alexey Kravatskiy 的 RudinABC 形式化（预印本 arXiv:2611.37753）。
https://github.com/alexlegeartis/RudinConjecture/tree/d914ac1eac6ae511e6a06e571e1b433faf36bc7d/lean/RudinABC
合并依赖，使用题库中的 Q、IsNontrivial 和 Qmax，只使用固定指数 5/4。
-/

-- RudinABC/Statements.lean
section
/- # Statement-level adapters (preprint §1 and DeepMind Qmax) -/

namespace RudinABC

/-- All indices of square terms in the integer progression, including zero if it occurs. -/
noncomputable def squareIndices (N : ℕ) (q a : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun n => IsSquare (q * (n : ℤ) + a)

/-- The count in the preprint for all signed starting terms and nonzero differences. -/
noncomputable def QZ (N : ℕ) (q a : ℤ) : ℕ := (squareIndices N q a).card

/-- The actual uniform conclusion of the integer progression argument. -/
def UniformIntegerRudin : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (q a : ℤ), q ≠ 0 →
    (QZ N q a : ℝ) ≤ C * Real.sqrt (N : ℝ)

theorem mem_squareIndices (N n : ℕ) (q a : ℤ) :
    n ∈ squareIndices N q a ↔ n < N ∧ IsSquare (q*(n : ℤ) + a) := by
  classical
  simp [squareIndices]

theorem QZ_le_length (N : ℕ) (q a : ℤ) : QZ N q a ≤ N := by
  classical
  unfold QZ squareIndices
  simpa using Finset.card_filter_le (s := Finset.range N) (p := fun n => IsSquare (q*(n:ℤ) + a))

theorem isSquare_intNatCast_iff (m : ℕ) : IsSquare (m : ℤ) ↔ IsSquare m := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.natAbs, ?_⟩
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using (congrArg Int.natAbs hx)
  · rintro ⟨x, hx⟩
    exact ⟨(x : ℤ), by exact_mod_cast hx⟩

open RudinsConjecture

theorem count_eq_integer (N q a : ℕ) : Q N q a = QZ N (q : ℤ) (a : ℤ) := by
  have hset :
      {n : ℕ | n < N ∧ IsSquare (q * n + a)} = ↑(squareIndices N (q : ℤ) (a : ℤ)) := by
    ext n
    change (n < N ∧ IsSquare (q*n+a)) ↔ n ∈ squareIndices N (q : ℤ) (a : ℤ)
    rw [mem_squareIndices, ← Int.natCast_mul, ← Int.natCast_add, isSquare_intNatCast_iff]
  change ({n : ℕ | n < N ∧ IsSquare (q*n+a)}).ncard =
    (squareIndices N (q : ℤ) (a : ℤ)).card
  rw [hset, Set.ncard_coe_finset]

theorem Qmax_attained (N : ℕ) : ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = Qmax N := by
  let S : Set ℕ := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}
  have hne : S.Nonempty := ⟨Q N 24 1, 24, 1, by unfold IsNontrivial; decide, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨N, ?_⟩
    intro m hm
    obtain ⟨q,a,_,rfl⟩ := hm
    simpa only [count_eq_integer] using QZ_le_length N (q : ℤ) (a : ℤ)
  exact Nat.sSup_mem hne hbd

end RudinABC
end

-- RudinABC/Normalize.lean
section
/- # Exact normalization of all signed integer progressions (preprint §2) -/

namespace RudinABC

/-- Reversal on the length-`N` window; valid also when `N=0`. -/
theorem reverse_QZ (N : ℕ) (q a : ℤ) :
    QZ N (-q) (a + q*((N:ℤ)-1)) = QZ N q a := by
  classical
  unfold QZ
  let r := fun n : ℕ => N-1-n
  have hlt (n : ℕ) (hn : n < N) : r n < N := by dsimp [r]; omega
  have hrt (n : ℕ) (hn : n < N) : ((r n : ℕ) : ℤ) = (N:ℤ)-1-(n:ℤ) := by
    dsimp [r]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hii (n : ℕ) (hn : n < N) : r (r n) = n := by dsimp [r]; omega
  refine Finset.card_bij' (fun n _ => r n) (fun n _ => r n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_squareIndices] at hn ⊢
    refine ⟨hlt n hn.1, ?_⟩
    rw [hrt n hn.1, show q*((N:ℤ)-1-(n:ℤ))+a = (-q)*(n:ℤ)+(a+q*((N:ℤ)-1)) by ring]
    exact hn.2
  · intro n hn
    rw [mem_squareIndices] at hn ⊢
    refine ⟨hlt n hn.1, ?_⟩
    rw [hrt n hn.1, show (-q)*((N:ℤ)-1-(n:ℤ))+(a+q*((N:ℤ)-1)) = q*(n:ℤ)+a by ring]
    exact hn.2
  · intro n hn
    exact hii n ((mem_squareIndices _ _ _ _).1 hn).1
  · intro n hn
    exact hii n ((mem_squareIndices _ _ _ _).1 hn).1

/-- When `b² g u` is a square and `g` is squarefree, its root is a multiple
of `b g` and `u = g v²`. Conversely this condition gives a square. -/
theorem isSquare_sq_mul_squarefree_iff {b g : ℕ} (hb : 0 < b)
    (hg : Squarefree g) (u : ℤ) :
    IsSquare ((b : ℤ)^2*(g : ℤ)*u) ↔ ∃ v : ℤ, u = (g : ℤ)*v^2 := by
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne_zero
  constructor
  · rintro ⟨x,hx⟩
    have hbd : (b:ℤ)^2 ∣ x^2 := by refine ⟨(g:ℤ)*u, ?_⟩; simpa only [pow_two, mul_assoc] using hx.symm
    obtain ⟨y,hy⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hbd
    have hu : (g:ℤ)*u = y^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hb0)
      calc
        _ = x*x := by simpa only [mul_assoc] using hx
        _ = _ := by rw [hy]; ring
    have hgd : g ∣ y.natAbs^2 := by
      have hh : (g:ℤ) ∣ y^2 := ⟨u, hu.symm⟩
      simpa only [Int.natAbs_pow] using Int.natCast_dvd.1 hh
    obtain ⟨v,hv⟩ := Int.natCast_dvd.2 ((hg.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hgd)
    refine ⟨v, mul_left_cancel₀ hg0 ?_⟩
    rw [hu, hv]
    ring
  · rintro ⟨v,hv⟩
    exact ⟨(b:ℤ)*(g:ℤ)*v, by rw [hv]; ring⟩

/-- Removes the gcd by restricting to the exact residue class of square
indices and then dividing all terms by `(b g)²`. The number of terms can
decrease, but the number of squares is unchanged. -/
theorem normalize_positive (N : ℕ) (q a : ℤ) (hq : 0 < q)
    (hne : (squareIndices N q a).Nonempty) :
    ∃ L : ℕ, ∃ Q A₀ : ℤ, L ≤ N ∧ 0 < Q ∧ IsCoprime A₀ Q ∧ QZ N q a = QZ L Q A₀ := by
  classical
  have hG : 0 < Int.gcd a q := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hq.ne (Int.gcd_eq_zero_iff.mp he).2.symm
  obtain ⟨A,Q,hcop,ha,hqeq⟩ := Int.exists_gcd_one hG
  have hcop' := Int.isCoprime_iff_gcd_eq_one.2 hcop
  obtain ⟨g,b,hg,hb,hGb,hgSq⟩ := Nat.sq_mul_squarefree_of_pos hG
  have hGc : (Int.gcd a q : ℤ) = (b:ℤ)^2*(g:ℤ) := by exact_mod_cast hGb.symm
  have hQ : 0 < Q := by
    rw [hqeq] at hq
    have hp : 0 < (Int.gcd a q : ℤ) := by exact_mod_cast hG
    exact ((mul_pos_iff.mp hq).resolve_right (fun h => (not_lt_of_ge hp.le) h.2)).1
  obtain ⟨n₁,hn₁⟩ := hne
  rw [mem_squareIndices] at hn₁
  have hsq (n : ℕ) :
      IsSquare (q*(n:ℤ)+a) ↔ ∃ v : ℤ, A+Q*(n:ℤ) = (g:ℤ)*v^2 := by
    have ha' : a = A*((b:ℤ)^2*(g:ℤ)) := ha.trans (congrArg (fun h : ℤ => A*h) hGc)
    have hq' : q = Q*((b:ℤ)^2*(g:ℤ)) := hqeq.trans (congrArg (fun h : ℤ => Q*h) hGc)
    rw [show q*(n:ℤ)+a = (b:ℤ)^2*(g:ℤ)*(A+Q*(n:ℤ)) by rw [ha',hq']; ring]
    exact isSquare_sq_mul_squarefree_iff hb hgSq _
  obtain ⟨v₁,hv₁⟩ := (hsq n₁).1 hn₁.2
  let n₀ := n₁ % g
  let A₀ : ℤ := v₁^2 - Q*((n₁/g:ℕ):ℤ)
  have hn₀ : n₀ < N := (Nat.mod_le _ _).trans_lt hn₁.1
  have hm₀ : n₀ < g := Nat.mod_lt _ hg
  have hdec (n : ℕ) : n % g + g*(n/g) = n := Nat.mod_add_div n g
  have hbase : A+Q*(n₀:ℤ) = (g:ℤ)*A₀ := by
    have hh : ((n₀:ℕ):ℤ) + (g:ℤ)*((n₁/g:ℕ):ℤ) = (n₁:ℤ) := by exact_mod_cast (hdec n₁)
    unfold A₀
    calc
      _ = A+Q*(n₁:ℤ)-Q*(g:ℤ)*((n₁/g:ℕ):ℤ) := by rw [← hh]; ring
      _ = _ := by rw [hv₁]; ring
  obtain ⟨r,s,hrs⟩ := hcop'
  have h₀cop : IsCoprime A₀ Q := by
    refine ⟨r*(g:ℤ), s-r*(n₀:ℤ), ?_⟩
    calc
      _ = r*((g:ℤ)*A₀) + (s-r*(n₀:ℤ))*Q := by ring
      _ = 1 := by rw [← hbase]; linear_combination hrs
  have hgQ : IsCoprime (g:ℤ) Q := by
    refine ⟨r*A₀, s-r*(n₀:ℤ), ?_⟩
    calc
      _ = r*((g:ℤ)*A₀) + (s-r*(n₀:ℤ))*Q := by ring
      _ = 1 := by rw [← hbase]; linear_combination hrs
  let L := (N-1-n₀)/g+1
  have hL : L ≤ N := by
    have h := Nat.div_le_self (N-1-n₀) g
    dsimp [L]
    omega
  have hlen (k : ℕ) : k < L ↔ n₀+g*k < N := by
    dsimp [L]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg]
    rw [Nat.mul_comm k g]
    omega
  have hpoly (k : ℕ) :
      A+Q*((n₀+g*k:ℕ):ℤ) = (g:ℤ)*(Q*(k:ℤ)+A₀) := by
    push_cast
    calc
      _ = (A+Q*(n₀:ℤ)) + Q*(g:ℤ)*(k:ℤ) := by ring
      _ = _ := by rw [hbase]; ring
  have hg0 : (g:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hsq_map (k : ℕ) : IsSquare (q*((n₀+g*k:ℕ):ℤ)+a) ↔ IsSquare (Q*(k:ℤ)+A₀) := by
    rw [hsq,hpoly]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨v, by simpa [pow_two] using (mul_left_cancel₀ hg0 hv)⟩
    · rintro ⟨v,hv⟩
      exact ⟨v, by rw [hv,pow_two]⟩
  refine ⟨L,Q,A₀,hL,hQ,h₀cop,?_⟩
  unfold QZ
  symm
  refine Finset.card_bij (fun k _ => n₀+g*k) ?_ ?_ ?_
  · intro k hk
    rw [mem_squareIndices] at hk ⊢
    exact ⟨(hlen k).1 hk.1,(hsq_map k).2 hk.2⟩
  · intro k₁ _ k₂ _ he
    exact Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel he)
  · intro n hn
    have hnorig := (mem_squareIndices _ _ _ _).1 hn
    obtain ⟨v,hv⟩ := (hsq n).1 hnorig.2
    have hdn : (g:ℤ) ∣ Q*((n:ℤ)-(n₀:ℤ)) := by
      refine ⟨v^2-A₀, ?_⟩
      calc
        _ = (A+Q*(n:ℤ)) - (A+Q*(n₀:ℤ)) := by ring
        _ = _ := by rw [hv,hbase]; ring
    have hemod := (Int.modEq_iff_dvd.2 (hgQ.dvd_of_dvd_mul_left hdn)).eq
    have hmod : n % g = n₀ := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hm₀), ← Int.natCast_mod] at hemod
      exact_mod_cast hemod.symm
    have hr : n₀+g*(n/g) = n := by rw [← hmod, hdec]
    have hnlen : n₀+g*(n/g) < N := by simpa only [hr] using hnorig.1
    refine ⟨n/g, (mem_squareIndices _ _ _ _).2 ⟨(hlen _).2 hnlen, ?_⟩, hr⟩
    apply (hsq_map _).1
    simpa only [hr] using hnorig.2

end RudinABC
end

-- RudinABC/Circle.lean
section
/- # Colliding index sums yield five representations (preprint §2, eq. (2)) -/

namespace RudinABC

/-- Square-term indices with the zero term removed. -/
noncomputable def positiveSquareIndices (N : ℕ) (q a : ℤ) : Finset ℕ :=
  (squareIndices N q a).filter fun n => 0 < q*(n:ℤ)+a

theorem mem_positiveSquareIndices (N n : ℕ) (q a : ℤ) :
    n ∈ positiveSquareIndices N q a ↔
      (n < N ∧ IsSquare (q*(n:ℤ)+a)) ∧ 0 < q*(n:ℤ)+a := by
  simp [positiveSquareIndices, mem_squareIndices]

theorem QZ_le_positive_add_one (N : ℕ) (q a : ℤ) (hq : q ≠ 0) :
    QZ N q a ≤ (positiveSquareIndices N q a).card + 1 := by
  classical
  have hsub : positiveSquareIndices N q a ⊆ squareIndices N q a := Finset.filter_subset _ _
  let T := squareIndices N q a \ positiveSquareIndices N q a
  have ht : ∀ n ∈ T, q*(n:ℤ)+a = 0 := by
    intro n hn
    obtain ⟨hsq, hnP⟩ := Finset.mem_sdiff.mp hn
    have hm := (mem_squareIndices _ _ _ _).mp hsq
    have hnp : ¬ 0 < q*(n:ℤ)+a := fun hc =>
      hnP ((mem_positiveSquareIndices _ _ _ _).2 ⟨hm,hc⟩)
    obtain ⟨r,hr⟩ := hm.2
    exact le_antisymm (le_of_not_gt hnp) (hr.symm ▸ mul_self_nonneg r)
  have hcard : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hmul : q*(i:ℤ) = q*(j:ℤ) := by linarith [ht _ hi, ht _ hj]
    exact_mod_cast mul_left_cancel₀ hq hmul
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  unfold QZ
  change T.card + _ = _ at hsum
  omega

/-- Index and root data for precisely five unequal pairs with the same sum.
The lower indices are ordered increasingly, so the differences decrease. -/
structure Circle (N : ℕ) (q a : ℤ) where
  t : ℕ
  lo : Fin 5 → ℕ
  hi : Fin 5 → ℕ
  x : Fin 5 → ℤ
  y : Fin 5 → ℤ
  d : Fin 5 → ℕ
  indexSum : ∀ i, lo i + hi i = t
  indexOrder : ∀ i, lo i < hi i
  indexMax : ∀ i, hi i < N
  xPos : ∀ i, 0 < x i
  yPos : ∀ i, 0 < y i
  xSquare : ∀ i, x i ^ 2 = q*(hi i:ℤ)+a
  ySquare : ∀ i, y i ^ 2 = q*(lo i:ℤ)+a
  dDef : ∀ i, d i = hi i - lo i
  decreasing : StrictAnti d

namespace Circle

variable {N : ℕ} {q a : ℤ}

def S (c : Circle N q a) : ℤ := 2*a + q*(c.t:ℤ)

theorem dPos (c : Circle N q a) (i : Fin 5) : 0 < c.d i := by
  rw [c.dDef]
  exact Nat.sub_pos_of_lt (c.indexOrder i)

theorem dLt (c : Circle N q a) (i : Fin 5) : c.d i < N := by
  rw [c.dDef]
  exact (Nat.sub_le _ _).trans_lt (c.indexMax i)

theorem norm_eq (c : Circle N q a) (i : Fin 5) : c.x i^2+c.y i^2 = c.S := by
  have h : (c.lo i:ℤ)+(c.hi i:ℤ) = c.t := by exact_mod_cast c.indexSum i
  rw [c.xSquare, c.ySquare, S, ← h]
  ring

theorem SPos (c : Circle N q a) : 0 < c.S := by
  rw [← c.norm_eq 0]
  exact add_pos_of_pos_of_nonneg (pow_pos (c.xPos 0) _) (sq_nonneg _)

theorem diff_eq (c : Circle N q a) (i : Fin 5) :
    c.x i^2-c.y i^2 = q*(c.d i:ℤ) := by
  rw [c.xSquare, c.ySquare, c.dDef, Nat.cast_sub (c.indexOrder i).le]
  ring

theorem yLtX (c : Circle N q a) (hq : 0 < q) (i : Fin 5) : c.y i < c.x i := by
  have hpos : 0 < q*(c.d i:ℤ) := mul_pos hq (by exact_mod_cast c.dPos i)
  have hh := c.diff_eq i
  by_contra! he
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (add_nonneg (c.xPos i).le (c.yPos i).le)]

theorem dParity (c : Circle N q a) (i : Fin 5) : Int.ModEq 2 (c.d i:ℤ) (c.t:ℤ) := by
  apply Int.modEq_iff_dvd.2
  refine ⟨(c.lo i:ℤ), ?_⟩
  have ht : (c.lo i:ℤ)+(c.hi i:ℤ) = c.t := by exact_mod_cast c.indexSum i
  rw [c.dDef, Nat.cast_sub (c.indexOrder i).le, ← ht]
  ring

/-- On the primitive progression the common norm and q share only a
possible factor 2. -/
theorem gcd_dvd_two (c : Circle N q a) (h : IsCoprime a q) :
    ((Int.gcd q c.S : ℕ):ℤ) ∣ 2 := by
  obtain ⟨r,s,hrs⟩ := h
  have hb : 2 = r*c.S + (2*s-r*(c.t:ℤ))*q := by unfold S; linear_combination -2*hrs
  rw [hb]
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)

end Circle

private theorem exists_pos_root {z : ℤ} (hp : 0 < z) (hs : IsSquare z) :
    ∃ x : ℤ, 0 < x ∧ x^2=z := by
  obtain ⟨r,hr⟩ := hs
  use |r|
  have hr0 : r ≠ 0 := by intro he; simp [he] at hr; omega
  exact ⟨abs_pos.2 hr0, by simpa [sq_abs,pow_two] using hr.symm⟩

/-- If there are more than (5\sqrt{N}) positive squares (encoded without
square roots as (25N<m²)), some index sum has at least five pairs. -/
theorem exists_circle (N : ℕ) (q a : ℤ)
    (hbig : 25*N < (positiveSquareIndices N q a).card^2) :
    Nonempty (Circle N q a) := by
  classical
  let F := positiveSquareIndices N q a
  let P := F.product F |>.filter fun ij => ij.1 < ij.2
  have hF : F.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans (QZ_le_length _ _ _)
  have hP : P.card = F.card.choose 2 := Finset.card_product_filter_lt
  have hple : 4*(2*N) < P.card := by
    rw [hP,Nat.choose_two_right]
    apply Nat.lt_iff_add_one_le.mpr
    rw [Nat.le_div_iff_mul_le (by decide)]
    rw [Nat.mul_sub_left_distrib, mul_one]
    change 25*N < F.card^2 at hbig
    rw [pow_two] at hbig
    have hN : 1 ≤ N := by
      by_contra! hh
      have hf : F.card = 0 := by omega
      simp [hf] at hbig
    apply Nat.le_sub_of_add_le
    omega
  have hmaps (ij : ℕ × ℕ) (hij : ij ∈ P) : ij.1+ij.2 ∈ Finset.range (2*N) := by
    have hm := Finset.mem_product.1 (Finset.mem_filter.1 hij).1
    have h1 := ((mem_positiveSquareIndices _ _ _ _).1 hm.1).1.1
    have h2 := ((mem_positiveSquareIndices _ _ _ _).1 hm.2).1.1
    exact Finset.mem_range.2 (by omega)
  have hple' : (Finset.range (2*N)).card * 4 < P.card := by
    simpa only [Finset.card_range, Nat.mul_comm (2*N) 4] using hple
  obtain ⟨t, _, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hple'
  let B := P.filter fun ij => ij.1+ij.2=t
  have hBinj : (B : Set (ℕ × ℕ)).InjOn Prod.fst := by
    intro u hu v hv he
    have hu' := (Finset.mem_filter.1 hu).2
    have hv' := (Finset.mem_filter.1 hv).2
    exact Prod.ext he (by omega)
  let L := B.image Prod.fst
  have hbL : B.card = L.card := (Finset.card_image_of_injOn hBinj).symm
  have h5L : 5 ≤ L.card := by change 4 < B.card at ht; omega
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq h5L
  let lo := U.orderEmbOfFin hUc
  have H (i : Fin 5) : ∃ j : ℕ, (lo i,j) ∈ B := by
    have hm : lo i ∈ L := hU (Finset.orderEmbOfFin_mem U hUc i)
    obtain ⟨⟨u,v⟩, hB, he⟩ := Finset.mem_image.1 hm
    change u = lo i at he
    exact ⟨v, he ▸ hB⟩
  choose hi hB using H
  have Hsum (i : Fin 5) : lo i + hi i = t := (Finset.mem_filter.1 (hB i)).2
  have Hlt (i : Fin 5) : lo i < hi i := (Finset.mem_filter.1 (Finset.mem_filter.1 (hB i)).1).2
  have Hpos (i : Fin 5) := Finset.mem_product.1
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hB i)).1).1
  have Hlo (i : Fin 5) := (mem_positiveSquareIndices _ _ _ _).1 (Hpos i).1
  have Hhi (i : Fin 5) := (mem_positiveSquareIndices _ _ _ _).1 (Hpos i).2
  choose x hx using fun i => exists_pos_root (Hhi i).2 (Hhi i).1.2
  choose y hy using fun i => exists_pos_root (Hlo i).2 (Hlo i).1.2
  refine ⟨⟨t,lo,hi,x,y,fun i => hi i-lo i,Hsum,Hlt,fun i => (Hhi i).1.1,
    fun i => (hx i).1,fun i => (hy i).1,fun i => (hx i).2,
    fun i => (hy i).2,fun _ => rfl,?_⟩⟩
  intro i j hij
  have hlt : lo i < lo j := lo.strictMono hij
  have hi' := Hlt i
  have hj' := Hlt j
  have hi'' := Hsum i
  have hj'' := Hsum j
  change hi j-lo j < hi i-lo i
  omega

end RudinABC
end

-- RudinABC/Plucker.lean
section
/- # Four vectors and the Plücker relation (preprint §4, eq. (5)) -/

namespace RudinABC

/-- Signed determinant of two two-dimensional column vectors. -/
def minor {R : Type*} [Ring R] (x y : R × R) : R :=
  x.1 * y.2 - x.2 * y.1

theorem plucker {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ : R × R) :
    minor x₁ x₂ * minor x₃ x₄ + minor x₁ x₄ * minor x₂ x₃ =
      minor x₁ x₃ * minor x₂ x₄ := by
  unfold minor
  ring

/-- After substituting the Gaussian minor formula, the common factor (q²)
cancels exactly. This is the preprint's `A₁ X₁² + A₂ X₂² = A₃ X₃²`. -/
theorem plucker_cancel_common_factor {R : Type*} [CommRing R] [IsDomain R]
    (x₁ x₂ x₃ x₄ : R × R) (q j₁₂ j₃₄ j₁₄ j₂₃ j₁₃ j₂₄ k₁₂ k₃₄ k₁₄ k₂₃ k₁₃ k₂₄ : R)
    (hq : q ≠ 0)
    (h₁₂ : minor x₁ x₂ = q*j₁₂*k₁₂^2) (h₃₄ : minor x₃ x₄ = q*j₃₄*k₃₄^2)
    (h₁₄ : minor x₁ x₄ = q*j₁₄*k₁₄^2) (h₂₃ : minor x₂ x₃ = q*j₂₃*k₂₃^2)
    (h₁₃ : minor x₁ x₃ = q*j₁₃*k₁₃^2) (h₂₄ : minor x₂ x₄ = q*j₂₄*k₂₄^2) :
    (j₁₂*j₃₄)*(k₁₂*k₃₄)^2 + (j₁₄*j₂₃)*(k₁₄*k₂₃)^2 =
      (j₁₃*j₂₄)*(k₁₃*k₂₄)^2 := by
  have hp := plucker x₁ x₂ x₃ x₄
  rw [h₁₂,h₃₄,h₁₄,h₂₃,h₁₃,h₂₄] at hp
  refine mul_left_cancel₀ (pow_ne_zero 2 hq) ?_
  calc
    _ = (q*j₁₂*k₁₂^2)*(q*j₃₄*k₃₄^2) + (q*j₁₄*k₁₄^2)*(q*j₂₃*k₂₃^2) := by ring
    _ = (q*j₁₃*k₁₃^2)*(q*j₂₄*k₂₄^2) := hp
    _ = _ := by ring

end RudinABC
end

-- RudinABC/Gaussian.lean
section
/- # Gaussian gcd and its two imaginary parts (preprint §3)

These are ordinary equal-norm representations. No appeal to an unproved
splitting assertion is needed to conclude that the coprime quotients are
conjugate up to a unit.
-/

namespace RudinABC

open Zsqrtd

local instance : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt

/-- A canonical Euclidean gcd, interchangeable up to units with any gcd. -/
def gaussGcd (z w : GaussianInt) : GaussianInt := GCDMonoid.gcd z w

theorem gaussGcd_dvd_left (z w : GaussianInt) : gaussGcd z w ∣ z :=
  GCDMonoid.gcd_dvd_left z w

theorem gaussGcd_dvd_right (z w : GaussianInt) : gaussGcd z w ∣ w :=
  GCDMonoid.gcd_dvd_right z w

theorem dvd_gaussGcd {a z w : GaussianInt} (hz : a ∣ z) (hw : a ∣ w) :
    a ∣ gaussGcd z w := GCDMonoid.dvd_gcd hz hw

theorem gaussGcd_ne_zero_of_right {z w : GaussianInt} (hw : w ≠ 0) :
    gaussGcd z w ≠ 0 :=
  gcd_ne_zero_of_right hw

theorem gauss_norm_dvd {z w : GaussianInt} (h : z ∣ w) : z.norm ∣ w.norm := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g.norm, norm_mul z g⟩

theorem gauss_mul_conj_eq_of_norm_eq {u v : GaussianInt} (hn : u.norm = v.norm) :
    u * star u = v * star v := by
  rw [← norm_eq_mul_conj, ← norm_eq_mul_conj, hn]

/-- The two coprime equal-norm cofactors are conjugate up to a unit. -/
theorem gauss_associated_star_of_coprime_norm {u v : GaussianInt}
    (hc : IsCoprime u v) (hn : u.norm = v.norm) : Associated v (star u) := by
  have he := gauss_mul_conj_eq_of_norm_eq hn
  have hstar : IsCoprime (star u) (star v) := by
    obtain ⟨a, b, hab⟩ := hc
    exact ⟨star a, star b, by
      simpa only [star_add, star_mul, star_one, mul_comm] using congrArg star hab⟩
  apply associated_of_dvd_dvd
  · exact hc.symm.dvd_of_dvd_mul_left ⟨star v, he⟩
  · apply hstar.dvd_of_dvd_mul_right
    use u
    simpa only [mul_comm] using he.symm

/-- A same-norm Gaussian pair decomposes exactly into its gcd and the two
coprime equal-norm cofactors, with the second cofactor a conjugate times a unit. -/
theorem gauss_gcd_cofactors {z w : GaussianInt} (hw : w ≠ 0) (hn : z.norm = w.norm) :
    ∃ u v : GaussianInt,
      z = gaussGcd z w * u ∧ w = gaussGcd z w * v ∧
      u.norm = v.norm ∧ Associated v (star u) := by
  let g := gaussGcd z w
  let u := z/g
  let v := w/g
  have hg : g ≠ 0 := (gcd_ne_zero_of_right hw : GCDMonoid.gcd z w ≠ 0)
  have hz : z = g*u :=
    (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left z w)).symm
  have hw' : w = g*v :=
    (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right z w)).symm
  have hnorm : u.norm = v.norm := by
    apply mul_left_cancel₀ (GaussianInt.norm_eq_zero.not.2 hg)
    rwa [hz, hw', norm_mul, norm_mul] at hn
  exact ⟨u, v, hz, hw', hnorm,
    gauss_associated_star_of_coprime_norm (isCoprime_div_gcd_div_gcd hw) hnorm⟩

/-- Put (a_i+b_i i=z_i^2). The Gaussian gcd norm squared divides the
negative minor (D). -/
theorem gauss_norm_sq_dvd_neg_minor {z w g u v : GaussianInt}
    (hz : z = g*u) (hw : w = g*v) :
    g.norm^2 ∣ minor ((z^2).re,(z^2).im) ((w^2).re,(w^2).im) := by
  have him : (star (z^2) * w^2).im = minor ((z^2).re,(z^2).im) ((w^2).re,(w^2).im) := by
    simp only [im_mul, im_star, re_star, minor]
    ring
  rw [← him]
  have hfac : star (z^2) * w^2 =
      ((g.norm^2 : ℤ) : GaussianInt) * (star (u^2) * v^2) := by
    rw [hz, hw, star_pow, star_mul]
    push_cast
    rw [norm_eq_mul_conj]
    simp only [star_pow]
    ring
  rw [hfac]
  exact ⟨(star (u^2)*v^2).im, by simp only [im_mul, re_intCast, im_intCast, zero_mul, add_zero]⟩

/-- The common cofactor norm squared divides the positive minor (E). -/
theorem gauss_norm_sq_dvd_pos_minor {z w g u v : GaussianInt}
    (hz : z = g*u) (hw : w = g*v) (hAssoc : Associated v (star u)) :
    u.norm^2 ∣ (z^2).re * (w^2).im + (z^2).im * (w^2).re := by
  rw [← im_mul]
  obtain ⟨e, he⟩ := hAssoc.symm
  have hfac : z^2 * w^2 =
      ((u.norm^2 : ℤ) : GaussianInt) * (g^4 * (e : GaussianInt)^2) := by
    rw [hz, hw, ← he]
    push_cast
    rw [norm_eq_mul_conj]
    ring
  rw [hfac]
  exact ⟨(g^4 * (e : GaussianInt)^2).im, by simp only [im_mul, re_intCast, im_intCast, zero_mul, add_zero]⟩

end RudinABC
end

-- RudinABC/MinorBounds.lean
section
/- # Integer minor quotients and their bounds (preprint §3, eqs. (3)–(5)) -/

namespace RudinABC
open Zsqrtd

private theorem isCoprime_of_gcd_dvd_two {q S h : ℤ}
    (hgcd : ((q.gcd S : ℕ):ℤ) ∣ 2) (hh : h ∣ S)
    (hodd : ¬(2:ℤ) ∣ q ∨ ¬(2:ℤ) ∣ h) : IsCoprime q h := by
  apply Int.isCoprime_iff_gcd_eq_one.2
  have hd : q.gcd h ∣ q.gcd S :=
    Int.dvd_gcd (Int.gcd_dvd_left q h) ((Int.gcd_dvd_right q h).trans hh)
  have h2 : q.gcd h ∣ 2 := hd.trans (Int.natCast_dvd_natCast.1 hgcd)
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h₁ | h₂
  · exact h₁
  · have hq2 : (2:ℤ) ∣ q := by simpa [h₂] using Int.gcd_dvd_left q h
    have hh2 : (2:ℤ) ∣ h := by simpa [h₂] using Int.gcd_dvd_right q h
    exact (hodd.elim (fun h => h hq2) (fun h => h hh2)).elim

private theorem even_gauss_norm_of_odd_coords {x y : ℤ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) : (⟨1,1⟩ : GaussianInt) ∣ (⟨x,y⟩ : GaussianInt) := by
  use (⟨(x+y)/2,(y-x)/2⟩ : GaussianInt)
  ext
  · change x = 1*((x+y)/2) + (-1)*1*((y-x)/2)
    omega
  · change y = 1*((y-x)/2) + 1*((x+y)/2)
    omega

namespace Circle

variable {N : ℕ} {q a : ℤ} (c : Circle N q a)

def gaussian (i : Fin 5) : GaussianInt := ⟨c.x i,c.y i⟩
def A (i : Fin 5) : ℤ := q*(c.d i:ℤ)
def B (i : Fin 5) : ℤ := 2*c.x i*c.y i
def D (i j : Fin 5) : ℤ := minor (c.A i,c.B i) (c.A j,c.B j)
def E (i j : Fin 5) : ℤ := c.A i*c.B j+c.B i*c.A j

theorem A_pos (hq : 0<q) (i : Fin 5) : 0<c.A i :=
  mul_pos hq (by exact_mod_cast c.dPos i)

theorem B_pos (i : Fin 5) : 0<c.B i := by
  unfold B
  exact mul_pos (mul_pos (by norm_num) (c.xPos i)) (c.yPos i)

theorem B_le_S (i : Fin 5) : c.B i ≤ c.S := by
  unfold B
  have h := c.norm_eq i
  nlinarith [sq_nonneg (c.x i-c.y i)]

theorem gauss_norm (i : Fin 5) : (c.gaussian i).norm = c.S := by
  rw [norm_def]
  change c.x i*c.x i-(-1)*c.y i*c.y i = c.S
  linear_combination c.norm_eq i

theorem gauss_nonzero (i : Fin 5) : c.gaussian i ≠ 0 :=
  GaussianInt.norm_pos.1 (by rw [c.gauss_norm]; exact c.SPos)

theorem gauss_sq_re (i : Fin 5) : (c.gaussian i ^ 2).re = c.A i := by
  rw [pow_two, re_mul]
  change c.x i*c.x i+(-1)*c.y i*c.y i = q*(c.d i:ℤ)
  linear_combination c.diff_eq i

theorem gauss_sq_im (i : Fin 5) : (c.gaussian i ^ 2).im = c.B i := by
  rw [pow_two, im_mul]
  change c.x i*c.y i+c.y i*c.x i = 2*c.x i*c.y i
  ring

theorem norm_coords (i : Fin 5) : c.A i^2+c.B i^2 = c.S^2 := by
  rw [← c.gauss_sq_re, ← c.gauss_sq_im, ← c.gauss_norm i]
  have hv := norm_mul (c.gaussian i) (c.gaussian i)
  rw [← pow_two, norm_def] at hv
  calc
    _ = (c.gaussian i^2).re*(c.gaussian i^2).re -
        (-1)*(c.gaussian i^2).im*(c.gaussian i^2).im := by ring
    _ = _ := by simpa only [pow_two] using hv

theorem A_decreasing (hq : 0<q) {i j : Fin 5} (hij : i<j) : c.A j < c.A i :=
  mul_lt_mul_of_pos_left (by exact_mod_cast c.decreasing hij) hq

theorem B_increasing (hq : 0<q) {i j : Fin 5} (hij : i<j) : c.B i < c.B j := by
  have ha := c.A_decreasing hq hij
  by_contra! hb
  have h₁ : 0 < c.A i^2-c.A j^2 := by
    have hm := mul_pos (sub_pos.2 ha) (add_pos (c.A_pos hq i) (c.A_pos hq j))
    nlinarith only [hm]
  have h₂ : 0 ≤ c.B i^2-c.B j^2 := by
    have hm := mul_nonneg (sub_nonneg.2 hb) (add_nonneg (c.B_pos i).le (c.B_pos j).le)
    nlinarith only [hm]
  linarith [c.norm_coords i,c.norm_coords j]

theorem D_pos (hq : 0<q) {i j : Fin 5} (hij : i<j) : 0<c.D i j := by
  unfold D minor
  have hi := mul_lt_mul_of_pos_right (c.A_decreasing hq hij) (c.B_pos i)
  have hj := mul_lt_mul_of_pos_left (c.B_increasing hq hij) (c.A_pos hq i)
  linarith

theorem E_pos (hq : 0<q) (i j : Fin 5) : 0<c.E i j :=
  add_pos (mul_pos (c.A_pos hq i) (c.B_pos j)) (mul_pos (c.B_pos i) (c.A_pos hq j))

theorem D_le_qNS (hq : 0<q) (i j : Fin 5) : c.D i j ≤ q*(N:ℤ)*c.S := by
  unfold D minor
  calc
    _ ≤ c.A i*c.B j := sub_le_self _ (mul_nonneg (c.B_pos i).le (c.A_pos hq j).le)
    _ ≤ c.A i*c.S := mul_le_mul_of_nonneg_left (c.B_le_S j) (c.A_pos hq i).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ c.SPos.le
      unfold A
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (c.dLt i).le) hq.le

theorem minors_product (i j : Fin 5) :
    c.D i j*c.E i j = q^2*c.S^2*((c.d i:ℤ)^2-(c.d j:ℤ)^2) := by
  have hi : c.B i^2 = c.S^2-c.A i^2 := by linarith [c.norm_coords i]
  have hj : c.B j^2 = c.S^2-c.A j^2 := by linarith [c.norm_coords j]
  calc
    _ = c.A i^2*c.B j^2-c.B i^2*c.A j^2 := by unfold D E minor; ring
    _ = _ := by rw [hi,hj]; unfold A; ring

theorem q_dvd_D (i j : Fin 5) : q ∣ c.D i j := by
  use (c.d i:ℤ)*c.B j-c.B i*(c.d j:ℤ)
  unfold D minor A
  ring

theorem q_dvd_E (i j : Fin 5) : q ∣ c.E i j := by
  use (c.d i:ℤ)*c.B j+c.B i*(c.d j:ℤ)
  unfold E A
  ring

private theorem odd_a_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) : ¬(2:ℤ) ∣ a := by
  intro ha
  have h := hc.isUnit_of_dvd' ha hq2
  norm_num [Int.isUnit_iff_natAbs_eq] at h

private theorem root_odd_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q)
    {r : ℤ} {n : ℕ} (hr : r^2 = q*(n:ℤ)+a) : r%2=1 := by
  have ha := odd_a_of_even_q hc hq2
  by_contra! hr2
  have hr' : (2:ℤ) ∣ r := Int.dvd_iff_emod_eq_zero.2 (by omega)
  have hqN : (2:ℤ) ∣ q*(n:ℤ) := dvd_mul_of_dvd_left hq2 _
  have hrN : (2:ℤ) ∣ r^2 := dvd_trans hr' (dvd_pow_self _ (by decide))
  apply ha
  rw [hr] at hrN
  simpa using dvd_sub hrN hqN

theorem x_odd_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) (i : Fin 5) :
    c.x i%2=1 := root_odd_of_even_q hc hq2 (c.xSquare i)

theorem y_odd_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) (i : Fin 5) :
    c.y i%2=1 := root_odd_of_even_q hc hq2 (c.ySquare i)

private theorem odd_sq_mod_four {r : ℤ} (hr : r%2=1) : Int.ModEq 4 (r^2) 1 := by
  apply Int.modEq_iff_dvd.2
  have h : r = 2*(r/2)+1 := by omega
  use -((r/2)^2+r/2)
  nth_rewrite 1 [h]
  ring

theorem S_two_mod_four_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) :
    c.S%4=2 := by
  have hx := odd_sq_mod_four (c.x_odd_of_even_q hc hq2 0)
  have hy := odd_sq_mod_four (c.y_odd_of_even_q hc hq2 0)
  have hs := (hx.add hy).eq
  rw [c.norm_eq] at hs
  norm_num at hs
  exact hs

theorem four_q_dvd_D (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) (i j : Fin 5) :
    4*q ∣ c.D i j := by
  have hoddX (k : Fin 5) : Int.ModEq 2 (c.x k) 1 := c.x_odd_of_even_q hc hq2 k
  have hoddY (k : Fin 5) : Int.ModEq 2 (c.y k) 1 := c.y_odd_of_even_q hc hq2 k
  have hpar (k l : Fin 5) :
      Int.ModEq 2 ((c.d k:ℤ)*c.x l*c.y l) (c.t:ℤ) := by
    simpa only [mul_one] using (((c.dParity k).mul (hoddX l)).mul (hoddY l))
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.1 ((hpar j i).trans (hpar i j).symm)
  use v
  calc
    _ = (2*q)*((c.d i:ℤ)*c.x j*c.y j-(c.d j:ℤ)*c.x i*c.y i) := by unfold D minor A B; ring
    _ = _ := by rw [hv]; ring

theorem gcd_norm_even_of_even_q (hc : IsCoprime a q) (hq2 : (2:ℤ) ∣ q) (i j : Fin 5) :
    (2:ℤ) ∣ (gaussGcd (c.gaussian i) (c.gaussian j)).norm := by
  have H (k : Fin 5) : (⟨1,1⟩ : GaussianInt) ∣ c.gaussian k :=
    even_gauss_norm_of_odd_coords (c.x_odd_of_even_q hc hq2 k) (c.y_odd_of_even_q hc hq2 k)
  have h := gauss_norm_dvd (dvd_gaussGcd (H i) (H j))
  exact h

/-- Combining the Gaussian minor divisors with (q), with exactly the extra
factor of four for (D) when (q) is even. -/
theorem q_mul_norm_sq_dvd_minors (hc : IsCoprime a q) (i j : Fin 5)
    {u v : GaussianInt}
    (hi : c.gaussian i = (gaussGcd (c.gaussian i) (c.gaussian j))*u)
    (hj : c.gaussian j = (gaussGcd (c.gaussian i) (c.gaussian j))*v)
    (hAssoc : Associated v (star u)) :
    let G := (gaussGcd (c.gaussian i) (c.gaussian j)).norm
    let K := u.norm
    q*G^2 ∣ c.D i j ∧ q*K^2 ∣ c.E i j := by
  let G := (gaussGcd (c.gaussian i) (c.gaussian j)).norm
  let K := u.norm
  change q*G^2 ∣ c.D i j ∧ q*K^2 ∣ c.E i j
  have hGK : G*K = c.S := by
    unfold G K
    rw [← norm_mul, ← hi, c.gauss_norm]
  have hGdvd : G ∣ c.S := ⟨K,hGK.symm⟩
  have hKdvd : K ∣ c.S := ⟨G,by rw [mul_comm,hGK]⟩
  have hD : G^2 ∣ c.D i j := by
    simpa only [c.gauss_sq_re,c.gauss_sq_im,D] using gauss_norm_sq_dvd_neg_minor hi hj
  have hE : K^2 ∣ c.E i j := by
    simpa only [c.gauss_sq_re,c.gauss_sq_im,E] using gauss_norm_sq_dvd_pos_minor hi hj hAssoc
  have hgcd := c.gcd_dvd_two hc
  by_cases hq2 : (2:ℤ) ∣ q
  · obtain ⟨G₀,hG₀⟩ := c.gcd_norm_even_of_even_q hc hq2 i j
    have hhG : G = 2*G₀ := hG₀
    have hSo : ¬(4:ℤ) ∣ c.S := by
      rw [Int.dvd_iff_emod_eq_zero,c.S_two_mod_four_of_even_q hc hq2]
      norm_num
    have hG₀S : G₀ ∣ c.S := ⟨2*K,by rw [← hGK,hhG]; ring⟩
    have hG₀o : ¬(2:ℤ) ∣ G₀ := by
      rintro ⟨g,hg⟩
      apply hSo
      use g*K
      rw [← hGK,hhG,hg]
      ring
    have hKo : ¬(2:ℤ) ∣ K := by
      rintro ⟨k,hk⟩
      apply hSo
      use G₀*k
      rw [← hGK,hhG,hk]
      ring
    have hGc := (isCoprime_of_gcd_dvd_two hgcd hG₀S (Or.inr hG₀o)).pow_right (n:=2)
    have hKc := (isCoprime_of_gcd_dvd_two hgcd hKdvd (Or.inr hKo)).pow_right (n:=2)
    obtain ⟨m,hm⟩ := c.four_q_dvd_D hc hq2 i j
    have hGdvd' : G₀^2 ∣ q*m := by
      rw [hhG, mul_pow, show (2:ℤ)^2=4 by norm_num, hm, mul_assoc] at hD
      exact (mul_dvd_mul_iff_left (by norm_num : (4:ℤ) ≠ 0)).1 hD
    obtain ⟨k,hk⟩ := hGc.mul_dvd (dvd_mul_right q m) hGdvd'
    refine ⟨⟨k,?_⟩, hKc.mul_dvd (c.q_dvd_E i j) hE⟩
    calc
      c.D i j = 4*(q*m) := by rw [hm]; ring
      _ = 4*(q*G₀^2*k) := by rw [hk]
      _ = _ := by rw [hhG]; ring
  · exact ⟨(isCoprime_of_gcd_dvd_two hgcd hGdvd (Or.inl hq2)).pow_right.mul_dvd
        (c.q_dvd_D i j) hD,
      (isCoprime_of_gcd_dvd_two hgcd hKdvd (Or.inl hq2)).pow_right.mul_dvd
        (c.q_dvd_E i j) hE⟩

/-- The exact positive natural arithmetic attached to an ordered pair. -/
structure MinorData (i j : Fin 5) where
  kp : ℕ
  k : ℕ
  jminus : ℕ
  jplus : ℕ
  kpIsNorm : kp = (gaussGcd (c.gaussian i) (c.gaussian j)).norm.natAbs
  kpPos : 0 < kp
  kPos : 0 < k
  minusPos : 0 < jminus
  plusPos : 0 < jplus
  normProduct : kp*k = c.S.natAbs
  DEq : c.D i j = q*(kp:ℤ)^2*(jminus:ℤ)
  EEq : c.E i j = q*(k:ℤ)^2*(jplus:ℤ)
  productExact : jminus*jplus = c.d i^2 - c.d j^2
  minusBound : jminus ≤ N^2
  plusBound : jplus ≤ N^2
  kpBound : kp^2 ≤ N*c.S.natAbs
  kBound : c.S.natAbs ≤ N*k^2

/-- The Gaussian norm factorization and parity yield all the integer
and size bounds in equations (3)–(5). -/
theorem exists_minor_data (hq : 0<q) (hc : IsCoprime a q)
    {i j : Fin 5} (hij : i<j) : Nonempty (c.MinorData i j) := by
  obtain ⟨u,v,hi,hj,_,hAssoc⟩ := gauss_gcd_cofactors (c.gauss_nonzero j)
    ((c.gauss_norm i).trans (c.gauss_norm j).symm)
  let G := (gaussGcd (c.gaussian i) (c.gaussian j)).norm
  let K := u.norm
  have hGK : G*K = c.S := by
    unfold G K
    rw [← norm_mul, ← hi, c.gauss_norm]
  have hG : 0<G := GaussianInt.norm_pos.2 (gaussGcd_ne_zero_of_right (c.gauss_nonzero j))
  have hK : 0<K := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hG.le h
    rw [hGK] at hh
    exact (not_lt_of_ge hh) c.SPos
  obtain ⟨⟨Jm,hm⟩,⟨Jp,hp⟩⟩ := c.q_mul_norm_sq_dvd_minors hc i j hi hj hAssoc
  change c.D i j = q*G^2*Jm at hm
  change c.E i j = q*K^2*Jp at hp
  have hJm : 0<Jm := by
    have hh : 0<q*G^2*Jm := hm ▸ c.D_pos hq hij
    have hpos : 0<q*G^2 := mul_pos hq (pow_pos hG 2)
    exact ((mul_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge hpos.le) h.1)).2
  have hJp : 0<Jp := by
    have hh : 0<q*K^2*Jp := hp ▸ c.E_pos hq i j
    have hpos : 0<q*K^2 := mul_pos hq (pow_pos hK 2)
    exact ((mul_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge hpos.le) h.1)).2
  have hfactor : Jm*Jp = (c.d i:ℤ)^2-(c.d j:ℤ)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hq.ne') (pow_ne_zero 2 c.SPos.ne'))
    calc
      _ = c.D i j*c.E i j := by rw [hm,hp,← hGK]; ring
      _ = _ := c.minors_product i j
  have hJprod : Jm*Jp ≤ (N:ℤ)^2 := by
    have hd : (c.d i:ℤ) ≤ N := by exact_mod_cast (c.dLt i).le
    have hb := pow_le_pow_left₀ (by positivity : 0≤(c.d i:ℤ)) hd 2
    linarith [sq_nonneg (c.d j:ℤ)]
  have hJmBd : Jm ≤ (N:ℤ)^2 := by
    have h1 : 1≤Jp := by omega
    have hb := mul_le_mul_of_nonneg_left h1 hJm.le
    linarith
  have hJpBd : Jp ≤ (N:ℤ)^2 := by
    have h1 : 1≤Jm := by omega
    have hb := mul_le_mul_of_nonneg_right h1 hJp.le
    linarith
  have hGbd : G^2 ≤ (N:ℤ)*c.S := by
    apply le_of_mul_le_mul_left _ hq
    calc
      q*G^2 = (q*G^2)*1 := by ring
      _ ≤ q*G^2*Jm := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = c.D i j := hm.symm
      _ ≤ _ := by simpa [mul_assoc] using c.D_le_qNS hq i j
  have hKbd : c.S ≤ (N:ℤ)*K^2 := by
    apply le_of_mul_le_mul_left _ c.SPos
    calc
      _ = G^2*K^2 := by rw [← hGK]; ring
      _ ≤ ((N:ℤ)*c.S)*K^2 := mul_le_mul_of_nonneg_right hGbd (sq_nonneg K)
      _ = _ := by ring
  have hcS : (c.S.natAbs:ℤ)=c.S := Int.natAbs_of_nonneg c.SPos.le
  have hcG : (G.natAbs:ℤ)=G := Int.natAbs_of_nonneg hG.le
  have hcK : (K.natAbs:ℤ)=K := Int.natAbs_of_nonneg hK.le
  have hcJm : (Jm.natAbs:ℤ)=Jm := Int.natAbs_of_nonneg hJm.le
  have hcJp : (Jp.natAbs:ℤ)=Jp := Int.natAbs_of_nonneg hJp.le
  have hdcomp : c.d j^2 ≤ c.d i^2 := Nat.pow_le_pow_left (c.decreasing hij).le 2
  refine ⟨⟨G.natAbs,K.natAbs,Jm.natAbs,Jp.natAbs,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact_mod_cast hcG ▸ hG
  · exact_mod_cast hcK ▸ hK
  · exact_mod_cast hcJm ▸ hJm
  · exact_mod_cast hcJp ▸ hJp
  · exact_mod_cast (show (G.natAbs:ℤ)*(K.natAbs:ℤ)=(c.S.natAbs:ℤ) by simpa [hcS,hcG,hcK] using hGK)
  · simpa only [hcG,hcJm] using hm
  · simpa only [hcK,hcJp] using hp
  · have he : ((Jm.natAbs*Jp.natAbs:ℕ):ℤ) = ((c.d i^2-c.d j^2:ℕ):ℤ) := by
      rw [Nat.cast_mul,Nat.cast_sub hdcomp,Nat.cast_pow,Nat.cast_pow,hcJm,hcJp]
      exact hfactor
    exact_mod_cast he
  · exact_mod_cast (show (Jm.natAbs:ℤ) ≤ (N:ℤ)^2 by simpa only [hcJm] using hJmBd)
  · exact_mod_cast (show (Jp.natAbs:ℤ) ≤ (N:ℤ)^2 by simpa only [hcJp] using hJpBd)
  · exact_mod_cast (show (G.natAbs:ℤ)^2 ≤ (N:ℤ)*(c.S.natAbs:ℤ) by simpa only [hcG,hcS] using hGbd)
  · exact_mod_cast (show (c.S.natAbs:ℤ) ≤ (N:ℤ)*(K.natAbs:ℤ)^2 by simpa only [hcK,hcS] using hKbd)

end Circle
end RudinABC
end

-- RudinABC/GaussValuation.lean
section
/- # Rational and Gaussian valuations for the same norm
The first half of §4, equation (7), uses ordinary algebraic prime powers.
We use Mathlib's multiplicity for Gaussian primes and Nat.factorization
for rational primes. -/

namespace RudinABC
open Zsqrtd

/-- The positive integer norm (squared complex absolute value). -/
def normN (z : GaussianInt) : ℕ := z.norm.natAbs

@[simp] theorem normN_cast (z : GaussianInt) : (normN z : ℤ) = z.norm :=
  GaussianInt.abs_natCast_norm z

theorem normN_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < normN z := by
  exact_mod_cast (show (0:ℤ) < (normN z:ℤ) by rw [normN_cast]; exact GaussianInt.norm_pos.2 hz)

theorem normN_ne_zero {z : GaussianInt} (hz : z ≠ 0) : normN z ≠ 0 :=
  (normN_pos hz).ne'

@[simp] theorem normN_mul (z w : GaussianInt) : normN (z*w) = normN z * normN w := by
  simp [normN,norm_mul,Int.natAbs_mul]

@[simp] theorem normN_star (z : GaussianInt) : normN (star z) = normN z := by
  simp [normN]

theorem normN_coords (z : GaussianInt) : normN z = z.re.natAbs^2+z.im.natAbs^2 := by
  simpa [normN,pow_two] using GaussianInt.natAbs_norm_eq z

@[simp] theorem normN_natCast (n : ℕ) : normN (n : GaussianInt) = n^2 := by
  simp [normN,norm_natCast,Int.natAbs_mul,pow_two]

theorem normN_dvd {z w : GaussianInt} (h : z ∣ w) : normN z ∣ normN w := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨normN v,normN_mul _ _⟩

theorem gauss_prime_of_normN_prime {z : GaussianInt} (hp : (normN z).Prime) :
    Prime z := by
  apply irreducible_iff_prime.1
  refine ⟨?_,?_⟩
  · intro h
    have h1 := (Zsqrtd.norm_eq_one_iff.mpr h : normN z=1)
    exact hp.ne_one h1
  · intro u v he
    have hh : normN z = normN u*normN v := by rw [he,normN_mul]
    rcases (Nat.dvd_prime hp).1 ⟨normN v,hh⟩ with hu | hu
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 hu)
    · have hv : normN v=1 := by
        have hu' : 0<normN u := by rw [hu]; exact hp.pos
        apply Nat.eq_of_mul_eq_mul_left hu'
        rw [mul_one, ← hh, hu]
      exact Or.inr (Zsqrtd.norm_eq_one_iff.1 hv)

/-- The two factors over an odd split prime really are different.
If one divided its conjugate it would divide their sum and difference;
taking norms forces p to divide both coordinates and hence p² to divide p. -/
theorem split_not_dvd_star {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hodd : p≠2) (hn : normN π=p) : ¬π ∣ star π := by
  intro hd
  have h1 := normN_dvd (dvd_add (dvd_refl π) hd)
  have h2 := normN_dvd (dvd_sub (dvd_refl π) hd)
  have hRe : normN (π+star π) = (2*π.re.natAbs)^2 := by
    rw [normN_coords]
    simp [← two_mul, Int.natAbs_mul]
  have hIm : normN (π-star π) = (2*π.im.natAbs)^2 := by
    rw [normN_coords]
    simp [sub_neg_eq_add,← two_mul,Int.natAbs_mul]
  rw [hn,hRe] at h1
  rw [hn,hIm] at h2
  have hp2 : ¬p ∣ 2 := by
    intro hc
    rcases (Nat.dvd_prime Nat.prime_two).1 hc with h|h
    · exact hp.ne_one h
    · exact hodd h
  have hpr : p ∣ π.re.natAbs := ((hp.dvd_mul).mp (hp.dvd_of_dvd_pow h1)).resolve_left hp2
  have hpi : p ∣ π.im.natAbs := ((hp.dvd_mul).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp2
  have hpdvd : p^2 ∣ p := by
    calc
      p^2 ∣ π.re.natAbs^2+π.im.natAbs^2 :=
        dvd_add (pow_dvd_pow_of_dvd hpr 2) (pow_dvd_pow_of_dvd hpi 2)
      _ = normN π := (normN_coords π).symm
      _ = p := hn
  have hpb := Nat.le_of_dvd hp.pos hpdvd
  nlinarith [hp.two_le]

/-- A compatible conjugation across the entire prime-power divisibility tower. -/
theorem gauss_multiplicity_star (π z : GaussianInt) :
    multiplicity π (star z) = multiplicity (star π) z := by
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff]
  intro n
  constructor
  · rintro ⟨r, hr⟩
    use star r
    simpa [star_mul,star_pow,mul_comm] using congrArg star hr
  · rintro ⟨r, hr⟩
    use star r
    simpa [star_mul,star_pow,mul_comm] using congrArg star hr

theorem gauss_multiplicity_gcd {π z w : GaussianInt}
    (hπ : Prime π) (hz : z≠0) (hw : w≠0) :
    multiplicity π (gaussGcd z w) = min (multiplicity π z) (multiplicity π w) := by
  have hg := FiniteMultiplicity.of_prime_left hπ (gaussGcd_ne_zero_of_right hw : gaussGcd z w≠0)
  have hfz := FiniteMultiplicity.of_prime_left hπ hz
  have hfw := FiniteMultiplicity.of_prime_left hπ hw
  apply _root_.le_antisymm
  · exact le_min
      (hfz.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd π (gaussGcd z w)).trans (gaussGcd_dvd_left z w)))
      (hfw.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd π (gaussGcd z w)).trans (gaussGcd_dvd_right z w)))
  · exact hg.le_multiplicity_of_pow_dvd (dvd_gaussGcd
      (pow_dvd_of_le_multiplicity (min_le_left _ _))
      (pow_dvd_of_le_multiplicity (min_le_right _ _)))

/-- Valuation of a rational integer in the Gaussian local factor. The
multiplier is one in the inert/split cases and two in the ramified one. -/
theorem gauss_multiplicity_natCast {π : GaussianInt} {p n : ℕ}
    (hπ : Prime π) (hp : p.Prime) (hbound : p ∣ normN π) (hn : n≠0) :
    multiplicity π (n:GaussianInt) =
      n.factorization p * multiplicity π (p:GaussianInt) := by
  let e := n.factorization p
  let t := ordCompl[p] n
  have hnt : n = p^e*t := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hnat : (n:GaussianInt)=(p:GaussianInt)^e*(t:GaussianInt) := by exact_mod_cast hnt
  have hp0 : (p:GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn0 : (n:GaussianInt) ≠ 0 := by exact_mod_cast hn
  have hndvd : ¬π ∣ (t:GaussianInt) := by
    intro hd
    apply Nat.not_dvd_ordCompl hp hn
    have hval := hbound.trans (normN_dvd hd)
    rw [normN_natCast] at hval
    exact hp.dvd_of_dvd_pow hval
  have hmul : multiplicity π (t:GaussianInt)=0 := by
    by_contra! hz
    exact hndvd (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hz))
  calc
    _ = multiplicity π ((p:GaussianInt)^e*(t:GaussianInt)) := by rw [← hnat]
    _ = _ := by
      rw [multiplicity_mul hπ (FiniteMultiplicity.of_prime_left hπ (hnat ▸ hn0)),
        (FiniteMultiplicity.of_prime_left hπ hp0).multiplicity_pow hπ,hmul,Nat.add_zero]

/-- Frobenius-free norm formula: the rational-prime valuation of the norm
is the multiplicity of the two conjugate probes divided by their ramification index. -/
theorem gauss_multiplicity_norm {π z : GaussianInt} {p : ℕ}
    (hπ : Prime π) (hp : p.Prime) (hbound : p ∣ normN π) (hz : z≠0) :
    (normN z).factorization p * multiplicity π (p:GaussianInt) =
      multiplicity π z + multiplicity (star π) z := by
  have hcast : (normN z : GaussianInt)=z*star z := by
    calc
      _ = ((normN z:ℤ):GaussianInt) := by rw [Int.cast_natCast]
      _ = (z.norm:GaussianInt) := by rw [normN_cast]
      _ = _ := norm_eq_mul_conj z
  have h0 : star z≠0 := fun hs => hz (by simpa using congrArg star hs)
  rw [← gauss_multiplicity_natCast hπ hp hbound (normN_ne_zero hz),
    hcast,multiplicity_mul hπ (FiniteMultiplicity.of_prime_left hπ (mul_ne_zero hz h0)),
    gauss_multiplicity_star]

end RudinABC
end

-- RudinABC/PrimeCases.lean
section
/- # Split, inert, and ramified Gaussian prime probes

Proof of the (K'_{ij}) valuation formula of equation (7), and
its equal-valuation counterpart at inert and ramified primes. -/

namespace RudinABC
open Zsqrtd

theorem gauss_prime_or_norm {p : ℕ} (hp : p.Prime) :
    Prime (p:GaussianInt) ∨ ∃ π : GaussianInt, normN π=p := by
  classical
  by_cases hh : Prime (p:GaussianInt)
  · exact Or.inl hh
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p
      (fun hi => hh (irreducible_iff_prime.1 hi))
    refine Or.inr ⟨⟨(a:ℤ),(b:ℤ)⟩,?_⟩
    simpa [normN_coords] using hab

theorem natCast_normN_eq {p : ℕ} {π : GaussianInt} (h : normN π=p) :
    (p:GaussianInt) = π*star π := by
  have hc : (p:ℤ)=π.norm := by rw [← normN_cast]; exact_mod_cast h.symm
  calc
    _ = ((p:ℤ):GaussianInt) := by rw [Int.cast_natCast]
    _ = _ := by rw [hc,norm_eq_mul_conj]

theorem split_probe_value {p : ℕ} {π : GaussianInt} (hp : p.Prime) (hpodd : p≠2)
    (hn : normN π=p) : multiplicity π (p:GaussianInt)=1 := by
  have hπ : Prime π := gauss_prime_of_normN_prime (hn.symm ▸ hp)
  have hp0 : (p:GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh := natCast_normN_eq hn
  have hstar0 : multiplicity π (star π)=0 := by
    by_contra! hn0
    exact split_not_dvd_star hp hpodd hn (dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hn0))
  rw [hh,multiplicity_mul hπ (FiniteMultiplicity.of_prime_left hπ (hh ▸ hp0)),
    multiplicity_self,hstar0,Nat.add_zero]

/-- At an odd split prime the two conjugate exponents add to the rational
norm exponent. This equality is used independently at every one of the five labels. -/
theorem split_norm_value {p : ℕ} {π z : GaussianInt} (hp : p.Prime) (hpodd : p≠2)
    (hn : normN π=p) (hz : z≠0) :
    (normN z).factorization p = multiplicity π z + multiplicity (star π) z := by
  have hπ : Prime π := gauss_prime_of_normN_prime (hn.symm ▸ hp)
  have hd : p ∣ normN π := by rw [hn]
  simpa only [split_probe_value hp hpodd hn,Nat.mul_one] using gauss_multiplicity_norm hπ hp hd hz

theorem split_gcd_norm_value {p : ℕ} {π z w : GaussianInt} (hp : p.Prime)
    (hpodd : p≠2) (hn : normN π=p) (hz : z≠0) (hw : w≠0)
    (hS : normN z=normN w) :
    (normN (gaussGcd z w)).factorization p =
      min (multiplicity π z) (multiplicity π w) +
        min ((normN z).factorization p - multiplicity π z)
            ((normN z).factorization p - multiplicity π w) := by
  have hπ : Prime π := gauss_prime_of_normN_prime (hn.symm ▸ hp)
  have hn' : normN (star π)=p := by simpa only [normN_star] using hn
  have hπ' : Prime (star π) := gauss_prime_of_normN_prime (hn'.symm ▸ hp)
  have hzg := split_norm_value hp hpodd hn hz
  have hwg := split_norm_value hp hpodd hn hw
  have hez : (normN z).factorization p - multiplicity π z = multiplicity (star π) z := by omega
  have hew : (normN z).factorization p - multiplicity π w = multiplicity (star π) w := by
    rw [hS]
    omega
  rw [hez,hew,split_norm_value hp hpodd hn (gaussGcd_ne_zero_of_right hw),
    gauss_multiplicity_gcd hπ hz hw,gauss_multiplicity_gcd hπ' hz hw]

/-- At an inert rational prime the probe and its conjugate are the same. -/
theorem inert_gcd_norm_value {p : ℕ} {z w : GaussianInt} (hp : p.Prime)
    (hπ : Prime (p:GaussianInt)) (hz : z≠0) (hw : w≠0)
    (hS : normN z=normN w) :
    (normN (gaussGcd z w)).factorization p = (normN z).factorization p := by
  have hpnorm : p ∣ normN (p:GaussianInt) := by rw [normN_natCast]; exact dvd_pow_self p (by decide)
  have hprobe (u : GaussianInt) (hu : u≠0) :
      (normN u).factorization p = 2*multiplicity (p:GaussianInt) u := by
    simpa [multiplicity_self,two_mul] using gauss_multiplicity_norm hπ hp hpnorm hu
  have heq : multiplicity (p:GaussianInt) z = multiplicity (p:GaussianInt) w := by
    have h₁ := hprobe z hz
    have h₂ := hprobe w hw
    rw [hS] at h₁
    omega
  calc
    _ = 2*multiplicity (p:GaussianInt) (gaussGcd z w) := hprobe _ (gaussGcd_ne_zero_of_right hw)
    _ = 2*multiplicity (p:GaussianInt) w := by rw [gauss_multiplicity_gcd hπ hz hw,heq,min_self]
    _ = (normN w).factorization p := (hprobe w hw).symm
    _ = _ := by rw [hS]

private def ramifiedProbe : GaussianInt := ⟨1,1⟩

private theorem ramifiedProbe_norm : normN ramifiedProbe=2 := by
  norm_num [ramifiedProbe,normN_coords]

private theorem ramifiedProbe_prime : Prime ramifiedProbe :=
  gauss_prime_of_normN_prime (ramifiedProbe_norm.symm ▸ Nat.prime_two)

private theorem ramifiedProbe_assoc : Associated ramifiedProbe (star ramifiedProbe) := by
  let u : GaussianIntˣ :=
    ⟨⟨0,-1⟩,⟨0,1⟩,by decide,by decide⟩
  exact ⟨u, by decide⟩

private theorem ramifiedProbe_value : multiplicity ramifiedProbe (2:GaussianInt)=2 := by
  have hp := natCast_normN_eq ramifiedProbe_norm
  change (2:GaussianInt) = _ at hp
  rw [hp,multiplicity_mul ramifiedProbe_prime (FiniteMultiplicity.of_prime_left ramifiedProbe_prime
      (hp ▸ (by decide : (2:GaussianInt) ≠ 0))),
    ← multiplicity_eq_of_associated_right (a := ramifiedProbe) ramifiedProbe_assoc,
    multiplicity_self]

private theorem ramified_norm_value {z : GaussianInt} (hz : z≠0) :
    (normN z).factorization 2 = multiplicity ramifiedProbe z := by
  have hbd : 2 ∣ normN ramifiedProbe := by rw [ramifiedProbe_norm]
  have hh := gauss_multiplicity_norm ramifiedProbe_prime Nat.prime_two hbd hz
  have he : multiplicity (star ramifiedProbe) z = multiplicity ramifiedProbe z :=
    (multiplicity_eq_of_associated_left (c := z) ramifiedProbe_assoc)
  rw [he] at hh
  change (normN z).factorization 2 * multiplicity ramifiedProbe (2:GaussianInt) = _ at hh
  rw [ramifiedProbe_value] at hh
  omega

theorem ramified_gcd_norm_value {z w : GaussianInt} (hz : z≠0) (hw : w≠0)
    (hS : normN z=normN w) :
    (normN (gaussGcd z w)).factorization 2 = (normN z).factorization 2 := by
  have heq : multiplicity ramifiedProbe w = multiplicity ramifiedProbe z := by
    rw [← ramified_norm_value hw,← ramified_norm_value hz,hS]
  rw [ramified_norm_value (gaussGcd_ne_zero_of_right hw),
    gauss_multiplicity_gcd ramifiedProbe_prime hz hw,heq,min_self,ramified_norm_value hz]

end RudinABC
end

-- RudinABC/Cuts.lean
section
/- # The weighted five-label cut (preprint §5, eq. (10)) -/

namespace RudinABC

/-- The ten unordered pairs of the five labels, each written in increasing order. -/
def edges : Finset (Fin 5 × Fin 5) :=
  (Finset.univ : Finset (Fin 5)).product Finset.univ |>.filter fun ij => ij.1 < ij.2

/-- A cut is represented by the labels on one side. -/
def sideBit (s : Finset (Fin 5)) (i : Fin 5) : Bool := decide (i ∈ s)
def separates (s : Finset (Fin 5)) (ij : Fin 5 × Fin 5) : Bool :=
  sideBit s ij.1 != sideBit s ij.2

def balanced (s : Finset (Fin 5)) : Bool := (s.card == 2) || (s.card == 3)
def separationCount (s : Finset (Fin 5)) : ℕ := (edges.filter (fun ij => separates s ij = true)).card

/-- The three pairing indices used in the preprint's Plücker equation:
`12|34`, `14|23`, and `13|24`, now with vertices numbered from `0`. -/
def pairing (r : Fin 3) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if r = 0 then ((0,1),(2,3)) else if r = 1 then ((0,3),(1,2)) else ((0,2),(1,3))

/-- The retained four labels after omitting one label from the five. -/
def retained (o : Fin 5) (i : Fin 4) : Fin 5 := o.succAbove i

/-- Whether the cut restricts to a `2+2` cut on this quartet whose
equal-label pairs are precisely the ones paired by `r`. -/
def matchesPairing (s : Finset (Fin 5)) (o : Fin 5) (r : Fin 3) : Bool :=
  let e := pairing r
  let b := fun i => sideBit s (retained o i)
  (b e.1.1 == b e.1.2) && (b e.2.1 == b e.2.2) && (b e.1.1 != b e.2.1)

theorem edges_card : edges.card = 10 := by decide

/-- This is the exact arithmetic of the ten edges: a `2+3` cut hits six;
a singleton cut hits four, and a trivial cut hits none. -/
theorem separationCount_formula : ∀ s : Finset (Fin 5),
    separationCount s = s.card * (5-s.card) := by decide

theorem separationCount_bound : ∀ s : Finset (Fin 5),
    separationCount s ≤ (if balanced s then 6 else 4) := by decide

/-- Every `2+3` cut yields a `2+2` cut by dropping a label from its
three-element side. The matching pairing in that quartet is included. -/
theorem balanced_covered : ∀ s : Finset (Fin 5),
    balanced s = true → ∃ o : Fin 5, ∃ r : Fin 3, matchesPairing s o r = true := by decide

/-- For any fixed quartet and cut, equal-label matching is unique when it
exists. This ensures a prime is assigned to no more than one pairing. -/
theorem matchesPairing_unique :
    ∀ (s : Finset (Fin 5)) (o : Fin 5) (r t : Fin 3),
      matchesPairing s o r = true → matchesPairing s o t = true → r = t := by decide

section Weights

variable {ι : Type*}

/-- The separation weight of one pair of labels. -/
def separationWeight (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ)
    (ij : Fin 5 × Fin 5) : ℝ :=
  ∑ p ∈ P, if separates (s p) ij then w p else 0

/-- The total weight of balanced `2+3` cuts. -/
def balancedWeight (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ) : ℝ :=
  ∑ p ∈ P, if balanced (s p) then w p else 0

/-- For a quartet/pairing, this will be `log P_ν` once
`w(p) = e(p) log p` and `P_ν` is defined by the preprint. -/
def pairingWeight (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ)
    (o : Fin 5) (r : Fin 3) : ℝ :=
  ∑ p ∈ P, if matchesPairing (s p) o r then w p else 0

/-- Assign weight six to a balanced prime and at most four to any other.
This is the upper half of the preprint's equation (10). -/
theorem total_separation_le (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∑ ij ∈ edges, separationWeight P s w ij ≤
       4*(∑ p ∈ P, w p) + 2*balancedWeight P s w := by
  unfold separationWeight balancedWeight
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (separationCount (s p) : ℝ)*w p ≤
    4*w p + 2*(if balanced (s p) then w p else 0)
  have h := separationCount_bound (s p)
  by_cases hb : balanced (s p) = true
  · simp only [hb, if_true] at h ⊢
    have hc : (separationCount (s p) : ℝ) ≤ 6 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hc (hw p hp)]
  · rw [if_neg hb] at h ⊢
    have hc : (separationCount (s p) : ℝ) ≤ 4 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hc (hw p hp)]

/-- The balanced weight is bounded by the sum of the fifteen pairing weights.
It is enough that each balanced cut is counted at least once. -/
theorem balanced_le_pairing_sum (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    balancedWeight P s w ≤ ∑ or : Fin 5 × Fin 3, pairingWeight P s w or.1 or.2 := by
  unfold balancedWeight pairingWeight
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hb : balanced (s p) = true
  · rw [if_pos hb]
    obtain ⟨o,r,hpair⟩ := balanced_covered (s p) hb
    have hc := Finset.single_le_sum
      (f := fun or : Fin 5 × Fin 3 => if matchesPairing (s p) or.1 or.2 then w p else 0)
      (fun x _ => ite_nonneg (hw p hp) le_rfl) (Finset.mem_univ (o,r))
    simpa only [hpair, if_true] using hc
  · rw [if_neg hb]
    exact Finset.sum_nonneg fun x _ => ite_nonneg (hw p hp) le_rfl

/-- The actual weighted-cut inference, with the logarithmic variables left
abstract to reuse the exact arithmetic/valuation lemmas of §§3–4. -/
theorem weighted_cut_bound (P : Finset ι) (s : ι → Finset (Fin 5)) (w : ι → ℝ)
    (logS logN bound : ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hW : (∑ p ∈ P, w p) ≤ logS)
    (hpair : ∀ ij ∈ edges, logS/2 - 3*logN/2 ≤ separationWeight P s w ij)
    (hquartet : ∀ o r, pairingWeight P s w o r ≤ bound) :
    logS ≤ 15*logN + 30*bound := by
  have hlow0 : (∑ ij ∈ edges, (logS/2-3*logN/2)) ≤
      ∑ ij ∈ edges, separationWeight P s w ij := Finset.sum_le_sum hpair
  rw [Finset.sum_const, nsmul_eq_mul, edges_card] at hlow0
  have hf : balancedWeight P s w ≤ ∑ or : Fin 5 × Fin 3, pairingWeight P s w or.1 or.2 :=
    balanced_le_pairing_sum P s w hw
  have hu0 : (∑ or : Fin 5 × Fin 3, pairingWeight P s w or.1 or.2) ≤
      (∑ _ : Fin 5 × Fin 3, bound) :=
    Finset.sum_le_sum fun or _ => hquartet or.1 or.2
  have hn : (Finset.univ : Finset (Fin 5 × Fin 3)).card = 15 := by decide
  rw [Finset.sum_const, nsmul_eq_mul, hn] at hu0
  norm_num at hlow0 hu0
  linarith [total_separation_le P s w hw]

end Weights
end RudinABC
end

-- RudinABC/Rounding.lean
section
/- # The elementary rounding argument in preprint §4, equation (7)
Use twice each valuation so that the half-error bounds stay integral.
The tie is always assigned to the low side, once and for all.
-/

namespace RudinABC

/-- Whether the exponent is closer to `e` than to zero. -/
def highBit (e a : ℕ) : Bool := decide (e < 2*a)

def idealSame (e a b : ℕ) : ℕ := if highBit e a = highBit e b then e else 0

/-- The absolute error in an edge norm, expressed as two inequalities
after multiplying by 2. This is the preprint's rounding estimate. -/
theorem rounded_gcd_edge (e a b da db : ℕ)
    (ha : a≤e) (hb : b≤e) (hda : 2*min a (e-a)≤da) (hdb : 2*min b (e-b)≤db) :
    let actual := min a b + min (e-a) (e-b)
    let ideal := idealSame e a b
    2*actual ≤ 2*ideal+da+db ∧ 2*ideal ≤ 2*actual+da+db := by
  dsimp [idealSame,highBit]
  by_cases ha' : e < 2*a <;> by_cases hb' : e < 2*b <;>
    simp only [ha',hb',decide_true,decide_false,Bool.true_eq_false,
      Bool.false_eq_true,if_true,if_false] <;>
    simp only [Nat.min_def] at * <;>
    split_ifs at * <;> omega

/-- In the three pairings on a quartet, the ideal exponent divided by e
is the number of equal-label edges in the matching. -/
def matchingEqualCount (s : Finset (Fin 5)) (o : Fin 5) (r : Fin 3) : ℕ :=
  let X := pairing r
  let b := fun i => sideBit s (retained o i)
  (if b X.1.1 = b X.1.2 then 1 else 0) + (if b X.2.1 = b X.2.2 then 1 else 0)

def min3 (f : Fin 3 → ℕ) : ℕ := min (f 0) (min (f 1) (f 2))

/-- The 2-2 pattern is exactly what survives subtraction of the
common minimum; its matching term retains two copies of the exponent. -/
theorem matchingEqualCount_after_min :
    ∀ (s : Finset (Fin 5)) (o : Fin 5) (r : Fin 3),
      matchingEqualCount s o r - min3 (matchingEqualCount s o) =
        if matchesPairing s o r then 2 else 0 := by decide

theorem min3_le (f : Fin 3 → ℕ) (r : Fin 3) : min3 f ≤ f r := by
  fin_cases r <;> simp [min3]

theorem le_min3 (f : Fin 3 → ℕ) (n : ℕ) (h : ∀ r, n ≤ f r) :
    n ≤ min3 f := by
  unfold min3
  exact le_min (h 0) (le_min (h 1) (h 2))

theorem min3_attained (f : Fin 3 → ℕ) : ∃ r, min3 f = f r := by
  by_cases h01 : f 0 ≤ min (f 1) (f 2)
  · exact ⟨0,min_eq_left h01⟩
  · rw [min3,min_eq_right (le_of_not_ge h01)]
    rcases le_total (f 1) (f 2) with h | h
    · exact ⟨1,min_eq_left h⟩
    · exact ⟨2,min_eq_right h⟩

/-- Both actual and ideal minima differ by no more than half the common
budget. Subtracting the minima therefore doubles the possible error. -/
theorem after_min_error (X I : Fin 3 → ℕ) (D : ℕ)
    (h : ∀ r, 2*X r ≤ 2*I r+D ∧ 2*I r ≤ 2*X r+D) :
    ∀ r, X r-min3 X ≤ I r-min3 I+D ∧ I r-min3 I ≤ X r-min3 X+D := by
  have h1 : 2*min3 X ≤ 2*min3 I+D := by
    obtain ⟨r,hr⟩ := min3_attained I
    have hh := min3_le X r
    have hi := (h r).1
    omega
  have h2 : 2*min3 I ≤ 2*min3 X+D := by
    obtain ⟨r,hr⟩ := min3_attained X
    have hh := min3_le I r
    have hi := (h r).2
    omega
  intro r
  have hX := min3_le X r
  have hI := min3_le I r
  have hr := h r
  omega

end RudinABC
end

-- RudinABC/ArithmeticCuts.lean
section
/- # Assign one cut to each odd split prime and control the rounding
by the four or five actual differences, as in preprint equation (7). -/

namespace RudinABC
open Zsqrtd

/-- The paper's odd split primes, tested by a Gaussian factor of norm p. -/
def OddSplit (p : ℕ) : Prop := p.Prime ∧ p≠2 ∧ ∃ π : GaussianInt, normN π=p

/-- A fixed Gaussian factor for every odd split prime. Use a dummy unit
away from the split prime support. -/
noncomputable def selectedProbe (p : ℕ) : GaussianInt := by
  classical
  exact if h : OddSplit p then Classical.choose h.2.2 else 1

theorem selectedProbe_norm {p : ℕ} (hp : OddSplit p) : normN (selectedProbe p)=p := by
  simp [selectedProbe,hp,Classical.choose_spec hp.2.2]

namespace Circle

variable {N : ℕ} {q a : ℤ} (c : Circle N q a)

/-- The norm valuation e at a rational prime. -/
def exponent (p : ℕ) : ℕ := c.S.natAbs.factorization p

/-- The exponent at the fixed Gaussian prime over p (only used when split). -/
noncomputable def alpha (p : ℕ) (i : Fin 5) : ℕ :=
  multiplicity (selectedProbe p) (c.gaussian i)

/-- The cuts in the paper have one fixed nearest-endpoint bit at each label. -/
noncomputable def primeCut (p : ℕ) : Finset (Fin 5) :=
  Finset.univ.filter fun i => highBit (c.exponent p) (c.alpha p i) = true

theorem cutBit (p : ℕ) (i : Fin 5) :
    sideBit (c.primeCut p) i = highBit (c.exponent p) (c.alpha p i) := by
  simp [sideBit,primeCut]

/-- The finite set of odd split prime factors of S. -/
noncomputable def splitSupport : Finset ℕ := by
  classical
  exact c.S.natAbs.primeFactors.filter OddSplit

theorem normN_eq (i : Fin 5) : normN (c.gaussian i)=c.S.natAbs :=
  congrArg Int.natAbs (c.gauss_norm i)

theorem S_natPos : 0<c.S.natAbs := by
  exact Int.natAbs_pos.2 c.SPos.ne'

theorem alpha_complement {p : ℕ} (hs : OddSplit p) (i : Fin 5) :
    c.alpha p i + multiplicity (star (selectedProbe p)) (c.gaussian i) = c.exponent p := by
  have H := split_norm_value hs.1 hs.2.1 (selectedProbe_norm hs) (c.gauss_nonzero i)
  rw [c.normN_eq] at H
  exact H.symm

theorem alpha_le {p : ℕ} (hs : OddSplit p) (i : Fin 5) :
    c.alpha p i ≤ c.exponent p := by have H := c.alpha_complement hs i; omega

theorem rational_not_dvd_q {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hc : IsCoprime a q) (hS : p∣c.S.natAbs) : ¬p∣q.natAbs := by
  intro hq
  have hdiv := Int.dvd_gcd (Int.natCast_dvd.2 hq) (Int.natCast_dvd.2 hS)
  have h2 : p∣2 := hdiv.trans (Int.natCast_dvd_natCast.1 (c.gcd_dvd_two hc))
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h1|h2
  · exact hp.ne_one h1
  · exact hp2 h2

/-- The first inequality in equation (7), without fractions. -/
theorem alpha_deviation_bound (hq : 0<q) (hc : IsCoprime a q)
    {p : ℕ} (hp : p ∈ c.splitSupport) (i : Fin 5) :
    2*min (c.alpha p i) (c.exponent p-c.alpha p i) ≤ (c.d i).factorization p := by
  classical
  have hm := (Finset.mem_filter.1 hp)
  have hs := hm.2
  let π := selectedProbe p
  have hnorm : normN π=p := selectedProbe_norm hs
  let m := min (c.alpha p i) (c.exponent p-c.alpha p i)
  have hπ : Prime π := gauss_prime_of_normN_prime (hnorm.symm ▸ hs.1)
  have hcop : IsCoprime π (star π) :=
    (EuclideanDomain.dvd_or_coprime π (star π) hπ.irreducible).resolve_left
      (split_not_dvd_star hs.1 hs.2.1 hnorm)
  have hd₁ : π^m ∣ c.gaussian i := pow_dvd_of_le_multiplicity (min_le_left _ _)
  have he : c.exponent p-c.alpha p i = multiplicity (star π) (c.gaussian i) := by
    have hh := c.alpha_complement hs i
    change _ + multiplicity (star π) (c.gaussian i) = _ at hh
    omega
  have hd₂ : (star π)^m ∣ c.gaussian i :=
    pow_dvd_of_le_multiplicity ((min_le_right _ _).trans he.le)
  have hzp : (p:GaussianInt)^m ∣ c.gaussian i := by
    rw [natCast_normN_eq hnorm,mul_pow]
    exact hcop.pow_left.pow_right.mul_dvd hd₁ hd₂
  obtain ⟨hx,hy⟩ := (Zsqrtd.intCast_dvd ((p:ℤ)^m) (c.gaussian i)).1 (by
    simpa only [Int.cast_pow,Int.cast_natCast] using hzp)
  have hxd : (p:ℤ)^(m*2) ∣ c.x i^2 := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx 2
  have hyd : (p:ℤ)^(m*2) ∣ c.y i^2 := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hy 2
  have hqa : (p:ℤ)^(m*2) ∣ q*(c.d i:ℤ) := by
    rw [← c.diff_eq]
    exact dvd_sub hxd hyd
  have hqd : p^(m*2) ∣ q.natAbs*c.d i := by
    have h := Int.natCast_dvd.1
      (show ((p^(m*2):ℕ):ℤ) ∣ q*(c.d i:ℤ) by simpa only [Nat.cast_pow] using hqa)
    simpa [Int.natAbs_mul] using h
  have hq0 : q.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hq.ne'
  have hd0 : c.d i ≠ 0 := (c.dPos i).ne'
  have hf := (hs.1.pow_dvd_iff_le_factorization (mul_ne_zero hq0 hd0)).1 hqd
  have hqfact : q.natAbs.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (c.rational_not_dvd_q hs.1 hs.2.1 hc (Nat.dvd_of_mem_primeFactors hm.1))
  rw [Nat.factorization_mul hq0 hd0,Finsupp.add_apply,hqfact,Nat.zero_add,Nat.mul_comm m 2] at hf
  exact hf

theorem kp_factorization_split {p : ℕ} (hs : OddSplit p) {i j : Fin 5}
    (M : c.MinorData i j) :
    M.kp.factorization p = min (c.alpha p i) (c.alpha p j) +
      min (c.exponent p-c.alpha p i) (c.exponent p-c.alpha p j) := by
  rw [M.kpIsNorm]
  change (normN (gaussGcd (c.gaussian i) (c.gaussian j))).factorization p = _
  have hcS := (c.normN_eq i).trans (c.normN_eq j).symm
  have hr := split_gcd_norm_value hs.1 hs.2.1 (selectedProbe_norm hs)
    (c.gauss_nonzero i) (c.gauss_nonzero j) hcS
  simpa only [c.normN_eq,alpha,exponent] using hr

/-- No rounding loss at any prime outside the odd split support. -/
theorem kp_factorization_unselected {p : ℕ} (hp : p∉c.splitSupport)
    {i j : Fin 5} (M : c.MinorData i j) :
    M.kp.factorization p = c.exponent p := by
  classical
  by_cases hS : p ∈ c.S.natAbs.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hS
    have hfalse : ¬OddSplit p := fun hs => hp (Finset.mem_filter.2 ⟨hS,hs⟩)
    have hcS := (c.normN_eq i).trans (c.normN_eq j).symm
    rw [M.kpIsNorm]
    change (normN (gaussGcd (c.gaussian i) (c.gaussian j))).factorization p = _
    by_cases hp2 : p=2
    · subst p
      rw [ramified_gcd_norm_value (c.gauss_nonzero i) (c.gauss_nonzero j) hcS,c.normN_eq]
      rfl
    · rcases gauss_prime_or_norm hpp with hinert | hsplit
      · rw [inert_gcd_norm_value hpp hinert (c.gauss_nonzero i) (c.gauss_nonzero j) hcS,c.normN_eq]
        rfl
      · exact False.elim (hfalse ⟨hpp,hp2,hsplit⟩)
  · have he : c.exponent p=0 := by
      change p ∉ c.S.natAbs.factorization.support at hS
      exact Finsupp.notMem_support_iff.1 hS
    have hdiv : M.kp ∣ c.S.natAbs := ⟨M.k,M.normProduct.symm⟩
    have hle := (Nat.factorization_le_iff_dvd M.kpPos.ne' c.S_natPos.ne').2 hdiv p
    change M.kp.factorization p ≤ c.exponent p at hle
    omega

theorem norm_factors {p : ℕ} {i j : Fin 5} (M : c.MinorData i j) :
    M.kp.factorization p + M.k.factorization p = c.exponent p := by
  have h := Nat.factorization_mul M.kpPos.ne' M.kPos.ne'
  rw [M.normProduct] at h
  exact (congrArg (fun f : ℕ →₀ ℕ => f p) h).symm

/-- The factor (2) clears the half-error bound for (K'). -/
theorem kp_round_error (hq : 0<q) (hc : IsCoprime a q) {p : ℕ}
    (hp : p∈c.splitSupport) {i j : Fin 5} (M : c.MinorData i j) :
    let V := M.kp.factorization p
    let I := if sideBit (c.primeCut p) i=sideBit (c.primeCut p) j then c.exponent p else 0
    let D := (c.d i).factorization p+(c.d j).factorization p
    2*V ≤ 2*I+D ∧ 2*I ≤ 2*V+D := by
  classical
  have hs := (Finset.mem_filter.1 hp).2
  dsimp only
  rw [c.cutBit,c.cutBit,c.kp_factorization_split hs M]
  have h := rounded_gcd_edge (c.exponent p) (c.alpha p i) (c.alpha p j)
    ((c.d i).factorization p) ((c.d j).factorization p)
    (c.alpha_le hs i) (c.alpha_le hs j) (c.alpha_deviation_bound hq hc hp i)
    (c.alpha_deviation_bound hq hc hp j)
  simpa only [idealSame,Nat.add_assoc] using h

end Circle
end RudinABC
end

-- RudinABC/ValuationAlgebra.lean
section
/- # The integer form of the preprint's rational denominator clearing -/

namespace RudinABC

theorem factorization_mul_apply {x y : ℕ} (hx : x≠0) (hy : y≠0) (p : ℕ) :
    (x*y).factorization p = x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul hx hy,Finsupp.add_apply]

theorem factorization_pow_apply (x k p : ℕ) :
    (x^k).factorization p = k*x.factorization p := by
  simp [Nat.factorization_pow,Finsupp.smul_apply]

theorem factorization_gcd_apply {x y : ℕ} (hx : x≠0) (hy : y≠0) (p : ℕ) :
    (x.gcd y).factorization p = min (x.factorization p) (y.factorization p) := by
  rw [Nat.factorization_gcd hx hy,Finsupp.inf_apply]

theorem factorization_div_apply {x y : ℕ} (h : y∣x) (p : ℕ) :
    (x/y).factorization p = x.factorization p-y.factorization p := by
  rw [Nat.factorization_div h,Finsupp.tsub_apply]

/-- If the valuations of (X/P²) have absolute value bounded by the
valuations of (D), then (D X/P²) is an integer dividing (D²).
This is precisely the paper's `D₀ t_ν` and its size estimate. -/
theorem clear_rounding_denominator {X P D : ℕ} (hX : 0<X) (hP : 0<P) (hD : 0<D)
    (h : ∀ p, X.factorization p ≤ 2*P.factorization p+D.factorization p ∧
      2*P.factorization p ≤ X.factorization p+D.factorization p) :
    ∃ T : ℕ, 0<T ∧ D*X=P^2*T ∧ T∣D^2 := by
  have hPX : P^2∣D*X := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hP.ne') (mul_ne_zero hD.ne' hX.ne')).1
    intro p
    rw [factorization_pow_apply,factorization_mul_apply hD.ne' hX.ne']
    have hp := (h p).2
    omega
  let T := D*X/(P^2)
  have hTprod : T*P^2 = D*X := Nat.div_mul_cancel hPX
  have hT : 0<T := by
    by_contra! hz
    have hzz : T=0 := Nat.eq_zero_of_le_zero hz
    have hpos := Nat.mul_pos hD hX
    rw [hzz,zero_mul] at hTprod
    omega
  refine ⟨T,hT,by rw [mul_comm (P^2) T,hTprod],?_⟩
  apply (Nat.factorization_le_iff_dvd hT.ne' (pow_ne_zero _ hD.ne')).1
  intro p
  have hh := congrArg (fun x : ℕ => x.factorization p) hTprod
  rw [factorization_mul_apply hT.ne' (pow_ne_zero _ hP.ne'),factorization_pow_apply,
      factorization_mul_apply hD.ne' hX.ne'] at hh
  rw [factorization_pow_apply]
  have hi := (h p).1
  omega

/-- Factoring a product over a set of distinct primes selects exactly the
valuation of that prime, if retained. -/
theorem prime_product_factorization (T : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p∈T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p^(e p)).factorization r = if r∈T then e r else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp' => pow_ne_zero _ (hp p hp').ne_zero)]
  calc
    _ = ∑ p ∈ T, if p=r then e p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp'
      rw [(hp p hp').factorization_pow,Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' T r e

/-- Per-place positive parts of a prime-factor product specialize the
abstract weights in the cut proof. -/
theorem log_prime_product (T : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p∈T, p.Prime) :
    Real.log (↑(∏ p ∈ T, p^(e p)) : ℝ) =
      ∑ p ∈ T, (e p : ℝ)*Real.log (p:ℝ) := by
  push_cast
  rw [Real.log_prod (fun p hp' => pow_ne_zero _ (by exact_mod_cast (hp p hp').ne_zero))]
  simp only [Real.log_pow]

theorem min3_mul (e : ℕ) (f : Fin 3 → ℕ) :
    min3 (fun r => e*f r) = e*min3 f := by
  simp [min3,min_mul_mul_left]

end RudinABC
end

-- RudinABC/ABC.lean
section
/-
# The classical finite-exceptions hypothesis and the quarter-power form

The definitions of `radical` and the exceptional set match DeepMind's
`FormalConjectures/Wikipedia/ABC.lean`. The conjecture is a theorem argument,
with the finite exception set used at exponent 5/4.
-/

namespace RudinABC

/-- Product of the distinct prime factors, including the empty product. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- This predicate spells out the conclusion of the upstream `ABC.abc` verbatim. -/
def ABCExceptions (ε : ℝ) : Set (ℕ × ℕ × ℕ) :=
  {(a, b, c) : ℕ × ℕ × ℕ |
    0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}

/-- Equation (1) in the preprint at ε=1/4, raised to the fourth power.
The positive natural constant absorbs the fourth power of the real constant. -/
def abcAtQuarter : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
    a + b = c → c^4 ≤ K * (radical (a*b*c))^5

theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

/-- A finite list of exceptional triples gives a uniform natural constant, with
no need for any numerical bound on the exceptional triples. -/
theorem abcAtQuarter_of_finite (h : (ABCExceptions (1/4)).Finite) : abcAtQuarter := by
  classical
  let F := h.toFinset
  let K : ℕ := 1 + ∑ t ∈ F, t.2.2 ^ 4
  refine ⟨K, by simp [K], ?_⟩
  intro a b c ha hb hc hpair habc
  by_cases hmem : (a,b,c) ∈ ABCExceptions (1/4)
  · have hF : (a,b,c) ∈ F := by simpa [F] using hmem
    have hsum : c^4 ≤ ∑ t ∈ F, t.2.2 ^ 4 :=
      Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => t.2.2 ^ 4)
        (fun _ _ => Nat.zero_le _) hF
    have hKR : K ≤ K * (radical (a*b*c))^5 := by
      conv_lhs => rw [← mul_one K]
      have hR : 0 < (radical (a*b*c))^5 := pow_pos (radical_pos _) _
      exact Nat.mul_le_mul_left K (by omega)
    have hSK : (∑ t ∈ F, t.2.2 ^ 4) ≤ K := by simp [K]
    exact hsum.trans (hSK.trans hKR)
  · have hle : (c : ℝ) ≤ (radical (a*b*c) : ℝ) ^ (1 + (1/4 : ℝ)) := by
      apply le_of_not_gt
      intro hlt
      exact hmem ⟨ha, hb, hc, hpair, habc, hlt⟩
    have hpow :
        ((radical (a*b*c) : ℝ) ^ (1 + (1/4 : ℝ))) ^ (4 : ℕ) =
          (radical (a*b*c) : ℝ) ^ (5 : ℕ) := by
      calc
        _ = (radical (a*b*c) : ℝ) ^ ((1 + (1/4 : ℝ)) * (4 : ℝ)) := by
          rw [Real.rpow_mul (by positivity)]
          exact (Real.rpow_natCast _ 4).symm
        _ = (radical (a*b*c) : ℝ) ^ ((5 : ℕ) : ℝ) := by norm_num
        _ = _ := Real.rpow_natCast _ 5
    have hnat : c^4 ≤ radical (a*b*c)^5 := by
      exact_mod_cast (pow_le_pow_left₀ (by positivity) hle 4).trans hpow.le
    have hk : 1 ≤ K := by simp [K]
    have hrK := Nat.mul_le_mul_right (radical (a*b*c)^5) hk
    rw [one_mul] at hrK
    exact hnat.trans hrK

end RudinABC
end

-- RudinABC/QuarticBound.lean
section
/- # Apply classical abc to the three terms in the quartic (preprint §4)
This file starts with the exact integer quartic equation. The extraction of
its coefficients from the rounded Gaussian valuations belongs to Factorization.
-/

namespace RudinABC

theorem abc_radical_eq_factor_radical (n : ℕ) : radical n = UniqueFactorizationMonoid.radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

private theorem pairwise_coprime_add {a b : ℕ} (h : Nat.Coprime a b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a (a+b) := Nat.coprime_self_add_right.2 h
  have hbc : Nat.Coprime b (a+b) := Nat.coprime_add_self_right.2 h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals
    first
    | exact (hxy rfl).elim
    | exact h
    | exact h.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm

/-- The preprint's gcd divides the coefficient product because at most one
of its paired factors can contain a given prime. The proof uses the stronger
two-coefficient divisibility and then includes the third. -/
private theorem quartic_gcd_dvd (c₁ c₂ c₃ P₁ P₂ : ℕ) (hP : Nat.Coprime P₁ P₂) :
    Nat.gcd (c₁*P₁^4) (c₂*P₂^4) ∣ c₁*c₂*c₃ := by
  let G := Nat.gcd (c₁*P₁^4) (c₂*P₂^4)
  have h₁ : G ∣ (c₁*c₂)*P₁^4 := by
    rw [show (c₁*c₂)*P₁^4 = (c₁*P₁^4)*c₂ by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have h₂ : G ∣ (c₁*c₂)*P₂^4 := by
    rw [show (c₁*c₂)*P₂^4 = (c₂*P₂^4)*c₁ by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have h := Nat.dvd_gcd h₁ h₂
  have hh : Nat.Coprime (P₁^4) (P₂^4) := (hP.pow_left 4).pow_right 4
  rw [Nat.gcd_mul_left, hh.gcd_eq_one, Nat.mul_one] at h
  exact dvd_mul_of_dvd_left h c₃

/-- Equation (8) of the paper yields equation (9) at exponent one-quarter.
The bound (K N^{540}) is what results from clearing the rational exponents,
not an effective bound on the abc constant (K). -/
theorem quartic_bound_of_abc_constant (K : ℕ)
    (hABC : ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^4 ≤ K*(radical (a*b*c))^5)
    (N c₁ c₂ c₃ P₁ P₂ P₃ : ℕ)
    (hc₁ : 0<c₁) (hc₂ : 0<c₂) (hc₃ : 0<c₃)
    (hp₁ : 0<P₁) (hp₂ : 0<P₂) (hp₃ : 0<P₃)
    (hcs₁ : c₁ ≤ N^20) (hcs₂ : c₂ ≤ N^20) (hcs₃ : c₃ ≤ N^20)
    (hP : Nat.Coprime P₁ P₂)
    (hquartic : c₁*P₁^4+c₂*P₂^4 = c₃*P₃^4) :
    max P₁ (max P₂ P₃) ≤ K*N^540 := by
  let A := c₁*P₁^4
  let B := c₂*P₂^4
  let C := c₃*P₃^4
  let G := A.gcd B
  let a := A/G
  let b := B/G
  let c := C/G
  let M := max P₁ (max P₂ P₃)
  let cp := c₁*c₂*c₃
  let pp := P₁*P₂*P₃
  have hA : 0<A := by positivity
  have hB : 0<B := by positivity
  have hC : 0<C := by positivity
  have hG : 0<G := Nat.gcd_pos_of_pos_left _ hA
  have hM : 0<M := hp₁.trans_le (le_max_left _ _)
  have hGa : a*G=A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hGb : b*G=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have heq : A+B=C := hquartic
  have hcDvd : G ∣ C := by
    rw [← heq]
    exact Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  have hGc : c*G=C := Nat.div_mul_cancel hcDvd
  have hsum : a+b=c := by
    apply Nat.eq_of_mul_eq_mul_right hG
    simpa only [Nat.add_mul,hGa,hGb,hGc] using hquartic
  have ha : 0<a := by
    by_contra! h
    have he : a=0 := Nat.eq_zero_of_le_zero h
    simp only [he,zero_mul] at hGa
    omega
  have hb : 0<b := by
    by_contra! h
    have he : b=0 := Nat.eq_zero_of_le_zero h
    simp only [he,zero_mul] at hGb
    omega
  have hc : 0<c := by omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG
  have hABC' : c^4 ≤ K*(radical (a*b*c))^5 := by
    apply hABC _ _ _ ha hb hc
    · rw [← hsum]
      exact pairwise_coprime_add hcop
    · exact hsum
  have hcp : cp ≤ N^60 := by
    calc
      cp ≤ N^20*N^20*N^20 := Nat.mul_le_mul (Nat.mul_le_mul hcs₁ hcs₂) hcs₃
      _ = _ := by ring
  have hGbd : G ≤ N^60 :=
    (Nat.le_of_dvd (by positivity : 0<cp) (quartic_gcd_dvd c₁ c₂ c₃ P₁ P₂ hP)).trans hcp
  have hpp : pp ≤ M^3 := by
    have h₁ : P₁ ≤ M := le_max_left _ _
    have h₂ : P₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : P₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    calc
      pp ≤ M*M*M := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
      _ = _ := by ring
  have hd : a*b*c ∣ A*B*C := mul_dvd_mul (mul_dvd_mul ⟨G,hGa.symm⟩ ⟨G,hGb.symm⟩) ⟨G,hGc.symm⟩
  have hr : radical (a*b*c) ∣ radical (A*B*C) := by
    rw [abc_radical_eq_factor_radical, abc_radical_eq_factor_radical]
    exact UniqueFactorizationMonoid.radical_dvd_radical hd (by positivity)
  have hr2 : radical (A*B*C) ∣ cp*pp := by
    have hprod : A*B*C = cp*pp^4 := by dsimp [A,B,C,cp,pp]; ring
    rw [hprod, abc_radical_eq_factor_radical]
    apply dvd_trans (UniqueFactorizationMonoid.radical_mul_dvd (a := cp) (b := pp^4))
    rw [UniqueFactorizationMonoid.radical_pow _ (by decide : (4:ℕ)≠0)]
    exact mul_dvd_mul UniqueFactorizationMonoid.radical_dvd_self UniqueFactorizationMonoid.radical_dvd_self
  have hrad : radical (a*b*c) ≤ N^60*M^3 := by
    exact (Nat.le_of_dvd (by positivity : 0<cp*pp) (hr.trans hr2)).trans (Nat.mul_le_mul hcp hpp)
  have h₁ : P₁^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₁^4) (show 1≤c₁ by omega)
    dsimp [C]
    rw [one_mul] at h
    omega
  have h₂ : P₂^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₂^4) (show 1≤c₂ by omega)
    dsimp [C]
    rw [one_mul] at h
    omega
  have h₃ : P₃^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₃^4) (show 1≤c₃ by omega)
    simpa [C] using h
  have hMC : M^4 ≤ C := by
    unfold M
    rcases le_total P₁ (max P₂ P₃) with hh|hh
    · rw [max_eq_right hh]
      rcases le_total P₂ P₃ with hh'|hh'
      · simpa [max_eq_right hh'] using h₃
      · simpa [max_eq_left hh'] using h₂
    · simpa [max_eq_left hh] using h₁
  have hfinal : M^16 ≤ K*N^540*M^15 := calc
    _ = (M^4)^4 := by ring
    _ ≤ C^4 := Nat.pow_le_pow_left hMC 4
    _ = c^4*G^4 := by rw [← hGc,mul_pow]
    _ ≤ (K*(radical (a*b*c))^5)*(N^60)^4 :=
      Nat.mul_le_mul hABC' (Nat.pow_le_pow_left hGbd 4)
    _ ≤ (K*(N^60*M^3)^5)*(N^60)^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 5))
    _ = _ := by ring
  have hlast : M*M^15 ≤ (K*N^540)*M^15 := by
    rwa [show M*M^15=M^16 by ring]
  exact Nat.le_of_mul_le_mul_right hlast (by positivity)

end RudinABC
end

-- RudinABC/QuarticExtract.lean
section
/- # From the exact valuations to one quartic for each quartet -/

namespace RudinABC

abbrev EdgeIndex := {ij : Fin 5 × Fin 5 // ij ∈ edges}

def edgeIndex (i j : Fin 5) (h : i<j) : EdgeIndex :=
  ⟨(i,j), by simp [edges,h]⟩

theorem edgeIndex_lt (e : EdgeIndex) : e.1.1<e.1.2 :=
  (Finset.mem_filter.1 e.2).2

theorem pairing_lt1 : ∀ r : Fin 3, (pairing r).1.1 < (pairing r).1.2 := by decide
theorem pairing_lt2 : ∀ r : Fin 3, (pairing r).2.1 < (pairing r).2.2 := by decide

def quartetEdge1 (o : Fin 5) (r : Fin 3) : EdgeIndex :=
  edgeIndex (retained o (pairing r).1.1) (retained o (pairing r).1.2)
    (Fin.strictMono_succAbove o (pairing_lt1 r))

def quartetEdge2 (o : Fin 5) (r : Fin 3) : EdgeIndex :=
  edgeIndex (retained o (pairing r).2.1) (retained o (pairing r).2.2)
    (Fin.strictMono_succAbove o (pairing_lt2 r))

namespace Circle
variable {N : ℕ} {q a : ℤ} (c : Circle N q a)

abbrev Minors := ∀ e : EdgeIndex, c.MinorData e.1.1 e.1.2

noncomputable def allMinors (hq : 0<q) (hc : IsCoprime a q) : c.Minors :=
  fun e => Classical.choice (c.exists_minor_data hq hc (edgeIndex_lt e))

def pairA (M : c.Minors) (o : Fin 5) (r : Fin 3) : ℕ :=
  (M (quartetEdge1 o r)).jminus*(M (quartetEdge2 o r)).jminus

def pairX (M : c.Minors) (o : Fin 5) (r : Fin 3) : ℕ :=
  (M (quartetEdge1 o r)).kp*(M (quartetEdge2 o r)).kp

theorem pairA_pos (M : c.Minors) (o : Fin 5) (r : Fin 3) : 0<c.pairA M o r :=
  Nat.mul_pos (M _).minusPos (M _).minusPos

theorem pairX_pos (M : c.Minors) (o : Fin 5) (r : Fin 3) : 0<c.pairX M o r :=
  Nat.mul_pos (M _).kpPos (M _).kpPos

theorem pairA_bound (M : c.Minors) (o : Fin 5) (r : Fin 3) : c.pairA M o r ≤ N^4 := by
  calc
    _ ≤ N^2*N^2 := Nat.mul_le_mul (M _).minusBound (M _).minusBound
    _ = _ := by ring

/-- The original Plücker equation with each (D_{ij}) an actual
integer minor. No Gaussian valuation approximation is used here. -/
theorem quartet_plucker (M : c.Minors) (hq : q≠0) (o : Fin 5) :
    c.pairA M o 0*(c.pairX M o 0)^2+c.pairA M o 1*(c.pairX M o 1)^2 =
      c.pairA M o 2*(c.pairX M o 2)^2 := by
  let b (i : Fin 4) := (c.A (retained o i),c.B (retained o i))
  have h₁ (r : Fin 3) :
      minor (b (pairing r).1.1) (b (pairing r).1.2) =
        q*((M (quartetEdge1 o r)).jminus:ℤ)*((M (quartetEdge1 o r)).kp:ℤ)^2 := by
    have h := (M (quartetEdge1 o r)).DEq
    change c.D (retained o (pairing r).1.1) (retained o (pairing r).1.2) = _ at h
    rw [show minor (b (pairing r).1.1) (b (pairing r).1.2) =
       c.D (retained o (pairing r).1.1) (retained o (pairing r).1.2) by rfl,h]
    ring
  have h₂ (r : Fin 3) :
      minor (b (pairing r).2.1) (b (pairing r).2.2) =
        q*((M (quartetEdge2 o r)).jminus:ℤ)*((M (quartetEdge2 o r)).kp:ℤ)^2 := by
    have h := (M (quartetEdge2 o r)).DEq
    change c.D (retained o (pairing r).2.1) (retained o (pairing r).2.2) = _ at h
    rw [show minor (b (pairing r).2.1) (b (pairing r).2.2) =
       c.D (retained o (pairing r).2.1) (retained o (pairing r).2.2) by rfl,h]
    ring
  have H := plucker_cancel_common_factor (b 0) (b 1) (b 2) (b 3) q _ _ _ _ _ _ _ _ _ _ _ _ hq
    (h₁ 0) (h₂ 0) (h₁ 1) (h₂ 1) (h₁ 2) (h₂ 2)
  exact_mod_cast H

def budget (o : Fin 5) : ℕ :=
  c.d (retained o 0)*c.d (retained o 1)*c.d (retained o 2)*c.d (retained o 3)

theorem budget_pos (o : Fin 5) : 0<c.budget o :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (c.dPos _) (c.dPos _)) (c.dPos _)) (c.dPos _)

theorem budget_bound (o : Fin 5) : c.budget o ≤ N^4 := by
  calc
    _ ≤ N*N*N*N := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (c.dLt _).le (c.dLt _).le) (c.dLt _).le) (c.dLt _).le
    _ = _ := by ring

theorem budgetVal (o : Fin 5) (p : ℕ) :
    (c.budget o).factorization p = (c.d (retained o 0)).factorization p+
      (c.d (retained o 1)).factorization p+(c.d (retained o 2)).factorization p+
      (c.d (retained o 3)).factorization p := by
  have h0 := (c.dPos (retained o 0)).ne'
  have h1 := (c.dPos (retained o 1)).ne'
  have h2 := (c.dPos (retained o 2)).ne'
  have h3 := (c.dPos (retained o 3)).ne'
  unfold budget
  rw [factorization_mul_apply (mul_ne_zero (mul_ne_zero h0 h1) h2) h3,
    factorization_mul_apply (mul_ne_zero h0 h1) h2,factorization_mul_apply h0 h1]

theorem budgetValMatching (o : Fin 5) (p : ℕ) (r : Fin 3) :
    (c.budget o).factorization p =
      (c.d (quartetEdge1 o r).1.1).factorization p+(c.d (quartetEdge1 o r).1.2).factorization p+
      ((c.d (quartetEdge2 o r).1.1).factorization p+(c.d (quartetEdge2 o r).1.2).factorization p) := by
  rw [c.budgetVal]
  fin_cases r <;> simp [quartetEdge1,quartetEdge2,edgeIndex,pairing] <;> omega

noncomputable def pairingSupport (o : Fin 5) (r : Fin 3) : Finset ℕ :=
  c.splitSupport.filter fun p => matchesPairing (c.primeCut p) o r = true

noncomputable def pairingProduct (o : Fin 5) (r : Fin 3) : ℕ :=
  ∏ p ∈ c.pairingSupport o r, p^(c.exponent p)

theorem pairingSupport_prime (o : Fin 5) (r : Fin 3) :
    ∀ p∈c.pairingSupport o r, p.Prime := by
  classical
  intro p hp
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1

theorem pairingProduct_pos (o : Fin 5) (r : Fin 3) : 0<c.pairingProduct o r :=
  Finset.prod_pos (fun p hp => Nat.pow_pos (c.pairingSupport_prime o r p hp).pos)

theorem pairingProduct_factor (o : Fin 5) (r : Fin 3) (p : ℕ) :
    (c.pairingProduct o r).factorization p = if p∈c.pairingSupport o r then c.exponent p else 0 :=
  prime_product_factorization _ _ (c.pairingSupport_prime o r) p

theorem pairingProducts_coprime (o : Fin 5) {r t : Fin 3} (h : r≠t) :
    Nat.Coprime (c.pairingProduct o r) (c.pairingProduct o t) := by
  classical
  apply Nat.coprime_of_dvd
  intro p hp hr ht
  have hr' := (hp.dvd_iff_one_le_factorization (c.pairingProduct_pos o r).ne').1 hr
  have ht' := (hp.dvd_iff_one_le_factorization (c.pairingProduct_pos o t).ne').1 ht
  rw [c.pairingProduct_factor] at hr' ht'
  have hmr : p∈c.pairingSupport o r := by by_contra H; simp [H] at hr'
  have hmt : p∈c.pairingSupport o t := by by_contra H; simp [H] at ht'
  exact h (matchesPairing_unique (c.primeCut p) o r t
    (Finset.mem_filter.1 hmr).2 (Finset.mem_filter.1 hmt).2)

theorem pairingProduct_log (o : Fin 5) (r : Fin 3) :
    Real.log (c.pairingProduct o r:ℝ) =
      pairingWeight c.splitSupport c.primeCut
        (fun p => (c.exponent p:ℝ)*Real.log (p:ℝ)) o r := by
  unfold pairingProduct pairingWeight
  rw [log_prime_product _ _ (c.pairingSupport_prime o r),pairingSupport,Finset.sum_filter]

/-- Budget accumulation across the two disjoint edges of one quartet matching. -/
theorem pairing_rounded (M : c.Minors) (hq : 0<q) (hc : IsCoprime a q)
    (o : Fin 5) {p : ℕ} (hp : p∈c.splitSupport) (r : Fin 3) :
    let X := (c.pairX M o r).factorization p
    let I := c.exponent p*matchingEqualCount (c.primeCut p) o r
    let D := (c.budget o).factorization p
    2*X ≤ 2*I+D ∧ 2*I ≤ 2*X+D := by
  dsimp only
  have h₁ := c.kp_round_error hq hc hp (M (quartetEdge1 o r))
  have h₂ := c.kp_round_error hq hc hp (M (quartetEdge2 o r))
  dsimp only at h₁ h₂
  rw [pairX,factorization_mul_apply (M _).kpPos.ne' (M _).kpPos.ne',c.budgetValMatching o p r]
  let w (E : EdgeIndex) :=
    if sideBit (c.primeCut p) E.1.1=sideBit (c.primeCut p) E.1.2 then c.exponent p else 0
  have scale (P : Prop) [Decidable P] :
      c.exponent p*(if P then 1 else 0) = (if P then c.exponent p else 0) := by
    split_ifs <;> simp
  have hknown : c.exponent p*matchingEqualCount (c.primeCut p) o r =
      w (quartetEdge1 o r)+w (quartetEdge2 o r) := by
    dsimp only [matchingEqualCount,w,quartetEdge1,quartetEdge2,edgeIndex]
    rw [Nat.mul_add,scale,scale]
  rw [hknown]
  dsimp only [w]
  omega

/-- GCD of the three products of the original squared Gaussian gcd norms. -/
def quartetGcd (M : c.Minors) (o : Fin 5) : ℕ :=
  (c.pairX M o 0).gcd ((c.pairX M o 1).gcd (c.pairX M o 2))

theorem quartetGcd_pos (M : c.Minors) (o : Fin 5) : 0<c.quartetGcd M o :=
  Nat.gcd_pos_of_pos_left _ (c.pairX_pos M o 0)

theorem quartetGcd_dvd (M : c.Minors) (o : Fin 5) (r : Fin 3) :
    c.quartetGcd M o ∣ c.pairX M o r := by
  have h : c.quartetGcd M o ∣ (c.pairX M o 1).gcd (c.pairX M o 2) :=
    Nat.gcd_dvd_right _ _
  fin_cases r
  · exact Nat.gcd_dvd_left _ _
  · exact h.trans (Nat.gcd_dvd_left _ _)
  · exact h.trans (Nat.gcd_dvd_right _ _)

theorem quartetGcd_factorization (M : c.Minors) (o : Fin 5) (p : ℕ) :
    (c.quartetGcd M o).factorization p = min3 (fun r => (c.pairX M o r).factorization p) := by
  unfold quartetGcd min3
  rw [factorization_gcd_apply (c.pairX_pos M o 0).ne' (Nat.gcd_pos_of_pos_left _ (c.pairX_pos M o 1)).ne',
    factorization_gcd_apply (c.pairX_pos M o 1).ne' (c.pairX_pos M o 2).ne']

/-- The two valuation inequalities for the rational (t_ν) appearing
immediately before the preprint's quartic equation (8). -/
theorem divided_valuation_error (M : c.Minors) (hq : 0<q) (hc : IsCoprime a q)
    (o : Fin 5) (p : ℕ) (r : Fin 3) :
    let X := (c.pairX M o r/c.quartetGcd M o).factorization p
    let I := 2*(c.pairingProduct o r).factorization p
    let D := (c.budget o).factorization p
    X ≤ I+D ∧ I ≤ X+D := by
  classical
  dsimp only
  rw [factorization_div_apply (c.quartetGcd_dvd M o r),c.quartetGcd_factorization,c.pairingProduct_factor]
  by_cases hp : p∈c.splitSupport
  · let X := fun r => (c.pairX M o r).factorization p
    let I := fun r => c.exponent p*matchingEqualCount (c.primeCut p) o r
    have H := after_min_error X I ((c.budget o).factorization p)
      (fun r => c.pairing_rounded M hq hc o hp r) r
    have hI : I r-min3 I = 2*(if p∈c.pairingSupport o r then c.exponent p else 0) := by
      unfold I
      rw [min3_mul,← Nat.mul_sub_left_distrib,matchingEqualCount_after_min]
      have hm : p∈c.pairingSupport o r ↔ matchesPairing (c.primeCut p) o r = true := by
        simp [pairingSupport,hp]
      rw [if_congr hm rfl rfl]
      split_ifs <;> omega
    rw [hI] at H
    exact H
  · have hP : p∉c.pairingSupport o r := fun hp' => hp (Finset.mem_filter.1 hp').1
    have hX (k : Fin 3) : (c.pairX M o k).factorization p = c.exponent p+c.exponent p := by
      rw [pairX,factorization_mul_apply (M _).kpPos.ne' (M _).kpPos.ne',
        c.kp_factorization_unselected hp,c.kp_factorization_unselected hp]
    simp [hP,hX,min3]

/-- Assemble (c_r P_r^4) from the divided Plücker coefficients and the
bounded denominator, without making any choice of integer signs. -/
theorem exists_quartic (M : c.Minors) (hq : 0<q) (hc : IsCoprime a q) (o : Fin 5) :
    ∃ C : Fin 3 → ℕ, (∀ r, 0<C r ∧ C r≤N^20) ∧
      C 0*(c.pairingProduct o 0)^4+C 1*(c.pairingProduct o 1)^4 =
        C 2*(c.pairingProduct o 2)^4 := by
  let H := c.quartetGcd M o
  let D := c.budget o
  let X := c.pairX M o
  let A := c.pairA M o
  let P := c.pairingProduct o
  have hH : 0<H := c.quartetGcd_pos M o
  have hD : 0<D := c.budget_pos o
  have hdiv (r : Fin 3) : X r/H*H=X r :=
    Nat.div_mul_cancel (c.quartetGcd_dvd M o r)
  have hDivPos (r : Fin 3) : 0<X r/H := by
    by_contra! hz
    have hz0 : X r/H=0 := Nat.eq_zero_of_le_zero hz
    have hp := c.pairX_pos M o r
    have hprod := hdiv r
    rw [hz0,zero_mul] at hprod
    change 0 < X r at hp
    omega
  have ht (r : Fin 3) : ∃ t : ℕ, 0<t ∧ D*(X r/H)=P r^2*t ∧ t∣D^2 :=
    clear_rounding_denominator (hDivPos r) (c.pairingProduct_pos o r) hD
      (fun p => c.divided_valuation_error M hq hc o p r)
  choose T hT using ht
  let C := fun r => A r*(T r)^2
  have hcBd (r : Fin 3) : 0<C r ∧ C r≤N^20 := by
    refine ⟨Nat.mul_pos (c.pairA_pos M o r) (Nat.pow_pos (hT r).1),?_⟩
    have htd : T r ≤ D^2 := Nat.le_of_dvd (Nat.pow_pos hD) (hT r).2.2
    have htn : T r ≤ N^8 := by
      calc
        _ ≤ D^2 := htd
        _ ≤ (N^4)^2 := Nat.pow_le_pow_left (c.budget_bound o) 2
        _ = _ := by ring
    calc
      C r ≤ N^4*(N^8)^2 :=
        Nat.mul_le_mul (c.pairA_bound M o r) (Nat.pow_le_pow_left htn 2)
      _ = _ := by ring
  have hDX (r : Fin 3) : D*X r = H*(P r^2*T r) := by
    calc
      _ = D*((X r/H)*H) := by rw [hdiv r]
      _ = H*(D*(X r/H)) := by ring
      _ = _ := by rw [(hT r).2.1]
  have hterm (r : Fin 3) : D^2*(A r*(X r)^2)=H^2*(C r*(P r)^4) := by
    calc
      _ = A r*(D*X r)^2 := by ring
      _ = _ := by rw [hDX]; unfold C; ring
  refine ⟨C,hcBd,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hH.ne')
  rw [mul_add,← hterm 0,← hterm 1,← hterm 2,← mul_add]
  exact congrArg (fun n : ℕ => D^2*n) (c.quartet_plucker M hq.ne' o)

/-- Equation (9) uniformly across the five quartets and three pairings. -/
theorem pairing_polynomial (M : c.Minors) (hq : 0<q) (hc : IsCoprime a q)
    (K : ℕ) (hABC : ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^4 ≤ K*(radical (a*b*c))^5) (o : Fin 5) (r : Fin 3) :
    c.pairingProduct o r ≤ K*N^540 := by
  obtain ⟨C,hC,hqE⟩ := c.exists_quartic M hq hc o
  have hb := quartic_bound_of_abc_constant K hABC N (C 0) (C 1) (C 2)
    (c.pairingProduct o 0) (c.pairingProduct o 1) (c.pairingProduct o 2)
    (hC 0).1 (hC 1).1 (hC 2).1 (c.pairingProduct_pos o 0)
    (c.pairingProduct_pos o 1) (c.pairingProduct_pos o 2)
    (hC 0).2 (hC 1).2 (hC 2).2
    (c.pairingProducts_coprime o (by decide : (0:Fin 3)≠1)) hqE
  apply le_trans _ hb
  fin_cases r
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end Circle
end RudinABC
end

-- RudinABC/CutSpecialization.lean
section
/- # Apply the weighted cut to the actual Gaussian valuations (preprint §5) -/

namespace RudinABC.Circle

variable {N : ℕ} {q a : ℤ} (c : Circle N q a)

noncomputable def separationSupport (e : EdgeIndex) : Finset ℕ :=
  c.splitSupport.filter fun p => separates (c.primeCut p) e.1 = true

noncomputable def separationProduct (e : EdgeIndex) : ℕ :=
  ∏ p ∈ c.separationSupport e, p^(c.exponent p)

theorem separationSupport_prime (e : EdgeIndex) :
    ∀ p∈c.separationSupport e, p.Prime := by
  classical
  intro p hp
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1

theorem separationProduct_pos (e : EdgeIndex) : 0<c.separationProduct e :=
  Finset.prod_pos fun p hp => Nat.pow_pos (c.separationSupport_prime e p hp).pos

theorem separationProduct_factor (e : EdgeIndex) (p : ℕ) :
    (c.separationProduct e).factorization p =
      if p∈c.separationSupport e then c.exponent p else 0 :=
  prime_product_factorization _ _ (c.separationSupport_prime e) p

theorem separationProduct_log (e : EdgeIndex) :
    Real.log (c.separationProduct e:ℝ) =
      separationWeight c.splitSupport c.primeCut
        (fun p => (c.exponent p:ℝ)*Real.log (p:ℝ)) e.1 := by
  unfold separationProduct separationWeight
  rw [log_prime_product _ _ (c.separationSupport_prime e),separationSupport,Finset.sum_filter]

/-- Exponentiating the needed side of the valuation estimate gives
(K_{ij}^2\mid W_{ij}^2d_i d_j). -/
theorem K_sq_divides_sep (hq : 0<q) (hc : IsCoprime a q)
    (e : EdgeIndex) (M : c.MinorData e.1.1 e.1.2) :
    M.k^2 ∣ (c.separationProduct e)^2*c.d e.1.1*c.d e.1.2 := by
  classical
  have hW := (c.separationProduct_pos e).ne'
  have hdi := (c.dPos e.1.1).ne'
  have hdj := (c.dPos e.1.2).ne'
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ M.kPos.ne')
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hW) hdi) hdj)).1
  intro p
  rw [factorization_mul_apply (mul_ne_zero (pow_ne_zero _ hW) hdi) hdj,
    factorization_mul_apply (pow_ne_zero _ hW) hdi,factorization_pow_apply,
    factorization_pow_apply,c.separationProduct_factor]
  by_cases hp : p∈c.splitSupport
  · have hV := c.norm_factors (p := p) M
    have hE := c.kp_round_error hq hc hp M
    dsimp only at hE
    have hm : p∈c.separationSupport e ↔ separates (c.primeCut p) e.1 = true := by
      simp [separationSupport,hp]
    rw [if_congr hm rfl rfl]
    cases hi : sideBit (c.primeCut p) e.1.1 <;>
      cases hj : sideBit (c.primeCut p) e.1.2 <;>
      simp [separates,hi,hj] at hE ⊢ <;> omega
  · have hV := c.norm_factors (p := p) M
    have hZero := c.kp_factorization_unselected hp M
    have hh : p∉c.separationSupport e := fun hm => hp (Finset.mem_filter.1 hm).1
    rw [if_neg hh]
    omega

/-- The lower edge contribution used in the weighted-cut proof. -/
theorem separation_lower (hq : 0<q) (hc : IsCoprime a q) (e : EdgeIndex)
    (M : c.MinorData e.1.1 e.1.2) (hN : 0<N) :
    Real.log (c.S.natAbs:ℝ)/2-3*Real.log (N:ℝ)/2 ≤
      separationWeight c.splitSupport c.primeCut
        (fun p => (c.exponent p:ℝ)*Real.log (p:ℝ)) e.1 := by
  have hS : 0<(c.S.natAbs:ℝ) := by exact_mod_cast c.S_natPos
  have hK : 0<(M.k:ℝ) := by exact_mod_cast M.kPos
  have hW : 0<(c.separationProduct e:ℝ) := by exact_mod_cast c.separationProduct_pos e
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hdi : 0<(c.d e.1.1:ℝ) := by exact_mod_cast c.dPos e.1.1
  have hdj : 0<(c.d e.1.2:ℝ) := by exact_mod_cast c.dPos e.1.2
  have h1 := Real.log_le_log hS
    (show (c.S.natAbs:ℝ) ≤ (N:ℝ)*(M.k:ℝ)^2 by exact_mod_cast M.kBound)
  rw [Real.log_mul hNR.ne' (pow_ne_zero _ hK.ne'),Real.log_pow] at h1
  have htot : 0<(c.separationProduct e)^2*c.d e.1.1*c.d e.1.2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (c.separationProduct_pos e)) (c.dPos _)) (c.dPos _)
  have h2N := Nat.le_of_dvd htot (c.K_sq_divides_sep hq hc e M)
  have h2 := Real.log_le_log (pow_pos hK 2)
    (show (M.k:ℝ)^2 ≤ (c.separationProduct e:ℝ)^2*(c.d e.1.1:ℝ)*(c.d e.1.2:ℝ)
      by exact_mod_cast h2N)
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hW.ne') hdi.ne') hdj.ne',
    Real.log_mul (pow_ne_zero _ hW.ne') hdi.ne',Real.log_pow,Real.log_pow] at h2
  have h3 := Real.log_le_log hdi (show (c.d e.1.1:ℝ) ≤ (N:ℝ) by exact_mod_cast (c.dLt _).le)
  have h4 := Real.log_le_log hdj (show (c.d e.1.2:ℝ) ≤ (N:ℝ) by exact_mod_cast (c.dLt _).le)
  rw [← c.separationProduct_log]
  norm_num at h1 h2 ⊢
  linarith

theorem total_split_weight_le :
    ∑ p ∈ c.splitSupport, (c.exponent p:ℝ)*Real.log (p:ℝ) ≤ Real.log (c.S.natAbs:ℝ) := by
  classical
  have hprime (p : ℕ) (hp : p∈c.S.natAbs.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod : (∏ p ∈ c.S.natAbs.primeFactors, p^(c.exponent p)) = c.S.natAbs :=
    (Nat.prod_primeFactors_pow_factorization c.S_natPos.ne').symm
  have hsum := log_prime_product c.S.natAbs.primeFactors c.exponent hprime
  rw [hprod] at hsum
  rw [hsum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp _
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hprime p hp).one_lt.le))

include c in
/-- The common difference is polynomially bounded as soon as the five
same-sum representations exist. This completes the exact §§2–5 chain. -/
theorem q_polynomial (hq : 0<q) (hc : IsCoprime a q)
    (K : ℕ) (hK : 0<K)
    (hABC : ∀ a b c : ℕ, 0<a → 0<b → 0<c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^4 ≤ K*(radical (a*b*c))^5) :
    q.natAbs ≤ K^30*N^16215 := by
  classical
  have hN : 0<N := (c.dPos 0).trans (c.dLt 0)
  have hKR : 0<(K:ℝ) := by exact_mod_cast hK
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  let M := c.allMinors hq hc
  let w := fun p : ℕ => (c.exponent p:ℝ)*Real.log (p:ℝ)
  have hw : ∀ p∈c.splitSupport, 0≤w p := by
    intro p hp
    exact mul_nonneg (by positivity) (Real.log_nonneg
      (by exact_mod_cast ((Finset.mem_filter.1 hp).2.1).one_lt.le))
  have hW : (∑ p ∈ c.splitSupport, w p) ≤ Real.log (c.S.natAbs:ℝ) := c.total_split_weight_le
  have hpair (ij : Fin 5×Fin 5) (hij : ij∈edges) :
      Real.log (c.S.natAbs:ℝ)/2-3*Real.log (N:ℝ)/2 ≤
        separationWeight c.splitSupport c.primeCut w ij :=
    c.separation_lower hq hc ⟨ij,hij⟩ (M ⟨ij,hij⟩) hN
  have hquartet (o : Fin 5) (r : Fin 3) :
      pairingWeight c.splitSupport c.primeCut w o r ≤ Real.log (K:ℝ)+540*Real.log (N:ℝ) := by
    rw [← c.pairingProduct_log]
    have h := Real.log_le_log (show 0<(c.pairingProduct o r:ℝ) by exact_mod_cast c.pairingProduct_pos o r)
      (show (c.pairingProduct o r:ℝ)≤(K:ℝ)*(N:ℝ)^540 by
        exact_mod_cast c.pairing_polynomial M hq hc K hABC o r)
    rw [Real.log_mul hKR.ne' (pow_ne_zero _ hNR.ne'),Real.log_pow] at h
    norm_num at h
    exact h
  have hlog := weighted_cut_bound c.splitSupport c.primeCut w
    (Real.log (c.S.natAbs:ℝ)) (Real.log (N:ℝ))
    (Real.log (K:ℝ)+540*Real.log (N:ℝ)) hw hW hpair hquartet
  have hlog' : Real.log (c.S.natAbs:ℝ) ≤ Real.log ((K:ℝ)^30*(N:ℝ)^16215) := by
    rw [Real.log_mul (pow_ne_zero _ hKR.ne') (pow_ne_zero _ hNR.ne'),Real.log_pow,Real.log_pow]
    norm_num at hlog ⊢
    linarith
  have hExp := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_log (by exact_mod_cast c.S_natPos),Real.exp_log (by positivity)] at hExp
  have hSq : c.S.natAbs≤K^30*N^16215 := by exact_mod_cast hExp
  apply le_trans _ hSq
  have hqD : q ≤ q*(c.d 0:ℤ) := by
    have hD : 1≤(c.d 0:ℤ) := by exact_mod_cast (c.dPos 0)
    have he := mul_le_mul_of_nonneg_left hD hq.le
    simpa only [mul_one] using he
  have hDS : q*(c.d 0:ℤ) ≤ c.S := by
    rw [← c.diff_eq]
    linarith [c.norm_eq 0,sq_nonneg (c.y 0)]
  have hf : (q.natAbs:ℤ) ≤ (c.S.natAbs:ℤ) := by
    rw [Int.natAbs_of_nonneg hq.le,Int.natAbs_of_nonneg c.SPos.le]
    exact hqD.trans hDS
  exact_mod_cast hf

end RudinABC.Circle
end

-- RudinABC/RootResidues.lean
section
/- # The prime-power root count and the Chinese remainder theorem (preprint §6) -/

namespace RudinABC

private theorem int_two_not_dvd_of_odd_nat_prime {p : ℕ} (hp : p.Prime)
    (hp2 : p≠2) : ¬(p:ℤ) ∣ 2 := by
  intro h
  have h' : p∣2 := Int.natCast_dvd_natCast.1 h
  rcases (Nat.dvd_prime Nat.prime_two).1 h' with h1|h2
  · exact hp.ne_one h1
  · exact hp2 h2

/-- At an odd prime power, a unit root must be one of the two signs
of any fixed root. -/
theorem odd_prime_power_sign {p k : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (x r : ℤ) (hr : ¬(p:ℤ)∣r) (h : (p:ℤ)^k ∣ x^2-r^2) :
    (p:ℤ)^k ∣ x-r ∨ (p:ℤ)^k ∣ x+r := by
  have hπ := Nat.prime_iff_prime_int.1 hp
  have hprod : (p:ℤ)^k ∣ (x-r)*(x+r) := by
    rwa [show (x-r)*(x+r)=x^2-r^2 by ring]
  by_cases hd : (p:ℤ)∣x-r
  · have hnd : ¬(p:ℤ)∣x+r := by
      intro hh
      have h2r : (p:ℤ)∣2*r := by
        simpa [show 2*r=(x+r)-(x-r) by ring] using dvd_sub hh hd
      exact (hπ.dvd_or_dvd h2r).elim (int_two_not_dvd_of_odd_nat_prime hp hp2) hr
    exact Or.inl (hπ.pow_dvd_of_dvd_mul_right k hnd hprod)
  · exact Or.inr (hπ.pow_dvd_of_dvd_mul_left k hd hprod)

/-- At modulus (2^{k+1}), the two products split so that one of
the signed differences is divisible by (2^k). -/
theorem two_power_sign {k : ℕ} (x r : ℤ) (hr : ¬(2:ℤ)∣r)
    (h : (2:ℤ)^(k+1)∣x^2-r^2) :
    (2:ℤ)^k∣x-r ∨ (2:ℤ)^k∣x+r := by
  have hr1 : r%2=1 := by
    have hh : ¬r%2=0 := fun h => hr (Int.dvd_iff_emod_eq_zero.mpr h)
    omega
  have hdiff : (2:ℤ)∣x^2-r^2 :=
    (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
  have hx1 : x%2=1 := by
    by_contra! hx
    have he : (2:ℤ)∣x := Int.dvd_iff_emod_eq_zero.2 (by omega)
    have hxsq := he.trans (dvd_pow_self x (by decide : (2:ℕ)≠0))
    have hrsq : (2:ℤ)∣r^2 := by
      have hh := dvd_sub hxsq hdiff
      rwa [show x^2-(x^2-r^2)=r^2 by ring] at hh
    exact hr (Int.prime_two.dvd_of_dvd_pow hrsq)
  have hmin : (2:ℤ)∣x-r := Int.dvd_iff_emod_eq_zero.2 (by omega)
  have hplu : (2:ℤ)∣x+r := Int.dvd_iff_emod_eq_zero.2 (by omega)
  have hprod : (2:ℤ)^(k+1)∣(x-r)*(x+r) := by
    rwa [show (x-r)*(x+r)=x^2-r^2 by ring]
  by_cases h4 : ((4:ℤ) ∣ x-r)
  · have h4' : ¬(4:ℤ)∣x+r := by
      intro h4p
      have ha : (2:ℤ)*2∣2*r := by
        change (4:ℤ)∣2*r
        rw [show 2*r=(x+r)-(x-r) by ring]
        exact dvd_sub h4p h4
      exact hr ((mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).1 ha)
    obtain ⟨v,hv⟩ := hplu
    have hv2 : ¬(2:ℤ)∣v := by
      rintro ⟨u,hu⟩
      exact h4' ⟨u,by rw [hv,hu]; ring⟩
    have hcr : (2:ℤ)^k∣(x-r)*v := by
      rw [hv,pow_succ',← mul_assoc,mul_comm (x-r) 2,mul_assoc] at hprod
      exact (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).1 hprod
    exact Or.inl (Int.prime_two.pow_dvd_of_dvd_mul_right k hv2 hcr)
  · obtain ⟨v,hv⟩ := hmin
    have hv2 : ¬(2:ℤ)∣v := by
      rintro ⟨u,hu⟩
      exact h4 ⟨u,by rw [hv,hu]; ring⟩
    have hcr : (2:ℤ)^k∣v*(x+r) := by
      rw [hv,pow_succ',mul_assoc] at hprod
      exact (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).1 hprod
    exact Or.inr (Int.prime_two.pow_dvd_of_dvd_mul_left k hv2 hcr)

noncomputable def residueSet (m : ℕ) [NeZero m] (a : ℤ) : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter fun x => x^2=(a:ZMod m)

theorem mem_residueSet (m : ℕ) [NeZero m] (a : ℤ) (x : ZMod m) :
    x ∈ residueSet m a ↔ x^2=(a:ZMod m) := by
  classical
  simp [residueSet]

noncomputable def residueCount (m : ℕ) (a : ℤ) : ℕ :=
  if h : m=0 then 0 else (@residueSet m ⟨h⟩ a).card

theorem residueCount_eq (m : ℕ) [NeZero m] (a : ℤ) :
    residueCount m a = (residueSet m a).card := by
  simp [residueCount,NeZero.ne m]

private theorem cast_val_int {m : ℕ} [NeZero m] (z : ZMod m) :
    ((z.val:ℤ):ZMod m)=z := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]

private theorem root_integer_diff {m : ℕ} [NeZero m] {x r : ZMod m} {a : ℤ}
    (hx : x∈residueSet m a) (hr : r∈residueSet m a) :
    (m:ℤ)∣(x.val:ℤ)^2-(r.val:ℤ)^2 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  rw [Int.cast_sub,Int.cast_pow,Int.cast_pow,cast_val_int,cast_val_int,
    (mem_residueSet _ _ _).1 hx,(mem_residueSet _ _ _).1 hr,sub_self]

private theorem reference_not_divisible {p k : ℕ} [NeZero (p^k)] {r : ZMod (p^k)} {a : ℤ}
    (hk : k≠0) (ha : ¬(p:ℤ)∣a) (hr : r∈residueSet (p^k) a) :
    ¬(p:ℤ)∣(r.val:ℤ) := by
  intro hd
  apply ha
  have heq : (((r.val:ℤ)^2 : ℤ):ZMod (p^k)) = (a:ZMod (p^k)) := by
    rw [Int.cast_pow,cast_val_int]
    exact (mem_residueSet _ _ _).1 hr
  have hdiff := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq
  rw [Nat.cast_pow] at hdiff
  have hp : (p:ℤ)∣a-(r.val:ℤ)^2 := (dvd_pow_self _ hk).trans hdiff
  have hsq : (p:ℤ)∣(r.val:ℤ)^2 := hd.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))
  simpa using dvd_add hp hsq

/-- The odd-prime-power residue count, including its empty-root case. -/
theorem residueCount_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hk : k≠0) (a : ℤ) (ha : ¬(p:ℤ)∣a) :
    residueCount (p^k) a ≤ 2 := by
  classical
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [residueCount_eq]
  by_cases h : (residueSet (p^k) a).Nonempty
  · obtain ⟨r,hr⟩ := h
    have hr' := reference_not_divisible hk ha hr
    have hsub : residueSet (p^k) a ⊆ {r,-r} := by
      intro x hx
      have hd := root_integer_diff hx hr
      rw [Nat.cast_pow] at hd
      rw [Finset.mem_insert,Finset.mem_singleton]
      rcases odd_prime_power_sign hp hp2 _ _ hr' hd with h | h
      · left
        have hg := (ZMod.intCast_zmod_eq_zero_iff_dvd
          ((x.val:ℤ)-(r.val:ℤ)) (p^k)).2 (by simpa only [Nat.cast_pow] using h)
        rwa [Int.cast_sub,cast_val_int,cast_val_int,sub_eq_zero] at hg
      · right
        have hg := (ZMod.intCast_zmod_eq_zero_iff_dvd
          ((x.val:ℤ)+(r.val:ℤ)) (p^k)).2 (by simpa only [Nat.cast_pow] using h)
        rw [Int.cast_add,cast_val_int,cast_val_int] at hg
        exact eq_neg_of_add_eq_zero_left hg
    exact (Finset.card_le_card hsub).trans (by calc
      _ ≤ ({(-r)} : Finset (ZMod (p^k))).card+1 := Finset.card_insert_le _ _
      _ = _ := by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]
    simp

private theorem two_lifts (k : ℕ) (x r : ℤ)
    (h : (2:ℤ)^k∣x-r) :
    (x:ZMod (2^(k+1)))=(r:ZMod (2^(k+1))) ∨
    (x:ZMod (2^(k+1)))=(r:ZMod (2^(k+1)))+(2:ZMod (2^(k+1)))^k := by
  obtain ⟨v,hv⟩ := h
  have hmod : (2:ZMod (2^(k+1)))^(k+1)=0 := by
    exact_mod_cast ZMod.natCast_self (2^(k+1))
  have hvdiv : v=2*(v/2)+v%2 := by omega
  have hem : v%2=0 ∨ v%2=1 := by omega
  let R := ZMod (2^(k+1))
  let f := Int.castRingHom R
  have hvc : (x:R)-(r:R)=(2:R)^k*(v:R) := by
    change f x - f r = (2:R)^k*f v
    rw [← map_sub,hv,map_mul,map_pow]
    norm_num [f]
  have hsc : (v:R)=(2:R)*((v/2:ℤ):R)+((v%2:ℤ):R) := by
    change f v = (2:R)*f (v/2)+f (v%2)
    conv_lhs => rw [hvdiv]
    rw [map_add,map_mul]
    norm_num [f]
  have hrzero : (2:R)^k * (2:R) = 0 := by rwa [← pow_succ]
  have hh : (x:R)-(r:R)=(2:R)^k*((v%2:ℤ):R) := by
    rw [hvc,hsc,mul_add,← mul_assoc,hrzero,zero_mul,zero_add]
  rcases hem with he|he
  · left
    rw [he,Int.cast_zero,mul_zero,sub_eq_zero] at hh
    exact hh
  · right
    rw [he,Int.cast_one,mul_one,sub_eq_iff_eq_add] at hh
    simpa [add_comm] using hh

theorem residueCount_two_pow {k : ℕ} (hk : k≠0) (a : ℤ) (ha : ¬(2:ℤ)∣a) :
    residueCount (2^k) a ≤ 4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  classical
  let _ : NeZero (2^(k+1)) := ⟨by positivity⟩
  rw [residueCount_eq]
  by_cases h : (residueSet (2^(k+1)) a).Nonempty
  · obtain ⟨r,hr⟩ := h
    let d : ZMod (2^(k+1)) := (2:ZMod (2^(k+1)))^k
    have hr' := reference_not_divisible (Nat.succ_ne_zero k) ha hr
    have hsub : residueSet (2^(k+1)) a ⊆ {r,r+d,-r,-r+d} := by
      intro x hx
      have hd := root_integer_diff hx hr
      rw [Nat.cast_pow] at hd
      rcases two_power_sign _ _ hr' hd with h|h
      · have H := two_lifts k (x.val:ℤ) (r.val:ℤ) h
        simp only [cast_val_int] at H
        rcases H with h|h
        · simp [h]
        · simp [h,d]
      · have H := two_lifts k (x.val:ℤ) (-(r.val:ℤ)) (by simpa only [sub_neg_eq_add] using h)
        simp only [Int.cast_neg,cast_val_int] at H
        rcases H with h|h
        · simp [h]
        · simp [h,d]
    apply (Finset.card_le_card hsub).trans
    calc
      _ ≤ (Finset.card {r+d,-r,-r+d})+1 := Finset.card_insert_le _ _
      _ ≤ (Finset.card {-r,-r+d})+1+1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ (Finset.card {-r+d})+1+1+1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ = _ := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]
    simp

/-- For coprime moduli, CRT sends a root injectively to a pair of roots. -/
theorem residueCount_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (a : ℤ) :
    residueCount (m*n) a ≤ residueCount m a*residueCount n a := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (m*n) := ⟨(mul_pos hm hn).ne'⟩
  rw [residueCount_eq,residueCount_eq,residueCount_eq,← Finset.card_product]
  let E := ZMod.chineseRemainder hcop
  apply Finset.card_le_card_of_injOn E _ E.injective.injOn
  intro x hx
  have hh := (mem_residueSet _ _ _).1 hx
  have h : (E x)^2 = (a : ZMod m × ZMod n) := by
    rw [← map_pow,hh,map_intCast]
  exact Finset.mem_product.2
    ⟨(mem_residueSet _ _ _).2 (congrArg Prod.fst h),
     (mem_residueSet _ _ _).2 (congrArg Prod.snd h)⟩

private def localRootBound (p : ℕ) : ℕ := 2*(if p=2 then 2 else 1)

private theorem residueCount_one_le (a : ℤ) : residueCount 1 a ≤ 1 := by
  rw [residueCount_eq]
  exact (Finset.card_le_univ _).trans_eq (ZMod.card 1)

private theorem residueCount_prod_primes_le (s : Finset ℕ) (e : ℕ → ℕ) (a : ℤ)
    (hp : ∀ p∈s, p.Prime) (he : ∀ p∈s, e p≠0) (ha : ∀ p∈s, ¬(p:ℤ)∣a) :
    residueCount (∏ p ∈ s, p^(e p)) a ≤ ∏ p ∈ s, localRootBound p := by
  classical
  induction s using Finset.induction with
  | empty => simpa using residueCount_one_le a
  | insert p s hs ih =>
    have hp' := hp p (Finset.mem_insert_self _ _)
    have he' := he p (Finset.mem_insert_self _ _)
    have ha' := ha p (Finset.mem_insert_self _ _)
    have hpr (r : ℕ) (hr : r∈s) : r.Prime := hp r (Finset.mem_insert_of_mem hr)
    have hcop : (p^(e p)).Coprime (∏ r ∈ s, r^(e r)) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact Nat.coprime_pow_primes _ _ hp' (hpr r hr) (fun h => hs (h ▸ hr))
    have hl : residueCount (p^e p) a ≤ localRootBound p := by
      by_cases h2 : p=2
      · subst p
        simpa [localRootBound] using residueCount_two_pow he' a ha'
      · simpa [localRootBound,h2] using residueCount_odd_prime_pow hp' h2 he' a ha'
    have hs' := ih hpr (fun r hr => he r (Finset.mem_insert_of_mem hr))
      (fun r hr => ha r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hs,Finset.prod_insert hs]
    exact (residueCount_mul_le (Nat.pow_pos hp'.pos)
      (Finset.prod_pos fun r hr => Nat.pow_pos (hpr r hr).pos) hcop a).trans
      (Nat.mul_le_mul hl hs')

/-- Global root-count factor: two choices per odd prime and at most four
at the only even prime. -/
theorem residueCount_le_two_pow (q : ℕ) (hq : 0<q) (a : ℤ)
    (hc : IsCoprime a (q:ℤ)) :
    residueCount q a ≤ 2*2^q.primeFactors.card := by
  classical
  have hprod : (∏ p ∈ q.primeFactors, p^q.factorization p)=q :=
    (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  have hp (p : ℕ) (hp : p∈q.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he (p : ℕ) (hp : p∈q.primeFactors) : q.factorization p≠0 :=
    Finsupp.mem_support_iff.1 hp
  have ha (p : ℕ) (h : p∈q.primeFactors) : ¬(p:ℤ)∣a := by
    intro hd
    exact (Nat.prime_iff_prime_int.1 (hp p h)).not_isUnit
      (hc.isUnit_of_dvd' hd (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors h)))
  have hb := residueCount_prod_primes_le q.primeFactors q.factorization a hp he ha
  rw [hprod] at hb
  apply hb.trans
  unfold localRootBound
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hs : (∏ p ∈ q.primeFactors, if p=2 then (2:ℕ) else 1) ≤ 2 := by
    rw [Finset.prod_ite_eq' q.primeFactors 2 (fun _ => (2:ℕ))]
    split_ifs <;> decide
  calc
    _ ≤ 2^q.primeFactors.card*2 := Nat.mul_le_mul_left _ hs
    _ = _ := Nat.mul_comm _ _

end RudinABC
end

-- RudinABC/RootInterval.lean
section
/- # Count roots in a short interval within allowed residue classes -/

namespace RudinABC

private theorem intSquare_as_nat {z : ℤ} (h : IsSquare z) : ∃ r : ℕ, (r:ℤ)^2=z := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x.natAbs,?_⟩
  rw [Int.natCast_natAbs,sq_abs,pow_two,hx]

/-- For a progression with positive difference, square roots are injective
and lie in an interval of length at most `sqrt(q*N)`. The CRT factor is
still a variable here, so this is the exact general counting mechanism. -/
theorem positive_count_residue_interval (N : ℕ) (q a : ℤ) (hq : 0<q) :
    ((positiveSquareIndices N q a).card:ℝ) ≤
      (residueCount q.natAbs a:ℝ)*(1+Real.sqrt ((N:ℝ)/(q.natAbs:ℝ))) := by
  classical
  let I := positiveSquareIndices N q a
  let t := q.natAbs
  have ht : 0<t := Int.natAbs_pos.2 hq.ne'
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hqeq : (t:ℤ)=q := Int.natAbs_of_nonneg hq.le
  let _ : NeZero t := ⟨ht.ne'⟩
  have H (i : {i : ℕ // i∈I}) : ∃ r : ℕ, (r:ℤ)^2=q*(i.1:ℤ)+a :=
    intSquare_as_nat ((mem_positiveSquareIndices _ _ _ _).1 i.2).1.2
  let rt := fun i => Classical.choose (H i)
  have rt_sq (i : {i : ℕ // i∈I}) : (rt i:ℤ)^2=q*(i.1:ℤ)+a :=
    Classical.choose_spec (H i)
  have h_inj : Function.Injective rt := by
    intro i j he
    have hi := rt_sq i
    rw [he,rt_sq j] at hi
    have hh : q*(i.1:ℤ)=q*(j.1:ℤ) := by linarith
    apply Subtype.ext
    exact_mod_cast mul_left_cancel₀ hq.ne' hh
  let S := I.attach.image rt
  have hcard : S.card=I.card := by simp [S,Finset.card_image_of_injective _ h_inj]
  by_cases hS : S.Nonempty
  · let L := S.min' hS
    let R := S.max' hS
    let D := R-L
    have hLS : L∈S := Finset.min'_mem _ _
    have hRS : R∈S := Finset.max'_mem _ _
    have hLR : L≤R := Finset.min'_le _ _ hRS
    have hl (r : ℕ) (hr : r∈S) : L≤r := Finset.min'_le _ _ hr
    have hu (r : ℕ) (hr : r∈S) : r≤R := Finset.le_max' _ _ hr
    obtain ⟨i,_,hi⟩ := Finset.mem_image.1 hLS
    obtain ⟨j,_,hj⟩ := Finset.mem_image.1 hRS
    have hLsq : (L:ℤ)^2=q*(i.1:ℤ)+a := by rw [← hi,rt_sq]
    have hRsq : (R:ℤ)^2=q*(j.1:ℤ)+a := by rw [← hj,rt_sq]
    have hNnat := ((mem_positiveSquareIndices _ _ _ _).1 j.2).1.1
    have hDb : D^2≤t*N := by
      have hN : (j.1:ℤ) - (i.1:ℤ) ≤ N := by
        have h' : (j.1:ℤ) < N := by exact_mod_cast hNnat
        omega
      have he : (R:ℤ)^2-(L:ℤ)^2 = q*((j.1:ℤ)-(i.1:ℤ)) := by rw [hRsq,hLsq]; ring
      have he₂ := mul_le_mul_of_nonneg_left hN hq.le
      rw [← he] at he₂
      have hLRi : (L:ℤ)≤R := by exact_mod_cast hLR
      have hD₂ : ((D:ℕ):ℤ)^2 ≤ (R:ℤ)^2-(L:ℤ)^2 := by
        rw [show D=R-L by rfl,Nat.cast_sub hLR]
        nlinarith [mul_nonneg (sub_nonneg.2 hLRi) (show 0≤(L:ℤ) by positivity)]
      have hT : ((D:ℕ):ℤ)^2 ≤ (t:ℤ)*(N:ℤ) := by rw [hqeq]; exact hD₂.trans he₂
      exact_mod_cast hT
    let mapRoot (r : ℕ) : ZMod t × ℕ := ((r:ZMod t),(r-L)/t)
    have card_bd : S.card≤(residueSet t a).card*(D/t+1) := by
      have hg : S.card ≤ ((residueSet t a).product (Finset.range (D/t+1))).card := by
        apply Finset.card_le_card_of_injOn mapRoot
        · intro r hr
          obtain ⟨u,_,hrU⟩ := Finset.mem_image.1 hr
          have hsu : (r:ℤ)^2=q*(u.1:ℤ)+a := by rw [← hrU,rt_sq]
          have hsz := congrArg (fun z : ℤ => (z:ZMod t)) hsu
          simp only [Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hsz
          have hq0 : (q:ZMod t)=0 := by rw [← hqeq,Int.cast_natCast,ZMod.natCast_self]
          rw [hq0,zero_mul,zero_add] at hsz
          have hD' : r-L≤D := Nat.sub_le_sub_right (hu r hr) _
          exact Finset.mem_product.2 ⟨(mem_residueSet _ _ _).2 hsz,
            Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.div_le_div_right hD'))⟩
        · intro r hr s hs he
          have hfst : (r:ZMod t)=(s:ZMod t) := congrArg Prod.fst he
          have hsnd : (r-L)/t=(s-L)/t := congrArg Prod.snd he
          have hcast := congrArg (fun z : ZMod t => z-(L:ZMod t)) hfst
          rw [← Nat.cast_sub (hl r hr),← Nat.cast_sub (hl s hs)] at hcast
          have hmod := (ZMod.natCast_eq_natCast_iff' (r-L) (s-L) t).1 hcast
          have hrR := Nat.mod_add_div (r-L) t
          have hsR := Nat.mod_add_div (s-L) t
          rw [hmod,hsnd,hsR] at hrR
          have hrl := hl r hr
          have hsl := hl s hs
          omega
      simpa [Finset.card_product] using hg
    have hquot : ((D/t:ℕ):ℝ) ≤ Real.sqrt ((N:ℝ)/(t:ℝ)) := by
      have hdiv : ((D/t:ℕ):ℝ) ≤ (D:ℝ)/(t:ℝ) := by
        apply (le_div_iff₀ htR).2
        exact_mod_cast Nat.div_mul_le_self D t
      apply hdiv.trans
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      rw [div_pow]
      apply (div_le_iff₀ (by positivity : 0<(t:ℝ)^2)).2
      have hdReal : (D:ℝ)^2 ≤ (t:ℝ)*(N:ℝ) := by exact_mod_cast hDb
      calc
        _ ≤ (t:ℝ)*(N:ℝ) := hdReal
        _ = (N:ℝ)/(t:ℝ)*(t:ℝ)^2 := by field_simp
    have hC : (I.card:ℝ) ≤ ((residueSet t a).card:ℝ)*(((D/t:ℕ):ℝ)+1) := by
      rw [← hcard]
      exact_mod_cast card_bd
    rw [← residueCount_eq] at hC
    change (I.card:ℝ) ≤ (residueCount t a:ℝ)*(1+Real.sqrt ((N:ℝ)/(t:ℝ)))
    apply hC.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · have hz : S=∅ := Finset.not_nonempty_iff_eq_empty.1 hS
    rw [hz,Finset.card_empty] at hcard
    change (I.card:ℝ) ≤ _
    rw [← hcard, Nat.cast_zero]
    positivity

end RudinABC
end

-- RudinABC/DivisorBound.lean
section
/- # The divisor estimate and the two q-ranges (preprint §6) -/

namespace RudinABC

def omegaFactor (q : ℕ) : ℕ := 2^q.primeFactors.card

/-- For a fixed power L, the finitely many primes below 2^L are absorbed
by a constant. This is the paper's elementary divisor estimate, with
fractional exponents cleared. -/
theorem omegaFactor_pow_le (q L : ℕ) (hq : 0<q) :
    omegaFactor q^L ≤ (2^L)^(2^L)*q := by
  classical
  let s := q.primeFactors
  let H : ℕ := 2^L
  let small := s.filter (fun p => p<H)
  let large := s.filter (fun p => ¬p<H)
  have hsum : (∏ p ∈ small, H)*(∏ p ∈ large, H) = ∏ p ∈ s, H :=
    Finset.prod_filter_mul_prod_filter_not s (fun p => p<H) (fun _ => H)
  have hle : small.card≤H := by
    calc
      _ ≤ (Finset.range H).card := Finset.card_le_card fun p hp =>
        Finset.mem_range.2 (Finset.mem_filter.1 hp).2
      _ = _ := Finset.card_range _
  have hsmall : (∏ p ∈ small, H)≤H^H := by
    rw [Finset.prod_const]
    have hH : 0<H := by dsimp [H]; positivity
    exact pow_le_pow_right₀ hH hle
  have hlarge : (∏ p ∈ large,H)≤q := by
    calc
      _ ≤ ∏ p ∈ large,p := Finset.prod_le_prod' fun p hp => le_of_not_gt (Finset.mem_filter.1 hp).2
      _ ≤ q := Nat.le_of_dvd hq
        ((Finset.prod_dvd_prod_of_subset large s (fun p => p) (Finset.filter_subset _ _)).trans
          q.prod_primeFactors_dvd)
  calc
    omegaFactor q^L = (2^L)^s.card := by unfold omegaFactor; rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ = ∏ p ∈ s,H := by rw [Finset.prod_const]
    _ = _ := hsum.symm
    _ ≤ _ := Nat.mul_le_mul hsmall hlarge

theorem omegaFactor_le_sqrt (q : ℕ) (hq : 0<q) :
    (omegaFactor q:ℝ) ≤ 16*Real.sqrt (q:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  have h := omegaFactor_pow_le q 2 hq
  norm_num at h
  have hr : (omegaFactor q:ℝ)^2 ≤ 256*(q:ℝ) := by exact_mod_cast h
  rwa [mul_pow,Real.sq_sqrt (by positivity : 0≤(q:ℝ)),show (16:ℝ)^2=256 by norm_num]

/-- Fixed constant for the large-q range when (q≤ A N^B). -/
def growthConstant (A B : ℕ) : ℕ :=
  (2^(2*(B+1)))^(2^(2*(B+1)))*A

theorem omegaFactor_le_sqrt_of_poly (A B q N : ℕ)
    (hA : 0<A) (hN : 0<N) (hq : 0<q) (hqN : q≤A*N^B) :
    (omegaFactor q:ℝ) ≤ (growthConstant A B:ℝ)*Real.sqrt (N:ℝ) := by
  let L := 2*(B+1)
  let C := growthConstant A B
  have hL : L≠0 := by dsimp [L]; omega
  have hC0 : 0<C := by dsimp [C,growthConstant]; positivity
  have hC : 1≤C := hC0
  have hN1 : 1≤N := by omega
  have hNpow : N^B≤N^(B+1) := pow_le_pow_right₀ hN1 (Nat.le_succ _)
  have hCpow : C≤C^L := le_self_pow₀ hC hL
  have hNat : omegaFactor q^L ≤ C^L*N^(B+1) := by
    calc
      _ ≤ (2^L)^(2^L)*q := omegaFactor_pow_le q L hq
      _ ≤ (2^L)^(2^L)*(A*N^B) := Nat.mul_le_mul_left _ hqN
      _ = C*N^B := by unfold C growthConstant L; ring
      _ ≤ _ := Nat.mul_le_mul hCpow hNpow
  apply le_of_pow_le_pow_left₀ hL (by positivity)
  rw [mul_pow,show (Real.sqrt (N:ℝ))^L=(N:ℝ)^(B+1) by
    unfold L; rw [pow_mul,Real.sq_sqrt (by positivity : 0≤(N:ℝ))]]
  exact_mod_cast hNat

/-- Positive-square count once the polynomial bound for q has been reached,
in both ranges from the final paragraph of the preprint. -/
theorem positive_count_of_polynomial (A B N : ℕ) (q a : ℤ)
    (hA : 0<A) (hN : 0<N) (hq : 0<q) (hc : IsCoprime a q)
    (hpoly : q.natAbs≤A*N^B) :
    ((positiveSquareIndices N q a).card:ℝ) ≤
      (64+4*(growthConstant A B:ℝ))*Real.sqrt (N:ℝ) := by
  let Q := q.natAbs
  have hQ : 0<Q := Int.natAbs_pos.2 hq.ne'
  have hQeq : (Q:ℤ)=q := Int.natAbs_of_nonneg hq.le
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hcrt := residueCount_le_two_pow Q hQ a (hQeq.symm ▸ hc)
  have hcrtR : (residueCount Q a:ℝ)≤2*(omegaFactor Q:ℝ) := by
    unfold omegaFactor
    exact_mod_cast hcrt
  let s := Real.sqrt ((N:ℝ)/(Q:ℝ))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hm : ((positiveSquareIndices N q a).card:ℝ)≤2*(omegaFactor Q:ℝ)*(1+s) :=
    (positive_count_residue_interval N q a hq).trans
      (mul_le_mul_of_nonneg_right hcrtR (by positivity))
  apply hm.trans
  by_cases h : Q≤N
  · have hqS := omegaFactor_le_sqrt Q hQ
    have hsqcomp : Real.sqrt (Q:ℝ)≤Real.sqrt (N:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h)
    have hqSd : 0<Real.sqrt (Q:ℝ) := Real.sqrt_pos.2 hQR
    have hcan : Real.sqrt (Q:ℝ)*(1+s)=Real.sqrt (Q:ℝ)+Real.sqrt (N:ℝ) := by
      unfold s
      rw [Real.sqrt_div hNR.le]
      field_simp
    calc
      _ ≤ 2*(16*Real.sqrt (Q:ℝ))*(1+s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqS (by norm_num)) (by positivity)
      _ = 32*(Real.sqrt (Q:ℝ)+Real.sqrt (N:ℝ)) := by
        calc
          _ = 32*(Real.sqrt (Q:ℝ)*(1+s)) := by ring
          _ = _ := by rw [hcan]
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤(growthConstant A B:ℝ) by positivity) (Real.sqrt_nonneg (N:ℝ))]
  · have hqS := omegaFactor_le_sqrt_of_poly A B Q N hA hN hQ hpoly
    have hs1 : s≤1 := by
      unfold s
      have hr : (N:ℝ)/(Q:ℝ) ≤ 1 := (div_le_one₀ hQR).2 (by exact_mod_cast (lt_of_not_ge h).le)
      simpa using Real.sqrt_le_sqrt hr
    calc
      _ ≤ 2*((growthConstant A B:ℝ)*Real.sqrt (N:ℝ))*2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqS (by norm_num)) (by linarith)
          (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg (N:ℝ)]

end RudinABC
end

-- RudinABC/Main.lean
section
/- # Rudin's original conjecture from the classical abc conjecture

This is the argument of the preprint, fixed at epsilon (1/4).
It proves the uniform bound for all integer differences other than zero.
-/

namespace RudinABC

open Filter Asymptotics

/-- Preprint Theorem 1 at `ε=1/4`: the uniform all-integer bound. -/
theorem uniformIntegerRudin_of_abcAtQuarter (h : abcAtQuarter) : UniformIntegerRudin := by
  obtain ⟨K,hK,hABC⟩ := h
  let A := K^30
  obtain ⟨B,hB⟩ : ∃ B : ℕ, B = 16215 := ⟨_,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G : ℕ, growthConstant A B = G := ⟨_,rfl⟩
  let C : ℝ := 70+4*(G:ℝ)
  have hA : 0<A := Nat.pow_pos hK
  have hC : 0<C := by dsimp [C]; positivity
  have primitive (N : ℕ) (q a : ℤ) (hq : 0<q) (hc : IsCoprime a q) :
      (QZ N q a:ℝ) ≤ C*Real.sqrt (N:ℝ) := by
    by_cases hN : N=0
    · subst N
      simp [QZ,squareIndices]
    · have hNpos : 0<N := Nat.pos_of_ne_zero hN
      have hSR : 1≤Real.sqrt (N:ℝ) :=
        (Real.le_sqrt (by norm_num) (by positivity)).2 (by
          norm_num
          exact_mod_cast hNpos)
      let m := (positiveSquareIndices N q a).card
      have hQ := QZ_le_positive_add_one N q a hq.ne'
      have hQR : (QZ N q a:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hQ
      by_cases hbig : 25*N < m^2
      · obtain ⟨circle⟩ := exists_circle N q a hbig
        have hpoly : q.natAbs≤A*N^B := by
          rw [hB]
          exact circle.q_polynomial hq hc K hK hABC
        have hcount := positive_count_of_polynomial A B N q a hA hNpos hq hc hpoly
        rw [hG] at hcount
        change (m:ℝ) ≤ _ at hcount
        unfold C
        nlinarith
      · have hsmall : (m:ℝ)≤5*Real.sqrt (N:ℝ) := by
          have hn : m^2≤25*N := le_of_not_gt hbig
          apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
          rw [mul_pow,Real.sq_sqrt (by positivity : 0≤(N:ℝ)),show (5:ℝ)^2=25 by norm_num]
          exact_mod_cast hn
        have hh : (QZ N q a:ℝ)≤6*Real.sqrt (N:ℝ) := by linarith
        apply hh.trans
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        dsimp [C]
        linarith [Nat.cast_nonneg (α := ℝ) G]
  have positive (N : ℕ) (q a : ℤ) (hq : 0<q) :
      (QZ N q a:ℝ)≤C*Real.sqrt (N:ℝ) := by
    by_cases hn : (squareIndices N q a).Nonempty
    · obtain ⟨L,Q,A₀,hL,hQ,hcop,hcount⟩ := normalize_positive N q a hq hn
      rw [hcount]
      apply (primitive L Q A₀ hQ hcop).trans
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hL)) hC.le
    · have he := Finset.not_nonempty_iff_eq_empty.1 hn
      unfold QZ
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨C,hC,?_⟩
  intro N q a hq
  rcases lt_or_gt_of_ne hq with hqneg|hqpos
  · rw [← reverse_QZ N q a]
    exact positive _ _ _ (neg_pos.2 hqneg)
  · exact positive _ _ _ hqpos

end RudinABC
end

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_R2.H2 := by
  intro h
  obtain ⟨C, _, hc⟩ := RudinABC.uniformIntegerRudin_of_abcAtQuarter
    (RudinABC.abcAtQuarter_of_finite h)
  refine ⟨C, fun N => ?_⟩
  obtain ⟨q, a, ha, he⟩ := RudinABC.Qmax_attained N
  rw [← he, RudinABC.count_eq_integer]
  exact hc N q a (by exact_mod_cast Nat.ne_of_gt ha.1)
