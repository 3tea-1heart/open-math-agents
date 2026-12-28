import OMAStatements.S_mo_490589
import Mathlib

section
open OMA.S_mo_490589 Finsupp Finset
namespace HallProof
noncomputable section
variable {K : Type} [Field K] {v : K}

lemma above (q : K) : ∀ n k : ℕ, n < k → qBinom q n k = 0
  | 0, _+1, _ => rfl
  | n+1, k+1, _ => by
    rw [qBinom, above q n _ (by omega), above q n k (by omega), mul_zero, zero_add]

lemma dg (q : K) : ∀ n, qBinom q n n = 1
  | 0 => rfl
  | n+1 => by rw [qBinom, above q n _ n.lt_succ_self, dg q n, mul_zero, zero_add]

lemma q0 (q : K) (n : ℕ) : qBinom q n 0 = 1 := by cases n <;> rfl

lemma fac (q : K) : ∀ n k : ℕ, qBinom q (k+n) k * qFact q k * qFact q n = qFact q (k+n)
  | 0, k => by simp [dg, qFact]
  | n+1, 0 => by simp [q0, qFact]
  | n+1, k+1 => by
    have h₁ := fac q n (k+1)
    have h₂ := fac q (n+1) k
    have e : qInt q (k+n+1+1) = qInt q (k+1) + q^(k+1) * qInt q (n+1) := by
      unfold qInt
      rw [show k+n+1+1 = k+1+(n+1) by omega, sum_range_add, Finset.mul_sum]
      simp only [pow_add]
    rw [add_right_comm] at h₁
    rw [← add_assoc] at h₂
    rw [show k+1+(n+1) = k+n+1+1 by omega, qBinom, qFact.eq_2 q (k+n+1), e]
    rw [qFact.eq_2 q k] at h₁ ⊢
    rw [qFact.eq_2 q n] at h₂ ⊢
    linear_combination q^(k+1) * qInt q (n+1) * h₁ + qInt q (k+1) * h₂

lemma nz (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) : ∀ n, qFact (v^2) n ≠ 0
  | 0 => one_ne_zero
  | n+1 => mul_ne_zero (nz hv n) fun h => hv (2*(n+1)) (by omega) <| by
    rw [pow_mul, ← sub_eq_zero, ← geom_sum_mul, show ∑ i ∈ range (n+1), (v^2)^i = 0 from h, zero_mul]

variable {I : Type} [AddMonoid I]
def M (w : I → I → K) (x y : I →₀ K) :=
  x.sum fun i a => y.sum fun j b => single (i+j) (w i j * a * b)

variable (w : I → I → K) (x y z : I →₀ K)
lemma ml : M w (x+y) z = M w x z + M w y z := by
  unfold M
  apply sum_add_index' <;> intros <;> simp [mul_add, add_mul, single_add, Finsupp.sum_add]

lemma mr : M w x (y+z) = M w x y + M w x z := by
  unfold M
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intros
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add]

lemma mz : M w 0 x = 0 := by simp [M]

lemma zm : M w x 0 = 0 := by simp [M]

lemma ms (i j : I) (a b : K) :
    M w (single i a) (single j b) = single (i+j) (w i j * a * b) := by
  simp [M, sum_single_index]

lemma assocM (hw : ∀ i j k, w (i+j) k * w i j = w i (j+k) * w j k) :
    M w (M w x y) z = M w x (M w y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mz]
  | add _ _ h g => rw [ml, ml, ml, h, g]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [zm, mz]
    | add _ _ h g => rw [mr, ml, ml, mr, h, g]
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [zm]
      | add _ _ h g => rw [mr, mr, mr, h, g]
      | single k c =>
        simp only [ms, add_assoc]
        congr 1
        linear_combination a*b*c * hw i j k

lemma unitM (hw : ∀ i, w 0 i = 1 ∧ w i 0 = 1) :
    M w (single 0 1) x = x ∧ M w x (single 0 1) = x := by
  induction x using Finsupp.induction_linear <;> simp_all [ml, mr, mz, zm, ms]

abbrev P := ℤ × ℕ
abbrev T := P × P

def U (v : K) (i j : P) := v ^ (-(2 * j.1 * (i.2 : ℤ)))
def O (v : K) (i j : P) := v ^ (-((i.2 : ℤ) * j.1))
def W (v : K) (i j : T) := v ^ (-((i.1.2 : ℤ) * j.1.1) - (i.2.2 : ℤ) * j.2.1)

lemma msum {A : Type} (s : Finset A) (f : A → I →₀ K) :
    M w (∑ i ∈ s, f i) x = ∑ i ∈ s, M w (f i) x :=
  map_sum (AddMonoidHom.mk' (M w · x) fun a b => ml w a b x) f s

def D (v : K) (s : ℤ) (n : ℕ) (c : K) (k : ℕ) : T →₀ K :=
  single ((s + (k : ℤ), n-k), (s - ((n-k : ℕ) : ℤ), k))
    (qBinom (v^2) n k * v ^ (-((k : ℤ) * ((n-k : ℕ) : ℤ))) * c)

lemma ds (v : K) (s : ℤ) (n : ℕ) (c : K) :
    obComul v (single (s,n) c) = ∑ k ∈ range (n+1), D v s n c k :=
  sum_single_index (by simp)

lemma da (v : K) (f g : P →₀ K) : obComul v (f+g) = obComul v f + obComul v g := by
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add, sum_add_distrib]

lemma pasc {E : Type} [AddCommMonoid E] [Module K E] (q : K) (n : ℕ) (g : ℕ → E) :
    ∑ k ∈ range (n+2), qBinom q (n+1) k • g k =
      ∑ k ∈ range (n+1), ((q^k * qBinom q n k) • g k + qBinom q n k • g (k+1)) := by
  have e := sum_range_succ' (fun k => (q^k * qBinom q n k) • g k) (n+1)
  rw [sum_range_succ, above q n _ n.lt_succ_self, mul_zero, zero_smul, add_zero] at e
  rw [sum_range_succ', sum_add_distrib, e]
  simp only [qBinom, q0, add_smul, sum_add_distrib, pow_zero, one_mul]
  abel

lemma stepD (h : v ≠ 0) (s : ℤ) (n : ℕ) (c : K) :
    obComul v (single (s,n+1) c) =
      M (W v) (obComul v (single (s,n) c)) (obComul v (single (0,1) 1)) := by
  let g := fun k : ℕ => single ((s+(k:ℤ), n+1-k), (s-((n+1-k : ℕ):ℤ), k))
    (v^(-((k:ℤ)*((n+1-k : ℕ):ℤ))) * c)
  have e k : D v s (n+1) c k = qBinom (v^2) (n+1) k • g k := by simp only [D, g, smul_single, smul_eq_mul, mul_assoc]
  rw [ds, ds, msum, Finset.sum_congr rfl fun k _ => e k, pasc]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [ds, sum_range_succ, sum_range_one, mr]
  simp only [g, D, ms, W, qBinom, Prod.mk_add_mk, smul_single, smul_eq_mul,
    show n+1-k = n-k+1 by omega, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.sub_self, Nat.sub_zero, add_zero, zero_add, mul_zero, mul_one, sub_zero, zero_sub,
    neg_zero, zpow_zero, mul_neg, neg_neg, ← sub_eq_add_neg, sub_sub, add_assoc]
  congr 1 <;> congr 1 <;>
    simp only [mul_add, add_mul, mul_one, one_mul, neg_add, zpow_add₀ h, zpow_neg, ← Nat.cast_mul,
      zpow_natCast] <;>
    field_simp <;> ring

lemma compat (h : v ≠ 0) (f g : P →₀ K) :
    obComul v (M (O v) f g) = M (W v) (obComul v f) (obComul v g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mz, obComul]
  | add _ _ p q => rw [ml, da, da, ml, p, q]
  | single i a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [zm, obComul]
    | add _ _ p q => rw [mr, da, da, mr, p, q]
    | single j b =>
      obtain ⟨s,m⟩ := i
      obtain ⟨t,n⟩ := j
      simp only [ms, O, Prod.mk_add_mk]
      induction n with
      | succ n ih =>
        rw [← add_assoc, stepD h, ih, stepD h t, assocM (W v) _ _ _ fun i j k => by
          simp only [W, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]; ring_nf]
      | zero =>
        rw [add_zero, ds, ds, ds, sum_range_one, msum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [D, ms, W, qBinom, Prod.mk_add_mk, Nat.cast_zero, add_zero, Nat.sub_zero, sub_zero,
          zero_mul, neg_zero, zpow_zero, one_mul, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hk))]
        ring_nf

lemma pa (v : K) (x y z : P →₀ K) :
    hopfPair v (x+y) z = hopfPair v x z + hopfPair v y z := by
  unfold hopfPair
  apply sum_add_index' <;> intros <;> simp [add_mul, ← Finsupp.sum_add, ite_add_ite]

lemma ps (v : K) (i j : P) (a b : K) :
    hopfPair v (single i a) (single j b) =
    if i.2 = j.2 then a*b*v^(i.1*j.1+i.1*(j.2:ℤ)+j.1*(j.2:ℤ)-((j.2*(j.2-1)/2:ℕ):ℤ)) *
      qFact (v^2) j.2 else 0 := by
  simp [hopfPair, sum_single_index]

lemma sym (v : K) (x y : P →₀ K) : hopfPair v x y = hopfPair v y x := by
  unfold hopfPair
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun i _ => Finsupp.sum_congr fun j _ => ?_
  by_cases e : j.2 = i.2
  · simp only [e, if_true]
    ring_nf
  · simp [e, Ne.symm e]

lemma ap (v : K) (x y z : P →₀ K) :
    hopfPair v x (y+z) = hopfPair v x y + hopfPair v x z := by
  rw [sym, pa, sym v y, sym v z]

lemma pz (v : K) (x : P →₀ K) : hopfPair v 0 x = 0 := by simp [hopfPair]

lemma zp (v : K) (x : P →₀ K) : hopfPair v x 0 = 0 := by rw [sym, pz]

lemma ua (v : K) (f g : P →₀ K) : ubComul v (f+g) = ubComul v f + ubComul v g := by
  apply sum_add_index' <;> intros <;> simp [mul_add, single_add, sum_add_distrib]

lemma coeff (h : v ≠ 0) (m n : ℕ) (a b c : K) (i j k l r : ℤ)
    (e : i+j = k+l+r) :
    a * (v^i*b*c) * v^j * qFact (v^2) (m+n) =
    qBinom (v^2) (m+n) n * v^k * a * (1*b*v^l*qFact (v^2) m) *
      (1*c*v^r*qFact (v^2) n) := by
  rw [add_comm m, ← fac (v^2) m n]
  have := congrArg (v^·) e
  simp only [zpow_add₀ h] at this
  linear_combination a*b*c*qBinom (v^2) (n+m) n*qFact (v^2) n*qFact (v^2) m * this

lemma pr (h : v ≠ 0) (F : ℤ → ℕ → ℤ) (G : ℕ → ℕ → ℤ) (E : ℕ → ℤ → ℤ)
    (he : ∀ r t m n, E m t + t*m + r*(t+n) = G n m + 2*n*m + F r m*(t+n))
    (C : (P →₀ K) →+ T →₀ K)
    (hC : ∀ r l a, C (single (r,l) a) = ∑ k ∈ range (l+1), single ((r+k, l-k), (F r (l-k), k))
      (qBinom (v^2) l k * v^G k (l-k) * a))
    (x y z : P →₀ K) :
    hopfPair v x (M (fun i j => v^E i.2 j.1) y z) =
      (C x).sum fun p c => c * hopfPair v (single p.1 1) y * hopfPair v (single p.2 1) z := by
  induction x using Finsupp.induction_linear with
  | zero => simp [pz]
  | add _ _ p q => rw [pa, p, q, map_add, sum_add_index'] <;> intros <;> simp [add_mul]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mz, zp]
    | add _ _ p q => rw [ml, ap, p, q]; simp [ap, mul_add, add_mul]
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [zm, zp]
      | add _ _ p q => rw [mr, ap, p, q]; simp [ap, mul_add]
      | single k c =>
        obtain ⟨r,l⟩ := i
        obtain ⟨s,m⟩ := j
        obtain ⟨t,n⟩ := k
        rw [hC, ms, ps, ← sum_finsetSum_index]
        · simp only [Prod.mk_add_mk, sum_single_index, zero_mul, ps]
          by_cases e : l = m+n
          · subst e
            rw [if_pos rfl, Finset.sum_eq_single n]
            · simp only [Nat.add_sub_cancel, if_true]
              apply coeff h
              simp only [← sum_range_id, sum_range_add]
              push_cast [sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
              linear_combination he r t m n
            · intro k _ hk; simp [hk]
            · simp
          · rw [if_neg e, Finset.sum_eq_zero]
            intro k hk
            have := mem_range.1 hk
            split_ifs <;> first | omega | simp
        all_goals intros; simp [add_mul]

lemma inj (h : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    Function.Injective (fun i : ℤ => v^i) := fun i j e => by
  have p : v^(i-j) = 1 := by rw [zpow_sub₀ h, show v^i = v^j from e, div_self (zpow_ne_zero _ h)]
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (i-j) <;> rw [hk] at p <;> simp at p <;>
    by_contra <;> exact hv k (by omega) p

lemma nd (h : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    (x : P →₀ K) (hx : ∀ y, hopfPair v x y = 0) : x = 0 := by
  ext ⟨r,n⟩
  by_contra hn
  let S := x.support.filter fun p => p.2 = n
  have hi : (r,n) ∈ S := mem_filter.mpr ⟨mem_support_iff.mpr hn, rfl⟩
  let u := fun p : P => v ^ (p.1 + (n:ℤ))
  let d := fun p : P => x p * v ^ (p.1*(n:ℤ)-((n*(n-1)/2:ℕ):ℤ)) * qFact (v^2) n
  have hd (k : ℕ) : ∑ i ∈ S, d i * u i ^ k = 0 := by
    rw [← hx (single ((k:ℤ),n) 1), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sum_single_index, mul_zero, zero_mul, ite_self, mul_one]
    split
    · simp only [d, u]
      rw [← zpow_natCast (v ^ _), ← zpow_mul, mul_right_comm, mul_assoc (x i), ← zpow_add₀ h]
      ring_nf
    · rfl
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp (fun p : S => powersHom K (u p))
    fun a b e => Subtype.ext <| Prod.ext (add_right_cancel (inj h hv ((powersHom K).injective e)))
      ((mem_filter.1 a.2).2.trans (mem_filter.1 b.2).2.symm)
  exact mul_ne_zero (mul_ne_zero hn (zpow_ne_zero _ h)) (nz hv n)
    (Fintype.linearIndependent_iff.1 li (fun p => d p) (funext fun k => by
      simpa [S.sum_attach fun p => d p * u p ^ k.toAdd] using hd k.toAdd) ⟨_, hi⟩)

def A (q : K) (i j : ℕ) := qBinom q (i+j) i

lemma aa (q : K) (hn : ∀ i, qFact q i ≠ 0) (i j k : ℕ) :
    A q (i+j) k * A q i j = A q i (j+k) * A q j k := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hn i) (hn j)) (hn k))
  unfold A
  calc
    _ = qBinom q (i+j+k) (i+j) * (qBinom q (i+j) i * qFact q i * qFact q j) * qFact q k := by ring
    _ = qBinom q (i+(j+k)) i * qFact q i * (qBinom q (j+k) j * qFact q j * qFact q k) := by
      rw [fac, fac, fac, fac, add_assoc]
    _ = _ := by ring

end
end HallProof
open HallProof

theorem OMA.solution : type_of% @OMA.S_mo_490589.main := by
  intro K inst v h hv
  have hn := nz hv
  let Φ := (Finsupp.basisSingleOne.unitsSMul fun n => Units.mk0 _ (hn n)).repr.symm
  have hΦ (n : ℕ) : Φ (single n 1) = single n (qFact (v^2) n) := by
    simp [Φ, Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨⟨fun n k h => by simpa [Nat.add_sub_cancel' h] using fac (v^2) (n-k) k,
    fun f g k => assocM _ f g k (aa _ hn),
    fun f => unitM (A (v^2)) f fun i => ⟨q0 _ _, dg _ _⟩, Φ.toEquiv, hΦ, map_add Φ, Φ.map_smul,
    fun a b => ?_⟩,
    ⟨fun x y z => assocM (U v) x y z fun i j k => by
      simp only [U, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]; ring_nf,
    fun x => unitM (U v) x fun i => by simp [U], by change M (U v) _ _ = _ • M (U v) _ _; simp [ms, U, h],
    fun x y z => assocM (O v) x y z fun i j k => by
      simp only [O, Prod.fst_add, Prod.snd_add, Nat.cast_add, ← zpow_add₀ h]; ring_nf,
    fun x => unitM (O v) x fun i => by simp [O], by change M (O v) _ _ = _ • M (O v) _ _; simp [ms, O, h],
    compat h⟩,
    ⟨pr h (fun r _ => r) (fun k m => -(2*k*m)) (fun m t => -(m*t)) (fun _ _ _ _ => by ring)
      (.mk' _ (ua v)) (fun _ _ _ => by simp [ubComul, sum_single_index]), fun x y f => ?_,
      fun m n => by simp [ps]⟩,
    nd h hv, fun f hf => nd h hv f fun x => by rw [sym, hf]⟩
  · change Φ _ = M (A (v^2)) (Φ _) (Φ _)
    rw [hΦ, hΦ, hΦ, ms, A, fac]
  · change hopfPair v (M (U v) x y) f = _
    rw [sym]
    refine (pr h (fun r m => r - m) (fun k m => -(k*m)) (fun m t => -(2*t*m))
      (fun _ _ _ _ => by ring) (.mk' _ (da v)) (fun _ _ _ => by simp [ds, D])
      f x y).trans (Finsupp.sum_congr fun p _ => ?_)
    rw [sym v _ x, sym v _ y]
end
