import OMAReductions.R_mo_250801_R3

-- Reduction mo-250801.R3.H2.R2 of step mo-250801.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_250801_R3_H2_R2

open Finset

-- Source: P.-S. Park, MathOverflow 250801. The suggestion to isolate
-- binary representability appears in @kkvirani's note 3089988.
-- Coefficient descent builds on @KoaOkano, @RGerhardt-Pressmind
-- and @moussan. No other reduction of this step is imported.
--
-- G(n) strips a square d² and tests a root r of -k modulo the
-- remaining t. Only the residues of t and (r²+k)/t modulo 8 matter
-- after the root test. The lemmas certified_norm and norm_certificate
-- prove both directions, including n = 0.
--
-- A height m is attained if a*u + b*v + c*w = m*a*b*c with G on
-- each of u,v,w. Weighted box counting proves that some positive
-- height m with 5*m² < 24*k is attained for a squarefree product.
-- The same argument in rank three gives height one under roots.
--
-- The remaining scans ask for a choice of e,z and a progression
-- in v such that a divides c*(a*b*j-e*z²)-b*v, with G on the two
-- resulting values. In particular 0 ≤ e*z² ≤ a*b*j and v ≥ 0.
-- Restricting the last block to an axis in these scans is a
-- sufficient condition. Its existence is not assumed elsewhere.

/-- At height two, find a progression meeting both local square-root tests at height one. -/
def H1 : Prop :=
  ∀ k ∈ ({4,5,6,7,8,10} : Finset ℤ),
  let G := fun n : ℤ => ∃ d t r s : ℤ, n = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
    (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1)
  let primitive := fun a b c : ℤ =>
    ∀ d e f : ℤ, 0 < d → 0 < e → 0 < f → d ∣ a → e ∣ b → f ∣ c →
      1 < d*e*f → G (d*e) → G (e*f) → ¬ G (f*d)
  let roots := fun a b c : ℤ =>
    (∃ r : ℤ, a ∣ b+c*r^2) ∧ (∃ r : ℤ, b ∣ c+a*r^2) ∧ (∃ r : ℤ, c ∣ a+b*r^2)
  ∀ a b c : ℤ, 0 < a → a ≤ b → b ≤ c → Squarefree (a*b*c).toNat →
    primitive a b c → ¬ G (a*b) → ¬ G (b*c) → ¬ G (c*a) → ¬ roots a b c →
    let hit := fun m : ℤ => ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ a*u+b*v+c*w = a*b*c*m
    let scan := fun j : ℤ => ∃ e z v : ℤ, (e = 1 ∨ e = k) ∧ G v ∧
      let R := c*(a*b*j-e*z^2)-b*v
      a ∣ R ∧ G (R/a)
    hit 2 → scan 1

/-- From a higher short multiple, find an admissible progression at a strictly lower height. -/
def H2 : Prop :=
  ∀ k ∈ ({4,5,6,7,8,10} : Finset ℤ),
  let G := fun n : ℤ => ∃ d t r s : ℤ, n = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
    (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1)
  let primitive := fun a b c : ℤ =>
    ∀ d e f : ℤ, 0 < d → 0 < e → 0 < f → d ∣ a → e ∣ b → f ∣ c →
      1 < d*e*f → G (d*e) → G (e*f) → ¬ G (f*d)
  let roots := fun a b c : ℤ =>
    (∃ r : ℤ, a ∣ b+c*r^2) ∧ (∃ r : ℤ, b ∣ c+a*r^2) ∧ (∃ r : ℤ, c ∣ a+b*r^2)
  ∀ a b c : ℤ, 0 < a → a ≤ b → b ≤ c → Squarefree (a*b*c).toNat →
    primitive a b c → ¬ G (a*b) → ¬ G (b*c) → ¬ G (c*a) → ¬ roots a b c →
    let hit := fun m : ℤ => ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ a*u+b*v+c*w = a*b*c*m
    let scan := fun j : ℤ => ∃ e z v : ℤ, (e = 1 ∨ e = k) ∧ G v ∧
      let R := c*(a*b*j-e*z^2)-b*v
      a ∣ R ∧ G (R/a)
    ∀ m : ℤ, 3 ≤ m → 5*m^2 < 24*k → hit m → ∃ j : ℤ, 0 < j ∧ j < m ∧ scan j

-- Variance identity for a single coordinate.
lemma distances {α : Type*} (S : Finset α) (x : α → ℤ) :
    ∑ i ∈ S, ∑ j ∈ S, (x i - x j)^2 =
      2 * S.card * ∑ i ∈ S, x i ^ 2 - 2 * (∑ i ∈ S, x i)^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  ring

-- If the points are separated, their total weight is at most the weight at the origin.
lemma weight_bound {α ι : Type*} [Fintype ι] (S : Finset α) (b : ι → ℤ)
    (hb : ∀ i, 0 ≤ b i) (x : α → ι → ℤ) (D : ℤ) (hD : 0 < D)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 4*D ≤ ∑ i, b i * (x u i - x v i)^2) :
    ∑ u ∈ S, (2*D - ∑ i, b i * x u i ^ 2) ≤ 2*D := by
  classical
  by_cases hS : S.Nonempty
  · have hpos : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr hS
    have hlo : (S.card : ℤ) * (4*D * (S.card - 1)) ≤
        ∑ u ∈ S, ∑ v ∈ S, ∑ i, b i * (x u i - x v i)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      calc
        _ = ∑ v ∈ S, (4*D - if u = v then 4*D else 0) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem S u _ hu]
          ring
        _ ≤ _ := sum_le_sum fun v hv => by
          by_cases he : u = v
          · subst v; simp
          · simpa [he] using h u hu v hv he
    have hhi : (∑ u ∈ S, ∑ v ∈ S, ∑ i, b i * (x u i - x v i)^2) ≤
        2 * S.card * ∑ u ∈ S, ∑ i, b i * x u i ^ 2 := by
      simp_rw [show ∀ u, (∑ v ∈ S, ∑ i, b i * (x u i - x v i)^2) =
        ∑ i, ∑ v ∈ S, b i * (x u i - x v i)^2 from fun _ => sum_comm]
      rw [sum_comm, sum_comm (s := S), mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp_rw [← mul_sum, distances S (fun u => x u i)]
      nlinarith only [mul_nonneg (hb i) (sq_nonneg (∑ u ∈ S, x u i))]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hlo.trans hhi]
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
    omega

lemma centered_sum (n : ℕ) (t : ℤ) :
    3 * (∑ i ∈ range n, (2*(i : ℤ)+1-t)^2) =
    (n : ℤ) * (n^2 - 1) + 3*n*(n-t)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma box_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (i : ι) :
    3 * (∑ x : ∀ j, Fin (n j), (2*((x i).val : ℤ)+1-n i)^2) =
      (Fintype.card (∀ j, Fin (n j)) : ℤ) * ((n i : ℤ)^2-1) := by
  let f (m : ℕ) := (2*(m : ℤ)+1-n i)^2
  let e := Equiv.piSplitAt i (fun j => Fin (n j))
  have h : (∑ x : ∀ j, Fin (n j), f (x i)) =
      ∑ y : Fin (n i) × (∀ j : {j // j ≠ i}, Fin (n j.val)), f y.1 :=
    e.sum_comp (fun y => f y.1)
  change 3 * (∑ x : ∀ j, Fin (n j), f (x i)) = _
  rw [h, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  simp_rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fin.sum_univ_eq_sum_range f]
  have hh := centered_sum (n i) (n i)
  dsimp only [f]
  push_cast
  rw [mul_left_comm, hh, sub_self]
  ring

-- Summing the weights over all colors bounds the size of a separated box.
lemma box_collision {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (n : ι → ℕ) (b : ι → ℤ) (hb : ∀ i, 0 ≤ b i)
    (D : ℤ) (hD : 0 < D) (f : (ι → ℤ) → β)
    (h : (Fintype.card β : ℤ) * (6*D) <
      (∏ i, (n i : ℤ)) * (6*D - ∑ i, b i * ((n i : ℤ)^2 - 1))) :
    ∃ u v : ι → ℤ, u ≠ v ∧ f u = f v ∧ ∑ i, b i * (u i - v i)^2 < D := by
  classical
  let X := ∀ i, Fin (n i)
  let pt (x : X) (i : ι) : ℤ := (x i).val
  let c (x : X) := f (pt x)
  let g (x : X) (i : ι) := 2 * pt x i + 1 - (n i : ℤ)
  let w (x : X) := 2*D - ∑ i, b i * g x i ^ 2
  by_contra! hsep
  have he : (∑ x : X, w x) ≤ (Fintype.card β : ℤ) * (2*D) := by
    rw [← sum_fiberwise univ c w, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro t _
    apply weight_bound _ b hb g D hD
    intro u hu v hv huv
    have hne : pt u ≠ pt v := by
      intro e
      apply huv
      funext i
      exact Fin.ext (Int.ofNat_inj.mp (congrFun e i))
    have hcv : f (pt u) = f (pt v) :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    refine (mul_le_mul_of_nonneg_left (hsep (pt u) (pt v) hne hcv) (by norm_num : (0 : ℤ) ≤ 4)).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [g]
    ring
  have hcard : (Fintype.card X : ℤ) = ∏ i, (n i : ℤ) := by
    simp [X, Fintype.card_pi]
  have hw : 3 * (∑ x : X, w x) =
      (∏ i, (n i : ℤ)) * (6*D - ∑ i, b i * ((n i : ℤ)^2 - 1)) := by
    dsimp only [w]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm, mul_sub, mul_sum,
      ← hcard, mul_sub (Fintype.card X : ℤ), mul_sum]
    congr 1
    · ring
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, mul_left_comm, show 3 * (∑ x : X, g x i ^ 2) =
      (Fintype.card X : ℤ) * ((n i : ℤ)^2 - 1) from box_moment n i]
    ring
  linarith only [he,hw,h]

-- A thousand subdivisions per unit make a uniform rounding estimate enough.
lemma side_length (b D L : ℤ) (hb : 0 < b) (hb' : b ≤ 10*D) (hD : 0 < D)
    (hL : 0 < L) (hL' : L ≤ 1200000) :
    ∃ n : ℕ, L*D ≤ b*(n : ℤ)^2 ∧ b*((n : ℤ)^2-1) ≤ (L+10000)*D := by
  let t := (L*D).toNat / b.toNat
  let m := Nat.sqrt t
  have hb0 : 0 < b.toNat := by omega
  have hm0 : m*m*b.toNat ≤ (L*D).toNat :=
    (Nat.le_div_iff_mul_le hb0).mp (Nat.sqrt_le t)
  have hm1 : (L*D).toNat < (m+1)*(m+1)*b.toNat :=
    (Nat.div_lt_iff_lt_mul hb0).mp (Nat.lt_succ_sqrt t)
  have he := Int.toNat_of_nonneg (mul_pos hL hD).le
  have hlo : (m : ℤ)*m*b ≤ L*D := by
    simpa only [Int.natCast_mul, Int.toNat_of_nonneg hb.le, he]
      using (Int.ofNat_le.mpr hm0)
  have hhi : L*D < ((m : ℤ)+1)*(m+1)*b := by
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.toNat_of_nonneg hb.le, he]
      using (Int.ofNat_lt.mpr hm1)
  refine ⟨m+1, ?_, ?_⟩ <;> push_cast
  · linarith only [hhi]
  · linarith only [mul_nonneg hb.le (sq_nonneg ((m : ℤ)-300)), hlo, hb',
      mul_le_mul_of_nonneg_right hL' hD.le, hD]

lemma volume_estimate {ι : Type*} [Fintype ι] (b : ι → ℤ) (hb : ∀ i, 0 < b i)
    (D L R C : ℤ) (hD : 0 < D) (hL : 0 < L) (hR : 0 < R)
    (hR' : R + (Fintype.card ι : ℤ) * (L+10000) = 6000000)
    (n : ι → ℕ)
    (hn : ∀ i, L*D ≤ b i*(n i : ℤ)^2 ∧ b i*((n i : ℤ)^2-1) ≤ (L+10000)*D)
    (h : (C*6000000)^2 * (∏ i, b i) < (L*D)^Fintype.card ι * R^2) :
    C * (6*(1000^2*D)) <
      (∏ i, (n i : ℤ)) * (6*(1000^2*D) - ∑ i, b i * ((n i : ℤ)^2 - 1)) := by
  have hpr : (L*D)^Fintype.card ι ≤ (∏ i, b i)*(∏ i, (n i : ℤ))^2 := by
    have e := prod_le_prod (s := univ) (fun _ _ => (mul_pos hL hD).le)
      (fun i _ => (hn i).1)
    simpa only [prod_const, card_univ, prod_mul_distrib, prod_pow] using e
  have hs : (∑ i, b i * ((n i : ℤ)^2 - 1)) ≤ (Fintype.card ι : ℤ) * ((L+10000)*D) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => (hn i).2))
  have h1 : (C*6000000)^2 < ((∏ i, (n i : ℤ))*R)^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ ∏ i, b i from prod_nonneg fun i _ => (hb i).le)
    refine (h.trans_le (mul_le_mul_of_nonneg_right hpr (sq_nonneg R))).trans_eq ?_
    ring
  have hp : 0 ≤ ∏ i, (n i : ℤ) := prod_nonneg fun _ _ => by positivity
  have h2 : C*6000000 < (∏ i, (n i : ℤ))*R := by
    by_contra! hc
    exact h1.not_ge (pow_le_pow_left₀ (mul_nonneg hp hR.le) hc 2)
  calc
    _ = C*6000000*D := by ring
    _ < (∏ i, (n i : ℤ))*R*D := mul_lt_mul_of_pos_right h2 hD
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      linarith only [hs, congrArg (fun x : ℤ => x*D) hR']

-- The colors may be arbitrary. Their number enters only through its square.
lemma short_difference {ι β : Type*} [DecidableEq ι] [Fintype ι] [Fintype β]
    (b : ι → ℤ) (D L R : ℤ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 10*D)
    (hD : 0 < D) (hL : 0 < L) (hL' : L ≤ 1200000) (hR : 0 < R)
    (hR' : R + (Fintype.card ι : ℤ) * (L+10000) = 6000000) (f : (ι → ℤ) → β)
    (h : (1000^Fintype.card ι * (Fintype.card β : ℤ)*6000000)^2 * (∏ i, b i) <
      (L*D)^Fintype.card ι * R^2) :
    ∃ u v : ι → ℤ, f u = f v ∧ 0 < ∑ i, b i * (u i - v i)^2 ∧
      ∑ i, b i * (u i - v i)^2 < D := by
  choose n hn using fun i => side_length (b i) D L (hb i) (hb' i) hD hL hL'
  let q (u : ι → ℤ) (i : ι) := u i / 1000
  let g (u : ι → ℤ) : (ι → ZMod 1000) × β := (fun i => (u i : ZMod 1000), f (q u))
  have hv := volume_estimate b hb D L R _ hD hL hR hR' n hn h
  have hc : (Fintype.card ((ι → ZMod 1000) × β) : ℤ) =
      1000^Fintype.card ι * (Fintype.card β : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    rfl
  rw [← hc] at hv
  obtain ⟨x,y,hne,he,hxy⟩ := box_collision n b (fun i => (hb i).le)
    (1000^2 * D) (by positivity) g hv
  have hd (i : ι) : x i - y i = 1000 * (q x i - q y i) := by
    have hm : x i ≡ y i [ZMOD 1000] :=
      (ZMod.intCast_eq_intCast_iff (x i) (y i) 1000).mp (congrFun (congrArg Prod.fst he) i)
    change x i % 1000 = y i % 1000 at hm
    dsimp only [q]
    omega
  refine ⟨q x, q y, congrArg Prod.snd he, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hi' : q x i - q y i ≠ 0 := by
      intro heq
      apply hi
      exact sub_eq_zero.mp (by rw [hd,heq,mul_zero])
    exact sum_pos' (fun j _ => mul_nonneg (hb j).le (sq_nonneg _))
      ⟨i,mem_univ i,mul_pos (hb i) (sq_pos_of_ne_zero hi')⟩
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1000 : ℤ)^2 by norm_num)
    refine lt_of_eq_of_lt ?_ hxy
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    ring

-- The first floor(p/2)+1 squares are distinct, including at p = 2.
lemma field_pair (p : ℕ) [hp : Fact p.Prime] (k t : ZMod p) (hk : k ≠ 0) :
    ∃ u v : ZMod p, u^2 + k*v^2 = t := by
  let S := range (p / 2 + 1)
  let f (x : ℕ) := (x : ZMod p)^2
  let g (x : ℕ) := t - k*f x
  have hin : Set.InjOn f S := by
    intro x hx y hy eq
    have hp' := hp.out.two_le
    change x ∈ range (p/2+1) at hx
    change y ∈ range (p/2+1) at hy
    rw [mem_range] at hx hy
    by_contra hne
    have hv : x+y < p := by omega
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · have h := congrArg ZMod.val e
      rw [ZMod.val_cast_of_lt (by omega : x < p), ZMod.val_cast_of_lt (by omega : y < p)] at h
      exact hne h
    · have h : ((x+y : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,e,neg_add_cancel]
      have h' := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt hv, ZMod.val_zero] at h'
      omega
  have hgn : Set.InjOn g S := by
    intro x hx y hy e
    exact hin hx hy (mul_left_cancel₀ hk (sub_right_injective e))
  have hit : (S.image f ∩ S.image g).Nonempty := by
    rw [← card_pos]
    have h := card_union_add_card_inter (S.image f) (S.image g)
    have h' := card_le_univ (S.image f ∪ S.image g)
    rw [ZMod.card] at h'
    rw [card_image_iff.mpr hin, card_image_iff.mpr hgn, show S.card = p/2+1 from card_range _] at h
    omega
  obtain ⟨s,hs⟩ := hit
  obtain ⟨hx,hy⟩ := mem_inter.mp hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,e⟩ := mem_image.mp hy
  exact ⟨x,y,eq_sub_iff_add_eq.mp e.symm⟩

-- Compress two pairs to two colors. The kernel is totally isotropic.
lemma local_filter (p : ℕ) [Fact p.Prime] (k b c : ZMod p) :
    ∃ f : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p × ZMod p,
    ∀ x y z w X Y Z W, f x y z w = f X Y Z W →
      b*((x-X)^2+k*(y-Y)^2) + c*((z-Z)^2+k*(w-W)^2) = 0 := by
  by_cases hk : k = 0
  · refine ⟨fun x _ z _ => (x,z), ?_⟩
    intro x y z w X Y Z W h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [hk]
  by_cases hc : c = 0
  · refine ⟨fun x y _ _ => (x,y), ?_⟩
    intro x y z w X Y Z W h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [hc]
  obtain ⟨u,v,hu⟩ := field_pair p k (-b/c) hk
  have he : b+c*(u^2+k*v^2) = 0 := by
    rw [hu, mul_div_cancel₀ _ hc, add_neg_cancel]
  refine ⟨fun x y z w => (z - (u*x-k*v*y), w - (u*y+v*x)), ?_⟩
  intro x y z w X Y Z W h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hz : z-Z = u*(x-X)-k*v*(y-Y) := by linear_combination h₁
  have hw : w-W = u*(y-Y)+v*(x-X) := by linear_combination h₂
  rw [hz, hw]
  linear_combination ((x-X)^2+k*(y-Y)^2) * he

lemma six_filter (p : ℕ) [Fact p.Prime] (k a b c : ℤ) (hp : (p : ℤ) ∣ a*b*c) :
    ∃ f : (Fin 6 → ℤ) → ZMod p × ZMod p, ∀ u v, f u = f v → (p : ℤ) ∣
      a*((u 0-v 0)^2+k*(u 1-v 1)^2) + b*((u 2-v 2)^2+k*(u 3-v 3)^2) +
        c*((u 4-v 4)^2+k*(u 5-v 5)^2) := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
  push_cast at h
  rw [mul_eq_zero, mul_eq_zero] at h
  rcases h with (ha|hb)|hc
  · obtain ⟨g,hg⟩ := local_filter p k b c
    refine ⟨fun u => g (u 2) (u 3) (u 4) (u 5), ?_⟩
    intro u v e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,zero_mul,zero_add]
    exact hg _ _ _ _ _ _ _ _ e
  · obtain ⟨g,hg⟩ := local_filter p k a c
    refine ⟨fun u => g (u 0) (u 1) (u 4) (u 5), ?_⟩
    intro u v e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb,zero_mul,add_zero]
    exact hg _ _ _ _ _ _ _ _ e
  · obtain ⟨g,hg⟩ := local_filter p k a b
    refine ⟨fun u => g (u 0) (u 1) (u 2) (u 3), ?_⟩
    intro u v e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc,zero_mul,add_zero]
    exact hg _ _ _ _ _ _ _ _ e

-- Independent local colors multiply. No lifting at a repeated prime is needed.
lemma combine_filters {X : Type} (Q : X → X → ℤ) (n d : ℕ) (hn : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, ∃ f : X → Fin (p^d),
      ∀ u v, f u = f v → (p : ℤ) ∣ Q u v) :
    ∃ f : X → Fin (n^d), ∀ u v, f u = f v → (n : ℤ) ∣ Q u v := by
  classical
  choose f hf using fun p : ↥n.primeFactors => h p.val p.property
  let Y := ∀ p : ↥n.primeFactors, Fin (p.val^d)
  have hy : Fintype.card Y = n^d := by
    simp only [Y, Fintype.card_pi, Fintype.card_fin]
    rw [prod_coe_sort n.primeFactors (fun p => p^d), prod_pow,
      Nat.prod_primeFactors_of_squarefree hn]
  let e := Fintype.equivFinOfCardEq hy
  refine ⟨fun x => e (fun p => f p x), ?_⟩
  intro u v he
  have hn' : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) := by
    rw [← Nat.cast_prod (fun i => i), Nat.prod_primeFactors_of_squarefree hn]
  rw [hn']
  apply prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
  · intro p hp
    exact hf ⟨p,hp⟩ u v (congrFun (e.injective he) ⟨p,hp⟩)

lemma short_multiple {ι : Type} [DecidableEq ι] [Fintype ι] (b : ι → ℤ)
    (n d : ℕ) (t L R : ℤ) (hn : 0 < n) (hs : Squarefree n) (ht : 0 < t)
    (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 10*(t*n))
    (hL : 0 < L) (hL' : L ≤ 1200000) (hR : 0 < R)
    (hR' : R + (Fintype.card ι : ℤ)*(L+10000) = 6000000)
    (h : (1000^Fintype.card ι * (n : ℤ)^d*6000000)^2 * (∏ i, b i) <
      (L*(t*n))^Fintype.card ι * R^2)
    (hc : ∀ p ∈ n.primeFactors, ∃ f : (ι → ℤ) → Fin (p^d),
      ∀ u v, f u = f v → (p : ℤ) ∣ ∑ i, b i * (u i - v i)^2) :
    ∃ m : ℤ, 0 < m ∧ m < t ∧ ∃ x : ι → ℤ, ∑ i, b i * x i ^ 2 = (n : ℤ)*m := by
  obtain ⟨f,hf⟩ := combine_filters (fun u v : ι → ℤ => ∑ i, b i * (u i - v i)^2) n d hs hc
  obtain ⟨u,v,e,h₁,h₂⟩ := short_difference b (t*n) L R hb hb' (by positivity)
    hL hL' hR hR' f (by rw [Fintype.card_fin, Nat.cast_pow]; exact h)
  obtain ⟨m,hm⟩ := hf u v e
  have hnp : (0 : ℤ) < n := by exact_mod_cast hn
  rw [hm] at h₁ h₂
  rw [mul_comm t] at h₂
  exact ⟨m, pos_of_mul_pos_right h₁ hnp.le, lt_of_mul_lt_mul_left h₂ hnp.le,
    (fun i => u i - v i), hm⟩

lemma six_volume (k n t : ℤ) (hn : 0 < n) (hk : 0 < k) (ht : 24*k ≤ 5*t^2) :
    (1000^6*n^2*6000000)^2 * (n^2*k^3) < (750000*(t*n))^6 * 1440000^2 := by
  have h := pow_le_pow_left₀ (show 0 ≤ 24*k by positivity) ht 3
  have hh : 0 < n^6*k^3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n^6 by positivity),hh]

lemma coefficient_bounds (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ≤ a*b*c ∧ b ≤ a*b*c ∧ c ≤ a*b*c := by
  have hab : 0 < a*b := mul_pos ha hb
  have h₁ : a ≤ a*b := by nlinarith
  have h₂ : b ≤ a*b := by nlinarith
  have h₃ : a*b ≤ a*b*c := by nlinarith
  exact ⟨h₁.trans h₃,h₂.trans h₃,by nlinarith⟩

set_option maxHeartbeats 850000 in
lemma six_short (k a b c t : ℤ) (n : ℕ) (hk : 0 < k) (hk' : k ≤ 10)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : (n : ℤ) = a*b*c) (hs : Squarefree n)
    (ht : 0 < t) (ht' : 24*k ≤ 5*t^2) :
    ∃ m : ℤ, 0 < m ∧ m < t ∧ ∃ x : Fin 6 → ℤ,
      a*(x 0^2+k*x 1^2)+b*(x 2^2+k*x 3^2)+c*(x 4^2+k*x 5^2) = (n : ℤ)*m := by
  let B : Fin 6 → ℤ := ![a,a*k,b,b*k,c,c*k]
  have hpos : 0 < (n : ℤ) := hn.symm ▸ (by positivity : 0 < a*b*c)
  have hn0 : 0 < n := by omega
  have hB (i : Fin 6) : 0 < B i := by
    fin_cases i <;> simp [B] <;> positivity
  have hm : (n : ℤ) ≤ t*n := by nlinarith
  have hu (i : Fin 6) : B i ≤ 10*(t*n) := by
    have hall (r : ℤ) (hr : 0 < r) (hl : r ≤ a*b*c) :
        r ≤ 10*(t*n) ∧ r*k ≤ 10*(t*n) := by
      rw [← hn] at hl
      exact ⟨by omega, by linarith only [mul_le_mul_of_nonneg_left hk' hr.le,hl,hm]⟩
    obtain ⟨e,f,g⟩ := coefficient_bounds a b c ha hb hc
    obtain ⟨a₁,a₂⟩ := hall a ha e
    obtain ⟨b₁,b₂⟩ := hall b hb f
    obtain ⟨c₁,c₂⟩ := hall c hc g
    fin_cases i <;> simp only [B] <;> assumption
  have hp : ∏ i, B i = (n : ℤ)^2*k^3 := by
    simp [B, Fin.prod_univ_succ, hn]
    ring
  have hw (x : Fin 6 → ℤ) : (∑ i, B i * x i ^ 2) =
      a*(x 0^2+k*x 1^2)+b*(x 2^2+k*x 3^2)+c*(x 4^2+k*x 5^2) := by
    simp [B, Fin.sum_univ_succ]
    ring
  have hf (p : ℕ) (h : p ∈ n.primeFactors) :
      ∃ f : (Fin 6 → ℤ) → Fin (p^2), ∀ u v, f u = f v → (p : ℤ) ∣ ∑ i, B i*(u i-v i)^2 := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    have hd : (p : ℤ) ∣ a*b*c := by
      rw [← hn]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors h)
    obtain ⟨g,hg⟩ := six_filter p k a b c hd
    let e := Fintype.equivFinOfCardEq (show Fintype.card (ZMod p × ZMod p) = p^2 by
      rw [Fintype.card_prod, ZMod.card, sq])
    refine ⟨fun u => e (g u), ?_⟩
    intro u v huv
    rw [hw (fun i => u i-v i)]
    exact hg u v (e.injective huv)
  obtain ⟨m,h₁,h₂,x,hx⟩ := short_multiple B n 2 t 750000 1440000 hn0 hs ht hB hu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp,Fintype.card_fin]; exact six_volume k n t hpos hk ht') hf
  exact ⟨m,h₁,h₂,x,(hw x).symm.trans hx⟩

lemma root_filter (p : ℕ) (a b c r : ℤ) (hp : (p : ℤ) ∣ a) (hr : a ∣ b+c*r^2)
    (x y z X Y Z : ℤ) (h : ((z - r*y : ℤ) : ZMod p) = ((Z - r*Y : ℤ) : ZMod p)) :
    (p : ℤ) ∣ a*(x-X)^2+b*(y-Y)^2+c*(z-Z)^2 := by
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
  have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hp.trans hr)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h hb ⊢
  rw [ha,zero_mul,zero_add, show (z : ZMod p)-Z = r*((y : ZMod p)-Y) by
    linear_combination h]
  linear_combination ((y : ZMod p)-Y)^2 * hb

-- A determinant-one ternary section already has a unit vector.
set_option maxHeartbeats 800000 in
lemma three_exact (a b c : ℤ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : (n : ℤ) = a*b*c) (hs : Squarefree n)
    (ra : ∃ r : ℤ, a ∣ b+c*r^2) (rb : ∃ r : ℤ, b ∣ c+a*r^2)
    (rc : ∃ r : ℤ, c ∣ a+b*r^2) :
    ∃ x y z : ℤ, a*x^2+b*y^2+c*z^2 = a*b*c := by
  let B : Fin 3 → ℤ := ![a,b,c]
  have hpos : 0 < (n : ℤ) := by rw [hn]; positivity
  have hn0 : 0 < n := by omega
  have hB (i : Fin 3) : 0 < B i := by
    fin_cases i <;> simp only [B] <;> assumption
  have hu (i : Fin 3) : B i ≤ 10*(2*(n : ℤ)) := by
    obtain ⟨e,f,g⟩ := coefficient_bounds a b c ha hb hc
    rw [hn]
    fin_cases i <;> simp [B] <;> linarith
  have hw (x : Fin 3 → ℤ) : (∑ i, B i * x i ^ 2) = a*x 0^2+b*x 1^2+c*x 2^2 := by
    simp [B, Fin.sum_univ_succ, add_assoc]
  have hp : ∏ i, B i = (n : ℤ) := by simp [B, Fin.prod_univ_succ, hn, mul_assoc]
  have hf (p : ℕ) (h : p ∈ n.primeFactors) :
      ∃ f : (Fin 3 → ℤ) → Fin (p^1), ∀ u v, f u = f v → (p : ℤ) ∣ ∑ i, B i*(u i-v i)^2 := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    have hd : (p : ℤ) ∣ a*b*c := by
      rw [← hn]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors h)
    let e := Fintype.equivFinOfCardEq (show Fintype.card (ZMod p) = p^1 by
      rw [ZMod.card, pow_one])
    have hd' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors h)
    rw [hd'.dvd_mul, hd'.dvd_mul] at hd
    rcases hd with (pa|pb)|pc
    · obtain ⟨r,hr⟩ := ra
      refine ⟨fun u => e (u 2 - r*u 1 : ℤ), ?_⟩
      intro u v huv
      rw [hw (fun i => u i-v i)]
      exact root_filter p a b c r pa hr _ _ _ _ _ _ (e.injective huv)
    · obtain ⟨r,hr⟩ := rb
      refine ⟨fun u => e (u 0 - r*u 2 : ℤ), ?_⟩
      intro u v huv
      rw [hw (fun i => u i-v i), add_assoc, add_comm]
      exact root_filter p b c a r pb hr _ _ _ _ _ _ (e.injective huv)
    · obtain ⟨r,hr⟩ := rc
      refine ⟨fun u => e (u 1 - r*u 0 : ℤ), ?_⟩
      intro u v huv
      rw [hw (fun i => u i-v i), add_comm, ← add_assoc]
      exact root_filter p c a b r pc hr _ _ _ _ _ _ (e.injective huv)
  obtain ⟨m,h₁,h₂,x,hx⟩ := short_multiple B n 1 2 1200000 2370000 hn0 hs (by norm_num) hB hu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp,Fintype.card_fin]; linarith only [show 0 < (n : ℤ)^3 by positivity]) hf
  rw [hw,show m = 1 by omega,mul_one,hn] at hx
  exact ⟨x 0,x 1,x 2,hx⟩

-- For the six discriminants in this problem every nonprincipal reduced
-- form fails to represent 1 even modulo 8.
set_option maxHeartbeats 800000 in
lemma reduced_obstruction (a b c k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ))
    (ha : 2 ≤ a) (hb : -a ≤ 2*b ∧ 2*b ≤ a) (hc : a ≤ c) (hd : a*c-b^2 = k)
    (x y : ZMod 8) (he : a*x^2+2*b*x*y+c*y^2 = 1) : False := by
  simp only [mem_insert, mem_singleton] at hk
  have hh : 4*b^2 ≤ a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ a+2*b by omega)]
  have hu : 3*a^2 ≤ 40 := by
    nlinarith only [show k ≤ 10 by omega, hd, hh, mul_le_mul_of_nonneg_left hc (show 0 ≤ a by omega)]
  have hu' : a ≤ 3 := by by_contra! h; nlinarith
  have hb₁ : -1 ≤ b := by omega
  have hb₂ : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hd he hc <;>
    (have hs : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega) <;>
    rcases hs with rfl|rfl|rfl|rfl <;> first | omega | (revert he; norm_num; revert x y; decide)

-- Shear the second basis vector, then exchange the two coordinates.
set_option maxHeartbeats 900000 in
lemma binary_one (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ))
    (a b c : ℤ) (ha : 0 < a) (hd : a*c-b^2 = k)
    (hw : ∃ x y j : ℤ, a*x^2+2*b*x*y+c*y^2 = 1+8*j) :
    ∃ x y : ℤ, a*x^2+2*b*x*y+c*y^2 = 1 := by
  generalize hN : a.toNat = N
  induction N using Nat.strong_induction_on generalizing a b c with
  | h N ih =>
    by_cases h : a = 1
    · exact ⟨1,0,by simp [h]⟩
    let q := (2*b+a)/(2*a)
    let B := b-a*q
    let C := c-2*b*q+a*q^2
    have hb : -a ≤ 2*B ∧ 2*B ≤ a := by
      have h0 := Int.emod_nonneg (2*b+a) (show 2*a ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos (2*b+a) (show 0 < 2*a by omega)
      have h2 := Int.emod_add_mul_ediv (2*b+a) (2*a)
      dsimp [B,q]
      constructor <;> linarith
    have hdet : C*a - B^2 = k := by
      dsimp [C,B]
      linear_combination hd
    have hC : 0 < C := by
      have hpos : 0 < k := by simp only [mem_insert,mem_singleton] at hk; omega
      exact pos_of_mul_pos_left (by linarith only [hdet,hpos,sq_nonneg B] : 0 < C*a) ha.le
    have hw' : ∃ x y j : ℤ, C*x^2+2*B*x*y+a*y^2 = 1+8*j := by
      obtain ⟨x,y,j,e⟩ := hw
      refine ⟨y,x+q*y,j,?_⟩
      dsimp [C,B]
      linear_combination e
    have hlt : C < a := by
      by_contra! hc
      obtain ⟨x,y,j,e⟩ := hw'
      have e' := congrArg (Int.cast : ℤ → ZMod 8) e
      push_cast at e'
      rw [show (8 : ZMod 8) = 0 by decide,zero_mul,add_zero] at e'
      exact reduced_obstruction a B C k hk (by omega) hb hc (by linarith only [hdet]) y x
        (by linear_combination e')
    obtain ⟨x,y,e⟩ := ih C.toNat (by omega) C B a hC hdet hw' rfl
    refine ⟨y-q*x,x,?_⟩
    dsimp [C,B] at e
    linear_combination e

-- The test is one square root modulo t with a mod 8 condition.
-- When the leading coefficient is 1+4k modulo 8, (1,2) works.
lemma certified_norm (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ))
    (n : ℤ)
    (h : ∃ d t r s : ℤ, n = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
      (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1)) :
    ∃ x y : ℤ, x^2+k*y^2 = n := by
  obtain ⟨d,t,r,s,hd,ht,he,hm⟩ := h
  have h₁ : ∃ x y j : ℤ, t*x^2+2*r*x*y+s*y^2 = 1+8*j := by
    rcases hm with h|h|h
    · exact ⟨1,0,t/8,by ring_nf; omega⟩
    · have ht' : t%2 = 1 := by omega
      have hh : (t*s)%2 = (r^2+k)%2 := congrArg (fun z : ℤ => z%2) he
      rw [Int.mul_emod, ht',one_mul,Int.emod_emod,Int.add_emod, sq, Int.mul_emod] at hh
      have hr : r%2 = 0 ∨ r%2 = 1 := by omega
      have hmod : (t+4*r+4*s)%8 = 1 := by rcases hr with e|e <;> rw [e] at hh <;> omega
      exact ⟨1,2,(t+4*r+4*s)/8,by ring_nf; omega⟩
    · exact ⟨0,1,s/8,by ring_nf; omega⟩
  obtain ⟨x,y,hxy⟩ := binary_one k hk t r s ht (by linarith only [he]) h₁
  refine ⟨d*(t*x+r*y),d*y,?_⟩
  rw [hd]
  linear_combination d^2*t*hxy - d^2*y^2*he

lemma primitive_certificate (k u v n : ℤ) (hn : 0 < n) (hv : IsCoprime v n)
    (he : u^2+k*v^2 = n) :
    ∃ r s : ℤ, n*s = r^2+k ∧ (n%8 = 1 ∨ (n+4*k)%8 = 1 ∨ s%8 = 1) := by
  obtain ⟨r,s,hr⟩ := hv
  let b := r*u
  let c := r^2+k*s*(1+r*v)
  let x := s*u
  have hd : n*c-b^2 = k := by
    dsimp [b,c]
    linear_combination -r^2 * he + k*(1+r*v)*hr
  have hu : n*x+b*v = u := by dsimp [x,b]; linear_combination u*hr
  have hw : n*x^2+2*b*x*v+c*v^2 = 1 := by
    apply mul_left_cancel₀ hn.ne'
    linear_combination he + v^2*hd + (n*x+b*v+u)*hu
  have odd_sq (a : ℤ) (ha : a%2 = 1) : a^2%8 = 1 := by
    rw [sq, Int.mul_emod]
    have h : a%8 = 1 ∨ a%8 = 3 ∨ a%8 = 5 ∨ a%8 = 7 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> norm_num
  by_cases hh : v%2 = 1
  · let q := x*v
    let B := b+n*q
    let C := n*q^2+2*b*q+c
    refine ⟨B,C,?_,Or.inr (Or.inr ?_)⟩
    · dsimp [C,B]
      linear_combination hd
    · have hc : C = 1+(v^2-1)*(n*x^2-c) := by
        dsimp [C,q]
        linear_combination hw
      rw [hc,Int.add_emod, Int.mul_emod, Int.sub_emod, odd_sq v hh]
      norm_num
  · have hu' : u%2 = 1 := by
      by_contra! h
      have h2 : (2 : ℤ) ∣ u := ⟨u/2,by omega⟩
      have h3 : (2 : ℤ) ∣ v := ⟨v/2,by omega⟩
      have h4 : (2 : ℤ) ∣ n := by
        rw [← he]
        exact dvd_add (dvd_pow h2 (by decide : 2 ≠ 0))
          (dvd_mul_of_dvd_right (dvd_pow h3 (by decide : 2 ≠ 0)) k)
      have ht : (2 : ℤ) ∣ 1 := hr ▸ dvd_add (dvd_mul_of_dvd_right h3 r) (dvd_mul_of_dvd_right h4 s)
      norm_num at ht
    refine ⟨b,c,by linarith only [hd],?_⟩
    have h0 : v^2%8 = 0 ∨ v^2%8 = 4 := by
      rw [sq,Int.mul_emod]
      have ht : v%8 = 0 ∨ v%8 = 2 ∨ v%8 = 4 ∨ v%8 = 6 := by omega
      rcases ht with h|h|h|h <;> rw [h] <;> norm_num
    have h1 : (u^2+k*v^2)%8 = n%8 := congrArg (fun z : ℤ => z%8) he
    rw [Int.add_emod, odd_sq u hu', Int.mul_emod] at h1
    rcases h0 with h|h <;> rw [h] at h1 <;> omega

lemma norm_certificate (k : ℤ) (hk : 0 < k) (u v : ℤ) :
    ∃ d t r s : ℤ, u^2+k*v^2 = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
      (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1) := by
  generalize he : u^2+k*v^2 = n
  generalize hN : n.toNat = N
  induction N using Nat.strong_induction_on generalizing u v n with
  | h N ih =>
    have hn : 0 ≤ n := by rw [← he]; positivity
    rcases hn.eq_or_lt with e|hn
    · exact ⟨0,1,0,k,by simp [← e]⟩
    by_cases hv : IsCoprime v n
    · obtain ⟨r,s,h₁,h₂⟩ := primitive_certificate k u v n hn hv he
      exact ⟨1,n,r,s,by simp,hn,h₁,h₂⟩
    rw [Int.isCoprime_iff_gcd_eq_one] at hv
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hv
    have hd := Int.natCast_dvd_natCast.mpr hg
    have h₁ := hd.trans (Int.gcd_dvd_left v n)
    have h₂ := hd.trans (Int.gcd_dvd_right v n)
    have hu : (p : ℤ) ∣ u := by
      apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
      rw [show u^2 = n-k*v^2 by linarith only [he]]
      exact dvd_sub h₂ (dvd_mul_of_dvd_right (dvd_pow h₁ (by decide : 2 ≠ 0)) k)
    obtain ⟨U,hU⟩ := hu
    obtain ⟨V,hV⟩ := h₁
    let m := U^2+k*V^2
    have hm : n = (p : ℤ)^2*m := by rw [← he,hU,hV]; dsimp [m]; ring
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hm0 : 0 < m := pos_of_mul_pos_right (hm ▸ hn : 0 < (p : ℤ)^2*m) (sq_nonneg _)
    have hlt : m < n := by nlinarith only [hm0,hm,show 1 < (p : ℤ)^2 by nlinarith]
    obtain ⟨d,t,r,s,e,h'⟩ := ih m.toNat (by omega) U V m rfl rfl
    exact ⟨p*d,t,r,s,by rw [hm,e]; ring,h'⟩

-- The short vector supplies the initial height. An admissible progression
-- gives the next one by an exact division, and the heights cannot fall forever.
set_option maxHeartbeats 1000000 in
lemma reduce_height (low : H1) (high : H2)
    (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ)) :
    let G := fun n : ℤ => ∃ d t r s : ℤ, n = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
    (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1)
    let primitive := fun a b c : ℤ =>
    ∀ d e f : ℤ, 0 < d → 0 < e → 0 < f → d ∣ a → e ∣ b → f ∣ c →
      1 < d*e*f → G (d*e) → G (e*f) → ¬ G (f*d)
    let roots := fun a b c : ℤ =>
    (∃ r : ℤ, a ∣ b+c*r^2) ∧ (∃ r : ℤ, b ∣ c+a*r^2) ∧ (∃ r : ℤ, c ∣ a+b*r^2)
    ∀ a b c : ℤ, 0 < a → a ≤ b → b ≤ c → Squarefree (a*b*c).toNat →
      primitive a b c → ¬ G (a*b) → ¬ G (b*c) → ¬ G (c*a) → ¬ roots a b c →
      ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ a*u+b*v+c*w = a*b*c := by
  intro G primitive roots a b c ha hab hbc hs hp h₁ h₂ h₃ hr
  let hit := fun m : ℤ => ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ a*u+b*v+c*w = a*b*c*m
  let scan := fun j : ℤ => ∃ e z v : ℤ, (e = 1 ∨ e = k) ∧ G v ∧
      let R := c*(a*b*j-e*z^2)-b*v
      a ∣ R ∧ G (R/a)
  have small : hit 2 → scan 1 := low k hk a b c ha hab hbc hs hp h₁ h₂ h₃ hr
  have large : ∀ m : ℤ, 3 ≤ m → 5*m^2 < 24*k → hit m → ∃ j : ℤ, 0 < j ∧ j < m ∧ scan j :=
    high k hk a b c ha hab hbc hs hp h₁ h₂ h₃ hr
  have hpar : 0 < k ∧ k ≤ 10 ∧
      ∃ t : ℤ, 0 < t ∧ 24*k ≤ 5*t^2 ∧ 5*(t-1)^2 < 24*k := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact ⟨by decide,by decide,5,by decide⟩
            | exact ⟨by decide,by decide,6,by decide⟩
            | exact ⟨by decide,by decide,7,by decide⟩
  obtain ⟨hk₀,hk₁,t,ht,ht₁,ht₂⟩ := hpar
  have nextHit (j : ℤ) (hj : scan j) : hit j := by
    obtain ⟨e,z,v,he,hv,hd,hu⟩ := hj
    let R := c*(a*b*j-e*z^2)-b*v
    have hw : G (e*z^2) := by
      rcases he with h|h <;> rw [h]
      · simpa [G] using norm_certificate k hk₀ z 0
      · simpa [G] using norm_certificate k hk₀ 0 z
    refine ⟨R/a,v,e*z^2,hu,hv,hw,?_⟩
    rw [Int.mul_ediv_cancel' (show a ∣ R from hd)]
    dsimp [R]
    ring
  have descend (m : ℤ) (hm : 0 < m) (htm : m < t) (hm' : hit m) : hit 1 := by
    generalize hn : m.toNat = n
    induction n using Nat.strong_induction_on generalizing m with
    | h n ih =>
      by_cases h : m = 1
      · exact h ▸ hm'
      by_cases h' : m = 2
      · exact nextHit 1 (small (h' ▸ hm'))
      have hlt : 5*m^2 < 24*k := by
        have e := pow_le_pow_left₀ hm.le (show m ≤ t-1 by omega) 2
        linarith only [e,ht₂]
      obtain ⟨j,hj,hjm,hscan⟩ := large m (by omega) hlt hm'
      exact ih j.toNat (by omega) j hj (by omega) (nextHit _ hscan) rfl
  have hn : ((a*b*c).toNat : ℤ) = a*b*c := Int.toNat_of_nonneg
    (mul_pos (mul_pos ha (ha.trans_le hab)) (ha.trans_le (hab.trans hbc))).le
  obtain ⟨m,hm,hmt,x,hx⟩ := six_short k a b c t _ hk₀ hk₁ ha (by omega) (by omega) hn hs ht ht₁
  rw [hn] at hx
  obtain ⟨u,v,w,hu,hv,hw,e⟩ := descend m hm hmt
    ⟨_,_,_,norm_certificate k hk₀ (x 0) (x 1),norm_certificate k hk₀ (x 2) (x 3),
      norm_certificate k hk₀ (x 4) (x 5),hx⟩
  exact ⟨u,v,w,hu,hv,hw,by simpa using e⟩

lemma repeat_prime (a b c p : ℤ) (hp : Prime p) (h : p^2 ∣ a*b*c) :
    p^2 ∣ a ∨ p^2 ∣ b ∨ p^2 ∣ c ∨ (p ∣ a ∧ p ∣ b) ∨ (p ∣ b ∧ p ∣ c) ∨ (p ∣ c ∧ p ∣ a) := by
  have sep (x y z : ℤ) (hx : p ∣ x) (hh : p^2 ∣ x*y*z) :
      p^2 ∣ x ∨ p ∣ y ∨ p ∣ z := by
    obtain ⟨X,hX⟩ := hx
    obtain ⟨D,hD⟩ := hh
    have hd : p ∣ X*y*z := by
      refine ⟨D,mul_left_cancel₀ hp.ne_zero ?_⟩
      rw [hX] at hD
      linear_combination hD
    rw [hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with (h'|h')|h'
    · left
      rw [hX,sq]
      exact mul_dvd_mul (dvd_refl p) h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  have hh := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  rw [hp.dvd_mul, hp.dvd_mul] at hh
  rcases hh with (ha|hb)|hc
  · have := sep a b c ha h
    tauto
  · have := sep b c a hb (by rwa [show b*c*a = a*b*c by ring])
    tauto
  · have := sep c a b hc (by rwa [show c*a*b = a*b*c by ring])
    tauto

-- Sort only the equation at the current height, keeping the induction
-- hypothesis available in every order.
lemma order_three (S : ℤ → ℤ → ℤ → Prop)
    (sw : ∀ a b c, S a b c → S b a c) (rot : ∀ a b c, S a b c → S b c a)
    (n : ℤ)
    (ord : ∀ a b c, 0 < a → a ≤ b → b ≤ c → a*b*c = n → S a b c)
    (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : a*b*c = n) : S a b c := by
  have lo (x y z : ℤ) (hx : 0 < x) (hl : x ≤ y) (hl' : x ≤ z) (e : x*y*z = n) :
      S x y z := by
    rcases le_total y z with h|h
    · exact ord x y z hx hl h e
    · exact rot _ _ _ (sw _ _ _ (ord x z y hx hl' h (by rw [← e]; ring)))
  rcases le_total a b with hab|hba
  · rcases le_total a c with hac|hca
    · exact lo a b c ha hab hac he
    · exact rot _ _ _ (lo c a b hc hca (hca.trans hab) (by rw [← he]; ring))
  · rcases le_total b c with hbc|hcb
    · exact sw _ _ _ (lo b a c hb hba hbc (by rw [← he]; ring))
    · exact rot _ _ _ (lo c a b hc (hcb.trans hba) hcb (by rw [← he]; ring))

-- The common-factor transfer is due to @RGerhardt-Pressmind (crediting
-- Jerry1-cell). The ordering follows @moussan. Simultaneous removal
-- requires only the three pair products to be norms.
set_option maxHeartbeats 1300000 in
lemma scalar_descent (G : ℤ → Prop) (sqG : ∀ x : ℤ, G (x^2))
    (mulG : ∀ x y : ℤ, G x → G y → G (x*y)) :
    let S := fun a b c : ℤ => ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ a*u+b*v+c*w = a*b*c
    let primitive := fun a b c : ℤ =>
    ∀ d e f : ℤ, 0 < d → 0 < e → 0 < f → d ∣ a → e ∣ b → f ∣ c →
      1 < d*e*f → G (d*e) → G (e*f) → ¬ G (f*d)
    (∀ a b c, 0 < a → a ≤ b → b ≤ c → Squarefree (a*b*c).toNat →
      primitive a b c → S a b c) →
    ∀ a b c, 0 < a → 0 < b → 0 < c → S a b c := by
  intro S primitive base
  have sw (a b c : ℤ) : S a b c → S b a c := by
    rintro ⟨u,v,w,hu,hv,hw,h⟩
    exact ⟨v,u,w,hv,hu,hw,by linear_combination h⟩
  have rot (a b c : ℤ) : S a b c → S b c a := by
    rintro ⟨u,v,w,hu,hv,hw,h⟩
    exact ⟨v,w,u,hv,hw,hu,by linear_combination h⟩
  have aux (n : ℕ) : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a*b*c = n → S a b c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply order_three S sw rot
      intro a b c ha hab hbc hn
      have hb := ha.trans_le hab
      have hc := hb.trans_le hbc
      have smaller (A B C D : ℤ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
          (hD : 1 < D) (h : A*B*C*D = a*b*c) : S A B C := by
        have hpos : 0 < A*B*C := by positivity
        have hlt : A*B*C < (n : ℤ) := by
          rw [← hn,← h]
          simpa using mul_lt_mul_of_pos_left hD hpos
        exact ih (A*B*C).toNat (by omega) A B C hA hB hC (Int.toNat_of_nonneg hpos.le).symm
      by_contra bad
      have hp : primitive a b c := by
        rintro d e f hd he hf ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ hD h₁ h₂ h₃
        have pa := pos_of_mul_pos_right (show 0 < d*A by rwa [← hA]) hd.le
        have pb := pos_of_mul_pos_right (show 0 < e*B by rwa [← hB]) he.le
        have pc := pos_of_mul_pos_right (show 0 < f*C by rwa [← hC]) hf.le
        obtain ⟨u,v,w,hu,hv,hw,h⟩ := smaller A B C (d*e*f) pa pb pc hD
          (by rw [hA,hB,hC]; ring)
        apply bad
        refine ⟨_,_,_,mulG _ _ h₂ hu,mulG _ _ h₃ hv,mulG _ _ h₁ hw,?_⟩
        rw [hA,hB,hC]
        linear_combination d*e*f*h
      have hs : Squarefree (a*b*c).toNat := by
        rw [hn,Int.toNat_natCast,Nat.squarefree_iff_prime_squarefree]
        intro P hP hsq
        let p := (P : ℤ)
        have pp : Prime p := Nat.prime_iff_prime_int.mp hP
        have pbig : 1 < p := by dsimp [p]; exact_mod_cast hP.one_lt
        have ppos : 0 < p := by omega
        have cp : p^2 ∣ a*b*c := by
          rw [hn,sq]
          simpa only [Nat.cast_mul] using Int.natCast_dvd_natCast.mpr hsq
        have both (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
            (h : x*y*z = a*b*c) (dx : p ∣ x) (dy : p ∣ y) : S x y z := by
          obtain ⟨X,hX⟩ := dx
          obtain ⟨Y,hY⟩ := dy
          have px := pos_of_mul_pos_right (show 0 < p*X by rwa [← hX]) ppos.le
          have py := pos_of_mul_pos_right (show 0 < p*Y by rwa [← hY]) ppos.le
          obtain ⟨u,v,w,hu,hv,hw,ee⟩ := smaller X Y (z*p) p px py (mul_pos hz ppos) pbig
            (by rw [← h,hX,hY]; ring)
          refine ⟨u,v,_,hu,hv,mulG _ _ (sqG p) hw,?_⟩
          rw [hX,hY]
          linear_combination p*ee
        have pg := sqG p
        have og : G 1 := by simpa using sqG 1
        have p2 : 1 < p^2 := by nlinarith
        rcases repeat_prime a b c p pp cp with A|B|C|⟨A,B⟩|⟨B,C⟩|⟨C,A⟩
        · exact hp (p^2) 1 1 (by omega) (by decide) (by decide) A (one_dvd _) (one_dvd _)
            (by simpa using p2) (by simp [pg]) (by simp [og]) (by simp [pg])
        · exact hp 1 (p^2) 1 (by decide) (by omega) (by decide) (one_dvd _) B (one_dvd _)
            (by simpa using p2) (by simp [pg]) (by simp [pg]) (by simp [og])
        · exact hp 1 1 (p^2) (by decide) (by decide) (by omega) (one_dvd _) (one_dvd _) C
            (by simpa using p2) (by simp [og]) (by simp [pg]) (by simp [pg])
        · exact bad (both a b c ha hb hc rfl A B)
        · exact bad (rot _ _ _ (rot _ _ _ (both b c a hb hc ha (by ring) B C)))
        · exact bad (rot _ _ _ (both c a b hc ha hb (by ring) C A))
      exact bad (base a b c ha hab hbc hs hp)
  intro a b c ha hb hc
  exact aux (a*b*c).toNat a b c ha hb hc (Int.toNat_of_nonneg (by positivity)).symm

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_250801_R3.H2 := by
  intro low high k hk a b c ha hb hc _
  have hk₀ : 0 < k := by
    simp only [mem_insert,mem_singleton] at hk
    omega
  let G := fun n : ℤ => ∃ d t r s : ℤ, n = d^2*t ∧ 0 < t ∧ t*s = r^2+k ∧
    (t%8 = 1 ∨ (t+4*k)%8 = 1 ∨ s%8 = 1)
  have normG (x y : ℤ) : G (x^2+k*y^2) := norm_certificate k hk₀ x y
  have sqG (x : ℤ) : G (x^2) := by simpa using normG x 0
  have zero : G 0 := by simpa using sqG 0
  have mulG (u v : ℤ) (hu : G u) (hv : G v) : G (u*v) := by
    obtain ⟨x,y,rfl⟩ := certified_norm k hk u hu
    obtain ⟨z,w,rfl⟩ := certified_norm k hk v hv
    rw [show (x^2+k*y^2)*(z^2+k*w^2) = (x*z-k*y*w)^2+k*(x*w+y*z)^2 by ring]
    exact normG _ _
  have all : ∀ A B C : ℤ, 0 < A → 0 < B → 0 < C →
      ∃ u v w : ℤ, G u ∧ G v ∧ G w ∧ A*u+B*v+C*w = A*B*C := by
    apply scalar_descent G sqG mulG
    intro A B C hA hAB hBC hs hp
    by_cases h₁ : G (A*B)
    · exact ⟨0,0,_,zero,zero,h₁,by ring⟩
    by_cases h₂ : G (B*C)
    · exact ⟨_,0,0,h₂,zero,zero,by ring⟩
    by_cases h₃ : G (C*A)
    · exact ⟨0,_,0,zero,h₃,zero,by ring⟩
    by_cases hr :
        (∃ r : ℤ, A ∣ B+C*r^2) ∧ (∃ r : ℤ, B ∣ C+A*r^2) ∧ (∃ r : ℤ, C ∣ A+B*r^2)
    · have hB := hA.trans_le hAB
      have hC := hB.trans_le hBC
      obtain ⟨x,y,z,e⟩ := three_exact A B C _ hA hB hC (Int.toNat_of_nonneg (by positivity))
        hs hr.1 hr.2.1 hr.2.2
      exact ⟨_,_,_,sqG x,sqG y,sqG z,e⟩
    exact reduce_height low high k hk A B C hA hAB hBC hs hp h₁ h₂ h₃ hr
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := all a b c ha hb hc
  obtain ⟨x,y,ex⟩ := certified_norm k hk u hu
  obtain ⟨z,t,ez⟩ := certified_norm k hk v hv
  obtain ⟨p,q,ep⟩ := certified_norm k hk w hw
  rw [← ex,← ez,← ep] at h
  exact ⟨![x,y,z,t,p,q],h⟩

end OMA.R_mo_250801_R3_H2_R2
