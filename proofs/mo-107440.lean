import OMAStatements.S_mo_107440
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_107440
variable {R A B C : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  {dA : A →ₗ[R] A} {FA : ℤ → Submodule R A} {dB : B →ₗ[R] B} {FB : ℤ → Submodule R B}
  {dC : C →ₗ[R] C} {FC : ℤ → Submodule R C} {i : A →ₗ[R] B} {q : B →ₗ[R] C}

lemma pageDiff (h : IsFiltered dA FA) (r s : ℤ) : ∃! D, IsPageDiff dA FA r s (s + r) D := by
  obtain ⟨hd, -, -⟩ := h
  have h1 : ∀ x ∈ Z dA FA r s, dA x ∈ Z dA FA r (s + r) := fun x hx => ⟨hx.2, by simp [hd]⟩
  have h2 : (Bd dA FA r s).submoduleOf (Z dA FA r s) ≤
      ((Bd dA FA r (s + r)).submoduleOf (Z dA FA r (s + r))).comap (dA.restrict h1) := by
    rintro ⟨x, hx⟩ hb
    obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    exact Submodule.mem_sup_right ⟨u, by rwa [add_sub_cancel_right], by simp [hd]⟩
  exact ⟨Submodule.mapQ _ _ _ h2, fun x hx hy => rfl, fun D hD =>
    Submodule.linearMap_qext _ (LinearMap.ext fun x => hD x x.2 (h1 x x.2))⟩

lemma lift1 (h : IsShortExact dA FA dB FB dC FC i q) {s : ℤ} {c : C} (hc : c ∈ Z dC FC 1 s) :
    ∃ b ∈ Z dB FB 1 s, q b = c := by
  obtain ⟨-, ⟨hdB, hFB, hdFB⟩, -, -, hq, -, -, -, hmap, h1⟩ := h
  obtain ⟨b, hb, hbc⟩ := h1 s c hc
  obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.1 hbc
  obtain ⟨u', hu', rfl⟩ := (hmap _).ge hu.1
  obtain ⟨v', hv', rfl⟩ := (hmap _).ge hv.1
  refine ⟨b - u' - dB v', ⟨sub_mem (sub_mem hb.1 (hFB (by omega) hu'))
    (hFB (by omega : s ≤ s - 1 + 1) (hdFB _ _ hv')), ?_⟩, by simp [hq, sub_sub, huv]⟩
  simpa [hdB] using sub_mem (show dB b ∈ FB (s + 1) from hb.2) (hdFB _ _ hu')

lemma lift (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} (hr : 1 ≤ r) {c : C}
    (hc : c ∈ Z dC FC r s) :
    ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), dB b - i a ∈ Z dB FB 1 (s + r) ∧ q b = c := by
  obtain ⟨b, hb, hbc⟩ := lift1 h (s := s) (c := c) ⟨hc.1, h.2.2.1.2.1 (by omega) hc.2⟩
  obtain ⟨b', hb', hbc'⟩ := lift1 h (s := s + r) (c := dC c) ⟨hc.2, by simp [h.2.2.1.1]⟩
  obtain ⟨-, ⟨-, hFB, -⟩, -, -, hq, -, hex, hst, -, -⟩ := h
  obtain ⟨a, ha⟩ := (hex (dB b - b')).1 (by simp [hq, hbc, hbc'])
  exact ⟨b, hb.1, a, (hst _ _).1 (ha ▸ sub_mem hb.2 (hFB (by omega) hb'.1)), by simpa [ha], hbc⟩

lemma mems (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} {b : B} {a : A}
    (hb : b ∈ FB s) (ha : a ∈ FA (s + 1)) (hab : dB b - i a ∈ Z dB FB 1 (s + r)) :
    q b ∈ Z dC FC r s ∧ a ∈ Z dA FA r (s + 1) := by
  obtain ⟨-, ⟨hdB, hFB, -⟩, -, hi, hq, -, hex, hst, hmap, -⟩ := h
  refine ⟨⟨(hmap _).le ⟨b, hb, rfl⟩,
    (hmap (s + r)).le ⟨_, hab.1, by simp [hq, (hex _).2 ⟨a, rfl⟩]⟩⟩, ha, (hst (s + 1 + r) (dA a)).1 ?_⟩
  rw [hi]
  exact hFB (by omega : s + 1 + r ≤ s + r + 1) (by simpa [hdB] using hab.2)

lemma wd (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} (hr : 2 ≤ r) {b : B} {a : A}
    (hb : b ∈ FB s) (ha : a ∈ FA (s + 1)) (hab : dB b - i a ∈ Z dB FB 1 (s + r))
    (h0 : q b ∈ Bd dC FC r s) : a ∈ Bd dA FA r (s + 1) := by
  obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.1 h0
  obtain ⟨ub, hub, au, hau, hbu, rfl⟩ := lift h (by omega) hu
  obtain ⟨vb, hvb, av, hav, hbv, rfl⟩ := lift h (by omega) hv
  have ha' := (mems h hb ha hab).2.2
  obtain ⟨⟨hdA, hFA, -⟩, ⟨hdB, hFB, -⟩, -, hi, hq, -, hex, hst, -, -⟩ := h
  obtain ⟨e, he⟩ := (hex (b - ub - dB vb)).1 (by simp [hq, ← huv])
  have hx : a - dA e ∈ FA (s + 1 + 1) := by
    rw [← sub_add_cancel (a - dA e) au]
    refine add_mem (hFA (by omega : _ ≤ s + r) ((hst _ _).1 ?_)) hau
    convert sub_mem (hFB (by omega : s + r ≤ _) hbu.1) hab.1 using 1
    simp [hi, he, hdB]; abel
  rw [← sub_add_cancel a (dA e)]
  refine Submodule.add_mem_sup
    ⟨hx, by simpa [hdA] using hFA (by omega : s + 1 + 1 + (r - 1) ≤ s + 1 + r) ha'⟩
    ⟨e, ⟨(hst _ _).1 ?_, ?_⟩, rfl⟩
  · rw [he, ← sub_add_cancel (dB vb) (i av)]
    exact sub_mem (sub_mem (hFB (by omega) hb) (hFB (by omega) hub))
      (add_mem (hFB (by omega) hbv.1) ((hst _ _).2 (hFA (by omega) hav)))
  · show dA e ∈ FA _
    rw [← sub_sub_cancel a (dA e)]
    exact hFA (by omega : _ ≤ s + 1) (sub_mem ha (hFA (by omega) hx))

lemma bdry (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    ∃! δ, IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ := by
  let G : Submodule R (B × A) := ((FB s).prod (FA (s + 1))) ⊓
    (Z dB FB 1 (s + r)).comap (dB ∘ₗ .fst R B A - i ∘ₗ .snd R B A)
  have hm := fun x : G => mems h x.2.1.1 x.2.1.2 x.2.2
  let f : G →ₗ[R] Page dC FC r s :=
    Submodule.mkQ _ ∘ₗ (q ∘ₗ .fst R B A).restrict fun x hx => (hm ⟨x, hx⟩).1
  let g : G →ₗ[R] Page dA FA r (s + 1) :=
    Submodule.mkQ _ ∘ₗ (LinearMap.snd R B A).restrict fun x hx => (hm ⟨x, hx⟩).2
  have hf : Function.Surjective f := fun x => by
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, a, ha, hab, rfl⟩ := lift h (by omega) hc
    exact ⟨⟨(b, a), ⟨hb, ha⟩, hab⟩, rfl⟩
  let k := (LinearMap.ker f).liftQ g (fun x (hx : f x = 0) => (Submodule.Quotient.mk_eq_zero _).2
    (wd h hr x.2.1.1 x.2.1.2 x.2.2 ((Submodule.Quotient.mk_eq_zero _).1 hx :))) ∘ₗ
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hk : ∀ x, k (f x) = g x := fun x => by simp [k]; rfl
  refine ⟨k, fun b hb a ha hab => ⟨_, _, hk ⟨(b, a), ⟨hb, ha⟩, hab⟩⟩, fun k' hk' =>
    (LinearMap.cancel_right hf).1 (LinearMap.ext fun x => ?_)⟩
  exact (hk' _ x.2.1.1 _ x.2.1.2 x.2.2).2.2.trans (hk x).symm

lemma anti (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ)
    {δ δ' D D'} (h1 : IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ)
    (h2 : IsBoundary dA FA dB FB dC FC i q r (s + r) (s + r + 1) δ')
    (h3 : IsPageDiff dA FA r (s + 1) (s + r + 1) D) (h4 : IsPageDiff dC FC r s (s + r) D')
    (x) : D (δ x) = -δ' (D' x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb, a, ha, hab, rfl⟩ := lift h (by omega) hc
  obtain ⟨_, ha2, e3⟩ := h1 b hb a ha hab
  obtain ⟨-, ⟨hdB, -, -⟩, -, hi, hq, -, hex, hst, -, -⟩ := h
  have e2 : q (dB b - i a) = dC (q b) := by simp [hq, (hex _).2 ⟨a, rfl⟩]
  have e4 : dB (dB b - i a) = i (-dA a) := by simp [hdB, hi]
  obtain ⟨hc3, ha3, e5⟩ := h2 _ hab.1 _ ((hst _ _).1 (by rw [← e4]; exact hab.2)) (by rw [e4, sub_self]; exact zero_mem _)
  erw [h4 (q b) hc (e2 ▸ hc3), e3, h3 a ha2 (neg_mem_iff.1 ha3)]
  simp only [← e2]
  erw [e5]
  exact (neg_neg _).symm

lemma conn (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (s : ℤ)
    (δ) (h1 : IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ) (c : C) (hc : c ∈ FC s)
    (h0 : dC c = 0) :
    ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), q b = c ∧ dB b = i a ∧ dA a = 0 ∧
      ∃ (hc : c ∈ Z dC FC r s) (ha : a ∈ Z dA FA r (s + 1)),
        δ (cls dC FC r s c hc) = cls dA FA r (s + 1) a ha := by
  obtain ⟨b, hb, rfl⟩ := lift1 h (s := s) (c := c) ⟨hc, by simp [h0]⟩
  obtain ⟨-, ⟨hdB, -, -⟩, -, hi, hq, hinj, hex, hst, -, -⟩ := h
  obtain ⟨a, ha⟩ := (hex (dB b)).1 (by rw [hq, h0])
  have ha1 : a ∈ FA (s + 1) := by rw [← hst, ha]; exact hb.2
  exact ⟨b, hb.1, a, ha1, rfl, ha.symm, hinj (by simp [hi, ha, hdB]), h1 b hb.1 a ha1 (by simp [ha])⟩

lemma five (P V : Type) [Ring P] [AddCommGroup V] [Module P V] (D : P →+ P) (dV : V →+ V)
      (δ : V →+ P) (Δ α β : P) (v₁ α' : V) (ε : ℤ)
      (c1 : ∀ x, Commute Δ x) (c2 : ∀ x, Commute β x)
      (l1 : ∀ x, D (Δ * x) = D Δ * x + Δ * D x) (l2 : ∀ x, D (β * x) = D β * x + β * D x)
      (m1 : ∀ v, δ (Δ • v) = Δ * δ v) (m2 : ∀ v, δ (β • v) = β * δ v)
      (g1 : δ v₁ = α) (g2 : δ α' = β) (g3 : D Δ = ε • (α * β ^ 2)) (g4 : D β = 0)
      (hd : ∀ v, D (δ v) = -δ (dV v))
      (k : ℕ) (T : AddSubgroup V) (hT : Set.InjOn δ T) (h1 : dV (Δ ^ (k + 1) • β • α') ∈ T)
      (h2 : Δ ^ k • β ^ 4 • v₁ ∈ T) :
        dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) ∧
        ((3 : ℤ) • (Δ ^ k • β ^ 4 • v₁) = 0 → 3 ∣ k + 1 →
          dV (Δ ^ (k + 1) • β • α') = 0) := by
  have p : ∀ x : P, (∀ v, δ (x • v) = x * δ v) → ∀ (n : ℕ) v, δ (x ^ n • v) = x ^ n * δ v := by
    intro x m n
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', mul_smul, mul_assoc, m, ih]
  have q1 : ∀ n : ℕ, D (Δ ^ (n + 1) * (β * β)) = (n + 1) • (Δ ^ n * (D Δ * (β * β))) := by
    intro n
    induction n with
    | zero => simp [l1, l2, g4]
    | succ n ih =>
      rw [pow_succ' Δ (n + 1), mul_assoc, l1, ih, ((c1 (D Δ)).pow_left _).symm.left_comm,
        mul_smul_comm, ← mul_assoc Δ, ← pow_succ', ← succ_nsmul']
  have e : D Δ * (β * β) = ε • (β ^ 4 * α) := by
    rw [g3, ((c2 α).pow_left 4).eq, smul_mul_assoc, mul_assoc, ← sq, ← pow_add]
  have main := hT h1 (T.neg_mem (T.zsmul_mem h2 (ε * (k + 1)))) (by
    rw [map_neg, map_zsmul, p _ m1, p _ m2, g1, ← neg_eq_iff_eq_neg, ← hd, p _ m1, m2, g2, q1, e,
      mul_smul_comm, ← natCast_zsmul, smul_smul, mul_comm]
    norm_cast)
  refine ⟨main, fun h3 ⟨m, hm⟩ => ?_⟩
  rw [main, show (k : ℤ) + 1 = m * 3 by omega, ← mul_assoc, mul_smul, h3, smul_zero, neg_zero]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_107440.main := by
  refine ⟨fun R A B C _ _ _ _ _ _ _ dA FA dB FB dC FC i q h r hr => ?_, five⟩
  refine ⟨pageDiff h.1 r, pageDiff h.2.2.1 r, bdry h hr, ?_, conn h⟩
  rintro s t u v rfl rfl rfl δ δ' D D' h1 h2 h3 h4
  have key := anti h hr s h1 h2 h3 h4
  refine ⟨key, fun hinj x y z hy hz => hinj ?_⟩
  rw [map_neg, ← hz, ← hy, key, neg_neg]
