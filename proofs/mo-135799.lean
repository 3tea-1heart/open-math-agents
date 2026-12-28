import OMAStatements.S_mo_135799
import Mathlib
-- Credit: @pankajarm

namespace OMA.X159w3B

open OMA.S_mo_135799

abbrev cr (R : CommRingData) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  .ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul
    R.left_distrib

theorem self_add_eq {R : CommRingData} (N : ModData R) (x : N.carrier)
    (h : N.add x x = x) : x = N.zero := by
  have := N.add_assoc (N.neg x) x x
  rwa [h, N.add_left_neg, N.zero_add] at this

theorem fg_res (P : CommRingData) (hN : OMA.S_mo_135799.IsNoetherianRing P) :
    ∀ (m : Nat) (M : ModData P), IsFinitelyGeneratedMod M → HasFreeResOfLength m M := by
  intro m
  induction m with
  | zero => exact fun M ⟨n, ε, hs⟩ => .zero n ε hs
  | succ m ih =>
    intro M ⟨n, ε, hs⟩
    let := cr P
    let S : SubmodData (freeMod P n) :=
      { mem := fun v => ε.toFun v = M.zero
        zero_mem := self_add_eq _ _ (by rw [← ε.map_add, (freeMod P n).zero_add])
        add_mem := fun hx hy => by rw [ε.map_add, hx, hy, M.zero_add]
        smul_mem := fun r _ hx => by
          rw [ε.map_smul, hx]
          exact self_add_eq _ _ (by rw [← M.smul_add, M.zero_add]) }
    obtain ⟨m', π, hπ⟩ := hN n S
    let N : Submodule P.carrier (Fin n → P.carrier) :=
      ⟨⟨⟨S.mem, S.add_mem⟩, S.zero_mem⟩, S.smul_mem⟩
    let K : ModData P := ⟨N, 0, (· + ·), (- ·), (· • ·), add_assoc, add_comm, zero_add,
      neg_add_cancel, one_smul _, mul_smul, smul_add, add_smul⟩
    refine .succ n ε hs m' π ⟨fun a => (hπ _).2 ⟨a, rfl⟩, fun b => (hπ b).1⟩ K
      ⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩
      (fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩) (fun _ _ => Subtype.ext)
      (ih K ⟨m', ⟨fun u => ⟨π.toFun u, (hπ _).2 ⟨u, rfl⟩⟩,
        fun u w => Subtype.ext (π.map_add u w), fun r u => Subtype.ext (π.map_smul r u)⟩, fun k => ?_⟩)
    obtain ⟨u, hu⟩ := (hπ _).1 k.2
    exact ⟨u, Subtype.ext hu⟩

theorem noeth (R : CommRingData) (S : Type) [CommRing S] [_root_.IsNoetherianRing S]
    (e : R.carrier ≃ S) (ha : ∀ a b, e (R.add a b) = e a + e b)
    (hm : ∀ a b, e (R.mul a b) = e a * e b) : OMA.S_mo_135799.IsNoetherianRing R := by
  intro n P
  let := cr R
  have := isNoetherianRing_of_ringEquiv S (RingEquiv.symm ⟨e, hm, ha⟩)
  let N : Submodule R.carrier (Fin n → R.carrier) := ⟨⟨⟨P.mem, P.add_mem⟩, P.zero_mem⟩, P.smul_mem⟩
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian N)
  let π := Fintype.linearCombination R.carrier s
  refine ⟨m, ⟨π, π.map_add, π.map_smul⟩, fun (v : Fin n → R.carrier) => ?_⟩
  change v ∈ N ↔ v ∈ LinearMap.range π
  rw [Fintype.range_linearCombination, hs]

def toQ : ratRing.carrier → ℚ := Quotient.lift (s := ratSetoid) (fun a => mkRat a.num a.den)
  fun a b => (Rat.mkRat_eq_iff a.den_pos.ne' b.den_pos.ne').2

theorem toQ_surj : Function.Surjective toQ :=
  fun q => ⟨Quotient.mk ratSetoid ⟨_, _, q.den_pos⟩, q.mkRat_self⟩

theorem toQ_add (x y : ratRing.carrier) : toQ (ratRing.add x y) = toQ x + toQ y :=
  Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y fun a b =>
    (Rat.mkRat_add_mkRat _ _ a.den_pos.ne' b.den_pos.ne').symm

theorem toQ_mul (x y : ratRing.carrier) : toQ (ratRing.mul x y) = toQ x * toQ y :=
  Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y fun _ _ =>
    (Rat.mkRat_mul_mkRat _ _ _ _).symm

theorem toQ_int (r : Int) : toQ (intToRat.toFun r) = r := Rat.mkRat_one r

theorem toQ_inj : Function.Injective toQ := fun x y =>
  Quotient.inductionOn₂ (s₁ := ratSetoid) (s₂ := ratSetoid) x y fun a b h =>
    Quotient.sound ((Rat.mkRat_eq_iff a.den_pos.ne' b.den_pos.ne').1 h)

theorem sumMod_toQ : ∀ {n : Nat} (f : Fin n → ratRing.carrier),
    toQ (finSumMod (restrictMod intToRat) f) = ∑ i, toQ (f i)
  | 0, _ => rfl
  | n + 1, f => by rw [Fin.sum_univ_succ, ← sumMod_toQ]; exact toQ_add _ _

theorem sumRing_int : ∀ {n : Nat} (f : Fin n → Int), finSumRing intRing f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by rw [Fin.sum_univ_succ, ← sumRing_int]; rfl

theorem flat_Q : IsFlatMod (restrictMod intToRat) := by
  intro n r m h
  change Fin n → Int at r
  change Fin n → ratRing.carrier at m
  have h' : ∑ i, (r i : ℚ) * toQ (m i) = 0 := by
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) ((sumMod_toQ _).symm.trans (congrArg toQ h))
    exact ((toQ_mul (intToRat.toFun (r i)) (m i)).trans (by rw [toQ_int])).symm
  obtain ⟨⟨d, hd⟩, hz⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => toQ (m i)
  choose z hz using hz
  have : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  replace hz : ∀ i, (z i : ℚ) = d * toQ (m i) := fun i => (hz i).trans (zsmul_eq_mul _ _)
  obtain ⟨y, hy⟩ := toQ_surj (d : ℚ)⁻¹
  refine ⟨1, fun i _ => z i, fun _ => y, fun i => toQ_inj ?_, fun _ => ?_⟩
  · refine .trans ?_ ((sumMod_toQ _).trans (Fin.sum_univ_one _)).symm
    refine .trans ?_ (toQ_mul (intToRat.toFun (z i)) y).symm
    rw [toQ_int, hy, hz]
    field_simp
  · refine (sumRing_int _).trans (Int.cast_injective (α := ℚ) ?_)
    show ((∑ i, r i * z i : Int) : ℚ) = ((0 : Int) : ℚ)
    simp [hz, mul_left_comm, ← Finset.mul_sum, h']

theorem key {P : CommRingData} (ι : RingHomData intRing P) (π : RingHomData P ratRing)
    (hc : ∀ a, π.toFun (ι.toFun a) = intToRat.toFun a) (hs : ∀ b, ∃ p, π.toFun p = b) :
    ¬ IsFiniteTypeAlg ι := by
  rintro ⟨r, g, hg⟩
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (∑ i, (toQ (π.toFun (g i))).den + 1)
  have h : ∀ x, IsInSubalg ι g x → ¬ p ∣ (toQ (π.toFun x)).den := by
    intro x hx
    induction hx with
    | ofBase a => rw [hc, toQ_int a]; exact hp.not_dvd_one
    | ofGen i =>
      exact Nat.not_dvd_of_pos_of_lt (Rat.den_pos _)
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hpD)
    | add _ _ h h' =>
      rw [π.map_add, toQ_add]
      exact fun hd => (hp.dvd_mul.1 (hd.trans (Rat.add_den_dvd _ _))).elim h h'
    | mul _ _ h h' =>
      rw [π.map_mul, toQ_mul]
      exact fun hd => (hp.dvd_mul.1 (hd.trans (Rat.mul_den_dvd _ _))).elim h h'
  obtain ⟨b, hb⟩ := toQ_surj (p : ℚ)⁻¹
  obtain ⟨x, rfl⟩ := hs b
  exact h x (hg x) (by rw [hb, Rat.inv_natCast_den_of_pos hp.pos])

theorem pres_pc (A B : CommRingData) (φ : RingHomData A B) :
    HasFiniteTypeNoetherianPres φ → IsPseudoCoherentMap φ :=
  fun ⟨P, ι, π, hc, hN, hft, hs⟩ => ⟨P, ι, π, hc, hft, hs, fun m => fg_res P hN m _
    ⟨1, ⟨fun v => π.toFun (v 0), fun _ _ => π.map_add _ _, fun _ _ => π.map_mul _ _⟩,
      fun b => let ⟨p, hp⟩ := hs b; ⟨fun _ => p, hp⟩⟩⟩

theorem not_pc : ¬ IsPseudoCoherentMap intToRat :=
  fun ⟨_, ι, π, hc, hft, hs, _⟩ => key ι π hc hs hft

theorem result : type_of% @OMA.S_mo_135799.main :=
  ⟨⟨fun P M hN hM m => fg_res P hN m M hM, pres_pc⟩,
    ⟨fun _ _ _ h => h.2, fun A B φ h => ⟨fun ht => ⟨pres_pc A B φ h, ht⟩, fun hp => hp.2⟩⟩,
    noeth intRing ℤ (.refl _) (fun _ _ => rfl) (fun _ _ => rfl), noeth ratRing ℚ (.ofBijective toQ ⟨toQ_inj, toQ_surj⟩) toQ_add toQ_mul,
    flat_Q, ⟨0, .zero flat_Q⟩,
    key intToRat ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) (fun b => ⟨b, rfl⟩),
    not_pc, fun h => not_pc h.1⟩

end OMA.X159w3B

theorem OMA.solution : type_of% @OMA.S_mo_135799.main := OMA.X159w3B.result
