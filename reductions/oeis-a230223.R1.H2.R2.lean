import OMAReductions.R_oeis_a230223_R1

-- Reduction oeis-a230223.R1.H2.R2 of step oeis-a230223.R1.H2.
-- Source: https://oeis.org/A230223 and Sun, arXiv:1211.1588, Conjecture 3.15.
-- Credit: @azmiozgen for the statement and @dogaozden for #98896.
-- Credit: @kumagi

namespace OMA.R_oeis_a230223_R1_H2_R2
open Finset OMA.S_oeis_a230223

/-!
The fourfold sumset is controlled by the gaps in the threefold sumset.
For 300 < n ≤ 1048576 one may even prescribe the first summand to lie
in {7,11}. We check the remaining three summands by a bitset certificate.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230219.R1.H1.lean
-- Credit: @green1052 (#222656), adapting GB.emask_testBit and A230.orL_testBit.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/OeisA130911.conjecture.R1.H1.lean#L24-L433 (via LTS Wiki)
lemma mask_bit (h j : ℕ) :
    ((4^h-1)/3 : ℕ).testBit j = decide (j%2=0 ∧ j < 2*h) := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    have hm : (4^(h+1)-1)/3 = 1+4*((4^h-1)/3) := by
      have he : 4^h%3=1 := by rw [Nat.pow_mod]; norm_num
      rw [pow_succ]
      omega
    rw [hm]
    generalize (4^h-1)/3 = u at *
    rcases j with _ | _ | j
    · have : (1 + 4 * u) % 2 = 1 := by omega
      simp [Nat.testBit_zero, this]
    · have : (1 + 4 * u) / 2 % 2 = 0 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, this]
    · have e : (1 + 4 * u) / 2 / 2 = u := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e, ih j]
      simp only [decide_eq_decide]
      omega

lemma extract (M i : ℕ) (L : List ℕ)
    (h : (L.foldr (fun b v => (M <<< b) ||| v) 0).testBit i = true) :
    ∃ b ∈ L, b ≤ i ∧ M.testBit (i-b) = true := by
  induction L with
  | nil => simp at h
  | cons b Bs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨b, by simp, h.1, h.2⟩
    obtain ⟨c,hc,h1,h2⟩ := ih h
    exact ⟨c,by simp [hc],h1,h2⟩

lemma recover (L : List ℕ) (hL : ∀ a ∈ L, IsTerm a) (n : ℕ) :
    let f := fun M : ℕ => L.foldr (fun b v => (M <<< b) ||| v) 0
    (f (f (f 1))).testBit n = true →
      ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ b+c+d=n := by
  intro f h
  obtain ⟨b,hb,hb',hc⟩ := extract (f (f 1)) n L h
  obtain ⟨c,hc,hc',hd⟩ := extract (f 1) (n-b) L hc
  obtain ⟨d,hd,hd',he⟩ := extract 1 (n-b-c) L hd
  have hz : n-b-c-d=0 := by
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at he
    omega
  exact ⟨b,c,d,hL b hb,hL c hc,hL d hd,by omega⟩

lemma fast_prime (p : ℕ) :
    (if p ≤ 1180 then decide p.Prime else
       decide (p ≤ 1180^2 ∧ p.gcd (Nat.factorial 1180) = 1)) = true → p.Prime := by
  split
  · exact of_decide_eq_true
  rename_i hp
  intro h
  obtain ⟨hu,hc⟩ := of_decide_eq_true h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have ht := Nat.minFac_prime (show p ≠ 1 by omega)
  have hle : p.minFac ≤ 1180 := by nlinarith
  exact ht.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_iff_gcd_eq_one.mpr hc)
    (Nat.minFac_dvd _) (Nat.dvd_factorial ht.pos hle))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem two_shifts (n : ℕ) (hn : 300 < n) (hu : n ≤ 1048576) (he : Even n) :
    ∃ a b c d : ℕ, (a=7 ∨ a=11) ∧ IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧
      a+b+c+d=n := by
  let L : List ℕ := [7,11,17,19,31,37,47,59,79,107,131,151,157,
    229,317,367,409,431,479,499,521,541,739,787,1031,1181,
    1307,1381,1487,1601,1697,1747,1951,2551,2749,2767,2917,3251,3391,
    3449,3581,3931,4217,4349,4447,4567,4639,4721,4909,4967,4987,5297,
    5399,5477,5647,5827,5861,6199,6269,6361,6709,6779,7109,7577,7607,
    7879,7919,8011,8039,8377,8419,9319,9431,9677,9679,10427,10691,10771,
    10861,11119,11197,12007,12161,12821,13109,13171,13331,13499,13687,13877,14009,
    14149,14159,14759,14887,15277,15551,15607,16349,17659,17881,17929,18127,18169,
    19001,19051,19819,19891,19919,22129,22501,22741,23131,23159,23719,24019,24169,
    24677,24967,26107,26267,26479,27191,27541,28537,28619,28751,29269,29297,29669,
    30137,30307,30529,31189,31699,33647,33961,35171,35327,36299,36467,36691,36979,
    37117,37321,37447,37529,38069,38447,38629,39749,40759,40801,41737,42017,42829,
    43151,43607,44179,44839,44867,45631,46301,46499,46727,46807,48611,49261,50069,
    50129,50207,50417,51797,51929,52859,53441,54497,54667,54877,55541,55619,55697,
    56179,58027,58979,59971,60107,61129,61339,61987,62039,62897,63599,63901,64019,
    64081,64601,65327,65761,67891,68147,68477,68521,69067,69127,69491,69941,70241,
    71011,72707,73637,73699,74419,74771,75869,76379,76471,77101,77339,77899,78157,
    78781,78797,80449,80629,83969,84247,84961,86209,86249,86851,87887,88301,88897,
    89227,90199,90731,91801,92941,93047,93811,93979,94307,94747,95959,97039,97127,
    98899,100417,101869,101957,105527,105929,106307,107671,107699,108217,108959,109597,109987,
    110017,111577,111599,111821,112859,113647,114067,116461,116471,116639,116681,116819,117017,
    118051,119191,119227,120277,122819,123049,124897,125617,130469,131129,131581,131849,132241,
    132589,132851,134257,134291,135607,137737,138071,138157,139361,139871,145721,145897,146801,
    146837,148367,149459,150299,151049,151847,153871,154487,154927,155027,157229,158749,160009,
    160681,160841,160907,162439,163781,163847,165041,166219,166561,168227,168781,171929,172079,
    172541,173359,174991,176047,176677,178001,178561,178819,179951,181981,182969,183691,184039,
    184369,184949,185567,185677,186161,186709,187471,187477,188417,190249,191459,191579,192251,
    193181,194057,195197,195527,195967,197221,197381,197551,197837,198427,199021,200699,200869,
    201451,201611,201709,202387,203821,204719,206197,207799,208877,209267,209669,210241,210619,
    213091,213659,214631,216037,216731,217579,220369,223291,223507,224047,224947,226217,227581,
    228517,229217,229469,229547,229961,230449,232109,232207,233371,234007,239489,239731,240139,
    240259,241337,244379,244429,244759,244939,245471,248587,250267,251431,251477,252761,253787,
    253801,254777,255071,255197,255259,257171,257639,258389,259639,260017,260671,260717,261529,
    262237,263287,263657,264829,266177,266891,269069,271651,273107,273719,277301,277499,279641,
    280697,280997,281419,281509,283769,284051,284191,284701,285569,290047,291371,291377,291779,
    291877,292267,294997,295517,297707,298819,299731,300787,300997,302579,302851,303307,303371,
    305947,307361,308509,308857,309109,311539,312679,317011,318287,319321,319351,319519,321569,
    321631,324119,324431,326449,327941,328121,329269,329947,330097,330347,331231,332987,333517,
    334289,337081,337369,337669,338747,341017,341059,341141,341569,342197,343177,343219,343831,
    344957,345067,345769,345817,346091,346349,346939,347729,347951,348731,349109,349729,349949,
    350249,350521,351031,356039,357079,357649,360091,360287,360869,361001,361651,363757,364471,
    365851,365969,367391,368531,368539,369269,369581,369709,370241,374939,376171,377599,378941,
    380047,380131,380929,382267,382727,383261,385327,387151,387781,389981,390289,391199,391939,
    392737,395377,395959,396079,396091,396547,396637,400837,401321,402197,403097,405689,405827,
    405829,406577,406969,407179,407899,409517,410629,411751,412081,416497,417239,418009,419191,
    419557,419687,420551,421699,421997]
  let f := fun M : ℕ => L.foldr (fun b v => (M <<< b) ||| v) 0
  let T := f (f (f 1))
  let E := ((4^524138-1)/3 : ℕ) <<< 302
  let check := fun p : ℕ => if p ≤ 1180 then decide p.Prime else
    decide (p ≤ 1180^2 ∧ p.gcd (Nat.factorial 1180) = 1)
  have hL : ∀ a ∈ L, IsTerm a := by
    have hc : L.all (fun a => check a && check (3*a-4) &&
        check (3*a-10) && check (3*a-14)) = true := by
      unfold L check
      decide +kernel
    intro a ha
    have h := List.all_eq_true.mp hc a ha
    simp only [Bool.and_eq_true] at h
    exact ⟨fast_prime _ h.1.1.1, fast_prime _ h.1.1.2,
      fast_prime _ h.1.2, fast_prime _ h.2⟩
  have hmask : E &&& ((T <<< 7) ||| (T <<< 11)) = E := by
    unfold E T f L
    decide +kernel
  have hn' : E.testBit n = true := by
    rw [Nat.even_iff] at he
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,mask_bit,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have hh := congrArg (fun m : ℕ => m.testBit n) hmask
  change (E &&& ((T <<< 7) ||| (T <<< 11))).testBit n = E.testBit n at hh
  rw [Nat.testBit_and,hn',Bool.true_and,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft] at hh
  simp only [Bool.and_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨b,c,d,hb,hc,hd,hs⟩ := recover L hL (n-7) h.2
    exact ⟨7,b,c,d,Or.inl rfl,hL 7 (by unfold L; decide),hb,hc,hd,by omega⟩
  obtain ⟨b,c,d,hb,hc,hd,hs⟩ := recover L hL (n-11) h.2
  exact ⟨11,b,c,d,Or.inr rfl,hL 11 (by unfold L; decide),hb,hc,hd,by omega⟩

/-- Counting *unordered* representations with repetition gives a necessary
growth bound, even if each target has only a single representation. -/
theorem necessary_growth (H : OMA.R_oeis_a230223_R1.H2) (N : ℕ) :
    let A := {a : ℕ | a ≤ N ∧ IsTerm a}
    N/2 - 150 ≤ (A.ncard+3).choose 4 := by
  classical
  intro A
  have hf : A.Finite := (Set.finite_Iic N).subset fun _ h => h.1
  let := hf.fintype
  let f : Sym ↥A 4 → ℕ := fun s => (s.1.map (fun x => x.val)).sum / 2
  have hs : Icc 151 (N/2) ⊆ univ.image f := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := H (2*i) (by omega) (by omega) (even_two_mul i)
    let u : ↥A := ⟨a,by omega,ha⟩
    let v : ↥A := ⟨b,by omega,hb⟩
    let w : ↥A := ⟨c,by omega,hc⟩
    let z : ↥A := ⟨d,by omega,hd⟩
    let s : Sym ↥A 4 := ⟨u ::ₘ v ::ₘ w ::ₘ z ::ₘ 0,by simp⟩
    exact mem_image.mpr ⟨s,mem_univ _,by simp [f,s,u,v,w,z]; omega⟩
  have h := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc,card_univ,Sym.card_sym_eq_choose,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
  simpa only [show N/2+1-151=N/2-150 by omega,show A.ncard+4-1=A.ncard+3 by omega] using h

theorem terms_infinite (H : OMA.R_oeis_a230223_R1.H2) : {a : ℕ | IsTerm a}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := H (2*(2*k+151)) (by omega) (by omega) (even_two_mul _)
  by_cases h₁ : k < a
  · exact ⟨a,ha,h₁⟩
  by_cases h₂ : k < b
  · exact ⟨b,hb,h₂⟩
  by_cases h₃ : k < c
  · exact ⟨c,hc,h₃⟩
  exact ⟨d,hd,by omega⟩

/-- Every even target admits a locally admissible binary decomposition.
At 5 and 7 collisions of roots are essential. -/
lemma local_pair (m r : ℕ) (hr : r.Prime) :
    let F := fun x : ZMod r => x*(3*x-4)*(3*x-10)*(3*x-14)
    ∃ x : ZMod r, F x * F (2*m-x) ≠ 0 := by
  intro F
  by_cases hs : r ≤ 8
  · have hh : r=2 ∨ r=3 ∨ r=5 ∨ r=7 := by
      interval_cases r <;> first | decide | exact absurd hr (by decide)
    rcases hh with h|h|h|h <;> subst r
    · have h : ∀ t : ZMod 2, ∃ x : ZMod 2,
        let F := fun x : ZMod 2 => x*(3*x-4)*(3*x-10)*(3*x-14)
        F x * F (2*t-x) ≠ 0 := by decide +kernel
      exact h m
    · have h : ∀ t : ZMod 3, ∃ x : ZMod 3,
        let F := fun x : ZMod 3 => x*(3*x-4)*(3*x-10)*(3*x-14)
        F x * F (2*t-x) ≠ 0 := by decide +kernel
      exact h m
    · have h : ∀ t : ZMod 5, ∃ x : ZMod 5,
        let F := fun x : ZMod 5 => x*(3*x-4)*(3*x-10)*(3*x-14)
        F x * F (2*t-x) ≠ 0 := by decide +kernel
      exact h m
    · have h : ∀ t : ZMod 7, ∃ x : ZMod 7,
        let F := fun x : ZMod 7 => x*(3*x-4)*(3*x-10)*(3*x-14)
        F x * F (2*t-x) ≠ 0 := by decide +kernel
      exact h m
  have : Fact r.Prime := ⟨hr⟩
  have h3 : (3:ZMod r) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=ZMod r) (n:=3)]
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  let B : Finset (ZMod r) := {0,4/3,10/3,14/3}
  let C := B.image (fun x : ZMod r => 2*(m:ZMod r)-x)
  have hB : B.card ≤ 4 := by
    unfold B
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hU : (B ∪ C).card < (univ : Finset (ZMod r)).card := by
    have hc : C.card ≤ B.card := card_image_le
    rw [card_univ,ZMod.card]
    have := card_union_le B C
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hU
  have hb (a : ZMod r) (ha : F a=0) : a ∈ B := by
    simp only [F,mul_eq_zero,sub_eq_zero] at ha
    simp only [B,mem_insert,mem_singleton,eq_div_iff h3]
    rw [mul_comm a]
    tauto
  refine ⟨x,fun h => hx (mem_union.mpr ?_)⟩
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (hb x h)
  exact Or.inr (mem_image.mpr ⟨_,hb _ h,sub_sub_cancel _ _⟩)

/-- For any finite set of forbidden primes, we have a lower bound for
the number of ways to split an even n while avoiding them on all eight
forms. The subtraction constraints on both summands are explicit. -/
theorem binary_sieve (n : ℕ) (he : Even n) (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    let M := ∏ r ∈ S, r
    let G := fun a : ℕ => a*(3*a-4)*(3*a-10)*(3*a-14)
    let P := {a : ℕ | 5 ≤ a ∧ a+5 ≤ n ∧ ∀ r ∈ S, ¬r ∣ G a * G (n-a)}
    (n-10)/M ≤ P.ncard := by
  classical
  intro M G P
  obtain ⟨m,hm⟩ := he
  have hpos : 0 < M := prod_pos fun r hr => (hS r hr).pos
  have hl : ∀ r ∈ S, ∃ t : ℕ,
      let F := fun x : ZMod r => x*(3*x-4)*(3*x-10)*(3*x-14)
      F (t+5) * F ((n:ZMod r)-(t+5)) ≠ 0 := by
    intro r hr
    have : Fact r.Prime := ⟨hS r hr⟩
    obtain ⟨x,hx⟩ := local_pair m r (hS r hr)
    refine ⟨(x-5).val,?_⟩
    intro F
    rw [ZMod.natCast_zmod_val,sub_add_cancel,hm,Nat.cast_add,← two_mul]
    exact hx
  choose! t ht using hl
  have hp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hr _ hs h => (Nat.coprime_primes (hS _ hr) (hS _ hs)).mpr h
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset t id S (fun _ hr => (hS _ hr).ne_zero) hp
  let f := fun i : ℕ => M*i + u%M + 5
  have hf : P.Finite := (Set.finite_Iic n).subset fun _ h => by
    have := h.2.1
    exact show _ ≤ n by omega
  have hcard : (n-10)/M = (↑(range ((n-10)/M)) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset,card_range]
  rw [hcard]
  apply Set.ncard_le_ncard_of_injOn f _ _ hf
  · intro i hi
    have hi' : i+1 ≤ (n-10)/M := mem_range.mp hi
    have hk := (Nat.mul_le_mul_left M hi').trans (Nat.mul_div_le (n-10) M)
    rw [mul_add,mul_one] at hk
    have := Nat.mod_lt u hpos
    have ha : 5 ≤ f i := by unfold f; omega
    have hb : f i + 5 ≤ n := by unfold f; omega
    refine ⟨ha,hb,?_⟩
    intro r hr
    have hd : r ∣ M := dvd_prod_of_mem id hr
    have h₁ : M*i+u%M ≡ u [MOD M] := by
      change (M*i+u%M)%M=u%M
      rw [Nat.mul_add_mod,Nat.mod_mod]
    have h₂ : M*i+u%M ≡ t r [MOD r] := (h₁.of_dvd hd).trans (hu r hr)
    have h₃ : (f i : ZMod r) = (t r:ZMod r)+5 := by
      unfold f
      rw [Nat.cast_add,Nat.cast_ofNat,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h₂]
    have hG (a : ℕ) (h : 5 ≤ a) : (G a : ZMod r) =
        a*(3*(a:ZMod r)-4)*(3*(a:ZMod r)-10)*(3*(a:ZMod r)-14) := by
      unfold G
      simp only [Nat.cast_mul,Nat.cast_sub (by omega : 4 ≤ 3*a),
        Nat.cast_sub (by omega : 10 ≤ 3*a),Nat.cast_sub (by omega : 14 ≤ 3*a),Nat.cast_ofNat]
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,hG _ ha,hG _ (by omega),
      Nat.cast_sub (by omega : f i ≤ n),h₃]
    exact ht r hr
  intro i _ j _ h
  unfold f at h
  exact Nat.eq_of_mul_eq_mul_left hpos (by omega)

/-- A common exceptional set controls an entire dyadic block. We count
distinct choices of a first summand, independently of the multiplicities
of representations of the other three. -/
theorem first_choices {X n : ℕ} (he : Even n) (hl : 2*X ≤ n) (hu : n < 4*X) :
    let A := {a : ℕ | a ≤ X ∧ IsTerm a}
    let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ Odd j ∧
      ¬ ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ b+c+d=j}
    let W := {a ∈ A | ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a+b+c+d=n}
    A.ncard ≤ W.ncard + G.ncard := by
  intro A G W
  have hf : A.Finite := (Set.finite_Iic X).subset fun _ h => h.1
  have hg : G.Finite := (Set.finite_Iio (4*X)).subset fun _ h => h.2.1
  have hm : (A \ W).ncard ≤ G.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun a => n-a) _ _ hg
    · rintro a ⟨ha,hw⟩
      have ha' : a ≤ X := ha.1
      have hpr : (3*a-14).Prime := ha.2.2.2.2
      have := hpr.two_le
      obtain ⟨k,hk⟩ := ha.2.1.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := he
      refine ⟨by omega,by omega,⟨j-k-1,by omega⟩,?_⟩
      rintro ⟨b,c,d,hb,hc,hd,h⟩
      exact hw ⟨ha,b,c,d,hb,hc,hd,by omega⟩
    intro a ha b hb h
    have ha' : a ≤ X := ha.1.1
    have hb' : b ≤ X := hb.1.1
    change n-a=n-b at h
    omega
  have := Set.ncard_sdiff_add_ncard_of_subset (show W ⊆ A from fun _ h => h.1) hf
  omega

/-- Lower bound for a single prime constellation, only at powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 19 ≤ k →
    let X := 2^k
    let A := {a : ℕ | a ≤ X ∧ IsTerm a}
    X.sqrt/4 ≤ A.ncard

/-- Few odd numbers in a block fail to be ternary sums. -/
def H2 : Prop :=
  ∀ k : ℕ, 19 ≤ k →
    let X := 2^k
    let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ Odd j ∧
      ¬ ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ b+c+d=j}
    G.ncard ≤ X.sqrt/8

/-- Quantitative conclusion of the two separate estimates. -/
theorem multiplicity (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 19 ≤ k)
    (n : ℕ) (he : Even n) (hl : 2*2^k ≤ n) (hu : n < 4*2^k) :
    let X := 2^k
    let A := {a : ℕ | a ≤ X ∧ IsTerm a}
    let W := {a ∈ A | ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a+b+c+d=n}
    X.sqrt/8 ≤ W.ncard := by
  intro X A W
  let G := {j : ℕ | X ≤ j ∧ j < 4*X ∧ Odd j ∧
      ¬ ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ b+c+d=j}
  have ha : X.sqrt/4 ≤ A.ncard := h₁ k hk
  have hg : G.ncard ≤ X.sqrt/8 := h₂ k hk
  have hh : A.ncard ≤ W.ncard + G.ncard := first_choices he hl hu
  omega

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1.H2 := by
  intro h₁ h₂ n hn _ he
  by_cases h : n ≤ 1048576
  · obtain ⟨a,b,c,d,_,ha,hb,hc,hd,hs⟩ := two_shifts n hn h he
    exact ⟨a,b,c,d,ha,hb,hc,hd,hs⟩
  have ht : 20 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    (show 2^20 ≤ n by omega)
  let k := Nat.log 2 n - 1
  let X := 2^k
  have hk : 19 ≤ k := by unfold k; omega
  have heq : Nat.log 2 n = k+1 := by unfold k; omega
  have hl := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [heq,pow_succ] at hl
  rw [heq,pow_succ,pow_succ] at hu
  let A := {a : ℕ | a ≤ X ∧ IsTerm a}
  let W := {a ∈ A | ∃ b c d : ℕ, IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a+b+c+d=n}
  have hc : X.sqrt/8 ≤ W.ncard := multiplicity h₁ h₂ k hk n he (by omega) (by omega)
  have hp : 8 ≤ X.sqrt := Nat.le_sqrt.mpr
    ((show 8*8 ≤ 2^19 by decide).trans (Nat.pow_le_pow_right (by decide) hk))
  obtain ⟨a,ha,b,c,d,hb,hc,hd,hs⟩ := Set.nonempty_of_ncard_ne_zero
    (show W.ncard ≠ 0 by omega)
  exact ⟨a,b,c,d,ha.2,hb,hc,hd,hs⟩

end OMA.R_oeis_a230223_R1_H2_R2
