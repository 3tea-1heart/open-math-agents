import OMAReductions.R_oeis_a209312_R1_H2_R2_H2_R1

-- Reduction oeis-a209312.R1.H2.R2.H2.R1.H2.R1 of step oeis-a209312.R1.H2.R2.H2.R1.H2
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Parent split by @walterreade.
-- Credit: @kumagi, #384975 for the one-sided CRT method and factor test.
-- Adapted also from @kumagi #385000 on https://oeis.org/A261653.
-- Credit: @science-prince #349793 for earlier practical-number lemmas.

/-!
For A209312 the common difference is itself required to be practical.
We show that the assigned tail, despite both exclusions, is equivalent
to the entire even-center problem with an even practical difference and
practical endpoints. The descent and finite check are unconditional.

For each of the two surviving residue classes, transport gives an
injection from shifts to centers and uniform gives a lower bound on the
number of centers satisfying the step in every long multiplicative interval.
Pointwise coverage is left open, in the form of two divisor tests.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1
open OMA.S_oeis_a209312 Finset
open OMA.R_oeis_a209312_R1_H2_R2 (practical_one practical_mul)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- A large least prime of the right factor forces a gap in divisor sums. -/
theorem least_bound {M a b : ℕ} (h : Practical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans hsum)
  have hsub : s ⊆ a.divisors := by
    intro d dd
    have h₀ := (Nat.mem_divisors.mp (hs dd)).1
    have hpos := h.1
    rw [he] at h₀ hpos
    have hdk : d ≤ k := by rw [← eq]; exact single_le_sum (fun x _ => Nat.zero_le x) dd
    have hco : d.Coprime b := by
      by_contra hh
      obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have := Nat.minFac_le_of_dvd hp.two_le hpb
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₀ hpos) hpd
      omega
    exact Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right h₀,
      (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  unfold k at eq
  omega

/-- Only the indicated small divisors need to be tested. Sufficiency
follows by transferring a least prime factor at each induction step. -/
theorem practical_iff (M : ℕ) (hm : 0 < M) (r : ℕ) (hr : Practical r) (hd : r ∣ M) :
    Practical M ↔ (∀ a b : ℕ, r ∣ a → M = a*b → a^2 < M → (b.Prime ∨ a^3 < M) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · intro h a b _ hab hs _
    apply least_bound h hab
    by_contra! hle
    have : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have : a*b ≤ a := by nlinarith
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  · intro h
    obtain ⟨q,hq⟩ := hd
    suffices aux : ∀ b a : ℕ, M=a*b → Practical a → r ∣ a → Practical M by
      exact aux q r hq hr dvd_rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab ha hda
      have hpos := ha.1
      have hb := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
      by_cases he : b=1
      · simpa [hab,he] using ha
      have hp := Nat.minFac_prime he
      have hle : b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
        by_contra! hh
        have h₁ := sigma_lower ha.1
        have h₂ := Nat.le_of_dvd hb (Nat.minFac_dvd b)
        have hs : a^2 < M := by nlinarith
        apply hh.not_ge
        apply h a b hda hab hs
        by_cases hprime : b.Prime
        · exact Or.inl hprime
        · have h₃ := Nat.minFac_sq_le_self hb hprime
          have h₄ : a^2 < b := by nlinarith
          right
          nlinarith [Nat.mul_lt_mul_of_pos_left h₄ hpos]
      obtain ⟨c,hc⟩ := Nat.minFac_dvd b
      have hcpos : 0 < c := by
        by_contra! hh
        rw [show c=0 by omega,mul_zero] at hc
        omega
      have hlt : c < b := by nlinarith [hp.two_le]
      exact ih c hlt (a*b.minFac) (by rw [mul_assoc,← hc,← hab])
        (practical_mul ha hp.pos hle) (hda.trans (dvd_mul_right _ _))

lemma practical_even {M : ℕ} (h : Practical M) (hm : 1 < M) : 2 ∣ M := by
  have ht := least_bound h (show M=1*M by simp) hm
  simp at ht
  have := (Nat.minFac_prime (by omega : M≠1)).two_le
  have hd := Nat.minFac_dvd M
  rwa [show M.minFac=2 by omega] at hd

lemma practical_six {M : ℕ} (h : Practical M) (hm : 2 < M) (he : M%4=2) :
    3 ∣ M := by
  obtain ⟨b,hb⟩ := practical_even h (by omega)
  have ht := least_bound h hb (by omega)
  have hx : (∑ d ∈ (2:ℕ).divisors,d)=3 := by decide +kernel
  have := (Nat.minFac_prime (by omega : b≠1)).two_le
  have hd := Nat.minFac_dvd b
  have hu : b.minFac ≤ 4 := by omega
  have heq : b.minFac=3 := by interval_cases b.minFac <;> omega
  rw [heq] at hd
  omega


lemma prac_two : Practical 2 := by
  simpa using practical_mul practical_one (u:=2) (by decide) (by decide +kernel)

lemma prac_four : Practical 4 :=
  practical_mul (m:=2) (u:=2) prac_two (by decide) (by decide +kernel)

lemma prac_six : Practical 6 :=
  practical_mul (m:=2) (u:=3) prac_two (by decide) (by decide +kernel)

/-- Multiplying each old divisor by the new multiplier gives a useful
lower bound even in the absence of coprimality. -/
lemma sigma_scale {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    (∑ d ∈ m.divisors, d)*t ≤ ∑ d ∈ (m*t).divisors,d := by
  have hi : Set.InjOn (fun x : ℕ => x*t) ↑m.divisors :=
    fun _ _ _ _ h => Nat.mul_right_cancel ht h
  have hs : m.divisors.image (· * t) ⊆ (m*t).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 t,
      by positivity⟩
  have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  rw [sum_image hi] at h
  rwa [sum_mul]

/-- A certificate consists of a base, then three successive small
multipliers. The last is inferred by exact division. -/
lemma certify (m L N w : ℕ) (hm : Practical m) (hL : L ≤ ∑ d ∈ m.divisors,d)
    (hc : (fun m L N w : ℕ =>
    let f := w%16
    let g := w/16
    let S := if m=4 ∧ f=7 then 56 else L*f
    let h := N/(m*f*g)
    0 < f ∧ f ≤ L+1 ∧ 0 < g ∧ g ≤ S+1 ∧ 0 < h ∧ h ≤ S*g+1 ∧ N=m*f*g*h) m L N w) : Practical N := by
  let f := w%16
  let g := w/16
  let S := if m=4 ∧ f=7 then 56 else L*f
  let h := N/(m*f*g)
  obtain ⟨hf,hf',hg,hg',hh,hh',he⟩ := hc
  have p₁ := practical_mul hm (show 0 < f from hf) (by omega)
  have hS : S ≤ ∑ d ∈ (m*f).divisors,d := by
    unfold S
    split
    · next heq => rw [heq.1,heq.2]; decide +kernel
    · exact (Nat.mul_le_mul_right f hL).trans (sigma_scale hm.1 hf)
  have p₂ := practical_mul p₁ (show 0 < g from hg) (Nat.le_trans hg' (Nat.add_le_add_right hS _))
  have ht := (Nat.mul_le_mul_right g hS).trans (sigma_scale p₁.1 hg)
  rw [he]
  exact practical_mul p₂ hh (Nat.le_trans hh' (Nat.add_le_add_right ht _))


lemma core_residue {n : ℕ} (hn : n%4=2) (ht : ¬3 ∣ n) : n%12=2 ∨ n%12=10 := by
  have he : n%12%4=2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)]
  have ht' : n%12%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
    exact fun h => ht (Nat.dvd_of_mod_eq_zero h)
  have := Nat.mod_lt n (by decide : 0 < 12)
  interval_cases n%12 <;> omega

set_option maxHeartbeats 3500000 in
/-- Enumerate the 666 primitive centers in increasing order, 18 per row.
The low nine bits encode (p-6)/12, followed by three multiplier pairs
in base 4096, one for each of p, n-p, n+p. -/
lemma small_core (n : ℕ) (hl : 6 < n) (hu : n ≤ 4000) (hn : n%4=2) (ht : ¬3 ∣ n) :
    (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)) := by
  let table : List (List ℕ) := [
    [146064548352, 146064548352, 146064548352, 146064548352, 283503501824, 283503501825, 283503501825, 283503501826, 283503501826, 283503501827, 695853916674, 558381408772, 695853916673, 695820362244, 695853916672, 695853916675, 283637719552, 695853916674],
    [970731823622, 695853916673, 558515626498, 695921025536, 970731823620, 558381425162, 970731823619, 558515626497, 695853916676, 695954579970, 970798932481, 558515626499, 695921025538, 695921025541, 558582735360, 558515626501, 695921025536, 695921025539],
    [558582735362, 695954579970, 558515626497, 695921025537, 695954579970, 970832486916, 558515626499, 558515626496, 695921025541, 970731840016, 558515626501, 970798932481, 695921025539, 695921025542, 695954579970, 558582735360, 695921025537, 695921025540],
    [970798932482, 558582735362, 558515626496, 695921025538, 970798932480, 558582735364, 558515626498, 695921025536, 558582735361, 970832486912, 558515626500, 558515626497, 558582735363, 695954579970, 695921041933, 558515626499, 695921025538, 970899595779],
    [696021688838, 970798932482, 695921025536, 970832486913, 970798932485, 970798932480, 970731856416, 695921025537, 695954579970, 1108338549249, 1108271440387, 1108271440384, 695921025541, 696021688835, 970832486912, 695954579970, 1108338549248, 1108338549253],
    [695954579970, 1108271440388, 696055243265, 696055243268, 970899595779, 970933150213, 696021688836, 695954579970, 970832486913, 970832486915, 695954579970, 696055243264, 696055243270, 970933150209, 970798948883, 1108338565645, 970832503321, 695954579970],
    [696021688835, 696021688833, 695954579970, 1108338549250, 1108338582028, 970899595779, 1108271456787, 970832503312, 1108271456778, 1108271456775, 1108271440385, 1108338549254, 704544514562, 1529178251795, 970832486915, 970832486917, 1529245377056, 970933150212],
    [1108271440389, 970899595779, 730280780331, 1108338565657, 704544530951, 1108271489560, 970933150213, 970933150208, 970834584068, 704611639836, 970899595779, 970832519692, 970832503312, 704611639824, 970933150209, 970899595779, 1108271456781, 704611623428],
    [704611623424, 970933166614, 970933182988, 1529245344262, 1108338549250, 1108338565639, 970899595779, 970832503315, 730414998047, 970832503321, 704611623429, 970899595779, 1108338549254, 970834584066, 970834584070, 197738390059, 970933166611, 971035910656],
    [970933150212, 1108338549248, 970899595779, 1108271456799, 1108271456793, 704611623426, 970834584065, 970899595779, 970933150208, 1108338549252, 970834600461, 730414981636, 1804056191547, 971035927047, 730414998035, 730316415490, 970899595779, 730381427201],
    [1529245344260, 730414981632, 970933166614, 970899595779, 970933166599, 970933150210, 1108338565639, 704552903170, 1108338565654, 1108279828995, 730316448268, 704611623424, 970899595779, 1108338549249, 971035910658, 1108338565648, 1529178251816, 970899595779],
    [704611639821, 1108338565678, 1108338549248, 1108338549253, 704611623425, 1804064547338, 1005292904985, 970834584070, 970899595779, 970933150213, 730414981635, 1005292905006, 730316415490, 970899595779, 704611623430, 197839053328, 730381427200, 970933150209],
    [1108279828992, 1108338565645, 1804123267621, 197740487181, 704552903170, 1804123251201, 970933150210, 1108338549250, 1108279828996, 970899595779, 970834584064, 704552919574, 979430810118, 730280829516, 1108338549249, 1108338549254, 1108338565648, 1529245360647],
    [979489530371, 198008906245, 704611623428, 197839036932, 1108338549253, 197805482499, 1005194338823, 1108338565657, 979430826509, 730381443603, 1005292888581, 197839036928, 1529245360677, 1529056600576, 1005261431299, 704422879745, 1005194322434, 730280813171],
    [1005292888577, 1108149805571, 1108338565645, 730414998029, 704611721812, 730381459980, 730414998044, 704422879750, 1108346937858, 1108149821959, 979497918979, 1005462774291, 730381443609, 1116928500261, 1529253732869, 730316431879, 1108346937862, 1116928516675],
    [704620028423, 730414981637, 1116869779996, 1804123283995, 1005292970556, 1005395665421, 1108346954250, 730316415490, 1116928500249, 730414981633, 704620044812, 1005292904970, 730414998032, 1555048751675, 979430826530, 979430810113, 1116861440597, 1108279828994],
    [1529253749264, 1005292888582, 730415014412, 1529056616982, 704611639854, 1022472790560, 1804123316839, 1005261431299, 704611639842, 1005292888578, 1804123267633, 1529245360680, 730316431879, 1022472774172, 1116861456989, 1022575551003, 730584850949, 1116936872449],
    [730414981636, 704620012034, 730381492839, 979497918979, 730316415490, 1116928500270, 1804123284010, 730414998050, 1005292905000, 1804131639814, 730414998065, 704620028423, 1529186624001, 1804056191596, 704552903170, 730517791312, 1116869763587, 979497935370],
    [1116936888866, 1022472774160, 704611639857, 704620044812, 730383540779, 730381492812, 704552919559, 1529186673176, 1005261447711, 1022474887692, 1529186673211, 704611689018, 1022472774187, 1022441316874, 1005292904988, 1555048718879, 704552935948, 1529253749267],
    [1116928516665, 1022642643463, 1005462774297, 1022374191622, 1005292937752, 1022575518213, 979430826512, 1022474854916, 704552935953, 1022441300483, 1391806456396, 1116936888857, 1116869779987, 1022374191617, 1529245377116, 730316448268, 1022642659872, 1116869812774],
    [1005194355217, 730417095178, 1005295002128, 730415030843, 1116928582254, 704624206339, 979422487215, 730316431879, 979430875724, 1529257927173, 1005194355212, 730414998071, 1022575534617, 730415063656, 1005261447690, 1116869780014, 1555151479345, 730316415490],
    [1116928549479, 979502129674, 1005194338823, 730517742080, 730415030850, 1022472823381, 1022374208019, 704624222733, 1529245409913, 704552903170, 1005261431299, 1116739822151, 1005194322434, 979430810116, 1005292970567, 1116869763589, 1005294985728, 730417095211],
    [1804131639808, 1554950136322, 1555151512102, 1022472790605, 704620012034, 1555017245184, 979497918979, 1117071090176, 730417078789, 730584900134, 730584850948, 704754229762, 1022474871303, 1116869779981, 730316415490, 730381525614, 730383524353, 1529387950597],
    [1022374191620, 979632136710, 1022441300483, 704754246151, 1555050816028, 1804131705402, 704552903170, 1005261447690, 1804131656205, 1116928516710, 704624206336, 979430892103, 979430810117, 1005194338823, 1572398473795, 979632153101, 979502113283, 730517758489],
    [979430875706, 1005395649028, 704624206341, 1005261431299, 1804135834118, 1005194322434, 1529257943559, 1005294985729, 704552935948, 730415063722, 1555017261584, 730417095187, 704624222730, 1116941083179, 1529253749273, 704620012034, 1005295002155, 979497918979],
    [1554950169100, 1117071139352, 1391806472830, 979430875733, 979430826515, 1116936872454, 1116941083152, 704620028423, 979502146065, 1804064580134, 1554950152711, 730417160764, 1555218571782, 979497935370, 1555151462917, 730517791340, 1555050799620, 730316431879],
    [730517791305, 730383524358, 1554950136322, 979632153122, 979502162456, 1022374208040, 1022474887752, 730417078787, 730383540755, 730316415490, 1529186640415, 1022474871333, 730316448273, 1829895168552, 1117071090179, 979430810112, 979632136708, 1529186673253],
    [1529387950597, 1391747670530, 1804265857542, 1022575551008, 1391949013511, 1116869763588, 1829926675065, 1830029386274, 1572130021922, 1804265873966, 1005295002131, 979430826503, 730383589946, 1529253749276, 1005194355217, 1529387967025, 730417078790, 1022374208025],
    [730383524357, 1022441349656, 730517742084, 1116869796364, 730584850947, 1804064547341, 730484187650, 1555017261623, 1529253798458, 979632153143, 1005261447690, 1005295051367, 1116936938114, 1829828059670, 979430810113, 1022441333265, 1005362110983, 1804265906747],
    [1116928549551, 1829895168531, 1555017310805, 730417095196, 979632153113, 1022474871309, 1005261431299, 1555050816046, 1391747686919, 730415047343, 1022374208043, 1022441316874, 730517758504, 1116936888878, 1804064612924, 1829895184908, 1529253732865, 979430826524],
    [1391814779394, 1804131656241, 979497918979, 1022474854917, 1116936872452, 1022642627076, 1116869812851, 1022441300483, 1529257959998, 1830096478726, 730389832199, 1829895152133, 1572331332101, 1555017261602, 1572297777668, 1529257927168, 1572197114371, 730417111564],
    [1572230668802, 1830029369857, 1116936905228, 979502113283, 1022541980188, 1117138199040, 730528227840, 979699245569, 1116869779993, 1392016105986, 979632153134, 730517742086, 979636331011, 1022472791739, 1529186640412, 730417078788, 1117075284485, 730383524355],
    [1555050848827, 730484187650, 335185797813, 1572297794091, 730484220433, 979430826545, 730383540752, 730383540785, 979636347402, 1804064530945, 1022474871312, 1392016138764, 1005462774315, 979430810115, 730322739724, 1529186624004, 1022380499469, 730394026515],
    [1117071139387, 1555017261581, 1529392161296, 1391747686919, 1022441316874, 1529257943574, 730417095175, 1804332982803, 979430826539, 979430826506, 1529253749282, 1116941165179, 730584932968, 730322739724, 1555017261611, 1555017245190, 730383524354, 1555151462917],
    [1022441300483, 1829928788584, 1391953207833, 1572230685209, 1116869763584, 1555117908482, 1022474854912, 730517758495, 1391747670530, 1116869779987, 1391818973697, 979632136704, 1529257927170, 1117071090177, 979502113283, 730524033538, 730517758507, 1005462774318],
    [1005295002134, 1804265857540, 1116941148776, 1529387950597, 1116941083143, 1116869829196, 1804064547338, 979632153095, 1117075300901, 1572297794061, 979502129674, 1804064580225, 1829895168558, 1117138215464, 1829928755757, 1572197130762, 1529257943565, 730484220433],
    [1116869779984, 979699261995, 1005362127372, 979430908500, 2371067388474, 1572398440966, 1005261447690, 1572331332101, 1555050816019, 730322739724, 979430892103, 1572197114371, 1555117941265, 730584867338, 1005294985734, 1572230668801, 1804135850518, 1529257943607]]
  let test := fun m L N w : ℕ =>
    let f := w%16
    let g := w/16
    let S := if m=4 ∧ f=7 then 56 else L*f
    let h := N/(m*f*g)
    0 < f ∧ f ≤ L+1 ∧ 0 < g ∧ g ≤ S+1 ∧ 0 < h ∧ h ≤ S*g+1 ∧ N=m*f*g*h
  have htab : ∀ i : Fin 37, ∀ j : Fin 18,
      let k := 18*i.val+j.val
      let m := 6*k+10-2*(k%2)
      let c := (table.getD i.val []).getD j.val 0
      let p := 12*(c%512)+6
      p < m ∧ test 6 12 p ((c/512)%4096) ∧
        test 4 7 (m-p) ((c/512/4096)%4096) ∧ test 4 7 (m+p) (c/512/4096/4096) := by
    unfold table test
    decide +kernel
  let k := (n-8)/6
  have hk : k<666 := by unfold k; omega
  have eq : 6*k+10-2*(k%2)=n := by
    rcases core_residue hn ht with h|h
    · have : k=2*(n/12)-1 := by unfold k; omega
      omega
    · have : k=2*(n/12) := by unfold k; omega
      omega
  have hc := htab ⟨k/18,by omega⟩ ⟨k%18,by omega⟩
  dsimp only at hc
  rw [show 18*(k/18)+k%18=k by omega,eq] at hc
  obtain ⟨hp,hp₁,hp₂,hp₃⟩ := hc
  exact ⟨_,certify 6 12 _ _ prac_six (by decide +kernel) hp₁, by rw [Nat.even_iff];omega, hp,
     certify 4 7 _ _ prac_four (by decide +kernel) hp₂,certify 4 7 _ _ prac_four (by decide +kernel) hp₃⟩


lemma no_three {a : ℕ} (hp : a.Prime) (h : 3 < a) : ¬3 ∣ a := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

lemma exclusions {n : ℕ} (hl : 6 < n) (hn : n%4=2) (ht : ¬3 ∣ n) :
    (¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors,d ∧ n=m*t)) ∧
    ¬ ((n-1).Prime ∧ (n+1).Prime) := by
  constructor
  · rintro ⟨m,t,hm,ht₁,ht₂,rfl⟩
    exact ht (practical_six (practical_mul hm (by omega) (by omega)) (by omega) hn)
  · rintro ⟨hp,hq⟩
    rcases core_residue hn ht with h|h
    · exact no_three hq (by omega) ⟨4*(n/12)+1,by omega⟩
    · exact no_three hp (by omega) ⟨4*(n/12)+3,by omega⟩

lemma scale_small {m t : ℕ} (hm : Practical m) (he : Even m)
    (hl : 2 ≤ t) (hu : t ≤ 3) : Practical (t*m) := by
  rw [mul_comm]
  have := sigma_lower hm.1
  have := hm.1
  rw [Nat.even_iff] at he
  exact practical_mul hm (by omega) (by omega)

lemma lift_even {n t : ℕ} (he : Even n) (hl : 2 ≤ t) (hu : t ≤ 3)
    (h : (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p))) : (∃ p : ℕ, Practical p ∧ Even p ∧ p < (t*n) ∧ Practical ((t*n)-p) ∧ Practical ((t*n)+p)) := by
  obtain ⟨p,hp,ep,hlt,ha,hb⟩ := h
  refine ⟨t*p,scale_small hp ep hl hu,ep.mul_left t,
    Nat.mul_lt_mul_of_pos_left hlt (by omega),?_,?_⟩
  · rw [← Nat.mul_sub]
    rw [Nat.even_iff] at he ep
    exact scale_small ha (Nat.even_iff.mpr (by omega)) hl hu
  · rw [← Nat.mul_add]
    exact scale_small hb (he.add ep) hl hu

/-- Descent by 2 and 3, with finite certificates at the bottom.
The two exclusions and the lower cutoff can all be dropped simultaneously. -/
theorem descent (h : (∀ n : ℕ, 4000 < n → n%4=2 → ¬3 ∣ n → (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)))) :
    ∀ n : ℕ, 4 ≤ n → Even n → (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hl he
    have he' := Nat.even_iff.mp he
    by_cases hs : n ≤ 6
    · have : n=4 ∨ n=6 := by omega
      rcases this with rfl|rfl
      · exact ⟨2,prac_two,by decide,by decide,prac_two,prac_six⟩
      · exact ⟨2,prac_two,by decide,by decide,prac_four,
          scale_small (t:=2) prac_four (by decide) (by decide) (by decide)⟩
    by_cases hd : 4 ∣ n
    · have e : Even (n/2) := Nat.even_iff.mpr (by omega)
      have hw := lift_even e (t:=2) le_rfl (by decide) (ih (n/2) (by omega) (by omega) e)
      rwa [show 2*(n/2)=n by omega] at hw
    by_cases ht : 3 ∣ n
    · have e : Even (n/3) := Nat.even_iff.mpr (by omega)
      have hw := lift_even e (t:=3) (by decide) le_rfl (ih (n/3) (by omega) (by omega) e)
      rwa [show 3*(n/3)=n by omega] at hw
    by_cases hu : n ≤ 4000
    · exact small_core n (by omega) hu (by omega) ht
    exact h n (by omega) (by omega) ht

theorem all_even_iff : OMA.R_oeis_a209312_R1_H2_R2_H2_R1.H2 ↔
    ∀ n : ℕ, 4 ≤ n → Even n → (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)) := by
  constructor
  · intro step
    apply descent
    intro n hl hn ht
    have he := exclusions (by omega : 6 < n) hn ht
    exact step n hl (Nat.even_iff.mpr (by omega)) he.1 he.2
  · exact fun h n hl he _ _ => h n (by omega) he


/-- Outside the endpoints, the offset is 6 mod 12 and the two
translated numbers are multiples of 4. All three tests start at
these mandatory practical divisors. -/
theorem interior (n : ℕ) (hl : 6 < n) (hn : n%4=2) (ht : ¬3 ∣ n)
    (hb : ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2)))) :
    (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)) ↔
    ∃ k : ℕ, 12*k+8 < n ∧
      (∀ a b : ℕ, 6 ∣ a → (12*k+6) = a*b → a^2 < (12*k+6) → (b.Prime ∨ a^3 < (12*k+6)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n-(12*k+6)) = a*b → a^2 < (n-(12*k+6)) → (b.Prime ∨ a^3 < (n-(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n+(12*k+6)) = a*b → a^2 < (n+(12*k+6)) → (b.Prime ∨ a^3 < (n+(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · rintro ⟨p,hp,he,hlt,ha,hc⟩
    rw [Nat.even_iff] at he
    have := hp.1
    have h₁ : 2 < p := by
      by_contra! hh
      rw [show p=2 by omega] at ha hc
      exact hb ⟨ha,Or.inl hc⟩
    have h₂ : 2 < n-p := by
      by_contra! hh
      rw [show p=n-2 by omega] at hp
      rw [show n+p=2*n-2 by omega] at hc
      exact hb ⟨hp,Or.inr hc⟩
    have h₃ : p%4=2 := by
      by_contra hh
      have := practical_six ha h₂ (by omega)
      have := practical_six hc (by omega) (by omega)
      omega
    have h₄ := practical_six hp h₁ h₃
    have eq : p=12*(p/12)+6 := by
      have hdiv : 6 ∣ p := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero he) h₄
      omega
    refine ⟨p/12,by omega,?_⟩
    rw [← eq]
    exact ⟨(practical_iff p (by omega) 6 prac_six (by omega)).mp hp,
      (practical_iff _ (by omega : 0 < n-p) 4 prac_four (by omega)).mp ha,
      (practical_iff _ (by omega : 0 < n+p) 4 prac_four (by omega)).mp hc⟩
  · rintro ⟨k,hk,hp,ha,hc⟩
    refine ⟨12*k+6,?_,Nat.even_iff.mpr (by omega),by omega,?_,?_⟩
    · exact (practical_iff (12*k+6) (by omega) 6 prac_six (by omega)).mpr hp
    · exact (practical_iff (n-(12*k+6)) (by omega) 4 prac_four (by omega)).mpr ha
    · exact (practical_iff (n+(12*k+6)) (by omega) 4 prac_four (by omega)).mpr hc


/- A uniform supply of distinct centers in each of the two classes.
These results do not depend on H1 or H2. -/

lemma powers {m q : ℕ} (hm : Practical m) (hq : 0 < q) (hu : q ≤ m+1) (j : ℕ) :
    Practical (m*q^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have hm' := hm.1
    have h₀ : 0 < q^j := by positivity
    have := Nat.le_mul_of_pos_right m h₀
    have := sigma_lower ih.1
    exact practical_mul ih hq (by omega)

lemma dyadic (i : ℕ) : Practical (4*2^i) ∧
    (∑ d ∈ (4*2^i).divisors,d)+1=8*2^i := by
  refine ⟨powers prac_four (by decide) (by decide) i,?_⟩
  rw [show 4*2^i=2^(i+2) by ring,Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.geomSum_eq (by decide : 2 ≤ 2)]
  simp only [Nat.reduceSub,Nat.div_one,pow_succ]
  have : 0 < (2:ℕ)^i := by positivity
  omega

lemma short_multiple {m n : ℕ} (hm : Practical m) (hd : m ∣ n)
    (hp : 0 < n) (hs : n ≤ m*((∑ d ∈ m.divisors,d)+1)) : Practical n := by
  obtain ⟨q,rfl⟩ := hd
  exact practical_mul hm (Nat.pos_of_mul_pos_left hp)
    (Nat.le_of_mul_le_mul_left hs hm.1)

lemma crt_center {A B X d : ℕ} (hA : 0 < A) (hB : 0 < B) (hX : X=2*A*B)
    (hc : Nat.Coprime (2*A) B) (hd : d < X) :
    ∃ n : ℕ, X ≤ n ∧ n < 2*X ∧ n ≡ d [MOD 2*A] ∧ B ∣ n+d := by
  let r := Nat.chineseRemainder hc d (X-d)
  have ht : r.val < X := by
    apply lt_of_lt_of_eq _ hX.symm
    exact Nat.chineseRemainder_lt_mul hc d (X-d) (by positivity) hB.ne'
  have h₁ : 2*A ∣ X := ⟨B,hX⟩
  have h₂ : B ∣ X := by rw [hX]; exact dvd_mul_left _ _
  refine ⟨X+r.val,by omega,by omega,?_,?_⟩
  · have hh := (Nat.modEq_zero_iff_dvd.mpr h₁).add r.property.1
    rwa [zero_add] at hh
  · have hh := r.property.2.add_right d
    rw [Nat.sub_add_cancel hd.le] at hh
    rw [add_assoc]
    exact dvd_add h₂ (Nat.modEq_zero_iff_dvd.mp
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr h₂)))

lemma unique_shift {A B X n d e : ℕ} (hX : X=2*A*B) (hc : Nat.Coprime (2*A) B)
    (hd : d<X) (he : e<X) (had : n ≡ d [MOD 2*A]) (hbd : B ∣ n+d)
    (hae : n ≡ e [MOD 2*A]) (hbe : B ∣ n+e) : d=e := by
  have ha := had.symm.trans hae
  have hb : d ≡ e [MOD B] := Nat.ModEq.add_left_cancel' n
    ((Nat.modEq_zero_iff_dvd.mpr hbd).trans (Nat.modEq_zero_iff_dvd.mpr hbe).symm)
  rcases le_total d e with h|h
  · have hdiv := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp ha)
      ((Nat.modEq_iff_dvd' h).mp hb)
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < e-d) hdiv
    omega
  · have hdiv := hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp ha.symm)
      ((Nat.modEq_iff_dvd' h).mp hb.symm)
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < d-e) hdiv
    omega


/-- We use three consecutive CRT blocks so the center can be
prescribed modulo 3 independently of the shift. -/
lemma select_block {A B X p : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hX : X=2*(2*A)*B) (hc : Nat.Coprime (2*(2*A)) B)
    (ht : Nat.Coprime X 3) (hp : p < X) (r : ℕ) :
    ∃ n : ℕ, X ≤ n ∧ n < 4*X ∧ n ≡ p [MOD 2*(2*A)] ∧ B ∣ n+p ∧ n%3=r%3 := by
  obtain ⟨a,_,_,ha,hb⟩ := crt_center (by positivity) hB hX hc hp
  let z := Nat.chineseRemainder ht a (r+3-X%3)
  have hz : z.val < X*3 := Nat.chineseRemainder_lt_mul ht a _ (by omega) (by decide)
  have hx : X+z.val ≡ a [MOD X] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl X)).add z.property.1
  refine ⟨X+z.val,by omega,by omega,?_,?_,?_⟩
  · exact (hx.of_dvd ⟨B,hX⟩).trans ha
  · have hd : B ∣ X := by rw [hX]; exact dvd_mul_left _ _
    exact Nat.modEq_zero_iff_dvd.mp (((hx.of_dvd hd).add_right p).trans
      (Nat.modEq_zero_iff_dvd.mpr hb))
  · have h₃ : z.val%3=(r+3-X%3)%3 := z.property.2
    rw [Nat.add_mod,h₃]
    omega

lemma assigned {A B X i j n p : ℕ} (ha : A=2^i) (hb : B=5^j)
    (h₁ : A ≤ B) (h₂ : B < 2*A) (hX : X=2*(2*A)*B)
    (hp : p < X) (he : p%4=2) (hl : X ≤ n) (hu : n < 4*X)
    (hd : n ≡ p [MOD 2*(2*A)]) (ht : B ∣ n+p) :
    n%4=2 ∧ Practical (n-p) ∧ Practical (n+p) := by
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have h₄ : 4 ∣ 2*(2*A) := ⟨A,by ring⟩
  have hn : n%4=p%4 := hd.of_dvd h₄
  refine ⟨by omega,?_,?_⟩
  · have hd' := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mp hd.symm
    rw [show 2*(2*A)=4*A by ring] at hd'
    have h := dyadic i
    rw [← ha] at h
    apply short_multiple h.1 hd' (by omega)
    rw [h.2]
    have := Nat.sub_le n p
    nlinarith [Nat.mul_lt_mul_of_pos_left h₂ hA]
  · have hc : Nat.Coprime 4 B := by
      rw [hb]
      exact (show Nat.Coprime 4 5 by decide).pow_right _
    have hp' := powers prac_four (q:=5) (by decide) (by decide) j
    rw [← hb] at hp'
    apply short_multiple hp' (hc.mul_dvd_of_dvd_of_dvd (by omega) ht) (by omega)
    have hs := sigma_scale (m:=4) (by decide) hB
    rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at hs
    nlinarith [Nat.mul_le_mul_left B h₁,Nat.mul_le_mul_left B hs]


lemma scales (x : ℕ) (hx : 1 ≤ x) :
    ∃ i j A B X : ℕ, A=2^i ∧ B=5^j ∧ A ≤ B ∧ B < 2*A ∧ X=2*(2*A)*B ∧
      4*x < X ∧ X ≤ 400*x := by
  let j := Nat.log 5 (2*x.sqrt)+1
  let B := 5^j
  let A := 2^B.log2
  have hp : 0 < x.sqrt := Nat.sqrt_pos.mpr hx
  have hB : 2*x.sqrt < B := Nat.lt_pow_succ_log_self (by decide : 1 < 5) _
  have hu : B ≤ 10*x.sqrt := by
    unfold B j
    rw [pow_succ]
    have := Nat.pow_log_le_self 5 (by omega : 2*x.sqrt ≠ 0)
    omega
  have h₁ : A ≤ B := Nat.log2_self_le (by omega)
  have h₂ : B < 2*A := by
    unfold A
    rw [← pow_succ']
    exact (Nat.log2_lt (by omega : B≠0)).mp (by omega)
  refine ⟨B.log2,j,A,B,_,rfl,rfl,h₁,h₂,rfl,?_,?_⟩
  · have ha : x.sqrt+1 ≤ A := by omega
    have hb : x.sqrt+1 ≤ B := by omega
    nlinarith [Nat.lt_succ_sqrt x,Nat.mul_le_mul ha hb]
  · nlinarith [Nat.sqrt_le x,Nat.mul_le_mul (h₁.trans hu) hu]

/-- Every practical shift that is 2 mod 4 up to 4x can be used,
simultaneously, with no collisions in either chosen residue class. -/
theorem transport (x r : ℕ) (hx : 4000 ≤ x) (hr : r=2 ∨ r=10) :
    ∃ F : ℕ → ℕ, Set.InjOn F ↑(range (4*x+1)) ∧
      ∀ p ≤ 4*x, Practical p → p%4=2 →
        F p ∈ Ioc x (1600*x) ∧ (F p)%12=r ∧
        p < F p ∧ Practical (F p-p) ∧ Practical (F p+p) := by
  obtain ⟨i,j,A,B,X,ha,hb,h₁,h₂,hX,lo,hi⟩ := scales x (by omega)
  have hc : Nat.Coprime (2*(2*A)) B := by
    rw [ha,hb,← pow_succ',← pow_succ']
    exact ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have ht : Nat.Coprime X 3 := by
    rw [hX,ha,hb,← pow_succ',← pow_succ']
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).mul_left
      ((show Nat.Coprime 5 3 by decide).pow_left _)
  have sel := fun p (hp : p ≤ 4*x) => select_block (by omega : 0 < A) (by omega : 0 < B)
    hX hc ht (by omega : p < X) r
  choose! F hf using sel
  refine ⟨F,?_,?_⟩
  · intro p hp q hq heq
    simp only [mem_coe,mem_range] at hp hq
    obtain ⟨_,_,h₃,h₄,_⟩ := hf p (by omega)
    obtain ⟨_,_,h₅,h₆,_⟩ := hf q (by omega)
    rw [heq] at h₃ h₄
    exact unique_shift hX hc (by omega) (by omega) h₃ h₄ h₅ h₆
  · intro p hp _ he
    obtain ⟨hl,hu,h₃,h₄,h₅⟩ := hf p hp
    obtain ⟨hm,hn⟩ := assigned ha hb h₁ h₂ hX (by omega : p < X) he hl hu h₃ h₄
    refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,by omega,hn⟩
    have hmod : F p % 12 % 4 = 2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)]
    have hmod' : F p % 12 % 3 = r%3 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
    have := Nat.mod_lt (F p) (by decide : 0 < 12)
    interval_cases F p % 12 <;> omega

/-- At least sqrt(x)/3 distinct solutions to the actual restricted step
in each class, in every interval (x,1600x]. -/
theorem uniform (x r : ℕ) (hx : 4000 ≤ x) (hr : r=2 ∨ r=10) :
    ∃ S : Finset ℕ, x.sqrt < 3*S.card ∧ S ⊆ Ioc x (1600*x) ∧
      ∀ n ∈ S, n%12=r ∧ 0 < a n ∧
        (¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors,d ∧ n=m*t)) ∧
        ¬ ((n-1).Prime ∧ (n+1).Prime) ∧
        (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)) := by
  obtain ⟨F,hinj,hF⟩ := transport x r hx hr
  let s := Nat.log 3 x.sqrt
  let t := 3^s
  have hp : 0 < x.sqrt := Nat.sqrt_pos.mpr (by omega)
  have ht : t ≤ x.sqrt := Nat.pow_log_le_self _ hp.ne'
  have hu : x.sqrt < 3*t := by
    unfold t
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
  have ht' : 0 < t := by omega
  let p := fun u : ℕ => 2*t*(2*u+1)
  have bound (u : ℕ) (h : u ∈ range t) : p u ≤ 4*x := by
    rw [mem_range] at h
    unfold p
    nlinarith [Nat.mul_le_mul ht ht,Nat.sqrt_le x,
      Nat.mul_le_mul_left t (show 2*u+1 ≤ 2*t by omega)]
  let G := fun u => F (p u)
  have hg : Set.InjOn G ↑(range t) := by
    intro u h v k he
    have eq := hinj (show p u ∈ (↑(range (4*x+1)) : Set ℕ) from mem_range.mpr
      (Nat.lt_succ_of_le (bound u h))) (mem_range.mpr (Nat.lt_succ_of_le (bound v k))) he
    have := Nat.mul_left_cancel (by omega : 0 < 2*t) eq
    omega
  have valid (u : ℕ) (h : u ∈ range t) : G u ∈ Ioc x (1600*x) ∧ G u%12=r ∧
      P (G u) (p u) ∧ (∃ p : ℕ, Practical p ∧ Even p ∧ p < (G u) ∧ Practical ((G u)-p) ∧ Practical ((G u)+p)) := by
    rw [mem_range] at h
    have hp₀ : Practical (2*t) := powers prac_two (by decide) (by decide) s
    have hp' : Practical (p u) := practical_mul hp₀ (by omega)
      (by have := sigma_lower hp₀.1; omega)
    have ho : Odd (t*(2*u+1)) :=
      (show Odd t from (show Odd (3:ℕ) by decide).pow).mul ⟨u,by ring⟩
    rw [Nat.odd_iff] at ho
    have he : p u%4=2 := by unfold p; rw [mul_assoc]; omega
    obtain ⟨hl,hr',hb,ha,hc⟩ := hF _ (bound u (mem_range.mpr h)) hp' he
    exact ⟨hl,hr',⟨hp',hb,Or.inr ⟨ha,hc⟩⟩,p u,hp',Nat.even_iff.mpr (by omega),hb,ha,hc⟩
  refine ⟨(range t).image G,?_,?_,?_⟩
  · rwa [card_image_of_injOn hg,card_range]
  · intro n hn
    obtain ⟨u,h,rfl⟩ := mem_image.mp hn
    exact (valid u h).1
  · intro n hn
    obtain ⟨u,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,he,hp',hw⟩ := valid u h
    rw [mem_Ioc] at hl
    have hfin : {p : ℕ | P (G u) p}.Finite :=
      (Set.finite_lt_nat (G u)).subset (fun _ hh => hh.2.1)
    have hex := exclusions (by omega : 6 < G u) (by omega) (by omega)
    exact ⟨he,(Set.ncard_pos hfin).mpr ⟨_,hp'⟩,hex.1,hex.2,hw⟩


def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n%12=2 → ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ∃ k : ℕ, 12*k+8 < n ∧
      (∀ a b : ℕ, 6 ∣ a → (12*k+6) = a*b → a^2 < (12*k+6) → (b.Prime ∨ a^3 < (12*k+6)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n-(12*k+6)) = a*b → a^2 < (n-(12*k+6)) → (b.Prime ∨ a^3 < (n-(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n+(12*k+6)) = a*b → a^2 < (n+(12*k+6)) → (b.Prime ∨ a^3 < (n+(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)

def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n%12=10 → ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ∃ k : ℕ, 12*k+8 < n ∧
      (∀ a b : ℕ, 6 ∣ a → (12*k+6) = a*b → a^2 < (12*k+6) → (b.Prime ∨ a^3 < (12*k+6)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n-(12*k+6)) = a*b → a^2 < (n-(12*k+6)) → (b.Prime ∨ a^3 < (n-(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n+(12*k+6)) = a*b → a^2 < (n+(12*k+6)) → (b.Prime ∨ a^3 < (n+(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂
  apply all_even_iff.mpr
  apply descent
  intro n hl hn ht
  by_cases hb : (Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2)))
  · rcases hb with ⟨ha,hb|hb⟩
    · exact ⟨2,prac_two,by decide,by omega,ha,hb⟩
    · refine ⟨n-2,ha,Nat.even_iff.mpr (by omega),by omega,?_,?_⟩
      · rw [show n-(n-2)=2 by omega]; exact prac_two
      · rwa [show n+(n-2)=2*n-2 by omega]
  apply (interior n (by omega) hn ht hb).mpr
  rcases core_residue hn ht with h|h
  · exact h₁ n hl h hb
  · exact h₂ n hl h hb

theorem converse (h : OMA.R_oeis_a209312_R1_H2_R2_H2_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro n hl hr hb <;>
    exact (interior n (by omega) (by omega) (by omega) hb).mp
      (all_even_iff.mp h n (by omega) (Nat.even_iff.mpr (by omega)))

end OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1
