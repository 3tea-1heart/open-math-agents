import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Five distinct odd primes in Thomas Ordowski's conjecture.
Credit: @mjkang-estrella. Original: https://oeis.org/A000224
https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1

This builds on @ECqwq's gap and product lemmas in
https://github.com/lefttosolve2/open-math-agents/pull/260911
following @HudZah, @davidNbreslauer and @Hennyrick. See also
https://github.com/lefttosolve2/open-math-agents/pull/9720
https://github.com/lefttosolve2/open-math-agents/pull/121117
https://github.com/google-deepmind/formal-conjectures/issues/8766
https://github.com/google-deepmind/formal-conjectures/issues/8773
The mediant enumeration and shifted-product checks extend my four-prime
argument for https://lefttosolve.com/p/OeisA224.conjecture.R2.H3.R1.H1 .

For each quotient k use the gap inequalities at the empty prefix
and each possible first prime to control the product of the first
two primes. Three more applications of the gap bound yield a much
smaller upper bound on n than the uniform one in the statement.

With X = 2n and Y = 2a(n)-1, the equation X² − kY² = 4 − k is searched
by multiplication by a norm-one unit, starting from small seeds. The
initial quadrant is subdivided along successive sums of its generators.
Discard positive cones. Negative sectors have only small coefficients
since all three terms of the form kY² − X² have the same sign there.
The square case uses a direct bound in place of the orbit argument.

Finally, for a residual product of at most five primes, if d bounds
these primes from below, their shifted product h and product m satisfy
h*d⁵ ≤ m*(d+1)⁵. Repeatedly remove the smallest prime by checking odd
divisors up to the point where this inequality fails. Products of small primes quickly rule out many residuals by gcd. An inconclusive
result cannot certify the step. All numerical claims are kernel checked.
-/

namespace OrdowskiFive

private def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y+1 => f (y+1)

private theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

private def firstDiv (n h d : ℕ) : ℕ → ℕ
  | 0 => if h*d^5 > n*(d+1)^5 then 0 else 1
  | i+1 =>
    let q := d - (i+1)*2
    if n%q = 0 then q else firstDiv n h d i

private def cut (n h t f : ℕ) : Bool :=
  h*t^5 > n*(t+1)^5 && Nat.gcd n f == 1

private def covered (f : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => Nat.gcd (i+2) f != 1 && covered f i

private def f128 : ℕ := 4014476939333036189094441199026045136645885247730

private def f1024 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530

private def f12000 : ℕ := 1809780734647150169003585992404531226744989580477313652851255746779896503293853534533251201804812810161500815706856057609481636738475587554027842207096773766735310535223140732707925055397460631304974199821807410684474705120518328026632774181322948937859592254468757992259882034402607533783378172573211916219554600323397936392855461707057227446788904621423631519065315054597011481363200706172808194623568056417968817519181604049078276900793654605983429923085256195659475029720592283771474257616317926572037255319757400433741623477369473227925081918670440318710406930856442081952646388231049016448031265867767374952021415766207606561251621960946655379460684530222796529009326814605952655154198516518149937161305285664580202744236453126785410202135458875021133566851582694229925823732335723484601140423409230202581023394243170361379408523510545867221298919120099457118607307740443364396068382603608067182555702583686592202824733392659586285672307941803587657457204958039417222459579788481809183098003432644305520244559340832577904232133173528127588207958942023732893558765432081878547625308843204755528511503108257652064011771490214377192868962424973954510853847009977247577437349669871091402006775672323690885593034296210962416643054296875292558353749955297923438932345818316853893288890068207890554490726286505788440566933654094844043966758418279518451007306965406257494855137905955815718688623074554327057378527580416842182603260962318172078094015754711813741371548484101405052810707516458253958180619486247548177050977429706199113217625451924364874298888214922032321721285367118042647971469391794376481529449252557470604093497480102023209423211412740394163183817462332137250483300945834694716077925359098574385979985347861119060934951927648034477570095391523556763637194184445596226713781974304880157753368267032383438326280689226055466321946258200053833053563103278729933108656856965945551690081439786288753921319685794298440564815308388772632972940884836956620065080033238098683990491439790919697846799408124735438767210900465070463008949054642872166024742447172779398309624005997478207815992397747359675606256437237481320791730478370047765122846692519583192116057552336995518445506221899082322703489753688239377475350520852865514753946518999656464092820665635061660043080313119299439895186241522236788690446535625331512794273346179659005999414479532168841077806657795514312167334429385708193015711929491510732250541086229660695307304978479065069829511054808673101935468232889325013811801151459292218181230352098908282818593420340790964433982425341981988483853137714658188287446339278559610777413965909124926918523691026358136334491565130415194428475670346014848999224749230478511135469602431393983317079860304768808125476945998891519291731698136426710129742342314325962240241529953630716641874633270020862776453605609412164098957523446422091059183355239228248341149695812252851981192969202410418029877523943746496440038122237364301097208968488818848672350909322787960878263644016019101305363544130569638764254508949352315693579750846715176408681776194985294389273522168101589999737499326281207650847687383156133704365777208229448576726350464279082632825860224325297912735977049893231324395520253700299651562290939363355448443712582125552353143692330442787641477442204303097740714804007994068126537850353488034977741346954436446781059695822313627517737886665325236583165897214832533383130671616530917922464715775086870423574247860060094742696022279159268029538541732325299164195950628556837722558072920548979706627153097606156327420553448738089162105978921948475761587678411988303049461742095700338105680249148761700146466995673840243796166917984911198903773341923375699262718850143025424644553675834600409635448958631580334914274391530997084689856427250195042275762017020996067642991892362985598263132960617896161357402852332228093303520358012161603918546755588620125212966459477377517281202367675967496231588495501194227397296720825062849916446587526770778803039395180544221180460634119649128198171060923529772923619671601774022539822134548880047546226698717504507685072630244309348326136023333304026562322239845942755747035511156714329462716661622810277314374012139167943475656136676099626042276246566593602990423253617552503871365269826376380885279471190260884304170600103637747552613386381614037931084246384376255503900996785675070340260410787190330671974107760829646424747686631890282612602379152045095163265692132198937216133167634751608880137619628867969903742667854023404663923672390983817260613107564246002986482477247588722502744677610126487729422570808920951067837091434896490180001328062566722777314579796054663957219963061845712425033049087591794492663894422968380559842005444298840208938809337575734340189583198983699516614465755609264418681508084116333028923024118346687846295779987059152315362547220311080724326935262066283703055335159045118689413713626905461936215998605075270426796495233399822506904527394364198450265398857360724566641608837129727751527521585048566485386427224355976843245058394642159292900845361607484428634445587087802633118793992212646429910949958848978759742946000031931805012694965750180163365556530

private def quick (n h : ℕ) : Bool :=
  cut n h 128 f128 || cut n h 1024 f1024 || cut n h 12000 f12000

private def reject (n h : ℕ) : ℕ → Bool
  | 0 => n != 1 || h != 1
  | i+1 =>
    if h ≤ n then true else
    quick n h || (
    let f := min 14000 (6+5*n/(2*(h-n)))
    let d := firstDiv n h (3+f*2) f
    d == 0 || (d != 1 && (h % (d+1) != 0 || reject (n/d) (h/(d+1)) i)))

private def test (x y : ℕ) : Bool :=
  x < 486 || x % 4 != 2 || y % 2 != 1 || reject (x/2) (16*(y+1)) 5

private def orbit (k u v bound x y : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => force x fun x => force y fun y => x > 2^bound || (test x y &&
      (v == 0 || orbit k u v bound (u*x+k*v*y) (v*x+u*y) i))

private def sector (k u v bound z w m n a b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let x := z*a+m*b
    let y := w*a+n*b
    if x > k*v+1024 then true else
    if k*y^2+4 > x^2+k then true else
    (k*y^2+4 != x^2+k || orbit k u v bound x y (bound+2)) &&
      sector k u v bound z w m n a (b+1) i

private def wedge (k u v bound z w m n a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    if k*(w*a)^2+4 > (z*a)^2+k then true else
    sector k u v bound z w m n a 0 1024 && wedge k u v bound z w m n (a+1) i

private def cones (k u v bound x y z w : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    force x fun x => force y fun y => force z fun z => force w fun w =>
    let m := x+z
    let n := y+w
    if z > k*v+1024 then true else
    if m^2 > k*n^2 then cones k u v bound m n z w i else
    wedge k u v bound z w m n 1 31 && (m^2 == k*n^2 || cones k u v bound x y m n i)

private def validate (k u v bound : ℕ) : Bool :=
  (if v == 0 then k == u^2 else u^2 == k*v^2+1) &&
    cones k u v bound 1 0 0 1 512

private def up (l : List ℕ) : ℕ := (l.map (· + 1)).prod

private lemma prime_lower {p r : ℕ} {l : List ℕ}
    (h : ∀ q ∈ l, p ≤ q ∧ q.Prime) (hr : r.Prime) (hd : r ∣ l.prod) :
    p ≤ r := by
  induction l with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons a l ih =>
    obtain ⟨hpa,ha⟩ := h a (by simp)
    rcases hr.dvd_mul.mp (show r ∣ a*l.prod from hd) with h'|h'
    · exact ((Nat.prime_dvd_prime_iff_eq hr ha).mp h').symm ▸ hpa
    · exact ih (fun q hq => h q (by simp [hq])) h'

private lemma lower {p d : ℕ} {l : List ℕ}
    (h : ∀ q ∈ l, p ≤ q ∧ q.Prime) (hd : 2 ≤ d) (he : d ∣ l.prod) :
    p ≤ d := by
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  exact (prime_lower h hr (hrd.trans he)).trans (Nat.le_of_dvd (by omega) hrd)

private lemma ratio (d : ℕ) {l : List ℕ} (h : ∀ q ∈ l, d ≤ q) :
    up l * d^l.length ≤ l.prod * (d+1)^l.length := by
  induction l with
  | nil => simp [up]
  | cons a l ih =>
    have ha : (a+1)*d ≤ a*(d+1) := by nlinarith [h a (by simp)]
    have hb := ih (fun q hq => h q (by simp [hq]))
    rw [show up (a::l) = (a+1)*up l by simp [up], List.prod_cons, List.length_cons,
      pow_succ, pow_succ]
    convert Nat.mul_le_mul ha hb using 1 <;> ring

private lemma ratio5 (d : ℕ) {l : List ℕ} (hl : l.length ≤ 5)
    (h : ∀ q ∈ l, d ≤ q) : up l * d^5 ≤ l.prod * (d+1)^5 := by
  have aux := Nat.mul_le_mul (ratio d h)
    (Nat.pow_le_pow_left (Nat.le_succ d) (5-l.length))
  rwa [mul_assoc, mul_assoc l.prod, ← pow_add, ← pow_add, Nat.add_sub_of_le hl] at aux

private lemma first_spec {p d : ℕ} {l : List ℕ}
    (hp : p ∈ l) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (hl : l.length ≤ 5) (hd : 3 ≤ d) (ho : d%2=1) (hpo : p%2=1) (hle : d ≤ p) (i : ℕ) :
    firstDiv l.prod (up l) (d+i*2) i = 1 ∨ firstDiv l.prod (up l) (d+i*2) i = p := by
  induction i generalizing d with
  | zero =>
    have he := ratio5 d hl (fun q hq => hle.trans (h q hq).1)
    left; rw [show d+0*2=d by omega,firstDiv, if_neg (not_lt.mpr he)]
  | succ i ih =>
    rw [firstDiv]
    simp only [Nat.add_sub_cancel]
    split
    next ht => exact Or.inr (le_antisymm hle (lower h (by omega) (Nat.dvd_of_mod_eq_zero ht)))
    next ht =>
      have hlt : d < p := by
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        exact ht (Nat.mod_eq_zero_of_dvd (List.dvd_prod hp))
      rw [show d+(i+1)*2=d+2+i*2 by omega]
      exact ih (by omega) (by omega) (by omega)

private lemma upper (l : List ℕ) : l.prod ≤ up l ∧ 0 < up l := by
  induction l with
  | nil => simp [up]
  | cons a l ih =>
    rw [show up (a::l) = (a+1)*up l by simp [up], List.prod_cons]
    exact ⟨Nat.mul_le_mul (by omega) ih.1, Nat.mul_pos (by omega) ih.2⟩


private lemma covered_ok {f d i : ℕ} (he : covered f i = true)
    (hd : 2 ≤ d) (hi : d < i+2) : Nat.gcd d f ≠ 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [covered,Bool.and_eq_true] at he
    by_cases h : d=i+2
    · subst d; simpa using he.1
    · exact ih he.2 (by omega)

private lemma cut_ok {p t f : ℕ} {l : List ℕ}
    (hp : p ∈ l) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (hl : l.length ≤ 5) (hf : covered f (t-2) = true) :
    cut l.prod (up l) t f = false := by
  rcases lt_or_ge p t with hpt|hpt
  · have hp' := (h p hp).2.two_le
    have hu := covered_ok hf hp' (by omega)
    have hg : Nat.gcd l.prod f ≠ 1 := by
      intro he
      apply hu
      have := Nat.dvd_gcd ((Nat.gcd_dvd_left p f).trans (List.dvd_prod hp)) (Nat.gcd_dvd_right p f)
      rw [he] at this
      exact Nat.eq_one_of_dvd_one this
    simp [cut,hg]
  · have he := ratio5 t hl (fun q hq => hpt.trans (h q hq).1)
    simp [cut,not_lt.mpr he]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma covers128 : covered f128 (128-2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma covers1024 : covered f1024 (1024-2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma covers12000 : covered f12000 (12000-2) = true := by decide +kernel

private lemma quick_ok {p : ℕ} {l : List ℕ}
    (hp : p ∈ l) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (hl : l.length ≤ 5) : quick l.prod (up l) = false := by
  simp [quick,cut_ok hp h hl covers128,cut_ok hp h hl covers1024,cut_ok hp h hl covers12000]

private lemma strip {p : ℕ} {l : List ℕ} (hl : l.length < 5) (hp : 3 ≤ p)
    (hpr : p.Prime) (h : ∀ q ∈ l, p ≤ q ∧ q.Prime)
    (ht : reject l.prod (up l) l.length = false) :
    reject (p::l).prod (up (p::l)) (p::l).length = false := by
  have hh : ∀ q ∈ p::l, p ≤ q ∧ q.Prime := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨le_rfl,hpr⟩
    · exact h q hq
  have he := first_spec (l := p::l) (by simp : p ∈ p::l) hh (by simp; omega)
    (le_refl 3) rfl (Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))) hp
    (min 14000 (6+5*(p::l).prod/(2*(up (p::l)-(p::l).prod))))
  have hu : (p::l).prod < up (p::l) := by
    rw [show up (p::l) = (p+1)*up l by simp [up],List.prod_cons]
    exact (Nat.mul_le_mul_left p (upper l).1).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) (upper l).2)
  rw [List.length_cons,reject,if_neg (not_le.mpr hu), quick_ok (by simp : p ∈ p::l) hh (by simp; omega),Bool.false_or]
  rcases he with he|he
  · simp only [he]; simp
  · have hp0 : p ≠ 0 := by omega
    simp only [he]
    simp [hp0, show up (p::l) = (p+1)*up l by simp [up],
      Nat.mul_div_cancel_left _ (by omega : 0 < p), ht]

private lemma accept {l : List ℕ} (hl : l.length ≤ 5) (ho : l.Pairwise (·<·))
    (ps : ∀ p ∈ l, p.Prime ∧ 3 ≤ p) :
    reject l.prod (up l) l.length = false := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,h3⟩ := ps p (by simp)
    obtain ⟨hle,hs⟩ := List.pairwise_cons.mp ho
    apply strip (by simpa using hl) h3 hp
    · intro q hq
      exact ⟨(hle q hq).le,(ps q (by simp [hq])).1⟩
    · exact ih (by simp at hl; omega)
        hs (fun q hq => ps q (by simp [hq]))

private lemma good {l : List ℕ} (hl : l.length = 5) (ho : l.Pairwise (·<·))
    (ps : ∀ p ∈ l, p.Prime ∧ 3 ≤ p) {n b : ℕ} (hn : n = l.prod)
    (hn0 : Odd n) (hb : 1 < b) (he : 32*b = up l) :
    test (2*n) (2*b-1) = false := by
  have hmin (L : List ℕ) (hL : ∀ x∈L,3≤x) : 3^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hL p (by simp)) (ih fun y h => hL y (List.mem_cons_of_mem _ h))
  have hi := hmin l (fun x h => (ps x h).2)
  rw [hl,← hn] at hi
  have h := accept hl.le ho ps
  rw [hl,← hn,← he] at h
  have := Nat.odd_iff.mp hn0
  rw [test,show 16*(2*b-1+1) = 32*b by omega]
  simp [h,show ¬ 2*n<486 by omega,show (2*b-1)%2=1 by omega,show (2*n)%4=2 by omega]
private def Safe (k u v bnd X Y : ℕ) : Prop :=
  ∃ i : ℕ, orbit k u v bnd X Y i = true

private lemma safe_step {k u v bnd X Y : ℕ} (hs : Safe k u v bnd X Y) (hx : X ≤ 2^bnd) :
    test X Y = true ∧ (v = 0 ∨ Safe k u v bnd (u*X+k*v*Y) (v*X+u*Y)) := by
  obtain ⟨i,hi⟩ := hs
  cases i with
  | zero => simp [orbit] at hi
  | succ i =>
    rw [orbit,force_eq,force_eq] at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hi
    rcases hi with he|⟨he,hv|h⟩
    · omega
    · exact ⟨he,Or.inl hv⟩
    · exact ⟨he,Or.inr ⟨i,h⟩⟩

private lemma negative {k z w m n : ℕ} (hz : z^2 < k*w^2)
    (hm : m^2 ≤ k*n^2) (hn : 0 < n) :
    z*m < k*w*n := by
  have hk : 0 < k := by by_contra! he; interval_cases k; simp at hz
  have h := Nat.mul_lt_mul_of_pos_right hz (show 0 < k*n^2 by positivity)
  have he : (z*m)^2 < (k*w*n)^2 := by
    rw [show (z*m)^2 = z^2*m^2 by ring,
      show (k*w*n)^2 = k*w^2*(k*n^2) by ring]
    exact (Nat.mul_le_mul_left _ hm).trans_lt h
  exact lt_of_not_ge (fun h' => he.not_ge (Nat.pow_le_pow_left h' 2))

private lemma positive {k x y m n c d : ℕ} (hx : k*y^2 < x^2)
    (hm : k*n^2 ≤ m^2) :
    k*(y*c+n*d)^2 ≤ (x*c+m*d)^2 := by
  have hc : k*y*n ≤ x*m := by
    have he : (k*y*n)^2 ≤ (x*m)^2 := by
      convert Nat.mul_le_mul hx.le hm using 1 <;> ring
    exact le_of_not_gt (fun h' => he.not_gt (Nat.pow_lt_pow_left h' (by decide)))
  nlinarith only [Nat.mul_le_mul_right (c^2) hx.le,
    Nat.mul_le_mul_right (d^2) hm,Nat.mul_le_mul_right (c*d) hc]

private lemma sector_ok {k u v bnd z w m n a b B i X Y C D E : ℕ}
    (hs : sector k u v bnd z w m n a b i = true)
    (form : ∀ t, k*(w*a+n*t)^2 = (z*a+m*t)^2+C+D*t+E*t^2)
    (hl : b ≤ B) (hr : B < b+i)
    (hX : X = z*a+m*B) (hY : Y = w*a+n*B)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) :
    Safe k u v bnd X Y := by
  induction i generalizing b with
  | zero => omega
  | succ i ih =>
    have hg : z*a+m*b ≤ k*v+1024 := by
      rw [hX] at hb
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _).trans hb
    have hf : k*(w*a+n*b)^2+4 ≤ (z*a+m*b)^2+k := by
      rw [hX,hY,form] at he
      rw [form]
      have := Nat.mul_le_mul_left D hl
      have := Nat.mul_le_mul_left E (Nat.pow_le_pow_left hl 2)
      omega
    rw [sector, if_neg (not_lt.mpr hg),if_neg (not_lt.mpr hf), Bool.and_eq_true] at hs
    rcases hl.eq_or_lt with rfl|hlt
    · subst X Y
      have h := hs.1
      simp only [he,bne_self_eq_false,Bool.false_or] at h
      exact ⟨bnd+2,h⟩
    · exact ih hs.2 hlt (by omega)

private lemma wedge_ok {k u v bnd z w m n a A B i X Y : ℕ}
    (hs : wedge k u v bnd z w m n a i = true)
    (hz : z^2 < k*w^2) (hm : m^2 ≤ k*n^2) (hn : 0 < n)
    (hl : a ≤ A) (ha : 0 < A) (hmax : a+i = 32)
    (hX : X = z*A+m*B) (hY : Y = w*A+n*B)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) (hk : k < 1024) :
    Safe k u v bnd X Y := by
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le hz.le
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le (negative hz hm hn).le
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le hm
  have form : ∀ s t, k*(w*s+n*t)^2 =
      (z*s+m*t)^2 + C*s^2 + (2*D*s)*t + E*t^2 := by
    intro s t
    linear_combination s^2*hC + (2*s*t)*hD + t^2*hE
  have hf := he
  rw [hX,hY,form] at hf
  have hc : 0 < C := by omega
  have hd : 0 < D := by have := negative hz hm hn; omega
  have hlt : A < 32 := by
    have := Nat.le_mul_of_pos_left (A^2) hc
    nlinarith only [show A^2 < 1024 by omega]
  have hbt : B < 1024 := by
    have := Nat.le_mul_of_pos_left B (show 0 < 2*D*A by positivity)
    omega
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    have hh : k*(w*a)^2+4 ≤ (z*a)^2+k := by
      have := form a 0
      simp at this
      have := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hl 2)
      omega
    rw [wedge,if_neg (not_lt.mpr hh),Bool.and_eq_true] at hs
    rcases hl.eq_or_lt with rfl|hlt'
    · exact sector_ok hs.1 (form a) (Nat.zero_le B) hbt hX hY hb he
    · exact ih hs.2 hlt' (by omega)
private lemma cones_ok {k u v bnd x y z w a b i X Y : ℕ}
    (hs : cones k u v bnd x y z w i = true)
    (hx : k*y^2 < x^2) (hz : z^2 < k*w^2)
    (hX : X = x*a+z*b) (hY : Y = y*a+w*b)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) (hk : k < 1024) (hk' : 4 < k) :
    Safe k u v bnd X Y := by
  induction i generalizing x y z w a b with
  | zero => simp [cones] at hs
  | succ i ih =>
    have hpos : X^2 < k*Y^2 := by omega
    have hq {m n c d : ℕ} (hm : k*n^2 ≤ m^2)
        (hmx : X = x*c+m*d) (hmy : Y = y*c+n*d) : False := by
      rw [hmx,hmy] at hpos
      exact hpos.not_ge (positive hx hm)
    have hb' : 0 < b := by
      by_contra! e
      have : b = 0 := by omega
      apply hq (c:=a) (d:=0) hx.le <;> simp_all only [Nat.mul_zero,Nat.add_zero]
    have hbound : z ≤ k*v+1024 :=
      (Nat.le_mul_of_pos_right z hb').trans (by omega)
    have hn : 0 < y+w := by
      have hw : 0 < w := by
        by_contra! ee
        rw [show w = 0 by omega] at hz
        simp at hz
      omega
    rw [cones,force_eq,force_eq,force_eq,force_eq,if_neg (not_lt.mpr hbound)] at hs
    rcases le_or_gt ((x+z)^2) (k*(y+w)^2) with hm|hm
    · rw [if_neg (not_lt.mpr hm),Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hs
      rcases lt_or_ge a b with hab|hab
      · refine wedge_ok (A:=b-a) (B:=a) hs.1 hz hm hn (by omega) (by omega) rfl ?_ ?_ hb he hk
        · rw [hX]; zify [hab.le]; ring
        · rw [hY]; zify [hab.le]; ring
      have ex : X = x*(a-b)+(x+z)*b := by rw [hX]; zify [hab]; ring
      have ey : Y = y*(a-b)+(y+w)*b := by rw [hY]; zify [hab]; ring
      rcases hs.2 with h|h
      · exact (hq h.ge ex ey).elim
      exact ih h hx (lt_of_le_of_ne hm (fun heq =>
        hq heq.ge ex ey)) ex ey
    · rw [if_pos hm] at hs
      rcases lt_or_ge a b with hab|hab
      · refine ih (a:=a) (b:=b-a) hs hm hz ?_ ?_
        · rw [hX]; zify [hab.le]; ring
        · rw [hY]; zify [hab.le]; ring
      exfalso
      apply hq (c:=a-b) (d:=b) hm.le
      · rw [hX]; zify [hab]; ring
      · rw [hY]; zify [hab]; ring

private lemma down {k u v X Y : ℕ} (unit : u^2 = k*v^2+1)
    (hk : 4 < k) (hv : 0 < v) (he : k*Y^2+4 = X^2+k) (large : k*v+1024 < X) :
    ∃ x y : ℕ, x < X ∧ k*y^2+4 = x^2+k ∧ X = u*x+k*v*y ∧ Y = v*x+u*y := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e] at unit; simp at unit)
  have h₁ : k*v*Y ≤ u*X := by
    have hp : (k*v*Y)^2 ≤ (u*X)^2 := by
      have h := Nat.pow_le_pow_left (show k*v ≤ X by omega) 2
      nlinarith only [h, Nat.zero_le (k*v^2),
        congrArg (· * X^2) unit, congrArg (· * (k*v^2)) he]
    exact le_of_not_gt (fun hh => hp.not_gt (Nat.pow_lt_pow_left hh (by decide)))
  have h₂ : v*X ≤ u*Y := by
    have hp : (v*X)^2 ≤ (u*Y)^2 := by
      have hh := Nat.mul_le_mul_left (v^2) (show X^2 ≤ k*Y^2 by omega)
      nlinarith only [hh, Nat.zero_le (Y^2), congrArg (· * Y^2) unit]
    exact le_of_not_gt (fun hh => hp.not_gt (Nat.pow_lt_pow_left hh (by decide)))
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₂
  have ex : X = u*x+k*v*y := by
    linear_combination u*hx + (k*v)*hy - X*unit
  have ey : Y = v*x+u*y := by
    linear_combination v*hx + u*hy - Y*unit
  refine ⟨x,y,?_,?_,ex,ey⟩
  · have h : 2 ≤ u := by nlinarith [show 0 < k*v^2 by positivity]
    have := Nat.mul_le_mul_right x h
    omega
  · rw [ex,ey] at he
    linear_combination he + x^2*unit - (k*y^2)*unit
private lemma safe_of_validate {k u v bnd : ℕ} (hr : validate k u v bnd = true)
    (hk : 4 < k) (hk' : k < 1024) {X Y : ℕ} (hX : X ≤ 2^bnd)
    (he : k*Y^2+4 = X^2+k) :
    Safe k u v bnd X Y := by
  rw [validate,Bool.and_eq_true] at hr
  induction X using Nat.strong_induction_on generalizing Y with
  | h X ih =>
    by_cases hb : X ≤ k*v+1024
    · exact cones_ok (a:=X) (b:=Y) hr.2 (by simp) (by simp; omega)
        (by simp) (by simp) hb he hk' hk
    have hv : v ≠ 0 := by
      intro e
      have h : k = u^2 := by simpa [e] using hr.1
      have hl : X < u*Y := by
        by_contra! hle
        have hh := Nat.pow_le_pow_left hle 2
        rw [mul_pow,← h] at hh
        omega
      have hh := Nat.pow_le_pow_left hl 2
      rw [mul_pow,← h] at hh
      nlinarith
    have unit : u^2 = k*v^2+1 := by simpa [hv] using hr.1
    obtain ⟨x,y,hx,he',ex,ey⟩ := down unit hk (Nat.pos_of_ne_zero hv) he (by omega)
    have h := safe_step (ih x hx (Y:=y) (by omega) he') (by omega)
    rw [ex,ey]
    exact h.2.resolve_left hv

open OrdowskiSquarefreeHeight

private def controls (k P : ℕ) : ℕ → Bool
  | 0 => true
  | p+1 =>
      let d := 1024*p^2-k*(p+1)^2
      (d == 0 || 8192*p^3 ≤ P*d) && controls k P p

private def height (k P bnd : ℕ) :=
  controls k P (10240/(1024-k)+1) && decide (2*(10240^13*P^27) ≤ 2^bnd)

private lemma controls_ok {k P p m : ℕ} (h : controls k P m = true)
    (hm : p < m) (hd : k*(p+1)^2 < 1024*p^2) :
    8192*p^3 ≤ P*(1024*p^2-k*(p+1)^2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [controls,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h'|rfl
    · exact ih h.2 h'
    · have ht := h.1
      rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
      exact ht.resolve_left (by omega)

private lemma cubic_step {a k j x P B : ℕ} {l : List ℕ}
    (length : j + (x::l).length = 5) (prefixLower : 3^j ≤ B)
    (large : ∀ y∈x::l,3≤y) (first : ∀ y∈l,x≤y) (ap : 1<a) (kp : 0<k)
    (E : (P*(x::l).prod)^2=a*(a-1)*k+1) (A : 2^5*a=B*(((x::l).map (·+1)).prod)) :
    P*x ≤ 10240*P^3 := by
  have g := (next_factor l length (by decide) prefixLower large first ap kp E A).2
  have hl : (x::l).length ≤ 5 := by omega
  have h : x ≤ 10240*P^2 := by
    refine (Nat.le_succ x).trans (g.trans ?_)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl)).trans_eq (by ring)
  convert Nat.mul_le_mul_left P h using 1
  ring

private lemma height_bound {a k P bnd : ℕ} {l : List ℕ} (hc : height k P bnd = true)
    (hl : l.length = 5) (ord : l.Pairwise (·<·)) (ps : ∀ p ∈ l, p.Prime ∧ 3 ≤ p)
    (ha : 1 < a) (hk : 4 < k) (hk' : k < 1024)
    (E : l.prod^2 = a*(a-1)*k+1) (A : 32*a = up l) :
    2*l.prod ≤ 2^bnd := by
  obtain ⟨p,q,r,s,t,rfl⟩ :
      ∃ p q r s t : ℕ, l = [p,q,r,s,t] := by
    cases l with
    | nil => simp at hl
    | cons p l =>
      cases l with
      | nil => simp at hl
      | cons q l =>
        obtain ⟨r,s,t,h⟩ := List.length_eq_three.mp (show l.length=3 by simpa using hl)
        exact ⟨p,q,r,s,t,by rw [h]⟩
  rw [height,Bool.and_eq_true,decide_eq_true_eq] at hc
  simp only [List.pairwise_cons,List.forall_mem_cons] at ord
  simp only [List.forall_mem_cons] at ps
  have hp := ps.1.2
  have hq := ps.2.1.2
  have hr := ps.2.2.1.2
  have hs := ps.2.2.2.1.2
  have ht := ps.2.2.2.2.1.2
  have key := gap [p,q,r,s,t] (S:=32) (P:=1) (B:=1) (x:=p) (by decide)
    (by simp; omega) (by simp only [List.prod_cons,List.prod_nil]; positivity) ha (by omega : 0<k)
    (by simpa using E) (by simpa [up] using A)
    (extra _ _ _ _ (by simp; have := Nat.mul_le_mul hq (Nat.mul_le_mul hr (Nat.mul_le_mul hs ht)); omega))
  have htop : p < 10240/(1024-k)+1 := by
    have hk0 := key.2
    norm_num at hk0
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by omega : 0<1024-k)).mpr
    zify [hk'.le]
    nlinarith
  have key' := gap [q,r,s,t] (S:=32) (P:=p) (B:=p+1) (x:=q) (by decide)
    (by simp; omega) (by simp only [List.prod_cons,List.prod_nil]; positivity) ha (by omega : 0<k)
    (by simpa using E) (by simpa [up] using A)
    (extra _ _ _ _ (by
      simp
      have h1 := Nat.mul_le_mul (show 4 ≤ p+1 by omega)
        (Nat.mul_le_mul hr (Nat.mul_le_mul hs ht))
      norm_num at h1
      omega))
  have bound : p*q ≤ P := by
    have hd : k*(p+1)^2 < 1024*p^2 := by convert key'.1 using 1; ring
    have hq' := key'.2
    rw [show (32*p)^2=1024*p^2 by ring] at hq'
    norm_num at hq'
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 1024*p^2-k*(p+1)^2 by omega)
    refine le_trans ?_ (controls_ok hc.1 htop hd)
    have haux : q*(1024*p^2-k*(p+1)^2) ≤ 8192*p^2 := by
      zify [hd.le]; nlinarith
    nlinarith only [Nat.mul_le_mul_left p haux]
  have hb2 := Nat.mul_le_mul (show 3 ≤ p+1 by omega) (show 3 ≤ q+1 by omega)
  have hb3 := Nat.mul_le_mul hb2 (show 3 ≤ r+1 by omega)
  have hb4 := Nat.mul_le_mul hb3 (show 3 ≤ s+1 by omega)
  have h1 := cubic_step (j:=2) (P:=p*q) (x:=r) (l:=[s,t]) rfl hb2
    (by simp; omega) (by simp; omega) ha (by omega : 0<k)
    (by simpa [mul_assoc] using E) (by simpa [up,mul_assoc] using A)
  have h2 := cubic_step (j:=3) (P:=p*q*r) (x:=s) (l:=[t]) rfl hb3
    (by simp; omega) (by simp; omega) ha (by omega : 0<k)
    (by simpa [mul_assoc] using E) (by simpa [up,mul_assoc] using A)
  have h3 := cubic_step (j:=4) (P:=p*q*r*s) (x:=t) (l:=[]) rfl hb4
    (by simp; omega) (by simp) ha (by omega : 0<k)
    (by simpa [mul_assoc] using E) (by simpa [up,mul_assoc] using A)
  have hA := h1.trans (Nat.mul_le_mul_left 10240 (Nat.pow_le_pow_left bound 3))
  have hB := h2.trans (Nat.mul_le_mul_left 10240 (Nat.pow_le_pow_left hA 3))
  have hC := h3.trans (Nat.mul_le_mul_left 10240 (Nat.pow_le_pow_left hB 3))
  apply le_trans _ hc.2
  simp only [List.prod_cons,List.prod_nil]
  nlinarith only [hC]
private def Pass (k : ℕ) : Prop :=
  ∀ (l : List ℕ), l.length = 5 → l.Pairwise (·<·) → (∀ p ∈ l, p.Prime ∧ 3 ≤ p) →
    Odd l.prod → ∀ a : ℕ, 1 < a → 32*a = up l → l.prod^2 ≠ a*(a-1)*k+1

private lemma certify {k u v P bnd : ℕ}
    (hr : validate k u v bnd = true) (hc : height k P bnd = true)
    (hk : 4 < k) (hk' : k < 1024) : Pass k := by
  intro l hl ho ps hn a ha he hw
  have hb := height_bound hc hl ho ps ha hk hk' hw he
  have hg := good hl ho ps rfl hn ha he
  have ht : k*(2*a-1)^2+4 = (2*l.prod)^2+k := by
    zify [show 1 ≤ a by omega,show 1 ≤ 2*a by omega] at hw ⊢
    nlinarith only [hw]
  have hs := safe_step (safe_of_validate hr hk hk' hb ht) hb
  simp [hg] at hs


private def Block (a b : ℕ) := ∀ k : ℕ, a ≤ k → k < b → Pass k

private lemma single {k : ℕ} (h : Pass k) : Block k (k+1) := by
  intro m hm hm'
  rwa [show m=k by omega]

private lemma merge {a b c : ℕ} (l : Block a c) (r : Block c b) : Block a b := by
  intro k hk hk'
  rcases lt_or_ge k c with hl|hr
  · exact l k hk hl
  · exact r k hr hk'

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block5 : Block 5 36 :=
  (merge (c:=20)
    (merge (c:=12)
      (merge (c:=8)
        (merge (c:=6)
          (single (certify (u:=9) (v:=4) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=7)
            (single (certify (u:=5) (v:=2) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8) (v:=3) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=10)
          (merge (c:=9)
            (single (certify (u:=3) (v:=1) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3) (v:=0) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=11)
            (single (certify (u:=19) (v:=6) (P:=81) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10) (v:=3) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=16)
        (merge (c:=14)
          (merge (c:=13)
            (single (certify (u:=7) (v:=2) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=649) (v:=180) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=15)
            (single (certify (u:=15) (v:=4) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4) (v:=1) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=18)
          (merge (c:=17)
            (single (certify (u:=4) (v:=0) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=33) (v:=8) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=19)
            (single (certify (u:=17) (v:=4) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=170) (v:=39) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=28)
      (merge (c:=24)
        (merge (c:=22)
          (merge (c:=21)
            (single (certify (u:=9) (v:=2) (P:=82) (bnd:=346) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=55) (v:=12) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=23)
            (single (certify (u:=197) (v:=42) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24) (v:=5) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=26)
          (merge (c:=25)
            (single (certify (u:=5) (v:=1) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5) (v:=0) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=27)
            (single (certify (u:=51) (v:=10) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=26) (v:=5) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=32)
        (merge (c:=30)
          (merge (c:=29)
            (single (certify (u:=127) (v:=24) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9801) (v:=1820) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=31)
            (single (certify (u:=11) (v:=2) (P:=83) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1520) (v:=273) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=34)
          (merge (c:=33)
            (single (certify (u:=17) (v:=3) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=23) (v:=4) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=35)
            (single (certify (u:=35) (v:=6) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6) (v:=1) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block36 : Block 36 68 :=
  (merge (c:=52)
    (merge (c:=44)
      (merge (c:=40)
        (merge (c:=38)
          (merge (c:=37)
            (single (certify (u:=6) (v:=0) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=73) (v:=12) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=39)
            (single (certify (u:=37) (v:=6) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=25) (v:=4) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=42)
          (merge (c:=41)
            (single (certify (u:=19) (v:=3) (P:=84) (bnd:=347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2049) (v:=320) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=43)
            (single (certify (u:=13) (v:=2) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3482) (v:=531) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=48)
        (merge (c:=46)
          (merge (c:=45)
            (single (certify (u:=199) (v:=30) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=161) (v:=24) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=47)
            (single (certify (u:=24335) (v:=3588) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=48) (v:=7) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=50)
          (merge (c:=49)
            (single (certify (u:=7) (v:=1) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7) (v:=0) (P:=85) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=51)
            (single (certify (u:=99) (v:=14) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=50) (v:=7) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=60)
      (merge (c:=56)
        (merge (c:=54)
          (merge (c:=53)
            (single (certify (u:=649) (v:=90) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=66249) (v:=9100) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=55)
            (single (certify (u:=485) (v:=66) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=89) (v:=12) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=58)
          (merge (c:=57)
            (single (certify (u:=15) (v:=2) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=151) (v:=20) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=59)
            (single (certify (u:=19603) (v:=2574) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=530) (v:=69) (P:=86) (bnd:=348) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=64)
        (merge (c:=62)
          (merge (c:=61)
            (single (certify (u:=31) (v:=4) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1766319049) (v:=226153980) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=63)
            (single (certify (u:=63) (v:=8) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8) (v:=1) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=66)
          (merge (c:=65)
            (single (certify (u:=8) (v:=0) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=129) (v:=16) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=67)
            (single (certify (u:=65) (v:=8) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=48842) (v:=5967) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block68 : Block 68 100 :=
  (merge (c:=84)
    (merge (c:=76)
      (merge (c:=72)
        (merge (c:=70)
          (merge (c:=69)
            (single (certify (u:=33) (v:=4) (P:=87) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7775) (v:=936) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=71)
            (single (certify (u:=251) (v:=30) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3480) (v:=413) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=74)
          (merge (c:=73)
            (single (certify (u:=17) (v:=2) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2281249) (v:=267000) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=75)
            (single (certify (u:=3699) (v:=430) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=26) (v:=3) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=80)
        (merge (c:=78)
          (merge (c:=77)
            (single (certify (u:=57799) (v:=6630) (P:=88) (bnd:=349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=351) (v:=40) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=79)
            (single (certify (u:=53) (v:=6) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=80) (v:=9) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=82)
          (merge (c:=81)
            (single (certify (u:=9) (v:=1) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9) (v:=0) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=83)
            (single (certify (u:=163) (v:=18) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=82) (v:=9) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=92)
      (merge (c:=88)
        (merge (c:=86)
          (merge (c:=85)
            (single (certify (u:=55) (v:=6) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=285769) (v:=30996) (P:=89) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=87)
            (single (certify (u:=10405) (v:=1122) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=28) (v:=3) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=90)
          (merge (c:=89)
            (single (certify (u:=197) (v:=21) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=500001) (v:=53000) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=91)
            (single (certify (u:=19) (v:=2) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1574) (v:=165) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=96)
        (merge (c:=94)
          (merge (c:=93)
            (single (certify (u:=1151) (v:=120) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12151) (v:=1260) (P:=90) (bnd:=350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=95)
            (single (certify (u:=2143295) (v:=221064) (P:=99) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=39) (v:=4) (P:=99) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=98)
          (merge (c:=97)
            (single (certify (u:=49) (v:=5) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=62809633) (v:=6377352) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=99)
            (single (certify (u:=99) (v:=10) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10) (v:=1) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block100 : Block 100 132 :=
  (merge (c:=116)
    (merge (c:=108)
      (merge (c:=104)
        (merge (c:=102)
          (merge (c:=101)
            (single (certify (u:=10) (v:=0) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=201) (v:=20) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=103)
            (single (certify (u:=101) (v:=10) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=227528) (v:=22419) (P:=100) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=106)
          (merge (c:=105)
            (single (certify (u:=51) (v:=5) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=41) (v:=4) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=107)
            (single (certify (u:=32080051) (v:=3115890) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=962) (v:=93) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=112)
        (merge (c:=110)
          (merge (c:=109)
            (single (certify (u:=1351) (v:=130) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=158070671986249) (v:=15140424455100) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=111)
            (single (certify (u:=21) (v:=2) (P:=101) (bnd:=354) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=295) (v:=28) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=114)
          (merge (c:=113)
            (single (certify (u:=127) (v:=12) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1204353) (v:=113296) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=115)
            (single (certify (u:=1025) (v:=96) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1126) (v:=105) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=124)
      (merge (c:=120)
        (merge (c:=118)
          (merge (c:=117)
            (single (certify (u:=9801) (v:=910) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=649) (v:=60) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=119)
            (single (certify (u:=306917) (v:=28254) (P:=102) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=120) (v:=11) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=122)
          (merge (c:=121)
            (single (certify (u:=11) (v:=1) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=11) (v:=0) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=123)
            (single (certify (u:=243) (v:=22) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=122) (v:=11) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=128)
        (merge (c:=126)
          (merge (c:=125)
            (single (certify (u:=4620799) (v:=414960) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=930249) (v:=83204) (P:=103) (bnd:=355) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=127)
            (single (certify (u:=449) (v:=40) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4730624) (v:=419775) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=130)
          (merge (c:=129)
            (single (certify (u:=577) (v:=51) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=16855) (v:=1484) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=131)
            (single (certify (u:=6499) (v:=570) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10610) (v:=927) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block132 : Block 132 163 :=
  (merge (c:=147)
    (merge (c:=139)
      (merge (c:=135)
        (merge (c:=133)
          (single (certify (u:=23) (v:=2) (P:=104) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=134)
            (single (certify (u:=2588599) (v:=224460) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=145925) (v:=12606) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=137)
          (merge (c:=136)
            (single (certify (u:=244) (v:=21) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=35) (v:=3) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=138)
            (single (certify (u:=6083073) (v:=519712) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=47) (v:=4) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=143)
        (merge (c:=141)
          (merge (c:=140)
            (single (certify (u:=77563250) (v:=6578829) (P:=105) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=71) (v:=6) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=142)
            (single (certify (u:=95) (v:=8) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=143) (v:=12) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=145)
          (merge (c:=144)
            (single (certify (u:=12) (v:=1) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12) (v:=0) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=146)
            (single (certify (u:=289) (v:=24) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=145) (v:=12) (P:=106) (bnd:=356) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=155)
      (merge (c:=151)
        (merge (c:=149)
          (merge (c:=148)
            (single (certify (u:=97) (v:=8) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=73) (v:=6) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=150)
            (single (certify (u:=25801741449) (v:=2113761020) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=49) (v:=4) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=153)
          (merge (c:=152)
            (single (certify (u:=1728148040) (v:=140634693) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=37) (v:=3) (P:=107) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=154)
            (single (certify (u:=2177) (v:=176) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=21295) (v:=1716) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=159)
        (merge (c:=157)
          (merge (c:=156)
            (single (certify (u:=249) (v:=20) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=25) (v:=2) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=158)
            (single (certify (u:=46698728731849) (v:=3726964292220) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7743) (v:=616) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=161)
          (merge (c:=160)
            (single (certify (u:=1324) (v:=105) (P:=108) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=721) (v:=57) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=162)
            (single (certify (u:=11775) (v:=928) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19601) (v:=1540) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block163 : Block 163 195 :=
  (merge (c:=179)
    (merge (c:=171)
      (merge (c:=167)
        (merge (c:=165)
          (merge (c:=164)
            (single (certify (u:=64080026) (v:=5019135) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2049) (v:=160) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=166)
            (single (certify (u:=1079) (v:=84) (P:=109) (bnd:=357) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1700902565) (v:=132015642) (P:=110) (bnd:=358) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=169)
          (merge (c:=168)
            (single (certify (u:=168) (v:=13) (P:=110) (bnd:=358) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13) (v:=1) (P:=110) (bnd:=358) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=170)
            (single (certify (u:=13) (v:=0) (P:=110) (bnd:=358) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=339) (v:=26) (P:=110) (bnd:=358) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=175)
        (merge (c:=173)
          (merge (c:=172)
            (single (certify (u:=170) (v:=13) (P:=120) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24248647) (v:=1848942) (P:=120) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=174)
            (single (certify (u:=2499849) (v:=190060) (P:=120) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1451) (v:=110) (P:=120) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=177)
          (merge (c:=176)
            (single (certify (u:=2024) (v:=153) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=199) (v:=15) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=178)
            (single (certify (u:=62423) (v:=4692) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1601) (v:=120) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=187)
      (merge (c:=183)
        (merge (c:=181)
          (merge (c:=180)
            (single (certify (u:=4190210) (v:=313191) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=161) (v:=12) (P:=121) (bnd:=361) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=182)
            (single (certify (u:=2469645423824185801) (v:=183567298683461940) (P:=122) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=27) (v:=2) (P:=122) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=185)
          (merge (c:=184)
            (single (certify (u:=487) (v:=36) (P:=122) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24335) (v:=1794) (P:=122) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=186)
            (single (certify (u:=9249) (v:=680) (P:=122) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7501) (v:=550) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=191)
        (merge (c:=189)
          (merge (c:=188)
            (single (certify (u:=1682) (v:=123) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4607) (v:=336) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=190)
            (single (certify (u:=55) (v:=4) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=52021) (v:=3774) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=193)
          (merge (c:=192)
            (single (certify (u:=8994000) (v:=650783) (P:=123) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=97) (v:=7) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=194)
            (single (certify (u:=6224323426849) (v:=448036604040) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=195) (v:=14) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block195 : Block 195 227 :=
  (merge (c:=211)
    (merge (c:=203)
      (merge (c:=199)
        (merge (c:=197)
          (merge (c:=196)
            (single (certify (u:=14) (v:=1) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=14) (v:=0) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=198)
            (single (certify (u:=393) (v:=28) (P:=124) (bnd:=362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=197) (v:=14) (P:=125) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=201)
          (merge (c:=200)
            (single (certify (u:=16266196520) (v:=1153080099) (P:=125) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=99) (v:=7) (P:=125) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=202)
            (single (certify (u:=515095) (v:=36332) (P:=125) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19731763) (v:=1388322) (P:=125) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=207)
        (merge (c:=205)
          (merge (c:=204)
            (single (certify (u:=57) (v:=4) (P:=126) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4999) (v:=350) (P:=126) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=206)
            (single (certify (u:=39689) (v:=2772) (P:=126) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=59535) (v:=4148) (P:=126) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=209)
          (merge (c:=208)
            (single (certify (u:=1151) (v:=80) (P:=126) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=649) (v:=45) (P:=127) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=210)
            (single (certify (u:=46551) (v:=3220) (P:=127) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=29) (v:=2) (P:=127) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=219)
      (merge (c:=215)
        (merge (c:=213)
          (merge (c:=212)
            (single (certify (u:=278354373650) (v:=19162705353) (P:=127) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=66249) (v:=4550) (P:=127) (bnd:=363) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=214)
            (single (certify (u:=194399) (v:=13320) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=695359189925) (v:=47533775646) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=217)
          (merge (c:=216)
            (single (certify (u:=44) (v:=3) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=485) (v:=33) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=218)
            (single (certify (u:=3844063) (v:=260952) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=126003) (v:=8534) (P:=128) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=223)
        (merge (c:=221)
          (merge (c:=220)
            (single (certify (u:=74) (v:=5) (P:=129) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=89) (v:=6) (P:=129) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=222)
            (single (certify (u:=1665) (v:=112) (P:=129) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=149) (v:=10) (P:=129) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=225)
          (merge (c:=224)
            (single (certify (u:=224) (v:=15) (P:=129) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=15) (v:=1) (P:=130) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=226)
            (single (certify (u:=15) (v:=0) (P:=130) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=451) (v:=30) (P:=130) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block227 : Block 227 259 :=
  (merge (c:=243)
    (merge (c:=235)
      (merge (c:=231)
        (merge (c:=229)
          (merge (c:=228)
            (single (certify (u:=226) (v:=15) (P:=130) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=151) (v:=10) (P:=130) (bnd:=364) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=230)
            (single (certify (u:=5848201) (v:=386460) (P:=131) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=91) (v:=6) (P:=131) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=233)
          (merge (c:=232)
            (single (certify (u:=76) (v:=5) (P:=131) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19603) (v:=1287) (P:=131) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=234)
            (single (certify (u:=1072400673) (v:=70255304) (P:=131) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5201) (v:=340) (P:=132) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=239)
        (merge (c:=237)
          (merge (c:=236)
            (single (certify (u:=46) (v:=3) (P:=132) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=561799) (v:=36570) (P:=132) (bnd:=365) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=238)
            (single (certify (u:=228151) (v:=14820) (P:=143) (bnd:=368) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=11663) (v:=756) (P:=143) (bnd:=368) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=241)
          (merge (c:=240)
            (single (certify (u:=6195120) (v:=400729) (P:=143) (bnd:=368) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=31) (v:=2) (P:=143) (bnd:=368) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=242)
            (single (certify (u:=10085143557001249) (v:=649641205044600) (P:=144) (bnd:=368) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19601) (v:=1260) (P:=147) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=251)
      (merge (c:=247)
        (merge (c:=245)
          (merge (c:=244)
            (single (certify (u:=70226) (v:=4505) (P:=158) (bnd:=372) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1766319049) (v:=113076990) (P:=171) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=246)
            (single (certify (u:=51841) (v:=3312) (P:=187) (bnd:=378) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=88805) (v:=5662) (P:=205) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=249)
          (merge (c:=248)
            (single (certify (u:=85292) (v:=5427) (P:=228) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=63) (v:=4) (P:=256) (bnd:=391) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=250)
            (single (certify (u:=8553815) (v:=542076) (P:=293) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=39480499) (v:=2496966) (P:=342) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=255)
        (merge (c:=253)
          (merge (c:=252)
            (single (certify (u:=3674890) (v:=231957) (P:=410) (bnd:=409) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=127) (v:=8) (P:=512) (bnd:=418) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=254)
            (single (certify (u:=3222617399) (v:=202604220) (P:=683) (bnd:=429) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=255) (v:=16) (P:=1024) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=257)
          (merge (c:=256)
            (single (certify (u:=16) (v:=1) (P:=2048) (bnd:=472) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=16) (v:=0) (P:=147) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=258)
            (single (certify (u:=513) (v:=32) (P:=147) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=257) (v:=16) (P:=147) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block259 : Block 259 290 :=
  (merge (c:=274)
    (merge (c:=266)
      (merge (c:=262)
        (merge (c:=260)
          (single (certify (u:=847225) (v:=52644) (P:=148) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=261)
            (single (certify (u:=129) (v:=8) (P:=148) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=192119201) (v:=11891880) (P:=148) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=264)
          (merge (c:=263)
            (single (certify (u:=104980517) (v:=6485718) (P:=148) (bnd:=369) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=139128) (v:=8579) (P:=149) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=265)
            (single (certify (u:=65) (v:=4) (P:=149) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=73738369) (v:=4529712) (P:=149) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=270)
        (merge (c:=268)
          (merge (c:=267)
            (single (certify (u:=685) (v:=42) (P:=149) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2402) (v:=147) (P:=150) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=269)
            (single (certify (u:=4771081927) (v:=291440214) (P:=150) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13449) (v:=820) (P:=150) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=272)
          (merge (c:=271)
            (single (certify (u:=5291) (v:=322) (P:=150) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=115974983600) (v:=7044978537) (P:=151) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=273)
            (single (certify (u:=33) (v:=2) (P:=151) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=727) (v:=44) (P:=151) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=282)
      (merge (c:=278)
        (merge (c:=276)
          (merge (c:=275)
            (single (certify (u:=3959299) (v:=239190) (P:=151) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=199) (v:=12) (P:=152) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=277)
            (single (certify (u:=7775) (v:=468) (P:=152) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=159150073798980475849) (v:=9562401173878027020) (P:=152) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=280)
          (merge (c:=279)
            (single (certify (u:=2501) (v:=150) (P:=152) (bnd:=370) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1520) (v:=91) (P:=153) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=281)
            (single (certify (u:=251) (v:=15) (P:=153) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2262200630049) (v:=134951575480) (P:=153) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=286)
        (merge (c:=284)
          (merge (c:=283)
            (single (certify (u:=2351) (v:=140) (P:=153) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=138274082) (v:=8219541) (P:=154) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=285)
            (single (certify (u:=24220799) (v:=1437240) (P:=154) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2431) (v:=144) (P:=154) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=288)
          (merge (c:=287)
            (single (certify (u:=561835) (v:=33222) (P:=154) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=288) (v:=17) (P:=155) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=289)
            (single (certify (u:=17) (v:=1) (P:=155) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=17) (v:=0) (P:=155) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block290 : Block 290 322 :=
  (merge (c:=306)
    (merge (c:=298)
      (merge (c:=294)
        (merge (c:=292)
          (merge (c:=291)
            (single (certify (u:=579) (v:=34) (P:=155) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=290) (v:=17) (P:=156) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=293)
            (single (certify (u:=2281249) (v:=133500) (P:=156) (bnd:=371) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12320649) (v:=719780) (P:=167) (bnd:=374) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=296)
          (merge (c:=295)
            (single (certify (u:=4801) (v:=280) (P:=168) (bnd:=374) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2024999) (v:=117900) (P:=168) (bnd:=374) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=297)
            (single (certify (u:=3699) (v:=215) (P:=168) (bnd:=374) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=48599) (v:=2820) (P:=168) (bnd:=374) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=302)
        (merge (c:=300)
          (merge (c:=299)
            (single (certify (u:=335473872499) (v:=19433479650) (P:=169) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=415) (v:=24) (P:=169) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=301)
            (single (certify (u:=1351) (v:=78) (P:=169) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5883392537695) (v:=339113108232) (P:=170) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=304)
          (merge (c:=303)
            (single (certify (u:=4276623) (v:=246092) (P:=170) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2524) (v:=145) (P:=170) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=305)
            (single (certify (u:=57799) (v:=3315) (P:=170) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=489) (v:=28) (P:=171) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=314)
      (merge (c:=310)
        (merge (c:=308)
          (merge (c:=307)
            (single (certify (u:=35) (v:=2) (P:=171) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=88529282) (v:=5052633) (P:=171) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=309)
            (single (certify (u:=351) (v:=20) (P:=172) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=64202725495) (v:=3652365444) (P:=172) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=312)
          (merge (c:=311)
            (single (certify (u:=848719) (v:=48204) (P:=172) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=16883880) (v:=957397) (P:=172) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=313)
            (single (certify (u:=53) (v:=3) (P:=173) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=32188120829134849) (v:=1819380158564160) (P:=173) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=318)
        (merge (c:=316)
          (merge (c:=315)
            (single (certify (u:=392499) (v:=22150) (P:=173) (bnd:=375) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=71) (v:=4) (P:=174) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=317)
            (single (certify (u:=12799) (v:=720) (P:=174) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=248678907849) (v:=13967198980) (P:=174) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=320)
          (merge (c:=319)
            (single (certify (u:=107) (v:=6) (P:=175) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12901780) (v:=722361) (P:=175) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=321)
            (single (certify (u:=161) (v:=9) (P:=175) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=215) (v:=12) (P:=175) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block322 : Block 322 354 :=
  (merge (c:=338)
    (merge (c:=330)
      (merge (c:=326)
        (merge (c:=324)
          (merge (c:=323)
            (single (certify (u:=323) (v:=18) (P:=176) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=18) (v:=1) (P:=176) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=325)
            (single (certify (u:=18) (v:=0) (P:=176) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=649) (v:=36) (P:=177) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=328)
          (merge (c:=327)
            (single (certify (u:=325) (v:=18) (P:=177) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=217) (v:=12) (P:=177) (bnd:=376) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=329)
            (single (certify (u:=163) (v:=9) (P:=178) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2376415) (v:=131016) (P:=178) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=334)
        (merge (c:=332)
          (merge (c:=331)
            (single (certify (u:=109) (v:=6) (P:=178) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2785589801443970) (v:=153109862634573) (P:=179) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=333)
            (single (certify (u:=13447) (v:=738) (P:=179) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=73) (v:=4) (P:=179) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=336)
          (merge (c:=335)
            (single (certify (u:=63804373719695) (v:=3491219999244) (P:=180) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=604) (v:=33) (P:=180) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=337)
            (single (certify (u:=55) (v:=3) (P:=180) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2063810353129713793) (v:=112422913565764752) (P:=181) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=346)
      (merge (c:=342)
        (merge (c:=340)
          (merge (c:=339)
            (single (certify (u:=114243) (v:=6214) (P:=181) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=97970) (v:=5321) (P:=181) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=341)
            (single (certify (u:=285769) (v:=15498) (P:=181) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10626551) (v:=575460) (P:=182) (bnd:=377) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=344)
          (merge (c:=343)
            (single (certify (u:=37) (v:=2) (P:=194) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=130576328) (v:=7050459) (P:=194) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=345)
            (single (certify (u:=10405) (v:=561) (P:=195) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6761) (v:=364) (P:=195) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=350)
        (merge (c:=348)
          (merge (c:=347)
            (single (certify (u:=17299) (v:=930) (P:=195) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=641602) (v:=34443) (P:=196) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=349)
            (single (certify (u:=1567) (v:=84) (P:=196) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=169648201) (v:=9081060) (P:=197) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=352)
          (merge (c:=351)
            (single (certify (u:=449) (v:=24) (P:=197) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=62425) (v:=3332) (P:=197) (bnd:=380) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=353)
            (single (certify (u:=77617) (v:=4137) (P:=198) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10157115393) (v:=540608704) (P:=198) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block354 : Block 354 386 :=
  (merge (c:=370)
    (merge (c:=362)
      (merge (c:=358)
        (merge (c:=356)
          (merge (c:=355)
            (single (certify (u:=258065) (v:=13716) (P:=198) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=954809) (v:=50676) (P:=199) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=357)
            (single (certify (u:=500001) (v:=26500) (P:=199) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3401) (v:=180) (P:=199) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=360)
          (merge (c:=359)
            (single (certify (u:=176579805797) (v:=9332532726) (P:=200) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=360) (v:=19) (P:=200) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=361)
            (single (certify (u:=19) (v:=1) (P:=200) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19) (v:=0) (P:=201) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=366)
        (merge (c:=364)
          (merge (c:=363)
            (single (certify (u:=723) (v:=38) (P:=201) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=362) (v:=19) (P:=202) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=365)
            (single (certify (u:=4954951) (v:=259710) (P:=202) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=23915529) (v:=1251796) (P:=202) (bnd:=381) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=368)
          (merge (c:=367)
            (single (certify (u:=907925) (v:=47458) (P:=203) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19019995568) (v:=992835687) (P:=203) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=369)
            (single (certify (u:=1151) (v:=60) (P:=204) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8396801) (v:=437120) (P:=204) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=378)
      (merge (c:=374)
        (merge (c:=372)
          (merge (c:=371)
            (single (certify (u:=213859) (v:=11118) (P:=204) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1695) (v:=88) (P:=205) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=373)
            (single (certify (u:=12151) (v:=630) (P:=205) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=52387849) (v:=2712540) (P:=205) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=376)
          (merge (c:=375)
            (single (certify (u:=3365) (v:=174) (P:=206) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=15124) (v:=781) (P:=206) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=377)
            (single (certify (u:=2143295) (v:=110532) (P:=207) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=233) (v:=12) (P:=207) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=382)
        (merge (c:=380)
          (merge (c:=379)
            (single (certify (u:=8749) (v:=450) (P:=207) (bnd:=382) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12941197220540690) (v:=664744650125541) (P:=208) (bnd:=383) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=381)
            (single (certify (u:=39) (v:=2) (P:=208) (bnd:=383) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1015) (v:=52) (P:=209) (bnd:=383) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=384)
          (merge (c:=383)
            (single (certify (u:=164998439999) (v:=8442054600) (P:=209) (bnd:=383) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=18768) (v:=959) (P:=209) (bnd:=383) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=385)
            (single (certify (u:=4801) (v:=245) (P:=222) (bnd:=385) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=95831) (v:=4884) (P:=223) (bnd:=385) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block386 : Block 386 418 :=
  (merge (c:=402)
    (merge (c:=394)
      (merge (c:=390)
        (merge (c:=388)
          (merge (c:=387)
            (single (certify (u:=111555) (v:=5678) (P:=223) (bnd:=385) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3482) (v:=177) (P:=224) (bnd:=385) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=389)
            (single (certify (u:=62809633) (v:=3188676) (P:=224) (bnd:=385) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3287049) (v:=166660) (P:=225) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=392)
          (merge (c:=391)
            (single (certify (u:=79) (v:=4) (P:=225) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7338680) (v:=371133) (P:=225) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=393)
            (single (certify (u:=99) (v:=5) (P:=226) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=46437143) (v:=2342444) (P:=226) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=398)
        (merge (c:=396)
          (merge (c:=395)
            (single (certify (u:=312086396361222451) (v:=15722685507826110) (P:=227) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=159) (v:=8) (P:=227) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=397)
            (single (certify (u:=199) (v:=10) (P:=228) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=838721786045180184649) (v:=42094239791738433660) (P:=228) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=400)
          (merge (c:=399)
            (single (certify (u:=399) (v:=20) (P:=229) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=20) (v:=1) (P:=229) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=401)
            (single (certify (u:=20) (v:=0) (P:=229) (bnd:=386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=801) (v:=40) (P:=230) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=410)
      (merge (c:=406)
        (merge (c:=404)
          (merge (c:=403)
            (single (certify (u:=401) (v:=20) (P:=230) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=669878) (v:=33369) (P:=231) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=405)
            (single (certify (u:=201) (v:=10) (P:=231) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=161) (v:=8) (P:=232) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=408)
          (merge (c:=407)
            (single (certify (u:=59468095) (v:=2951352) (P:=232) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2663) (v:=132) (P:=233) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=409)
            (single (certify (u:=101) (v:=5) (P:=233) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=25052977273092427986049) (v:=1238789998647218582160) (P:=234) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=414)
        (merge (c:=412)
          (merge (c:=411)
            (single (certify (u:=81) (v:=4) (P:=234) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=49730) (v:=2453) (P:=235) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=413)
            (single (certify (u:=103537981567) (v:=5100950232) (P:=235) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=113399) (v:=5580) (P:=235) (bnd:=387) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=416)
          (merge (c:=415)
            (single (certify (u:=24335) (v:=1196) (P:=236) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=18412804) (v:=903849) (P:=236) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=417)
            (single (certify (u:=5201) (v:=255) (P:=237) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=85322647) (v:=4178268) (P:=237) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block418 : Block 418 450 :=
  (merge (c:=434)
    (merge (c:=426)
      (merge (c:=422)
        (merge (c:=420)
          (merge (c:=419)
            (single (certify (u:=33857) (v:=1656) (P:=238) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=270174970) (v:=13198911) (P:=238) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=421)
            (single (certify (u:=41) (v:=2) (P:=239) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3879474045914926879468217167061449) (v:=189073995951839020880499780706260) (P:=239) (bnd:=388) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=424)
          (merge (c:=423)
            (single (certify (u:=7022501) (v:=341850) (P:=253) (bnd:=390) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4607) (v:=224) (P:=254) (bnd:=390) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=425)
            (single (certify (u:=32080051) (v:=1557945) (P:=254) (bnd:=390) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=143649) (v:=6968) (P:=255) (bnd:=391) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=430)
        (merge (c:=428)
          (merge (c:=427)
            (single (certify (u:=88751) (v:=4300) (P:=255) (bnd:=391) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=62) (v:=3) (P:=260) (bnd:=391) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=429)
            (single (certify (u:=1850887) (v:=89466) (P:=269) (bnd:=393) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1524095) (v:=73584) (P:=279) (bnd:=394) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=432)
          (merge (c:=431)
            (single (certify (u:=2862251) (v:=138030) (P:=290) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=151560720) (v:=7300423) (P:=303) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=433)
            (single (certify (u:=1351) (v:=65) (P:=316) (bnd:=399) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=104564907854286695713) (v:=5025068784834899736) (P:=330) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=442)
      (merge (c:=438)
        (merge (c:=436)
          (merge (c:=435)
            (single (certify (u:=125) (v:=6) (P:=345) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=146) (v:=7) (P:=363) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=437)
            (single (certify (u:=158070671986249) (v:=7570212227550) (P:=382) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4599) (v:=220) (P:=403) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=440)
          (merge (c:=439)
            (single (certify (u:=293) (v:=14) (P:=426) (bnd:=411) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=440) (v:=21) (P:=452) (bnd:=413) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=441)
            (single (certify (u:=21) (v:=1) (P:=482) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=21) (v:=0) (P:=517) (bnd:=418) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=446)
        (merge (c:=444)
          (merge (c:=443)
            (single (certify (u:=883) (v:=42) (P:=556) (bnd:=421) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=442) (v:=21) (P:=602) (bnd:=424) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=445)
            (single (certify (u:=295) (v:=14) (P:=656) (bnd:=427) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=43468489) (v:=2060604) (P:=721) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=448)
          (merge (c:=447)
            (single (certify (u:=110166015) (v:=5216512) (P:=800) (bnd:=435) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=148) (v:=7) (P:=898) (bnd:=440) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=449)
            (single (certify (u:=127) (v:=6) (P:=1024) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=71798771299708449) (v:=3388393513402120) (P:=1192) (bnd:=451) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block450 : Block 450 482 :=
  (merge (c:=466)
    (merge (c:=458)
      (merge (c:=454)
        (merge (c:=452)
          (merge (c:=451)
            (single (certify (u:=19601) (v:=924) (P:=1425) (bnd:=458) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=46471490) (v:=2188257) (P:=1772) (bnd:=466) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=453)
            (single (certify (u:=1204353) (v:=56648) (P:=2341) (bnd:=477) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1653751) (v:=77700) (P:=3450) (bnd:=492) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=456)
          (merge (c:=455)
            (single (certify (u:=16916040084175685) (v:=793909098494766) (P:=6554) (bnd:=517) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=64) (v:=3) (P:=65536) (bnd:=607) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=457)
            (single (certify (u:=1025) (v:=48) (P:=286) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6983244756398928218113) (v:=326662411570389853632) (P:=287) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=462)
        (merge (c:=460)
          (merge (c:=459)
            (single (certify (u:=22899) (v:=1070) (P:=288) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=499850) (v:=23331) (P:=288) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=461)
            (single (certify (u:=2535751) (v:=118230) (P:=289) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1182351890184201) (v:=55067617520620) (P:=289) (bnd:=395) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=464)
          (merge (c:=463)
            (single (certify (u:=43) (v:=2) (P:=290) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=247512720456368) (v:=11502891625161) (P:=291) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=465)
            (single (certify (u:=9801) (v:=455) (P:=291) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=15871) (v:=736) (P:=292) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=474)
      (merge (c:=470)
        (merge (c:=468)
          (merge (c:=467)
            (single (certify (u:=938319425) (v:=43466808) (P:=293) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1625626) (v:=75225) (P:=293) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=469)
            (single (certify (u:=649) (v:=30) (P:=294) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=137215) (v:=6336) (P:=295) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=472)
          (merge (c:=471)
            (single (certify (u:=1691) (v:=78) (P:=295) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7838695) (v:=361188) (P:=296) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=473)
            (single (certify (u:=306917) (v:=14127) (P:=297) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=87) (v:=4) (P:=297) (bnd:=396) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=478)
        (merge (c:=476)
          (merge (c:=475)
            (single (certify (u:=193549) (v:=8890) (P:=298) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=57799) (v:=2652) (P:=299) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=477)
            (single (certify (u:=28799) (v:=1320) (P:=299) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8777860001) (v:=401910600) (P:=300) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=480)
          (merge (c:=479)
            (single (certify (u:=1617319577991743) (v:=73974475657896) (P:=301) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2989440) (v:=136591) (P:=301) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=481)
            (single (certify (u:=241) (v:=11) (P:=302) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1859131879201) (v:=84769117080) (P:=303) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block482 : Block 482 514 :=
  (merge (c:=498)
    (merge (c:=490)
      (merge (c:=486)
        (merge (c:=484)
          (merge (c:=483)
            (single (certify (u:=483) (v:=22) (P:=303) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=22) (v:=1) (P:=304) (bnd:=397) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=485)
            (single (certify (u:=22) (v:=0) (P:=305) (bnd:=398) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=969) (v:=44) (P:=305) (bnd:=398) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=488)
          (merge (c:=487)
            (single (certify (u:=485) (v:=22) (P:=321) (bnd:=399) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=51906073840568) (v:=2352088722477) (P:=322) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=489)
            (single (certify (u:=243) (v:=11) (P:=323) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7592629975) (v:=343350596) (P:=323) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=494)
        (merge (c:=492)
          (merge (c:=491)
            (single (certify (u:=1039681) (v:=46968) (P:=324) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=93628044170) (v:=4225374483) (P:=325) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=493)
            (single (certify (u:=29767) (v:=1342) (P:=326) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=935662752649) (v:=42140131020) (P:=326) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=496)
          (merge (c:=495)
            (single (certify (u:=73035) (v:=3286) (P:=327) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=89) (v:=4) (P:=328) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=497)
            (single (certify (u:=4620799) (v:=207480) (P:=329) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1201887) (v:=53912) (P:=329) (bnd:=400) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=506)
      (merge (c:=502)
        (merge (c:=500)
          (merge (c:=499)
            (single (certify (u:=179777) (v:=8056) (P:=330) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4490) (v:=201) (P:=331) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=501)
            (single (certify (u:=930249) (v:=41602) (P:=332) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=11242731902975) (v:=502288218432) (P:=332) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=504)
          (merge (c:=503)
            (single (certify (u:=3832352837) (v:=171046278) (P:=333) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24648) (v:=1099) (P:=334) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=505)
            (single (certify (u:=449) (v:=20) (P:=335) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=809) (v:=36) (P:=336) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=510)
        (merge (c:=508)
          (merge (c:=507)
            (single (certify (u:=45) (v:=2) (P:=336) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1351) (v:=60) (P:=337) (bnd:=401) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=509)
            (single (certify (u:=44757606858751) (v:=1985797689600) (P:=338) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=313201220822405001) (v:=13882400040814700) (P:=339) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=512)
          (merge (c:=511)
            (single (certify (u:=271) (v:=12) (P:=340) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4188548960) (v:=185290497) (P:=340) (bnd:=402) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=513)
            (single (certify (u:=665857) (v:=29427) (P:=357) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13771351) (v:=608020) (P:=358) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block514 : Block 514 545 :=
  (merge (c:=529)
    (merge (c:=521)
      (merge (c:=517)
        (merge (c:=515)
          (single (certify (u:=4625) (v:=204) (P:=359) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=516)
            (single (certify (u:=17406) (v:=767) (P:=360) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=16855) (v:=742) (P:=361) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=519)
          (merge (c:=518)
            (single (certify (u:=590968985399) (v:=25990786260) (P:=361) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2367) (v:=104) (P:=362) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=520)
            (single (certify (u:=14851876) (v:=651925) (P:=363) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6499) (v:=285) (P:=364) (bnd:=404) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=525)
        (merge (c:=523)
          (merge (c:=522)
            (single (certify (u:=32961431500035201) (v:=1444066532654320) (P:=365) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19603) (v:=858) (P:=366) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=524)
            (single (certify (u:=81810300626) (v:=3577314675) (P:=367) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=225144199) (v:=9835470) (P:=368) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=527)
          (merge (c:=526)
            (single (certify (u:=6049) (v:=264) (P:=369) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=84056091546952933775) (v:=3665019757324295532) (P:=369) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=528)
            (single (certify (u:=528) (v:=23) (P:=370) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=23) (v:=1) (P:=371) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=537)
      (merge (c:=533)
        (merge (c:=531)
          (merge (c:=530)
            (single (certify (u:=23) (v:=0) (P:=372) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1059) (v:=46) (P:=373) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=532)
            (single (certify (u:=530) (v:=23) (P:=374) (bnd:=405) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2588599) (v:=112230) (P:=375) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=535)
          (merge (c:=534)
            (single (certify (u:=74859849) (v:=3242540) (P:=376) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3678725) (v:=159194) (P:=377) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=536)
            (single (certify (u:=1618804) (v:=69987) (P:=378) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=145925) (v:=6303) (P:=379) (bnd:=406) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=541)
        (merge (c:=539)
          (merge (c:=538)
            (single (certify (u:=192349463) (v:=8300492) (P:=396) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9536081203) (v:=411129654) (P:=397) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=540)
            (single (certify (u:=3970) (v:=171) (P:=398) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=119071) (v:=5124) (P:=399) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=543)
          (merge (c:=542)
            (single (certify (u:=3707453360023867028800645599667005001) (v:=159395869721270110077187138775196900) (P:=400) (bnd:=408) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4293183) (v:=184408) (P:=407) (bnd:=409) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=544)
            (single (certify (u:=669337) (v:=28724) (P:=419) (bnd:=410) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2449) (v:=105) (P:=432) (bnd:=411) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block545 : Block 545 577 :=
  (merge (c:=561)
    (merge (c:=553)
      (merge (c:=549)
        (merge (c:=547)
          (merge (c:=546)
            (single (certify (u:=1961) (v:=84) (P:=446) (bnd:=412) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=701) (v:=30) (P:=461) (bnd:=414) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=548)
            (single (certify (u:=160177601264642) (v:=6848699678673) (P:=477) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6083073) (v:=259856) (P:=494) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=551)
          (merge (c:=550)
            (single (certify (u:=1766319049) (v:=75384660) (P:=512) (bnd:=418) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=30580901) (v:=1303974) (P:=532) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=552)
            (single (certify (u:=8380) (v:=357) (P:=553) (bnd:=421) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=47) (v:=2) (P:=576) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=557)
        (merge (c:=555)
          (merge (c:=554)
            (single (certify (u:=624635837407) (v:=26562217704) (P:=602) (bnd:=424) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=60756099699) (v:=2581279330) (P:=629) (bnd:=426) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=556)
            (single (certify (u:=1814) (v:=77) (P:=659) (bnd:=428) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12032115501124999) (v:=510275358434250) (P:=692) (bnd:=429) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=559)
          (merge (c:=558)
            (single (certify (u:=27849) (v:=1180) (P:=728) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7937) (v:=336) (P:=768) (bnd:=433) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=560)
            (single (certify (u:=506568295) (v:=21425556) (P:=814) (bnd:=436) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=71) (v:=3) (P:=864) (bnd:=438) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=569)
      (merge (c:=565)
        (merge (c:=563)
          (merge (c:=562)
            (single (certify (u:=522785) (v:=22072) (P:=922) (bnd:=441) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=220938497) (v:=9319728) (P:=988) (bnd:=443) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=564)
            (single (certify (u:=68122) (v:=2871) (P:=1064) (bnd:=446) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=95) (v:=4) (P:=1152) (bnd:=449) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=567)
          (merge (c:=566)
            (single (certify (u:=435259412378569) (v:=18311501103948) (P:=1257) (bnd:=453) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=95609285) (v:=4018758) (P:=1383) (bnd:=456) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=568)
            (single (certify (u:=2024) (v:=85) (P:=1536) (bnd:=460) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=143) (v:=6) (P:=1728) (bnd:=465) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=573)
        (merge (c:=571)
          (merge (c:=570)
            (single (certify (u:=16760473211643448449) (v:=702635588524014320) (P:=1975) (bnd:=470) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=191) (v:=8) (P:=2304) (bnd:=476) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=572)
            (single (certify (u:=181124355061630786130) (v:=7579818350628982587) (P:=2765) (bnd:=483) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=287) (v:=12) (P:=3456) (bnd:=492) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=575)
          (merge (c:=574)
            (single (certify (u:=383) (v:=16) (P:=4608) (bnd:=503) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=575) (v:=24) (P:=6912) (bnd:=519) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=576)
            (single (certify (u:=24) (v:=1) (P:=13824) (bnd:=546) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24) (v:=0) (P:=457) (bnd:=413) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block577 : Block 577 609 :=
  (merge (c:=593)
    (merge (c:=585)
      (merge (c:=581)
        (merge (c:=579)
          (merge (c:=578)
            (single (certify (u:=1153) (v:=48) (P:=459) (bnd:=413) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=577) (v:=24) (P:=460) (bnd:=414) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=580)
            (single (certify (u:=385) (v:=16) (P:=479) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=289) (v:=12) (P:=481) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=583)
          (merge (c:=582)
            (single (certify (u:=152071153975) (v:=6308974548) (P:=482) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=193) (v:=8) (P:=483) (bnd:=415) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=584)
            (single (certify (u:=8429543) (v:=349116) (P:=485) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=145) (v:=6) (P:=486) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=589)
        (merge (c:=587)
          (merge (c:=586)
            (single (certify (u:=33281) (v:=1376) (P:=487) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=33867877212256207699) (v:=1399069112058008310) (P:=489) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=588)
            (single (certify (u:=1907162) (v:=78717) (P:=490) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=97) (v:=4) (P:=491) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=591)
          (merge (c:=590)
            (single (certify (u:=41423166067036218751) (v:=1706811823063746000) (P:=493) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5781) (v:=238) (P:=494) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=592)
            (single (certify (u:=165676) (v:=6815) (P:=496) (bnd:=416) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=73) (v:=3) (P:=497) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=601)
      (merge (c:=597)
        (merge (c:=595)
          (merge (c:=594)
            (single (certify (u:=721517598849) (v:=29629176560) (P:=499) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1098305) (v:=45064) (P:=500) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=596)
            (single (certify (u:=18514) (v:=759) (P:=501) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=25801741449) (v:=1056880510) (P:=503) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=599)
          (merge (c:=598)
            (single (certify (u:=463287093751) (v:=18961078500) (P:=504) (bnd:=417) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1574351) (v:=64380) (P:=525) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=600)
            (single (certify (u:=24686379794520) (v:=1008658133851) (P:=526) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=49) (v:=2) (P:=528) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=605)
        (merge (c:=603)
          (merge (c:=602)
            (single (certify (u:=38902815462492318420311478049) (v:=1586878942101888360258625080) (P:=529) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=687) (v:=28) (P:=531) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=604)
            (single (certify (u:=48842) (v:=1989) (P:=532) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5972991296311683199) (v:=243037569063951720) (P:=534) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=607)
          (merge (c:=606)
            (single (certify (u:=930249) (v:=37820) (P:=535) (bnd:=419) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=42187499) (v:=1713750) (P:=537) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=608)
            (single (certify (u:=164076033968) (v:=6659640783) (P:=539) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2737) (v:=111) (P:=540) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block609 : Block 609 641 :=
  (merge (c:=625)
    (merge (c:=617)
      (merge (c:=613)
        (merge (c:=611)
          (merge (c:=610)
            (single (certify (u:=605695) (v:=24544) (P:=542) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10323982819) (v:=418005846) (P:=543) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=612)
            (single (certify (u:=236926) (v:=9585) (P:=545) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2177) (v:=88) (P:=547) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=615)
          (merge (c:=614)
            (single (certify (u:=464018873584078278910994299849) (v:=18741545784831997880308784340) (P:=548) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=348291186245) (v:=14055888354) (P:=550) (bnd:=420) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=616)
            (single (certify (u:=124) (v:=5) (P:=571) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=21295) (v:=858) (P:=573) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=621)
        (merge (c:=619)
          (merge (c:=618)
            (single (certify (u:=3363593612801313) (v:=135413180018248) (P:=575) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10093) (v:=406) (P:=576) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=620)
            (single (certify (u:=517213510553282930) (v:=20788566180548739) (P:=578) (bnd:=422) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=249) (v:=10) (P:=594) (bnd:=423) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=623)
          (merge (c:=622)
            (single (certify (u:=7775) (v:=312) (P:=611) (bnd:=425) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13804370063) (v:=553504812) (P:=629) (bnd:=426) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=624)
            (single (certify (u:=624) (v:=25) (P:=649) (bnd:=427) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=25) (v:=1) (P:=669) (bnd:=428) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=633)
      (merge (c:=629)
        (merge (c:=627)
          (merge (c:=626)
            (single (certify (u:=25) (v:=0) (P:=691) (bnd:=429) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1251) (v:=50) (P:=715) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=628)
            (single (certify (u:=626) (v:=25) (P:=740) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=46698728731849) (v:=1863482146110) (P:=767) (bnd:=433) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=631)
          (merge (c:=630)
            (single (certify (u:=123245001) (v:=4914100) (P:=796) (bnd:=435) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=251) (v:=10) (P:=827) (bnd:=436) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=632)
            (single (certify (u:=48961575312998650035560) (v:=1949129537575151036427) (P:=861) (bnd:=438) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7743) (v:=308) (P:=898) (bnd:=440) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=637)
        (merge (c:=635)
          (merge (c:=634)
            (single (certify (u:=440772247) (v:=17519124) (P:=938) (bnd:=441) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8711856945587257031251) (v:=345992039259400361250) (P:=982) (bnd:=443) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=636)
            (single (certify (u:=126) (v:=5) (P:=1031) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3505951) (v:=139020) (P:=1084) (bnd:=447) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=639)
          (merge (c:=638)
            (single (certify (u:=1419278889601) (v:=56233877040) (P:=1143) (bnd:=449) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=42283) (v:=1674) (P:=1209) (bnd:=451) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=640)
            (single (certify (u:=24220799) (v:=958160) (P:=1282) (bnd:=453) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1039681) (v:=41097) (P:=1366) (bnd:=456) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block641 : Block 641 673 :=
  (merge (c:=657)
    (merge (c:=649)
      (merge (c:=645)
        (merge (c:=643)
          (merge (c:=642)
            (single (certify (u:=2609429220845977814049) (v:=103066257550962737720) (P:=1461) (bnd:=459) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5777) (v:=228) (P:=1570) (bnd:=461) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=644)
            (single (certify (u:=1988960193026) (v:=78436933185) (P:=1697) (bnd:=464) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=11775) (v:=464) (P:=1847) (bnd:=468) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=647)
          (merge (c:=646)
            (single (certify (u:=1024001) (v:=40320) (P:=2025) (bnd:=471) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=305) (v:=12) (P:=2241) (bnd:=475) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=648)
            (single (certify (u:=120187368) (v:=4725053) (P:=2509) (bnd:=480) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19601) (v:=770) (P:=2850) (bnd:=485) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=653)
        (merge (c:=651)
          (merge (c:=650)
            (single (certify (u:=1123593226162199) (v:=44104892095380) (P:=3298) (bnd:=490) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=51) (v:=2) (P:=3913) (bnd:=497) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=652)
            (single (certify (u:=1735) (v:=68) (P:=4810) (bnd:=505) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8212499464321351) (v:=321626301297510) (P:=6242) (bnd:=515) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=655)
          (merge (c:=654)
            (single (certify (u:=10499986568677299849) (v:=410896226494013260) (P:=8887) (bnd:=529) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8915765) (v:=348634) (P:=15421) (bnd:=550) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=656)
            (single (certify (u:=737709209) (v:=28824684) (P:=58255) (bnd:=602) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2049) (v:=80) (P:=695) (bnd:=430) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=665)
      (merge (c:=661)
        (merge (c:=659)
          (merge (c:=658)
            (single (certify (u:=2281249) (v:=89000) (P:=697) (bnd:=430) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1693) (v:=66) (P:=700) (bnd:=430) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=660)
            (single (certify (u:=5930) (v:=231) (P:=724) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1079) (v:=42) (P:=726) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=663)
          (merge (c:=662)
            (single (certify (u:=16421658242965910275055840472270471049) (v:=638728478116949861246791167518480580) (P:=729) (bnd:=431) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1718102501) (v:=66775950) (P:=731) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=664)
            (single (certify (u:=103) (v:=4) (P:=734) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1700902565) (v:=66007821) (P:=736) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=669)
        (merge (c:=667)
          (merge (c:=666)
            (single (certify (u:=13719) (v:=532) (P:=739) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=27365201) (v:=1060380) (P:=741) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=668)
            (single (certify (u:=107119097) (v:=4147668) (P:=744) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=56447) (v:=2184) (P:=747) (bnd:=432) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=671)
          (merge (c:=670)
            (single (certify (u:=14226117859054135) (v:=550013492618436) (P:=749) (bnd:=433) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5791211) (v:=223734) (P:=752) (bnd:=433) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=672)
            (single (certify (u:=58620) (v:=2263) (P:=777) (bnd:=434) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=337) (v:=13) (P:=780) (bnd:=434) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block673 : Block 673 705 :=
  (merge (c:=689)
    (merge (c:=681)
      (merge (c:=677)
        (merge (c:=675)
          (merge (c:=674)
            (single (certify (u:=4765506835465395993032041249) (v:=183696788896587421699032600) (P:=783) (bnd:=434) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=675) (v:=26) (P:=785) (bnd:=434) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=676)
            (single (certify (u:=26) (v:=1) (P:=788) (bnd:=434) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=26) (v:=0) (P:=811) (bnd:=436) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=679)
          (merge (c:=678)
            (single (certify (u:=1353) (v:=52) (P:=834) (bnd:=437) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=677) (v:=26) (P:=860) (bnd:=438) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=680)
            (single (certify (u:=17792625320) (v:=682818291) (P:=886) (bnd:=439) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=339) (v:=13) (P:=915) (bnd:=440) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=685)
        (merge (c:=683)
          (merge (c:=682)
            (single (certify (u:=10743166003415) (v:=411679015748) (P:=945) (bnd:=442) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1197901) (v:=45870) (P:=978) (bnd:=443) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=684)
            (single (certify (u:=170067682) (v:=6507459) (P:=1012) (bnd:=444) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=57799) (v:=2210) (P:=1050) (bnd:=446) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=687)
          (merge (c:=686)
            (single (certify (u:=95592800063517769) (v:=3652413145693884) (P:=1090) (bnd:=447) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10850138895) (v:=414260228) (P:=1133) (bnd:=449) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=688)
            (single (certify (u:=165337) (v:=6308) (P:=1180) (bnd:=450) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24248647) (v:=924471) (P:=1231) (bnd:=452) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=697)
      (merge (c:=693)
        (merge (c:=691)
          (merge (c:=690)
            (single (certify (u:=105) (v:=4) (P:=1287) (bnd:=454) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1471) (v:=56) (P:=1348) (bnd:=455) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=692)
            (single (certify (u:=31138100617500578690) (v:=1184549173291009383) (P:=1415) (bnd:=457) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2499849) (v:=95030) (P:=1489) (bnd:=459) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=695)
          (merge (c:=694)
            (single (certify (u:=246401) (v:=9360) (P:=1571) (bnd:=461) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=38782105445014642382885) (v:=1472148590903997672114) (P:=1663) (bnd:=464) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=696)
            (single (certify (u:=33639) (v:=1276) (P:=1766) (bnd:=466) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1451) (v:=55) (P:=1883) (bnd:=468) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=701)
        (merge (c:=699)
          (merge (c:=698)
            (single (certify (u:=34849) (v:=1320) (P:=2016) (bnd:=471) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=51999603) (v:=1968214) (P:=2170) (bnd:=474) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=700)
            (single (certify (u:=2271050) (v:=85899) (P:=2349) (bnd:=477) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8193151) (v:=309672) (P:=2560) (bnd:=480) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=703)
          (merge (c:=702)
            (single (certify (u:=277631049) (v:=10485980) (P:=2814) (bnd:=484) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=53) (v:=2) (P:=3122) (bnd:=488) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=704)
            (single (certify (u:=1159172) (v:=43719) (P:=3507) (bnd:=493) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=79201) (v:=2985) (P:=4000) (bnd:=498) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block705 : Block 705 737 :=
  (merge (c:=721)
    (merge (c:=713)
      (merge (c:=709)
        (merge (c:=707)
          (merge (c:=706)
            (single (certify (u:=237161) (v:=8932) (P:=4655) (bnd:=504) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=34595) (v:=1302) (P:=5566) (bnd:=511) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=708)
            (single (certify (u:=2526) (v:=95) (P:=6919) (bnd:=519) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=62423) (v:=2346) (P:=9143) (bnd:=530) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=711)
          (merge (c:=710)
            (single (certify (u:=665782673992201) (v:=25003993164540) (P:=13474) (bnd:=545) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1279) (v:=48) (P:=25600) (bnd:=570) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=712)
            (single (certify (u:=80) (v:=3) (P:=256000) (bnd:=660) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1601) (v:=60) (P:=983) (bnd:=443) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=717)
        (merge (c:=715)
          (merge (c:=714)
            (single (certify (u:=5286367) (v:=197976) (P:=987) (bnd:=443) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4115) (v:=154) (P:=1017) (bnd:=444) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=716)
            (single (certify (u:=75646) (v:=2829) (P:=1021) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=35115719688199) (v:=1312336060110) (P:=1025) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=719)
          (merge (c:=718)
            (single (certify (u:=6998399) (v:=261360) (P:=1029) (bnd:=445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8933399183036079503) (v:=333391496474140716) (P:=1053) (bnd:=446) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=720)
            (single (certify (u:=403480310400) (v:=15047276489) (P:=1084) (bnd:=447) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=161) (v:=6) (P:=1118) (bnd:=448) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=729)
      (merge (c:=725)
        (merge (c:=723)
          (merge (c:=722)
            (single (certify (u:=18632176943292415) (v:=693898530122112) (P:=1153) (bnd:=449) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=22619537) (v:=841812) (P:=1191) (bnd:=451) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=724)
            (single (certify (u:=242) (v:=9) (P:=1232) (bnd:=452) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2469645423824185801) (v:=91783649341730970) (P:=1275) (bnd:=453) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=727)
          (merge (c:=726)
            (single (certify (u:=9801) (v:=364) (P:=1322) (bnd:=455) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=485) (v:=18) (P:=1372) (bnd:=456) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=728)
            (single (certify (u:=728) (v:=27) (P:=1426) (bnd:=458) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=27) (v:=1) (P:=1485) (bnd:=459) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=733)
        (merge (c:=731)
          (merge (c:=730)
            (single (certify (u:=27) (v:=0) (P:=1549) (bnd:=461) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1459) (v:=54) (P:=1618) (bnd:=463) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=732)
            (single (certify (u:=730) (v:=27) (P:=1694) (bnd:=464) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=487) (v:=18) (P:=1777) (bnd:=466) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=735)
          (merge (c:=734)
            (single (certify (u:=195307849) (v:=7213860) (P:=1869) (bnd:=468) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=10394175) (v:=383656) (P:=1971) (bnd:=470) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=736)
            (single (certify (u:=244) (v:=9) (P:=2085) (bnd:=472) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=24335) (v:=897) (P:=2212) (bnd:=475) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block737 : Block 737 769 :=
  (merge (c:=753)
    (merge (c:=745)
      (merge (c:=741)
        (merge (c:=739)
          (merge (c:=738)
            (single (certify (u:=252975383) (v:=9318468) (P:=2357) (bnd:=477) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=163) (v:=6) (P:=2521) (bnd:=480) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=740)
            (single (certify (u:=98015661073616742153890) (v:=3605564376516452758671) (P:=2710) (bnd:=483) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9249) (v:=340) (P:=2930) (bnd:=486) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=743)
          (merge (c:=742)
            (single (certify (u:=7352695) (v:=270108) (P:=3189) (bnd:=489) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=263091151) (v:=9658380) (P:=3497) (bnd:=493) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=744)
            (single (certify (u:=714024) (v:=26195) (P:=3872) (bnd:=496) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7501) (v:=275) (P:=4337) (bnd:=501) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=749)
        (merge (c:=747)
          (merge (c:=746)
            (single (certify (u:=12769001) (v:=467820) (P:=4929) (bnd:=506) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=61268974069299) (v:=2243216519470) (P:=5708) (bnd:=512) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=748)
            (single (certify (u:=82) (v:=3) (P:=6780) (bnd:=518) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=5658247) (v:=206886) (P:=8347) (bnd:=526) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=751)
          (merge (c:=750)
            (single (certify (u:=1084616384895) (v:=39631020176) (P:=10856) (bnd:=537) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2550251) (v:=93122) (P:=15522) (bnd:=551) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=752)
            (single (certify (u:=7293318466794882424418960) (v:=266136970677206024456793) (P:=27223) (bnd:=572) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4607) (v:=168) (P:=110592) (bnd:=627) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=761)
      (merge (c:=757)
        (merge (c:=755)
          (merge (c:=754)
            (single (certify (u:=308526027863) (v:=11243313484) (P:=1417) (bnd:=457) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=836977699) (v:=30480930) (P:=1464) (bnd:=459) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=756)
            (single (certify (u:=1209) (v:=44) (P:=1514) (bnd:=460) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=55) (v:=2) (P:=1568) (bnd:=461) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=759)
          (merge (c:=758)
            (single (certify (u:=3750107388553) (v:=136299971388) (P:=1627) (bnd:=463) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=413959717) (v:=15035694) (P:=1689) (bnd:=464) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=760)
            (single (certify (u:=551) (v:=20) (P:=1757) (bnd:=466) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=52021) (v:=1887) (P:=1830) (bnd:=467) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=765)
        (merge (c:=763)
          (merge (c:=762)
            (single (certify (u:=1280001) (v:=46400) (P:=1909) (bnd:=469) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6349) (v:=230) (P:=1996) (bnd:=471) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=764)
            (single (certify (u:=719724601) (v:=26055780) (P:=2091) (bnd:=472) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=161784071999999) (v:=5853142302000) (P:=2196) (bnd:=474) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=767)
          (merge (c:=766)
            (single (certify (u:=285769) (v:=10332) (P:=2311) (bnd:=476) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=145933611945744638015) (v:=5272795728865625208) (P:=2440) (bnd:=479) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=768)
            (single (certify (u:=31212) (v:=1127) (P:=2583) (bnd:=481) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=18817) (v:=679) (P:=2744) (bnd:=483) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block769 : Block 769 800 :=
  (merge (c:=784)
    (merge (c:=776)
      (merge (c:=772)
        (merge (c:=770)
          (single (certify (u:=535781868388881310859702308423201) (v:=19320788325040337217824455505160) (P:=2927) (bnd:=486) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=771)
            (single (certify (u:=111) (v:=4) (P:=3136) (bnd:=488) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2989136930) (v:=107651137) (P:=3378) (bnd:=491) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=774)
          (merge (c:=773)
            (single (certify (u:=6224323426849) (v:=224018302020) (P:=3659) (bnd:=494) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3607394696649) (v:=129748968980) (P:=3992) (bnd:=498) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=775)
            (single (certify (u:=10405) (v:=374) (P:=4391) (bnd:=501) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4620799) (v:=165984) (P:=4879) (bnd:=505) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=780)
        (merge (c:=778)
          (merge (c:=777)
            (single (certify (u:=195) (v:=7) (P:=5488) (bnd:=510) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=223) (v:=8) (P:=6272) (bnd:=515) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=779)
            (single (certify (u:=5964562960504723) (v:=213839942395674) (P:=7318) (bnd:=521) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=11785490) (v:=422259) (P:=8781) (bnd:=528) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=782)
          (merge (c:=781)
            (single (certify (u:=391) (v:=14) (P:=10976) (bnd:=537) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=67606199) (v:=2419140) (P:=14635) (bnd:=548) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=783)
            (single (certify (u:=783) (v:=28) (P:=21952) (bnd:=564) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=28) (v:=1) (P:=43904) (bnd:=591) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=792)
      (merge (c:=788)
        (merge (c:=786)
          (merge (c:=785)
            (single (certify (u:=28) (v:=0) (P:=2065) (bnd:=472) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1569) (v:=56) (P:=2150) (bnd:=474) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=787)
            (single (certify (u:=785) (v:=28) (P:=2243) (bnd:=475) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=34625394242) (v:=1234262007) (P:=2345) (bnd:=477) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=790)
          (merge (c:=789)
            (single (certify (u:=393) (v:=14) (P:=2456) (bnd:=479) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=16116667272575) (v:=573768548496) (P:=2578) (bnd:=481) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=791)
            (single (certify (u:=6616066879) (v:=235389096) (P:=2714) (bnd:=483) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=225) (v:=8) (P:=2864) (bnd:=485) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=796)
        (merge (c:=794)
          (merge (c:=793)
            (single (certify (u:=197) (v:=7) (P:=3031) (bnd:=487) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4393) (v:=156) (P:=3219) (bnd:=489) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=795)
            (single (certify (u:=1828310451) (v:=64884310) (P:=3433) (bnd:=492) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6626) (v:=235) (P:=3676) (bnd:=494) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=798)
          (merge (c:=797)
            (single (certify (u:=529178298454520220799) (v:=18756227493635055480) (P:=3957) (bnd:=497) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1221759532448649) (v:=43276943002540) (P:=4285) (bnd:=500) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=799)
            (single (certify (u:=113) (v:=4) (P:=4671) (bnd:=504) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=424) (v:=15) (P:=5134) (bnd:=507) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block800 : Block 800 832 :=
  (merge (c:=816)
    (merge (c:=808)
      (merge (c:=804)
        (merge (c:=802)
          (merge (c:=801)
            (single (certify (u:=19601) (v:=693) (P:=5699) (bnd:=512) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=500002000001) (v:=17666702000) (P:=6404) (bnd:=516) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=803)
            (single (certify (u:=295496099) (v:=10434330) (P:=7308) (bnd:=521) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=7226) (v:=255) (P:=8508) (bnd:=527) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=806)
          (merge (c:=805)
            (single (certify (u:=515095) (v:=18166) (P:=10181) (bnd:=534) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1514868641) (v:=53392104) (P:=12672) (bnd:=543) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=807)
            (single (certify (u:=6166395) (v:=217202) (P:=16778) (bnd:=554) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=51841948) (v:=1824923) (P:=24819) (bnd:=569) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=812)
        (merge (c:=810)
          (merge (c:=809)
            (single (certify (u:=19731763) (v:=694161) (P:=47663) (bnd:=594) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=376455160998025676163201) (v:=13235458622462202510640) (P:=599187) (bnd:=693) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=811)
            (single (certify (u:=27379) (v:=962) (P:=3072) (bnd:=487) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1382072163578616410) (v:=48531117622921197) (P:=3239) (bnd:=490) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=814)
          (merge (c:=813)
            (single (certify (u:=57) (v:=2) (P:=3425) (bnd:=492) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2167) (v:=76) (P:=3633) (bnd:=494) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=815)
            (single (certify (u:=4206992174549) (v:=147454999410) (P:=3868) (bnd:=496) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=156644) (v:=5487) (P:=4136) (bnd:=499) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=824)
      (merge (c:=820)
        (merge (c:=818)
          (merge (c:=817)
            (single (certify (u:=4999) (v:=175) (P:=4444) (bnd:=502) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=343) (v:=12) (P:=4801) (bnd:=505) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=819)
            (single (certify (u:=40899) (v:=1430) (P:=5221) (bnd:=508) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1574) (v:=55) (P:=5721) (bnd:=512) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=822)
          (merge (c:=821)
            (single (certify (u:=39689) (v:=1386) (P:=6327) (bnd:=516) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9000987377460935993101449) (v:=314136625452886403879740) (P:=7076) (bnd:=520) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=823)
            (single (certify (u:=7397) (v:=258) (P:=8027) (bnd:=525) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=235170474903644006168) (v:=8197527430497636651) (P:=9274) (bnd:=531) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=828)
        (merge (c:=826)
          (merge (c:=825)
            (single (certify (u:=59535) (v:=2074) (P:=10978) (bnd:=537) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=48599) (v:=1692) (P:=13451) (bnd:=545) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=827)
            (single (certify (u:=222239304685) (v:=7732694382) (P:=17361) (bnd:=555) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=900602) (v:=31317) (P:=24476) (bnd:=568) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=830)
          (merge (c:=829)
            (single (certify (u:=1151) (v:=40) (P:=41472) (bnd:=589) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=479835713751049) (v:=16665383182260) (P:=135727) (bnd:=635) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=831)
            (single (certify (u:=146411) (v:=5082) (P:=4159) (bnd:=499) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9799705) (v:=339948) (P:=4431) (bnd:=502) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block832 : Block 832 864 :=
  (merge (c:=848)
    (merge (c:=840)
      (merge (c:=836)
        (merge (c:=834)
          (merge (c:=833)
            (single (certify (u:=842401) (v:=29205) (P:=4741) (bnd:=504) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9478657) (v:=328416) (P:=5098) (bnd:=507) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=835)
            (single (certify (u:=6552578705) (v:=226897244) (P:=5513) (bnd:=510) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=34336355806) (v:=1188258591) (P:=6002) (bnd:=514) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=838)
          (merge (c:=837)
            (single (certify (u:=46551) (v:=1610) (P:=6586) (bnd:=517) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12151) (v:=420) (P:=7295) (bnd:=521) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=839)
            (single (certify (u:=42112785797) (v:=1454762046) (P:=8176) (bnd:=526) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=840) (v:=29) (P:=9299) (bnd:=531) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=844)
        (merge (c:=842)
          (merge (c:=841)
            (single (certify (u:=29) (v:=1) (P:=10779) (bnd:=536) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=29) (v:=0) (P:=12821) (bnd:=543) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=843)
            (single (certify (u:=1683) (v:=58) (P:=15815) (bnd:=551) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=842) (v:=29) (P:=20635) (bnd:=562) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=846)
          (merge (c:=845)
            (single (certify (u:=154962314660167628644999) (v:=5334022845973817148450) (P:=29682) (bnd:=576) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=299537289) (v:=10304396) (P:=52852) (bnd:=598) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=847)
            (single (certify (u:=2143295) (v:=73688) (P:=240942) (bnd:=657) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8193151) (v:=281520) (P:=5632) (bnd:=511) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=856)
      (merge (c:=852)
        (merge (c:=850)
          (merge (c:=849)
            (single (certify (u:=66249) (v:=2275) (P:=6085) (bnd:=514) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1501654712948695) (v:=51536656330476) (P:=6617) (bnd:=517) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=851)
            (single (certify (u:=2449) (v:=84) (P:=7250) (bnd:=521) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8418574) (v:=288585) (P:=8018) (bnd:=525) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=854)
          (merge (c:=853)
            (single (certify (u:=194399) (v:=6660) (P:=8967) (bnd:=529) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=215454135724113414336120649) (v:=7377009103065498851032020) (P:=10172) (bnd:=534) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=855)
            (single (certify (u:=1294299) (v:=44290) (P:=11750) (bnd:=540) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3041) (v:=104) (P:=13908) (bnd:=546) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=860)
        (merge (c:=858)
          (merge (c:=857)
            (single (certify (u:=695359189925) (v:=23766887823) (P:=17037) (bnd:=554) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=131822292741249) (v:=4502963741200) (P:=21983) (bnd:=564) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=859)
            (single (certify (u:=703) (v:=24) (P:=30976) (bnd:=577) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2058844771979643060124010) (v:=70246877103894937291269) (P:=52421) (bnd:=598) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=862)
          (merge (c:=861)
            (single (certify (u:=3871) (v:=132) (P:=170368) (bnd:=644) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=541601801) (v:=18457740) (P:=7271) (bnd:=521) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=863)
            (single (certify (u:=358022566147312125503) (v:=12194296994921665128) (P:=7962) (bnd:=525) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=18524026608) (v:=630565199) (P:=8798) (bnd:=528) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block864 : Block 864 896 :=
  (merge (c:=880)
    (merge (c:=872)
      (merge (c:=868)
        (merge (c:=866)
          (merge (c:=865)
            (single (certify (u:=470449) (v:=16005) (P:=9831) (bnd:=533) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=242688628535063329) (v:=8251660923733224) (P:=11138) (bnd:=538) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=867)
            (single (certify (u:=42435) (v:=1442) (P:=12846) (bnd:=543) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=70226) (v:=2385) (P:=15173) (bnd:=550) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=870)
          (merge (c:=869)
            (single (certify (u:=3844063) (v:=130476) (P:=18529) (bnd:=557) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=60192738698751) (v:=2041898807200) (P:=23792) (bnd:=567) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=871)
            (single (certify (u:=59) (v:=2) (P:=33230) (bnd:=580) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=19442812076) (v:=658794555) (P:=55081) (bnd:=600) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=876)
        (merge (c:=874)
          (merge (c:=873)
            (single (certify (u:=126003) (v:=4267) (P:=160862) (bnd:=642) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=62809633) (v:=2125784) (P:=9240) (bnd:=530) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=875)
            (single (certify (u:=3725) (v:=126) (P:=10273) (bnd:=535) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=120126) (v:=4061) (P:=11567) (bnd:=539) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=878)
          (merge (c:=877)
            (single (certify (u:=10951) (v:=370) (P:=13234) (bnd:=544) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=116476476553) (v:=3933131148) (P:=15463) (bnd:=550) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=879)
            (single (certify (u:=9314703) (v:=314356) (P:=18593) (bnd:=558) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=107245324) (v:=3617295) (P:=23314) (bnd:=566) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=888)
      (merge (c:=884)
        (merge (c:=882)
          (merge (c:=881)
            (single (certify (u:=89) (v:=3) (P:=31247) (bnd:=578) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=22606256615916825861249) (v:=761624136944072910800) (P:=47363) (bnd:=594) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=883)
            (single (certify (u:=19601) (v:=660) (P:=97815) (bnd:=622) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=34878475759617272473442) (v:=1173754162936357802169) (P:=11079) (bnd:=537) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=886)
          (merge (c:=885)
            (single (certify (u:=1665) (v:=56) (P:=12461) (bnd:=542) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=119) (v:=4) (P:=14237) (bnd:=547) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=887)
            (single (certify (u:=7743524593057655851637765) (v:=260148796464024194850378) (P:=16602) (bnd:=553) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=469224) (v:=15755) (P:=19911) (bnd:=560) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=892)
        (merge (c:=890)
          (merge (c:=889)
            (single (certify (u:=149) (v:=5) (P:=24866) (bnd:=569) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13231974717803657215) (v:=443786188413453504) (P:=33106) (bnd:=580) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=891)
            (single (certify (u:=179) (v:=6) (P:=49513) (bnd:=596) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=3970) (v:=133) (P:=98161) (bnd:=622) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=894)
          (merge (c:=893)
            (single (certify (u:=100351) (v:=3360) (P:=5619712) (bnd:=780) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6091434999) (v:=203842100) (P:=15429) (bnd:=550) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=895)
            (single (certify (u:=299) (v:=10) (P:=18000) (bnd:=556) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=359) (v:=12) (P:=21600) (bnd:=563) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block896 : Block 896 928 :=
  (merge (c:=912)
    (merge (c:=904)
      (merge (c:=900)
        (merge (c:=898)
          (merge (c:=897)
            (single (certify (u:=449) (v:=15) (P:=27000) (bnd:=572) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=599) (v:=20) (P:=36000) (bnd:=583) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=899)
            (single (certify (u:=899) (v:=30) (P:=54000) (bnd:=599) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=30) (v:=1) (P:=108000) (bnd:=626) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=902)
          (merge (c:=901)
            (single (certify (u:=30) (v:=0) (P:=16417) (bnd:=553) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1801) (v:=60) (P:=19120) (bnd:=559) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=903)
            (single (certify (u:=901) (v:=30) (P:=22889) (bnd:=566) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=601) (v:=20) (P:=28509) (bnd:=574) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=908)
        (merge (c:=906)
          (merge (c:=905)
            (single (certify (u:=451) (v:=15) (P:=37787) (bnd:=585) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=361) (v:=12) (P:=56018) (bnd:=601) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=907)
            (single (certify (u:=301) (v:=10) (P:=108241) (bnd:=626) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=123823410343073497682) (v:=4111488857741309517) (P:=1597831) (bnd:=731) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=910)
          (merge (c:=909)
            (single (certify (u:=102151) (v:=3390) (P:=23078) (bnd:=566) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=80801) (v:=2680) (P:=28344) (bnd:=574) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=911)
            (single (certify (u:=181) (v:=6) (P:=36722) (bnd:=584) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=371832584927520) (v:=12319363142953) (P:=52134) (bnd:=598) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=920)
      (merge (c:=916)
        (merge (c:=914)
          (merge (c:=913)
            (single (certify (u:=151) (v:=5) (P:=89838) (bnd:=619) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=515734243080407) (v:=17068312251564) (P:=324575) (bnd:=669) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=915)
            (single (certify (u:=62563299) (v:=2069410) (P:=26222) (bnd:=571) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=121) (v:=4) (P:=32701) (bnd:=580) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=918)
          (merge (c:=917)
            (single (certify (u:=5848201) (v:=193230) (P:=43433) (bnd:=591) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=823604599) (v:=27197820) (P:=64650) (bnd:=606) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=919)
            (single (certify (u:=4120901) (v:=136010) (P:=126391) (bnd:=632) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4481603010937119451551263720) (v:=147834442396536759781499589) (P:=2810338) (bnd:=753) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=924)
        (merge (c:=922)
          (merge (c:=921)
            (single (certify (u:=91) (v:=3) (P:=33768) (bnd:=581) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2522057712835735) (v:=83104627139412) (P:=44454) (bnd:=592) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=923)
            (single (certify (u:=351605368773852499) (v:=11579506138834350) (P:=65034) (bnd:=606) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=638) (v:=21) (P:=121097) (bnd:=631) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=926)
          (merge (c:=925)
            (single (certify (u:=11551) (v:=380) (P:=877952) (bnd:=708) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1555849) (v:=51156) (P:=39126) (bnd:=587) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=927)
            (single (certify (u:=304560297142335) (v:=10008472361032) (P:=53109) (bnd:=598) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=227528) (v:=7473) (P:=82644) (bnd:=616) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block928 : Block 928 960 :=
  (merge (c:=944)
    (merge (c:=936)
      (merge (c:=932)
        (merge (c:=930)
          (merge (c:=929)
            (single (certify (u:=768555217) (v:=25229061) (P:=186182) (bnd:=647) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13224937103288377430049) (v:=433896111669844912840) (P:=38946) (bnd:=586) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=931)
            (single (certify (u:=61) (v:=2) (P:=51822) (bnd:=598) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6681448801) (v:=218975640) (P:=77415) (bnd:=613) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=934)
          (merge (c:=933)
            (single (certify (u:=1072400673) (v:=35127652) (P:=152956) (bnd:=640) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=75263) (v:=2464) (P:=6322176) (bnd:=785) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=935)
            (single (certify (u:=3034565) (v:=99294) (P:=57013) (bnd:=601) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1376) (v:=45) (P:=87142) (bnd:=618) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=940)
        (merge (c:=938)
          (merge (c:=937)
            (single (certify (u:=5201) (v:=170) (P:=184806) (bnd:=647) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=480644425002415999597113107233) (v:=15701968936415353889062192632) (P:=50238) (bnd:=596) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=939)
            (single (certify (u:=17151) (v:=560) (P:=70790) (bnd:=610) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=122695) (v:=4004) (P:=119799) (bnd:=630) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=942)
          (merge (c:=941)
            (single (certify (u:=4231) (v:=138) (P:=389344) (bnd:=676) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1068924905989944201) (v:=34845956052079180) (P:=66655) (bnd:=607) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=943)
            (single (certify (u:=106133) (v:=3458) (P:=105444) (bnd:=625) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=737) (v:=24) (P:=252219) (bnd:=659) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=952)
      (merge (c:=948)
        (merge (c:=946)
          (merge (c:=945)
            (single (certify (u:=561799) (v:=18285) (P:=68966) (bnd:=609) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=275561) (v:=8964) (P:=108475) (bnd:=626) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=947)
            (single (certify (u:=45225786400145) (v:=1470417148788) (P:=253969) (bnd:=659) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13509645362) (v:=439004487) (P:=77369) (bnd:=613) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=950)
          (merge (c:=949)
            (single (certify (u:=228151) (v:=7410) (P:=127194) (bnd:=633) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=609622436806639069525576201) (v:=19789181711517243032971740) (P:=357277) (bnd:=673) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=951)
            (single (certify (u:=202501) (v:=6570) (P:=95073) (bnd:=621) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=224208076) (v:=7270445) (P:=176802) (bnd:=645) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=956)
        (merge (c:=954)
          (merge (c:=953)
            (single (certify (u:=11663) (v:=378) (P:=1259712) (bnd:=722) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=15090531843660371073) (v:=488830275367615376) (P:=133903) (bnd:=635) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=955)
            (single (certify (u:=32080051) (v:=1038630) (P:=358229) (bnd:=673) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2095256249) (v:=67800900) (P:=118643) (bnd:=630) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=958)
          (merge (c:=957)
            (single (certify (u:=76759023628799) (v:=2482564242480) (P:=254841) (bnd:=660) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=14849) (v:=480) (P:=115021) (bnd:=629) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=959)
            (single (certify (u:=16762522330425599) (v:=541572514048560) (P:=229921) (bnd:=656) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=960) (v:=31) (P:=221184000) (bnd:=923) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block960 : Block 960 992 :=
  (merge (c:=976)
    (merge (c:=968)
      (merge (c:=964)
        (merge (c:=962)
          (merge (c:=961)
            (single (certify (u:=31) (v:=1) (P:=238328) (bnd:=657) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=31) (v:=0) (P:=131137) (bnd:=634) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=963)
            (single (certify (u:=1923) (v:=62) (P:=280205) (bnd:=663) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=962) (v:=31) (P:=154296) (bnd:=640) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=966)
          (merge (c:=965)
            (single (certify (u:=10085143557001249) (v:=324820602522300) (P:=391484) (bnd:=676) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=446526729) (v:=14374204) (P:=198875) (bnd:=650) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=967)
            (single (certify (u:=57499) (v:=1850) (P:=817204) (bnd:=705) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=4649532557817485528) (v:=149518887194649693) (P:=300713) (bnd:=666) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=972)
        (merge (c:=970)
          (merge (c:=969)
            (single (certify (u:=19601) (v:=630) (P:=199899) (bnd:=650) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=13588951) (v:=436540) (P:=703879) (bnd:=699) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=971)
            (single (certify (u:=215395035859) (v:=6915917802) (P:=352849) (bnd:=672) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=12479806786330) (v:=400496058813) (P:=254681) (bnd:=660) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=974)
          (merge (c:=973)
            (single (certify (u:=9863382151) (v:=316368130) (P:=1842260) (bnd:=737) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=903223) (v:=28956) (P:=690258) (bnd:=698) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=975)
            (single (certify (u:=488825745235215) (v:=15662987185124) (P:=474040) (bnd:=684) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1249) (v:=40) (P:=390998) (bnd:=676) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=984)
      (merge (c:=980)
        (merge (c:=978)
          (merge (c:=977)
            (single (certify (u:=1766319049) (v:=56538495) (P:=354515) (bnd:=672) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=108832847723078562849) (v:=3481871275306470280) (P:=342081) (bnd:=671) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=979)
            (single (certify (u:=118337) (v:=3784) (P:=346489) (bnd:=672) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=360449) (v:=11520) (P:=366649) (bnd:=674) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=982)
          (merge (c:=981)
            (single (certify (u:=51841) (v:=1656) (P:=405997) (bnd:=678) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=158070671986249) (v:=5046808151700) (P:=474620) (bnd:=684) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=983)
            (single (certify (u:=8837) (v:=282) (P:=598395) (bnd:=693) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=284088) (v:=9061) (P:=857457) (bnd:=707) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=988)
        (merge (c:=986)
          (merge (c:=985)
            (single (certify (u:=88805) (v:=2831) (P:=1662338) (bnd:=733) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=332929) (v:=10608) (P:=567140) (bnd:=691) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=987)
            (single (certify (u:=49299) (v:=1570) (P:=983549) (bnd:=712) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=377) (v:=12) (P:=4174580) (bnd:=769) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=990)
          (merge (c:=989)
            (single (certify (u:=14549450527) (v:=462879684) (P:=1149079) (bnd:=718) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=550271588560695) (v:=17497618534396) (P:=788534) (bnd:=704) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=991)
            (single (certify (u:=881) (v:=28) (P:=3092767) (bnd:=757) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=379516400906811930638014896080) (v:=12055735790331359447442538767) (P:=2066032) (bnd:=741) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block992 : Block 992 1024 :=
  (merge (c:=1008)
    (merge (c:=1000)
      (merge (c:=996)
        (merge (c:=994)
          (merge (c:=993)
            (single (certify (u:=63) (v:=2) (P:=2000376) (bnd:=740) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2647) (v:=84) (P:=2522117) (bnd:=749) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=995)
            (single (certify (u:=1135) (v:=36) (P:=5133022) (bnd:=777) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8835999) (v:=280120) (P:=1556707) (bnd:=730) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=998)
          (merge (c:=997)
            (single (certify (u:=8553815) (v:=271038) (P:=4177115) (bnd:=769) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=14418057673) (v:=456624468) (P:=2602410) (bnd:=750) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=999)
            (single (certify (u:=984076901) (v:=31150410) (P:=2595147) (bnd:=750) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=102688615) (v:=3248924) (P:=3664617) (bnd:=763) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=1004)
        (merge (c:=1002)
          (merge (c:=1001)
            (single (certify (u:=39480499) (v:=1248483) (P:=14114626) (bnd:=816) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=1060905) (v:=33532) (P:=5970716) (bnd:=782) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1003)
            (single (certify (u:=206869247) (v:=6535248) (P:=7612187) (bnd:=792) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=9026) (v:=285) (P:=3730847) (bnd:=764) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=1006)
          (merge (c:=1005)
            (single (certify (u:=27009633024199) (v:=852416459730) (P:=40578009) (bnd:=857) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2950149761) (v:=93059568) (P:=6892550) (bnd:=788) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1007)
            (single (certify (u:=14125267563780214605455) (v:=445346140255574921748) (P:=7986630) (bnd:=794) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=476) (v:=15) (P:=215700352) (bnd:=922) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=1016)
      (merge (c:=1012)
        (merge (c:=1010)
          (merge (c:=1009)
            (single (certify (u:=127) (v:=4) (P:=16387064) (bnd:=822) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=583201) (v:=18360) (P:=10391637) (bnd:=804) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1011)
            (single (certify (u:=3395619) (v:=106846) (P:=56759855) (bnd:=870) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=8426) (v:=265) (P:=16076148) (bnd:=821) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=1014)
          (merge (c:=1013)
            (single (certify (u:=3222617399) (v:=101302110) (P:=23563991) (bnd:=836) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=309159979019115849) (v:=9713562669309460) (P:=79553178) (bnd:=883) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1015)
            (single (certify (u:=4656965) (v:=146246) (P:=48498834) (bnd:=864) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=352871) (v:=11076) (P:=49495096) (bnd:=865) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=1020)
        (merge (c:=1018)
          (merge (c:=1017)
            (single (certify (u:=255) (v:=8) (P:=132651000) (bnd:=903) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=2900932297217) (v:=90965584992) (P:=107176535) (bnd:=895) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1019)
            (single (certify (u:=15155578752298003) (v:=475005498176334) (P:=941457217) (bnd:=980) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=6089923321730) (v:=190776436539) (P:=303947763) (bnd:=936) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=1022)
          (merge (c:=1021)
            (single (certify (u:=511) (v:=16) (P:=1067462648) (bnd:=984) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=198723867690977573219668252231077415636351801801) (v:=6219237759214762827187409503019432615976684540) (P:=1522332596) (bnd:=998) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=1023)
            (single (certify (u:=1023) (v:=32) (P:=8564793336) (bnd:=1066) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (u:=32) (v:=1) (P:=68618862584) (bnd:=1147) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
private lemma checked : Block 5 1024 := (merge (c:=514) (merge (c:=259) (merge (c:=132) (merge (c:=68) (merge (c:=36) block5 block36) (merge (c:=100) block68 block100)) (merge (c:=195) (merge (c:=163) block132 block163) (merge (c:=227) block195 block227))) (merge (c:=386) (merge (c:=322) (merge (c:=290) block259 block290) (merge (c:=354) block322 block354)) (merge (c:=450) (merge (c:=418) block386 block418) (merge (c:=482) block450 block482)))) (merge (c:=769) (merge (c:=641) (merge (c:=577) (merge (c:=545) block514 block545) (merge (c:=609) block577 block609)) (merge (c:=705) (merge (c:=673) block641 block673) (merge (c:=737) block705 block737))) (merge (c:=896) (merge (c:=832) (merge (c:=800) block769 block800) (merge (c:=864) block832 block864)) (merge (c:=960) (merge (c:=928) block896 block928) (merge (c:=992) block960 block992)))))
end OrdowskiFive

open OrdowskiFive OeisA224

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n ho hs hcard _ hc
  obtain ⟨k,hk,_,_,_,he⟩ :=
    OrdowskiProductBand.counterexample_quotient n ho (by omega) hc
  obtain ⟨l,hl,ord,ps,hn,hb⟩ := OrdowskiSquarefreeHeight.factor_list ho hs
  rw [hcard] at hl
  rw [hl] at hb
  have hpos : 1 < n := by
    by_contra! h
    interval_cases n <;> simp at hcard
  have ha := OMA.R_OeisA224_conjecture_R1.two_le_a n hpos
  have he' : l.prod^2 = a n*(a n-1)*k+1 := by rwa [hn]
  have hkl := (OrdowskiSquarefreeHeight.finite_box l hl (by decide)
    (fun p hp => (ps p hp).2) ord ha (by omega : 0<k) he' hb).1
  exact checked k hk hkl l hl ord ps (by rwa [hn]) (a n) ha hb he'
