import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R3
import Mathlib

/-!
Three or four distinct prime factors, with unrestricted exponents.
Credit: @mjkang-estrella. Original question by Thomas Ordowski
https://oeis.org/A000224
https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R3.H1

This uses the prime count and coprime product formula in the first two
reductions and the recurrence in the third, based on @HudZah's work.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R3.lean
Related finiteness and two-prime theorem of Markus Pattung, @shaivsaga:
https://github.com/shaivsaga/oeis-a224-partial-lean
Earlier work on the Pell transformation, reducing seeds and approximating
the product of prime power counts:
https://github.com/umaia1234/agentic-conjectures/blob/main/problems/oeis-a000224/DETAILS.md
https://github.com/lefttosolve2/open-math-agents/pull/9720 (@MrSeizy)
https://github.com/lefttosolve2/open-math-agents/pull/260911 (@ECqwq)
Related work on the three-prime case by @ECqwq
https://github.com/lefttosolve2/open-math-agents/pull/259968
https://github.com/google-deepmind/formal-conjectures/issues/8766
https://github.com/google-deepmind/formal-conjectures/issues/8773
This extends my four-prime proof for k < 256 at
https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
and my earlier five-prime squarefree search at
https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1

Put s = 2^r, and write h = s a(n) as a product of local factors y
corresponding to powers x = p^e. Then y ≥ 1 + xp/(p+1), with y=x+1
for e=1. So h-s still exceeds n times the product of p/(p+1).
Use the first r eligible primes in that bound, with eligibility
restricted by k Y² + 4 = k mod p², Y = 2 a(n)-1. This sharply cuts k.

For k below s², a small prime with exponent one must occur. For k above
s², a small repeated prime must occur. A product F of permitted primes
tests each potential solution for the necessary divisibility (including
p² in the second case). The prime thus singled out also gives a first
approximation to h/n. As more primes and powers become visible, refine
the approximation using p/(p+1) and then y/x. Each time the error must
bridge an integer gap from k times a rational square, since k is not a
square. This bounds the next threshold in terms of the current ones.

For each surviving k use mediant subdivision to find small seeds of
X² - kY² = 4-k and a unit to cover solutions up to the derived bound.
After the F test, strip prime powers one at a time, bounding the least
possible divisor via the difference between the residual h and n.
Python computed parameters (continued fractions for units, trial
division and the displayed inequalities for the rest). All parameters,
coverage and exclusions are checked in Lean. No bound on n is assumed.
-/

namespace OrdowskiWide

private def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y+1 => f (y+1)

private theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

private def far (n h d : ℕ) : Bool :=
  h*d^4 > n*(d+1)^4 || n*d^4 > h*(d+1)^4

private def firstDiv (n h d : ℕ) : ℕ → ℕ
  | 0 => if far n h d then 0 else 1
  | i+1 =>
    let q := d - (i+1)*2
    if n%q = 0 then q else firstDiv n h d i

private def cut (n h t f : ℕ) : Bool :=
  far n h t && Nat.gcd n f == 1

private def covered (f : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => Nat.gcd (i+2) f != 1 && covered f i

private def f128 : ℕ := 4014476939333036189094441199026045136645885247730

private def f1024 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530

private def f12000 : ℕ := 1809780734647150169003585992404531226744989580477313652851255746779896503293853534533251201804812810161500815706856057609481636738475587554027842207096773766735310535223140732707925055397460631304974199821807410684474705120518328026632774181322948937859592254468757992259882034402607533783378172573211916219554600323397936392855461707057227446788904621423631519065315054597011481363200706172808194623568056417968817519181604049078276900793654605983429923085256195659475029720592283771474257616317926572037255319757400433741623477369473227925081918670440318710406930856442081952646388231049016448031265867767374952021415766207606561251621960946655379460684530222796529009326814605952655154198516518149937161305285664580202744236453126785410202135458875021133566851582694229925823732335723484601140423409230202581023394243170361379408523510545867221298919120099457118607307740443364396068382603608067182555702583686592202824733392659586285672307941803587657457204958039417222459579788481809183098003432644305520244559340832577904232133173528127588207958942023732893558765432081878547625308843204755528511503108257652064011771490214377192868962424973954510853847009977247577437349669871091402006775672323690885593034296210962416643054296875292558353749955297923438932345818316853893288890068207890554490726286505788440566933654094844043966758418279518451007306965406257494855137905955815718688623074554327057378527580416842182603260962318172078094015754711813741371548484101405052810707516458253958180619486247548177050977429706199113217625451924364874298888214922032321721285367118042647971469391794376481529449252557470604093497480102023209423211412740394163183817462332137250483300945834694716077925359098574385979985347861119060934951927648034477570095391523556763637194184445596226713781974304880157753368267032383438326280689226055466321946258200053833053563103278729933108656856965945551690081439786288753921319685794298440564815308388772632972940884836956620065080033238098683990491439790919697846799408124735438767210900465070463008949054642872166024742447172779398309624005997478207815992397747359675606256437237481320791730478370047765122846692519583192116057552336995518445506221899082322703489753688239377475350520852865514753946518999656464092820665635061660043080313119299439895186241522236788690446535625331512794273346179659005999414479532168841077806657795514312167334429385708193015711929491510732250541086229660695307304978479065069829511054808673101935468232889325013811801151459292218181230352098908282818593420340790964433982425341981988483853137714658188287446339278559610777413965909124926918523691026358136334491565130415194428475670346014848999224749230478511135469602431393983317079860304768808125476945998891519291731698136426710129742342314325962240241529953630716641874633270020862776453605609412164098957523446422091059183355239228248341149695812252851981192969202410418029877523943746496440038122237364301097208968488818848672350909322787960878263644016019101305363544130569638764254508949352315693579750846715176408681776194985294389273522168101589999737499326281207650847687383156133704365777208229448576726350464279082632825860224325297912735977049893231324395520253700299651562290939363355448443712582125552353143692330442787641477442204303097740714804007994068126537850353488034977741346954436446781059695822313627517737886665325236583165897214832533383130671616530917922464715775086870423574247860060094742696022279159268029538541732325299164195950628556837722558072920548979706627153097606156327420553448738089162105978921948475761587678411988303049461742095700338105680249148761700146466995673840243796166917984911198903773341923375699262718850143025424644553675834600409635448958631580334914274391530997084689856427250195042275762017020996067642991892362985598263132960617896161357402852332228093303520358012161603918546755588620125212966459477377517281202367675967496231588495501194227397296720825062849916446587526770778803039395180544221180460634119649128198171060923529772923619671601774022539822134548880047546226698717504507685072630244309348326136023333304026562322239845942755747035511156714329462716661622810277314374012139167943475656136676099626042276246566593602990423253617552503871365269826376380885279471190260884304170600103637747552613386381614037931084246384376255503900996785675070340260410787190330671974107760829646424747686631890282612602379152045095163265692132198937216133167634751608880137619628867969903742667854023404663923672390983817260613107564246002986482477247588722502744677610126487729422570808920951067837091434896490180001328062566722777314579796054663957219963061845712425033049087591794492663894422968380559842005444298840208938809337575734340189583198983699516614465755609264418681508084116333028923024118346687846295779987059152315362547220311080724326935262066283703055335159045118689413713626905461936215998605075270426796495233399822506904527394364198450265398857360724566641608837129727751527521585048566485386427224355976843245058394642159292900845361607484428634445587087802633118793992212646429910949958848978759742946000031931805012694965750180163365556530

private def quick (n h : ℕ) : Bool :=
  cut n h 128 f128 || cut n h 1024 f1024 || cut n h 12000 f12000

private def val (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel+1 => if n%p = 0 then val p (n/p) fuel else fuel+1

private def reject (n h : ℕ) : ℕ → Bool
  | 0 => n != 1 || h != 1
  | i+1 =>
    if h%2 != 0 then true else
    quick n h || (
    let f := min 22000 (6+2*min n h/(h-n+(n-h)))
    let d := firstDiv n h (3+f*2) f
    d == 0 || (d != 1 && (
      let t := val d n 32
      let e := 32-t
      let x := d^e
      let y := (d*x+(if e%2 = 0 then d+2 else 2*d+1))/(d+1)
      t != 0 && (h%y != 0 || reject (n/x) (h/y) i))))

private def test (r k F x y : ℕ) : Bool :=
  x % 4 != 2 || y % 2 != 1 ||
    (if k < 4^r then Nat.gcd x F == 1 else F % Nat.gcd x (F*F) == 0) ||
    reject (x/2) (2^(r-1)*(y+1)) r

private def orbit (r F k u v bound x y : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => force x fun x => force y fun y => x > 2^bound || (test r k F x y &&
      (v == 0 || orbit r F k u v bound (u*x+k*v*y) (v*x+u*y) i))

private def sector (r F k u v bound z w m n a b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let x := z*a+m*b
    let y := w*a+n*b
    if x > k*v+1024 then true else
    if k*y^2+4 > x^2+k then true else
    (k*y^2+4 != x^2+k || orbit r F k u v bound x y (bound+2)) &&
      sector r F k u v bound z w m n a (b+1) i

private def wedge (r F k u v bound z w m n a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    if k*(w*a)^2+4 > (z*a)^2+k then true else
    sector r F k u v bound z w m n a 0 1024 && wedge r F k u v bound z w m n (a+1) i

private def cones (r F k u v bound x y z w : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    force x fun x => force y fun y => force z fun z => force w fun w =>
    let m := x+z
    let n := y+w
    if z > k*v+1024 then true else
    if m^2 > k*n^2 then cones r F k u v bound m n z w i else
    wedge r F k u v bound z w m n 1 31 && (m^2 == k*n^2 || cones r F k u v bound x y m n i)

private def validate (r F k u v bound : ℕ) : Bool :=
  (if v == 0 then k == u^2 else u^2 == k*v^2+1) &&
    cones r F k u v bound 1 0 0 1 512

private structure Part where
  p : ℕ
  e : ℕ
  y : ℕ
  prime : p.Prime
  big : 3 ≤ p
  pos : 0 < e
  even : Even y
  eqn : (p+1)*y = p*p^e+(if e%2 = 0 then p+2 else 2*p+1)

private def Part.x (a : Part) : ℕ := a.p^a.e
private def num (l : List Part) := (l.map Part.x).prod
private def den (l : List Part) := (l.map Part.y).prod

private lemma Part.size (a : Part) : a.p ≤ a.x :=
  (pow_one a.p).symm.le.trans (Nat.pow_le_pow_right a.prime.pos a.pos)

private lemma Part.low (a : Part) : a.p * a.x ≤ (a.p+1)*a.y := by
  rw [a.eqn]
  exact Nat.le_add_right _ _

private lemma Part.plus (a : Part) (h : a.e = 1) : a.y = a.p+1 := by
  have hs := a.eqn
  rw [h,pow_one, if_neg (by decide : ¬ (1:ℕ)%2=0)] at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a.p) (by nlinarith only [hs])

private lemma Part.not_one (a : Part) (h : a.e ≠ 1) : a.y ≤ a.x := by
  have := a.big
  have := a.pos
  have h2 : a.p^2 ≤ a.x := Nat.pow_le_pow_right a.prime.pos (by omega)
  have hh : (if a.e%2 = 0 then a.p+2 else 2*a.p+1) ≤ a.x := by
    split <;> nlinarith
  have hs := a.eqn
  change (a.p+1)*a.y = a.p*a.x+_ at hs
  exact Nat.le_of_mul_le_mul_left (show (a.p+1)*a.y ≤ (a.p+1)*a.x by
    nlinarith only [hs,hh]) (Nat.succ_pos _)

private lemma Part.high (a : Part) : a.p*a.y ≤ (a.p+1)*a.x := by
  by_cases h : a.e = 1
  · rw [a.plus h,Part.x,h,pow_one,mul_comm]
  · exact Nat.mul_le_mul (Nat.le_succ _) (a.not_one h)

private lemma Part.ypos (a : Part) : 0 < a.y := by
  have hp := a.prime.pos
  have hx := a.size
  have he := (Nat.mul_pos hp (hp.trans_le hx)).trans_le a.low
  exact Nat.pos_of_mul_pos_left he

private lemma Part.divides (a : Part) : a.p ∣ a.x :=
  dvd_pow_self _ a.pos.ne'

private lemma num_cons (a : Part) (l : List Part) : num (a::l) = a.x*num l := by simp [num]
private lemma den_cons (a : Part) (l : List Part) : den (a::l) = a.y*den l := by simp [den]

private lemma prime_lower {p r : ℕ} {l : List Part}
    (h : ∀ a ∈ l, p ≤ a.p) (hr : r.Prime) (hd : r ∣ num l) :
    p ≤ r := by
  induction l with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons a l ih =>
    rw [num_cons] at hd
    rcases hr.dvd_mul.mp hd with h'|h'
    · exact ((Nat.prime_dvd_prime_iff_eq hr a.prime).mp (hr.dvd_of_dvd_pow h')).symm ▸ h a (by simp)
    · exact ih (fun q hq => h q (by simp [hq])) h'

private lemma lower {p d : ℕ} {l : List Part}
    (h : ∀ a ∈ l, p ≤ a.p) (hd : 2 ≤ d) (he : d ∣ num l) :
    p ≤ d := by
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  exact (prime_lower h hr (hrd.trans he)).trans (Nat.le_of_dvd (by omega) hrd)

private lemma Part.ratio {d : ℕ} (a : Part) (hd : d ≤ a.p) :
    a.y*d ≤ a.x*(d+1) ∧ a.x*d ≤ a.y*(d+1) := by
  constructor
  · rcases le_total a.y a.x with h|h
    · exact Nat.mul_le_mul h (Nat.le_succ _)
    · nlinarith [a.high]
  · rcases le_total a.x a.y with h|h
    · exact Nat.mul_le_mul h (Nat.le_succ _)
    · nlinarith [a.low]

private lemma ratio {d : ℕ} {l : List Part} (h : ∀ a ∈ l, d ≤ a.p) :
    den l * d^l.length ≤ num l * (d+1)^l.length ∧
    num l * d^l.length ≤ den l * (d+1)^l.length := by
  induction l with
  | nil => simp [num,den]
  | cons a l ih =>
    have ha := a.ratio (h a (by simp))
    have hb := ih (fun b hh => h b (by simp [hh]))
    rw [List.length_cons,pow_succ',pow_succ',num_cons,den_cons]
    constructor
    · convert Nat.mul_le_mul ha.1 hb.1 using 1 <;> ring
    · convert Nat.mul_le_mul ha.2 hb.2 using 1 <;> ring

private lemma near {d : ℕ} {l : List Part} (hl : l.length ≤ 4)
    (h : ∀ a ∈ l, d ≤ a.p) : far (num l) (den l) d = false := by
  have e := Nat.pow_le_pow_left (Nat.le_succ d) (4-l.length)
  have x := Nat.mul_le_mul (ratio h).1 e
  have y := Nat.mul_le_mul (ratio h).2 e
  simp only [mul_assoc, ← pow_add, Nat.add_sub_of_le hl] at x y
  simp [far,not_lt.mpr x,not_lt.mpr y]
private lemma first_spec {p d : ℕ} {l : List Part}
    (hp : p ∣ num l) (h : ∀ a ∈ l, p ≤ a.p)
    (hl : l.length ≤ 4) (hd : 3 ≤ d) (ho : d%2=1) (hpo : p%2=1) (hle : d ≤ p) (i : ℕ) :
    firstDiv (num l) (den l) (d+i*2) i = 1 ∨ firstDiv (num l) (den l) (d+i*2) i = p := by
  induction i generalizing d with
  | zero =>
    have he := near (d:=d) hl (fun a ha => hle.trans (h a ha))
    left; simp [firstDiv, he]
  | succ i ih =>
    rw [firstDiv]
    simp only [Nat.add_sub_cancel]
    split
    next ht => exact Or.inr (le_antisymm hle (lower h (by omega) (Nat.dvd_of_mod_eq_zero ht)))
    next ht =>
      have hlt : d < p := by
        refine lt_of_le_of_ne hle ?_
        rintro rfl
        exact ht (Nat.mod_eq_zero_of_dvd hp)
      rw [show d+(i+1)*2=d+2+i*2 by omega]
      exact ih (by omega) (by omega) (by omega)

private lemma covered_ok {f d i : ℕ} (he : covered f i = true)
    (hd : 2 ≤ d) (hi : d < i+2) : Nat.gcd d f ≠ 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [covered,Bool.and_eq_true] at he
    by_cases h : d=i+2
    · subst d; simpa using he.1
    · exact ih he.2 (by omega)

private lemma cut_ok {p t f : ℕ} {l : List Part}
    (hp : p ∣ num l) (hp' : 2 ≤ p) (h : ∀ a ∈ l, p ≤ a.p)
    (hl : l.length ≤ 4) (hf : covered f (t-2) = true) :
    cut (num l) (den l) t f = false := by
  rcases lt_or_ge p t with hpt|hpt
  · have hu := covered_ok hf hp' (by omega)
    have hg : Nat.gcd (num l) f ≠ 1 := by
      intro he
      apply hu
      have := Nat.dvd_gcd ((Nat.gcd_dvd_left p f).trans hp) (Nat.gcd_dvd_right p f)
      rw [he] at this
      exact Nat.eq_one_of_dvd_one this
    simp [cut,hg]
  · have he := near (d:=t) hl (fun q hq => hpt.trans (h q hq))
    simp [cut,he]

set_option maxHeartbeats 0 in
private lemma covers128 : covered f128 (128-2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma covers1024 : covered f1024 (1024-2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma covers12000 : covered f12000 (12000-2) = true := by decide +kernel

private lemma quick_ok {p : ℕ} {l : List Part}
    (hp : p ∣ num l) (hp' : 2 ≤ p) (h : ∀ a ∈ l, p ≤ a.p)
    (hl : l.length ≤ 4) : quick (num l) (den l) = false := by
  simp [quick,cut_ok hp hp' h hl covers128,cut_ok hp hp' h hl covers1024,cut_ok hp hp' h hl covers12000]

private lemma val_spec {p m : ℕ} (hp : 0 < p) (h : ¬p ∣ m) (e fuel : ℕ) :
    val p (p^e*m) fuel = fuel-e := by
  induction fuel generalizing e with
  | zero => simp [val]
  | succ fuel ih =>
    cases e with
    | zero =>
      have hm : m%p ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
      simp [val,hm]
    | succ e =>
      rw [pow_succ',mul_assoc,val,if_pos (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)),
        Nat.mul_div_cancel_left _ hp,ih]
      omega

private lemma accept {l : List Part} (hl : l.length ≤ 4)
    (ho : l.Pairwise (fun a b => a.p < b.p)) : reject (num l) (den l) l.length = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hle,hs⟩ := List.pairwise_cons.mp ho
    have ht := ih (by simp at hl; omega) hs
    have ha := a.big
    have hh : ∀ b ∈ a::l, a.p ≤ b.p := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact le_rfl
      · exact (hle _ hb).le
    have hd : a.p ∣ num (a::l) := by
      rw [num_cons]; exact dvd_mul_of_dvd_left a.divides _
    have hodd := Nat.odd_iff.mp (a.prime.odd_of_ne_two (by omega))
    have hev : den (a::l)%2=0 := Nat.even_iff.mp (by rw [den_cons]; exact a.even.mul_right _)
    rw [List.length_cons,reject,if_neg (by simp [hev]), quick_ok hd a.prime.two_le hh hl,
      Bool.false_or]
    let f := min 22000 (6+2*min (num (a::l)) (den (a::l))/(den (a::l)-num (a::l)+(num (a::l)-den (a::l))))
    rcases first_spec hd hh hl (le_refl 3) rfl hodd ha f with he|he
    · dsimp only [f] at he; simp only [he]; simp
    · have hn : ¬a.p ∣ num l := by
        intro h
        have := prime_lower (p:=a.p+1) (fun q hq => hle q hq) a.prime h
        omega
      have hv : val a.p (num (a::l)) 32 = 32-a.e := by
        rw [num_cons,Part.x,val_spec a.prime.pos hn]
      dsimp only [f] at he
      simp only [he,hv]
      by_cases hb : 32-a.e = 0
      · simp [hb,show a.p≠0 by omega]
      have hc : 32-(32-a.e) = a.e := by omega
      have hy : (a.p*a.p^a.e+(if a.e%2 = 0 then a.p+2 else 2*a.p+1))/(a.p+1) = a.y := by
        rw [← a.eqn,Nat.mul_div_cancel_left _ (by omega)]
      simp only [hc,hy]
      have hx : 0 < a.x := a.prime.pos.trans_le a.size
      simp [num_cons,den_cons,← show a.x = a.p^a.e from rfl, Nat.mul_div_cancel_left _ hx,
        Nat.mul_div_cancel_left _ a.ypos,ht,show a.p≠0 by omega]
private def Safe (r F k u v bnd X Y : ℕ) : Prop :=
  ∃ i : ℕ, orbit r F k u v bnd X Y i = true

private lemma safe_step {r F k u v bnd X Y : ℕ} (hs : Safe r F k u v bnd X Y) (hx : X ≤ 2^bnd) :
    test r k F X Y = true ∧ (v = 0 ∨ Safe r F k u v bnd (u*X+k*v*Y) (v*X+u*Y)) := by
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

private lemma sector_ok {r F k u v bnd z w m n a b B i X Y C D E : ℕ}
    (hs : sector r F k u v bnd z w m n a b i = true)
    (form : ∀ t, k*(w*a+n*t)^2 = (z*a+m*t)^2+C+D*t+E*t^2)
    (hl : b ≤ B) (hr : B < b+i)
    (hX : X = z*a+m*B) (hY : Y = w*a+n*B)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) :
    Safe r F k u v bnd X Y := by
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

private lemma wedge_ok {r F k u v bnd z w m n a A B i X Y : ℕ}
    (hs : wedge r F k u v bnd z w m n a i = true)
    (hz : z^2 < k*w^2) (hm : m^2 ≤ k*n^2) (hn : 0 < n)
    (hl : a ≤ A) (ha : 0 < A) (hmax : a+i = 32)
    (hX : X = z*A+m*B) (hY : Y = w*A+n*B)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) (hk : k < 1024) :
    Safe r F k u v bnd X Y := by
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
private lemma cones_ok {r F k u v bnd x y z w a b i X Y : ℕ}
    (hs : cones r F k u v bnd x y z w i = true)
    (hx : k*y^2 < x^2) (hz : z^2 < k*w^2)
    (hX : X = x*a+z*b) (hY : Y = y*a+w*b)
    (hb : X ≤ k*v+1024) (he : k*Y^2+4 = X^2+k) (hk : k < 1024) (hk' : 4 < k) :
    Safe r F k u v bnd X Y := by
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
private lemma safe_of_validate {r F k u v bnd : ℕ} (hr : validate r F k u v bnd = true)
    (hk : 4 < k) (hk' : k < 1024) {X Y : ℕ} (hX : X ≤ 2^bnd)
    (he : k*Y^2+4 = X^2+k) :
    Safe r F k u v bnd X Y := by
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

private def cost (t : ℕ) (l : List ℕ) : ℕ :=
  (l.map (fun z => if z<t then z+1 else 1)).prod

private def Close (n h u v t E : ℕ) : Prop :=
  |(h:ℤ)*v-(n:ℤ)*u| * t ≤ (E:ℤ)*v*n

private def Ap (n h t L H E : ℕ) (w : List ℕ) : Prop :=
  L*h ≤ H*n ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v ≤ cost t w ∧
    L*u ≤ H*v ∧ (v=1 → u=1) ∧ Close n h u v t E

private lemma part_approx (b : Part) (t : ℕ) :
    Ap b.x b.y t 3 4 3 [b.p,b.x] := by
  have hp := b.big
  have hx := b.size
  have h := b.ratio hp
  refine ⟨by omega, ?_⟩
  by_cases hxt : b.x < t
  · refine ⟨b.y,b.x,b.ypos,by omega, ?_,by omega,by omega,?_⟩
    · simp [cost,hxt,show b.p<t by omega]
      nlinarith
    · simp [Close,mul_comm (b.y:ℤ)]; positivity
  by_cases hpt : b.p < t
  · refine ⟨b.p,b.p+1,by omega,by omega,by simp [cost,hxt,hpt],by omega,by omega,?_⟩
    have ha := b.eqn
    change (b.p+1)*b.y = b.p*b.x+_ at ha
    have hb : (b.p+1)*b.y ≤ b.p*b.x+3*(b.p+1) := by split at ha <;> omega
    have hc := b.low
    unfold Close
    push_cast
    zify at hb hc hxt
    rw [abs_of_nonneg (by nlinarith only [hc] : 0 ≤ (b.y:ℤ)*(b.p+1)-b.x*b.p)]
    exact (mul_le_mul_of_nonneg_right
      (show (b.y:ℤ)*(b.p+1)-b.x*b.p ≤ 3*(b.p+1) by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  refine ⟨1,1,by decide,by decide,by simp [cost,hxt,hpt],by decide,by simp,?_⟩
  have hi := b.ratio (show t≤b.p by omega)
  have hj := b.ratio (show 3≤b.p by omega)
  simp only [Close,Nat.cast_ofNat, Nat.cast_one,mul_one]
  zify at hi hj
  rw [← abs_of_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℤ)), ← abs_mul]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
set_option maxHeartbeats 800000 in
private lemma close_mul {n h u v t E m g a b F L H J K D : ℕ}
    (x : Close n h u v t E) (y : Close m g a b t F)
    (hu : L*u ≤ H*v) (hg : J*g ≤ K*m)
    (hl : 0 < L) (hj : 0 < J)
    (key : E*L*K + F*H*J ≤ D*L*J) :
    Close (n*m) (h*g) (u*a) (v*b) t D := by
  unfold Close at *
  push_cast
  zify at hu hg hl hj key
  have A := mul_le_mul_of_nonneg_right x (show 0 ≤ (L:ℤ)*K*m*b by positivity)
  have B := mul_le_mul_of_nonneg_right y (show 0 ≤ (H:ℤ)*v*J*n by positivity)
  have C := mul_le_mul_of_nonneg_right key (show 0 ≤ (v:ℤ)*b*n*m by positivity)
  have A' := mul_le_mul_of_nonneg_right hg
    (show 0 ≤ (L:ℤ)*b * |(h:ℤ)*v-n*u| * t by positivity)
  have B' := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (J:ℤ)*n * |(g:ℤ)*b-m*a| * t by positivity)
  have eq : (h:ℤ)*g*(v*b)-n*m*(u*a) =
      (g:ℤ)*b*(h*v-n*u)+u*n*(g*b-m*a) := by ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg t)).trans ?_
  rw [abs_mul ((g:ℤ)*b),abs_mul ((u:ℤ)*n),abs_of_nonneg (show 0 ≤ (g:ℤ)*b by positivity),
    abs_of_nonneg (show 0 ≤ (u:ℤ)*n by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℤ)*J by positivity)
  linarith only [A,B,C,A',B']

private lemma ap_mul {n h t E m g F L H J K D : ℕ} {r s : List ℕ}
    (x : Ap n h t L H E r) (y : Ap m g t J K F s)
    (hl : 0 < L) (hj : 0 < J)
    (key : E*L*K + F*H*J ≤ D*L*J) :
    Ap (n*m) (h*g) t (L*J) (H*K) D (r++s) := by
  obtain ⟨hn,u,v,hu,hv,hc,he,hu1,hx⟩ := x
  obtain ⟨hm,a,b,ha,hb,hd,hf,ha1,hy⟩ := y
  refine ⟨?_,u*a,v*b,by positivity,by positivity,?_,?_,?_,close_mul hx hy he hm hl hj key⟩
  · convert Nat.mul_le_mul hn hm using 1 <;> ring
  · simpa [cost] using Nat.mul_le_mul hc hd
  · convert Nat.mul_le_mul he hf using 1 <;> ring
  · intro heq; apply Eq.trans (congrArg₂ (· * ·) (hu1 (Nat.eq_one_of_dvd_one ⟨b,heq.symm⟩)) (ha1 (Nat.eq_one_of_dvd_one ⟨v,by rw [mul_comm,heq]⟩))); rfl

private def weights (l : List Part) := l.flatMap (fun a => [a.p,a.x])

private lemma three (l : List Part) (hl : l.length = 3) (t : ℕ) :
    Ap (num l) (den l) t 27 64 16 (weights l) := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  have h := ap_mul (D:=8) (part_approx b t) (part_approx c t) (by decide) (by decide) (by decide)
  have g := ap_mul (D:=16) (part_approx a t) h (by decide) (by decide) (by decide)
  simpa [num,den,weights] using g
private def delta (s k u v : ℕ) := |(s:ℤ)^2*v^2 - (k:ℤ)*u^2|

private lemma delta_one {s k u v : ℕ} (h : ¬IsSquare k) (hu : 0 < u) :
    1 ≤ delta s k u v := by
  have hne : ((s:ℤ)^2)*v^2 - (k:ℤ)*u^2 ≠ 0 := by
    intro he
    have h' : k*u^2 = (s*v)^2 := by
      zify
      nlinarith only [he]
    have hd : u ∣ s*v :=
      (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [← h']; exact dvd_mul_left _ _)
    obtain ⟨w,hw⟩ := hd
    rw [hw,mul_pow,mul_comm k] at h'
    exact h ⟨w, by simpa [pow_two] using Nat.eq_of_mul_eq_mul_left (by positivity : 0<u^2) h'⟩
  exact Int.add_one_le_iff.mpr (abs_pos.mpr hne)

set_option maxHeartbeats 800000 in
private lemma gap {n h u v t k s a : ℕ} (hp : 0<n) (ht : t ≤ n)
    (hk : k < 1024) (hs : s=8 ∨ s=16) (ha : 1 ≤ a) (eq : n^2 = k*a*(a-1)+1) (root : h=s*a)
    (hh : h ≤ 4*n) (hu : u ≤ 4*v) (cl : Close n h u v t 30) :
    delta s k u v * t ≤ 327680*(v:ℤ)^2 := by
  unfold delta
  unfold Close at cl
  zify [ha] at hp ht hk eq root hh hu
  push_cast at cl
  have hd : |(s:ℤ)^2*(n:ℤ)^2-k*h^2| ≤ 65792*(n:ℤ) := by
    have e : (s:ℤ)^2*(n:ℤ)^2-k*h^2 = (s:ℤ)^2-s*k*h := by
      rw [root]
      nlinarith only [congrArg (fun t => (s:ℤ)^2*t) eq]
    rw [e]
    have := mul_le_mul hk.le hh (by positivity) (by positivity)
    rcases hs with rfl|rfl <;> norm_num <;> rw [abs_le] <;> constructor <;> nlinarith
  have hsum : (h:ℤ)*v+n*u ≤ 8*v*n := by
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]
  have hc := mul_le_mul (mul_le_mul hk.le hsum (by positivity) (by positivity)) cl
    (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul hd ht (by positivity) (by positivity))
    (show 0 ≤ (v:ℤ)^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℤ)^2 by positivity)
  rw [mul_right_comm _ (t:ℤ),← abs_of_nonneg (sq_nonneg (n:ℤ)),← abs_mul]
  rw [show ((s:ℤ)^2*(v:ℤ)^2-k*u^2)*↑n^2 =
      ((s:ℤ)^2*(n:ℤ)^2-k*h^2)*v^2+k*(h*v+n*u)*(h*v-n*u) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg t)).trans ?_
  rw [abs_mul _ ((v:ℤ)^2),abs_of_nonneg (sq_nonneg (v:ℤ)),abs_mul ((k:ℤ)*_),
    abs_of_nonneg (show 0 ≤ (k:ℤ)*(h*v+n*u) by positivity)]
  rw [abs_of_nonneg (sq_nonneg (n:ℤ))]
  linarith only [hc,hb,show 0 ≤ (n:ℤ)^2*v^2 by positivity]
private def step (x : ℕ) := 327681*x^3

private def total (w : List ℕ) : ℕ := (w.map (·+1)).prod

private lemma cost_perm {w r : List ℕ} (h : w.Perm r) (t : ℕ) :
    cost t w = cost t r := (h.map _).prod_eq

private lemma total_perm {w r : List ℕ} (h : w.Perm r) :
    total w = total r := (h.map _).prod_eq

private lemma cost_one {w : List ℕ} {t : ℕ} (h : ∀ z∈w,t ≤ z) : cost t w = 1 := by
  unfold cost
  exact List.prod_eq_one (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [not_lt.mpr (h i hi)])

private lemma cost_tail {w : List ℕ} {q : ℕ} (P t : ℕ) :
    P*cost t (q::w) ≤ P*(q+1)*cost t w := by
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [cost,List.map_cons,List.prod_cons]
  apply Nat.mul_le_mul_right
  split <;> omega

private lemma peel {w : List ℕ} (h : w ≠ []) :
    ∃ x r, w.Perm (x::r) ∧ ∀ z∈w,x ≤ z := by
  obtain ⟨x,hx,he⟩ := w.toFinset.exists_min_image id (by
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil w h
    exact ⟨y,List.mem_toFinset.mpr hy⟩)
  exact ⟨x,w.erase x,List.perm_cons_erase (List.mem_toFinset.mp hx),
    fun y hy => he y (List.mem_toFinset.mpr hy)⟩

private lemma growth (i : ℕ) {P : ℕ} {w : List ℕ}
    (hl : w.length = i) (hp : 0 < P)
    (h : ∀ t ∈ w, t ≤ 327680*(P*cost t w)^2) :
    P*total w ≤ step^[i] P := by
  induction i generalizing P w with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]; simp [total]
  | succ i ih =>
    obtain ⟨q,r,hr,hq⟩ := peel (w:=w) (by intro h; simp [h] at hl)
    have hx := h q (hr.mem_iff.mpr (by simp))
    rw [cost_one hq,mul_one] at hx
    have hs : P*(q+1) ≤ step P := by
      unfold step
      have h1 : 1 ≤ P^2 := by exact Nat.one_le_pow _ _ hp
      nlinarith [Nat.mul_le_mul_left P hx,Nat.mul_le_mul_left P h1]
    rw [total_perm hr,show total (q::r)=(q+1)*total r by simp [total],
      ← mul_assoc,Function.iterate_succ_apply]
    refine (Nat.mul_le_mul_right _ hs).trans (ih (by simpa [hl] using hr.length_eq.symm)
      (by unfold step; positivity) ?_)
    intro t ht
    have hj := h t (hr.mem_iff.mpr (by simp [ht]))
    rw [cost_perm hr] at hj
    exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((cost_tail P t).trans (Nat.mul_le_mul_right _ hs)) _))

private lemma total_bound (l : List Part) : num l ≤ total (weights l) := by
  induction l with
  | nil => simp [num,total,weights]
  | cons a l ih =>
    rw [num_cons,show total (weights (a::l)) = (a.p+1)*((a.x+1)*total (weights l))
      by simp [total,weights]]
    exact (Nat.mul_le_mul (Nat.le_succ _) ih).trans (Nat.le_mul_of_pos_left _ (by omega))

private lemma weight_le {l : List Part} {t : ℕ} (ht : t ∈ weights l) : t ≤ num l := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
  have hx : a.x ≤ num l := by
    have hp : 0 < num l := List.prod_pos (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact b.prime.pos.trans_le b.size)
    exact Nat.le_of_dvd hp (List.dvd_prod (List.mem_map_of_mem ha))
  simp at h
  rcases h with rfl|rfl
  · exact a.size.trans hx
  · exact hx

private def checkResidue (p k : ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => (k*t^2+4)%p == k%p || checkResidue p k t

private def eligible (k p : ℕ) : Bool :=
  Nat.gcd p (Nat.factorial (min (p-1) 67)) == 1 &&
    (if p ≤ 7 then checkResidue (p*p) k (p*p)
     else if p ≤ 31 then checkResidue p k p else true)

private lemma checkResidue_ok {k y p z : ℕ} (h : (k*y^2+4)%p=k%p)
    (hz : y < z) : checkResidue p k z = true := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [checkResidue,Bool.or_eq_true,beq_iff_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h'|rfl
    · exact Or.inr (ih h')
    · exact Or.inl h

private lemma eligible_ok {k n y p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (he : k*y^2+4 = (2*n)^2+k) : eligible k p = true := by
  have hm : min (p-1) 67 < p := (min_le_left _ _).trans_lt (by have := hp.pos; omega)
  have hg : Nat.gcd p (Nat.factorial (min (p-1) 67)) = 1 := hp.coprime_factorial_of_lt hm
  have hx : p*p ∣ (2*n)^2 := by rw [←pow_two]; exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hd _) _
  have aux {d : ℕ} (hd : d ∣ p*p) (d0 : 0 < d) : checkResidue d k d = true := by
    apply checkResidue_ok (y:=y%d) _ (Nat.mod_lt _ d0)
    have h : k*(y%d)^2+4 ≡ k*y^2+4 [MOD d] :=
      (Nat.ModEq.mul_left k ((Nat.mod_modEq _ _).pow _)).add_right _
    apply h.trans
    rw [he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (hd.trans hx)).add_right k
  simp only [eligible,hg,beq_self_eq_true,Bool.true_and]
  split
  · exact aux dvd_rfl (Nat.mul_pos hp.pos hp.pos)
  · split
    · exact aux (dvd_mul_right _ _) hp.pos
    · rfl

private def seek (k : ℕ) : ℕ → ℕ → ℕ
  | x,0 => x
  | x,j+1 => if eligible k x then x else seek k (x+1) j

private lemma next_spec {k p : ℕ} (h : eligible k p = true) {x : ℕ} (hx : x ≤ p) (i : ℕ) :
    x ≤ seek k x i ∧ seek k x i ≤ p := by
  induction i generalizing x with
  | zero => exact ⟨le_rfl,hx⟩
  | succ i ih =>
    rw [seek]
    split
    · exact ⟨le_rfl,hx⟩
    next he =>
      have hh : x < p := hx.lt_of_ne (by rintro rfl; contradiction)
      obtain ⟨ha,hb⟩ := ih hh
      exact ⟨(Nat.le_succ _).trans ha,hb⟩

private def thresholds (k : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | x,j+1 => let d := seek k x 29
           d :: thresholds k (d+1) j

private lemma threshold_spec {k x : ℕ} {l : List Part} (h : ∀ a ∈ l, eligible k a.p = true)
    (ho : l.Pairwise (fun a b => a.p < b.p)) (hx : ∀ a ∈ l,x ≤ a.p) :
    List.Forall₂ (fun d (a : Part) => d ≤ a.p) (thresholds k x l.length) l := by
  induction l generalizing x with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨hh,hs⟩ := List.pairwise_cons.mp ho
    have hr := (next_spec (h a (by simp)) (hx a (by simp)) 29).2
    rw [List.length_cons,thresholds]
    exact .cons hr (ih (fun b hb => h b (by simp [hb])) hs (fun b hb => hr.trans_lt (hh b hb)))

private lemma Part.lowerPlus (b : Part) {d : ℕ} (hd : b.e=1 ∨ d ≤ b.p) :
    b.x*d + (d+1) ≤ b.y*(d+1) := by
  rcases hd with h|h
  · rw [b.plus h,Part.x,h,pow_one]
    nlinarith
  · have he := b.eqn
    change (b.p+1)*b.y = b.p*b.x+_ at he
    have hu : b.x*b.p+(b.p+1) ≤ b.y*(b.p+1) := by
      split at he <;> nlinarith
    rcases le_or_gt (b.x+1) b.y with hh|hh
    · nlinarith
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
      rw [hi] at hu
      nlinarith [Nat.mul_le_mul_left i hh.le]

private lemma Part.four (b : Part) : 4 ≤ b.y := by
  have h := b.lowerPlus (Or.inr b.big)
  have hx := b.big.trans b.size
  omega

private def Den (d : List ℕ) := (d.map (·+1)).prod

private lemma den_min (l : List Part) : 4^l.length ≤ den l := by
  induction l with
  | nil => simp [den]
  | cons b l ih =>
    rw [List.length_cons,pow_succ',den_cons]
    exact Nat.mul_le_mul b.four ih

private lemma plus_aux {l : List Part} {d : List ℕ}
    (he : List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) d l) :
    num l*d.prod ≤ den l*Den d := by
  induction he with
  | nil => simp [num,den,Den]
  | @cons i b d l hi _ ih =>
    rw [num_cons,den_cons,List.prod_cons,show Den (i::d)=(i+1)*Den d by simp [Den],
      mul_mul_mul_comm,mul_mul_mul_comm b.y]
    exact Nat.mul_le_mul ((Nat.le_add_right _ _).trans (b.lowerPlus hi)) ih

private lemma plus_all {l : List Part} {d : List ℕ}
    (he : List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) d l)
    (hl : 3 ≤ l.length) :
    num l*d.prod + 2^l.length*Den d ≤ den l*Den d := by
  cases he with
  | nil => simp at hl
  | @cons i b d l hi hd =>
    rw [List.length_cons,den_cons,num_cons,List.prod_cons,
      show Den (i::d)=(i+1)*Den d by simp [Den],mul_mul_mul_comm,mul_mul_mul_comm b.y]
    have hh : 2^(l.length+1) ≤ den l := by
      apply le_trans _ (den_min l)
      rw [show 4=2^2 by rfl,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hl;omega)
    have hx := Nat.mul_le_mul_left (b.x*i) (plus_aux hd)
    have hy := Nat.mul_le_mul_left ((i+1)*Den d) hh
    have hz := Nat.mul_le_mul_right (den l*Den d) (b.lowerPlus hi)
    nlinarith only [hx,hy,hz]

private lemma ratio_upper {l : List Part} {d : List ℕ} {a k : ℕ}
    (he : List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) d l)
    (hl : 3 ≤ l.length) (ha : 1 ≤ a) (h : den l = 2^l.length*a)
    (e : (num l)^2=k*a*(a-1)+1) :
    k*d.prod^2 ≤ 4^l.length*(Den d)^2 := by
  have hi := plus_all he hl
  rw [h] at hi
  have h1 : num l*d.prod ≤ 2^l.length*(a-1)*Den d := by
    zify [ha] at hi ⊢
    linarith only [hi]
  have h2 : k*(a-1)^2 ≤ num l^2 := by
    rw [e,pow_two]
    refine le_trans ?_ (Nat.le_add_right (k*a*(a-1)) 1)
    simpa [mul_assoc] using
      Nat.mul_le_mul_left k (Nat.mul_le_mul_right (a-1) (Nat.sub_le a 1))
  have h3 : 0<num l^2 := by omega
  apply Nat.le_of_mul_le_mul_right _ h3
  rw [show (4:ℕ)^l.length=(2^l.length)^2 by rw [←pow_mul,mul_comm,pow_mul];rfl]
  have h4 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left h1 2)
  have h5 := Nat.mul_le_mul_left ((2^l.length)^2*Den d^2) h2
  nlinarith only [h4,h5]

private lemma simple_bound {l : List Part} {a k : ℕ}
    (ho : l.Pairwise (fun a b => a.p < b.p)) (hl : l.length=3 ∨ l.length=4)
    (ha : 1 ≤ a) (h : den l = 2^l.length*a) (e : num l^2=k*a*(a-1)+1) : k < 1024 := by
  have hh {a b : Part} (ht : a.p < b.p) : a.p+2 ≤ b.p := by
    have := Nat.odd_iff.mp (a.prime.odd_of_ne_two (by have := a.big;omega))
    have := Nat.odd_iff.mp (b.prime.odd_of_ne_two (by have := b.big;omega))
    omega
  have low := fun (d : List ℕ) (hd : List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) d l) =>
    ratio_upper hd (by omega) ha h e
  rcases hl with hl|hl
  · obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp hl
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at ho
    have hp := p.big
    have hq := hh (ho.1 q (by simp))
    have hr := hh (ho.2.1 r (by simp))
    have ht := low [3,5,7] (.cons (.inr hp) (.cons (.inr (by omega)) (.cons (.inr (by omega)) .nil)))
    norm_num [Den] at ht
    omega
  · obtain ⟨p,q,r,t,rfl⟩ := List.length_eq_four.mp hl
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at ho
    have hp := p.big
    have hq := hh (ho.1 q (by simp))
    have hr := hh (ho.2.1 r (by simp))
    have ht := hh (ho.2.2.1 t (by simp))
    have hn : t.p ≠ 9 := fun eq => (by decide : ¬ Nat.Prime 9) (eq ▸ t.prime)
    have hm : t.p ≠ 10 := fun eq => (by decide : ¬ Nat.Prime 10) (eq ▸ t.prime)
    have hw := low [3,5,7,11] (.cons (.inr hp) (.cons (.inr (by omega))
      (.cons (.inr (by omega)) (.cons (.inr (by omega)) .nil))))
    norm_num [Den] at hw
    omega

private def cutoff (r k m : ℕ) : Bool :=
  if k < 4^r then decide (k*(m+1)^(2*r) < 4^r*m^(2*r))
  else decide (4^r*(m+1)^(2*r) < k*m^(2*r))

private lemma copies {l : List Part} {m : ℕ}
    (h : ∀ b ∈ l, b.e=1 ∨ m ≤ b.p) :
    List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) (List.replicate l.length m) l := by
  induction l with
  | nil => exact .nil
  | cons b l ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (h b (by simp)) (ih (fun a ha => h a (by simp [ha])))

private lemma one_upper {p : ℕ} {l : List Part}
    (hp : ∀ a ∈ l, a.e = 1 → p ≤ a.p) :
    den l * p^l.length ≤ num l * (p+1)^l.length := by
  induction l with
  | nil => simp [num,den]
  | cons a l ih =>
    have ha : a.y*p ≤ a.x*(p+1) := by
      by_cases h : a.e=1
      · exact (a.ratio (hp a (by simp) h)).1
      · exact Nat.mul_le_mul (a.not_one h) (Nat.le_succ _)
    have hb := ih (fun b hh => hp b (by simp [hh]))
    rw [List.length_cons,pow_succ',pow_succ',num_cons,den_cons]
    convert Nat.mul_le_mul ha hb using 1 <;> ring

private lemma require {l : List Part} {k a m : ℕ}
    (hl : 3 ≤ l.length) (ha : 1 ≤ a) (h : den l = 2^l.length*a)
    (e : num l^2=k*a*(a-1)+1) (hk : 4 < k) (hc : cutoff l.length k m=true) :
    ∃ b ∈ l, b.p < m ∧ (if k<4^l.length then b.e=1 else b.e≠1) := by
  by_contra! hu
  rw [cutoff] at hc
  split at hc
  next hg =>
    have ht := one_upper (l:=l) (p:=m) (by
      intro b hb he
      by_contra! hh
      exact hu b hb hh (by simp [hg,he]))
    rw [h] at ht
    have h1 : num l^2 ≤ k*a^2 := by
      zify [ha] at e ⊢
      nlinarith
    have hx := Nat.pow_le_pow_left ht 2
    have hy := Nat.mul_le_mul_right ((m+1)^(2*l.length)) h1
    have hz := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true hc) (show 0<a^2 by positivity)
    rw [show (4:ℕ)^l.length = (2^l.length)^2 by rw [←pow_mul,mul_comm,pow_mul]; rfl,
      mul_comm 2 l.length,pow_mul,pow_mul] at hz
    rw [mul_comm 2 l.length,pow_mul] at hy
    nlinarith only [hx,hy,hz]
  next hg =>
    have ht := copies (l:=l) (m:=m) (by
      intro b hb
      by_cases he : b.e=1
      · exact Or.inl he
      exact Or.inr (le_of_not_gt fun hh => hu b hb hh (by simp [hg,he])))
    have hb := ratio_upper ht hl ha h e
    simp only [Den,List.map_replicate,List.prod_replicate] at hb
    have hh := of_decide_eq_true hc
    rw [mul_comm 2 l.length,pow_mul,pow_mul] at hh
    exact hh.not_ge hb

private def weight (s k p : ℕ) := if k<s^2 then p else p+1
private def factor (s k p : ℕ) := if k<s^2 then p+1 else p

private def controls (s k P F : ℕ) : ℕ → Bool
  | 0 => true
  | p+1 =>
    (p < 3 || !(eligible k p) || (
      F%p == 0 && (k<s^2 || F%(p*p) != 0) &&
      (let w := weight s k p
       let d := delta s k (factor s k p) w
       decide (327680*(w:ℤ)^3 + w*d ≤ P*d)))) && controls s k P F p

private lemma controls_ok {s k P F m p : ℕ} (hc : controls s k P F m=true)
    (hp : 3 ≤ p) (hm : p < m) (he : eligible k p=true) :
    p ∣ F ∧ (s^2 ≤ k → ¬p*p ∣ F) ∧
      (let w := weight s k p
       let d := delta s k (factor s k p) w
       327680*(w:ℤ)^3 + w*d ≤ P*d) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [controls,Bool.and_eq_true] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h|rfl
    · exact ih hc.2 h
    simp only [decide_eq_false (not_lt.mpr hp),he,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
    exact ⟨Nat.dvd_of_mod_eq_zero hc.1.1.1, fun h h' =>
      (hc.1.1.2.resolve_left (not_lt.mpr h)) (Nat.mod_eq_zero_of_dvd h'),hc.1.2⟩

private lemma pass_filter {r k p F n e : ℕ} (he : if k<4^r then e=1 else e≠1)
    (hp : p.Prime) (hd : p^e ∣ n) (h0 : 0<e) (hF : p ∣ F) (hF' : 4^r ≤ k → ¬p*p ∣ F) :
    (if k < 4^r then Nat.gcd (2*n) F == 1 else F % Nat.gcd (2*n) (F*F) == 0) = false := by
  split
  next h =>
    have ht := (dvd_pow_self p h0.ne').trans hd
    have hq := Nat.dvd_gcd (dvd_mul_of_dvd_right ht 2) hF
    exact beq_eq_false_iff_ne.mpr (fun hh => hp.not_dvd_one (hh ▸ hq))
  next h =>
    rw [if_neg h] at he
    have ht : p*p ∣ n := by rw [←pow_two]; exact (pow_dvd_pow p (by omega : 2≤e)).trans hd
    have hq := Nat.dvd_gcd (dvd_mul_of_dvd_right ht 2) (mul_dvd_mul hF hF)
    exact beq_eq_false_iff_ne.mpr (fun hh => hF' (le_of_not_gt h) (hq.trans (Nat.dvd_of_mod_eq_zero hh)))

private lemma few {l : List Part} (hl : l.length=2 ∨ l.length=3) (t : ℕ) :
    Ap (num l) (den l) t 27 64 16 (weights l) := by
  rcases hl with hl|hl
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    have h := ap_mul (D:=16) (part_approx a t) (part_approx b t)
      (by decide) (by decide) (by decide)
    simp only [num,den,weights,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,List.append_nil] at *
    obtain ⟨hh,u,v,hu,hv,hc,he,hi,hcl⟩ := h
    exact ⟨by omega,u,v,hu,hv,hc,by omega,hi,hcl⟩
  · exact three l hl t

private def extra (s k : ℕ) (b : Part) : List ℕ :=
  if k < s^2 then [] else [b.x]

private lemma focused (b : Part) {s k : ℕ}
    (he : if k<s^2 then b.e=1 else b.e≠1) (t : ℕ) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ v ≤ weight s k b.p * cost t (extra s k b) ∧
      (cost t (extra s k b)=1 → u=factor s k b.p ∧ v=weight s k b.p) ∧
      3*u ≤ 4*v ∧ Close b.x b.y u v t 3 := by
  have hb := b.big
  have hx := b.size
  have h := b.ratio b.big
  by_cases hk : k<s^2
  · rw [if_pos hk] at he
    refine ⟨b.p+1,b.p,by omega,by omega,by simp [weight,cost,extra,hk],
      by simp [factor,weight,hk],by omega,?_⟩
    simp [Close,Part.x,he,b.plus he,mul_comm ((b.p:ℤ)+1)]
    positivity
  by_cases ht : b.x < t
  · refine ⟨b.y,b.x,b.ypos,by omega,?_,?_,by nlinarith [h.1],?_⟩
    · simp [weight,extra,cost,hk,ht]; nlinarith
    · simp [extra,hk,cost,ht]; omega
    · simp [Close,mul_comm (b.y:ℤ)]; positivity
  refine ⟨b.p,b.p+1,by omega,by omega,by simp [weight,cost,extra,hk,ht],
    by simp [factor,weight,hk],by omega,?_⟩
  have ha := b.eqn
  change (b.p+1)*b.y = b.p*b.x+_ at ha
  have hb : (b.p+1)*b.y ≤ b.p*b.x+3*(b.p+1) := by split at ha <;> omega
  have hc := b.low
  unfold Close
  push_cast
  zify at hb hc ht
  rw [abs_of_nonneg (by nlinarith only [hc] : 0 ≤ (b.y:ℤ)*(b.p+1)-b.x*b.p)]
  exact (mul_le_mul_of_nonneg_right
    (show (b.y:ℤ)*(b.p+1)-b.x*b.p ≤ 3*(b.p+1) by linarith) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))

private lemma profile (b : Part) (l : List Part) (hl : l.length=2 ∨ l.length=3)
    {n h k s a : ℕ} (N : 0<n) (hn : n=b.x*num l) (hh : h=b.y*den l)
    (ha : 1 ≤ a) (eq : n^2=k*a*(a-1)+1) (root : h=s*a)
    (hk : k<1024) (hs : s=8 ∨ s=16) (he : if k<s^2 then b.e=1 else b.e≠1)
    (t : ℕ) (ht : t∈extra s k b ++ weights l) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v ≤ weight s k b.p * cost t (extra s k b ++ weights l) ∧
    (cost t (extra s k b ++ weights l)=1 → u=factor s k b.p ∧ v=weight s k b.p) ∧
    delta s k u v * t ≤ 327680*(v:ℤ)^2 := by
  obtain ⟨h0,u,v,hu,hv,hc,hv',hu1,hcl⟩ := few hl t
  obtain ⟨a',b',ha',hb',hc',hut,hs',hf⟩ := focused b he t
  refine ⟨a'*u,b'*v,by positivity,by positivity,?_,?_,?_⟩
  · simpa [cost,mul_assoc] using Nat.mul_le_mul hc' hc
  · intro hh'
    rw [show cost t (extra s k b ++ weights l) = cost t (extra s k b)*cost t (weights l)
      by simp [cost]] at hh'
    have h₁ : cost t (extra s k b)=1 := Nat.eq_one_of_dvd_one ⟨_,hh'.symm⟩
    rw [h₁,one_mul] at hh'
    have hv1 : v=1 := by omega
    rw [hu1 hv1,hv1,mul_one,mul_one]
    exact hut h₁
  have hc0 := close_mul (D:=30) hf hcl hs' h0 (by decide) (by decide) (by decide)
  rw [← hn,← hh] at hc0
  have hupper : h ≤ 4*n := by
    rw [hn,hh]
    nlinarith only [Nat.mul_le_mul (b.ratio b.big).1 h0,Nat.zero_le (b.x*num l)]
  have hr : a'*u ≤ 4*(b'*v) := by
    nlinarith only [Nat.mul_le_mul hs' hv',Nat.zero_le (b'*v)]
  have hlo : t ≤ n := by
    rw [hn]
    rcases List.mem_append.mp ht with hh|hh
    · unfold extra at hh
      split at hh
      · contradiction
      · rw [List.mem_singleton.mp hh]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (hn ▸ N))
    · exact (weight_le hh).trans (Nat.le_mul_of_pos_left _ (b.prime.pos.trans_le b.size))
  exact gap N hlo hk hs ha eq root hupper hr hc0

private def count (r k : ℕ) := if k<4^r then 2*r-3 else 2*r-2

private lemma height_bound {k r P F m bnd : ℕ} (hk : 4 < k) (hk' : k<1024)
    (ns : ¬IsSquare k) (hr : r=3 ∨ r=4)
    (hc : cutoff r k m=true) (hf : controls (2^r) k P F m=true)
    (hb : 2*step^[count r k] P ≤ 2^bnd)
    {l : List Part} (hl : l.length=r) (hel : ∀ b∈l,eligible k b.p=true)
    {a : ℕ} (ha : 1≤a) (h : den l=2^r*a) (eq : num l^2=k*a*(a-1)+1) :
    2*num l ≤ 2^bnd ∧
    (if k<4^r then Nat.gcd (2*num l) F == 1 else F % Nat.gcd (2*num l) (F*F) == 0) = false := by
  subst r
  have hs : 2^l.length=8 ∨ 2^l.length=16 := by rcases hr with h|h <;> rw [h] <;> decide
  have hs' : (2^l.length)^2 = 4^l.length := by rw [←pow_mul,mul_comm,pow_mul];rfl
  obtain ⟨b,hb',hp,he⟩ := require (by omega) ha h eq hk hc
  obtain ⟨hF,hF',hd⟩ := controls_ok hf b.big hp (hel b hb')
  refine ⟨?_,pass_filter he b.prime (List.dvd_prod (List.mem_map_of_mem (f:=Part.x) hb')) b.pos hF
    (by simpa only [hs'] using hF')⟩
  rw [←hs'] at he
  classical
  let z := l.erase b
  have perm : l.Perm (b::z) := List.perm_cons_erase hb'
  have hz : z.length+1=l.length := by simpa using perm.length_eq.symm
  have hn : num l=b.x*num z :=
    ((perm.map _).prod_eq).trans (num_cons b z)
  have hy : den l=b.y*den z :=
    ((perm.map _).prod_eq).trans (den_cons b z)
  have hn0 : 0<num l := by by_contra! h; rw [show num l=0 by omega] at eq; simp at eq
  let R := extra (2^l.length) k b ++ weights z
  have hw : R.length=count l.length k+1 := by
    have hwe : (weights z).length=2*z.length := by
      suffices ∀ w, (weights w).length=2*w.length from this z
      intro w
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [show weights (a::w)=a.p::a.x::weights w by simp [weights]]
        simp only [List.length_cons,ih]
        omega
    simp only [R,extra,hs',count,List.length_append,hwe]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  have prof := profile b z (by omega) hn0 hn hy ha eq h hk' hs he
  obtain ⟨q,w,hq,hle⟩ := peel (w:=R) (by intro h; simp [h] at hw)
  obtain ⟨u,v,hu,hv,_,h₀,hg⟩ := prof q (hq.mem_iff.mpr (by simp))
  obtain ⟨rfl,rfl⟩ := h₀ (cost_one hle)
  let V := weight (2^l.length) k b.p
  have hB : V*(q+1) ≤ P := by
    have hd' := delta_one (s:=2^l.length) (v:=V) ns hu
    dsimp only [V]
    zify
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by decide : (0:ℤ)<1) hd')
    dsimp only at hd
    linarith only [hd,mul_le_mul_of_nonneg_left hg (by positivity : 0≤(weight (2^l.length) k b.p:ℤ))]
  have hP := (Nat.mul_pos hv (Nat.succ_pos q)).trans_le hB
  have gr : P*total w ≤ step^[count l.length k] P := by
    apply growth _ (by have := hq.length_eq; simp only [List.length_cons] at this; omega) hP
    intro t ht
    obtain ⟨U,W,hU,hW,hcW,_,heW⟩ := prof t (hq.mem_iff.mpr (by simp [ht]))
    change W ≤ V*cost t R at hcW
    rw [cost_perm hq] at hcW
    have hW' := hcW.trans ((cost_tail V t).trans (Nat.mul_le_mul_right _ hB))
    have hdW := delta_one (s:=2^l.length) (v:=W) ns hU
    zify at hW' ⊢
    exact (le_mul_of_one_le_left (Nat.cast_nonneg t) hdW).trans
      (heW.trans (by gcongr))
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  have heq : b.x ≤ V*total (extra (2^l.length) k b) := by
    dsimp only [extra,V,weight]
    split
    next hs => rw [if_pos hs] at he; simp [total,Part.x,he]
    next hs =>
      simp only [total,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hx : num l ≤ V*total R := by
    rw [hn]
    simpa [R,total,mul_assoc] using Nat.mul_le_mul heq (total_bound z)
  refine hx.trans ?_
  rw [total_perm hq,show total (q::w)=(q+1)*total w by simp [total],← mul_assoc]
  exact (Nat.mul_le_mul_right _ hB).trans gr

private def Pass (r k : ℕ) : Prop :=
  4 < k → k < 1024 → ¬IsSquare k → r=3 ∨ r=4 →
    ∀ (l : List Part), l.length=r → l.Pairwise (fun a b => a.p < b.p) →
      Odd (num l) → ∀ a : ℕ, 1≤a → den l=2^r*a → num l^2 ≠ k*a*(a-1)+1

private inductive Plan
  | excludeCase
  | isSq (v : ℕ)
  | go (u v P F m bnd : ℕ)

open Plan

private def run (r k : ℕ) : Plan → Bool
  | excludeCase =>
    let D := thresholds k 3 r
    decide (4^r*(Den D)^2 < k*D.prod^2)
  | isSq v => k == v^2
  | go u v P F m bnd => cutoff r k m && controls (2^r) k P F m &&
    decide (2*step^[count r k] P ≤ 2^bnd) && validate r F k u v bnd

private lemma certify {r k : ℕ} (z : Plan) (hz : run r k z=true) : Pass r k := by
  intro hk hk' ns hr l hl ho hn a ha he hw
  have ht : k*(2*a-1)^2+4 = (2*num l)^2+k := by
    zify [ha,show 1 ≤ 2*a by omega] at hw ⊢
    nlinarith only [hw]
  have hel : ∀ b ∈ l, eligible k b.p=true := fun b hb =>
    eligible_ok b.prime ((dvd_pow_self b.p b.pos.ne').trans
      (List.dvd_prod (List.mem_map_of_mem (f:=Part.x) hb))) ht
  cases z with
  | excludeCase =>
    subst r
    have hh := threshold_spec hel ho (x:=3) (fun b _ => b.big)
    have hm : List.Forall₂ (fun j (b : Part) => b.e=1 ∨ j ≤ b.p) (thresholds k 3 l.length) l := hh.imp (fun _ _ h => Or.inr h)
    exact (of_decide_eq_true (by simpa [run] using hz :
      decide (4^l.length*(Den (thresholds k 3 l.length))^2 <
      k*(thresholds k 3 l.length).prod^2)=true)).not_ge
        (ratio_upper hm (by omega) ha he hw)
  | isSq v =>
    simp only [run,beq_iff_eq] at hz
    exact ns ⟨v,by simpa [pow_two] using hz⟩
  | go u v P F m bnd =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hz
    obtain ⟨hb,hg⟩ := height_bound hk hk' ns hr hz.1.1.1 hz.1.1.2 hz.1.2 hl hel ha he hw
    have hs := (safe_step (safe_of_validate hz.2 hk hk' hb ht) hb).1
    have hc := accept (by omega : l.length≤4) ho
    rw [hl,he] at hc
    have := Nat.odd_iff.mp hn
    have hu : 2^(r-1)*(2*a-1+1) = 2^r*a := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*a),←mul_assoc,←pow_succ,
        Nat.sub_add_cancel (by omega : 1≤r)]
    rw [test,hg,hu] at hs
    simp [hc,show (2*a-1)%2=1 by omega,show (2*num l)%4=2 by omega] at hs

private def runs (r k : ℕ) : List Plan → Bool
  | [] => true
  | z::zs => run r k z && runs r (k+1) zs

private def Block (r a b : ℕ) := ∀ k : ℕ, a ≤ k → k < b → Pass r k

private lemma section_ok (r a b : ℕ) (l : List Plan)
    (h : runs r a l=true ∧ b=a+l.length) : Block r a b := by
  induction l generalizing a with
  | nil => intro k hk hk'; simp at h; omega
  | cons z zs ih =>
    intro k hk hk'
    simp only [runs,Bool.and_eq_true,List.length_cons] at h
    rcases hk.eq_or_lt with rfl|ht
    · exact certify z h.1.1
    · exact ih (a+1) ⟨h.1.2,by omega⟩ k ht hk'

private lemma merge {r a b c : ℕ} (l : Block r a c) (t : Block r c b) : Block r a b := by
  intro k hk hk'
  rcases lt_or_ge k c with hl|hr
  · exact l k hk hl
  · exact t k hr hk'

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_5 : Block 3 5 64 :=
 (merge (c:=34)
 (section_ok 3 5 34 [go 9 4 1 1 3 240,
   go 5 2 1 1 3 240,
   go 8 3 1 1 3 240,
   go 3 1 1 1 3 240,
   isSq 3,
   go 19 6 1 1 3 240,
   go 10 3 1 1 3 240,
   go 7 2 1 1 4 240,
   go 649 180 24045 3 4 633,
   go 15 4 1 1 4 240,
   go 4 1 1 1 4 240,
   isSq 4,
   go 33 8 1 1 5 240,
   go 17 4 1 1 5 240,
   go 170 39 1 1 5 240,
   go 9 2 1 1 5 240,
   go 55 12 1 1 5 240,
   go 197 42 50699 15 6 662,
   go 24 5 1 1 6 240,
   go 5 1 1 1 6 240,
   isSq 5,
   go 51 10 1 1 7 240,
   go 26 5 65228 5 7 672,
   go 127 24 1 1 7 240,
   go 9801 1820 87816 35 8 683,
   go 11 2 1 1 8 240,
   go 1520 273 110596 21 8 692,
   go 17 3 91434 5 9 685,
   go 23 4 1 1 9 240] (by decide +kernel))
 (section_ok 3 34 64 [go 35 6 1 1 9 240,
   go 6 1 1 1 10 240,
   isSq 6,
   go 73 12 152841 5 11 705,
   go 37 6 191975 77 12 714,
   go 25 4 204965 11 12 716,
   go 19 3 138244 3 13 701,
   go 2049 320 1 1 13 240,
   go 13 2 465460 715 14 748,
   go 3482 531 301485 1001 15 731,
   go 199 30 1 1 16 240,
   go 161 24 439048 91 17 746,
   go 24335 3588 1 1 18 240,
   go 48 7 492640 85 19 750,
   go 7 1 546856 187 21 754,
   isSq 7,
   go 99 14 1756168 437437 24 800,
   go 50 7 1 1 26 240,
   go 649 90 1021254 15295 29 779,
   go 66249 9100 3894137 493493 32 831,
   go 485 66 13629452 16445 35 880,
   go 89 12 19997596 8177 40 895,
   go 15 2 4499470 16112057 45 836,
   go 151 20 3893464 2218745381615 52 831,
   go 19603 2574 23412073 86106598752987579 61 901,
   go 530 69 31147544 6114107983116496834933 74 912,
   go 31 4 45407913 16520870708027017794170150761 93 926,
   go 1766319049 226153980 1129201706 399268089433088389391754531912892036039847 125 1052,
   go 63 8 404223616 28989001819715498387205343461236010260038442903141754242851297087765 189 1012,
   go 8 1 10487721088 100205180788428082149301442883979480180605876228337791726396385351796234088975205572870775606742722186190572794577968125786036020952652659131103489 381 1138] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_64 : Block 3 64 128 :=
 (merge (c:=96)
 (merge (c:=80)
 (merge (c:=72)
 (section_ok 3 64 72 [isSq 8,
   go 129 16 3597878492 437841620224679513122407768536473130107026497642029078430857869632527734426496932524390689267379235095582401391964931215249864123880500080348704373131 387 3306,
   go 65 8 304831660 53171910406211595175785169325841131199837087531587430405707300386013921 195 3017,
   go 48842 5967 1329194955 80705981651984966207519625246794361638974815 131 3189,
   go 33 4 26598348 2839419103560320217861327533 99 2732,
   go 7775 936 8792438 3962686055553598921847 80 2603,
   go 251 30 6966456 98312990971917227 67 2576,
   go 3480 413 84562601 2778274379982101 58 2867] (by decide +kernel))
 (section_ok 3 72 80 [go 17 2 26542099 83130712555 51 2732,
   go 2281249 267000 2584079 304563539 46 2460,
   go 3699 430 2022587 37 41 2431,
   go 26 3 4015835 3023603 38 2511,
   go 57799 6630 28311565 6556407 35 2740,
   go 351 40 1269081 1964315 32 2377,
   go 53 6 1106227 3451 30 2361,
   go 80 9 1114208 20995 28 2361] (by decide +kernel)))
 (section_ok 3 80 96 [go 9 1 953259 39767 27 2343,
   isSq 9,
   go 163 18 802039 279565 24 2323,
   go 82 9 684693 11 23 2305,
   go 55 6 544297 13 22 2278,
   go 285769 30996 2431489 399 21 2453,
   excludeCase,
   go 28 3 1004632 124355 20 2349,
   excludeCase,
   go 500001 53000 383375 221 18 2237,
   excludeCase,
   excludeCase,
   go 1151 120 17694727 5005 17 2685,
   go 12151 1260 283391 143 16 2201,
   go 2143295 221064 328974 3003 16 2219,
   excludeCase] (by decide +kernel)))
 (section_ok 3 96 128 [excludeCase,
   go 62809633 6377352 584956 715 14 2286,
   excludeCase,
   go 10 1 222223 7 14 2173,
   isSq 10,
   excludeCase,
   go 101 10 287726 35 13 2203,
   go 227528 22419 216206 33 13 2170,
   go 51 5 239124 55 12 2182,
   excludeCase,
   go 32080051 3115890 152806 7 12 2129,
   go 962 93 190785 5 12 2155,
   go 1351 130 140286 7 11 2119,
   excludeCase,
   excludeCase,
   excludeCase,
   go 127 12 1310725 15 11 2380,
   excludeCase,
   excludeCase,
   go 1126 105 109022 7 10 2090,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 11,
   go 243 22 94884 35 9 2074,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 4730624 419775 81268 35 9 2056] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_128 : Block 3 128 192 :=
 (merge (c:=160)
 (section_ok 3 128 160 [excludeCase,
   go 16855 1484 76857 35 9 2049,
   go 6499 570 143645 3 8 2122,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 12,
   excludeCase,
   excludeCase,
   excludeCase,
   go 73 6 68094 3 7 2035,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 46698728731849 3726964292220 53916 15 7 2008,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 160 192 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 13,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_192 : Block 3 192 256 :=
 (merge (c:=224)
 (section_ok 3 192 224 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 14,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 224 256 [excludeCase,
   isSq 15,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_256 : Block 3 256 272 :=
 (section_ok 3 256 272 [isSq 16,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_272 : Block 3 272 300 :=
 (section_ok 3 272 300 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 17,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_300 : Block 3 300 330 :=
 (section_ok 3 300 330 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 18,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_330 : Block 3 330 360 :=
 (section_ok 3 330 360 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_360 : Block 3 360 400 :=
 (section_ok 3 360 400 [excludeCase,
   isSq 19,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_400 : Block 3 400 470 :=
 (merge (c:=435)
 (section_ok 3 400 435 [isSq 20,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 435 470 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 21,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_470 : Block 3 470 560 :=
 (merge (c:=515)
 (section_ok 3 470 515 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 22,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 515 560 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 23,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_560 : Block 3 560 720 :=
 (merge (c:=640)
 (merge (c:=600)
 (section_ok 3 560 600 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 24,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 600 640 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 25,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=680)
 (section_ok 3 640 680 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 26,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 680 720 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_720 : Block 3 720 880 :=
 (merge (c:=800)
 (merge (c:=760)
 (section_ok 3 720 760 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 27,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 760 800 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 28,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=840)
 (section_ok 3 800 840 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 840 880 [excludeCase,
   isSq 29,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run3_880 : Block 3 880 1024 :=
 (merge (c:=952)
 (merge (c:=916)
 (section_ok 3 880 916 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 30,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 916 952 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=988)
 (section_ok 3 952 988 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 31,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 3 988 1024 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

private lemma all3 : Block 3 5 1024 :=
  (merge (c:=330) (merge (c:=192) (merge (c:=64) run3_5 (merge (c:=128) run3_64 run3_128)) (merge (c:=272) (merge (c:=256) run3_192 run3_256) (merge (c:=300) run3_272 run3_300))) (merge (c:=470) (merge (c:=360) run3_330 (merge (c:=400) run3_360 run3_400)) (merge (c:=720) (merge (c:=560) run3_470 run3_560) (merge (c:=880) run3_720 run3_880))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_5 : Block 4 5 64 :=
 (merge (c:=34)
 (merge (c:=19)
 (merge (c:=12)
 (merge (c:=8)
 (section_ok 4 5 8 [go 9 4 1 1 3 2218,
   go 5 2 1 1 3 2218,
   go 8 3 1 1 3 2218] (by decide +kernel))
 (section_ok 4 8 12 [go 3 1 1 1 3 2218,
   isSq 3,
   go 19 6 1 1 3 2218,
   go 10 3 1 1 3 2218] (by decide +kernel)))
 (merge (c:=15)
 (section_ok 4 12 15 [go 7 2 1 1 3 2218,
   go 649 180 1 1 3 2218,
   go 15 4 1 1 3 2218] (by decide +kernel))
 (section_ok 4 15 19 [go 4 1 1 1 3 2218,
   isSq 4,
   go 33 8 1 1 3 2218,
   go 17 4 1 1 3 2218] (by decide +kernel))))
 (merge (c:=26)
 (section_ok 4 19 26 [go 170 39 1 1 3 2218,
   go 9 2 1 1 3 2218,
   go 55 12 1 1 3 2218,
   go 197 42 1 1 3 2218,
   go 24 5 1 1 3 2218,
   go 5 1 1 1 3 2218,
   isSq 5] (by decide +kernel))
 (merge (c:=30)
 (section_ok 4 26 30 [go 51 10 1 1 4 2218,
   go 26 5 1 1 4 2218,
   go 127 24 1 1 4 2218,
   go 9801 1820 1 1 4 2218] (by decide +kernel))
 (section_ok 4 30 34 [go 11 2 1 1 4 2218,
   go 1520 273 4897 3 4 5197,
   go 17 3 1 1 4 2218,
   go 23 4 1 1 4 2218] (by decide +kernel)))))
 (merge (c:=49)
 (merge (c:=41)
 (merge (c:=37)
 (section_ok 4 34 37 [go 35 6 1 1 4 2218,
   go 6 1 1 1 4 2218,
   isSq 6] (by decide +kernel))
 (section_ok 4 37 41 [go 73 12 1 1 4 2218,
   go 37 6 1 1 4 2218,
   go 25 4 1 1 4 2218,
   go 19 3 5320 3 4 5226] (by decide +kernel)))
 (section_ok 4 41 49 [go 2049 320 1 1 4 2218,
   go 13 2 1 1 4 2218,
   go 3482 531 1 1 5 2218,
   go 199 30 1 1 5 2218,
   go 161 24 1 1 5 2218,
   go 24335 3588 1 1 5 2218,
   go 48 7 1 1 5 2218,
   go 7 1 1 1 5 2218] (by decide +kernel)))
 (merge (c:=56)
 (section_ok 4 49 56 [isSq 7,
   go 99 14 1 1 5 2218,
   go 50 7 1 1 5 2218,
   go 649 90 1 1 5 2218,
   go 66249 9100 1 1 5 2218,
   go 485 66 1 1 5 2218,
   go 89 12 1 1 5 2218] (by decide +kernel))
 (section_ok 4 56 64 [go 15 2 1 1 5 2218,
   go 151 20 1 1 5 2218,
   go 19603 2574 6433 3 5 5293,
   go 530 69 1 1 5 2218,
   go 31 4 1 1 6 2218,
   go 1766319049 226153980 1 1 6 2218,
   go 63 8 9833 5 6 5441,
   go 8 1 1 1 6 2218] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_64 : Block 4 64 128 :=
 (merge (c:=96)
 (merge (c:=80)
 (merge (c:=72)
 (section_ok 4 64 72 [isSq 8,
   go 129 16 1 1 6 2218,
   go 65 8 1 1 6 2218,
   go 48842 5967 10276 15 6 5457,
   go 33 4 1 1 6 2218,
   go 7775 936 1 1 6 2218,
   go 251 30 1 1 6 2218,
   go 3480 413 1 1 6 2218] (by decide +kernel))
 (merge (c:=76)
 (section_ok 4 72 76 [go 17 2 10762 5 6 5473,
   go 2281249 267000 1 1 6 2218,
   go 3699 430 1 1 6 2218,
   go 26 3 1 1 7 2218] (by decide +kernel))
 (section_ok 4 76 80 [go 57799 6630 8135 3 7 5375,
   go 351 40 11295 5 7 5490,
   go 53 6 1 1 7 2218,
   go 80 9 11524 5 7 5497] (by decide +kernel))))
 (merge (c:=88)
 (section_ok 4 80 88 [go 9 1 1 1 7 2218,
   isSq 9,
   go 163 18 11885 5 7 5508,
   go 82 9 1 1 7 2218,
   go 55 6 1 1 7 2218,
   go 285769 30996 9376 3 7 5425,
   go 10405 1122 1 1 7 2218,
   go 28 3 12539 5 7 5527] (by decide +kernel))
 (section_ok 4 88 96 [go 197 21 1 1 8 2218,
   go 500001 53000 1 1 8 2218,
   go 19 2 1 1 8 2218,
   go 1574 165 1 1 8 2218,
   go 1151 120 16894 35 8 5631,
   go 12151 1260 1 1 8 2218,
   go 2143295 221064 17225 21 8 5638,
   go 39 4 1 1 8 2218] (by decide +kernel))))
 (merge (c:=112)
 (merge (c:=104)
 (merge (c:=100)
 (section_ok 4 96 100 [go 49 5 1 1 8 2218,
   go 62809633 6377352 14091 5 8 5568,
   go 99 10 1 1 8 2218,
   go 10 1 18112 7 8 5656] (by decide +kernel))
 (section_ok 4 100 104 [isSq 10,
   go 201 20 18493 7 9 5663,
   go 101 10 18690 35 9 5667,
   go 227528 22419 13490 3 9 5552] (by decide +kernel)))
 (section_ok 4 104 112 [go 51 5 15427 5 9 5599,
   go 41 4 1 1 9 2218,
   go 32080051 3115890 19520 7 9 5682,
   go 962 93 16081 5 9 5614,
   go 1351 130 19964 7 9 5690,
   go 158070671986249 15140424455100 1 1 9 2218,
   go 21 2 1 1 9 2218,
   go 295 28 1 1 10 2218] (by decide +kernel)))
 (merge (c:=120)
 (section_ok 4 112 120 [go 127 12 17303 15 10 5640,
   go 1204353 113296 21166 7 10 5710,
   go 1025 96 1 1 10 2218,
   go 1126 105 21688 7 10 5719,
   go 9801 910 1 1 10 2218,
   go 649 60 18726 5 10 5667,
   go 306917 28254 1 1 10 2218,
   go 120 11 1 1 10 2218] (by decide +kernel))
 (section_ok 4 120 128 [go 11 1 23115 7 11 5741,
   isSq 11,
   go 243 22 23739 35 11 5750,
   go 122 11 1 1 11 2218,
   go 4620799 414960 1 1 11 2218,
   go 930249 83204 1 1 11 2218,
   go 449 40 1 1 11 2218,
   go 4730624 419775 25459 35 11 5775] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_128 : Block 4 128 192 :=
 (merge (c:=160)
 (merge (c:=144)
 (merge (c:=136)
 (merge (c:=132)
 (section_ok 4 128 132 [go 577 51 1 1 12 2218,
   go 16855 1484 26219 35 12 5785,
   go 6499 570 39501 33 12 5929,
   go 10610 927 36021 11 12 5897] (by decide +kernel))
 (section_ok 4 132 136 [go 23 2 24860 5 12 5767,
   go 2588599 224460 1 1 12 2218,
   go 145925 12606 28333 7 12 5812,
   go 244 21 1 1 13 2218] (by decide +kernel)))
 (merge (c:=140)
 (section_ok 4 136 140 [go 35 3 38296 77 13 5918,
   go 6083073 519712 38787 55 13 5923,
   go 47 4 39289 11 13 5927,
   go 77563250 6578829 110596 3 13 6290] (by decide +kernel))
 (section_ok 4 140 144 [go 71 6 1 1 13 2218,
   go 95 8 40879 77 13 5941,
   go 143 12 41438 55 14 5946,
   go 12 1 33143 7 14 5867] (by decide +kernel))))
 (merge (c:=152)
 (merge (c:=148)
 (section_ok 4 144 148 [isSq 12,
   go 289 24 48512 13 14 6001,
   go 145 12 49161 13 14 6006,
   go 97 8 49828 715 14 6010] (by decide +kernel))
 (section_ok 4 148 152 [go 73 6 138244 231 15 6368,
   go 25801741449 2113761020 51216 143 15 6020,
   go 49 4 38185 7 15 5917,
   go 1728148040 140634693 39033 7 15 5925] (by decide +kernel)))
 (merge (c:=156)
 (section_ok 4 152 156 [go 37 3 48002 55 15 5997,
   go 2177 176 48775 11 16 6003,
   go 21295 1716 55053 65 16 6045,
   go 249 20 42841 7 16 5957] (by decide +kernel))
 (section_ok 4 156 160 [go 25 2 1 1 16 2218,
   go 46698728731849 3726964292220 57643 1365 16 6061,
   go 7743 616 58562 143 17 6067,
   go 1324 105 59510 143 17 6073] (by decide +kernel)))))
 (merge (c:=176)
 (merge (c:=168)
 (merge (c:=164)
 (section_ok 4 160 164 [go 721 57 60490 143 17 6078,
   go 11775 928 1 1 17 2218,
   go 19601 1540 72118 455 17 6140,
   go 64080026 5019135 76056 187 18 6159] (by decide +kernel))
 (section_ok 4 164 168 [go 2049 160 77238 1309 18 6164,
   go 1079 84 1 1 18 2218,
   go 1700902565 132015642 79715 51 18 6175,
   go 168 13 105573 1105 19 6274] (by decide +kernel)))
 (merge (c:=172)
 (section_ok 4 168 172 [go 13 1 1 1 19 2218,
   isSq 13,
   go 339 26 92072 2717 20 6226,
   go 170 13 73866 1001 20 6148] (by decide +kernel))
 (section_ok 4 172 176 [go 24248647 1848942 196929 20995 20 6492,
   go 2499849 190060 76960 13 20 6163,
   go 1451 110 98527 3553 21 6249,
   go 2024 153 100285 8151 21 6256] (by decide +kernel))))
 (merge (c:=184)
 (merge (c:=180)
 (section_ok 4 176 180 [go 199 15 102107 133 21 6262,
   go 62423 4692 1462863 85 22 7195,
   go 1601 120 98711 119 22 6250,
   go 4190210 313191 930915 5 22 7037] (by decide +kernel))
 (section_ok 4 180 184 [go 161 12 110108 46189 23 6288,
   go 2469645423824185801 183567298683461940 104965 187 23 6272,
   go 27 2 269479 1045 23 6602,
   go 487 36 135097 29393 24 6360] (by decide +kernel)))
 (merge (c:=188)
 (section_ok 4 184 188 [go 24335 1794 112065 663 24 6295,
   go 9249 680 159658 19019 25 6419,
   go 7501 550 105759 143 25 6274,
   go 1682 123 123379 5 25 6328] (by decide +kernel))
 (section_ok 4 188 192 [go 4607 336 146946 299 26 6390,
   go 55 4 133675 323 26 6356,
   go 52021 3774 292701 161 27 6631,
   go 8994000 650783 140351 3553 27 6373] (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_192 : Block 4 192 256 :=
 (merge (c:=224)
 (merge (c:=208)
 (merge (c:=200)
 (merge (c:=196)
 (section_ok 4 192 196 [go 97 7 439048 8855 28 6773,
   go 6224323426849 448036604040 147730 8151 28 6391,
   go 195 14 151717 323 29 6401,
   go 14 1 172586 7429 29 6446] (by decide +kernel))
 (section_ok 4 196 200 [isSq 14,
   go 393 28 1756168 1956955 31 7259,
   go 197 14 215465 147407 31 6524,
   go 16266196520 1153080099 585394 39767 32 6874] (by decide +kernel)))
 (merge (c:=204)
 (section_ok 4 200 204 [go 99 7 439048 84847 32 6773,
   go 515095 36332 242914 130169 33 6566,
   go 19731763 1388322 238619 90915 34 6559,
   go 57 4 255954 7843 34 6584] (by decide +kernel))
 (section_ok 4 204 208 [go 4999 350 272600 226765 35 6606,
   go 39689 2772 259537 667 36 6589,
   go 59535 4148 278371 47957 37 6614,
   go 1151 80 373421 1829465 38 6716] (by decide +kernel))))
 (merge (c:=216)
 (merge (c:=212)
 (section_ok 4 208 212 [go 649 45 425932 3812369 39 6763,
   go 46551 3220 341082 481 39 6685,
   go 29 2 351511 9139 40 6695,
   go 278354373650 19162705353 377326 3949491 41 6720] (by decide +kernel))
 (section_ok 4 212 216 [go 66249 4550 420523 28632624085 42 6758,
   go 194399 13320 1434689 68043695489 44 7188,
   go 695359189925 47533775646 2725900 3012954659 45 7413,
   go 44 3 27258892 8136197399 46 8221] (by decide +kernel)))
 (merge (c:=220)
 (section_ok 4 216 220 [go 485 33 472289 58642669 47 6799,
   go 3844063 260952 519163 7557337505 48 6832,
   go 126003 8534 1048430 1576640468175619 50 7078,
   go 74 5 2117405 10083603673 51 7325] (by decide +kernel))
 (section_ok 4 220 224 [go 89 6 580368 872196460359 53 6871,
   go 1665 112 653399 63836474265323 54 6913,
   go 149 10 2902888 218387938276105 56 7435,
   go 224 15 1621439 455092284278593 58 7231] (by decide +kernel)))))
 (merge (c:=240)
 (merge (c:=232)
 (merge (c:=228)
 (merge (c:=226)
 (section_ok 4 224 226 [go 15 1 1124878 39757018777333 60 7103,
   isSq 15] (by decide +kernel))
 (section_ok 4 226 228 [go 451 30 887278 4586610126478897 64 7020,
   go 226 15 1390835 146613042427501195 67 7177] (by decide +kernel)))
 (merge (c:=230)
 (section_ok 4 228 230 [go 151 10 14374052 15320084850614263 69 7996,
   go 5848201 386460 7593847 148261786368433727385 72 7773] (by decide +kernel))
 (section_ok 4 230 232 [go 91 6 1217070 2233872116593531909 75 7131,
   go 76 5 140472340 58969553054552728649063 78 8795] (by decide +kernel))))
 (merge (c:=236)
 (section_ok 4 232 236 [go 19603 1287 5853033 73091744294686132113467915 81 7681,
   go 1072400673 70255304 2866802 25300226354688362347177 85 7431,
   go 5201 340 6229528 3276463203156371627476677929 89 7703,
   go 46 3 1858890 8931151678426031634803101307 93 7279] (by decide +kernel))
 (section_ok 4 236 240 [go 561799 36570 7786904 1096464103306424707286766321559 98 7781,
   go 228151 14820 4003931 1460529992018342965089911194659131555 104 7548,
   go 11663 756 4236974 38784264295884687217528815844525726497 110 7568,
   go 6195120 400729 3103623 20961941529213901686346623991346680459 116 7459] (by decide +kernel))))
 (merge (c:=248)
 (merge (c:=244)
 (section_ok 4 240 244 [go 31 2 4251568 7279782836788427857072663274709111456547 124 7569,
   go 10085143557001249 649641205044600 6747182 134670179805388313339164674915535934797740109 132 7731,
   go 19601 1260 16336627 1854772341229254628854503511255140865320503495985 142 8041,
   go 70226 4505 38780353 801019325117539936057288984205332411265774769561091 154 8344] (by decide +kernel))
 (section_ok 4 244 248 [go 1766319049 113076990 282300458 594467680923405970605620389449161190364370821707298513649 167 9040,
   go 51841 3312 33223408 3966916038487383989828099631537559298742102713061503212179651180431 182 8290,
   go 88805 5662 27592822 645154842157440988688932928563260039428287575674404544672707400733541069988809 201 8225,
   go 85292 5427 42494840 271441242167487316904079916654317822152124591151791377878689289404892375522090935 224 8376] (by decide +kernel)))
 (merge (c:=252)
 (section_ok 4 248 252 [go 63 4 101055950 103603570662908295646258540452526500154568178155453254202325867196882446466896718016032630045033 252 8680,
   go 8553815 542076 366500936 38361972918956000462071105889756832390390363662877417489301719220073550784282816343851802407709548193185750122859 289 9132,
   go 39480499 2496966 450392305 228883254673812951266255791368398159373554005400851215081664091946793679404480539348048932569379189194385648835756342433640317 337 9204,
   go 3674890 231957 6492481480 194221128898407403879137960399632517593251871260518498580296958450554855450380320095591996590002570923019279463191681689872085848313223731433801262573755917975449 406 10139] (by decide +kernel))
 (merge (c:=254)
 (section_ok 4 252 254 [go 127 8 2621930368 5000621288098959696108796642169559133683457157913626237444369900859331833155154619741429711882708131825439099821354401242965272922807790619633455228906857161959938728265539561494167842810144433497280548365 508 9821,
   go 3222617399 202604220 1402718436 24002429785115126988041243884850423193320302014892967912176603594833971252714069990736311073392055147613934208104486212058033049763118806485771712584668167523668299236703863555647317765723245329169401579382923100509370471917333852101526410373652949889147338212626855103137298783 679 9602] (by decide +kernel))
 (section_ok 4 254 256 [go 255 16 4318505408 508676184920339828313483593818105307191587414112367025686504564395756798731551093019969320450186036071663290322245423798088064771391089489490714577728251048974111354205718906276791144978419504889189703306499400599445780719716195455321672043987781323792964105072905327929119739912380381165323412514968421780010779674348763237700469394457727667153278726970812398648106772842567872079655778410373983690774849361725305 1020 9996,
   go 16 1 56560068571 688121406509681388165555684190159233605646765442221596372224279536293234065413490206202567390505273402045752404001164853142435665084618909620330036252144575125100890126696699193710952549178907776982828805848410125909004094757085950070910088988958098326646366967535747996374686519792436763230637375401375049324697693934698980055982571900544470253219853614275882260486688292669318436268330276899552061828123295927600250392485756621098800000292784177215291713385453580826230639237170678206437229167900372889301241727881163260192209884480050702739085163934079248147564860156792738136111464663620483610352345842977351453891286274013286954663662431480195917132856512142225692353253053434358287828108350382296967327250024676491325554423166734388586620523578779718700032882670669164045106082309095949741159166030305564629234928355933610488859819573896774068241 2044 10898] (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_256 : Block 4 256 272 :=
 (merge (c:=264)
 (merge (c:=260)
 (merge (c:=258)
 (section_ok 4 256 258 [isSq 16,
   go 513 32 24378620634 65534225179530235118215503520541514839910349202269176904217882439181080850839747187630853223388184719977258724127056650738810064043855231313277302902524777390003447701058998285854767867381837823437783962508981693212552446398612162006360366482133408719992919110106077725789023805978889561484502937071171954786793763021433821221317294495765353402380040215889298326909250454821352068875780531535210125682575362263802049275057513154319802930599312290808780042455282793846530112400093716925673201572989517584073874186300088127603348240076864028747789259994639085881973550263975237548875626925046559071608491873992866604784842207286046830680186268322632858448029208300310781276536844905326017767435367474872883536221123600100903519640568031330546173357878058770481424345913830707365212885043110051482098923404276193741128944451874988728635834716862307702351886265 2052 31825] (by decide +kernel))
 (merge (c:=259)
 (section_ok 4 258 259 [go 257 16 21811691779 282219346302312628622363471563254350830394681446062106834965558478799983563770086089939406636016344933370010432291434721010556539106170307189628641869819784032795284182770794397895282653079895294878184157063561545739352825198750003240654317065722539147427725285245707055814023668423636606866713950207151043558272686216981420177130205396244127832044585100894186031314225990267060703534733937949364415055961259167922882477 1028 31708] (by decide +kernel))
 (section_ok 4 259 260 [go 847225 52644 1807566776 16375624493802749716722024048268780373731071426401633778786615050184454934234247594352036486771098744602311361391507260634470352993234788658276739363915194191530537912166517946587700358390215935803534156334878588137108909057932614454414635139516000884866102743519633084310383158899 687 29088] (by decide +kernel))))
 (merge (c:=262)
 (merge (c:=261)
 (section_ok 4 260 261 [go 129 8 899469719 32352875170454034114261718740274260176886697935676802491332703770120296925872394814266388355933811633411182758166176210251555282539905682572208857540824441077623201998874404106668095156174327222884451293 516 28354] (by decide +kernel))
 (section_ok 4 261 262 [go 192119201 11891880 6954630963 472518137915857953796359744953987494694877941298722085260161058373099854735835723109439047576993162381938846492807800771848001712896138348351553516936026187457 414 30506] (by decide +kernel)))
 (section_ok 4 262 264 [go 104980517 6485718 140351865 28402964249589083371679253143604202744164736578941058719974696025913911265688186267612604019101328909922819031431713074502274707205 345 26401,
   go 139128 8579 403598252 22270674054758139721667081081974545671010038015392320375605986275419966280463117982675754134418561124052748489026473 297 27512] (by decide +kernel))))
 (merge (c:=268)
 (merge (c:=266)
 (merge (c:=265)
 (section_ok 4 264 265 [go 65 4 76207966 24623083357663581503157662844874920285217824014992729909933183265681803749982972143973659128953 260 25758] (by decide +kernel))
 (section_ok 4 265 266 [go 73738369 4529712 81825355 1905920768189829671688500681417857917804179787048652553037713976454515486007383517955019 232 25833] (by decide +kernel)))
 (section_ok 4 266 268 [go 685 42 73922409 177715243601810470568448373349961582973068963087344519140875654474105981685229 209 25726,
   go 2402 147 1725656551 411608545107522289473503862532762823164846045277874806693628964735 190 29040] (by decide +kernel)))
 (merge (c:=270)
 (section_ok 4 268 270 [go 4771081927 291440214 332298772 110747627548529958437773276261539961475958137781373102548786877 175 27307,
   go 13449 820 40127573 3127777806694738712699890989208819116892800234119361398977 162 25084] (by decide +kernel))
 (section_ok 4 270 272 [go 5291 322 528837008 45094211841927213178559287157784194613579975277577 150 27796,
   go 115974983600 7044978537 13468546 12333524519683023107472401865123698848678539871 140 23936] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_272 : Block 4 272 300 :=
 (merge (c:=286)
 (merge (c:=279)
 (merge (c:=275)
 (merge (c:=273)
 (section_ok 4 272 273 [go 33 2 6649616 301545409326888296773767744996721752793865 132 23193] (by decide +kernel))
 (section_ok 4 273 275 [go 727 44 10963302 50277137953528079984545662054433015537 124 23719,
   go 3959299 239190 260216501 166368708633776883095501085744966644701445721 118 27050] (by decide +kernel)))
 (merge (c:=277)
 (merge (c:=276)
 (section_ok 4 275 276 [go 199 12 10111299 309712023580180618215338804787444569563 112 23634] (by decide +kernel))
 (section_ok 4 276 277 [go 7775 468 5155835 5365120205284235618018195158649071 106 22926] (by decide +kernel)))
 (section_ok 4 277 279 [go 159150073798980475849 9562401173878027020 2088619 14197095517801601089306637665 101 21975,
   go 2501 150 2141520 69803324512585191715861343 97 22002] (by decide +kernel))))
 (merge (c:=282)
 (merge (c:=280)
 (section_ok 4 279 280 [go 1520 91 2087164 41774741721670147969240312565 93 21975] (by decide +kernel))
 (merge (c:=281)
 (section_ok 4 280 281 [go 251 15 6822085 97825829922811667163232241023 89 23220] (by decide +kernel))
 (section_ok 4 281 282 [go 2262200630049 134951575480 1500144 2973442392106269111644539 86 21627] (by decide +kernel))))
 (merge (c:=284)
 (section_ok 4 282 284 [go 2351 140 2630598 28196757342137449461933545 83 22218,
   go 138274082 8219541 1651730 177550795857537163028667 80 21729] (by decide +kernel))
 (section_ok 4 284 286 [go 24220799 1437240 21140666 393409452325403498025899 77 24410,
   go 2431 144 3300588 1101298953480611231137 75 22457] (by decide +kernel)))))
 (merge (c:=293)
 (merge (c:=289)
 (merge (c:=287)
 (section_ok 4 286 287 [go 561835 33222 6589776 898556281020810469 72 23184] (by decide +kernel))
 (merge (c:=288)
 (section_ok 4 287 288 [go 288 17 1037315 1815880645528690585 70 21239] (by decide +kernel))
 (section_ok 4 288 289 [go 17 1 1671857 48302425171063169561 68 21741] (by decide +kernel))))
 (merge (c:=291)
 (section_ok 4 289 291 [isSq 17,
   go 579 34 1144754 255814480925226223 64 21343] (by decide +kernel))
 (merge (c:=292)
 (section_ok 4 291 292 [go 290 17 1654590 2515237811294879 62 21730] (by decide +kernel))
 (section_ok 4 292 293 [go 2281249 133500 1085949 13716171478179885 61 21288] (by decide +kernel)))))
 (merge (c:=296)
 (merge (c:=294)
 (section_ok 4 293 294 [go 12320649 719780 1102748 85632451867 59 21304] (by decide +kernel))
 (section_ok 4 294 296 [go 4801 280 702067 2775498881101 58 20829,
   go 2024999 117900 628078 8345345532139 56 20712] (by decide +kernel)))
 (merge (c:=298)
 (section_ok 4 296 298 [go 3699 215 735030 17897182440203 55 20877,
   go 48599 2820 52891422 17026728566974945 54 25374] (by decide +kernel))
 (merge (c:=299)
 (section_ok 4 298 299 [go 335473872499 19433479650 529406 21460999 53 20532] (by decide +kernel))
 (section_ok 4 299 300 [go 415 24 551224 890254358089 52 20574] (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_300 : Block 4 300 330 :=
 (merge (c:=315)
 (merge (c:=307)
 (merge (c:=303)
 (merge (c:=301)
 (section_ok 4 300 301 [go 1351 78 1715957 21004186307 50 21769] (by decide +kernel))
 (section_ok 4 301 303 [go 5883392537695 339113108232 1297495 1315252653 49 21475,
   go 4276623 246092 1758494 7564894842505 48 21794] (by decide +kernel)))
 (merge (c:=305)
 (merge (c:=304)
 (section_ok 4 303 304 [go 2524 145 2817082 2009640757553 47 22290] (by decide +kernel))
 (section_ok 4 304 305 [go 57799 3315 419917 66209465 47 20288] (by decide +kernel)))
 (merge (c:=306)
 (section_ok 4 305 306 [go 489 28 656811 333149002589 46 20759] (by decide +kernel))
 (section_ok 4 306 307 [go 35 2 3495266 22243771 45 22517] (by decide +kernel)))))
 (merge (c:=311)
 (merge (c:=309)
 (merge (c:=308)
 (section_ok 4 307 308 [go 88529282 5052633 2000829 1567827085 44 21930] (by decide +kernel))
 (section_ok 4 308 309 [go 351 20 366966 14209739 43 20146] (by decide +kernel)))
 (section_ok 4 309 311 [go 64202725495 3652365444 357875 181383139 43 20120,
   go 848719 48204 406136 670849257 42 20253] (by decide +kernel)))
 (merge (c:=313)
 (merge (c:=312)
 (section_ok 4 311 312 [go 16883880 957397 320574 5355343 41 20004] (by decide +kernel))
 (section_ok 4 312 313 [go 53 3 637660 46805 40 20728] (by decide +kernel)))
 (section_ok 4 313 315 [go 32188120829134849 1819380158564160 561193 1218512009 40 20593,
   go 392499 22150 501102 1859834119 39 20474] (by decide +kernel)))))
 (merge (c:=322)
 (merge (c:=318)
 (merge (c:=316)
 (section_ok 4 315 316 [go 71 4 293952 6516107 39 19913] (by decide +kernel))
 (section_ok 4 316 318 [go 12799 720 285715 1087541 38 19883,
   go 248678907849 13967198980 379270 935 37 20181] (by decide +kernel)))
 (merge (c:=320)
 (merge (c:=319)
 (section_ok 4 318 319 [go 107 6 350837 393255863 37 20099] (by decide +kernel))
 (section_ok 4 319 320 [go 12901780 722361 241785 1581 36 19708] (by decide +kernel)))
 (section_ok 4 320 322 [go 161 9 207587 391 36 19547,
   excludeCase] (by decide +kernel))))
 (merge (c:=326)
 (merge (c:=324)
 (merge (c:=323)
 (section_ok 4 322 323 [go 323 18 189404 95 35 19451] (by decide +kernel))
 (section_ok 4 323 324 [go 18 1 301215 29029 34 19939] (by decide +kernel)))
 (section_ok 4 324 326 [isSq 18,
   go 649 36 365525 40579 34 20142] (by decide +kernel)))
 (merge (c:=328)
 (merge (c:=327)
 (section_ok 4 326 327 [go 325 18 182844 5681 33 19414] (by decide +kernel))
 (section_ok 4 327 328 [go 217 12 206113 650845 33 19540] (by decide +kernel)))
 (merge (c:=329)
 (section_ok 4 328 329 [go 163 9 202381 168538227 32 19521] (by decide +kernel))
 (section_ok 4 329 330 [go 2376415 131016 192281 715 32 19467] (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_330 : Block 4 330 360 :=
 (merge (c:=345)
 (merge (c:=337)
 (merge (c:=333)
 (merge (c:=331)
 (section_ok 4 330 331 [go 109 6 783991 84847 32 20945] (by decide +kernel))
 (section_ok 4 331 333 [go 2785589801443970 153109862634573 184462 6409 31 19423,
   go 13447 738 1446320 19285 31 21589] (by decide +kernel)))
 (merge (c:=335)
 (section_ok 4 333 335 [go 73 4 178214 11339 30 19387,
   go 63804373719695 3491219999244 175247 2369851 30 19369] (by decide +kernel))
 (merge (c:=336)
 (section_ok 4 335 336 [go 604 33 154257 4807 30 19235] (by decide +kernel))
 (section_ok 4 336 337 [go 55 3 149584 55913 29 19203] (by decide +kernel)))))
 (merge (c:=341)
 (merge (c:=339)
 (section_ok 4 337 339 [go 2063810353129713793 112422913565764752 1300568 780045 29 21477,
   excludeCase] (by decide +kernel))
 (merge (c:=340)
 (section_ok 4 339 340 [go 97970 5321 739093 1001 28 20883] (by decide +kernel))
 (section_ok 4 340 341 [go 285769 15498 132433 143 28 19075] (by decide +kernel))))
 (merge (c:=343)
 (section_ok 4 341 343 [go 10626551 575460 137572 5681 28 19115,
   go 37 2 120254 1105 28 18973] (by decide +kernel))
 (section_ok 4 343 345 [go 130576328 7050459 133291 437 27 19081,
   go 10405 561 355458 1547 27 20113] (by decide +kernel)))))
 (merge (c:=352)
 (merge (c:=348)
 (merge (c:=346)
 (section_ok 4 345 346 [go 6761 364 118397 209 27 18957] (by decide +kernel))
 (section_ok 4 346 348 [go 17299 930 294346 4389 27 19915,
   go 641602 34443 271046 124355 26 19828] (by decide +kernel)))
 (section_ok 4 348 352 [excludeCase,
   go 169648201 9081060 121909 299 26 18987,
   go 449 24 104986 187 26 18830,
   go 62425 3332 205864 572033 25 19539] (by decide +kernel)))
 (merge (c:=356)
 (merge (c:=354)
 (section_ok 4 352 354 [go 77617 4137 170148 65 25 19338,
   go 10157115393 540608704 183768 676039 25 19419] (by decide +kernel))
 (merge (c:=355)
 (section_ok 4 354 355 [go 258065 13716 193391 20995 25 19473] (by decide +kernel))
 (section_ok 4 355 356 [go 954809 50676 91587 39 24 18687] (by decide +kernel))))
 (section_ok 4 356 360 [go 500001 26500 110865 4807 24 18888,
   go 3401 180 243233 16445 24 19714,
   go 176579805797 9332532726 144889 1771 24 19169,
   excludeCase] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_360 : Block 4 360 400 :=
 (merge (c:=380)
 (merge (c:=370)
 (merge (c:=365)
 (merge (c:=362)
 (section_ok 4 360 362 [go 19 1 133585 133 23 19084,
   isSq 19] (by decide +kernel))
 (merge (c:=363)
 (section_ok 4 362 363 [go 723 38 426385 13585 23 20304] (by decide +kernel))
 (section_ok 4 363 365 [excludeCase,
   go 4954951 259710 90403 969 23 18673] (by decide +kernel))))
 (merge (c:=367)
 (section_ok 4 365 367 [go 23915529 1251796 111782 29393 23 18896,
   go 907925 47458 88207 247 22 18647] (by decide +kernel))
 (section_ok 4 367 370 [go 19019995568 992835687 1726321 85085 22 21775,
   go 1151 60 81659 2431 22 18566,
   excludeCase] (by decide +kernel))))
 (merge (c:=375)
 (merge (c:=372)
 (section_ok 4 370 372 [go 213859 11118 84122 4199 22 18597,
   excludeCase] (by decide +kernel))
 (merge (c:=373)
 (section_ok 4 372 373 [go 12151 630 842612 7315 21 21021] (by decide +kernel))
 (section_ok 4 373 375 [go 52387849 2712540 81298 627 21 18561,
   go 3365 174 86400 7 21 18625] (by decide +kernel))))
 (merge (c:=377)
 (section_ok 4 375 377 [excludeCase,
   excludeCase] (by decide +kernel))
 (merge (c:=378)
 (section_ok 4 377 378 [go 233 12 338661 5 21 20062] (by decide +kernel))
 (section_ok 4 378 380 [go 8749 450 72687 2431 21 18444,
   go 12941197220540690 664744650125541 273284 95095 20 19836] (by decide +kernel))))))
 (merge (c:=390)
 (merge (c:=385)
 (merge (c:=382)
 (merge (c:=381)
 (section_ok 4 380 381 [go 39 2 64039 143 20 18310] (by decide +kernel))
 (section_ok 4 381 382 [go 1015 52 74618 29393 20 18471] (by decide +kernel)))
 (merge (c:=383)
 (section_ok 4 382 383 [go 164998439999 8442054600 211919 255 20 19569] (by decide +kernel))
 (merge (c:=384)
 (section_ok 4 383 384 [go 18768 959 73116 2717 20 18450] (by decide +kernel))
 (section_ok 4 384 385 [go 4801 245 72388 3553 20 18439] (by decide +kernel)))))
 (merge (c:=387)
 (section_ok 4 385 387 [excludeCase,
   go 111555 5678 66322 7 19 18347] (by decide +kernel))
 (section_ok 4 387 390 [go 3482 177 154209 85 19 19235,
   go 62809633 3188676 65492 1547 19 18334,
   go 3287049 166660 55498 11 19 18160] (by decide +kernel))))
 (merge (c:=395)
 (merge (c:=392)
 (section_ok 4 390 392 [excludeCase,
   go 7338680 371133 56554 429 19 18180] (by decide +kernel))
 (section_ok 4 392 395 [go 99 5 121203 65 19 18981,
   go 46437143 2342444 62403 1547 19 18283,
   go 312086396361222451 15722685507826110 54808 143 19 18147] (by decide +kernel)))
 (merge (c:=397)
 (merge (c:=396)
 (section_ok 4 395 396 [go 159 8 61248 1309 18 18264] (by decide +kernel))
 (section_ok 4 396 397 [go 199 10 55562 91 18 18161] (by decide +kernel)))
 (section_ok 4 397 400 [go 838721786045180184649 42094239791738433660 99836 5 18 18777,
   excludeCase,
   excludeCase] (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_400 : Block 4 400 470 :=
 (merge (c:=435)
 (merge (c:=417)
 (merge (c:=408)
 (merge (c:=404)
 (section_ok 4 400 404 [isSq 20,
   go 801 40 58025 2431 18 18207,
   go 401 20 84873 6545 18 18607,
   excludeCase] (by decide +kernel))
 (merge (c:=406)
 (merge (c:=405)
 (section_ok 4 404 405 [go 201 10 80073 1105 18 18545] (by decide +kernel))
 (section_ok 4 405 406 [go 161 8 49232 143 17 18034] (by decide +kernel)))
 (section_ok 4 406 408 [go 59468095 2951352 48781 143 17 18024,
   go 2663 132 73811 455 17 18460] (by decide +kernel))))
 (merge (c:=412)
 (section_ok 4 408 412 [excludeCase,
   go 25052977273092427986049 1238789998647218582160 50538 273 17 18061,
   excludeCase,
   excludeCase] (by decide +kernel))
 (merge (c:=414)
 (section_ok 4 412 414 [go 103537981567 5100950232 65301 55 17 18331,
   excludeCase] (by decide +kernel))
 (section_ok 4 414 417 [go 24335 1196 45449 91 17 17950,
   excludeCase,
   go 5201 255 42043 77 16 17868] (by decide +kernel)))))
 (merge (c:=426)
 (merge (c:=421)
 (section_ok 4 417 421 [go 85322647 4178268 58550 715 16 18216,
   go 33857 1656 62793 39 16 18290,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 421 426 [go 3879474045914926879468217167061449 189073995951839020880499780706260 39531 7 16 17803,
   go 7022501 341850 53064 715 16 18113,
   go 4607 224 39557 77 16 17804,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=430)
 (merge (c:=428)
 (section_ok 4 426 428 [excludeCase,
   go 62 3 82896 2145 16 18582] (by decide +kernel))
 (section_ok 4 428 430 [go 1850887 89466 37953 77 16 17760,
   go 1524095 73584 46911 5 16 17983] (by decide +kernel)))
 (section_ok 4 430 435 [go 2862251 138030 39988 91 15 17815,
   excludeCase,
   go 1351 65 44690 65 15 17932,
   excludeCase,
   excludeCase] (by decide +kernel)))))
 (merge (c:=452)
 (merge (c:=443)
 (merge (c:=439)
 (merge (c:=437)
 (section_ok 4 435 437 [go 146 7 38540 1001 15 17776,
   go 158070671986249 7570212227550 121932 3 15 18988] (by decide +kernel))
 (section_ok 4 437 439 [go 4599 220 41422 35 15 17852,
   excludeCase] (by decide +kernel)))
 (section_ok 4 439 443 [excludeCase,
   excludeCase,
   isSq 21,
   go 883 42 38599 35 15 17778] (by decide +kernel)))
 (merge (c:=447)
 (merge (c:=445)
 (section_ok 4 443 445 [excludeCase,
   go 295 14 36183 1001 15 17710] (by decide +kernel))
 (section_ok 4 445 447 [go 43468489 2060604 230461 3003 14 19657,
   excludeCase] (by decide +kernel)))
 (section_ok 4 447 452 [excludeCase,
   excludeCase,
   go 71798771299708449 3388393513402120 32433 77 14 17595,
   excludeCase,
   excludeCase] (by decide +kernel))))
 (merge (c:=461)
 (merge (c:=456)
 (section_ok 4 452 456 [go 1204353 56648 33969 5 14 17644,
   excludeCase,
   go 16916040084175685 793909098494766 2097157 15 14 21980,
   excludeCase] (by decide +kernel))
 (section_ok 4 456 461 [go 1025 48 33455 1001 14 17628,
   go 6983244756398928218113 326662411570389853632 33246 715 14 17621,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (section_ok 4 461 470 [excludeCase,
   excludeCase,
   go 247512720456368 11502891625161 295378 21 14 19918,
   excludeCase,
   excludeCase,
   excludeCase,
   go 1625626 75225 28839 55 13 17471,
   excludeCase,
   excludeCase] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_470 : Block 4 470 560 :=
 (merge (c:=515)
 (merge (c:=492)
 (merge (c:=481)
 (merge (c:=475)
 (section_ok 4 470 475 [go 1691 78 25253 7 13 17332,
   excludeCase,
   go 306917 14127 137975 1155 13 19118,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 475 481 [excludeCase,
   excludeCase,
   go 8777860001 401910600 27166 385 13 17408,
   excludeCase,
   go 2989440 136591 26854 385 13 17396,
   excludeCase] (by decide +kernel)))
 (merge (c:=486)
 (section_ok 4 481 486 [go 1859131879201 84769117080 90011 3 13 18668,
   go 483 22 26400 55 13 17378,
   excludeCase,
   isSq 22,
   excludeCase] (by decide +kernel))
 (section_ok 4 486 492 [excludeCase,
   go 51906073840568 2352088722477 23926 5 12 17275,
   excludeCase,
   excludeCase,
   go 1039681 46968 66793 33 12 18355,
   excludeCase] (by decide +kernel))))
 (merge (c:=503)
 (section_ok 4 492 503 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 1201887 53912 22063 5 12 17190,
   excludeCase,
   go 4490 201 53097 33 12 18113,
   go 930249 41602 23969 77 12 17277,
   excludeCase,
   excludeCase] (by decide +kernel))
 (merge (c:=509)
 (merge (c:=506)
 (merge (c:=504)
 (section_ok 4 503 504 [excludeCase] (by decide +kernel))
 (merge (c:=505)
 (section_ok 4 504 505 [go 449 20 23488 55 12 17255] (by decide +kernel))
 (section_ok 4 505 506 [go 809 36 23371 77 12 17250] (by decide +kernel))))
 (section_ok 4 506 509 [excludeCase,
   go 1351 60 20469 35 12 17111,
   go 44757606858751 1985797689600 44062 3 12 17917] (by decide +kernel)))
 (section_ok 4 509 515 [excludeCase,
   excludeCase,
   excludeCase,
   go 665857 29427 22582 385 12 17214,
   excludeCase,
   excludeCase] (by decide +kernel)))))
 (merge (c:=537)
 (merge (c:=526)
 (section_ok 4 515 526 [excludeCase,
   excludeCase,
   go 590968985399 25990786260 37655 15 11 17752,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 19603 858 18467 5 11 17003,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 526 537 [go 84056091546952933775 3665019757324295532 32875 21 11 17609,
   go 528 23 17884 5 11 16969,
   excludeCase,
   isSq 23,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 1618804 69987 29172 21 11 17483,
   excludeCase] (by decide +kernel)))
 (merge (c:=548)
 (merge (c:=542)
 (section_ok 4 537 542 [go 192349463 8300492 16823 5 11 16904,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (merge (c:=545)
 (merge (c:=543)
 (section_ok 4 542 543 [go 4293183 184408 16499 35 11 16884] (by decide +kernel))
 (section_ok 4 543 545 [excludeCase,
   go 2449 105 26219 3 11 17371] (by decide +kernel)))
 (section_ok 4 545 548 [excludeCase,
   excludeCase,
   go 160177601264642 6848699678673 16111 35 11 16859] (by decide +kernel))))
 (section_ok 4 548 560 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 60756099699 2581279330 15598 35 10 16825,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_560 : Block 4 560 720 :=
 (merge (c:=640)
 (merge (c:=600)
 (merge (c:=580)
 (section_ok 4 560 580 [excludeCase,
   excludeCase,
   go 220938497 9319728 21804 15 10 17177,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 181124355061630786130 7579818350628982587 20111 3 10 17092,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 24,
   go 1153 48 14120 35 10 16720,
   excludeCase,
   excludeCase] (by decide +kernel))
 (merge (c:=590)
 (section_ok 4 580 590 [excludeCase,
   excludeCase,
   go 193 8 13835 35 10 16699,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 41423166067036218751 1706811823063746000 17408 21 10 16940] (by decide +kernel))
 (merge (c:=595)
 (section_ok 4 590 595 [excludeCase,
   excludeCase,
   go 73 3 13298 35 10 16657,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 595 600 [excludeCase,
   excludeCase,
   excludeCase,
   go 1574351 64380 16312 21 9 16872,
   excludeCase] (by decide +kernel)))))
 (section_ok 4 600 640 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 164076033968 6659640783 15346 15 9 16808,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 2177 88 12341 35 9 16579,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 3363593612801313 135413180018248 12123 35 9 16560,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 25,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=680)
 (merge (c:=660)
 (section_ok 4 640 660 [excludeCase,
   excludeCase,
   excludeCase,
   go 1988960193026 78436933185 12406 3 9 16584,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 8212499464321351 321626301297510 11839 105 9 16535,
   excludeCase,
   go 8915765 348634 10721 35 9 16431,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 660 680 [excludeCase,
   go 16421658242965910275055840472270471049 638728478116949861246791167518480580 11322 21 8 16488,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 5791211 223734 10848 3 8 16443,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 26,
   excludeCase,
   excludeCase,
   go 17792625320 682818291 10412 15 8 16400] (by decide +kernel)))
 (section_ok 4 680 720 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 34849 1320 9638 15 8 16319,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_720 : Block 4 720 880 :=
 (merge (c:=800)
 (merge (c:=760)
 (section_ok 4 720 760 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 2469645423824185801 91783649341730970 8796 21 8 16223,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 27,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 263091151 9658380 8127 15 8 16139,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 760 800 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 28,
   excludeCase,
   excludeCase,
   go 34625394242 1234262007 7025 15 7 15986,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=840)
 (section_ok 4 800 840 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 840 880 [excludeCase,
   isSq 29,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private lemma run4_880 : Block 4 880 1024 :=
 (merge (c:=952)
 (merge (c:=916)
 (section_ok 4 880 916 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 30,
   excludeCase,
   excludeCase,
   excludeCase,
   go 451 15 5295 15 6 15689,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 916 952 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel)))
 (merge (c:=988)
 (section_ok 4 952 988 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   isSq 31,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   go 4649532557817485528 149518887194649693 4738 15 6 15572,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))
 (section_ok 4 988 1024 [excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase,
   excludeCase] (by decide +kernel))))

private lemma all4 : Block 4 5 1024 :=
  (merge (c:=330) (merge (c:=192) (merge (c:=64) run4_5 (merge (c:=128) run4_64 run4_128)) (merge (c:=272) (merge (c:=256) run4_192 run4_256) (merge (c:=300) run4_272 run4_300))) (merge (c:=470) (merge (c:=360) run4_330 (merge (c:=400) run4_360 run4_400)) (merge (c:=720) (merge (c:=560) run4_470 run4_560) (merge (c:=880) run4_720 run4_880))))
open Finset OeisA224
open OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R3
open OMA.R_OeisA224_conjecture_R1_H2_R1

private theorem cleared (p e : ℕ) (hp : p.Prime) (hpo : Odd p) :
    2*(p+1)*a (p^e) = p*p^e + (if Even e then p+2 else 2*p+1) := by
  have hne : p ≠ 2 := by rintro rfl; norm_num at hpo
  induction e using Nat.twoStepInduction with
  | zero => simp [a_1]; ring
  | one =>
    rw [pow_one,OMA.R_OeisA224_conjecture_R1.card_squares_prime p hp hne,
      if_neg (by decide : ¬Even (1:ℕ))]
    have hh : 2*((p+1)/2)=p+1 := by have := Nat.odd_iff.mp hpo;omega
    nlinarith [congrArg (fun t => t*(p+1)) hh]
  | more e h _ =>
    rw [count_step p e hp hne]
    simp only [show Even (e+2) ↔ Even e by rw [Nat.even_iff,Nat.even_iff]; omega]
    have hpos := hp.pos
    have hh : 2*(p^(e+1)*(p-1)/2)=p^(e+1)*(p-1) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right
        (even_iff_two_dvd.mp (by rw [Nat.even_iff];have := Nat.odd_iff.mp hpo; omega)) _)
    zify [hpos] at hh
    zify [hpos] at h ⊢
    rw [pow_succ,pow_succ]
    rw [pow_succ] at hh
    linear_combination h + (p+1)*hh
private theorem prod_counts (n : ℕ) (hz : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 hz
  intro x y hc
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa using hc
    simp [hy,OeisA224.a_1]
  by_cases hy : y = 0
  · subst y
    have hx1 : x = 1 := by simpa using hc
    simp [hx1,OeisA224.a_1]
  exact count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private lemma parts {n r : ℕ} (ho : Odd n) (hc : n.primeFactors.card=r) :
    ∃ l : List Part, l.length=r ∧ l.Pairwise (fun a b => a.p < b.p) ∧
      n = num l ∧ 2^r*a n = den l := by
  classical
  have nz : n≠0 := by rintro rfl; simp at ho
  let F := n.primeFactors
  let l := F.sort (·≤·)
  have prime {p} (h : p∈F) : p.Prime := Nat.prime_of_mem_primeFactors h
  have odd {p} (h : p∈F) : Odd p := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors h)
  have big {p} (h : p∈F) : 3 ≤ p := by
    have := (prime h).two_le; have := Nat.odd_iff.mp (odd h); omega
  have eqn {p} (h : p∈F) : (p+1)*(2*a (p^n.factorization p)) =
      p*p^n.factorization p+(if n.factorization p%2 = 0 then p+2 else 2*p+1) := by
    have he := cleared p (n.factorization p) (prime h) (odd h)
    simp only [Nat.even_iff] at he
    rw [← he]
    ring
  let f : ℕ → Part := fun p => if h : p∈F then
      ⟨p,n.factorization p,2*a (p^n.factorization p),prime h,big h,
        (prime h).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors h),
        even_two.mul_right _,eqn h⟩
    else ⟨3,1,4,by decide,by decide,by decide,by decide,by decide⟩
  have map_p : (l.map f).map Part.p = l := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun p hp => by
      have : p∈F := (Finset.mem_sort _).mp hp
      simp [f,this])).trans (List.map_id _)
  refine ⟨l.map f, by rw [List.length_map,show l.length=F.card from Finset.length_sort _];exact hc,
    ?_,?_,?_⟩
  · have h : ((l.map f).map Part.p).Pairwise (·<·) := map_p.symm ▸ F.sortedLT_sort.pairwise
    exact List.pairwise_map.mp h
  · rw [num,List.map_map,((F.sort_perm_toList (·≤·)).map _).prod_eq,Finset.prod_map_toList]
    refine (Nat.prod_primeFactors_pow_factorization nz).trans (Finset.prod_congr rfl ?_)
    intro p hp
    simp [f,show p∈F from hp,Part.x]
  · rw [den,List.map_map,((F.sort_perm_toList (·≤·)).map _).prod_eq,Finset.prod_map_toList]
    calc
      _ = ∏ p∈F,2*a (p^n.factorization p) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,show F.card=r from hc,prod_counts n nz]
      _ = _ := Finset.prod_congr rfl (fun p hp => by simp [f,hp])

private lemma solution_aux (n k : ℕ) (ho : Odd n) (hr : n.primeFactors.card=3 ∨ n.primeFactors.card=4)
    (hk : 4 < k) (ns : ¬ IsSquare k) : n^2 ≠ a n*(a n-1)*k+1 := by
  intro eq
  obtain ⟨l,hl,hord,hn,hd⟩ := parts ho (rfl : n.primeFactors.card=n.primeFactors.card)
  have ha : 1 ≤ a n := by
    rw [a, if_neg ho.pos.ne',Finset.one_le_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ho.pos, by simp⟩⟩
  have he : num l^2=k*a n*(a n-1)+1 := by rw [←hn,eq];ring
  have hh := simple_bound hord (by omega) ha (by rw [hl]; exact hd.symm) he
  have hb : Block n.primeFactors.card 5 1024 := by
    rcases hr with hr|hr
    · rw [hr];exact all3
    · rw [hr];exact all4
  exact hb k hk hh hk hh ns hr l hl hord (hn ▸ ho) _ ha hd.symm he

end OrdowskiWide

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R3.H1 := by
  intro n k r ho hl hu _ hk _ _ ns
  change 3 ≤ n.primeFactors.card at hl
  change n.primeFactors.card ≤ 4 at hu
  exact OrdowskiWide.solution_aux n k ho (by omega) hk ns
