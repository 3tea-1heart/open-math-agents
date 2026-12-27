import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Four distinct prime factors, arbitrary multiplicities, 16 < k < 256.
Credit: @mjkang-estrella. Thomas Ordowski, https://oeis.org/A000224
https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2

Sources and prior work:
* The coprime product formula and @HudZah's prime-power formula in
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.lean
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.lean
* The Pell transformation, signed seed reduction, and product approximations:
  https://github.com/umaia1234/agentic-conjectures/blob/main/problems/oeis-a000224/DETAILS.md
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean
  https://github.com/lefttosolve2/open-math-agents/pull/9720 (@MrSeizy)
  https://github.com/lefttosolve2/open-math-agents/pull/260911 (@ECqwq)
* Related https://github.com/google-deepmind/formal-conjectures/issues/8766
  and https://github.com/google-deepmind/formal-conjectures/issues/8773.
  The kernel computation extends my mediant search in
  https://lefttosolve.com/p/OeisA224.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1

Since k < 256 the normalized count 16a(n) exceeds n. Choose the smallest
prime p occurring to exponent one. It is small since only exponent-one
factors can increase this normalized count. For each of the three remaining
prime powers q^e, approximate 2a(q^e)/q^e by 1, q/(q+1), or the exact value,
switching at thresholds q and q^e. The denominator of the approximation
is controlled by the product of the thresholds already passed, shifted by one.
The nonzero integer gap from k times a rational square bounds the next
threshold quadratically. For the first threshold after p, use the exact gap
for (p+1)/p and check every possible p. Five cubic iterations suffice after
this. The result is a uniform bound for each k, independent of the seed.

A mediant subdivision enumerates the small solutions of X²-kY²=4-k.
Forward iteration by a norm-one unit covers all positive solutions in the
box, including those which would arise from a signed seed as in the goal.
For the ratio of the residual count to the residual integer, each prime
power contributes a factor between q/(q+1) and (q+1)/q. This forces a
small divisor unless the ratio is very close to one. Check the valuation
and strip the entire prime power and its count before continuing.
All searches use kernel reduction. Insufficient fuel cannot certify a case.
-/

namespace OrdowskiMixed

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

private def test (x y : ℕ) : Bool :=
  x < 162 || x % 4 != 2 || y % 2 != 1 || reject (x/2) (8*(y+1)) 4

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
private def delta (k u v : ℕ) := |(256:ℤ)*v^2 - (k:ℤ)*u^2|

private lemma delta_one {k u v : ℕ} (h : ¬IsSquare k) (hu : 0 < u) :
    1 ≤ delta k u v := by
  have hne : (256:ℤ)*v^2 - (k:ℤ)*u^2 ≠ 0 := by
    intro he
    have h' : k*u^2 = (16*v)^2 := by
      zify
      nlinarith only [he]
    have hd : u ∣ 16*v :=
      (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by rw [← h']; exact dvd_mul_left _ _)
    obtain ⟨w,hw⟩ := hd
    rw [hw,mul_pow,mul_comm k] at h'
    exact h ⟨w, by simpa [pow_two] using Nat.eq_of_mul_eq_mul_left (by positivity : 0<u^2) h'⟩
  exact Int.add_one_le_iff.mpr (abs_pos.mpr hne)

set_option maxHeartbeats 800000 in
private lemma gap {n h u v t k a : ℕ} (hp : 0<n) (ht : t ≤ n)
    (hk : k < 256) (ha : 1 ≤ a) (eq : n^2 = k*a*(a-1)+1) (root : h=16*a)
    (hh : h ≤ 4*n) (hu : u ≤ 4*v) (cl : Close n h u v t 22) :
    delta k u v * t ≤ 65536*(v:ℤ)^2 := by
  unfold delta
  unfold Close at cl
  zify [ha] at hp ht hk eq root hh hu
  push_cast at cl
  have hd : |256*(n:ℤ)^2-k*h^2| ≤ 16640*(n:ℤ) := by
    have e : 256*(n:ℤ)^2-k*h^2 = 256-16*k*h := by
      rw [root]
      nlinarith only [eq]
    rw [e]
    have := mul_le_mul hk.le hh (by positivity) (by positivity)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hsum : (h:ℤ)*v+n*u ≤ 8*v*n := by
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]
  have hc := mul_le_mul (mul_le_mul hk.le hsum (by positivity) (by positivity)) cl
    (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul hd ht (by positivity) (by positivity))
    (show 0 ≤ (v:ℤ)^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℤ)^2 by positivity)
  rw [mul_right_comm _ (t:ℤ),← abs_of_nonneg (sq_nonneg (n:ℤ)),← abs_mul]
  rw [show (256*(v:ℤ)^2-k*u^2)*↑n^2 =
      (256*(n:ℤ)^2-k*h^2)*v^2+k*(h*v+n*u)*(h*v-n*u) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg t)).trans ?_
  rw [abs_mul _ ((v:ℤ)^2),abs_of_nonneg (sq_nonneg (v:ℤ)),abs_mul ((k:ℤ)*_),
    abs_of_nonneg (show 0 ≤ (k:ℤ)*(h*v+n*u) by positivity)]
  rw [abs_of_nonneg (sq_nonneg (n:ℤ))]
  linarith only [hc,hb,show 0 ≤ (n:ℤ)^2*v^2 by positivity]
private lemma always_large {n h k a : ℕ} (ha : 1 ≤ a) (hk : 16 < k)
    (eq : n^2 = k*a*(a-1)+1) (root : h=16*a) : 256*n^2 ≤ k*h^2 := by
  zify [ha] at eq root hk ⊢
  rw [root]
  have h1 : (17:ℤ) ≤ k := by omega
  have h2 : (1:ℤ) ≤ a := by omega
  nlinarith only [eq,mul_le_mul h1 h2 (by positivity) (by positivity)]

private lemma smallest_bound {n h k p : ℕ} (hp : 3 ≤ p)
    (hpos : 0 < n) (hk : k < 256)
    (h1 : 256*n^2 ≤ k*h^2) (h2 : h*p^4 ≤ n*(p+1)^4) :
    p ≤ 4096/(256-k) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<256-k)).mpr
  have hp0 : 0 < p := by omega
  have h3 : 256*p^8 ≤ k*(p+1)^8 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<n^2 by positivity)
    nlinarith only [Nat.mul_le_mul_right (p^8) h1,Nat.mul_le_mul_left k (Nat.pow_le_pow_left h2 2)]
  rcases lt_or_ge p 8 with h|h
  · exact (Nat.mul_le_mul (show p ≤ 8 by omega) (show 256-k ≤ 256 by omega)).trans (by decide)
  have h4 : (p+1)^8 ≤ p^8 + 16*p^7 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    gcongr <;> omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^7 by positivity)
  zify [hk.le] at h3 h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)
  have h6 := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ 256 by omega)
    (show 0 ≤ (p:ℤ)^7 by positivity)
  linarith only [h3,h5,h6]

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

private lemma choose_one {l : List Part} (hl : l.length = 4) (N : 0 < num l)
    {k : ℕ} (hk : k < 256) (h : 256*(num l)^2 ≤ k*(den l)^2) :
    ∃ a r, l.Perm (a::r) ∧ a.e=1 ∧ a.p ≤ 4096/(256-k) := by
  classical
  let s := l.toFinset.filter (fun a => a.e=1)
  have hs : s.Nonempty := by
    by_contra he
    have hp : ∀ a ∈ l, a.e = 1 → 4097 ≤ a.p := by
      intro a ha h1; exact (he ⟨a,by simp [s,ha,h1]⟩).elim
    have hh := one_upper hp
    rw [hl] at hh
    exact (by have := smallest_bound (by decide : 3 ≤ 4097) N hk h hh
              have := Nat.div_le_self 4096 (256-k); omega)
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image Part.p hs
  obtain ⟨hma,he⟩ := Finset.mem_filter.mp ha
  have hm := List.mem_toFinset.mp hma
  refine ⟨a,l.erase a,(List.perm_cons_erase hm),he,?_⟩
  have hh := one_upper (l:=l) (p:=a.p) (fun b hb h1 => hmin b (by simp [s,hb,h1]))
  rw [hl] at hh
  exact smallest_bound a.big N hk h hh
private def step (x : ℕ) := 65537*x^3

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
    (h : ∀ t ∈ w, t ≤ 65536*(P*cost t w)^2) :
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

private def controls (k P : ℕ) : ℕ → Bool
  | 0 => true
  | p+1 =>
      (p < 3 || p%2 == 0 || (65536*(p:ℤ)^3 + p*delta k (p+1) p ≤ P*delta k (p+1) p)) &&
        controls k P p

private def height (k P bnd : ℕ) :=
  controls k P (4096/(256-k)+1) && decide (2*step^[5] P ≤ 2^bnd)

private lemma controls_ok {k P p m : ℕ} (h : controls k P m = true)
    (hm : p < m) (hp : 3 ≤ p) (ho : p%2=1) :
    65536*(p:ℤ)^3 + p*delta k (p+1) p ≤ P*delta k (p+1) p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [controls,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h'|rfl
    · exact ih h.2 h'
    · simpa [not_lt.mpr hp,ho] using h.1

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
private lemma profile (p : ℕ) (l : List Part) (hl : l.length=3)
    (hp : 3≤p) {n h k a : ℕ} (N : 0<n) (hn : n=p*num l)
    (hh : h=(p+1)*den l) (ha : 1 ≤ a) (eq : n^2=k*a*(a-1)+1) (root : h=16*a)
    (hk : k<256) (t : ℕ) (ht : t∈weights l) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v ≤ cost t (weights l) ∧ (v=1 → u=1) ∧
    delta k ((p+1)*u) (p*v) * t ≤ 65536*((p:ℤ)*v)^2 := by
  obtain ⟨h0,u,v,hu,hv,hc,he,hu1,hcl⟩ := three l hl t
  refine ⟨u,v,hu,hv,hc,hu1,?_⟩
  have pp : 3*(p+1) ≤ 4*p := by omega
  have hi : Close p (p+1) (p+1) p t 0 := by simp [Close,mul_comm (p:ℤ)]
  have hcl' := close_mul (D:=22) hi hcl pp h0 (by decide) (by decide) (by decide)
  rw [← hn,← hh] at hcl'
  have hupper : h ≤ 4*n := by
    rw [hn,hh]
    nlinarith only [Nat.mul_le_mul pp h0,Nat.zero_le (p*num l)]
  have hr : (p+1)*u ≤ 4*(p*v) := by
    nlinarith only [Nat.mul_le_mul pp he,Nat.zero_le (p*v)]
  have hlo : t ≤ n := hn.symm ▸ (weight_le ht).trans (Nat.le_mul_of_pos_left _ (by omega : 0<p))
  simpa using gap N hlo hk ha eq root hupper hr hcl'

private lemma height_bound {k P bnd : ℕ} (hc : height k P bnd = true)
    (hk : 16 < k) (hk' : k < 256) (ns : ¬ IsSquare k)
    {l : List Part} (hl : l.length=4) {n a : ℕ} (ha : 1 ≤ a)
    (N : 0<n) (hn : n = num l) (root : 16*a = den l)
    (eq : n^2=k*a*(a-1)+1) : 2*n ≤ 2^bnd := by
  have hlarge := always_large ha hk eq root.symm
  rw [hn] at hlarge
  obtain ⟨b,r,hr,he,hp⟩ := choose_one hl (by omega) hk' hlarge
  have hr3 : r.length=3 := by have := hr.length_eq; simp [hl] at this; omega
  have hx : n=b.p*num r := by
    rw [hn,show num l=num (b::r) from (hr.map _).prod_eq,num_cons,Part.x,he,pow_one]
  have hy : 16*a=(b.p+1)*den r := by
    rw [root,show den l=den (b::r) from (hr.map _).prod_eq,den_cons,b.plus he]
  have F := profile b.p r hr3 b.big N hx hy ha eq rfl hk'
  obtain ⟨q,w,hq,hle⟩ := peel (w:=weights r) (by
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hr3; simp [weights])
  have hw : w.length=5 := by
    have := hq.length_eq
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hr3; simp [weights] at this; omega
  obtain ⟨u,v,hu,hv,hc',he',hg⟩ := F q (hq.mem_iff.mpr (by simp))
  rw [cost_one hle] at hc'
  have ev : v=1 := by omega
  subst v
  have eu : u=1 := he' rfl
  subst u
  simp only [mul_one,Nat.cast_one] at hg
  rw [height,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := controls_ok hc.1 (Nat.lt_succ_of_le hp) b.big
    (Nat.odd_iff.mp (b.prime.odd_of_ne_two (by have := b.big; omega)))
  have hB : b.p*(q+1) ≤ P := by
    have hd' := delta_one (u:=b.p+1) (v:=b.p) ns (by omega)
    zify
    apply le_of_mul_le_mul_right _ (show 0 < delta k (b.p+1) b.p by omega)
    linarith only [hd,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg b.p)]
  have hp0 := b.prime.pos
  have hP := (Nat.mul_pos hp0 (Nat.succ_pos q)).trans_le hB
  have gr : P*total w ≤ step^[5] P := by
    apply growth 5 hw hP
    intro t ht
    obtain ⟨U,V,hU,hV,hcV,_,heV⟩ := F t (hq.mem_iff.mpr (by simp [ht]))
    rw [cost_perm hq] at hcV
    have hV' := (Nat.mul_le_mul_left b.p hcV).trans
      ((cost_tail b.p t).trans (Nat.mul_le_mul_right _ hB))
    have hdV := delta_one (u:=(b.p+1)*U) (v:=b.p*V) ns (by positivity)
    zify at hV' ⊢
    exact (le_mul_of_one_le_left (Nat.cast_nonneg t) hdV).trans
      (heV.trans (by gcongr))
  apply le_trans _ hc.2
  apply Nat.mul_le_mul_left
  rw [hx]
  refine (Nat.mul_le_mul_left _ (total_bound r)).trans ?_
  rw [total_perm hq,show total (q::w)=(q+1)*total w by simp [total],← mul_assoc]
  exact (Nat.mul_le_mul_right _ hB).trans gr

private def Pass (k : ℕ) : Prop :=
  ¬ IsSquare k → ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ u^2=k*v^2+1 ∧
    (k-4)*(u+1) < 2*k*1098878434^2 ∧
    ∀ (l : List Part), l.length = 4 → l.Pairwise (fun a b => a.p < b.p) →
      ∀ n : ℕ, Odd n → n=num l → ∀ a : ℕ, 1≤a → 16*a = den l → n^2 ≠ k*a*(a-1)+1

private lemma size_lower (l : List Part) : 3^l.length ≤ num l := by
  induction l with
  | nil => simp [num]
  | cons a l ih =>
    rw [List.length_cons,pow_succ',num_cons]
    exact Nat.mul_le_mul (a.big.trans a.size) ih

private lemma certify {k u v P bnd : ℕ}
    (hr : validate k u v bnd = true) (hc : height k P bnd = true)
    (hk : 16 < k ∧ k < 256) (hu : 1 < u ∧ 0 < v ∧ u^2=k*v^2+1 ∧
    (k-4)*(u+1) < 2*k*1098878434^2) : Pass k := by
  intro ns
  refine ⟨u,v,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,?_⟩
  intro l hl ho n hn hx a ha he hw
  have hi := size_lower l
  rw [hl,← hx] at hi
  have hb := height_bound hc hk.1 hk.2 ns hl ha (by omega) hx he hw
  have ht : k*(2*a-1)^2+4 = (2*n)^2+k := by
    zify [ha,show 1 ≤ 2*a by omega] at hw ⊢
    nlinarith only [hw]
  have hs := (safe_step (safe_of_validate hr (by omega) (by omega) hb ht) hb).1
  have hg := accept hl.le ho
  rw [hl,← hx,← he] at hg
  have := Nat.odd_iff.mp hn
  rw [test,show 8*(2*a-1+1) = 16*a by omega] at hs
  simp [hg,show ¬ 2*n<162 by omega,show (2*a-1)%2=1 by omega,show (2*n)%4=2 by omega] at hs

private lemma square {k r : ℕ} (h : k = r^2+0 ∧ 0<k) : Pass k := by
  intro ns
  exact (ns ⟨r,by simpa [pow_two] using h.1⟩).elim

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
private lemma block17 : Block 17 46 :=
  (merge (c:=31)
    (merge (c:=24)
      (merge (c:=20)
        (merge (c:=18)
          (single (certify (k:=17) (u:=33) (v:=8) (P:=4726) (bnd:=4904) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=19)
            (single (certify (k:=18) (u:=17) (v:=4) (P:=4743) (bnd:=4905) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=19) (u:=170) (v:=39) (P:=4777) (bnd:=4907) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=22)
          (merge (c:=21)
            (single (certify (k:=20) (u:=9) (v:=2) (P:=4794) (bnd:=4909) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=21) (u:=55) (v:=12) (P:=4811) (bnd:=4910) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=23)
            (single (certify (k:=22) (u:=197) (v:=42) (P:=4845) (bnd:=4912) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=23) (u:=24) (v:=5) (P:=4862) (bnd:=4914) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=27)
        (merge (c:=25)
          (single (certify (k:=24) (u:=5) (v:=1) (P:=4896) (bnd:=4916) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=26)
            (single (square (k:=25) (r:=5) (by decide)))
            (single (certify (k:=26) (u:=51) (v:=10) (P:=4930) (bnd:=4918) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=29)
          (merge (c:=28)
            (single (certify (k:=27) (u:=26) (v:=5) (P:=4964) (bnd:=4921) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=28) (u:=127) (v:=24) (P:=4981) (bnd:=4922) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=30)
            (single (certify (k:=29) (u:=9801) (v:=1820) (P:=5015) (bnd:=4924) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=30) (u:=11) (v:=2) (P:=5032) (bnd:=4926) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=38)
      (merge (c:=34)
        (merge (c:=32)
          (single (certify (k:=31) (u:=1520) (v:=273) (P:=5066) (bnd:=4928) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=33)
            (single (certify (k:=32) (u:=17) (v:=3) (P:=5083) (bnd:=4929) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=33) (u:=23) (v:=4) (P:=5117) (bnd:=4932) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=36)
          (merge (c:=35)
            (single (certify (k:=34) (u:=35) (v:=6) (P:=5134) (bnd:=4933) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=35) (u:=6) (v:=1) (P:=5168) (bnd:=4935) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=37)
            (single (square (k:=36) (r:=6) (by decide)))
            (single (certify (k:=37) (u:=73) (v:=12) (P:=5219) (bnd:=4938) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=42)
        (merge (c:=40)
          (merge (c:=39)
            (single (certify (k:=38) (u:=37) (v:=6) (P:=5253) (bnd:=4941) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=39) (u:=25) (v:=4) (P:=5270) (bnd:=4942) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=41)
            (single (certify (k:=40) (u:=19) (v:=3) (P:=5304) (bnd:=4944) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=41) (u:=2049) (v:=320) (P:=5947) (bnd:=4984) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=44)
          (merge (c:=43)
            (single (certify (k:=42) (u:=13) (v:=2) (P:=5966) (bnd:=4985) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=43) (u:=3482) (v:=531) (P:=6004) (bnd:=4988) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=45)
            (single (certify (k:=44) (u:=199) (v:=30) (P:=6042) (bnd:=4990) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=45) (u:=161) (v:=24) (P:=6061) (bnd:=4991) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block46 : Block 46 76 :=
  (merge (c:=61)
    (merge (c:=53)
      (merge (c:=49)
        (merge (c:=47)
          (single (certify (k:=46) (u:=24335) (v:=3588) (P:=6099) (bnd:=4993) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=48)
            (single (certify (k:=47) (u:=48) (v:=7) (P:=6137) (bnd:=4995) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=48) (u:=7) (v:=1) (P:=6175) (bnd:=4997) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=51)
          (merge (c:=50)
            (single (square (k:=49) (r:=7) (by decide)))
            (single (certify (k:=50) (u:=99) (v:=14) (P:=6232) (bnd:=5001) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=52)
            (single (certify (k:=51) (u:=50) (v:=7) (P:=6270) (bnd:=5003) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=52) (u:=649) (v:=90) (P:=6308) (bnd:=5005) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=57)
        (merge (c:=55)
          (merge (c:=54)
            (single (certify (k:=53) (u:=66249) (v:=9100) (P:=6346) (bnd:=5007) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=54) (u:=485) (v:=66) (P:=6384) (bnd:=5009) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=56)
            (single (certify (k:=55) (u:=89) (v:=12) (P:=6403) (bnd:=5010) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=56) (u:=15) (v:=2) (P:=6441) (bnd:=5012) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=59)
          (merge (c:=58)
            (single (certify (k:=57) (u:=151) (v:=20) (P:=6479) (bnd:=5014) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=58) (u:=19603) (v:=2574) (P:=6517) (bnd:=5016) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=60)
            (single (certify (k:=59) (u:=530) (v:=69) (P:=6555) (bnd:=5018) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=60) (u:=31) (v:=4) (P:=6593) (bnd:=5020) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=68)
      (merge (c:=64)
        (merge (c:=62)
          (single (certify (k:=61) (u:=1766319049) (v:=226153980) (P:=7308) (bnd:=5056) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=63)
            (single (certify (k:=62) (u:=63) (v:=8) (P:=7350) (bnd:=5058) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=63) (u:=8) (v:=1) (P:=7392) (bnd:=5060) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=66)
          (merge (c:=65)
            (single (square (k:=64) (r:=8) (by decide)))
            (single (certify (k:=65) (u:=129) (v:=16) (P:=7476) (bnd:=5064) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=67)
            (single (certify (k:=66) (u:=65) (v:=8) (P:=7539) (bnd:=5067) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=67) (u:=48842) (v:=5967) (P:=7581) (bnd:=5069) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=72)
        (merge (c:=70)
          (merge (c:=69)
            (single (certify (k:=68) (u:=33) (v:=4) (P:=7623) (bnd:=5071) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=69) (u:=7775) (v:=936) (P:=7665) (bnd:=5073) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=71)
            (single (certify (k:=70) (u:=251) (v:=30) (P:=7707) (bnd:=5075) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=71) (u:=3480) (v:=413) (P:=7770) (bnd:=5078) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=74)
          (merge (c:=73)
            (single (certify (k:=72) (u:=17) (v:=2) (P:=7812) (bnd:=5080) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=73) (u:=2281249) (v:=267000) (P:=7854) (bnd:=5082) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=75)
            (single (certify (k:=74) (u:=3699) (v:=430) (P:=7896) (bnd:=5084) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=75) (u:=26) (v:=3) (P:=7959) (bnd:=5086) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block76 : Block 76 106 :=
  (merge (c:=91)
    (merge (c:=83)
      (merge (c:=79)
        (merge (c:=77)
          (single (certify (k:=76) (u:=57799) (v:=6630) (P:=8001) (bnd:=5088) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=78)
            (single (certify (k:=77) (u:=351) (v:=40) (P:=8064) (bnd:=5091) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=78) (u:=53) (v:=6) (P:=8855) (bnd:=5124) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=81)
          (merge (c:=80)
            (single (certify (k:=79) (u:=80) (v:=9) (P:=8901) (bnd:=5126) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=80) (u:=9) (v:=1) (P:=8970) (bnd:=5128) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=82)
            (single (square (k:=81) (r:=9) (by decide)))
            (single (certify (k:=82) (u:=163) (v:=18) (P:=9085) (bnd:=5133) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=87)
        (merge (c:=85)
          (merge (c:=84)
            (single (certify (k:=83) (u:=82) (v:=9) (P:=9131) (bnd:=5135) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=84) (u:=55) (v:=6) (P:=9200) (bnd:=5137) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=86)
            (single (certify (k:=85) (u:=285769) (v:=30996) (P:=9246) (bnd:=5139) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=86) (u:=10405) (v:=1122) (P:=9315) (bnd:=5142) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=89)
          (merge (c:=88)
            (single (certify (k:=87) (u:=28) (v:=3) (P:=9384) (bnd:=5144) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=88) (u:=197) (v:=21) (P:=9453) (bnd:=5147) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=90)
            (single (certify (k:=89) (u:=500001) (v:=53000) (P:=9499) (bnd:=5148) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=90) (u:=19) (v:=2) (P:=9568) (bnd:=5151) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=98)
      (merge (c:=94)
        (merge (c:=92)
          (single (certify (k:=91) (u:=1574) (v:=165) (P:=9637) (bnd:=5153) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=93)
            (single (certify (k:=92) (u:=1151) (v:=120) (P:=9706) (bnd:=5156) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=93) (u:=12151) (v:=1260) (P:=10575) (bnd:=5186) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=96)
          (merge (c:=95)
            (single (certify (k:=94) (u:=2143295) (v:=221064) (P:=10650) (bnd:=5188) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=95) (u:=39) (v:=4) (P:=10725) (bnd:=5191) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=97)
            (single (certify (k:=96) (u:=49) (v:=5) (P:=10800) (bnd:=5193) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=97) (u:=62809633) (v:=6377352) (P:=10875) (bnd:=5196) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=102)
        (merge (c:=100)
          (merge (c:=99)
            (single (certify (k:=98) (u:=99) (v:=10) (P:=10950) (bnd:=5198) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=99) (u:=10) (v:=1) (P:=11050) (bnd:=5201) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=101)
            (single (square (k:=100) (r:=10) (by decide)))
            (single (certify (k:=101) (u:=201) (v:=20) (P:=11200) (bnd:=5206) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=104)
          (merge (c:=103)
            (single (certify (k:=102) (u:=101) (v:=10) (P:=11275) (bnd:=5208) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=103) (u:=227528) (v:=22419) (P:=11375) (bnd:=5212) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=105)
            (single (certify (k:=104) (u:=51) (v:=5) (P:=11450) (bnd:=5214) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=105) (u:=41) (v:=4) (P:=12420) (bnd:=5242) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block106 : Block 106 136 :=
  (merge (c:=121)
    (merge (c:=113)
      (merge (c:=109)
        (merge (c:=107)
          (single (certify (k:=106) (u:=32080051) (v:=3115890) (P:=12501) (bnd:=5245) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=108)
            (single (certify (k:=107) (u:=962) (v:=93) (P:=12609) (bnd:=5248) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=108) (u:=1351) (v:=130) (P:=12690) (bnd:=5250) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=111)
          (merge (c:=110)
            (single (certify (k:=109) (u:=158070671986249) (v:=15140424455100) (P:=12798) (bnd:=5253) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=110) (u:=21) (v:=2) (P:=12879) (bnd:=5255) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=112)
            (single (certify (k:=111) (u:=295) (v:=28) (P:=12987) (bnd:=5258) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=112) (u:=127) (v:=12) (P:=13095) (bnd:=5261) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=117)
        (merge (c:=115)
          (merge (c:=114)
            (single (certify (k:=113) (u:=1204353) (v:=113296) (P:=13203) (bnd:=5264) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=114) (u:=1025) (v:=96) (P:=13311) (bnd:=5267) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=116)
            (single (certify (k:=115) (u:=1126) (v:=105) (P:=14355) (bnd:=5293) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=116) (u:=9801) (v:=910) (P:=14471) (bnd:=5296) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=119)
          (merge (c:=118)
            (single (certify (k:=117) (u:=649) (v:=60) (P:=14587) (bnd:=5299) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=118) (u:=306917) (v:=28254) (P:=14703) (bnd:=5302) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=120)
            (single (certify (k:=119) (u:=120) (v:=11) (P:=14819) (bnd:=5304) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=120) (u:=11) (v:=1) (P:=14935) (bnd:=5307) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=128)
      (merge (c:=124)
        (merge (c:=122)
          (single (square (k:=121) (r:=11) (by decide)))
          (merge (c:=123)
            (single (certify (k:=122) (u:=243) (v:=22) (P:=15196) (bnd:=5313) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=123) (u:=122) (v:=11) (P:=15312) (bnd:=5316) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=126)
          (merge (c:=125)
            (single (certify (k:=124) (u:=4620799) (v:=414960) (P:=16461) (bnd:=5341) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=125) (u:=930249) (v:=83204) (P:=16585) (bnd:=5344) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=127)
            (single (certify (k:=126) (u:=449) (v:=40) (P:=16740) (bnd:=5347) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=127) (u:=4730624) (v:=419775) (P:=16895) (bnd:=5350) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=132)
        (merge (c:=130)
          (merge (c:=129)
            (single (certify (k:=128) (u:=577) (v:=51) (P:=17019) (bnd:=5353) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=129) (u:=16855) (v:=1484) (P:=17174) (bnd:=5356) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=131)
            (single (certify (k:=130) (u:=6499) (v:=570) (P:=17329) (bnd:=5359) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=131) (u:=10610) (v:=927) (P:=17484) (bnd:=5362) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=134)
          (merge (c:=133)
            (single (certify (k:=132) (u:=23) (v:=2) (P:=18711) (bnd:=5386) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=133) (u:=2588599) (v:=224460) (P:=18876) (bnd:=5389) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=135)
            (single (certify (k:=134) (u:=145925) (v:=12606) (P:=19074) (bnd:=5393) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=135) (u:=244) (v:=21) (P:=19239) (bnd:=5396) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block136 : Block 136 166 :=
  (merge (c:=151)
    (merge (c:=143)
      (merge (c:=139)
        (merge (c:=137)
          (single (certify (k:=136) (u:=35) (v:=3) (P:=19437) (bnd:=5399) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=138)
            (single (certify (k:=137) (u:=6083073) (v:=519712) (P:=19602) (bnd:=5402) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=138) (u:=47) (v:=4) (P:=19800) (bnd:=5406) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=141)
          (merge (c:=140)
            (single (certify (k:=139) (u:=77563250) (v:=6578829) (P:=22122) (bnd:=5445) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=140) (u:=71) (v:=6) (P:=27654) (bnd:=5523) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=142)
            (single (certify (k:=141) (u:=95) (v:=8) (P:=36870) (bnd:=5624) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=142) (u:=143) (v:=12) (P:=55302) (bnd:=5766) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=147)
        (merge (c:=145)
          (merge (c:=144)
            (single (certify (k:=143) (u:=12) (v:=1) (P:=110598) (bnd:=6009) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (square (k:=144) (r:=12) (by decide))))
          (merge (c:=146)
            (single (certify (k:=145) (u:=289) (v:=24) (P:=110598) (bnd:=6009) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=146) (u:=145) (v:=12) (P:=55302) (bnd:=5766) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=149)
          (merge (c:=148)
            (single (certify (k:=147) (u:=97) (v:=8) (P:=36870) (bnd:=5624) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=148) (u:=73) (v:=6) (P:=27654) (bnd:=5523) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=150)
            (single (certify (k:=149) (u:=25801741449) (v:=2113761020) (P:=24605) (bnd:=5482) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=150) (u:=49) (v:=4) (P:=24864) (bnd:=5486) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=158)
      (merge (c:=154)
        (merge (c:=152)
          (single (certify (k:=151) (u:=1728148040) (v:=140634693) (P:=26364) (bnd:=5506) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=153)
            (single (certify (k:=152) (u:=37) (v:=3) (P:=26637) (bnd:=5510) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=153) (u:=2177) (v:=176) (P:=26949) (bnd:=5514) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=156)
          (merge (c:=155)
            (single (certify (k:=154) (u:=21295) (v:=1716) (P:=27261) (bnd:=5518) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=155) (u:=249) (v:=20) (P:=27573) (bnd:=5522) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=157)
            (single (certify (k:=156) (u:=25) (v:=2) (P:=27885) (bnd:=5526) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=157) (u:=46698728731849) (v:=3726964292220) (P:=29520) (bnd:=5546) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=162)
        (merge (c:=160)
          (merge (c:=159)
            (single (certify (k:=158) (u:=7743) (v:=616) (P:=29848) (bnd:=5550) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=159) (u:=1324) (v:=105) (P:=30217) (bnd:=5554) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=161)
            (single (certify (k:=160) (u:=721) (v:=57) (P:=30545) (bnd:=5558) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=161) (u:=11775) (v:=928) (P:=32293) (bnd:=5577) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=164)
          (merge (c:=163)
            (single (certify (k:=162) (u:=19601) (v:=1540) (P:=32680) (bnd:=5582) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=163) (u:=64080026) (v:=5019135) (P:=33110) (bnd:=5586) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=165)
            (single (certify (k:=164) (u:=2049) (v:=160) (P:=33497) (bnd:=5590) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=165) (u:=1079) (v:=84) (P:=35370) (bnd:=5609) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block166 : Block 166 196 :=
  (merge (c:=181)
    (merge (c:=173)
      (merge (c:=169)
        (merge (c:=167)
          (single (certify (k:=166) (u:=1700902565) (v:=132015642) (P:=35775) (bnd:=5613) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=168)
            (single (certify (k:=167) (u:=168) (v:=13) (P:=36270) (bnd:=5618) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=168) (u:=13) (v:=1) (P:=36720) (bnd:=5622) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=171)
          (merge (c:=170)
            (single (square (k:=169) (r:=13) (by decide)))
            (single (certify (k:=170) (u:=339) (v:=26) (P:=39198) (bnd:=5645) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=172)
            (single (certify (k:=171) (u:=170) (v:=13) (P:=39762) (bnd:=5650) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=172) (u:=24248647) (v:=1848942) (P:=40279) (bnd:=5655) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=177)
        (merge (c:=175)
          (merge (c:=174)
            (single (certify (k:=173) (u:=2499849) (v:=190060) (P:=47635) (bnd:=5714) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=174) (u:=1451) (v:=110) (P:=60245) (bnd:=5796) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=176)
            (single (certify (k:=175) (u:=2024) (v:=153) (P:=81930) (bnd:=5904) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=176) (u:=199) (v:=15) (P:=128010) (bnd:=6060) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=179)
          (merge (c:=178)
            (single (certify (k:=177) (u:=62423) (v:=4692) (P:=292580) (bnd:=6350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=178) (u:=1601) (v:=120) (P:=1024010) (bnd:=6789) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=180)
            (single (certify (k:=179) (u:=4190210) (v:=313191) (P:=186190) (bnd:=6192) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=180) (u:=161) (v:=12) (P:=102410) (bnd:=5982) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=188)
      (merge (c:=184)
        (merge (c:=182)
          (single (certify (k:=181) (u:=2469645423824185801) (v:=183567298683461940) (P:=70630) (bnd:=5852) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=183)
            (single (certify (k:=182) (u:=27) (v:=2) (P:=53900) (bnd:=5757) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=183) (u:=487) (v:=36) (P:=54450) (bnd:=5761) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=186)
          (merge (c:=185)
            (single (certify (k:=184) (u:=24335) (v:=1794) (P:=55330) (bnd:=5766) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=185) (u:=9249) (v:=680) (P:=58026) (bnd:=5783) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=187)
            (single (certify (k:=186) (u:=7501) (v:=550) (P:=58995) (bnd:=5789) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=187) (u:=1682) (v:=123) (P:=61832) (bnd:=5805) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=192)
        (merge (c:=190)
          (merge (c:=189)
            (single (certify (k:=188) (u:=4607) (v:=336) (P:=62894) (bnd:=5811) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=189) (u:=55) (v:=4) (P:=65880) (bnd:=5827) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=191)
            (single (certify (k:=190) (u:=52021) (v:=3774) (P:=67039) (bnd:=5833) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=191) (u:=8994000) (v:=650783) (P:=70259) (bnd:=5850) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=194)
          (merge (c:=193)
            (single (certify (k:=192) (u:=97) (v:=7) (P:=87822) (bnd:=5928) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=193) (u:=6224323426849) (v:=448036604040) (P:=117089) (bnd:=6029) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=195)
            (single (certify (k:=194) (u:=195) (v:=14) (P:=175630) (bnd:=6171) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=195) (u:=14) (v:=1) (P:=351246) (bnd:=6414) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block196 : Block 196 226 :=
  (merge (c:=211)
    (merge (c:=203)
      (merge (c:=199)
        (merge (c:=197)
          (single (square (k:=196) (r:=14) (by decide)))
          (merge (c:=198)
            (single (certify (k:=197) (u:=393) (v:=28) (P:=351246) (bnd:=6414) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=198) (u:=197) (v:=14) (P:=175630) (bnd:=6171) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=201)
          (merge (c:=200)
            (single (certify (k:=199) (u:=16266196520) (v:=1153080099) (P:=117089) (bnd:=6029) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=200) (u:=99) (v:=7) (P:=94900) (bnd:=5955) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=202)
            (single (certify (k:=201) (u:=515095) (v:=36332) (P:=96871) (bnd:=5963) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=202) (u:=19731763) (v:=1388322) (P:=101325) (bnd:=5978) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=207)
        (merge (c:=205)
          (merge (c:=204)
            (single (certify (k:=203) (u:=57) (v:=4) (P:=109593) (bnd:=6006) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=204) (u:=4999) (v:=350) (P:=142200) (bnd:=6097) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=206)
            (single (certify (k:=205) (u:=39689) (v:=2772) (P:=202455) (bnd:=6221) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=206) (u:=59535) (v:=4148) (P:=351306) (bnd:=6414) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=209)
          (merge (c:=208)
            (single (certify (k:=207) (u:=1151) (v:=80) (P:=1327122) (bnd:=6880) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=208) (u:=649) (v:=45) (P:=746514) (bnd:=6678) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=210)
            (single (certify (k:=209) (u:=46551) (v:=3220) (P:=291330) (bnd:=6349) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=210) (u:=29) (v:=2) (P:=180981) (bnd:=6182) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=218)
      (merge (c:=214)
        (merge (c:=212)
          (single (certify (k:=211) (u:=278354373650) (v:=19162705353) (P:=147966) (bnd:=6111) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=213)
            (single (certify (k:=212) (u:=66249) (v:=4550) (P:=194722) (bnd:=6207) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=213) (u:=194399) (v:=13320) (P:=286957) (bnd:=6343) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=216)
          (merge (c:=215)
            (single (certify (k:=214) (u:=695359189925) (v:=47533775646) (P:=545193) (bnd:=6568) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=215) (u:=44) (v:=3) (P:=5451798) (bnd:=7375) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=217)
            (single (certify (k:=216) (u:=485) (v:=33) (P:=681494) (bnd:=6646) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=217) (u:=3844063) (v:=260952) (P:=320705) (bnd:=6382) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=222)
        (merge (c:=220)
          (merge (c:=219)
            (single (certify (k:=218) (u:=126003) (v:=8534) (P:=268645) (bnd:=6320) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=219) (u:=74) (v:=5) (P:=423501) (bnd:=6480) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=221)
            (single (certify (k:=220) (u:=89) (v:=6) (P:=999895) (bnd:=6781) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=221) (u:=1665) (v:=112) (P:=2768922) (bnd:=7138) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=224)
          (merge (c:=223)
            (single (certify (k:=222) (u:=149) (v:=10) (P:=580593) (bnd:=6590) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=223) (u:=224) (v:=15) (P:=432030) (bnd:=6487) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=225)
            (single (certify (k:=224) (u:=15) (v:=1) (P:=864030) (bnd:=6730) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (square (k:=225) (r:=15) (by decide))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private lemma block226 : Block 226 256 :=
  (merge (c:=241)
    (merge (c:=233)
      (merge (c:=229)
        (merge (c:=227)
          (single (certify (k:=226) (u:=451) (v:=30) (P:=864030) (bnd:=6730) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=228)
            (single (certify (k:=227) (u:=226) (v:=15) (P:=738514) (bnd:=6675) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=228) (u:=151) (v:=10) (P:=2874836) (bnd:=7151) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=231)
          (merge (c:=230)
            (single (certify (k:=229) (u:=5848201) (v:=386460) (P:=1518797) (bnd:=6927) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=230) (u:=91) (v:=6) (P:=1080587) (bnd:=6808) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=232)
            (single (certify (k:=231) (u:=76) (v:=5) (P:=28094502) (bnd:=7950) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=232) (u:=19603) (v:=1287) (P:=1170628) (bnd:=6836) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=237)
        (merge (c:=235)
          (merge (c:=234)
            (single (certify (k:=233) (u:=1072400673) (v:=70255304) (P:=4894617) (bnd:=7338) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=234) (u:=5201) (v:=340) (P:=1685943) (bnd:=6964) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=236)
            (single (certify (k:=235) (u:=46) (v:=3) (P:=12459054) (bnd:=7665) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=236) (u:=561799) (v:=36570) (P:=2206925) (bnd:=7058) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=239)
          (merge (c:=238)
            (single (certify (k:=237) (u:=228151) (v:=14820) (P:=4830225) (bnd:=7333) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=238) (u:=11663) (v:=756) (P:=40310838) (bnd:=8077) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=240)
            (single (certify (k:=239) (u:=6195120) (v:=400729) (P:=8154916) (bnd:=7517) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=240) (u:=31) (v:=2) (P:=7626558) (bnd:=7493) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))))
    (merge (c:=248)
      (merge (c:=244)
        (merge (c:=242)
          (single (certify (k:=241) (u:=10085143557001249) (v:=649641205044600) (P:=12527526) (bnd:=7667) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
          (merge (c:=243)
            (single (certify (k:=242) (u:=19601) (v:=1260) (P:=87808070) (bnd:=8350) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=243) (u:=70226) (v:=4505) (P:=7756125) (bnd:=7499) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=246)
          (merge (c:=245)
            (single (certify (k:=244) (u:=1766319049) (v:=113076990) (P:=56460157) (bnd:=8195) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=245) (u:=51841) (v:=3312) (P:=298598490) (bnd:=8779) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=247)
            (single (certify (k:=246) (u:=88805) (v:=5662) (P:=22413580) (bnd:=7871) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=247) (u:=85292) (v:=5427) (P:=56789425) (bnd:=8197) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))
      (merge (c:=252)
        (merge (c:=250)
          (merge (c:=249)
            (single (certify (k:=248) (u:=63) (v:=4) (P:=64012158) (bnd:=8239) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=249) (u:=8553815) (v:=542076) (P:=73300258) (bnd:=8286) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=251)
            (single (certify (k:=250) (u:=39480499) (v:=2496966) (P:=90078572) (bnd:=8359) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=251) (u:=3674890) (v:=231957) (P:=1298496400) (bnd:=9294) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))))
        (merge (c:=254)
          (merge (c:=253)
            (single (certify (k:=252) (u:=127) (v:=8) (P:=524386302) (bnd:=8976) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=253) (u:=3222617399) (v:=202604220) (P:=3765830718) (bnd:=9667) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))
          (merge (c:=255)
            (single (certify (k:=254) (u:=255) (v:=16) (P:=4244832510) (bnd:=9709) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
            (single (certify (k:=255) (u:=16) (v:=1) (P:=34158805758) (bnd:=10440) (by decide +kernel) (by decide +kernel) (by decide) (by decide))))))))
private lemma checked : Block 17 256 := (merge (c:=136) (merge (c:=76) (merge (c:=46) block17 block46) (merge (c:=106) block76 block106)) (merge (c:=196) (merge (c:=166) block136 block166) (merge (c:=226) block196 block226)))
open Finset OeisA224
open OMA.RoughSquares OMA.R_OeisA224_conjecture_R1_H2_R1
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

private lemma parts {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card=4) :
    ∃ l : List Part, l.length=4 ∧ l.Pairwise (fun a b => a.p < b.p) ∧
      n = num l ∧ 16*a n = den l := by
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
        rw [Finset.prod_mul_distrib,Finset.prod_const,show F.card=4 from hc,prod_counts n nz]; rfl
      _ = _ := Finset.prod_congr rfl (fun p hp => by simp [f,hp])

end OrdowskiMixed

open OrdowskiMixed OeisA224

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k hk hk' ns
  obtain ⟨u,v,hu,hv,eq,hb,hgood⟩ := checked k hk hk' ns
  refine ⟨u,v,by exact_mod_cast hu,by exact_mod_cast hv,by exact_mod_cast eq,?_,?_⟩
  · zify [show 4 ≤ k by omega] at hb
    exact hb
  intro X Y j _ hnorm _ _ z' n' hx ho hs _ hy
  have hn (i : ℕ) :
      let w := (fun z : ℤ × ℤ => (u*z.1+(k:ℤ)*v*z.2,v*z.1+u*z.2))^[i] (X,Y)
      w.1^2+(k:ℤ)-4=k*w.2^2 := by
    induction i with
    | zero => exact hnorm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let w := (fun z : ℤ × ℤ => (u*z.1+(k:ℤ)*v*z.2,v*z.1+u*z.2))^[i] (X,Y)
      change ((u:ℤ)*w.1+k*v*w.2)^2+k-4 = k*((v:ℤ)*w.1+u*w.2)^2
      have eu : (u:ℤ)^2=k*(v:ℤ)^2+1 := by exact_mod_cast eq
      change w.1^2+(k:ℤ)-4=k*w.2^2 at ih
      linear_combination ih + (w.1^2-k*w.2^2)*eu
  have he : z'.1^2+(k:ℤ)-4=k*z'.2^2 := hn j
  rw [hx,hy] at he
  obtain ⟨l,hl,hord,hnl,hal⟩ := parts ho hs
  have ha : 1 ≤ a n' := by
    rw [a, if_neg (show n'≠0 by rintro h; rw [h] at hs; simp at hs), Finset.one_le_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by
      have := Nat.odd_iff.mp ho; omega), by simp⟩⟩
  apply hgood l hl hord n' ho hnl (a n') ha hal
  zify [ha]
  nlinarith only [he]
