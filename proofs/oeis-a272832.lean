import OMAStatements.S_oeis_a272832

open OMA.S_oeis_a272832 PowerSeries

namespace Scale694

-- Eight six-bit destinations per state, and one output bit per state.
def q21 : Array ℕ := #[
  4676179464256,4467856773185,49075456078213,5294822527043,4687118209092,
  75882496852933,93743334109586,101864110585046,4956795179080,120148797769298,
  133887392335126,50681136379231,50862665900434,5305979375693,49109312502166,
  181721452856914,186663953876246,77837143296735,77944584594413,106949771343087,
  137736102954287,94524162540895,75919574502512,103456620770847,107717228332575,
  181721452856914,120924257516255,182496914963167,186663953876246,134998866184159,
  187775430084575,138503559968735,120933921192671,135617341474783,103651353961711,
  78563227694061,135743237748015,50896270666159,93777224087983,75927241690672,
  120182570307119,182496912603871,187775427725279,182506576280863,188393903052767,
  78563227694061,188519799289135,77981293145199,75927241690672,181755225394735,
  182496912603871,187775427725279,182506576280863,188393903052767,77981293145199,
  188519799289135,181755225394735]

def lit (q : ℕ) := Nat.testBit 122061324965280061 q

def q65 (t x y : Bool) := 4 * t.toNat + 2 * x.toNat + y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (q21[q]?.getD 0) / 64 ^ q65 t x y % 64

def q55 (n : ℕ) (b : Bool) : ℕ := 2 * n + b.toNat

def prev (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

lemma q33 (n : ℕ) (b : Bool) : q55 n b / 2 = n := by
  cases b <;> simp [q55]; omega

lemma q16 (n : ℕ) (b : Bool) : (q55 n b % 2 == 1) = b := by
  cases b <;> simp [q55]

lemma q30 (n : ℕ) (b : Bool) : (q55 n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [q55]

lemma q32 (n : ℕ) (b : Bool) :
    q55 n b + 1 = q55 (if b then n + 1 else n) (!b) := by
  cases b <;> simp [q55]; omega

lemma q31 (n : ℕ) (b : Bool) :
    prev (q55 n b) = q55 (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [q55, prev]; omega

def q43 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w + 1, t, x, y => go (q43 w (t / 2) (x / 2) (y / 2)) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)

lemma q11 (w t x y : ℕ) (bt bx by' : Bool) :
    q43 (w + 1) (q55 t bt) (q55 x bx) (q55 y by') =
      go (q43 w t x y) bt bx by' := by
  simp only [q43, q33, q16]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def q39 (w t x y : ℕ) : Local :=
  ⟨q43 (w + 1) t x y, q43 (w + 1) (t + 1) x y,
   q43 (w + 1) t (prev x) y, q43 (w + 1) t (x + 1) y,
   q43 (w + 1) t x (prev y), q43 (w + 1) t x (y + 1), x == 0, y == 0, t == 0⟩

def q46 (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma q8 (w t x y : ℕ) (bt bx by' : Bool) :
    q39 (w + 1) (q55 t bt) (q55 x bx) (q55 y by') =
      q46 (q39 w t x y) bt bx by' := by
  simp only [q39, q46, q32, q31, q30, q11]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy]

def q34 (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (l.toNat + h.toNat + d.toNat + u.toNat))

def q59 (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = q34 694 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (q59 s) := by unfold q59; infer_instance

abbrev q60 := Fin 272

-- Each of the six states fits in six bits. The three high bits mark the zero coordinates.
def words : Array ℕ := #[
  482127122560,344671391937,413407641857,275968692289,209431052610,69827039619,
  138529743300,1141125633,344688169025,69843816641,69810262081,1090785345,
  413407645761,138529751297,138529738817,212703408453,72026718790,146164175495,
  1191469768,215975764293,81691194313,149438354442,14129861707,69894148867,
  1208234817,72095159436,69994811779,1258603725,1292120577,138529764228,
  1141146433,151616791950,1308931277,138529792452,1141166593,1292161537,
  222520475973,88135242703,155983565840,20674573393,21748577361,75418645650,
  72244822598,8877319443,1392797000,78640137362,81911961161,22840157460,
  14296323733,158160717206,8961201427,146164245127,1191523784,159252022678,
  26145002772,162524653322,8761198423,1392850440,1208254977,8927659992,
  1476744520,1459979720,95820006546,88355743321,28210701588,36848375514,
  106609620569,29284443412,38998743643,159256741270,33662768404,169069864732,
  25175869341,33663030548,170164840220,35913812638,22890235871,14480943125,
  9080010839,1459966664,34704017375,40251538144,12324305697,14515831883,
  1426376845,1208275777,75590412498,9029626146,1644454600,78812171107,
  82194510793,12273990564,14566069323,1426467149,1292141377,14499072997,
  1694807245,1258706125,1308981645,178880629206,14329960998,1191600840,
  181062454311,40385768552,149438493706,14129988683,1711634765,14633278437,
  117350766169,44316828948,49739045481,106613347929,33666176276,183253427996,
  47727332010,183251068700,46518061023,50990586603,18970704684,21144450129,
  22218454097,85257283821,88806331343,18953984942,21177889873,85257284451,
  88638559183,18953943982,22251893841,21127687151,9380631827,8877438227,
  22201691119,26564695316,26061501716,1476757000,34082723092,33579529492,
  26111723487,33629751263,22890498015,9112254424,34703493087,40254159584,
  23075092447,14480967317,190878697968,51275803761,155983741968,20674712657,
  190878698535,51124808817,155983705104,21748716625,21228342255,22302346223,
  26111461343,33630275551,26296055775,25209207585,9147119447,26296317919,
  46514653151,50992945899,28445636575,37032998618,58509400811,29519378399,
  39183367323,59402721897,50999237355,54215440351,59587345010,50996878059,
  44551763935,59589704297,33633159135,33813821407,31855606572,25444349853,
  33814083551,32931183404,36182293726,47729167018,33819588575,55477926700,
  47997647539,33817229279,45814250284,57661323946,33814345695,34888087519,
  33814869983,46699247583,50992983339,56362923999,58509401396,39183403611,
  33817753567,32006602092,33820112863,32931183989,36333288094,23074830303,
  34888611807,1426479245,18955779566,21131619759,9029744930,1644508616,
  22205885430,26681873684,25158970852,9197406039,85259680621,18953985527,
  22402888785,22210903023,34082198804,31989890551,25628854173,34082460948,
  32914472439,36366797470,1694857613,41532751279,14749391398,1644585672,
  43831753718,40637426792,12274068388,14566196299,58641002033,41629437359,
  1392928072,43777182710,40640048680,22840304916,14296450709,198512331824,
  51275804216,21748745297,61074492399,51261423160,28210820372,36848502490,
  58777841208,29284562196,38998870619,41750810031,43898854390,50996878644,
  49923705449,45814250869,48146807466,46702655455,34085606676,45797539319,
  48180316842,53498051567,51259026545,18953993134,21178029137,22252033105,
  51265318456,44316947732,49739172457,53565152239,18955828142,22210866159,
  58775219313,60957051887]

def q51 (i : q60) : Local :=
  let b := words[i.val]?.getD 0
  ⟨b%64,b/64%64,b/4096%64,b/262144%64,b/16777216%64,b/1073741824%64,
   b.testBit 36,b.testBit 37,b.testBit 38⟩

-- States with identical transitions share a row. Its eight base-272 digits
-- are the destination indices in increasing input order.
def rowId : Array ℕ := #[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  16,17,18,19,20,21,22,23,24,25,5,26,7,27,28,29,
  30,6,7,7,19,31,32,33,34,35,16,36,37,38,20,39,
  40,41,42,17,43,44,45,21,46,47,48,49,50,51,38,31,
  52,53,54,52,55,44,56,32,57,56,58,59,60,61,62,63,
  64,65,66,67,68,24,69,70,18,71,20,72,22,73,28,74,
  30,26,75,76,77,18,78,79,21,22,80,81,54,52,82,54,
  56,58,83,58,64,84,85,86,87,71,31,88,33,71,31,88,
  34,89,42,36,90,45,39,91,56,52,60,64,60,92,64,65,
  93,61,78,94,32,33,78,94,32,34,95,96,60,64,93,66,
  62,93,64,84,97,98,84,97,99,82,84,97,100,84,97,100,
  64,97,85,101,97,85,102,83,97,85,103,97,85,103,97,97,
  97,97,84,97,84,99,97,85,97,85,102,93,97,68,88,104,
  70,43,90,45,105,46,71,88,34,90,56,106,57,56,106,59,
  75,107,77,18,90,108,105,22,94,109,37,96,108,39,40,78,
  94,34,96,110,52,53,110,52,55,111,96,84,100,85,103,97,
  56,106,83,90,110,106,33,34,110,52,82,96,106,90,110,96]

def rows : Array ℕ := #[
  773483374956213008,1216113447713217416,1217329842062868284,1216114947488454195,
  2431821939933536783,3095157365662929319,3758492791531863293,1216115079017211579,
  1216113453186849672,1216113447874799018,1216113453348431274,1216114947650037435,
  1217329847536500540,1217329842224007614,1217329847697639870,4421421762456485236,
  5306275452560897993,6190722687215470673,6413460317055903705,4421421762476608884,
  7517393522796630830,8291284853119381925,9175732104174653468,3118240154566119847,
  1216115352698824379,10170735243161035766,3894655393006160189,3758591054178123005,
  1216115401961514683,11607961999471103395,3894655458689747274,12160745741385097214,
  12603774831067015237,13265894109002212036,13265894109022335684,14150747799106624793,
  6553281019049868705,6443427446509168601,14150747799187119385,15366456274885925380,
  16030198171117633372,16914645407402164418,6553281144943410618,6413571979153926105,
  16914645407482659010,15366456400779467291,17688536735807468652,6443539108607191001,
  1216115204910753467,15596511500454867802,6443427895347013671,6413572427991771175,
  15366456274906049028,18572983955978789330,18659558755358674942,19346875247986114626,
  15366456400799590939,20120766616624291520,20203276877319993413,20894657908631616816,
  21005621543307270251,16030198439325613920,17688536927384597614,6413460765893748775,
  21005621543890856043,21767362816682377953,22331854948193375190,9175732782905053339,
  3938391203559573821,14182739734604029209,23547999667311438575,23879530413687748982,
  24653558694228976505,3938581773540198717,25538005945282916609,3894846028670372170,
  16914766002468028610,26311897275599451145,26606310051765887983,27417456302524516130,
  3938581839223785802,25538006065702826265,19346875248046708338,20894657908692210528,
  27828499116499679603,28080694692023387256,13265894869837095759,13265894869857219407,
  28523015154326196697,29075388428452698691,29075388428472822339,6443539557445036071,
  15596511779610112881,21005621822462515358,29407462482032517746,29075388472241756747,
  29075388472261880395,21005621823046101150,18572984125661389297,19346875417668714593,
  19346875417729308305,20120766737044201174,20894658029051526470,20894658029112120182,
  29078223156914494019,24653558978857853869,28523015438955074061,29078238045194230339,
  27417456461259851583,29075403360521493067,29407462640767853199,29078238088983288395]

def q64 (i : q60) (t x y : Bool) : q60 :=
  let r := rowId[i.val]?.getD 0
  ⟨(rows[r]?.getD 0 / 272 ^ q65 t x y) % 272, Nat.mod_lt _ (by decide)⟩

def checkState (i : q60) : Prop := q59 (q51 i) ∧
    ∀ t x y : Bool, q51 (q64 i t x y) = q46 (q51 i) t x y

instance (i : q60) : Decidable (checkState i) := by unfold checkState; infer_instance

def subgroupIndex (b : Fin 17) (j : Fin 16) : q60 := ⟨b.val * 16 + j.val,by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma q20 (i : q60) : checkState i := by
  have h : ∀ b : Fin 17, ∀ j : Fin 16, checkState (subgroupIndex b j) := by
    intro b
    fin_cases b <;> decide +kernel
  let b : Fin 17 := ⟨i.val/16,by omega⟩
  let j : Fin 16 := ⟨i.val%16,by omega⟩
  have he : i = subgroupIndex b j := Fin.ext (by simp only [subgroupIndex,b,j]; omega)
  rw [he]
  exact h b j

lemma q36 : q39 0 0 0 0 = q51 0 := by decide +kernel

lemma q23 (n : ℕ) : q55 (n / 2) (n % 2 == 1) = n := by
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [q55, h] <;> omega

lemma q50 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∃ i, q39 w t x y = q51 i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t = 0 := by omega
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨0, q36⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i, hi⟩ := ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)
    refine ⟨q64 i (t % 2 == 1) (x % 2 == 1) (y % 2 == 1), ?_⟩
    have h := q8 w (t / 2) (x / 2) (y / 2) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)
    rw [q23, q23, q23, hi, ← (q20 i).2] at h
    exact h

lemma q9 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    q43 (w + 1) t x y = q43 w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t = 0 := by omega
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (q43 (w + 1) (t / 2) (x / 2) (y / 2)) _ _ _ = go (q43 w _ _ _) _ _ _
    rw [ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)]

lemma q10 (w u t x y : ℕ) (hu : w ≤ u) (ht : t < 2 ^ w) (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) : q43 u t x y = q43 w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) hu
    rw [q9 u t x y (by omega) (by omega) (by omega), ih]

def q57 (t x y : ℕ) := lit (q43 (t + x + y + 1) t x y)

lemma q38 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    q57 t x y = lit (q43 w t x y) := by
  unfold q57
  by_cases h : w ≤ t + x + y + 1
  · rw [q10 w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t + x + y + 1)
    rw [q10 (t + x + y + 1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma q19 (r t x y : ℕ) (hr : r = 694) :
    (t = 0 → q57 t x y = decide (x = 0 ∧ y = 0)) ∧
    q57 (t + 1) x y = q34 r (q57 t x y) (q57 t (prev x) y) (q57 t (x + 1) y)
      (q57 t x (prev y)) (q57 t x (y + 1)) := by
  let w := t + x + y + 2
  have hw : t + x + y + 2 < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := q50 w t x y (by omega) (by omega) (by omega)
  have h := (q20 i).1
  rw [← hi] at h
  simp only [q59, q39] at h
  have hpow : t + x + y + 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x + 1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y + 1 := by unfold prev; split <;> omega
  rw [q38 (w + 1) t x y (by omega) (by omega) (by omega),
    q38 (w + 1) (t + 1) x y (by omega) (by omega) (by omega),
    q38 (w + 1) t (prev x) y (by omega) (by omega) (by omega),
    q38 (w + 1) t (x + 1) y (by omega) (by omega) (by omega),
    q38 (w + 1) t x (prev y) (by omega) (by omega) (by omega),
    q38 (w + 1) t x (y + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · subst hr; exact h.2

def q56 (t : ℕ) (x y : ℤ) := q57 t x.natAbs y.natAbs

lemma q26 (x y : ℤ) : q56 0 x y = decide (x = 0 ∧ y = 0) := by
  simpa [q56] using (q19 694 0 x.natAbs y.natAbs (rfl : 694 = 694)).1 rfl

lemma q35 (x : ℤ) :
    ((x - 1).natAbs = prev x.natAbs ∧ (x + 1).natAbs = x.natAbs + 1) ∨
    ((x + 1).natAbs = prev x.natAbs ∧ (x - 1).natAbs = x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    unfold prev; split <;> omega

lemma q27 (r t : ℕ) (x y : ℤ) (hr : r = 694) :
    q56 (t + 1) x y = q34 r (q56 t x y) (q56 t (x - 1) y) (q56 t (x + 1) y)
      (q56 t x (y - 1)) (q56 t x (y + 1)) := by
  unfold q56
  rw [(q19 r t x.natAbs y.natAbs hr).2]
  unfold q34
  rcases q35 x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases q35 y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> ac_rfl

def q37 (t : ℕ) (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (j : ℕ) =>
    (List.range (2 * t + 1)).map fun (i : ℕ) => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)

def q22 (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => applyRule r (q22 r t) (q22 r t) (q22 r t)
      (q22 r t) (q22 r t)

lemma q1 (r : ℕ) (c n s w e : Bool) :
    applyRule r c n s w e = q34 r c w e n s := by
  unfold applyRule q34; congr 1; omega

lemma q48 (r t : ℕ) (hr : r = 694) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    q56 t x y = q22 r t := by
  induction t generalizing x y with
  | zero => rw [q26]; simp [q22]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [q27 r t x y hr, ih x y (by omega), ih (x - 1) y (by omega),
      ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rw [q22]
    exact (q1 r _ _ _ _ _).symm

lemma q6 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma q2 (t : ℕ) (bg : Bool) (f : ℤ → ℤ → Bool)
    (hout : ∀ u v : ℤ, u < -(t : ℤ) ∨ (t : ℤ) < u ∨ v < -(t : ℤ) ∨ (t : ℤ) < v → f u v = bg)
    (x y : ℤ) :
    getCell t (bg, q37 t f) x y = f x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold q37
    rw [q6 _ _ _ _ hiy, q6 _ _ _ _ hix, hix_eq, hiy_eq]
  · symm; apply hout; omega

lemma q3 {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma q53 (r t : ℕ) (hr : r = 694) :
    stageCfg r t = (q22 r t, q37 t (q56 t)) := by
  induction t with
  | zero =>
    simp [stageCfg, q22, q37, q26]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (q22 r t, q37 t (q56 t)) = q56 t := by
      funext x y; exact q2 t (q22 r t) (q56 t) (q48 r t hr) x y
    dsimp only [stepCfg]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [List.bind_eq_flatMap, List.pure_def, q3, q37]
    apply List.map_congr_left; intro iy _
    apply List.map_congr_left; intro ix _
    rw [q27 r t _ _ hr]
    exact q1 r _ _ _ _ _

lemma q5 (n : ℕ) (g : ℕ → Bool) :
    (((List.range n).map g).count true : ℤ) = ∑ i ∈ Finset.range n, ((g i).toNat : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil]
    push_cast
    rw [ih]
    cases g n <;> simp

lemma q12 (n : ℕ) (g : ℕ → ℕ) :
    (Nat.cast (((List.range n).map g).sum) : ℤ) = ∑ i ∈ Finset.range n, (g i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

lemma q14 (t : ℕ) (f : ℤ → ℤ → Bool) :
    (Nat.cast (((q37 t f).map fun row => row.count true).sum) : ℤ) =
      ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
        ((f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)).toNat : ℤ) := by
  unfold q37
  simp only [List.map_map, Function.comp_def]
  rw [q12]
  apply Finset.sum_congr rfl
  intro j _
  exact q5 (2 * t + 1) (fun i => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t))

lemma q18 (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) =
      2 * (∑ i ∈ Finset.range (t + 1), f i) - f 0 := by
  rw [show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t + 1), f (((i : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.sum_range_reflect f (t + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i : ℤ) - ↑t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t + 1 + i : ℕ) : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range t, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t : ℤ) + 1 + i - ↑t = ↑(i + 1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def q62 (b : Bool) (n : ℕ) := if b then 2 ^ n else 1

def q63 (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  q63 v fun y => q63 u fun x => f (go q true x y)

def q58 (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (q62 v n), ∑ i ∈ Finset.range (q62 u n),
    f (q43 n (2 ^ n - 1) i j)

def q52 (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := q58 n u v q52

lemma q54 (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma q24 (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (q62 b (n + 1)), f i =
      ∑ i ∈ Finset.range (q62 b n), q63 b (fun bit => f (q55 i bit)) := by
  cases b
  · simp [q62, q63, q55]
  · simp only [q62, ↓reduceIte, q63, q55, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, q54]

lemma q29 (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    q58 (n + 1) u v f = q58 n u v (mix u v f) := by
  have ht : 2 ^ (n + 1) - 1 = q55 (2 ^ n - 1) true := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    simp [q55, pow_succ]; omega
  unfold q58
  rw [q24 v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, q63, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    q24 u n, ht, q11]

lemma q40 : ∀ q : Fin 57, ∀ t x y : Bool, go q.val t x y < 57 := by decide +kernel

lemma q13 (w t x y : ℕ) : q43 w t x y < 57 := by
  induction w generalizing t x y with
  | zero => change 0 < 57; decide
  | succ w ih => exact q40 ⟨_, ih (t / 2) (x / 2) (y / 2)⟩ _ _ _

def q45 (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => q52
  | k + 1 => mix u v (q45 k u v)

def q44 (k : ℕ) (u v : Bool) : List ℤ :=
  match k with
  | 0 => (List.range 57).map q52
  | k + 1 =>
    let prev := q44 k u v
    (List.range 57).map (fun q => mix u v (fun s => prev.getD s 0) q)

lemma q28 (k : ℕ) (u v : Bool) :
    ∀ q < 57, (q44 k u v).getD q 0 = q45 k u v q := by
  induction k with
  | zero =>
    intro q hq
    exact q6 57 q52 q 0 hq
  | succ k ih =>
    intro q hq
    unfold q44 q45
    dsimp only
    rw [q6 57 _ q 0 hq]
    unfold mix
    congr 1; funext y; congr 1; funext x
    exact ih (go q true x y) (q40 ⟨q, hq⟩ true x y)

lemma q17 (n k : ℕ) (u v : Bool) :
    count (n + k) u v = q58 n u v (q45 k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih, q29]
    rfl

set_option maxHeartbeats 4000000 in
lemma q15 : ∀ u v : Bool,
    let v3 := q44 3 u v
    let v4 := q44 4 u v
    let v5 := q44 5 u v
    let v6 := q44 6 u v
    let v7 := q44 7 u v
    ∀ q : Fin 57, v7.getD q.val 0 = 10 * v6.getD q.val 0 - 35 * v5.getD q.val 0 + 50 * v4.getD q.val 0 - 24 * v3.getD q.val 0 := by
  intro u v; cases u <;> cases v <;> decide +kernel

lemma q41 (u v : Bool) (q : Fin 57) :
    q45 7 u v q.val = 10 * q45 6 u v q.val - 35 * q45 5 u v q.val + 50 * q45 4 u v q.val - 24 * q45 3 u v q.val := by
  simpa only [q28 _ u v q.val q.isLt] using q15 u v q

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n + 7) u v = 10 * count (n + 6) u v - 35 * count (n + 5) u v + 50 * count (n + 4) u v - 24 * count (n + 3) u v := by
  simp only [q17, q58, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact q41 u v ⟨_, q13 n _ x y⟩

lemma q7 (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
      f (((i : ℤ) - ↑t).natAbs) (((j : ℤ) - ↑t).natAbs) =
    4 * (∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1), f i j) -
      2 * (∑ j ∈ Finset.range (t + 1), f 0 j) - 2 * (∑ i ∈ Finset.range (t + 1), f i 0) + f 0 0 := by
  rw [q18 t (fun y => ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) y)]
  have inner (y : ℕ) := q18 t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma q42 (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (q62 v n), ∑ i ∈ Finset.range (q62 u n),
      ((q57 (2 ^ n - 1) i j).toNat : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold count q58 q52
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : q62 b n ≤ 2 ^ n := by cases b <;> simp [q62, Nat.one_le_two_pow]
  rw [q38 n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma q4 (k : ℕ) (u v : Bool) :
    count k u v = (q44 k u v).getD 0 0 := by
  have h := q17 0 k u v
  rw [Nat.zero_add] at h
  rw [h]
  have su : q62 u 0 = 1 := by cases u <;> rfl
  have sv : q62 v 0 = 1 := by cases v <;> rfl
  unfold q58
  rw [su, sv]
  simp only [Finset.sum_range_one, q43]
  exact (q28 k u v 0 (by decide)).symm

lemma sampled_eq (n r : ℕ) (hr : r = 694) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * count n true true - 2 * count n false true - 2 * count n true false + count n false false := by
  have h : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold countOn
  rw [q53 r _ hr]
  dsimp only
  rw [q14]
  unfold q56
  rw [q7 (2 ^ n - 1) (fun i j => ((q57 (2 ^ n - 1) i j).toNat : ℤ))]
  simp only [q42, q62, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2 : ℕ) ^ n - 1 + 1 = 2 ^ n by omega]

lemma sampled_fast (n r : ℕ) (hr : r = 694) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * (q44 n true true).getD 0 0 - 2 * (q44 n false true).getD 0 0 -
      2 * (q44 n true false).getD 0 0 + (q44 n false false).getD 0 0 := by
  rw [sampled_eq n r hr]
  simp only [q4]

end Scale694


section Proof_a272832

lemma a_rec (n : ℕ) :
    (a (n + 7) : ℤ) = 10 * a (n + 6) - 35 * a (n + 5) + 50 * a (n + 4) - 24 * a (n + 3) := by
  simp only [a, Scale694.sampled_eq _ 694 rfl, Scale694.count_rec n]
  ring

lemma a_init :
    (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 5 ∧ (a 2 : ℤ) = 21 ∧ (a 3 : ℤ) = 85 ∧
    (a 4 : ℤ) = 377 ∧ (a 5 : ℤ) = 1633 ∧ (a 6 : ℤ) = 6929 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [a, Scale694.sampled_fast _ 694 rfl]; decide +kernel

set_option maxHeartbeats 2000000 in
lemma alg_a272832 (F : ℕ → ℤ)
    (hinit : F 0 = 1 ∧ F 1 = 5 ∧ F 2 = 21 ∧ F 3 = 85 ∧ F 4 = 377 ∧ F 5 = 1633 ∧ F 6 = 6929)
    (hrec : ∀ n, F (n + 7) = 10 * F (n + 6) - 35 * F (n + 5) + 50 * F (n + 4) - 24 * F (n + 3)) :
    (∀ n, 2 < n → F n = 2 * 4 ^ n - 16 * 3 ^ (n - 2) + 2 ^ (n - 1) + 1) ∧
    (PowerSeries.mk F * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X)) =
      1 - 5 * X + 6 * X ^ 2 + 36 * X ^ 4 - 92 * X ^ 5 + 48 * X ^ 6) := by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := hinit
  constructor
  · intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n < 7
      · interval_cases n <;> norm_num [v3,v4,v5,v6]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
      rw [hrec, ih (k+6) (by omega) (by omega), ih (k+5) (by omega) (by omega),
        ih (k+4) (by omega) (by omega), ih (k+3) (by omega) (by omega)]
      simp only [Nat.reduceSubDiff,pow_add]
      ring
  rw [show ((1-X)*(1-2*X)*(1-3*X)*(1-4*X) : PowerSeries ℤ) =
      1-10*X+35*X^2-50*X^3+24*X^4 by ring]
  ext (_|_|_|_|_|_|_|m) <;>
    simp [v0,v1,v2,v3,v4,v5,v6,pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℤ →+* _),-eq_intCast]
  linear_combination hrec m

end Proof_a272832

theorem OMA.solution : type_of% @OMA.S_oeis_a272832.main :=
  alg_a272832 (fun n => (a n : ℤ)) a_init a_rec
