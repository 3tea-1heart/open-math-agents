import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H3_R1

-- Credit: @aroth01, @masonhargrave, @cole-dexter, @adammcarter, @CelestiaDominance, @AllInStride, @ChristFollower873461
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H4.lean
/-
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H3.R1.H4` (root jumpFloor `N0 = 389`, 33 chunks).
Template header:
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2`:
no unitary perfect number has unique odd prime square factor `3`, `v_3(n) = 7`, and
`padicValNat 2 n % 8 = 4` with `padicValNat 2 n >= 262` (in the form of the step: the equation for `a` and the
set `P` of simple odd primes, with `17` and `547` dividing no `p + 1`).

Credit: the search, its soundness proof and the chunked certificate format are those of the merged proof of the
sibling step `...R2.H2.R1.H4` (itself adapted from the merged proof of `...R1.H2.R1.H2.R3.H3`), building on the
window search of @aroth01. This file changes only: the closed prime `257` becomes `17` (`17 | 2 ^ a + 1` since
`a = 4 mod 8`; `isClosed`, `Ctx.hc257`, `isClosed_false`), the compositeness oracle `comp` additionally runs
Fermat's test to the base 3 below `2 ^ 128` (the divisor oracle alone lets large composites through in this
case, and the search then never closes), and a new certificate: the root list, the chunk states and the decision
bitstreams in Section 8 were recomputed by a script (nothing about them is trusted). The step and its reduction
are by @cole-dexter, @adammcarter, @CelestiaDominance, @AllInStride and @ChristFollower873461.

`547 | 1 + 3 ^ 7` (forcing `137`, `23`) and `17 | 2 ^ a + 1` are closed simple primes of `n`, leaving zero open
primes at the root. The kernel-checked refutation uses jump-floor advancement, an exact Mersenne-prime tail
bound below `2 ^ 61 - 1`, per-open-prime subset-product least-child bounds, the compositeness oracle, and an
untrusted per-chunk decision bitstream.
-/

namespace OMA.Erdos1052_Low_H3_R1_H4


theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


end OMA.Erdos1052_Low_H3_R1_H4

namespace OMA.P_Erdos1052_H3_R1_H4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
open OMA.Erdos1052_Low_H3_R1_H4 (dvd257)

-- Section 1. Kernel-evaluated arithmetic, compositeness oracle, and search.

def ALL_PRIMES : ℕ := 18863868445867092483124269217611975114348979763938352731328971155750265658612102955913176995429155885679978615656869652908718129823398703207013198002518305722085808614640559355460104576267708192127786935091435564124775252534954511959719382795496519047881151738250562047931307805184271624734276082882224802025638880918312383155134553603670031580356811423336702300435849984435437111592629192143048254632572528958827471677691696959091519055826153294529284277918887938607769591050542664306715204827647422819067944696934211091142816695778066140071000757432301688358595132336364008391388101654998868239708922108541594597763749681723073765911064445683928437874821324271169020033961881658261310308083498137964660801053513604329535596071601543915688953201954554018195966880811391320405348950188323972284570534784556788326592443763537099175179934602914721397021383688129570586826449003970856854577963826406239903477795827500252679931816207087910789987010585857210620064841545829187840301610609234190480758302259048487766038799096308669998685569559766961191334250984050491984638776838550348663753000861851537757696975138242587056216517475597889818749935591114518319582933911680881887728110500505319982498618409592655090361356222736901900198527642335265354798263132584349782075766601351772269969815297736968774781988506099152345991043187703544276509887562002656494807295952503855100586242391428098803320123636699314905281575575896915111241403091297810230696539747448849492590372952962827847083540169855745082245111760873959579117025232540525344541749295956700704222473616023932151391731150156140718548508203796419243903062501044886747231297089191982017419706860574938195790466764145295756082147709607808758834034988468233922763272567311069639983153442885967936452993091301124476339092330435046856389337475398481943295788849010039370668334973803471426915015940091961596955519236695790604467064172204209848875309762227038566364535043008488294890666928992505254185416249890640996536604172308355910395358606864626411135746407640880838420387262500087512307932608876749998970581431875330858170008992759315131317524582816210729052544524533055996503709294900994198478650715874980724976741954101605293627872057712762734644737186382581262872366061072804028913485991437220833248449846009193324853250684855094882132394734574735114941386424107449977035336570373845829828185327145548557989303835718583610072740582500427393757613303408226594643093171147983921817768428607084459231607069299024071498531302204990706456245780825693835400028715766563335388604719608396470132692727852212875208589839139440668516188775409676259864489722099987792976424673901763649673310467561789446349917892546547514292798257987626664562840368691603759978598392552150453098416152781566230850557930644246749250400833126265601020753170843487702329589278230156945502905186020343755022262010601777251762882516905761008788675441126708516105237263684362824849914509896285060412147452246940036343061030482694545905605068328956212366961952028026617477661826821101633587948779342216974583255329252169581631567098685154431479931115965913964549928102327432548205085301933548091251817455501936636621669812563898785585664929560845036923655981676415890716139029361028874849176040103428076471298495613006773139829115653202371781106377941963090626402750708028142727763256858852140470026850605612045026987244928038382344937046900526421417568506571396318168424015515326933992651022812542685547834140896322280420774635147607873299421202489129849978723835730947277917869295856428498874865283121078031822467312839829490176796042548057082060497302461997985900255162701106766648557203863269775838048047542612422450284380436916695365454952616396882190099963191320918598388557538677411584478195457221787974205133003679108248174106906153237845255193719949984806659199439907588331690837015294411975371869899784643170261033164641219398936128795774022788724984540614769785381046845904232920651297769433217692532022785831959366083354697973203181193146833787850214039872046167747206860732779782005038778281409984127395658294607004334322701293252667881299194692040023642057600899794355895318062210819544403021900762524820449321990982952701059324273507543741138800269049984802684308626321640640116166722060750172605641095997256136349997656302730351631472421815444121497765426132020635251487484832149501443620972298578739210868615668363557548372735469933653124883740703687388672870719652350377570225810033695501459618757862224070603107579833287274631224220224289942640282169550935385653905536430277862603384096936540132191200132896644873509366270535442118287460371359323138095404958830102542563800244351751297723070765686820885262211566131713205320955514074797722779748970666382684550097765297153488881673372559721811281383167187895839081927379281459654038281426881258531187331708848893986953113452470397102459852760071442770807081876617904468123443884678238718866864675532939913944012191361965046160134230452104990981291812376119902392210501198400740055263628955240641252876449857721876661371907581202627091446390502573289056630100211401882702584509210045729478874930103284552570875079055145717299500650438972083135182614520639359069072236370161533115537298774953931557980847981949813431771413217375901460544159571568607559363499822879131776278369662288844602923567490733727614889898517415460312220832946632271649784223768431842195487049360266696754689308908016200354124182040196018220172321028614020775632471308977453983132058278741484363691367900381012265696661173648140215258284901503119606937976277632940139473541075790418782913819193281173628775099017626211194429915437270792706142828496699412082447778688895120537055676392109661601923984536151296213486266540511564452052504267190261810597322526254959028757535864396487771121076984160611668046554134182437436227626584014524419507796306930536597775895484362667133630571566539777709120647200621188395231085340606654234525143027475358786169840843749176810322095138450469350144955332351773742730337678719791943151607815293434230986639007270034092758276102655788025208050955643167496022123840321880481228047789927243970844328893803908284551744291703189036455987177117567537949362722915205177251484061682045769557105231577877302538851805760144375540640498362807210141087854458338056691289623486014448149026882115438920970908633122120930370759869541469775846529211833680410675930403827883810838402633300658341082336991624387213211197643453494354921262368135129269458112117388809749934323317445718883122206778394956041793136440926154606478560600239144103811184625494394853485973475580539889177004703116341406308050913816283474634481992652054574825222546447825798347852433666177713621761115645991247825219895205929577454111328095877533798823828563595854001975354823478664219424794408393336006798622893012095688385710060347173730974689713254379782708854738612518853187894849297555740261838971741067320126151651610878036340279379073105907783692760716809429520596440307251559782114991385322604317701122664209523194252436123730873057206674590357581436546848047197847966588113013947995450072965862469218493255829272909152965837488349161772435487041581972634186756975967285572856030822150919924804627386042250203951246280016891131666507886470930183999776683737063683055335148870508934814726200037942502695881275090458902198955237132520057630890924296703466042973816694861992144974281441550891106386365245075536167928857765170142621681038134549607617005668008959924131548356111935765706385503643860630260236147100626757540094620925937714978322971506688544926587984045671054703619807819197742702317510076772723832077280496305264542603381567467209609266525940925980121716146459152014957650527430227623156690319228959645311781717091462163753566974741833085275856415192731022127528128440073218370014969201215233206267659408236866201038856297079535386617324389825152300047092674319368777323275624024285876369565324631028119915006309871890365478281688362106688474227597297487272588659413109110895119425154314869587212448294856138080921826022667368551619895085894602621352932848365608905115745109570720248789403197909866432835814997309287868726570388075759210053746220057363590180061951389673986544865992768215362754105892991147719745800070355721229793152526941120082383334815887217618069843554785455704311208409822485937716459131009402573794189470160185817740535532933040314614887643201438847443579405273428635307053362306458819293019679715845313516058578385706841712963873971156239799168806766595687319122358018647644283475448976833758466371163854751727618392330122779585734431834628503299718235028540559485136913636163258838484197092407145681908704540942381067977578539946261018875671235367685935261246733934878438579041831298284417386339962598538988529507426972866296622395398453367318202958708272764315545599557031683166313075925595248751041113514534573752055356445606482834495679255264392014692423851496123204545989599387737493040263446902123383063722727392263194876681899328650876344343622298126815255040406117749899735262833301194573588747882068725501032890397391141194353676015797643472911272331334687814945421721303510195285996393871247240985639082894152469585237136884966304567710833427891443517854292042604876695088653486584374876687696950473726637199852543475656858689345316623455748806661037813072171239153967466135670669644715366358905944220390822704061471852488686620188968981560787085686906139911205950951821427801396389232860910030977953551624857668598626282772309853478593215005793972852585476935288554667427905755492492833924788553699229021059465527177253493627795916084385976457285742082261106127178068074837642369662877663016072778529034709595976123441158641741237525495024411691559072583787545291130770637010701132514595581281643275246011421028779474740687596499104554792949502844246826787923923312783410914733435548622290362308777494659221638403852311116547100160080406332010369215659960042264153587602471307124800678988299180035681072954772531529109163785376357428103915981716904739699521767568840626527921305548893576475174567408452674193490334798538306889291423746825426249966504126731837497470604169611681886792161383664085444795476670213525649876468735791136030938122030731441049679475155186713665843115353773069109839594541536242150818032086383805215216041641011488698943805685776656759516888114753839344926249617287692702375158721638239323095456960671376148383301810504001724287156123655897262803383255034642529959201822957077439056714013962115710358138394732790340294942937019191525793912966509445216323074028408386254197559179315854876100740747911941265496246781948476720732457148744029198685927630464461457125004967083037881047139000010588932357043273191746389741599930995191352416463918406340788016472694984826377402460256774550991217865883601082813869898723361992775081936935504729877871381890138559623327552002101907843053802918470076993617790120477856880733528881892537496496023418018809224131351540657188897832230464363906754874132903409365677291657781998938217331205833023604527774826417090491119438266267553057652954849100679374518956513000839115538167298466191604668890559769555864146579881793255246330722098396812742329391306883215897269009687706805119069799314299181267566392966541697861027860770106050176794388243593565
def MASK0 : ℕ := 19908016586021407179337289946840402632328317590507773300173168952246092230402291854468359633589080291026970523112514975219445697644435877801355004220967260238878986434075125706058215677794952005938580522790747594919893644193390990288183770228779022012969285698404816138701933028925001158707105655338501861535980795454383595099645017979237276398631598123651646044552496023925051223141433481613289618807732668493672019871682696931778695482561383906891009665757477736131564000489631381399991582299572270510270603220715028645697902291808173327711439372188368271490730571425118431331317149668025636155036099567615676798398818725175951970645484806691567606956949360372294326522314553078279300446315262730254837016376441023
def MASK1 : ℕ := 2120567257010695593904451944449495447632033721727432205559394160400358095740454892545576190365171328220588339411536899689795586161379025714392773832430350979743001459960765883222523724659347865077926506310714918029870188243579205537207229496474949860643745042930330583896832455997195942360312143197435
def MASK2 : ℕ := 31305955416511940522848899718012745599345659956326409762780118754871362121161751579549608617897361194826033417521054913947285924539690540665948069161894870105
def MASK3 : ℕ := 39062167450300862422779241667908869004188697084899631337951728277395945
def MASK4 : ℕ := 1134766132087665374418811114027440454609
def MASK5 : ℕ := 2069089703669
def MASK6 : ℕ := 541
def BASE_NUM : ℕ := 29410086798572907172221908
def BASE_DEN : ℕ := 58820136703657666922151936
def BIG : ℕ := 340282366920938463463374607431768211456

def compCol (v : ℕ) : Bool := cond (let g := Nat.gcd v MASK0; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK1; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK2; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK3; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK4; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK5; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK6; and (Nat.blt 1 g) (Nat.blt g v)) true (false)))))))

def compG (v : ℕ) : Bool :=
  let g := Nat.gcd v ALL_PRIMES
  cond (Nat.blt 1 g) (cond (Nat.blt g v) true (compCol v)) false

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a proper divisor from the prime tables, or (below `BIG`) the failure of
Fermat's test to the base 3. -/
def comp (v : ℕ) : Bool :=
  or (compG v) (and (Nat.blt 3 v) (and (Nat.blt v BIG) (not (Nat.beq (powMod v 16 3 (Nat.sub v 1)) 1))))

def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

def stepPow (n s p : ℕ) : ℕ := cond (Nat.ble (Nat.mul p s) n) (Nat.mul p s) p

def pow2Le (n : ℕ) : ℕ :=
  stepPow n 2 (stepPow n 4 (stepPow n 16 (stepPow n 256
    (stepPow n 65536 (stepPow n 4294967296 (stepPow n 18446744073709551616 1))))))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 31) (or (Nat.beq v 47) (or (Nat.beq v 53) (Nat.beq v 283))))

def dead (F : List ℕ) (v : ℕ) : Bool :=
  or (isBad v) (or (memB v F) (comp v))

def insertOrd (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: t =>
    cond (Nat.blt v a) (v :: a :: t)
      (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def gen (N : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    let t := Nat.mul pw w
    cond (and (Nat.blt N t) (Nat.blt t (Nat.mul 2 N)))
      (let v := Nat.sub t 1
       cond (dead F v) acc (insertOrd v acc))
      acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N F t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N F t w pw acc))
      (gen N F t w pw acc)

def genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 4782969) 0)))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc))
      acc

def isClosed (y : ℕ) : Bool := or (Nat.beq y 398581) (Nat.beq y 257)

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 3188646 Pi) (Nat.mul 1594324 S)

def jumpFloor (S Pi : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul 1594324 S) (Nat.sub (Nat.mul 3188646 Pi) (Nat.mul 1594324 S))) 1

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (14)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 14)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 13 0

def mersenneTail (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 7) (178405961588244985132285746181186892047843328, 123449163658691859464627136201369167223334125) (cond (Nat.ble N 31) (44601490397061246283071436545296723011960832, 41149721219563953154875712067123055741111375) (cond (Nat.ble N 127) (2787593149816327892691964784081045188247552, 2743314747970930210325047471141537049407425) (cond (Nat.ble N 8191) (43556142965880123323311949751266331066368, 43544678539221114449603928113357730942975) (cond (Nat.ble N 131071) (10633823966279326983230456482242756608, 10633621132898929047522326767608725505) (cond (Nat.ble N 524287) (162259276829213363391578010288128, 162258657708078569428890314604543) (cond (Nat.ble N 2147483647) (618970019642690137449562112, 618970019066229384072396801) (cond (Nat.ble N 2305843009213693951) (576460752303423488, 576460752303423487) ((Nat.succ N, Nat.sub N 3)))))))))

def advLim (N : ℕ) (F : List ℕ) (best : ℕ) : ℕ → ℕ → ℕ
  | 0, t => minN best (Nat.sub t 1)
  | Nat.succ k, t =>
    let v := Nat.sub t 1
    cond (Nat.ble best v) best
      (cond (or (Nat.blt v N) (or (memB v F) (comp v)))
        (advLim N F best k (Nat.mul 2 t)) v)

def dfsAsc (N : ℕ) (F : List ℕ) (kadv : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, best => best
  | e :: t, d, pw, best =>
    let nd := Nat.mul e.1 d
    cond (Nat.ble best (Nat.sub (Nat.mul 2 nd) 1)) best
      (let npw := cond (Nat.ble nd N) (stepP N nd e.2 pw) 2
       let b1 := advLim N F best kadv (Nat.mul npw nd)
       let b2 := dfsAsc N F kadv t nd npw b1
       dfsAsc N F kadv t d pw b2)

def minChildJ (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    cond (Nat.ble best (Nat.sub (Nat.mul 2 w) 1)) best
      (let b0 := advLim N F best kadv (Nat.mul pw w)
       let b1 := dfsAsc N F kadv gtAsc w pw b0
       let w3 := Nat.mul 3 w
       let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
       minChildJ N F kadv gtAsc rem w3 pw3 b1)

def minChildRoot (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ :=
  let pw0 := cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2
  let lim := Nat.sub (Nat.mul (Nat.mul 2 e.1) N) 1
  maxN N (minChildJ N F kadv gtAsc (Nat.succ led) e.1 pw0 lim)

def minP23J (N : ℕ) (F : List ℕ) (kadv : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    let b1 := advLim N F best kadv (Nat.mul pw w)
    let w3 := Nat.mul 3 w
    let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
    minP23J N F kadv rem w3 pw3 b1

def minP23 (N PN led kadv : ℕ) (F : List ℕ) : ℕ :=
  let pw0 := cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2
  maxN N (minP23J N F kadv led 3 pw0 BIG)

def mulOpens (N PN led kadv : ℕ) (F : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, num, den =>
    cond (Nat.beq led 0)
      (Nat.blt num den)
      (let q := minP23 N PN led kadv F
       Nat.blt (Nat.mul num (Nat.pow (Nat.succ q) led))
         (Nat.mul den (Nat.pow (Nat.sub q 1) led)))
  | e :: t, prevAsc, num, den =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    mulOpens N PN led kadv F t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1))

def lowOkMode (mode : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi N PN : ℕ) : Bool :=
  cond (Nat.blt N 5) false
    (let led := ledgerLeftA S
     let kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
     match mersenneTail N with
     | (mt1, mt2) =>
       mulOpens N PN led kadv F OQ [] (Nat.mul (Nat.mul BASE_NUM S) mt1) (Nat.mul (Nat.mul BASE_DEN Pi) mt2))

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _ => false
  | h :: t, Pi, N, S, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S)
        (and (eqL h.2.2.2.1 F) (eqP h.2.2.2.2 OQ)))))
      (isHole t Pi N S F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Option (List ℕ) → ℕ → Option ℕ
  | 0, _, _, _, _, _, _, _, _, _ => none
  | Nat.succ f, N, _, _, F, OQ, S, Pi, none, h =>
    cond (upOkA Pi S) (some h)
      (let N1 := maxN N (jumpFloor S Pi)
       let F1 := keepGe N1 F
       cond (isHole holes Pi N1 S F1 OQ) (some h)
         (cond (Nat.blt N1 18446744073709551616)
           (let PN1 := pow2Le N1
            cond (Nat.beq (Nat.mod h 2) 1)
              (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 PN1) (some (Nat.div h 8)) none)
              (let W1 := Nat.sub (Nat.mul 2 N1) 1
               let l := genZ N1 F1 OQ S 14 1 (Nat.mul 2 PN1) []
               search holes f N1 PN1 W1 F1 OQ S Pi (some l) (Nat.div h 2)))
           none))
  | Nat.succ f, _, _, W, F, OQ, S, Pi, some [], h =>
    search holes f W 1 W (keepGe W F) OQ S Pi none h
  | Nat.succ f, _, PN, W, F, OQ, S, Pi, some (y :: r), h =>
    let PNy := cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN
    cond (Nat.beq (Nat.mod h 2) 1)
      (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y PNy) (some (Nat.div h 8)) none)
      (match search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
       | none => none
       | some h2 => search holes f (Nat.succ y) PN W (keepGe (Nat.succ y) F) OQ S Pi (some r) h2)

-- Section 2. Basic boolean and arithmetic bridge lemmas.

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases hb : Nat.ble a b
  · rw [cond_false, max_eq_left (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, max_eq_right (Nat.le_of_ble_eq_true hb)]

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases hb : Nat.ble a b
  · rw [cond_false, min_eq_right (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, min_eq_left (Nat.le_of_ble_eq_true hb)]

theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    have h0 : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
    rw [h0, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem keepO_sublist (y1 : ℕ) : ∀ t : List (ℕ × ℕ), (keepO y1 t).Sublist t
  | [] => List.Sublist.slnil
  | a :: t => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases Nat.beq (y1 % a.1) 0
    · exact List.Sublist.cons_cons a (keepO_sublist y1 t)
    · exact List.Sublist.cons a (keepO_sublist y1 t)

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    have h0 : keepGe N (a :: t) = cond (Nat.ble N a) (a :: keepGe N t) (keepGe N t) := rfl
    rw [h0]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)),
    isHole hs Pi N S F OQ = true → (Pi, N, S, F, OQ) ∈ hs
  | [], Pi, N, S, F, OQ, h => by
    have h0 : isHole [] Pi N S F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5) :: t, Pi, N, S, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5) :: t) Pi N S F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (eqL a4 F && eqP a5 OQ)))) ||
          isHole t Pi N S F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        eqL_eq _ _ h4, eqP_eq _ _ h5]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ h)

theorem stepPow_pow2 {n s p : ℕ} (hs : ∃ d, s = 2 ^ d) (hp : ∃ k, p = 2 ^ k) :
    ∃ k', stepPow n s p = 2 ^ k' := by
  obtain ⟨d, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := hp
  unfold stepPow
  cases Nat.ble (Nat.mul (2 ^ k) (2 ^ d)) n
  · exact ⟨k, rfl⟩
  · exact ⟨k + d, by rw [pow_add]; rfl⟩

theorem stepPow_le {n s p : ℕ} (hp : p ≤ n) : stepPow n s p ≤ n := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p s) n
  · exact hp
  · exact Nat.le_of_ble_eq_true hb

theorem stepPow_lt {n d p : ℕ} (hlt : n < p * 2 ^ (2 * d)) :
    n < stepPow n (2 ^ d) p * 2 ^ d := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p (2 ^ d)) n
  · exact ble_false.mp hb
  · have e : Nat.mul p (2 ^ d) * 2 ^ d = p * 2 ^ (2 * d) := by
      change p * 2 ^ d * 2 ^ d = p * 2 ^ (2 * d); rw [mul_assoc, ← pow_add, two_mul]
    rw [cond_true, e]; exact hlt

theorem pow2Le_pow2 (n : ℕ) : ∃ k, pow2Le n = 2 ^ k := by
  unfold pow2Le
  exact stepPow_pow2 ⟨1, by norm_num⟩ (stepPow_pow2 ⟨2, by norm_num⟩ (stepPow_pow2 ⟨4, by norm_num⟩
    (stepPow_pow2 ⟨8, by norm_num⟩ (stepPow_pow2 ⟨16, by norm_num⟩ (stepPow_pow2 ⟨32, by norm_num⟩
      (stepPow_pow2 ⟨64, by norm_num⟩ ⟨0, rfl⟩))))))

theorem pow2Le_le {n : ℕ} (hn : 1 ≤ n) : pow2Le n ≤ n := by
  unfold pow2Le
  exact stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le hn))))))

theorem pow2Le_lt {n : ℕ} (hn : n < 2 ^ 128) : n < 2 * pow2Le n := by
  unfold pow2Le
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  have h1 := stepPow_lt (n := n) (d := 64) (p := 1) (by simpa using hn)
  have h2 := stepPow_lt (n := n) (d := 32) (p := _) h1
  have h3 := stepPow_lt (n := n) (d := 16) (p := _) h2
  have h4 := stepPow_lt (n := n) (d := 8) (p := _) h3
  have h5 := stepPow_lt (n := n) (d := 4) (p := _) h4
  have h6 := stepPow_lt (n := n) (d := 2) (p := _) h5
  have h7 := stepPow_lt (n := n) (d := 1) (p := _) h6
  rw [pow_one, mul_comm] at h7
  exact h7

theorem not_proper_gcd {p M : ℕ} (hp : p.Prime) :
    (and (Nat.blt 1 (Nat.gcd p M)) (Nat.blt (Nat.gcd p M) p)) = false := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p M) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl]; simp

theorem not_compG {p : ℕ} (hp : p.Prime) : compG p = false := by
  unfold compG
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p ALL_PRIMES) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl, cond_false]
    cases Nat.blt 1 p
    · rfl
    · unfold compCol
      dsimp only
      simp only [not_proper_gcd hp, cond_false, cond_true]

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    show (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v = _
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) : comp p = false := by
  unfold comp
  rw [not_compG hp, Bool.false_or]
  by_cases h3 : 3 < p
  · by_cases hB : p < BIG
    · have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      have hfu : p - 1 < 256 ^ 16 := by
        have hB' : BIG = 256 ^ 16 := by norm_num [BIG]
        omega
      have e : powMod p 16 3 (Nat.sub p 1) = 1 := by
        rw [show Nat.sub p 1 = p - 1 from rfl, powMod_eq p 16 3 (p - 1) hfu, h1]
      rw [e]
      simp
    · have hb : Nat.blt p BIG = false := blt_false.mpr (by omega)
      rw [hb]
      simp
  · have hb : Nat.blt 3 p = false := blt_false.mpr (by omega)
    rw [hb]
    simp

theorem mem_insertOrd (v : ℕ) : ∀ (l : List ℕ) (u : ℕ), u ∈ insertOrd v l ↔ u = v ∨ u ∈ l
  | [], u => by simp [insertOrd]
  | a :: t, u => by
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false, List.mem_cons, List.mem_cons, mem_insertOrd v t u]; tauto
      · have hva : v = a := Nat.eq_of_beq_eq_true heq
        subst hva; rw [cond_false, cond_true, List.mem_cons]; tauto
    · rw [cond_true, List.mem_cons]

theorem pairwise_insertOrd (v : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (insertOrd v l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false]
        have hav : a < v := by
          have h1 := blt_false.mp hlt
          have h2 := beq_false_iff.mp heq
          omega
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, pairwise_insertOrd v t ht⟩
        rcases (mem_insertOrd v t u).mp hu with rfl | hu
        · exact hav
        · exact ha u hu
      · rw [cond_false, cond_true]; exact h
    · rw [cond_true]
      have hva : v < a := Nat.blt_eq.mp hlt
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hva
      · exact lt_trans hva (ha u hu)

-- Section 3. Setting and invariants.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  forbidden31 : 31 ∉ P
  forbidden47 : 47 ∉ P
  forbidden53 : 53 ∉ P
  forbidden283 : 283 ∉ P
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc398581 : ∀ p ∈ P, ¬ 398581 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_desc : OQ.Pairwise (fun a b => b.1 < a.1)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X

structure Inv (P : Finset ℕ) (X : List ℕ) (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  hNW : N ≤ W
  hPN : ∃ k, PN = 2 ^ k
  hPN_l : ∀ v ∈ l, PN ≤ v ∧ v < 4 * PN
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cov : ∀ p ∈ P, p < W → p ∈ X ∨ p ∈ l
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  lnotX : ∀ v ∈ l, v ∉ X
  lb : ∀ v ∈ l, N ≤ v ∧ v < W
  lsort : l.Pairwise (· < ·)

-- Section 4. Elementary lemmas on primes, opens, and the 3-adic ledger.

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 398581 ∧ c ≠ 257 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0) r (ledgerGo S k (r + 1)) := rfl

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 14 ∣ 3 ^ a * s) :
    3 ^ 14 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 14 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 14) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 14 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 13 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. Candidate generation soundness.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N F t w pw acc
  | [], w, pw, acc, v, h => by
    unfold gen; dsimp only
    cases (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact h
    · cases dead F (Nat.sub (Nat.mul pw w) 1)
      · exact (mem_insertOrd _ _ _).mpr (Or.inr h)
      · exact h
  | e :: t, w, pw, acc, v, h => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact acc_sub_gen N F t w pw acc v h
    · exact acc_sub_gen N F t _ _ _ v (acc_sub_gen N F t w pw acc v h)

theorem gen_props (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (gen N F t w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ gen N F t w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | [], w, pw, acc, hs, hb => by
    unfold gen; dsimp only
    cases hwin : (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact ⟨hs, hb⟩
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hwin
      change N < pw * w ∧ pw * w < 2 * N at hwin
      cases hd : dead F (Nat.sub (Nat.mul pw w) 1)
      · refine ⟨pairwise_insertOrd _ acc hs, fun v hv => ?_⟩
        rcases (mem_insertOrd _ acc v).mp hv with rfl | hv
        · exact ⟨by change N ≤ pw * w - 1; omega, by change pw * w - 1 < 2 * N - 1; omega, hd⟩
        · exact hb v hv
      · exact ⟨hs, hb⟩
  | e :: t, w, pw, acc, hs, hb => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact gen_props N F t w pw acc hs hb
    · have h1 := gen_props N F t w pw acc hs hb
      exact gen_props N F t _ _ _ h1.1 h1.2

theorem mem_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ gen N F t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hdead => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    unfold gen; dsimp only
    change T - 1 ∈ cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (dead F (pw * w - 1)) acc (insertOrd (pw * w - 1) acc)) acc
    rw [hEq, hg, cond_true, hdead, cond_false]
    exact (mem_insertOrd _ _ _).mpr (Or.inl rfl)
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hdead => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    unfold gen
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (Nat.mul e.1 w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N F t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hdead
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N F t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hdead
      cases hg : Nat.ble (Nat.mul e.1 w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N F t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ), v ∈ acc → v ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 4782969) 0))
    · exact h
    · exact acc_sub_genZ N F OQ S k _ _ _ v (acc_sub_gen N F OQ w pw acc v h)

theorem genZ_props (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (genZ N F OQ S k w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ genZ N F OQ S k w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | 0, _, _, _, hs, hb => ⟨hs, hb⟩
  | k + 1, w, pw, acc, hs, hb => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 4782969) 0))
    · exact ⟨hs, hb⟩
    · have h1 := gen_props N F OQ w pw acc hs hb
      exact genZ_props N F OQ S k _ _ _ h1.1 h1.2

theorem mem_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 14 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hdead => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := ((Nat.le_mul_of_pos_left w hzj).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 4782969) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      have h4782969 : (4782969 : ℕ) = 3 ^ 14 := by norm_num
      rw [h4782969] at h0
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    unfold genZ
    change T - 1 ∈ cond (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 4782969) 0))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc)) acc
    rw [hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N F OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hdead
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N :=
        ((Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N F OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hdead
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpW : p < 2 * N - 1) (hpX : p ∉ X) :
    p ∈ genZ N F OQ S 14 1 (2 * pow2Le N) [] := by
  have b := i.base
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨k2, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ k2 * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := i.cl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc398581 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ k2 * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 14 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 14 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ k2 := by
    by_contra hi
    have hi0 : k2 = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ k2 * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ k2 * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 14 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hdead : dead F p = false := by
    unfold dead isBad
    simp only [Bool.or_eq_false_iff, beq_false_iff]
    refine ⟨⟨fun e => C.hz (e ▸ hp), fun e => C.forbidden31 (e ▸ hp), fun e => C.forbidden47 (e ▸ hp), fun e => C.forbidden53 (e ▸ hp), fun e => C.forbidden283 (e ▸ hp)⟩, ?_, not_comp hpp⟩
    by_contra hm
    rw [Bool.not_eq_false, memB_iff] at hm
    exact hpX (b.fX p hm)
  obtain ⟨kp, hkp⟩ := pow2Le_pow2 N
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  have hmem := mem_genZ N F OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 14 1 (2 * pow2Le N) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by omega) (by omega)
    j d hjL hdD hwN hled (p + 1) k2 hpw (by omega) (by omega) (by rwa [Nat.add_sub_cancel])
  rwa [Nat.add_sub_cancel] at hmem

-- Section 6. Upper bound, jump floor, Mersenne tail, minChildRoot bounds, and `low_kill`.

theorem up_kill_list {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hchk : upOkA X.prod (succProd X) = true) : False := by
  unfold upOkA at hchk
  rw [Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (3188646 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X F OQ S Pi) (hchk : upOkA Pi S = true) : False :=
  up_kill_list C b.xP b.nd (b.hS ▸ b.hPi ▸ hchk)

theorem jump_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hup : upOkA Pi S = false) :
    Inv P X (maxN N (jumpFloor S Pi)) (keepGe (maxN N (jumpFloor S Pi)) F) OQ S Pi := by
  have b := i.base
  rw [maxN_eq]
  have hlt : 1594324 * S < 3188646 * Pi := by
    unfold upOkA at hup
    exact ble_false.mp hup
  have hge : N ≤ max N (jumpFloor S Pi) := le_max_left _ _
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    le_trans i.hN hge, fun e he => lt_of_lt_of_le (i.oq_lt e he) hge,
    fun p hp hpM => ?_, fun x hx hxM => (mem_keepGe _ F x).mpr ⟨i.fge x hx (le_trans hge hxM), hxM⟩⟩
  by_cases hpN : p < N
  · exact i.cl p hp hpN
  · by_contra hpX
    have hpJ : p < jumpFloor S Pi := by omega
    unfold jumpFloor at hpJ
    have hple : p ≤ 1594324 * S / (3188646 * Pi - 1594324 * S) := by
      change p < 1594324 * S / (3188646 * Pi - 1594324 * S) + 1 at hpJ; omega
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 3188646 * Pi - 1594324 * S)).mp hple
    have hup' : upOkA (p :: X).prod (succProd (p :: X)) = true := by
      rw [List.prod_cons, succProd_cons, ← b.hPi, ← b.hS]
      unfold upOkA
      apply Nat.ble_eq_true_of_le
      change 3188646 * (p * Pi) ≤ 1594324 * ((p + 1) * S)
      have h1 : 3188646 * (p * Pi) = p * (3188646 * Pi - 1594324 * S) + p * (1594324 * S) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]; ring
      have h2 : 1594324 * ((p + 1) * S) = 1594324 * S + p * (1594324 * S) := by ring
      omega
    exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (b.xP x))
      (List.nodup_cons.mpr ⟨hpX, b.nd⟩) hup'

-- Mersenne prime classification below 2^61 - 1

def mFacs : List ℕ := [1, 1, 1, 1, 3, 1, 3, 1, 3, 7, 3, 23, 3, 1, 3, 7, 3, 1, 3, 1, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 1, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3]

theorem mFacs_ok : ∀ i : Fin 61,
    i.1 ∈ ([0, 1, 2, 3, 5, 7, 13, 17, 19, 31] : List ℕ) ∨
      (let d := mFacs.getD i.1 1
       1 < d ∧ d < 2 ^ i.1 - 1 ∧ (2 ^ i.1 - 1) % d = 0) := by
  decide +kernel

theorem mersenne_lt_61 {q k : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hk : q + 1 = 2 ^ k)
    (hlt : q < 2 ^ 61 - 1) :
    q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
  have hk61 : k < 61 := by
    by_contra hge
    have : 2 ^ 61 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    omega
  rcases mFacs_ok ⟨k, hk61⟩ with hmem | ⟨hd1, hdlt, hdmod⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; have hqeq : q = 7 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 31 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 127 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 8191 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 131071 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 524287 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 2147483647 := by omega
      subst hqeq; decide
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [← hqeq] at hdlt hdmod
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h1 <;> omega

theorem prod_le_of_subset_one {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  have h0 : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  simpa using mul_le_mul_of_nonneg_right h1 h0

theorem mersenneTail_spec {N : ℕ} (hN5 : 5 ≤ N) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ N ≤ q ∧ ∃ k, q + 1 = 2 ^ k) :
    0 < (mersenneTail N).2 ∧
      ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ) := by
  classical
  set M61 : ℕ := 2305843009213693951
  have hM61eq : M61 = 2 ^ 61 - 1 := by norm_num
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q < M61)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB1 : ∀ q : ℕ, 2 ≤ q → (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
    rw [le_div_iff₀ (by linarith)]; linarith
  have hB0 : ∀ q ∈ T, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    le_trans zero_le_one (hB1 q (hT q hq).1.two_le)
  have hbig : ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max N M61 : ℕ) : ℚ) + 1) / (((max N M61 : ℕ) : ℚ) - 3) := by
    refine tail_bound _ (T.filter (fun q => ¬ q < M61)) (max N M61) rfl (by omega)
      (fun q hq => by
        obtain ⟨hqT, hge⟩ := Finset.mem_filter.mp hq
        have := (hT q hqT).2.1
        omega)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := (hT q (Finset.mem_filter.mp hq).1).2.2
    obtain ⟨k', hk'⟩ := (hT q' (Finset.mem_filter.mp hq').1).2.2
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hsmall_mem : ∀ q ∈ T.filter (fun q => q < M61),
      N ≤ q ∧ q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqT, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqN, k, hk⟩ := hT q hqT
    exact ⟨hqN, mersenne_lt_61 hqp (by omega) hk (hM61eq ▸ hqlt)⟩
  have hbig0 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => hB0 q (Finset.mem_filter.mp hq).1
  unfold mersenneTail
  by_cases h1 : N ≤ 7
  · rw [Nat.ble_eq_true_of_le h1, cond_true]
    refine ⟨by norm_num, ?_⟩
    have hsub : T.filter (fun q => q < M61) ⊆ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) :=
      fun q hq => (hsmall_mem q hq).2
    have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
    have hmax : max N M61 = M61 := max_eq_right (by omega)
    rw [hmax] at hbig; rw [← hsplit]
    exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
  · rw [ble_false.mpr (not_le.mp h1), cond_false]
    by_cases h2 : N ≤ 31
    · rw [Nat.ble_eq_true_of_le h2, cond_true]
      refine ⟨by norm_num, ?_⟩
      have hsub : T.filter (fun q => q < M61) ⊆ ({31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
        intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
      have hmax : max N M61 = M61 := max_eq_right (by omega)
      rw [hmax] at hbig; rw [← hsplit]
      exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
    · rw [ble_false.mpr (not_le.mp h2), cond_false]
      by_cases h3 : N ≤ 127
      · rw [Nat.ble_eq_true_of_le h3, cond_true]
        refine ⟨by norm_num, ?_⟩
        have hsub : T.filter (fun q => q < M61) ⊆ ({127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
          intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega))
        have hmax : max N M61 = M61 := max_eq_right (by omega)
        rw [hmax] at hbig; rw [← hsplit]
        exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
      · rw [ble_false.mpr (not_le.mp h3), cond_false]
        by_cases h4 : N ≤ 8191
        · rw [Nat.ble_eq_true_of_le h4, cond_true]
          refine ⟨by norm_num, ?_⟩
          have hsub : T.filter (fun q => q < M61) ⊆ ({8191, 131071, 524287, 2147483647} : Finset ℕ) := by
            intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega))
          have hmax : max N M61 = M61 := max_eq_right (by omega)
          rw [hmax] at hbig; rw [← hsplit]
          exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
        · rw [ble_false.mpr (not_le.mp h4), cond_false]
          by_cases h5 : N ≤ 131071
          · rw [Nat.ble_eq_true_of_le h5, cond_true]
            refine ⟨by norm_num, ?_⟩
            have hsub : T.filter (fun q => q < M61) ⊆ ({131071, 524287, 2147483647} : Finset ℕ) := by
              intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega))
            have hmax : max N M61 = M61 := max_eq_right (by omega)
            rw [hmax] at hbig; rw [← hsplit]
            exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
          · rw [ble_false.mpr (not_le.mp h5), cond_false]
            by_cases h6 : N ≤ 524287
            · rw [Nat.ble_eq_true_of_le h6, cond_true]
              refine ⟨by norm_num, ?_⟩
              have hsub : T.filter (fun q => q < M61) ⊆ ({524287, 2147483647} : Finset ℕ) := by
                intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega))
              have hmax : max N M61 = M61 := max_eq_right (by omega)
              rw [hmax] at hbig; rw [← hsplit]
              exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
            · rw [ble_false.mpr (not_le.mp h6), cond_false]
              by_cases h7 : N ≤ 2147483647
              · rw [Nat.ble_eq_true_of_le h7, cond_true]
                refine ⟨by norm_num, ?_⟩
                have hsub : T.filter (fun q => q < M61) ⊆ ({2147483647} : Finset ℕ) := by
                  intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                  rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega))
                have hmax : max N M61 = M61 := max_eq_right (by omega)
                rw [hmax] at hbig; rw [← hsplit]
                exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
              · rw [ble_false.mpr (not_le.mp h7), cond_false]
                by_cases h8 : N ≤ 2305843009213693951
                · rw [Nat.ble_eq_true_of_le h8, cond_true]
                  refine ⟨by norm_num, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
                    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                  have hmax : max N M61 = M61 := max_eq_right (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  exact hbig.trans (by norm_num [M61])
                · rw [ble_false.mpr (not_le.mp h8), cond_false]
                  refine ⟨by change 0 < N - 3; omega, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; have h1 := (Finset.mem_filter.mp hq).2
                    have h2 := (hT q (Finset.mem_filter.mp hq).1).2.1
                    omega
                  have hmax : max N M61 = N := max_eq_left (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  have he1 : ((Nat.succ N : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
                  have he2 : ((Nat.sub N 3 : ℕ) : ℚ) = (N : ℚ) - 3 := by
                    change (((N - 3 : ℕ) : ℚ)) = (N : ℚ) - 3
                    rw [Nat.cast_sub (by omega)]; norm_num
                  rw [he1, he2]; exact hbig

-- Subset-product least-child lower bounds for R_A and R_B

def PwOk (N d pw : ℕ) : Prop :=
  (∃ a, pw = 2 ^ a) ∧ (d ≤ N → N < pw * d ∧ pw * d ≤ 2 * N) ∧ (N < d → pw = 2)

theorem pwOk_step {N d pw c pc k : ℕ} (hpw : PwOk N d pw) (hc1 : 1 ≤ c)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) :
    PwOk N (c * d) (cond (Nat.ble (Nat.mul c d) N) (stepP N (Nat.mul c d) pc pw) 2) := by
  cases hb : Nat.ble (Nat.mul c d) N
  · rw [cond_false]
    have hgt : N < c * d := ble_false.mp hb
    exact ⟨⟨1, by norm_num⟩, fun hle => absurd hle (not_le.mpr hgt), fun _ => rfl⟩
  · rw [cond_true]
    have hle : c * d ≤ N := Nat.le_of_ble_eq_true hb
    have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_left d hc1) hle
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw.1 h1 h2 hk hk1 hk2 hle
    exact ⟨hpw', fun _ => ⟨h1', h2'⟩, fun hgt => absurd hle (not_le.mpr hgt)⟩

theorem pwOk_one {N PN k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ N) (h2 : N < 2 * PN) :
    PwOk N 1 (Nat.mul 2 PN) := by
  refine ⟨⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring⟩,
    fun _ => ⟨by change N < 2 * PN * 1; omega, by change 2 * PN * 1 ≤ 2 * N; omega⟩,
    fun hgt => by omega⟩

theorem pwOk_to_pow {N d pw q i : ℕ} (hpw : PwOk N d pw) (hi : 1 ≤ i) (hNq : N ≤ q)
    (hq1 : q + 1 = 2 ^ i * d) : ∃ a, pw = 2 ^ a ∧ a ≤ i := by
  by_cases hdN : d ≤ N
  · obtain ⟨a, ha⟩ := hpw.1
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    rw [ha] at h1 h2
    refine ⟨a, ha, ?_⟩
    by_contra hgt
    have hia : i + 1 ≤ a := by omega
    have hpow := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num : 0 < 2) hia)
    have e : 2 ^ (i + 1) * d = 2 * (2 ^ i * d) := by rw [pow_succ]; ring
    rw [e] at hpow
    omega
  · have hp2 : pw = 2 := hpw.2.2 (not_le.mp hdN)
    exact ⟨1, by rw [hp2]; norm_num, hi⟩

theorem advLim_le_best (N : ℕ) (F : List ℕ) (best : ℕ) : ∀ (k t : ℕ), advLim N F best k t ≤ best
  | 0, t => by unfold advLim; rw [minN_eq]; exact min_le_left _ _
  | k + 1, t => by
    unfold advLim; dsimp only
    cases hb : Nat.ble best (Nat.sub t 1)
    · rw [cond_false]
      cases (Nat.blt (Nat.sub t 1) N || (memB (Nat.sub t 1) F || comp (Nat.sub t 1)))
      · rw [cond_false]; exact le_of_lt (ble_false.mp hb)
      · rw [cond_true]; exact advLim_le_best N F best k _
    · rw [cond_true]

theorem advLim_le {N q w : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (best : ℕ) :
    ∀ (k a i : ℕ), q + 1 = 2 ^ i * w → a ≤ i → advLim N F best k (2 ^ a * w) ≤ q
  | 0, a, i, hq1, hai => by
    unfold advLim; rw [minN_eq]
    have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    exact le_trans (min_le_right _ _) (by change 2 ^ a * w - 1 ≤ q; omega)
  | k + 1, a, i, hq1, hai => by
    have hle : 2 ^ a * w ≤ q + 1 := hq1 ▸ Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    unfold advLim; dsimp only
    cases hlim : Nat.ble best (Nat.sub (2 ^ a * w) 1)
    · rw [cond_false]
      cases hskip : (Nat.blt (Nat.sub (2 ^ a * w) 1) N || (memB (Nat.sub (2 ^ a * w) 1) F || comp (Nat.sub (2 ^ a * w) 1)))
      · rw [cond_false]; change 2 ^ a * w - 1 ≤ q; omega
      · rw [cond_true]
        have hne : Nat.sub (2 ^ a * w) 1 ≠ q := by
          intro heq
          have hmF : memB q F = false := by
            cases hmb : memB q F
            · rfl
            · exact absurd ((memB_iff q F).mp hmb) hqF
          rw [heq, blt_false.mpr hNq, hmF, not_comp hq] at hskip
          simp at hskip
        have hlt : a < i := by
          by_contra hge
          have hai' : a = i := by omega
          subst hai'
          exact hne (by change 2 ^ a * w - 1 = q; omega)
        have he : Nat.mul 2 (2 ^ a * w) = 2 ^ (a + 1) * w := by
          change 2 * (2 ^ a * w) = 2 ^ (a + 1) * w; rw [pow_succ]; ring
        rw [he]
        exact advLim_le hq hNq hqF best k (a + 1) i hq1 (by omega)
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (2 ^ a * w) 1 := Nat.le_of_ble_eq_true hlim
      have h2 : Nat.sub (2 ^ a * w) 1 ≤ q := by change 2 ^ a * w - 1 ≤ q; omega
      exact le_trans h1 h2

theorem dfsAsc_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)) (d pw best : ℕ), dfsAsc N F kadv gtAsc d pw best ≤ best
  | [], _, _, best => le_rfl
  | e :: t, d, pw, best => by
    unfold dfsAsc; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      exact le_trans (dfsAsc_le_best N F kadv t d pw _)
        (le_trans (dfsAsc_le_best N F kadv t (Nat.mul e.1 d) _ _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem dfsAsc_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)),
      gtAsc.Pairwise (fun a b => a.1 < b.1) →
      (∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
      ∀ (d pw best i r : ℕ),
        PwOk N d pw → 1 ≤ i → r ≠ 1 →
        (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
        (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
        q + 1 = 2 ^ i * (d * r) →
        dfsAsc N F kadv gtAsc d pw best ≤ q
  | [], _, _, _, _, _, _, r, _, _, hr1, _, hmem, _ => by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    exact absurd (hmem p hp hpr) (by simp)
  | e :: t, hpw_asc, hgt, d, pw, best, i, r, hpw_d, hi, hr1, hsq, hmem, hq1 => by
    obtain ⟨he_lt, ht_asc⟩ := List.pairwise_cons.mp hpw_asc
    have he := hgt e List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x.1 ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have he_le_r : e.1 ≤ r := by
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have hpm := hmem p hp hpr
      rw [List.map_cons, List.mem_cons] at hpm
      have hep : e.1 ≤ p := by
        rcases hpm with rfl | hpt
        · exact le_rfl
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpt
          exact le_of_lt (he_lt u hu)
      exact le_trans hep (Nat.le_of_dvd hr0 hpr)
    have h2nd : 2 * (e.1 * d) ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h1 : e.1 * d ≤ d * r := by rw [mul_comm e.1 d]; exact Nat.mul_le_mul_left d he_le_r
      exact Nat.mul_le_mul h2i h1
    unfold dfsAsc; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      obtain ⟨ke, hke, hke1, hke2⟩ := he.2
      have hpw_nd : PwOk N (e.1 * d) (cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2) :=
        pwOk_step hpw_d he.1 hke hke1 hke2
      set npw := cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2
      set b1 := advLim N F best kadv (Nat.mul npw (Nat.mul e.1 d))
      set b2 := dfsAsc N F kadv t (Nat.mul e.1 d) npw b1
      have hres_le_b2 : dfsAsc N F kadv t d pw b2 ≤ b2 := dfsAsc_le_best N F kadv t d pw b2
      have hb2_le_b1 : b2 ≤ b1 := dfsAsc_le_best N F kadv t (Nat.mul e.1 d) npw b1
      by_cases her : e.1 ∣ r
      · obtain ⟨r', rfl⟩ := her
        rcases eq_or_ne r' 1 with rfl | hr'1
        · rw [mul_one] at hq1
          have hq1' : q + 1 = 2 ^ i * (e.1 * d) := by rw [hq1]; ring
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_nd hi hNq hq1'
          have hb1_le : b1 ≤ q := by
            change advLim N F best kadv (npw * (e.1 * d)) ≤ q
            rw [ha]
            exact advLim_le hq hNq hqF best kadv a i hq1' hai
          exact le_trans hres_le_b2 (le_trans hb2_le_b1 hb1_le)
        · have hq1' : q + 1 = 2 ^ i * ((e.1 * d) * r') := by rw [hq1]; ring
          have hsq' : ∀ p : ℕ, p.Prime → ¬ p * p ∣ r' := fun p hp hpp =>
            hsq p hp (Dvd.dvd.mul_left hpp e.1)
          have hmem' : ∀ p : ℕ, p.Prime → p ∣ r' → p ∈ t.map Prod.fst := fun p hp hpr' => by
            have hpm := hmem p hp (Dvd.dvd.mul_left hpr' e.1)
            rw [List.map_cons, List.mem_cons] at hpm
            rcases hpm with rfl | hpt
            · exact absurd (Nat.mul_dvd_mul_left e.1 hpr') (hsq e.1 hp)
            · exact hpt
          have hb2_le : b2 ≤ q :=
            dfsAsc_le hq hNq hqF kadv t ht_asc ht (e.1 * d) npw b1 i r' hpw_nd hi hr'1 hsq' hmem' hq1'
          exact le_trans hres_le_b2 hb2_le
      · have hmem' : ∀ p : ℕ, p.Prime → p ∣ r → p ∈ t.map Prod.fst := fun p hp hpr => by
          have hpm := hmem p hp hpr
          rw [List.map_cons, List.mem_cons] at hpm
          rcases hpm with rfl | hpt
          · exact absurd hpr her
          · exact hpt
        exact dfsAsc_le hq hNq hqF kadv t ht_asc ht d pw b2 i r hpw_d hi hr1 hsq hmem' hq1
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * (e.1 * d) - 1 at h1
      omega

theorem minChildJ_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) :
    ∀ (rem w pw best : ℕ), minChildJ N F kadv gtAsc rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minChildJ; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
        (le_trans (dfsAsc_le_best N F kadv gtAsc w pw _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem minChildJ_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (kadv : ℕ) (gtAsc : List (ℕ × ℕ))
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt : ∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (rem w pw best j i r : ℕ),
      PwOk N w pw → 1 ≤ i → j < rem →
      (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
      (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
      q + 1 = 2 ^ i * (3 ^ j * w * r) →
      minChildJ N F kadv gtAsc rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, r, hpw_w, hi, hj, hsq, hmem, hq1 => by
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have h2w : 2 * w ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
      have h1 : w ≤ 3 ^ j * w * r :=
        le_trans (Nat.le_mul_of_pos_left w h3j) (Nat.le_mul_of_pos_right _ hr0)
      exact Nat.mul_le_mul h2i h1
    unfold minChildJ; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      set b0 := advLim N F best kadv (Nat.mul pw w)
      set b1 := dfsAsc N F kadv gtAsc w pw b0
      have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
        pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      rcases j with _ | j
      · rw [pow_zero, one_mul] at hq1
        rcases eq_or_ne r 1 with rfl | hr1
        · rw [mul_one] at hq1
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
          have hb0_le : b0 ≤ q := by
            change advLim N F best kadv (pw * w) ≤ q
            rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
            (le_trans (dfsAsc_le_best N F kadv gtAsc w pw b0) hb0_le)
        · have hb1_le : b1 ≤ q :=
            dfsAsc_le hq hNq hqF kadv gtAsc h_asc hgt w pw b0 i r hpw_w hi hr1 hsq hmem hq1
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _) hb1_le
      · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w) * r) := by rw [hq1, pow_succ]; ring
        exact minChildJ_le hq hNq hqF kadv gtAsc h_asc hgt rem (3 * w) _ b1 j i r hpw3 hi (by omega) hsq hmem hq1'
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 w) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * w - 1 at h1
      omega

theorem minChildRoot_ge_N (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) :
    N ≤ minChildRoot N PN led kadv F e gtAsc := by
  unfold minChildRoot; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minChildRoot_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi N PN k : ℕ} (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    {e : ℕ × ℕ} (heOQ : e ∈ OQ) {gtAsc : List (ℕ × ℕ)}
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt_sub : ∀ u ∈ gtAsc, u ∈ OQ)
    (hgt_all : ∀ u ∈ OQ, e.1 < u.1 → u ∈ gtAsc)
    {q : ℕ} (hq : q ∈ P) (hqX : q ∉ X) (hNq : N ≤ q)
    (hcq : e.1 ∣ q + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ q + 1 → e.1 ≤ c')
    (kadv : ℕ) :
    minChildRoot N PN (ledgerLeftA S) kadv F e gtAsc ≤ q := by
  have hcP : e.1 ∈ P := b.xP e.1 (b.oq e heOQ).1
  have hc : e.1.Prime := (C.hP e.1 hcP).1
  have hc2 : e.1 ≠ 2 := (C.hP e.1 hcP).2
  have hc3 : e.1 ≠ 3 := fun h => C.hz (h ▸ hcP)
  have hqp := (C.hP q hq).1
  have hq2 := (C.hP q hq).2
  have hqF : q ∉ F := fun hm => hqX (b.fX q hm)
  have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hi1 : 1 ≤ i := by
    by_contra hi; have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
  have hcd : e.1 ∣ d := by
    have hcop2 : Nat.Coprime e.1 (2 ^ i) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).pow_right i
    have hcop3 : Nat.Coprime e.1 (3 ^ j) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h)).pow_right j
    have hcu : e.1 ∣ u := hcop2.dvd_of_dvd_mul_left (hiu ▸ hcq)
    exact hcop3.dvd_of_dvd_mul_left (hjd ▸ hcu)
  obtain ⟨r, rfl⟩ := hcd
  have hq1 : q + 1 = 2 ^ i * (3 ^ j * e.1 * r) := by rw [hiu, hjd]; ring
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [mul_zero, mul_zero] at hq1; omega
    · exact h0
  have hjle : j ≤ ledgerLeftA S := by
    refine ledger_spec fun h8 => ?_
    have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i * (e.1 * r), by rw [hq1]; ring⟩
    have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr hq)
      (fun p hp => (Finset.mem_singleton.mp hp) ▸ hqX)
    rw [Finset.prod_singleton, ← b.hS] at h4
    exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
  unfold minChildRoot; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  by_cases hbig : ∃ p' : ℕ, p'.Prime ∧ p' ∣ r ∧ N ≤ p'
  · obtain ⟨p', _, hp'r, hNp'⟩ := hbig
    have hp'le : N ≤ r := le_trans hNp' (Nat.le_of_dvd hr0 hp'r)
    have h2i : 2 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1; simpa using this
    have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have hprod : 2 * e.1 * N ≤ q + 1 := by
      rw [hq1]
      have h1 : e.1 * N ≤ 3 ^ j * e.1 * r :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left e.1 h3j) hp'le
      calc 2 * e.1 * N = 2 * (e.1 * N) := by ring
        _ ≤ 2 ^ i * (3 ^ j * e.1 * r) := Nat.mul_le_mul h2i h1
    exact le_trans (minChildJ_le_best N F kadv gtAsc _ _ _ _)
      (by change 2 * e.1 * N - 1 ≤ q; omega)
  · push Not at hbig
    obtain ⟨ke, hke, hke1, hke2⟩ := (b.oq e heOQ).2
    have hpw0 : PwOk N e.1 (cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2) := by
      have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) hc.one_le hke hke1 hke2
      change PwOk N (e.1 * 1) (cond (Nat.ble (e.1 * 1) N) (stepP N (e.1 * 1) e.2 (Nat.mul 2 PN)) 2) at hstep
      simpa only [mul_one] using hstep
    have hgt_ok : ∀ u ∈ gtAsc, 1 ≤ u.1 ∧ ∃ k', u.2 = 2 ^ k' ∧ u.2 ≤ u.1 ∧ u.1 < 2 * u.2 :=
      fun u hu => ⟨(C.hP u.1 (b.xP u.1 (b.oq u (hgt_sub u hu)).1)).1.one_le, (b.oq u (hgt_sub u hu)).2⟩
    have hsq_r : ∀ p' : ℕ, p'.Prime → ¬ p' * p' ∣ r := fun p' hp' hpp => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |>.mul_left _ |> fun h => h2 ▸ h)
      have hp'3 : p' ≠ 3 := fun h3 => hd (by exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |> fun h => h3 ▸ h)
      have hppq : p' * p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / (p' * p')), by
        rw [hq1]; have := Nat.mul_div_cancel' hpp
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * p' * (r / (p' * p')))) := by rw [this]
          _ = p' * p' * (2 ^ i * 3 ^ j * e.1 * (r / (p' * p'))) := by ring⟩
      exact C.s6 p' hp' hp'2 hp'3 q hq hppq
    have hmem_r : ∀ p' : ℕ, p'.Prime → p' ∣ r → p' ∈ gtAsc.map Prod.fst := fun p' hp' hp'r => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hp'r).mul_left _ |>.mul_left _)
      have hp'3 : p' ≠ 3 := fun h3 => hd ((h3 ▸ hp'r).mul_left _)
      have hp'q : p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / p'), by
        rw [hq1]; have := Nat.mul_div_cancel' hp'r
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * (r / p'))) := by rw [this]
          _ = p' * (2 ^ i * 3 ^ j * e.1 * (r / p')) := by ring⟩
      have hp'ne : p' ≠ e.1 := fun heq => by
        apply C.s6 e.1 hc hc2 hc3 q hq
        obtain ⟨r', rr'⟩ := heq ▸ hp'r
        exact ⟨2 ^ i * 3 ^ j * r', by rw [hq1, rr']; ring⟩
      have hcp' : e.1 < p' := lt_of_le_of_ne (hmin p' hp' hp'2 hp'3 hp'q) (Ne.symm hp'ne)
      have hp'P : p' ∈ P := C.s1 p' hp' hp'2 hp'3 q hq hp'q
      have hp'X : p' ∈ X := hcl p' hp'P (hbig p' hp' hp'r)
      have hp'op : p' ∈ opens X := mem_opens_iff.mpr ⟨hp'X,
        isClosed_false.mpr ⟨fun h => C.hc398581 q hq (h ▸ hp'q), fun h => C.hc257 q hq (h ▸ hp'q)⟩,
        fun x hx hpx => hqX ((C.s3 p' hp' hp'2 hp'3 q hq x (b.xP x hx) hp'q hpx) ▸ hx)⟩
      obtain ⟨u, huOQ, hup'⟩ := b.op p' hp'op
      exact List.mem_map.mpr ⟨u, hgt_all u huOQ (hup'.symm ▸ hcp'), hup'⟩
    exact minChildJ_le hqp hNq hqF kadv gtAsc h_asc hgt_ok (Nat.succ (ledgerLeftA S)) e.1 _ _ j i r
      hpw0 hi1 (by omega) hsq_r hmem_r hq1

theorem minP23J_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (rem w pw best : ℕ), minP23J N F kadv rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minP23J; dsimp only
    exact le_trans (minP23J_le_best N F kadv rem _ _ _) (advLim_le_best N F best kadv _)

theorem minP23J_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (rem w pw best j i : ℕ), PwOk N w pw → 1 ≤ i → j < rem →
      q + 1 = 2 ^ i * (3 ^ j * w) →
      minP23J N F kadv rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, hpw_w, hi, hj, hq1 => by
    unfold minP23J; dsimp only
    have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
      pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    rcases j with _ | j
    · rw [pow_zero, one_mul] at hq1
      obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
      have hb1 : advLim N F best kadv (Nat.mul pw w) ≤ q := by
        change advLim N F best kadv (pw * w) ≤ q
        rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
      exact le_trans (minP23J_le_best N F kadv rem _ _ _) hb1
    · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w)) := by rw [hq1, pow_succ]; ring
      exact minP23J_le hq hNq hqF kadv rem (3 * w) _ _ j i hpw3 hi (by omega) hq1'

theorem minP23_ge_N (N PN led kadv : ℕ) (F : List ℕ) : N ≤ minP23 N PN led kadv F := by
  unfold minP23; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minP23_le {N PN k led kadv q i j : ℕ} {F : List ℕ}
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (hi : 1 ≤ i) (hj1 : 1 ≤ j) (hjle : j ≤ led) (hq1 : q + 1 = 2 ^ i * 3 ^ j) :
    minP23 N PN led kadv F ≤ q := by
  unfold minP23; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  have hpw0 : PwOk N 3 (cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2) := by
    have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) (c := 3) (pc := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change PwOk N (3 * 1) (cond (Nat.ble (3 * 1) N) (stepP N (3 * 1) 2 (Nat.mul 2 PN)) 2) at hstep
    simpa only [mul_one] using hstep
  have hq1' : q + 1 = 2 ^ i * (3 ^ (j - 1) * 3) := by
    rw [hq1]
    have : 3 ^ j = 3 ^ (j - 1) * 3 := by
      cases j with
      | zero => omega
      | succ j' => simp [pow_succ]
    rw [this]
  exact minP23J_le hq hNq hqF kadv led 3 _ BIG (j - 1) i hpw0 hi (by omega) hq1'

-- Connecting mulOpens and lowOkMode to rational inequalities

theorem prevAsc_props {OQall prevAsc t : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    (heq : OQall = prevAsc.reverse ++ e :: t) :
    prevAsc.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ u ∈ prevAsc, u ∈ OQall) ∧
    (∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc) := by
  rw [heq] at hdesc
  have h1 := List.pairwise_append.mp hdesc
  have hrev_asc : prevAsc.Pairwise (fun a b => a.1 < b.1) := by
    have hr := List.pairwise_reverse.mpr h1.1
    simpa only [List.reverse_reverse] using hr
  have hsub : ∀ u ∈ prevAsc, u ∈ OQall := fun u hu => by
    rw [heq]; exact List.mem_append_left _ (List.mem_reverse.mpr hu)
  have hall : ∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc := fun u hu heu => by
    rw [heq, List.mem_append] at hu
    rcases hu with hpre | ht
    · exact List.mem_reverse.mp hpre
    · rcases List.mem_cons.mp ht with rfl | ht'
      · omega
      · have hlt := (List.pairwise_cons.mp h1.2.1).1 u ht'
        omega
  exact ⟨hrev_asc, hsub, hall⟩

-- Compute the exact rational product produced by `mulOpens` on `(t, prevAsc)`:
noncomputable def mulOpensProd (N PN led kadv : ℕ) (F : List ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℚ
  | [], _ => 1
  | e :: t, prevAsc =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    ((((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1)) * mulOpensProd N PN led kadv F t (e :: prevAsc)

theorem mulOpensProd_pos (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ t prevAsc, (1 : ℚ) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _ => le_rfl
  | e :: t, prevAsc => by
    unfold mulOpensProd; dsimp only
    have hmc5 : 5 ≤ minChildRoot N PN led kadv F e prevAsc :=
      le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ minChildRoot N PN led kadv F e prevAsc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) + 1) /
        (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact one_le_mul_of_one_le_of_one_le hf1 (mulOpensProd_pos N PN led kadv F hN5 t (e :: prevAsc))

theorem mulOpens_lt_one (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ (t prevAsc : List (ℕ × ℕ)) (num den : ℕ),
      0 < den →
      mulOpens N PN led kadv F t prevAsc num den = true →
      ((num : ℚ) / (den : ℚ)) * mulOpensProd N PN led kadv F t prevAsc *
        (if led = 0 then 1
         else (((minP23 N PN led kadv F : ℕ) : ℚ) + 1) ^ led /
           (((minP23 N PN led kadv F : ℕ) : ℚ) - 1) ^ led) < 1
  | [], prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk
    unfold mulOpensProd
    rw [mul_one]
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    cases hl0 : Nat.beq led 0
    · rw [hl0, cond_false] at hchk; dsimp only at hchk
      have hne0 : led ≠ 0 := beq_false_iff.mp hl0
      rw [if_neg hne0]
      set q0 := minP23 N PN led kadv F
      have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN led kadv F)
      have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
      have hlt_nat : num * (q0 + 1) ^ led < den * (q0 - 1) ^ led := Nat.blt_eq.mp hchk
      have hlt_q : (num : ℚ) * ((q0 : ℚ) + 1) ^ led < (den : ℚ) * ((q0 : ℚ) - 1) ^ led := by
        have h := (Nat.cast_lt (α := ℚ)).mpr hlt_nat
        push_cast at h
        have hsub : ((q0 - 1 : ℕ) : ℚ) = (q0 : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub] at h; exact h
      have hpow_pos : (0 : ℚ) < ((q0 : ℚ) - 1) ^ led := pow_pos (by linarith) _
      rw [div_mul_div_comm, div_lt_one (mul_pos hdenQ hpow_pos)]
      exact hlt_q
    · rw [hl0, cond_true] at hchk
      have heq0 : led = 0 := Nat.eq_of_beq_eq_true hl0
      rw [if_pos heq0, mul_one, div_lt_one hdenQ]
      exact_mod_cast Nat.blt_eq.mp hchk
  | e :: t, prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk; dsimp only at hchk
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hden' : 0 < Nat.mul den (Nat.sub mc 1) := by change 0 < den * (mc - 1); exact Nat.mul_pos hden (by omega)
    have ih := mulOpens_lt_one N PN led kadv F hN5 t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1)) hden' hchk
    unfold mulOpensProd; dsimp only
    have hsub : ((Nat.sub mc 1 : ℕ) : ℚ) = (mc : ℚ) - 1 := by
      change ((mc - 1 : ℕ) : ℚ) = (mc : ℚ) - 1; rw [Nat.cast_sub (by omega)]; norm_num
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hmc1 : (0 : ℚ) < (mc : ℚ) - 1 := by linarith
    have heq : ((Nat.mul num (Nat.succ mc) : ℕ) : ℚ) / ((Nat.mul den (Nat.sub mc 1) : ℕ) : ℚ) =
        ((num : ℚ) / (den : ℚ)) * (((mc : ℚ) + 1) / ((mc : ℚ) - 1)) := by
      change ((num * Nat.succ mc : ℕ) : ℚ) / ((den * Nat.sub mc 1 : ℕ) : ℚ) = _
      push_cast; rw [hsub]; field_simp
    rw [heq] at ih
    linarith

theorem prod_RA_le_mulOpensProd {N PN led kadv : ℕ} {F : List ℕ} {OQall : List (ℕ × ℕ)}
    (hN5 : 5 ≤ N) (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    {g : ℕ → ℕ} :
    ∀ (t prevAsc : List (ℕ × ℕ)) (S : Finset ℕ),
      OQall = prevAsc.reverse ++ t →
      Set.InjOn g (S : Set ℕ) →
      (∀ q ∈ S, 2 ≤ q) →
      (∀ q ∈ S, ∃ e ∈ t, g q = e.1 ∧
        ∀ gt, gt.Pairwise (fun a b => a.1 < b.1) →
          (∀ u ∈ gt, u ∈ OQall) → (∀ u ∈ OQall, e.1 < u.1 → u ∈ gt) →
          minChildRoot N PN led kadv F e gt ≤ q) →
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _, S, _, _, _, hS => by
    have hSe : S = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq; obtain ⟨_, he, _⟩ := hS q hq; exact List.not_mem_nil he
    rw [hSe, Finset.prod_empty]; exact le_rfl
  | e :: t, prevAsc, S, heq, hinj, hq2, hS => by
    classical
    unfold mulOpensProd; dsimp only
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨h_asc, h_sub, h_all⟩ := prevAsc_props hdesc heq
    have heq' : OQall = (e :: prevAsc).reverse ++ t := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]; exact heq
    have hno_dup : ∀ u ∈ t, u.1 ≠ e.1 := fun u hu => by
      rw [heq] at hdesc
      have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hdesc).2.1).1 u hu
      omega
    set Se := S.filter (fun q => g q = e.1)
    set St := S.filter (fun q => ¬ g q = e.1)
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun q => g q = e.1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hSt : ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t (e :: prevAsc) := by
      refine prod_RA_le_mulOpensProd hN5 hdesc t (e :: prevAsc) St heq'
        (fun a ha b hb hab => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
        (fun q hq => hq2 q (Finset.mem_filter.mp hq).1)
        (fun q hq => ?_)
      obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨e', he', hge', hbd⟩ := hS q hqS
      rcases List.mem_cons.mp he' with rfl | het
      · exact absurd hge' hne
      · exact ⟨e', het, hge', hbd⟩
    have hSe : ∏ q ∈ Se, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      by_cases hne : Se.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hsing : Se = {q0} := by
          ext q; rw [Finset.mem_singleton]
          constructor
          · intro hq
            have h1 := (Finset.mem_filter.mp hq).2
            have h2 := (Finset.mem_filter.mp hq0).2
            exact hinj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq0).1 (h1.trans h2.symm)
          · rintro rfl; exact hq0
        rw [hsing, Finset.prod_singleton]
        obtain ⟨hq0S, hge0⟩ := Finset.mem_filter.mp hq0
        obtain ⟨e', he', hge', hbd⟩ := hS q0 hq0S
        rcases List.mem_cons.mp he' with rfl | het
        · exact B_anti (by omega) (hbd prevAsc h_asc h_sub h_all)
        · exact absurd (hge'.symm.trans hge0) (hno_dup e' het)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact hf1
    have hSt0 : (0 : ℚ) ≤ ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (by have := hq2 q (Finset.mem_filter.mp hq).1; omega)
    rw [← hsplit]
    exact mul_le_mul hSe hSt hSt0 (le_trans zero_le_one hf1)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

set_option maxHeartbeats 1200000 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi N PN k mode : ℕ}
    (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hchk : lowOkMode mode F OQ S Pi N PN = true) : False := by
  classical
  unfold lowOkMode at hchk; dsimp only at hchk
  cases hN5b : Nat.blt N 5
  · rw [hN5b, cond_false] at hchk
    have hN5 : 5 ≤ N := blt_false.mp hN5b
    set kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
    obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
    have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
    have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
    have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
    have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
      by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
    have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
      fun p hp h1 => by
        obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
        exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
          two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
    have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
      fun q _ hgq h1 => by
        have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
    have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
      (P.filter (fun p => p ∉ X)) rfl
      (fun q hq => (C.hP q (hQP q hq)).1.pos)
      (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
      (fun q hq q' hq' hgq he => by
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
      (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
      (fun q hq hgq => by
        obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact B_step hc.two_le h2)
    generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
    have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
    have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
    have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
    have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
      B_nonneg (C.hP q (hRP q hq)).1.pos
    set RA := R.filter (fun q => g q ≠ 1)
    set R1 := R.filter (fun q => ¬ g q ≠ 1)
    set RB := R1.filter (fun q => 3 ∣ q + 1)
    set RC := R1.filter (fun q => ¬ 3 ∣ q + 1)
    have hinjA : Set.InjOn g (RA : Set ℕ) := fun q hq q' hq' he => by
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hprodA : ∏ q ∈ RA, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] := by
      refine prod_RA_le_mulOpensProd hN5 b.oq_desc OQ [] RA rfl hinjA
        (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      have hqP := hRP q hqR
      obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
      have hcX : g q ∈ X := by
        by_contra hcX; exact hRg q hqR (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
      have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX,
        isClosed_false.mpr ⟨fun e => C.hc398581 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
        fun x hx hcx => hQX q (hRQ q hqR) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op _ hop
      refine ⟨e, he, hec.symm, fun gt hasc hsub hall => ?_⟩
      exact minChildRoot_le C b hcl hPN hPN1 hPN2 he hasc hsub hall hqP (hQX q (hRQ q hqR))
        (hQN q (hRQ q hqR)) (hec.symm ▸ (hg q).1)
        (fun c' hc' hc'2 hc'3 hcd' => hec.symm ▸ (hg q).2.2.2 c' hc' hc'2 (by simpa using hc'3) hcd') kadv
    have hpowC : ∀ q ∈ RC, q.Prime ∧ N ≤ q ∧ ∃ k', q + 1 = 2 ^ k' := fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
      refine ⟨(C.hP q (hRP q hqR)).1, hQN q (hRQ q hqR), two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_⟩
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
    obtain ⟨hmt_pos, hprodC⟩ := mersenneTail_spec hN5 hpowC
    have hcardB : RB.card ≤ ledgerLeftA S := by
      refine ledger_spec fun hd => ?_
      have hsub : ∀ q ∈ RB, q ∈ R := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd b.xP b.nd (T := RB) (fun q hq => hRP q (hsub q hq))
        (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ RB.card ∣ ∏ q ∈ RB, (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [← b.hS] at h1
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 S).trans h1))
    have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
    have hden0 : 0 < Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 :=
      Nat.mul_pos (Nat.mul_pos (by unfold BASE_DEN; norm_num) hPipos) hmt_pos
    have hbase_rat : (BASE_NUM : ℚ) / (BASE_DEN : ℚ) = (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) / 2 := by
      unfold BASE_NUM BASE_DEN; norm_num
    have hlt_mul := mulOpens_lt_one N PN (ledgerLeftA S) kadv F hN5 OQ []
      (Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1)
      (Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2) hden0 hchk
    have hnum_rat : ((Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1 : ℕ) : ℚ) /
        ((Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 : ℕ) : ℚ) =
        ((1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) / 2) * ((S : ℚ) / (Pi : ℚ)) *
          (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
      have hPiQ : (0 : ℚ) < Pi := by exact_mod_cast hPipos
      have hmtQ : (0 : ℚ) < (mersenneTail N).2 := by exact_mod_cast hmt_pos
      have hBDQ : (0 : ℚ) < BASE_DEN := by unfold BASE_DEN; norm_num
      change ((BASE_NUM * S * (mersenneTail N).1 : ℕ) : ℚ) /
        ((BASE_DEN * Pi * (mersenneTail N).2 : ℕ) : ℚ) = _
      rw [← hbase_rat]; push_cast; field_simp
    rw [hnum_rat] at hlt_mul
    have hprodB : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        if ledgerLeftA S = 0 then 1
        else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
          (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S := by
      by_cases hl0 : ledgerLeftA S = 0
      · rw [if_pos hl0]
        have hRB0 : RB = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hRB0, Finset.prod_empty]
      · rw [if_neg hl0]
        set q0 := minP23 N PN (ledgerLeftA S) kadv F
        have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN (ledgerLeftA S) kadv F)
        have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
        have hB_q0_1 : (1 : ℚ) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        have hle_each : ∀ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          intro q hq
          obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
          have hqp := (C.hP q (hRP q hqR)).1
          have hq2 := (C.hP q (hRP q hqR)).2
          have hqF : q ∉ F := fun hm => hQX q (hRQ q hqR) (b.fX q hm)
          have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
          obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
          have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
          obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
          have hd1 : d = 1 := by
            by_contra hdne
            obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd hdne
            have hc2 : c ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _)
            have hc3 : c ≠ 3 := fun h3 => hd (h3 ▸ hcd)
            have hcq : c ∣ q + 1 := ⟨2 ^ i * 3 ^ j * (d / c), by
              rw [hiu, hjd]; have := Nat.mul_div_cancel' hcd
              calc 2 ^ i * (3 ^ j * d) = 2 ^ i * 3 ^ j * (c * (d / c)) := by rw [this]; ring
                _ = c * (2 ^ i * 3 ^ j * (d / c)) := by ring⟩
            have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcq
            rw [Finset.mem_singleton] at this
            exact hc3 this
          rw [hd1, mul_one] at hjd
          have hqpow : q + 1 = 2 ^ i * 3 ^ j := by rw [hiu, hjd]
          have hi1 : 1 ≤ i := by
            by_contra hi; have hi0 : i = 0 := by omega
            rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
          have hj1 : 1 ≤ j := by
            by_contra hj; have hj0 : j = 0 := by omega
            rw [hj0, pow_zero, mul_one] at hqpow
            have h32 : 3 ∣ 2 ^ i := hqpow ▸ hq3
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
              (Nat.prime_three.dvd_of_dvd_pow h32)
            omega
          have hjle : j ≤ ledgerLeftA S := by
            refine ledger_spec fun h8 => ?_
            have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i, by rw [hqpow]; ring⟩
            have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hRP q hqR))
              (fun p hp => (Finset.mem_singleton.mp hp) ▸ (hQX q (hRQ q hqR)))
            rw [Finset.prod_singleton, ← b.hS] at h4
            exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
          exact B_anti (by omega) (minP23_le hPN hPN1 hPN2 hqp (hQN q (hRQ q hqR)) hqF hi1 hj1 hjle hqpow)
        have h1 : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
            (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) ^ RB.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hle_each
        exact h1.trans (by rw [← div_pow]; exact pow_le_pow_right₀ hB_q0_1 hcardB)
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hsplit2 := Finset.prod_filter_mul_prod_filter_not R1 (fun q => 3 ∣ q + 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hA0 : (0 : ℚ) ≤ mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] :=
      le_trans zero_le_one (mulOpensProd_pos N PN (ledgerLeftA S) kadv F hN5 OQ [])
    have hB_prod0 : (0 : ℚ) ≤ ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hC_prod0 : (0 : ℚ) ≤ ∏ q ∈ RC, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) := by
      have hBC : ∏ q ∈ R1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
            (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
        rw [← hsplit2]
        exact mul_le_mul hprodB hprodC hC_prod0 (le_trans hB_prod0 hprodB)
      have h1 : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
            ((if ledgerLeftA S = 0 then 1
              else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
                (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
              (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ))) := by
        rw [← hsplit1]
        exact mul_le_mul hprodA hBC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) hA0
      linarith
    have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
      ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
    have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
    rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
    have hbal := balance_q C
    rw [← hsplitP] at hbal
    have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
    have hSq : (0 : ℚ) ≤ (S : ℚ) / (Pi : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hQle := hpath.trans hRbound
    have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (S : ℚ) / (Pi : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (S : ℚ) / (Pi : ℚ) * ((((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S)) :=
      mul_le_mul_of_nonneg_left hQle hSq
    have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
    linarith
  · rw [hN5b, cond_true] at hchk; exact absurd hchk (by simp)

-- Section 7. Search soundness.

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {N : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64) :
    Win P X N (pow2Le N) (2 * N - 1) F OQ S Pi (genZ N F OQ S 14 1 (2 * pow2Le N) []) := by
  have hgp := genZ_props N F OQ S 14 1 (2 * pow2Le N) [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil)
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  refine ⟨i.base, i.hN, by omega, pow2Le_pow2 N, fun v hv => ?_, i.oq_lt,
    fun p hp hpW => ?_, i.fge, fun v hv hvX => ?_,
    fun v hv => ⟨(hgp.2 v hv).1, (hgp.2 v hv).2.1⟩, hgp.1⟩
  · have hvb := hgp.2 v hv
    exact ⟨le_trans hple hvb.1, by omega⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i hNlt hp hpN hpW hpX)
  · have hd := (hgp.2 v hv).2.2
    have hvF : v ∈ F := i.fge v hvX (hgp.2 v hv).1
    unfold dead at hd
    rw [(memB_iff v F).mpr hvF, Bool.true_or, Bool.or_true] at hd
    exact absurd hd (by simp)

theorem win_cl_head {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ} (w : Win P X N PN W F OQ S Pi (y :: r)) :
    ∀ p ∈ P, p < y → p ∈ X := by
  intro p hp hpy
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  rcases w.cov p hp (lt_trans hpy hyW) with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := (List.pairwise_cons.mp w.lsort).1 p hr
      omega

theorem pny_spec {PN y k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ y) (h2 : y < 4 * PN) :
    ∃ k', cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN = 2 ^ k' ∧
      cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN ≤ y ∧
      y < 2 * cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN := by
  cases hb : Nat.ble (Nat.mul 2 PN) y
  · rw [cond_false]
    exact ⟨k, hPN, h1, ble_false.mp hb⟩
  · rw [cond_true]
    exact ⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring,
      Nat.le_of_ble_eq_true hb, by change y < 2 * (2 * PN); omega⟩

theorem inv_incl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∈ P) :
    Inv P (y :: X) (y + 1) (keepGe (y + 1) F) (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi) := by
  have b := w.base
  have hyX : y ∉ X := w.lnotX y List.mem_cons_self
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hcl_y := win_cl_head w
  obtain ⟨kPN, hkPN⟩ := w.hPN
  have hyPN := w.hPN_l y List.mem_cons_self
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hyP) (b.xP x)
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  have hPi' : y * Pi = (y :: X).prod := by rw [List.prod_cons, b.hPi]
  have hdesc_k : (keepO (y + 1) OQ).Pairwise (fun a c => c.1 < a.1) :=
    b.oq_desc.sublist (keepO_sublist (y + 1) OQ)
  refine ⟨⟨hXP', hnd', hS', hPi', fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x ((mem_keepGe _ F x).mp hx).1)⟩,
    by omega, fun e he => ?_, fun p hp hpy => ?_, fun x hx hxy => ?_⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        dsimp only
        exact pny_spec hkPN hyPN.1 hyPN.2
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · unfold consO
    cases isClosed y
    · rw [cond_false]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, hdesc_k⟩
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact lt_of_lt_of_le (w.oq_lt e h1) hyN
    · rw [cond_true]; exact hdesc_k
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    unfold consO
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; omega
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        have := w.oq_lt e h1; omega
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      have := w.oq_lt e h1; omega
  · by_cases hpy' : p = y
    · exact hpy' ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl_y p hp (by omega))
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩

theorem win_excl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∉ P) :
    Win P X (y + 1) PN W (keepGe (y + 1) F) OQ S Pi r := by
  have b := w.base
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  obtain ⟨hylt, hrsort⟩ := List.pairwise_cons.mp w.lsort
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    by omega, by omega, w.hPN, fun v hv => w.hPN_l v (List.mem_cons_of_mem _ hv),
    fun e he => by have := w.oq_lt e he; omega,
    fun p hp hpW => ?_,
    fun x hx hxy => (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩,
    fun v hv => w.lnotX v (List.mem_cons_of_mem _ hv),
    fun v hv => ⟨by have := hylt v hv; omega, (w.lb v (List.mem_cons_of_mem _ hv)).2⟩, hrsort⟩
  rcases w.cov p hp hpW with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | hr
    · exact absurd hp hyP
    · exact Or.inr hr

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False) :
    ∀ (f N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (ol : Option (List ℕ)) (h : ℕ) (X : List ℕ),
      (match ol with | none => Inv P X N F OQ S Pi | some l => Win P X N PN W F OQ S Pi l) →
      (search holes f N PN W F OQ S Pi ol h).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, hs => by simp [search] at hs
  | f + 1, N, PN, W, F, OQ, S, Pi, none, h, X, hi, hs => by
    unfold search at hs; dsimp only at hs
    cases hup : upOkA Pi S
    · rw [hup, cond_false] at hs
      have hi1 := jump_inv C hi hup
      set N1 := maxN N (jumpFloor S Pi)
      set F1 := keepGe N1 F
      cases hhole : isHole holes Pi N1 S F1 OQ
      · rw [hhole, cond_false] at hs
        cases hltb : Nat.blt N1 18446744073709551616
        · rw [hltb, cond_false] at hs; simp at hs
        · rw [hltb, cond_true] at hs
          have hlt : N1 < 2 ^ 64 := lt_of_lt_of_eq (Nat.blt_eq.mp hltb) (by norm_num)
          cases hbit : Nat.beq (Nat.mod h 2) 1
          · rw [hbit, cond_false] at hs
            exact sound C holes hh f N1 (pow2Le N1) (2 * N1 - 1) F1 OQ S Pi (some _) (Nat.div h 2) X (win_of_inv C hi1 hlt) hs
          · rw [hbit, cond_true] at hs
            cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 (pow2Le N1)
            · rw [hlow, cond_false] at hs; simp at hs
            · obtain ⟨kp, hkp⟩ := pow2Le_pow2 N1
              exact low_kill C hi1.base hi1.cl hkp (pow2Le_le hi1.hN)
                (pow2Le_lt (lt_trans hlt (by norm_num : 2 ^ 64 < 2 ^ 128))) hlow
      · exact hh _ _ _ _ _ (isHole_mem holes _ _ _ _ _ hhole) X hi1
    · exact up_kill C hi.base hup
  | f + 1, N, PN, W, F, OQ, S, Pi, some [], h, X, hw, hs => by
    unfold search at hs
    have hi : Inv P X W (keepGe W F) OQ S Pi :=
      ⟨⟨hw.base.xP, hw.base.nd, hw.base.hS, hw.base.hPi, hw.base.oq, hw.base.oq_desc, hw.base.op,
        fun x hx => hw.base.fX x ((mem_keepGe W F x).mp hx).1⟩,
       le_trans hw.hN hw.hNW, fun e he => lt_of_lt_of_le (hw.oq_lt e he) hw.hNW,
       fun p hp hpW => (hw.cov p hp hpW).resolve_right List.not_mem_nil,
       fun x hx hxW => (mem_keepGe W F x).mpr ⟨hw.fge x hx (le_trans hw.hNW hxW), hxW⟩⟩
    exact sound C holes hh f W 1 W (keepGe W F) OQ S Pi none h X hi hs
  | f + 1, N, PN, W, F, OQ, S, Pi, some (y :: r), h, X, hw, hs => by
    unfold search at hs; dsimp only at hs
    cases hbit : Nat.beq (Nat.mod h 2) 1
    · rw [hbit, cond_false] at hs
      cases hleft : search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
      | none => rw [hleft] at hs; simp at hs
      | some h2 =>
        rw [hleft] at hs
        by_cases hyP : y ∈ P
        · exact sound C holes hh f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
            (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) (y :: X)
            (inv_incl hw hyP) (by rw [hleft]; rfl)
        · exact sound C holes hh f (y + 1) PN W _ _ _ _ (some r) h2 X (win_excl hw hyP) hs
    · rw [hbit, cond_true] at hs
      cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y
          (cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN)
      · rw [hlow, cond_false] at hs; simp at hs
      · obtain ⟨kPN, hkPN⟩ := hw.hPN
        have hyPN := hw.hPN_l y List.mem_cons_self
        obtain ⟨k', hk', hk1, hk2⟩ := pny_spec hkPN hyPN.1 hyPN.2
        exact low_kill C hw.base (win_cl_head hw) hk' hk1 hk2 hlow

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False)
    (f N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi h : ℕ)
    (hs : (search holes f N 1 N F OQ S Pi none h).isSome = true) :
    ∀ X, Inv P X N F OQ S Pi → False :=
  fun X i => sound C holes hh f N 1 N F OQ S Pi none h X i hs

theorem inv_root_jf {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {OQ : List (ℕ × ℕ)} {N : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    (hoq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2)
    (hdesc : OQ.Pairwise (fun a b => b.1 < a.1))
    (hop : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c)
    (hN1 : 1 ≤ N) (hNjf : N ≤ jumpFloor (succProd X) X.prod)
    (hoqlt : ∀ e ∈ OQ, e.1 < N)
    (hup : upOkA X.prod (succProd X) = false) :
    Inv P X N (keepGe N X) OQ (succProd X) X.prod := by
  have hlt : 1594324 * succProd X < 3188646 * X.prod := by
    unfold upOkA at hup
    exact ble_false.mp hup
  refine ⟨⟨hXP, hn, rfl, rfl, hoq, hdesc, hop, fun x hx => ((mem_keepGe N X x).mp hx).1⟩,
    hN1, hoqlt, fun p hp hpN => ?_, fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  by_contra hpX
  have hpJ : p < jumpFloor (succProd X) X.prod := lt_of_lt_of_le hpN hNjf
  unfold jumpFloor at hpJ
  have hple : p ≤ 1594324 * succProd X / (3188646 * X.prod - 1594324 * succProd X) := by
    change p < 1594324 * succProd X / (3188646 * X.prod - 1594324 * succProd X) + 1 at hpJ; omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 3188646 * X.prod - 1594324 * succProd X)).mp hple
  have hup' : upOkA (p :: X).prod (succProd (p :: X)) = true := by
    rw [List.prod_cons, succProd_cons]
    unfold upOkA
    apply Nat.ble_eq_true_of_le
    change 3188646 * (p * X.prod) ≤ 1594324 * ((p + 1) * succProd X)
    have h1 : 3188646 * (p * X.prod) = p * (3188646 * X.prod - 1594324 * succProd X) + p * (1594324 * succProd X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]; ring
    have h2 : 1594324 * ((p + 1) * succProd X) = 1594324 * succProd X + p * (1594324 * succProd X) := by ring
    omega
  exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (hXP x))
    (List.nodup_cons.mpr ⟨hpX, hn⟩) hup'

-- Section 8. The search chunks (each `c` theorem is one kernel evaluation).

def xRoot : List ℕ := [383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def qRoot : List (ℕ × ℕ) := [(383, 256), (127, 64), (71, 64), (23, 16)]
def x0 : List ℕ := [6121, 3061, 1531, 761, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q0 : List (ℕ × ℕ) := [(6121, 4096), (761, 512), (71, 64), (23, 16)]
def h0 : ℕ := 0x9098b06c1d1a5668565807c0d15d0dd000001640c681255806c68dd0055741c01221120930c92208261248187488350db20a5700d0494f824883224c8a0a566d78374006e865874f86c56c53afdd280a05ae817800334000b34026816682f7401960f7d01400484458124318244454c888990c8805549b1302936661c16233a53415d0557402d7596000dd03a5b40faf0a019617aba0000a06cd2db4000324c29fba1d006cd82ca2bac1a01b1930b554ea954d9002f73a2d5a74f8574003be2b740dd00754005a0b560e85bc2a86ca63a3a28e2a81d1f0ea8281c15ba3a5ebdd00017819600124124406a66903025c885514a89153220324153261b5a19606d5d01eba0aae8006eba0024ea8658a74e874db03aae80179d5b4f80000244daa83aaabd5d0ae8e978007468a074f800df0e9ba000a474c3a0d14d15d07323250da96b0e85e02de1f82f01d3e2de00d1ba03a00b68740a0b5d5f7f002ba516da0016d3401f28029260598b362ba00659a005341a1920e86cd464d4aa0a056ad80d2d01b360d9315b02ba1d00644c48122213556036a1a2d356d74007ae8700140d898cc8154ea8e829a16de3aa0075d5003a3a14e01c599549b30ee374016d74007c0af8a3a00d907c07c01211322d122b0d8a81448c58cb073a02b352c57703a052362b33a57400d68eade00b598280e8ea82f2f0d9416b34038564330b089848904260b141a1d0928d90a56680003a5acb00ae8742f32ac5a7540ea83741d4d9002a801b00dd60f4b685a2f001d3a3b4381c16a94991c5e168e9f0364602a83bae80ae0b46b5db0142ba7401d2d7405a740a0b6a8a2d5aeae87402d55a743e01d5e1d562805b54286dfba00a2d57af8168168e8ae85b68280ad8028ee8bc5b45a05a55ae85b45017b81602ad50193a9aab6142a9928000e874acab40056eba0032cd002c681aa3a2f0077f5d15d0b5699a000001d6e8d001c193aaf80b2ba002c6dd00db03a3a01682ba1d154d01f2f6281ed1915415954e803e2f15c2d53a0c990e7500e9d3a073aa1d1f1b20516d02d02d00c96049d700a6a85f403ae800
def x1 : List ℕ := [1531, 761, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q1 : List (ℕ × ℕ) := [(1531, 1024), (761, 512), (71, 64), (23, 16)]
def h1 : ℕ := 0x19132643160766cb5456b468034b5d000321660d6680191198eaa8683a03a3471d1b20db00f9edb4001a57c00ae83e6e85ae8b6f02dae8000e01342db40356805ee800068d0f81b3230242326441981ed75eda00001f7b6fbc1c001ba00eade070a4c64c886516db400bc291366aa14dd02d529b528d94d95c3dae703a5e5ae82f5ae0003a2d5740b5dc014e94169a0563745b78002ce5ae82d74005741d2ba741d003a574e80001c0b199b2b0e8743e07680e874aaa001b1a3bc00fbbab402db5d0015f02f754001a00747434741be0e01a5740aeaba29a17dac0000b400d9606e8f5d002baa1d5e7c6e968002d3742dae803be00b740b7ad74002be3a03a001e9741ba7a0029741daa02deaf8bc0280fbaae801dd2de5a2d7015d14b0196056c2d5a03ae03a5b40e83a17de02d7cf80003a7a0f96d5005eacb4e2d3a2d0f687003dafe8016d0ae82db416da003ab68057457417d0b6805abcb4505a51683fa3a82d3a2de2d002d2b02b7405f5405b58003abe5a01d36c16d01d1d38a6803651d2f75c05b6da000074be82d1696b80b59d5016bd5a05742abe5ab401680f568e8bc0ae85e0002ba15d0b5d0e80ead07401417abe5000ad9a02ba3dbc0a2da015400
def x2 : List ℕ := [1531, 761, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q2 : List (ℕ × ℕ) := [(1531, 1024), (761, 512), (71, 64), (23, 16)]
def h2 : ℕ := 0x64586e644d412224309ad0d9c07474ae9d680340092859024819906acc874e8b4680366ee87c3e01ba0acac905741ebe0075d0a006ba002adae0068e99a1d505bc5ea00e80340489488875980d16f80075be00f8e9d5b403a5740af83e50e9c007474a3d516a8019322214c89b355064cddd1578bc03743bdc014ba0dba000a3342be0ab5f016de02b606cb56803665a7417ba9a03aad80f5ba00179d002f2b560f5d00b5f8b4e874bc380e9c701d53ad002da15f0b6b02d756d0f785aea00001d2ba03a3a5a074b40574005af80e9be01d00eeadbc00b68bd40f6d05b78387a5e005755d1ba07474ee0000e97b6a5341f0fb8001f3d340002d740ae8503a76e805e5a00f874019a0ba075d006c65675428b4eb83e1d0b680bc000accc74ae32c016de574745abc740000b4d074a00b40195e0cb0b534000d3740049044db0cc1b29640e8741545906ec983274d414d34003a5d0050566c960282581bae06d58e8d0e1d1d5bc00009a0363e64c812224c14999290c1b20cd49598a00755d16f16d00029360b782da4501c5742f5000b469a03b7bae8001d28035402581a5ae80f5f02dae80715d0a005d0a29a141cd1da0ae87b6f005028743740e80e978e8f833431dbb40005a0052665b681d3ab5d000cd05e7c75ed00179ba1d7bc000cd07cb477c7500ae8abc5e1f98ea8d87403f2de16828742ba073a3e50159f8eaaad87050dd03406e83a5b4003d700
def x3 : List ℕ := [131071, 12241, 8191, 6121, 3061, 1531, 827, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q3 : List (ℕ × ℕ) := [(131071, 65536), (12241, 8192), (8191, 4096), (827, 512), (127, 64), (71, 64)]
def h3 : ℕ := 0x1693a075d00dd012406cd685a2c3a7405e745a2f5740dd0cd002ba2da401f3e0ae8af805e3e56c036761495699d474dd0000ae85742d05005743afc0b4f874b781d2baa005a3a5a0ae82d51d2de000aeafb5d0000ee8000756f05745e747402f3a5a056e80002cbc7b5d00cb15d5b68001d5743aa01a5a2fb5d5b4029a00016ad00032a7555f01dd7e00daaba03a414ad618068e9d00af83a5aa00dad0d94c990653a5a0056aac18e8f81c07bce9780b5695dd38003bab416d3e056d80b3340000ebae802baaf803a01ebbf2b600acb4c3ad501b33b618ae80b4a743a0b554d95945ae8756de02da3800365a5ae803a00b6d74057545a00074ab4e8e8e97801ed1f80e9405a2b674a0e94c9d50bc03afc0f85a42956a056b542f2da07402d3a05e05016a95d2ba0002ba05aa5a016f0158e9543340a4c999875a5805ac2aba0aead464665516ba3a7ae80029a0bc01594c9c5ad814f81d477400b6be0dd16be01d1f7b6800d1da0ae85b470e80016bdb6800f8f850050b5ba0f8ead0001b16f0057402d1d3a03a0ae83aae81c003a15d0f40069d3a7402d5741d00e9681d2d0e96db40178002d01d3a2d17aba140b46e80aeafae8002d00ae856680074cd0ea80ead015954a93307457c0ae802d074a0ad5a942d0169dba01d2f01b52f002f0eafa03b740ae816de01797b8a3aadb4003a74bc0bd7bd52ba0b5c00eabaab5074c52ba1ba03a6e803405b680a381d2d5a740700ae96801d37406681d02baa595d5a0003db45705ab4b780015f0b5d2ba000f80
def x4 : List ℕ := [6121, 3061, 1531, 1103, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q4 : List (ℕ × ℕ) := [(6121, 4096), (1103, 1024), (127, 64), (71, 64)]
def h4 : ℕ := 0xa4d90c88b53033403745ace29556a0d98d1594e8036aaae8064c986326cc517857402c66c5d141974037402b295bb06cac575a74e80f8ae8016f3ba74ae800e94002f00074ca5574024f40a46d58a28ba03740aeaba002b332551598c887c28aa754eee816baa00b5c02d0563a1f15d01d52b616da002ba02f74005a7c0566646a2c0ad83d66800f4eaba07b68000eaba20741d56d405f45341b240ad80e968002b2d3a0acab41ba2dee0b780b45a00565a74169d17a8f83bc2ba5000b4e805ec56cc0ea8bc2d2a9a9599d2f20e1690a2d74053bc05655566b54c1d0e87ae8016d3a5a0005a3b781c287ce03aa555e376acc2b356550064cc8cc0b7b838ace6ccaa6ccccee5f405742da2f5a000505a5516fe0bc0acab547402bad5ae2da0b6a8168a1d50074b7803ae8396ba02ba1eba00a1f1d1d57400b5d03da1400b78015be0342db4015d2de01dd16f0e000ac74cd4a1d0d98d95687402da1796802b770dad14b5d0287568b5f01d500aed1681dd50bc00ef0ae87002fae805e3a3a716805342dab4e801d001f8a75856c81a02ad64159d5000c947543ab5d0005a001f52b17945a1681d8d874a2d0ee8ae85ab683de394d02d55002baa73be1d50ea85a005af8ef800b54e872ba1d3e05e7281d02d53802b355a4551598537415e8e6d58a655536b41d145635563553a7403ba3a6e80052d629af0aaaf83e756d000742d6a2b55b42af00756ba02d740e9f0a0052aaccd83ab50aea81d16d1795d15d005ae801d05a3ab6800756d07bcb401d1d3874a28e2d51c3a3a7178e87d6da00f9405e3ab417ba8b687400ae8a5741d5b5d0015ba007c7d6d001d576807b45aae800dd0eeae8000af85b417b87e00faba5742d002d742d0015d05a00d899559cd56b00b5d0051d1d2d7400b4a681d5a1403db4003a16f00b6b001d7c015a9d57001d532aa9d1d142f0ead5c1599ad0aab4756a75457415d072d5617de02fa01d0b43e3a505b407aac5e16aaf05a1d2d05a2b17316b94b42d5385168ef4cc7554c5e179e800f542d7555aea15eaa96d016a81d9d0e8aef83a02abb2bbbaad3aa0e0acaaaae0ae83d7075b416955c55a507262655660b43a16979c002f740ae81f2f282d2fbc16d000705a3a1f3de015d01ed000db016ad1d000edb400000
def x5 : List ℕ := [4603, 1531, 1471, 1151, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q5 : List (ℕ × ℕ) := [(4603, 4096), (1531, 1024), (1471, 1024), (127, 64), (71, 64)]
def h5 : ℕ := 0xa4cd83a158992240cc3a2b3ac301b32b561d305536ac1d20db303a1b62baa07403b41c3b543a575d005d0eb7400003657581d053b471b32561d02d3a653a0b5555b2b02d7405f780b40b680b6d02807dba1c1c0eba0001d5747bed740a0e00ae8b55d740576d0005bfde002e8374b7803dab6d002ba0016daae8b4006f0b6a82d05a03fdf00fdb5d00015d57401d179d2da1efbc0b4b682da00005ae80757877578001d1d5b401fada2dae01dd5e00563aaa50b47ac5e050057c03b7415d5bc02d5e3e02db40ae8005aa5e5a5e0b78bd7a80eaf0741d001d5f6b8015aad360774179d0e9d02ba2f14d1dd005aa680e9ba05aa00003a2ba0d9f1d00070ebdb57801d1f0e800ad9681faaba1787a38f78e74e803f03a5a1d2a8e968a0d51d003665740d95d0000b6ba0001d2e8035f0283ae80eadeb5ede000006c4d5b5a0b5d016d05ae800dd1aaf800acd5ba0fedb4003db69a0003ab56b801d741f1db78076e80b685a7c2be0ed05034a3da280000b555f9d06caacd830a2da16940bdc7b5c3a00746856c0b45bc0daa8ce942afae807a0074eeba02dbc16ba0aed03b4716da7a02de2d3a7bd403d005ee968000bd6f1c5aaaa02faeaba0e7453400e9d78ae800700756d7681da38075f03aaa01da005eeb436b4c15d0064500b6ab741d0005345a7bceafa5a000ae800e94f5d334016d00a029a015f0b5d014d016be00383a3aa56555e016ba003aa357452bbc03a283740ef5b00742802dd00b3401b6de001be5756fe0001d1f7bc0036e8147ea05b7816fb68282da0f680ae803ab5d0b7adb680000b796da169d7da5070017ad7074000e95ba0158919943b539d1d0ac3e5a074534316f028ae8bc0000
def x6 : List ℕ := [4603, 3061, 1531, 1151, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q6 : List (ℕ × ℕ) := [(4603, 4096), (3061, 2048), (127, 64), (71, 64), (23, 16)]
def h6 : ℕ := 0x3b5c5ae8ae800b09190f81ba5340158c99894365a0a44c686741b29baba053a57c002c8811a20b209d301d178a64498244980932609191800eada03aaef0bd5ba0e9d37400000ae8a038e8e8ae8755dbc0005b5f0ae83a5742800e978dd07cadba01ed51407168039d500c9a99b3321d4289199485665552cc5501f01d38ae9a015ba07400bc775417405d02db5d000d95f00e8e81da00ee02d4bc0dda59a0002583ad874e8af8af8007342dbc0f5d002f70007483536c295d50ad5b16d0574005960778eadae969d5b4d00003801d1d2d742da016f0ae85340f55400a0000ba03add00ae95d0ead003d74000015d0eeb74001d3b41c02dfebe000dba056f82dae80755d169d5740000adba01ba3db5d003fb6da002fb6df6d00001d1d2db6d0000003ab4f96805741f17805aee7005f5f00b6d7400755415ba0b4fbd7c0074b680f6db4005a7ae81ef0015f17bf015d15d516a9d2ba2f0382d53a5745e0716815f000bdf0b5d17802ba00003a5743ae17db45a00ae9400001d3a179d5740ef875baae8007001d1d3a03e15d77c0074e97da03800c934016ba1d2f0002ba16da0a5d05755d0074e96fb78003a5e700000db0656a8567d78740169d5ae80b5f002f3a2d5e2f141d55574000dba0add01785ead874ea80755d05a74e82f3a2d1d2ba01dd0002ba2da2b62d2ba16800756f02da2ba1797805a742d178b6805e3aa0002f5745e7474e00755d02f1f1ba0b68016f0002b6169d3816d074e85e3aa00178b780f4e2d2ba1680e8bd6af02f3a003de01d53af7bc07c05e5a01d2d60bc3dae805aa07f4eb40074a75682d62d03fae0a3dee00b4e3a7e2be5eb400af801d53e740fe9ce8365740e8001d3a2d0ea3d2f72ba2da16a8068ea828001d296d1c05bc1d5a756802db40eaf00ae85ae2f5a2d3da383d3df781dd0002d5bc0b78517ada385e017da0b55d0057c29d3801e8000
def x7 : List ℕ := [1471, 1151, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q7 : List (ℕ × ℕ) := [(1471, 1024), (1151, 1024), (383, 256), (127, 64), (71, 64)]
def h7 : ℕ := 0x1b61d0b6d74000db2b2839a5e0b5a02cb01ba06d836c0aeb836b78b6801b3a74169d57c0eaba5a0000b5d1dd574002f1f1f2de01d2db40b78001d3de00006f82e83f5d0074e9787001b2d7415d15d15d0e9edb5ede00000016ba01ba0aeba00aeabe00e96d02ba0016ad740b7802de7cb55d03a5b7805b45a0a000b5d02f5ee002f7b5d005bc1d1d5bc0005a5e2ba000743e3741d2ba0017d6e8003a5a001d7b680dd074bc0056c0ae8756d74002f3a7bc2de00074b6ba1d001d3a8057c0000e8e8754aeb82d5d0f800dd0ae8365f6d00b5d0014007d68dd15d2ba00701938eba06d80740ae8bc3e53aadba0028adba00ae800b6ba5b40070074f8ae9f02f02be000075ac1d1d16d2f0e000eb0c2cae80e741695aba2ba0346e800ae80015d7d4ba05e36b432c1d2baae802ba0eada02ba3db6801d1d07401eba0574385740bc70006c341d3e16de179b5a003a3a5aae85e007b57805b4d00005ac2ba7ae8016ba05742ba1d5fef3850000bcbc2f17adab40007bc15f0b5d0bc0074742de0bc5a7bc2f000001d5add5740000e8bd6f1682ba1542f505b43df405743a17ad14570000dd06ba01df074b780e96d52da00be941c1400075da07683b681ff6ba00057cefad3ab6d000007c38000
def x8 : List ℕ := [3061, 1531, 1523, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q8 : List (ℕ × ℕ) := [(3061, 2048), (1523, 1024), (1471, 1024), (71, 64)]
def h8 : ℕ := 0x3aa24a1b51ba15f001f032c78298e8db0cb3005907581b62baa0091d515aba2ba0ae801b7743a02d558ad83b6802be05000ead3bc501797c00324d805991660168b33aa0326c5aa7568ae80024d86cd79d00d8b30c90e874321d50f6b82ba0000cd0add01d5a6e81d5ae80b5ef05aa0000334366800d995d5e03a755d003a756f0007557958da8af8bc1b60dbf03ae005741f1d38382fb6a8074b6a82f000ae99602daf800e9d3a574b5400064c7541ea95d0ae815b15b02d159d70b5f000bd594ae8343e016a9a005742d74cca3eadb0155d02d0017ad5005ae741d3a1def03aaedbc0005ae805740507003a553a16936602db402be037416d7402d7c2d7c0755d2db42806e8000003674e816de01f8e8c8da81ef01df0e15b185a16969694e82f0ef5d2d2da2dbc00ee8000386dd02d740005742d76ba0002a8a0ae803a57c0745a5b55b6e800b6bab5d740028a07400fadb5d0ebde007002bab40003ad2ba3a0755f03da05bc550005aaac2d55a2a954e9d154341b3a700b5c6dbe02bb78c82ca1663a9d00001df014d0ae874036dd005ba0b68001d0d3b68001bae80b6969d02f015d2f0ae805ab540380501ed71f0ae85a7457400015d2da0007456c3674ee800e9d1bb6da68050e8074002b2ba16ba0005ae0dd002f1d0accae8b6ba0005743a2bae800fd69b0cbc50565a1b32ab360e742f3a145b6800b569c3a503aa1b32f73a16a83b8bc741c5e0565743e1f0d9c16b8a1f3e0e8a2d002dbc017d0e9405657c03e16d5015f0a1b2ba0522355661599d06866553ae6a2ba076d5a0380501fdae5b6802d073a516f02807476f00eaf3a7e001402db5d002daf805747b6da00b4140ebba0b00b55d14ba000a15d0a1b604d0000
def x9 : List ℕ := [24571, 16381, 8191, 6143, 6091, 1531, 1523, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q9 : List (ℕ × ℕ) := [(24571, 16384), (16381, 8192), (6091, 4096), (1531, 1024), (1471, 1024), (71, 64)]
def h9 : ℕ := 0x644986cc8c0ac6b4aa2d29ba1d74076e80374001f5a37c3add0000dba03ae807ede003a3a5af803a36e80b5f01f574b6b801d6d700037c16b60ead0000755d5bc5745aa0005755dbc000bfba00f9e8a1d1d380057c2baae8bcf978005e3d5b55d0701fdb415d0001ebaaa000ae8aeba00b47eba02fae94005bceaba002d5b7800075d03ae8076837457405741be0af83abedaa007015d0bcb5d0ae875eda2d0000bc05b6d0516da0abddd3a03a5b400af8000b4e9fd00574000f8e95d17ad2d574000074756f00ef877057415d0005aeaf7400005a334068fdf02d5700567ae82db4005ae8003a3342de756faf8000bdce802d3a3a01d5bc0006cb785bc01eba0ae8bcdad002ba169d3df4000b407ae80006ded0f8159d57415ba000ede0ae9d002baae80756d002bab6f16d05ebd6d0179edaae02d500005ab783da06cac0499474aee82ba1d15d0502f2d51c2ad3a70f8169d381ba00b4e9c02f0071240ef00f8074b68bde8002de0b4e9d00d374002f5b695d0b401ed1d38e8000a498536a49600699a1d5bc0000acc9d0366f803aaae8ae83a7474bcb4000064d87456b40754ead00ae8ab5680eaba0b456e80755d0003aae82be2ba0e801ed0eab0eaba000f682dac503aa1d51b5a1c75aaca1d074e2da00142f5ac1c7ab4f4e282bda0016d0ae8757d740bce9680003a6e80beba15d0b4074a02dae8074001d5740574bc0b40b5d01d0017bad003da1d29d3db4001fa8bc50e994e8743aa3b366661ce9eba003a3a5b78001d8e8e80f8eabb405b4000644c62c66ea1d0745742da75741d002dab4007aa15995d559c2991991350e8526a5a373a0fe805741e969d03a5e0007474a28a01eaf37437b54502d3a0f8015d07438ace9c1f5743e00bc5a6803a5178ead0a02db400d94e747457406d68374774af8002ba1680b1d07ce9ea805b545aa001da0ca96a96803a741d0036552ba05e16dea28b5d0e829d2ad1780000
def x10 : List ℕ := [3407, 1531, 1523, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q10 : List (ℕ × ℕ) := [(3407, 2048), (1531, 1024), (1523, 1024), (1471, 1024)]
def h10 : ℕ := 0x642d416680a4aa3aa341d074064ac3e068685b439a7eef756dbc00000015d0e9ba2bbc5000b340ae8e940680056dd00e68505745bc0dd06dd01db697aba0000075852d1b0ae94d1df01d5f416f1680016d14b0f857456d8002ba2ba03aae82ba2c740017afb403a36f402db40f8b785ae8007f5ab002d5a7074534e803ba505bc000bd5b302d56e1695d17802b2b1deb1578d056056b43a2d70b4f6f005e74a0d96a802f2daae805aaa0006cf41d2da0e0ad68743a8f85e3a158cb55405e00d99c74a7a0bc2d5b40b42bda0a01b715ea9a0e16ada0e5ae80742d740382d3a2d0b4b580e0acca5ab4074bc074745ae802da02ba0b415d0742ba00763d074002be15f0b785e3e7c1d50007474bc0f68381595a8716d0fdd002da0a4d910c35261b0f456d815def00c9913066cc5a1b60745b401695f00a4424444351d06cb58850ae83d00a4554888ccd58154899968a4643332a993260cdc1782ba07a2d2d2874e0a4c886665552d15aaa95e94714776635aaaa2d0aab54aaaa2a82d5b40f45a28b685742d700e97874074b43a00015d5756de00e95d5e00e9457438000034f6d7c00003a3a3a3742d7df0000aeba016ba05f6d00daba15f05e007a7547401d0b5d014000e8e968fad0b6801ba1d740000b33b8cd02c37c0dd0b5de00adba005742bb5d5ae80001401b16c1ba00d616aba34db002b741400df0aa0dab2d28efaba15d0bc15d0b40001c015d052e743a1d17a83a51a515c56e815da0291a9281400
def x11 : List ℕ := [1048573, 524287, 391711, 131071, 13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q11 : List (ℕ × ℕ) := [(1048573, 524288), (391711, 262144), (131071, 65536), (13627, 8192), (8191, 4096), (6143, 4096), (1471, 1024), (127, 64)]
def h11 : ℕ := 0x2d529f1f0d80e96d6e8fedb4000005745bc0e85a17bb31d0b55785e2d005b7802f3a7c0eaa83a1405a581fbf3be3ba01d5b40ea85a07eaa005a6ac29128ec5598e3aa2d552d74000c95554cb4e74516943a5740bc5743d500f9697b800c99ab51c7554bd5d02f05b401fdee2f75a3e000b781d5b400b6a80b46c5a1d28b56d02ba0ae8b6814d003bae02da05742f179d5b401ef1ef00b4ef82ba02b57b455a0b5559d78fc03d56562ad07ab54b45a5005b5c7abcb781d2d001d3af3b8bc179f8bc00f7a85a16d00574574074f45a381d5b4074eb6d717ada282da005b68b6d016d00005741ef5a0bd680b6dae002baa3d57c5e02fa3d774e3805b42d00ef8ef8036653a7515690a680a0da98d95866743aa1d42f3a16d1c703a5b5405745e2be1c00d99db0c54ea15d15d0e003a51f3955b0d955a82d5ae815f0a015d005b5d1ef14001d2ab62d36a0574005a005e5b6d005ae80e05ee03a3a576801c169556da070755783ab682ba0ae8754005f41d2d5566c3a02f0168dad0aeba0028ee8280e8500db0b474d687e014d1dd03ad00
def x12 : List ℕ := [524287, 391711, 131071, 13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q12 : List (ℕ × ℕ) := [(524287, 262144), (391711, 262144), (131071, 65536), (13627, 8192), (8191, 4096), (6143, 4096), (1471, 1024), (127, 64)]
def h12 : ℕ := 0x5ec1f15d15d1d3ba0003abfd740003a7e3de5aa2dbc57428000ae8f5d00ae81de955b1ddb281d05b43a0e9d8d85e070b4583a0ac558a7541d51d54b42de015d07416d39d0178e9d0b4b7da1405742d00001b340ae805a745539b0a7a56c50bc2d1d0e28acc75541c00755d380b43d3a743800d8d803ba2db407403a561d5ac0ae82ba07ae803de02d5ea2f5325230b4016d140e85b42ab29699b550a074d6a8745a140143a03af41d2ad53a5740ae802ba17d700005742f5aee8016ba00b5e853a57402d5b68000b59a000ea94e8e8e2ba17bd740756d038b6dbc00f8001d55ae0c889587452265661f80ae85bc0e803d3a1598cae8e0e8014999d945ef80566a7a7b6807c0af80056aaa655aaa16968b78068fef1407742d2d28a0f6978e179474e01f2d0178e874e83a76a807cbc0003912a958894523315660e8b5554b40192aaaa99fa8b783a5e01599d515474a7cb407c3e0bdd6a805f4b4fc770179782de02d361d0e874aae870ae8703e0f83e2de2ba03a3a0755d5502d7400f56ad05eb45b457b781c5abd6adb45a00002ba0b685e382f29d07bc2f2f7015d57401405742fb416a80a685f682d500f8e9eda01d7940179cb68f5681c7a5b40b5d00072d572f2f1687401f2d3d7005eb55d0ab6800feb80ae80f8e83efededd0e97ada000001d2d15d3ba55e0001b2ad5064d5983a178e4aae3a56e80add01c6e83a5e756d0003dae0e8003e000add0b6803d5552ba7401696af0b6adbc005a038034b7800
def x13 : List ℕ := [1048447, 524287, 131071, 13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q13 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (13627, 8192), (12241, 8192), (6143, 4096), (1471, 1024), (127, 64)]
def h13 : ℕ := 0x567aaa2d1b0e858b45a02d3aad5a2d0eb82d662b60b42d33a6562832432b7b45e075d000f68ae80015d516aba16dab680005ab685b6ada0003afc2da16978e002b340a683e7ae00bce8ee7a149b530b582b60ae82ba1f15f00158c866ccd9861b3365501b32d5056536a2ab5e1da05f6f002f1d0ae83e5e3e5740074bc1a5740bdc0b5d01df0a1d0bc001c2b5ae1da05ae868bcf6a8000b56942d00b5d03ae802dbc02b6572f0ad86551d0ab45aa5550ea95540005653366ac315ad502b1d505b45b6801d32ad156bda1d5a01f03a56c3a0e94d0740f68f85bc5e0ef8501d38002f2ba05743d7407ce96b80b78a07400b405abce8ae805f783a3a005e74b5d03db4001795a9540e807ee816de016f71594341fde0002da5e1d0070168dd037416aa857aacea87eb4eae8b6ba00000ee96adaae001dd2f074b46e8296aba2f7e03daa07b45168003da7bc3da75a0b4eb4001cd03eae83da1b5a00d9b328b55b0e85a00d994d968bc5e145745e156aa80074ef02fb41ed002b61955b14dad1783db401d2f00eada0af81ed05b43e1b295a9c5074a7366651932ab83a82b005e3a1b5a2de01d5b402d5169695f00ab5416d0ab5402931b218c5bc158c98aa56aa3661de02d7401c5074b5d0a1d01d956ab8be80ab4c85aa15b05741d282d07b40158a01f5a1401696d0b69c0b5d5b680003807ce87c2d2fa5743e0169a01d00b7d74fd0000b6d1e803d5e03bc3bda16da2d5a3a156805742968bd4fce0b54fd400016d6e80e979d5b5d0000015c0
def x14 : List ℕ := [391711, 131071, 13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q14 : List (ℕ × ℕ) := [(391711, 262144), (131071, 65536), (13627, 8192), (8191, 4096), (6143, 4096), (1471, 1024), (127, 64)]
def h14 : ℕ := 0xae8ab4b5682f219203666ca60c96d1400b4ad83768016d0b6aba3a36e3a1680b6d0000179d2d3e7c2be0d2802802fa15d16ba574002bb6800ae95d00bc1d5a178b78bc2d1d2da03d05742da2f05a3da01df07b43a05003a3a5a5740001e9d71599d750e9b2b628006cb45b6d003d6c2d702ad500e95d7bc074ed74000036b45740aec6e83ba5e02e81d2ba2ba02d1d3a74074e0fc001f57415f0b5f0178003a68017ad743e0ee9ce968007a32c5740b68b55807745bc500ae85178c9b306c6ca057401f0b5d0000e9ba2de7b55d028005b685a6cac1ba00075641d0016da3aa685e05bce8b4000a741d02b1d15ab50b54ea9d00da968ae8742d0b4e7400075ba001d53aa0e87c6e82da074bc03d7c074e05aae8b680178eada05bc2ba001d5b402d2f1d3d0280b6d1ef00056a4c2ba0acb4a2f756db400006c6a5ab43aba016ad1d3a0af80f8e978280b46c29a01d2d155d03a3da03abc2d0e8515be2bae01682f0e8bd6af0000644cd99864d5815d07567402b5a1d5d0e81d0e5ec2b95666c305ed4c3a3b537eab4500b683a767015d16a817d0b54056eb4e815d0bdc0e9476566cc38aa29d3650a3b154d8eab4001d7b5403da2d00e9cee8517ad015955ea943aad2a8aacaaaa5e0073651d0e0b55d03a5a0a02f3a57c01d5e1eba000b5d028f4f436675ae800eb54bc0aed03745bd402da28b400da8e871b2aad50adce855a57401696d1ebf3da0eb4f8007403d2fea1d751d3b816db68a000b4e8a5a2d5715b1d69d02da16a82da0fdb50145b401ba16a8028756aba6017bf55742df40500f8d32d00ae83a5a07c0057474ace802d7c003ab42da2b602d2d7a1dc16802d61558ea8bc0b56d00169d3db7800015d0eab78007cb4b78001d1d1d340ae8b5c02dbc1d5ae80002dae8036741d5bc03a3bbde3815d0a015d0ebd7c005bc0e80b4dad01c000
def x15 : List ℕ := [131071, 13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q15 : List (ℕ × ℕ) := [(131071, 65536), (13627, 8192), (12241, 8192), (8191, 4096), (6143, 4096), (1471, 1024), (127, 64)]
def h15 : ℕ := 0xa4eab607415d57400eba016f15d05e17ad56cc36c00b68b56d001d574005aae9d00f54ae8b6d005b6d000b68bfaba000b6de003a5a0d95942f0016aa95d06ef00add00b6de0016d17daf6f00015d5b45ebc002daf6805b7803ae2d1b396f016969d2f0016f15d01eda01c000ead16d75741ed16f140015d5b45eb4001d3de3da2d29d3801696f0af80179c5a3a0b6d0168a2fe1696802da2f00774e16d0a02d2d2da2ba02d2d5740ae805741b1eda0000bdef02de0eaf074a682f77c0000ee8b6da5740007742daef815d0eaba5003db400f5d01c005b56adef80001d2d5ab68b6800000ae85e747cb4b4e95d5a002d740000bce96be05b45e15d0ae8f5d00000e9ef3af5d0005ab6816d16802de0e9795d0002ba3ab5d003a2ba1d5ae8000eade000000be856cc36c03e0b58743ada2db40168e853a556ad41d3ad3aba2de0001dd2f00a6873a5740e9d285a556565050075c1a539d29b1ad285b402d05a743d2d5ae814050574002d1d1d074e16da00e01d3a1d0f4f80ed0ef68575dfb8a0e80005ae2d1d2ba2ba02d1d5740ae805743aba0002f77c074b4755d0000ee8b6de007742d7457c0b5d387c00b474000ae9d5bc000e969d5e0014b1d5ae801d15d0eade003ab680000b46cad86e80b4755d02ba015d0f682ba2f5e500003341a6f800f8e9d5e02f1f57405343bb403bc15d0a38001dd16de5e50077c2d34776807b6ad0e800bc6e80003663e3602ba1d5a0b4e97ba001d2f0f579d5f403b74000074b43a3aae82f7b40005a02ba755d1d0001d1d3ab680015b601961dd0756c5a03651d2fa0bc1d3f001ef05bcbd416f0ae838b54178e8a015d5340178f96d1405743ab40b78000
def x16 : List ℕ := [13627, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q16 : List (ℕ × ℕ) := [(13627, 8192), (12241, 8192), (8191, 4096), (6143, 4096), (1471, 1024), (127, 64)]
def h16 : ℕ := 0x1244124176aca9037403a00caf5506c4d89698b681d00d958aa474c3a2d35a7470eada74003d7c01e9d33a07476c51b3af0e82f5aa5740074aeb4cdb05a7400d8683baf01c0ae97a806d68ae8157ada7416b34057c0eadee80000075eda680002db6802a8ac55aab5438756f016d1681d5516bb405e2f142806e83a5745a74e00574ae800b685ab68017b807b6de005b69d5bc000001ed7437416d0685a745e743b400000b740ebbaae80af832c1d2f2be2f3816db40005742d5745bc2f5ae000000e9a0ead007c74daba000edd0755d15f0bcea800000ead6680ae8757d03aa5a5a386e87000eea8dd0e06ca6e8b6bda0006e8beda0005aa5d003e002f3a29b2d1db31900b68f6d003aa5742d7540575d0006d685745ae8069400e803aa0b56a95d1b380e96d0076cea85740ee85b4507740ae855a06e87001eb2c6e801c0f687436374015f0add015ba00741d57407cb4d00a2fe0a0d2fe0169d0b542ba07a6c77a056505a52802da15d16ad3803a3e70178ead05a5a7a056c1d05a179c00b47cae8003a6e83e3a7a000dd06e80e8362b3283a703a3ab79a76816babc00000b5d0ea87a00bcb56869d0e0077c2da01dd3a15d15d0075402d3a74034e80ef87540768756a803aaa00ead0a6802935531b35386caaaca7402d15aaaf0a4b0140ea44a66ac551b514c8994d6851e95e940b5685741d0ae8145a0b4a58283a82b3551d155a947a6ca070aac4cceab473be1c7403ba15d000dd07c1d06c32650fc0ae85148999d943a3a056aa7ae1680a4743ba9b60b5e036bc074a3faa00eadbc503d07b68145bd40b68a0ae80b4ae80e805aadc2d7565a2d00b5415d0e8b55d01d00f8e9d05e143a281b1b0e86caa5a3d00b54d00a4ccda864cce818ce87f42dbc00366dc2ba05aae80064c85616a8556c3a1d15d0016d501ce99b0c8cc8c0aad8e50e999cea8e80aead02ba0503ad0fab65a016ba00b6b03273615996a8f5c007543874b68e075ed0000075a1ba1c0
def x17 : List ℕ := [16381, 12241, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q17 : List (ℕ × ℕ) := [(16381, 8192), (12241, 8192), (6143, 4096), (3407, 2048), (1471, 1024), (127, 64)]
def h17 : ℕ := 0xc9dce6d58a56b5d1437c016d74696dae8000016bab68000d8cdb30a0f8566ac4acc3a283ae806d95d0015d15787416b0ae81d375d0002cf40b686dd00ae839b3ae0e8bcf6d015d5316ab6140eaa9db2b07717bab2d2a85e002de2da280b4b5782da2da05742d70bc1ede07500f5d02f2d2d2ba02f1f001d2f00a2da2d7a0703de7c2de16ba00eaf001d2d7c2da00b5d0001f1d2da0b5e8bceb4e8005eae87a0159687c5e5e285bc5eee8bdc0168bcf81df00b6d70b555c01eba28b5c2d1c15f05b4503aab541d5e07c2da2aa96ba0ae82ba02d7402d1d3e0bc5a2d60acacaa03aa0bd697aba00017af5bc05ae80bc2d7402de16928366652d52d29c1d0e9d47501ef70016da05a0bd6805e5e7aa017aba501d4b54b4e1dfd1e80f6a80bd68382da1682ba1681b2a94705e3a70b42f0057428ae8f6de003a5b41697de07a00ee8b6adee01d380e802f1f016f0bedb40005740bc0f6d01d79d01795d016aba0e815d0b54b4ae007aecaabc1ea802f3e000755d1d501d574003bc00acd0add05e756d0168eaf05eb781d5b4179e8000001edbce8e95d00002e83af6874ae9ba003d2ba145a001d16ba05742d01d1d07401f2803a2de2f5af8003be1ba017d02f1d53ae000e8f80354eb82d74179f505ae802d55bc016a8a02d0374755d002ba3a3bc2ba0016ba2d1d5a0bd4e8000b5b0f6b8003aa3a3a15d0025835b00ae80ae800
def x18 : List ℕ := [13627, 8191, 6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q18 : List (ℕ × ℕ) := [(13627, 8192), (8191, 4096), (6143, 4096), (6121, 4096), (1471, 1024), (127, 64)]
def h18 : ℕ := 0x32350d294e8168b0ea5d10aeaf1402a9742baae8000b362ce8056c3a7457c57c007468d03aae81d5f685016d15ba01c003ead829ba2ad26cc15d016960aedad057c00ead74000dad15bd05e2b319298ae82b3aad52d145e74aae85aae8b685ef8b68b40001d0003653aa517db5d016f0500b4e71d1d0e8ab5d02d66c8a0e9559598bc005bc5bc01f17dbc00283ae81c16de03e5e7e02f16803db5d0015d0b785ee955680001d95e9af056ab4ef6f382ad003ab6fa001b331b28a766625aaea62baa0aeaa816aaf2d740574a01c2dfddf00005acd075077857400ec746e82a874aae83aae8b5d00e8e968001d00f4b57ad5b4007cb4015be0a5bceaba005742da1682d5bc0ae8b55f07bdf00a001797ad3a7ae800001ef765aa01faba05aa6d4c3a0e978e800be800f7daf400056ae6365a2babae80a28f5d7405bc140ea96f07cb5417802d503a003a343a77406e82b7c0074aae83aae8b68574ed02d50003a03db6805b42d2ba756f05bc5a755da00016f179d5768007bc2dae803ae80e805b681da28ae805b681da28ae81680143ab6f016ba02ba00b78bc5000bc5e00747aeba02de0a1ede5a02f15680b6f01f2f382f168003aaeba003a74e96ba02f7a3da2a8005bef17bdb40005bc1d57416bdb407b682da2800af853a1405bef005756bdb40016f1dc1eba0ae8bd7803803a03745b5b00d1d2d742d02d742d1c0003afb00743ae82ba50380fed6e8280e96de0015b0b40e807474cf6ba0385743a574000fa95ba03747f5d001780e9d5bc02ba3d7416d16a802ba1eda0b417bb815d0bce802da168b5c574abc002bab6de002f5740015d0eaba015d05bc5745af405b45eb5415d16b8574002ba168b78003a5b780eb5d05b45eb5402d7a16a8ae805b42803a5ae80f5d05b45aa00e968741f02f5e0bd6de016ba00bc0000dd16f503b45074ae87405b4d016f003a5516a8006d83a2b6e800b6ba1d3dbc0001ba2d3745a5945f5d0faba00002ba5a5743aae82da2d0001d0000
def x19 : List ℕ := [6143, 6121, 3407, 3061, 1531, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q19 : List (ℕ × ℕ) := [(6143, 4096), (6121, 4096), (3407, 2048), (1471, 1024), (127, 64)]
def h19 : ℕ := 0x296a04a94ab03a0912b50c8c6868741d00acce95c3aa53ae64dab1415d162da2dae05af80000eada3ab56a80cb0001a19a2dae8016db403eae8015f02f3a51780b4b40006940014958e36663a55159740003655160cab506d6a9d0078dba074dd0e9ba1f7c0000cd15ba00e969ba2bab6da00001743d6e81d5a7cee95f283800075d01d5af80e874f6f003a7745ae80f8000057c0000e96d6f8019ae80adba02bef6f0029a1d5f6fa000e96f178ae9400b7de003e75505e00003d2e85f5f0000ed7c01d2daed0016dab5d0005ab5d03dbcb55c0000adda01dae80001ba2babed50077800af85bc28b78000097402585755f001d7406cfbd74003743aae82ba1d3a1f3a0ef0bc2f0000eabe0af86f85a74e80bd68017ada057452f3fbd6b801f000001ba16be03aae875c00aed7400bfb5ae96d00500ae802baa5a5bc3a3a5b4003a00dd143c7781ef3af5d000e9d2da074a0034bc02da1d3a0e95d07bc05eb542d517d6c05e3ab796ada01ea800005a5bc145bc16ba000757d02da01d2a80756ba015d17ad7e007cbef756816a80016d0b5ef015d0ae8716d5b40016ab8bc05ab4b40b785716d000006d85add002d6e8016d6dd0002bb40add6f8016d6cae83a01d5740bdeba02d5b416d16a8015f15d0bc03db4e8016d5ae1f968b685b416d1401d1d28b6800a7400b5f8000d92c03743743ad853439eba0ae8bd6a805b42800bd5d0b5f01f03a57c15d17bdbc017ad516aaf5396d2d517a80005b42f1405af80f81d5ae80f5d057c5bc1d15f0003aae95f00057aa00e9416d05a5005b42be0e82d74eb5d0000ae96f02d3405742816d716baf502d000002d740f4e9d5bc00ead7400056af83e000052cc2a952c50dd00f86cc64aa191191198b6d6e80a00e8a4c86413312969956d1456a2ad0fa8a37402d7c0ab6d01d5b45b545aab4e80002a81c0fbdbc2f2ba2d5a00bc003631b60536a6e351d29d006c5866c1ad1cb486a4d98a1b563ad5ac515d002b61d169d28a02ba3d343a7a280a05745aaa0e8f9d3d0005b40a2d53a01680eadae800e03b5b740500d8715988cb5f055b680eadb6800aa0515d0ae81d2da02ba03eb428755d02a8e02ba000
def x20 : List ℕ := [1523, 1471, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q20 : List (ℕ × ℕ) := [(1523, 1024), (1471, 1024), (383, 256), (71, 64)]
def h20 : ℕ := 0x1212093a05aadba0036cd00355ba07c5d0000326d41b363aa2be0064cb0e81b1d32b1b5056e8124564d056cb000292c06db02fae801d7c0e9d3a2c5743e74f68000000d3a6e87469ba0006d8b5f02fb5d0037c1ba0f8eade3aae80003a5a2d00002b7416bbe0bded74b5d0003fae80bcb79c00015d0bcae80bc001f5aa683e5e0074b5d2be0007c2daf7805b42f2ada7c00bc074b78bd7de01eb740b7d005a00168003aa696874015d2deeb55401e82da000006d434a74068eaf6e974000005740db406e95ba000ae8755bae80001a2be756d001ef0ae8b4e95d0b6f05b40007b45a74074f6db40002d773e2da1dc07e00b4b681b5a2d3e380b47c70e95f82de0e83aaf80b56b8015f0016ada16816a8f6d5eeada0000b6d007b6db4005a0a0ae86e85b6f0002dbc07caf801d1d2de00745a574e16d00575c7c0e077ce83a05a000dd0ae8b780e95d0002d1d2fbc005e3a56e800b7816d005a3a5e05e505ee87003a3a7c0e96ba002d7401787c2d2d0eb85342f0e9d02ba0e97816a82d2da0b68016d0e01f0745856aacd874e0365a3a0000dd01d1a66800014d0e8366f80755d01ba0e1d29d001d5740eaf1680dd05a2d503a5b56da001d6d7be8e00000016a9d1d56e874d0000024c740956ae8012c6e800952c532416165001edd02b740dde0eaba0000058e8b68ed856125006c4741b160c58950b56b0dd0000d999599d93a606e8287f6d71d05b45aa002baa168076665325a29ba0ab5d003ada00036582be03e1b6e8000eab6c81be003636158488cb406ca06c8552d60ad81a281432a4192074e8abcd9b281ba00f55f0658002b2aad7405a6453a165740000b0681742800d006e95d00cb2ba0056dba005501d741d174001a0e9ba00756b0746e8374068e9d5000b69ba0500ae874ac006ca580e80c984891104ca29a280cb03a31a15bb30aca7458e806d43400b401d1e006869680754683e1aab715656c0d9d00563a1b5155d0e852f42f15d15c9a80701f716bd74057403db6d002d00d9a005ae8503d16296aa95d07cae94000d9a05a000244c00
def x21 : List ℕ := [12241, 6121, 6091, 3061, 2207, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q21 : List (ℕ × ℕ) := [(12241, 8192), (6091, 4096), (2207, 2048), (71, 64)]
def h21 : ℕ := 0x1b0d0484aa86cd9d004b24b00025832e81b740f8e95f057c00002d319229b2cb00366b2c0000d52c74ead000048d6864f0065d032dd000961d5745b47aa68ae800035d03343741d2f5aed057428000d0d3baae8001d56e8005a00065d016681960dba01d5a00036e82ba2d5740fabe32ac00b59a00b78000ae83ab5d00af8b5b057419520b6d7c00000af8b78b5d0bce8005bc2d1ede0003e3a5ae8016ba03ad80ad8e7559072e8014007cae817ab5a0ac8240e96ba0032551d295d179d015d15f0381f3a3add003a007cab6d0001d2d15836f41a1400006e95be0016da68002b740a01db68036526816dae80019a0d1d0d3740b5400aeaba0074b43e016be016801d3ba0e9f00006c745a5ae8740dd2d0056697b80091d29a0ae803ab59a002d169d3a5a68006cb4a280280921ceac6d5d01ba1d5741d7005b43a56e81f3a5b5d0aa0005000b29a1a5740000b16168561a1a03ab4d001aaeb801ed1d05a69eba00002b35743e0d015d15d06d856c574075400e0ae83ab681405bc57c0bd78000925805ae9d5a006f87540eb815d5740ae8a0ae8740ea806cd032c3a5ae806e85745bc29a16f03abede00001782da168e836da800001a57c7bc5742de1d000e978ac74007434ae8003aa742809a374029a0002b62c15bef8001f766802b240eba0075d016b7416d03aa00e6683a3aa0a680168001b120123192292c03aa0c1c0
def x22 : List ℕ := [16381, 12241, 8191, 6121, 3061, 2207, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q22 : List (ℕ × ℕ) := [(16381, 8192), (12241, 8192), (2207, 2048), (1523, 1024), (71, 64)]
def h22 : ℕ := 0x16868dd002cdbacd0001f1668001b2414e2c4d14365819a0ae86d68b4eaf001d5743a756de0000064d037c3eaf8ae85743d74068f8747c0bc0016bba05742a8b5d055a00001b740346e82d3abc0e96ba0ebd7c015d5f6940169d6940005bc1680006c6d59d5036e801db6800dd146cd874d8e801d367058e856c3a0f8ead6e80007d5d017a8003b7c07cf8014d0b6de00cd0f5d02f3a70b7800b5f00056a746580eab6c2df5d01d5002800ae978af85742d000ac5741f15d02ba00f4e8a06e8340d16f016b0b4aecb4505eb47ce8a3a0a02d3a5064a3e07e02d55ee155995c0a2f1d38029a3a3a5ae8003ab6ba002d7b78005e0001740be0a58b54d03eb5b00fbba7b5d000007ce96d03a5741d5ae802f00d8e74ae80f80001ae8159600d2ba000743434e86e83e00162db4001d5b40b5432261602cad805e742802ce8363a2d216ba000e9ba02d642837400e90532ac381d5b78077459ba002d615d02ba001ba178b5805e3a143a56e80ae85057402f7c0742b55e55bc003674a055a000a599dd003b2b516955d07c5e0000565195a15f02b32891918743e0a7aaf87c2de2ba2d77c0007c74a681d37405741d003eae80bd43a5005a683a6f801ef3a502d074a0057c2d01d3afc074eab74001695d05ebc3e5aad82ba002d00e9ef05a74b40e02d7c0b5f00169d2da01c366ac29d96a8743a140159555ad5068741d2d3ba00b4bc7743aa003742b650ea1c0adad005e5b5415d02d3e5a01d1d5f78005b4003a555b42d00b558ae802af2d51dad283a5516a80acacca1b2ad39d005aa5005b5d001d2d0e03a5f402be5a0015d0bd6bda007f782f05bc2f0016d7400df03a7000
def x23 : List ℕ := [6121, 3061, 2207, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q23 : List (ℕ × ℕ) := [(6121, 4096), (2207, 2048), (1523, 1024), (71, 64)]
def h23 : ℕ := 0x2da0b2dd0016ba03740aced0cd0258b6b6f8001b6680755ba0aed34014da0b6d074aeadb6f000001ba0e8000000d39d2b343340c5a6adb052d82bebc0ead6407c6c75405743a3a5a5e00000db34052e82daeaba003fb7805b6d0001b74000374d00015b345b4d0003bab5d05745aeb82b741edaa2d5000007d3402ba779d5005742d7005aea00f2ccd002df5f0077c3a74add001d2d7401d2d74017801d1d2ba0e8e87b68000f96f0037415d178d97a8016d7407b783ba000039a6df0057c1be0e8f8b780000d366802ba1dffbc02d015d16ba0b68b4e00e9dff001f007474add0000eadae800af83a16d0b4b074f802d7415d074000b4ae8002d34058d0768515d740380e95d00005343b76d34000ba0dd2ba00755f15d77ceadf540000f97db68015baa015d0ea83a1d50ea8a000b6d74003a000a6ba05a036000e924b00e92c1ab4ba0000057ebe756d00001d1f3aae801d3d0eaa9d500ae83a67802d5a0bc3a1780f55d0001d1ba56d96e8001ba2b7cf5f000eadb78006e81ede03db40b400000ae856682ba1d3a0074a34155d07a0282ba6e816aba02be16d17ad7002f0003457c2d7415d16ba03ab6be5aa0000179d515d178e03a5bd6a805ae85ae282da0b7ad7b400b5c1c700
def x24 : List ℕ := [12241, 8191, 6121, 6091, 3407, 3061, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q24 : List (ℕ × ℕ) := [(12241, 8192), (8191, 4096), (6091, 4096), (3407, 2048), (23, 16)]
def h24 : ℕ := 0x125120b4f82b7401d3aae80057c0fad2e8076d7400b6ba02d5a574282de500e740b4d07c073a000a5d075d000b43a2d7000489b550d892ad0e802ca6464326d80a68024481224049995982486356cc28003347ae803474b6db5d00002be1e9d0007b6d6680017adaf800093406f87d5dae800bc001d5745b5f003e00bd69a0037403a3a5b5d0005742f5e03d003aae87ae8145a740a0077c2d75f005b6fb68000a5800b6da743a50016de755d05743aa16dbc01780001d01d7c0adb06e81d0e9a034e01d341680000bc6e82a81951af57574145a683a0077ba5a2800e9d1d3a5b79c00016ad7402d705663a680cd00be97d015de01d574b400001b5536c336cb200a2b7c0576b74000192084d0c3e1b0d20db3070aad9856ad8aa1599b52b1a0ae838071697403b6ba002800976199a2c8ae98028575ba001bac146483ac0cab628acd9d50e801d3743b5d0000aad987cd6a966c0cd015ba000dad5706cd58ea8ae82d74001b2d1cd968745655ad82ba05eb7802ba015d0ef95d0b69d3e05742de147a2d5e0001c05ab4f816be1c0d94742d2ba16f02ba1fbe16f17deb5c000038756d740005b45b78056c5e0d8e8742d1785abc72d5a7b40005bc15d0b6800b6ba03da03a5016817bdaa2f00007f5d0ae8bd5d0b6db4002def5d00af8bce8179d0b40000000eadd03da6e8001d7f6d74000b4e803802483524c195660b41464eb206a0d9bb1d50e8b40acaaaca742d0bc5e5e0000da00d90c6a4ac56ab54e80b6d01edaf8000b7aba0056aa75b42ba01d0e979781dd0015d00bcae9dd000df003ad0d0755d1b2b62d1ba0dd002d2f1681d2d51680000b474add00b4d016faed0002ba3ba16d5ab403db4001d3e0743f001e80f5ba00001d2da5d003759a00776f005ae8774740f787bc0056e81a3de2d00001ebb4503b6ba00382ba2f8aeb800b340ead7c16f16ba0002baa1d140b5d0eabbc00e8e87003af80af81781d380dd00365d00b5b747ecd000074dba0b69d5b6ba00000ef0e9a0ead005e74b477401d2ba03ab5d2d000001f52e81f7415d000dd0bce83a7bdf80e80168dd00032e81fdb681f5ae800052e82db6d55003aa07e8ea03ae815f0a740740a016e81d775c502b7407451d9a000
def x25 : List ℕ := [6091, 3407, 3061, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q25 : List (ℕ × ℕ) := [(6091, 4096), (3407, 2048), (3061, 2048), (23, 16)]
def h25 : ℕ := 0x2d3452d5d000eba1d574ae801dd3a7b6de756f2f28bc0000016db405740074dd05bc169a02bae80001d740000659a961b36500165829a1f0e9badba000b4d07c0a05a06f87d5ba0502d3a7400e9b6e80dd00001b2b286cac2c0b4f8740eabe0159681641b5743a003e16b61a83ac16d01d2a9d75eae803ab680ad85ae8005aae87b5d00003a3456d815d0b45eb4b56d0000b7bb400017d0f56f0016d5ae80001b36743a03740eba016bd06e815998d968b781de8028754fbdb403ab682da2800d9590db0774014d0b68b403a50eabe0006d5d0e80e99a00006581d574ebd7c0002d7407add002b7403a2d2d574016a80074ab5ba02da2d745b45bc1780ae8ae82f05af42817800000f86cb3e0145ab6fa1681d57400e96f0007c002d2c7402c6e800a680960e9b740add574000165e1ba0aeaba3bab680000ae8b4e85ae80001f197402f85347aa005aebdae800075eba057474e005b682be2d003a3a7ae805756f000503742d1401f1d57405742b74b7be0002be37c00001f32c574e8016d169b616d0575d0005a6e985af8a0eeba003baa159a2db40056f5d057c01d53a5b40ee8b68b6874ab56f03d7403e1696a80001eba1d05bc0eae978b78bd6ba05f68003a5e2f000076d0001d1ba01d0002baeba0029741d7c015ba2dbc0074b5780e800df05bce96de0007cadd00743a7740ee85755d01d57415d179d280000179edbc028f6de0000575d015f179d2d1ef17ad000b5d00e9ed741e803db682d0000af87ae8505742ba1400b4d0005d0beba003a5b68e9401ebe3db4000e8b5ede01ea80bc7bef38015f0b6ba03a75d003a5745ef6d00169eda01d2de0b785ae85ae816d05e02d005ea01d3db403a5bc16f0b796f0bdc1405ea0b785b578f681780000b682ba16945a550380074b6ba00b4003a3db405742de745eeef8b6da282daa02db416d002f2db4282ba07001d5d1682800000
def x26 : List ℕ := [3061, 1531, 1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q26 : List (ℕ × ℕ) := [(3061, 2048), (1523, 1024), (71, 64), (23, 16)]
def h26 : ℕ := 0x1d21d60322654d81b3534e81b3ab4d000dba00075876819336c5374032c12c0e9d16d0c8958acd5a80f686cb46814d0242c2d51d2f3aae803d7433416f00000eba03e57400002ba2b7403a2c1743bae816ba1d5fc00036e8b5b7000ebd2be0eade001d1d7755f0001d2f1d5af8000b78bce96803a5e005a2da16816d168005a734ef002d7403aae8074ae8000b685e5bc5ef4005ee3a0016da6800dd0a681be0f95d57c074bc3e0001d2be000747bd6adb6f00005ae82ba2f5bc0003ada0e97de000b785057416d0fceaba001f2ba002de16ba0af82f070707b40000ae9f00684ba036e81ba3d7416d179d5ae800000b6d7400ae8756d05a5a740af81d1797bd74016f179d3f0074fc5b7805e00068b5d05eb5ed000e0002f0015f0000052d40b3405a24d0059d059ad228ac865d80911ba143aa74755d00740006dd0566815f1aadba00057429341b740076d7400a69680a1ba680bc5978ae85bc0e9f0a01d5e005742de0076d0015d65d000dd15ba5b6d169d0000740075bae800b6be015d3fb5f0002b83d1a00005b5d00e8d1ba00e8696ba6e87ebaae800003b43ba3aba0000b6f75f3a5ad8a07c000006e85b41d501d0074dba00001d668edd000ae874dba015da0ae9ef02ba1d5e0bce9781d3b8a03a5e0b78716f0e17b8002b674f87400efada0000d9a02dbc57681dbe16d5bcb6f00003d6e81d5741d3dbc2ba0fad742d5001df16d0b405fc7a00000ae96d7ae801d2bd0000003eae80ae9ba00ea9a0bceafe34a003aae00e8e955d00a3d29a0eadb4003a7161e000374395b57403802ce81a7c2ba16d74000a6874e81eda0b450003475d00db7405efd74016d3405745a140000000
def x27 : List ℕ := [1103, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q27 : List (ℕ × ℕ) := [(1103, 1024), (383, 256), (127, 64), (71, 64)]
def h27 : ℕ := 0xd9b02c7c0b2282e9ba005d074beba1e8e9400383d6c1a1b2848ab306cea817dae83af6d74b5e80000005d001d1d0b5d7403ab6f000002b284b06e8064b0006ccb0d42d6e8574e80014ba0fdb4001ba2dae8140acd000048b2c80609240cb20748655b0c001a3d745d0ebe0001ef75d0001641932ec303a15b10a559981b60ab35645514366cc356c55766d43a1d05740052e81d7416f3af6bdf6d05000000326d4c2b61ad75b682b7405b7802db68001b35743e2f0e80eaa9b3a17af05aae85a017bdb400e9c05a5aa1d16978b683ad5740b5b01680e2d773a7057b4ac4ccaa714000dba035d02f2ba000dd6e801ddbc03de5ae80f96802be5b4000dd3e756be0003db6f02d01c3a00df0b6b83aae800aeba00ae83a5743d016f14001264428913a666148a939155414da006456b60aaa1599ad2d5a0af82a85a555700af815da28b414ab314aa6cd4b55c3665661d16bae8007ef8052566296a9929dc28b45b4e815f00505ef6f2ba70005e747402f7e016db5d0001d28e8ae9d02ba00a2fa5002de7540a02b67800007342b7401b56c37402ba167768056e8b5d001d1d2d143a5001740ba03e50e8b4a74c0015b1da0e80e97401b5d00bdf07540ae83742d00065a83a342ba1ba0179d5b5d00074f9eba000b56d7400f8d940f9c0074741f03ba62ba29f3a178d5a00002b2b360d89ab05b41dd7005d0566cb455037ce81d2ba00a1dd2d5505155a858cd00a24a3a00e9d0745536c169d37c00003a3a74075d01d57429a0000741b6005b5d03eb6de0007aed6f800003d36832583b400df05ba057543a006d836c02ce9d01b5341d37402f1b2f16ba00001b5a740e9d2be503a0016ada2ba1d5bc015d16f17ad7400015d0b6f0074f4fe85a3e01d00b54bd83eaf8e96802aba5a0ee968074b4005a1c00e9e85aa0012c0d2da05745a5b42db7d00015d0be83a05e0015d0bc0000
def x28 : List ℕ := [827, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q28 : List (ℕ × ℕ) := [(827, 512), (383, 256), (127, 64), (71, 64)]
def h28 : ℕ := 0x91b0685a126801a42cc0ae8e9f02f7b5d1d1f1d3a334000000e9f074aeaba005bd5d0b683a000000b4d0a017ba0bfb7c015d05b5f5e00001d23660a694d019a680015942c4cd9b14db00340d5b79f0003e5755f00b5ba00bddd0001d2d3ae075f0074e816aaba2962b2b3807474f680b4bc0000b2219116747301249600149d310a457d0e8e5032c317ab4db8ae80b7819601b5a0d14ca959d0574159ad16b9b5a016d7402d5e00ae8b5d02d00e9ba140072594b00574ea81ba1f000dd6e800ba05d1d3d007be828064dd16ba01be015f0f8b5d03a756d005345ae82ba158b3032519a02d740ae80f8e96aa80b5d0075680003a6e8179f074a0074eada01d374074f85a0007555d075681d5a2d5a02ba1d500746d682ba074740ead07554bca281d2d05e1415d0bce940e9d03a3a3a3a0e3a1416f71d0a0075d0e9d0e9568005d0a74b6d00068e802b755d00163a747405a5e16ba0500ae81650012580b5ae829a1ba1f5bc0000ba57401d2d3a0e805b5f01540dba05741d50eada0e701d3a2d070166e874eada0015d17ad01d056d68157800b2b23b3e705af8019229dd50ef0159e8b4f874565a282d515d03a16ab039a15ad28000aca5a5aa2ad073a28740eab7414928501d3a0566800341d00dd3743e740026855a06e80a55876abcf80b6b6005ae806e816ab9d1d0b57805229d01b12968d4d03adac003340740eab40e8029a0c963400d74075540b47ceaba029a1d5ae9c00075d78169a006de80005f68024462c0e94016bbc01f00
def x29 : List ℕ := [1151, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q29 : List (ℕ × ℕ) := [(1151, 1024), (383, 256), (127, 64), (71, 64), (23, 16)]
def h29 : ℕ := 0x6caaae874296c0b5d70ede006e874e8746e82d740b55d074bed34b5d00015ba0000074cd014920957c5740016af816ba01d3a7407568bf875cbd6f1c003e5e1d51d2daa01f2d016a8f945ee2d745000eadb5d0007b6f005e0b5d0b78b40015d168e96805a5a68029a2b60e15d0a0b5405bc15d0dd01eda385002ba1d2d01d16978ea979d0000a6954b0ead01d5a1d51d2de00eadb400f45a3e16f500006683a7ae80075d000000002cd02b756ba000ea9a52d81fa0dad3a00015a9f57416f03ae01d32c0e81a1ba0d9601ba07434add0000ea9d3aba01d00b4b40d1a00fcaae80006a9a00960d65800ed03674e816af57c17ada0006d6ba0b6ba0017968eaba5bc005b6800eaba7a015d2b803ba6f80740006e816b56816af500b55d16faed000bed0050a2b7405b79eb743de00000001ebab5da000eed7402ba63bd74056e80e940ae801d8e01dab56805a00740032e80ffb59a03db5d2d0075b5d02beb680057400000b5ba00d89240b69a1f7f6ba0000029740b469ba03743a74e00e9ed03a700005e756ffc00b4e86e81d2be000003a3bc16160d5a5805741f2ba342ba1ba002ba0000cb075e9741ba5bc00002dd01b741d501f380e9d775d0005aae815d02ba16a802be0001d19a1edb4003bb6803ef81d01b36075ca6816f0b685ae05b5de0002be38e8e82dbe80000280
def x30 : List ℕ := [1523, 383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q30 : List (ℕ × ℕ) := [(1523, 1024), (383, 256), (71, 64), (23, 16)]
def h30 : ℕ := 0x9190ca82c2c1240ab015ad0e4d367829345f6be0005e7c756d6e8000eadee800b5d56e83e7000aa1ba0dd03a503e3a3eef81d5ae802de2fb6f00f400381c0574e81dd57416d16ad0000000ada835d00374dd00746e83d53437402f76e807545740f85e16805ae815d01d0007c3226c41b6299b2e8074ba00a02d696e8001adf006cd02ba2d7415d15d0e8e8003eb6f01df16fae8016f01ea8003aef8ae874bc00add03a3a5e703a36c016f005ae8168af85a0af85a00052e83756d0015b740ead5345740003b41ba0747c7745ab400ee85012c0e9d3740002dae81d3ab6f0002ba1541a5ae8070192a15b1340b5d5bc0001b52d755f0015d0eabe00bcb55d0740ae83a2d7c0f7adae003aa00eada03a2800ed97bd74000e8eaba0ae8756800b6d7680507503eaf82be2f3e00bcb687aaeadaae8005e00056c3dae801ed7402fa355d501f02db45e0ae87c3a5b4bc05b6828fc02ba057400003a3e756d0000db0b683de2da74b6803aa7aa1d00001d160d959a00e9d074e80e806463625159ce9d0ea8505a5741dd00ad8bc2b61f03a7450ae8a017bad07743a8a4a503a57416f01d2a87554000d97c00df3d6e81f5abe8e00aebae8005b6ba05bc1ba03a5a016802de2ad07e000ede006e8069d97400000
def x31 : List ℕ := [383, 127, 71, 23, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q31 : List (ℕ × ℕ) := [(383, 256), (127, 64), (71, 64), (23, 16)]
def h31 : ℕ := 0x64674091089848884898222468024624b4362e92c00c9a1f3aae83be1d57dd6e80ae96ba1d05a5b45b401695ba01d5b5d0005bff017d740005eb696805ea02ba002ba15d02d74016d0eb7802f07000000000064c24a091309b06454ad9620629993664db0c0dd000cb6dd00056db0eab21d000c9360b486cc9140ea9991b30db050c848c3231221200d3a064c641b31a2c02c583a03b160ea8ad59b03ad51b560e8aeba0003655aa3e76c9a001d5e7c74a02db416de07000159600015d3e03a000000366648363a4d007ba7578002d1665ad2203de7c5ad9605aa0000658ae8b5d0eadaef0000bc2f6df000e9696d0fada017aad3a0ae8755f00f5d05745ee001f5a0ebd7405745a02d52f3a0b68e2da2a80015d7402ba2d5ee800000006859a05259600df2b740ebae9401c00a58d07c962d3439d3740000659601db334057c74f8000501a016b6e9740006dba02dadb60add000dd0ae9d00e9df0f6d7400a1f1d5a1f802ba0e8dad00000d2d805af8ae803754d015d501d2aad00e95f03a01b1d5745ef7801d5747b4774e0005e7b415d169796803a3a71416d0365000074ba15d3e0001ba003adba0bcead71c0ae941a140005a4b39a00374502c6e8b6974005a5d075ba0001d740a03742defe80000ad9a00db60a69f0b5d03a7aebe00000a68942c67541a0e8dd0006e802b60e466a6cb436763ab1396b9969414069d703ef6b803ab5805ec2b51d000ba0db03a52da15ba2f1a7c00002d74074aa003e5715d000a6be01ba28003add3e05a52cbc1dd00ae85740590367ce805aa6ce85abc7403bab5d000b56da000b5d3e15d05eb6805a005a002ba14052581b37c0562f3a01c05e7c1b62d6e801f5a5d076be000005aae9ae8002da092c06e95d00747d5d574003a362d28ae8056e81c000a5d076968d075785a68ee815da03740a28000bedae8003a00574e80d9a03ae80e805ae8af8ae857416ba02d5ae800002df7ad015d0bd680056e80005343b7ae801ed6e805e066874e9400a68a7b56baa0ae800b4b6816ade145a2801b1d056c00005ee837417406d74005a000
def h32 : ℕ := 0x912149a036cd0006ca76b7465d013437ca58bfde00000000036c1d64a00cd0c88c6cd4e2b2a8695b056dd001d0755d7c05002d6048ceda85702f17400e8eba056cae874e9d00e006e9e8b47aa00001a7ad8d06e8a5af802da0e9d5b4017aba3d01d5740ae85e1415d0efc5e005742f0003ae800048a6d8c0d0e8cf0b5f1f1ba16d005ae815d0e0001ab42806f05f03b6cd0000ac590748396403a075b014aa558a8326d540dba036de000d89af3a29d02b357b43a3be0755d00745aaeaf0001b35a7c2da05f6801d553635c3a06caa5ee5a0ab785077015d2dae85ebc00074a68af80f8ae800501b5d006eaba3d75414017afaf800ae94e9d5d02803f0b5d5001effc70701741eeabe00000b615d506d591855005ba0502e80d972146cd58b30aee801d754002bbb5a5a2875682de574006cae82b3a50a2f01d0016f5745e74003aae8057401d002b7401ba0e8eaf14d069dbc0000374574374ba002f83a37433416d7405b5d00016d07c742daf801dd0074bc5a001d3c03a7f782ba2de2ba178007b782de015d003dae81d5b6a800500b4741d3e2f5600d8cb6d00b474b42ba0074e82ba03a557400e955d05005b4000e0b32c00362cb4b0016741d5e00eabe05e756df780005e756be003e1740b6ba03b7407ae8ae805b5f5b540005b5d005aa0bc0001d740a00d14b2e80093401a583aee8006585742be057c3ee0f8074ea0074b02ba169d2d015d15d01d1d2da02ba015f0bc16d02d0015f0b681680036ba017ba1c534283d7450b6ba1d1400000

set_option maxRecDepth 4096 in
private theorem c0 : (search [] 57 8855 1 8855 [398581] q0 (succProd x0) x0.prod none h0).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c1 : (search [] 51 3317 1 3317 [398581] q1 (succProd x1) x1.prod none h1).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c2 : (search [(x1.prod, 3317, succProd x1, [398581], q1), (x0.prod, 8855, succProd x0, [398581], q0)] 57 1659 1 1659 [398581] q2 (succProd x2) x2.prod none h2).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c3 : (search [] 60 159459 1 159459 [398581] q3 (succProd x3) x3.prod none h3).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c4 : (search [] 73 6122 1 6122 [398581] q4 (succProd x4) x4.prod none h4).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c5 : (search [] 56 6628 1 6628 [398581] q5 (succProd x5) x5.prod none h5).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c6 : (search [] 64 4604 1 4604 [398581] q6 (succProd x6) x6.prod none h6).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c7 : (search [(x5.prod, 6628, succProd x5, [398581], q5)] 60 1472 1 1472 [398581] q7 (succProd x7) x7.prod none h7).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c8 : (search [] 75 7887 1 7887 [398581] q8 (succProd x8) x8.prod none h8).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c9 : (search [] 53 34009 1 34009 [398581] q9 (succProd x9) x9.prod none h9).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c10 : (search [] 57 3488 1 3488 [398581] q10 (succProd x10) x10.prod none h10).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c11 : (search [] 46 8850916 1 8850916 [] q11 (succProd x11) x11.prod none h11).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c12 : (search [(x11.prod, 8850916, succProd x11, [], q11)] 56 937507 1 937507 [] q12 (succProd x12) x12.prod none h12).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c13 : (search [] 48 1048448 1 1048448 [] q13 (succProd x13) x13.prod none h13).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c14 : (search [(x12.prod, 937507, succProd x12, [], q12)] 55 391712 1 391712 [398581] q14 (succProd x14) x14.prod none h14).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c15 : (search [(x14.prod, 391712, succProd x14, [398581], q14), (x13.prod, 1048448, succProd x13, [], q13)] 48 180933 1 180933 [398581] q15 (succProd x15) x15.prod none h15).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c16 : (search [(x15.prod, 180933, succProd x15, [398581], q15)] 57 76009 1 76009 [398581] q16 (succProd x16) x16.prod none h16).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c17 : (search [] 56 39227 1 39227 [398581] q17 (succProd x17) x17.prod none h17).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c18 : (search [] 62 13628 1 13628 [398581] q18 (succProd x18) x18.prod none h18).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c19 : (search [(x18.prod, 13628, succProd x18, [398581], q18), (x16.prod, 76009, succProd x16, [398581], q16), (x17.prod, 39227, succProd x17, [398581], q17)] 66 6144 1 6144 [398581] q19 (succProd x19) x19.prod none h19).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c20 : (search [(x10.prod, 3488, succProd x10, [398581], q10), (x8.prod, 7887, succProd x8, [398581], q8), (x9.prod, 34009, succProd x9, [398581], q9)] 65 1524 1 1524 [398581] q20 (succProd x20) x20.prod none h20).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c21 : (search [] 60 14106 1 14106 [398581] q21 (succProd x21) x21.prod none h21).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c22 : (search [] 51 19256 1 19256 [398581] q22 (succProd x22) x22.prod none h22).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c23 : (search [(x22.prod, 19256, succProd x22, [398581], q22)] 59 6122 1 6122 [398581] q23 (succProd x23) x23.prod none h23).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c24 : (search [] 60 12242 1 12242 [398581] q24 (succProd x24) x24.prod none h24).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c25 : (search [(x24.prod, 12242, succProd x24, [398581], q24)] 68 6092 1 6092 [398581] q25 (succProd x25) x25.prod none h25).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c26 : (search [(x25.prod, 6092, succProd x25, [398581], q25)] 62 3062 1 3062 [398581] q26 (succProd x26) x26.prod none h26).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c27 : (search [(x4.prod, 6122, succProd x4, [398581], q4)] 63 1104 1 1104 [398581] q27 (succProd x27) x27.prod none h27).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c28 : (search [(x3.prod, 159459, succProd x3, [398581], q3)] 61 828 1 828 [398581] q28 (succProd x28) x28.prod none h28).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c29 : (search [(x7.prod, 1472, succProd x7, [398581], q7), (x6.prod, 4604, succProd x6, [398581], q6)] 56 1152 1 1152 [398581] q29 (succProd x29) x29.prod none h29).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c30 : (search [(x26.prod, 3062, succProd x26, [398581], q26), (x23.prod, 6122, succProd x23, [398581], q23), (x21.prod, 14106, succProd x21, [398581], q21)] 61 1524 1 1524 [398581] q30 (succProd x30) x30.prod none h30).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c31 : (search [(x27.prod, 1104, succProd x27, [398581], q27), (x28.prod, 828, succProd x28, [398581], q28), (x29.prod, 1152, succProd x29, [398581], q29), (x30.prod, 1524, succProd x30, [398581], q30), (x20.prod, 1524, succProd x20, [398581], q20), (x19.prod, 6144, succProd x19, [398581], q19)] 75 777 1 777 [398581] q31 (succProd x31) x31.prod none h31).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c32 : (search [(x31.prod, 777, succProd x31, [398581], q31), (x2.prod, 1659, succProd x2, [398581], q2)] 55 389 1 389 (keepGe 389 xRoot) qRoot (succProd xRoot) xRoot.prod none h32).isSome = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 389 (keepGe 389 xRoot) qRoot (succProd xRoot) xRoot.prod → False := by
  have d0 : ∀ X, Inv P X 8855 [398581] q0 (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c0
  have d1 : ∀ X, Inv P X 3317 [398581] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c1
  have d2 : ∀ X, Inv P X 1659 [398581] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d1
      · exact d0
      ) _ _ _ _ _ _ _ c2
  have d3 : ∀ X, Inv P X 159459 [398581] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c3
  have d4 : ∀ X, Inv P X 6122 [398581] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c4
  have d5 : ∀ X, Inv P X 6628 [398581] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c5
  have d6 : ∀ X, Inv P X 4604 [398581] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c6
  have d7 : ∀ X, Inv P X 1472 [398581] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      ) _ _ _ _ _ _ _ c7
  have d8 : ∀ X, Inv P X 7887 [398581] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c8
  have d9 : ∀ X, Inv P X 34009 [398581] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c9
  have d10 : ∀ X, Inv P X 3488 [398581] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c10
  have d11 : ∀ X, Inv P X 8850916 [] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c11
  have d12 : ∀ X, Inv P X 937507 [] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d11
      ) _ _ _ _ _ _ _ c12
  have d13 : ∀ X, Inv P X 1048448 [] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c13
  have d14 : ∀ X, Inv P X 391712 [398581] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d12
      ) _ _ _ _ _ _ _ c14
  have d15 : ∀ X, Inv P X 180933 [398581] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d14
      · exact d13
      ) _ _ _ _ _ _ _ c15
  have d16 : ∀ X, Inv P X 76009 [398581] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d15
      ) _ _ _ _ _ _ _ c16
  have d17 : ∀ X, Inv P X 39227 [398581] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c17
  have d18 : ∀ X, Inv P X 13628 [398581] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c18
  have d19 : ∀ X, Inv P X 6144 [398581] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d18
      · exact d16
      · exact d17
      ) _ _ _ _ _ _ _ c19
  have d20 : ∀ X, Inv P X 1524 [398581] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d10
      · exact d8
      · exact d9
      ) _ _ _ _ _ _ _ c20
  have d21 : ∀ X, Inv P X 14106 [398581] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c21
  have d22 : ∀ X, Inv P X 19256 [398581] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c22
  have d23 : ∀ X, Inv P X 6122 [398581] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d22
      ) _ _ _ _ _ _ _ c23
  have d24 : ∀ X, Inv P X 12242 [398581] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c24
  have d25 : ∀ X, Inv P X 6092 [398581] q25 (succProd x25) x25.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d24
      ) _ _ _ _ _ _ _ c25
  have d26 : ∀ X, Inv P X 3062 [398581] q26 (succProd x26) x26.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d25
      ) _ _ _ _ _ _ _ c26
  have d27 : ∀ X, Inv P X 1104 [398581] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d4
      ) _ _ _ _ _ _ _ c27
  have d28 : ∀ X, Inv P X 828 [398581] q28 (succProd x28) x28.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d3
      ) _ _ _ _ _ _ _ c28
  have d29 : ∀ X, Inv P X 1152 [398581] q29 (succProd x29) x29.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      · exact d6
      ) _ _ _ _ _ _ _ c29
  have d30 : ∀ X, Inv P X 1524 [398581] q30 (succProd x30) x30.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d26
      · exact d23
      · exact d21
      ) _ _ _ _ _ _ _ c30
  have d31 : ∀ X, Inv P X 777 [398581] q31 (succProd x31) x31.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d27
      · exact d28
      · exact d29
      · exact d30
      · exact d20
      · exact d19
      ) _ _ _ _ _ _ _ c31
  have d32 : ∀ X, Inv P X 389 (keepGe 389 xRoot) qRoot (succProd xRoot) xRoot.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d31
      · exact d2
      ) _ _ _ _ _ _ _ c32
  exact d32

theorem step_from_certificate
    (hRoot : ∀ {m : ℕ} {P : Finset ℕ} (_C : Ctx P m), ∀ X, Inv P X 389 (keepGe 389 xRoot) qRoot (succProd xRoot) xRoot.prod → False) :
    ∀ n : ℕ, (¬ 47 ∣ n) → (¬ 53 ∣ n) → (71 ∣ n) → (127 ∣ n) → (¬ 283 ∣ n) → (383 ∣ n) → Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    padicValNat 2 n ≤ 63 := by
  intro n absent47 absent53 hPos71 hPos127 absent283 hPos383 h hS he hcls _ _ _ cTarget cForbidden
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hTargetP : 23 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, cTarget, h.2.ne'⟩⟩, by decide⟩
  have hForbiddenP : 31 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => cForbidden (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  have hPosP71 : 71 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, hPos71, h.2.ne'⟩⟩, by decide⟩
  have hPosP127 : 127 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, hPos127, h.2.ne'⟩⟩, by decide⟩
  have hPosP383 : 383 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, hPos383, h.2.ne'⟩⟩, by decide⟩
  generalize hOrigSet : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hTargetP hForbiddenP hPosP71 hPosP127 hPosP383
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hK398581 : 398581 ∣ 1 + 3 ^ 13 := by norm_num
  have h398581P := S7 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h17P := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h19P := S1 19 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h617P := S1 617 (by norm_num) (by norm_num) (hn3 (by norm_num)) 398581 h398581P (by norm_num)
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h5P := S1 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) 19 h19P (by norm_num)
  have h103P := S1 103 (by norm_num) (by norm_num) (hn3 (by norm_num)) 617 h617P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have h13P := S1 13 (by norm_num) (by norm_num) (hn3 (by norm_num)) 103 h103P (by norm_num)
  have h7P := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 13 h13P (by norm_num)
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 13 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 13 * 3 = 3 ^ 14 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 13 : ℕ) = 1594324 := by norm_num
  have e2 : (3 ^ 13 : ℕ) = 1594323 := by norm_num
  have hEqSet : P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := hOrigSet.symm

  have hAbsent47 : 47 ∉ P := fun hp => absent47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have hAbsent53 : 53 ∉ P := fun hp => absent53 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have hAbsent283 : 283 ∉ P := fun hp => absent283 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      forbidden31 := hForbiddenP
      forbidden47 := hAbsent47
      forbidden53 := hAbsent53
      forbidden283 := hAbsent283
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc398581 := S8 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK398581
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine hRoot C xRoot (inv_root_jf C (fun x hx => ?_) (by decide) ?_ (by decide) ?_ (by norm_num) (by decide) (by decide) (by decide))
  · simp only [xRoot, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro e he
    simp only [qRoot, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 8, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by decide, 6, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by decide, 6, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by decide, 4, by norm_num, by norm_num, by norm_num⟩
  · intro c hc
    have hmem : c ∈ ([383, 127, 71, 23] : List ℕ) := by
      have : opens xRoot = [383, 127, 71, 23] := by decide
      rw [this] at hc
      exact hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨(383, 256), by decide, rfl⟩
    · exact ⟨(127, 64), by decide, rfl⟩
    · exact ⟨(71, 64), by decide, rfl⟩
    · exact ⟨(23, 16), by decide, rfl⟩

end OMA.P_Erdos1052_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2_H3_R1.H4 := by
  refine ⟨63, ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther hArg0 hArg1 hArg2 hArg3 hArg4 hArg5
  exact OMA.P_Erdos1052_H3_R1_H4.step_from_certificate OMA.P_Erdos1052_H3_R1_H4.root_false n
    hArg0 hArg1 hArg2 hArg3 hArg4 hArg5
    hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther
