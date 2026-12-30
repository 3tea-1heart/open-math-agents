import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Credit: @aroth01, @masonhargrave, @cole-dexter, @adammcarter, @CelestiaDominance, @AllInStride, @ChristFollower873461
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2.H4.lean
/-
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H4` (root N0 = 72, jumpFloor J0 = 42, 22 chunks, 40346 nodes).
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

namespace OMA.Erdos1052_Low_SIB1_H4


theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


end OMA.Erdos1052_Low_SIB1_H4

namespace OMA.P_Erdos1052_SIB1_H4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
open OMA.Erdos1052_Low_SIB1_H4 (dvd257)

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

def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 23) (or (Nat.beq v 47) (or (Nat.beq v 53) (Nat.beq v 61))))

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
  forbidden23 : 23 ∉ P
  forbidden47 : 47 ∉ P
  forbidden53 : 53 ∉ P
  forbidden61 : 61 ∉ P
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
    refine ⟨⟨fun e => C.hz (e ▸ hp), fun e => C.forbidden23 (e ▸ hp), fun e => C.forbidden47 (e ▸ hp), fun e => C.forbidden53 (e ▸ hp), fun e => C.forbidden61 (e ▸ hp)⟩, ?_, not_comp hpp⟩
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


theorem inv_root_ext {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {OQ : List (ℕ × ℕ)} {N J : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    (hoq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2)
    (hdesc : OQ.Pairwise (fun a b => b.1 < a.1))
    (hop : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c)
    (hN1 : 1 ≤ N) (hJjf : J ≤ jumpFloor (succProd X) X.prod)
    (hoqlt : ∀ e ∈ OQ, e.1 < N)
    (hup : upOkA X.prod (succProd X) = false)
    (hgap : ∀ p ∈ P, J ≤ p → p < N → p ∈ X) :
    Inv P X N (keepGe N X) OQ (succProd X) X.prod := by
  refine ⟨⟨hXP, hn, rfl, rfl, hoq, hdesc, hop, fun x hx => ((mem_keepGe N X x).mp hx).1⟩,
    hN1, hoqlt, fun p hp hpN => ?_, fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  by_cases hlt : p < J
  · by_contra hpX
    have hlt' : 1594324 * succProd X < 3188646 * X.prod := by
      unfold upOkA at hup
      exact ble_false.mp hup
    have hpJ : p < jumpFloor (succProd X) X.prod := lt_of_lt_of_le hlt hJjf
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
        rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel]
        · ring
        · exact Nat.mul_le_mul_left p (le_of_lt hlt')
      have h2 : 1594324 * ((p + 1) * succProd X) = 1594324 * succProd X + p * (1594324 * succProd X) := by ring
      rw [h1, h2]
      exact Nat.add_le_add_right hm _
    exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (hXP x))
      (List.nodup_cons.mpr ⟨hpX, hn⟩) hup'
  · exact hgap p hp (Nat.le_of_not_lt hlt) hpN

-- Section 8. The search chunks (each `c` theorem is one kernel evaluation).

def xRoot : List ℕ := [71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def qRoot : List (ℕ × ℕ) := [(71, 64), (31, 16)]
def x0 : List ℕ := [8191, 761, 191, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q0 : List (ℕ × ℕ) := [(8191, 4096), (761, 512), (191, 128), (107, 64), (71, 64), (31, 16)]
def h0 : ℕ := 0x3b4d01c668a2ba740eaba06cf87d5dae8001d534d00575f00eba0bdf7747b5d00ae82807ae82d505b42da000ad785bc0b6d0ebba017bba0ee8b6af5a2d500b4bc0000e00003deeed1de3803edd1c15d2d00015d0755d6e800a5d03ae8140576d050037432c3aa5d014ba02e86e96de3be000000b3aa6f0052df005b2c03bcdd0e9d0000d66803add02d5a7c002d6e8169d015f05e02dae874b782ba3e0b68005e74e02ba756d000668000697bba00b7406e9f016de286e800a5ba006ba03af85afedb78000057c3a5e74b78a680179f5740000f8dad0b4e9d00ae86e817bab740700e006fab74169d77c0006cd02be1edb5d0ae80002ba1d0e9ba0f6ba0e80705ebd7b83f1fb80033c1ba074b5d05745741d0003e1652c1a6d800b5d05742da2d50074b7815d0b5782f56c16db4074e000b78b6af2d000af96d7c015d00005ae82ba2ba0e802ba0b45003a5beba0057c2d1c014f0b5bb400b69a0037680dd05a2d3aae802d574005e7c01ba0fed0002d5f7816d7bc05000b5d01f074b58bc7c0016f0ef4017d3416ad74053475745743a5a0000eb2c015d3aae803a3a0ead7c003a3a5e00075dd01d5b4002c745743aa03ab5b007542da0005ab5d00b4e85bc3ba1d0e1d382ba3a0b785bc3aaed00768b6816a805e3a5a074003a3a5e02d74007cae807402d53f740740a58e82de16f0eabbc01da2d0b680178e9c3a003daef0001d1ba000f6d7680074e9d2d7474b5c0007ae8add0b6d003742bbc0aa05740e945be81ebbbdd005b6ad001695da03bb401d740ae85a145a17b800000b6ba5016ba5e5bc3e0ae8001f005aed0074f6ba16d3db40a0bcb78007c0b7bdab4000074a0193406e857c17adbc016d6e802be0001d0b6f0ae80005aeaba003a5aeebe5afd79d00000aeb7c00ffb6daee8bd40000b6a80b5ba1dd05ae82ba2ba0ef4002f00155c03a5d0059a0375680a06be053a076be00ae83a000
def x1 : List ℕ := [2096893, 1048447, 524287, 438271, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q1 : List (ℕ × ℕ) := [(2096893, 1048576), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64)]
def h1 : ℕ := 0x7a755d16f00e9f57c002db5ed000dd07680b5f02d7405ae802de1dd179d2f03da5e5a074f4001796d00eaf2f75a00e0b6ba017abe2db42ba01ff0af81ead0b45a2d717af000016de0757802f3abdf003de2de16f01ef2da143a5a02fbc5bc0001d2da7bc01681d02d75705f5d0074bc0bd680ae877bd5d0017bad005a3a07e0bcf7bf0bcaeda00bc00715d016da1400bd7adb405b6857403fe15d02b3a17ada03da1c0fdd780002d3a774ae85000b685e5a5a52f5005a0b4ee95d0b5d00057c00e1d2f02d5ae80382da740e0f5d0bc02d2d3a3a05e2d33a2da2ade016b97a8bc5e2da140016bde2f702da2f01d5740b4b5783ba2f5000ae8168742d742db4000756d02f5a5aeae85bc02f3a000b783abdf0001f074e596f0007ae80eaba5ea0bc02ba2f179d57401d50002ba0f68b6a805741d2d001696874742d2ba2de000ae85f6d001696d0701eba0b4b785741c02f3d5e16801d1d2d05742d7416af02f3a0015a9ed14f6802b52d1685a5e05ebc2dae005ae17815a96b9d5e02da297f01ef2da001ef1ceae807a1c0
def x2 : List ℕ := [1048447, 524287, 438271, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q2 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (438271, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64)]
def h2 : ℕ := 0x2f2c9000e9d3e016dae800fabe0e9df02fbc03d7400eaba5a0000075874e9b816af716aaba0ae8af83de002d774557405ea745ae3db416d1dd3a00ae82d740fadb40003ab45e2d3abc05eae82ba1d574015d0eaba001d5e2f57405747bc02f5741eba03aa01f7b7805bc5e74bcbc70015f17aba16d0f942d005aee0b78bd782d570002b6e805b6ada005f6d01ef742a81d5b7a8000575d00b5d03a03a02dbc15d0ae8eade5e1403a5bd4179475783a145ea005aa01dd0bcb683de2da0a01b2d15d5b4005eea705a00e8f8add05ae83d745e74f78000768574b6803de16dbc00006e87ae8bce95d0002ba5e05b6d0002d1d2be070f9780b6da0000f7bd74002da05bc0f78b785b6800b474b56800bc7bc7e00057c3d6e80af87477deba00bdef0b6f000016be5a015d01d003743740eb6d02fa02faf805fc16d501ed574016de02f381d5745742d2d3a707e0016da05b42d2d3a2fbc145ae0b680e9ebe002f1d5b40bdc03a016af3f02d76d00003dab56d002fab401ef1c5ee81d6d1d0a017f3a8f68aaa005ab681696969c16969eb7416dae801d5b5450001eaf71dd02da1f0e2da2ba03ad05bc5eead001680faf002d1a7179eba05a007bcdba0ae9c0000fead2d0075b4742816be28fd4e9dd400bd5d280bcb4ee81d7742f0005a5742ba15d0b5c5007742f3ad0e803a5b40ead05b416815d016a9d16a873a5a2f03a7c3a074e85b681d0756b02ba2d3a5005eb681696940e9e80e02da0e0b4001d782d02db416d1694ca98ea96f03a03a3de38003a73d52d52da0b40f78b680074b782de0f6d01d29d3a1d0755d02f5b40b68e74a00003dabc016968bc005a5b42f000
def x3 : List ℕ := [524287, 438271, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q3 : List (ℕ × ℕ) := [(524287, 262144), (438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64)]
def h3 : ℕ := 0x1b62858b0e9ba16ba00066abe001ef0af8b68b56af0015d6e802d6e80b5d02f7bc5e077005abdeba003a5f6ba0002f2de16f0140f8eeade70015d0bdd282f071c01d3a1ef16af2da5b42aba8001d2f17ada2de003e3de2f5740e97d39780ae85000b780e0ee8755d00b5ef7400bc0f6d0f785f45ae7aeb68a1e805eb41dd1781d28b4007e74b6b800b6a83de01ed7405e2de17db540002d1d2f00ab45a0000dab34016d7400356b0367545aa7578bc001a3a56e801d2b7c05b5d017bde3de2f17800178f6ba01681d003af179ebe005bc5e5e755d0005e3e3a05b4015d0b6ba01c705bc2ba178eadb4000bcbcb416d015d0f5d00e0bc002f3a1d0b4aed05e0b4f95d2f000bd6d16f000b55da0bc0b4ed15f3fa000bd6d17de0016ba0f6d0bc03b450bcf7815d071c7705abce816badbc0a0b56de02f2db40016bf747b68002da0168eade01f87747b6fb40002d3a7405b780b401685e2d16a80b4bd7807bc07f7815d1eda02ba70b5cb540e0178b6ada005747b40005e1d2d5a0a1d2f1473a0eada0b68b4000ae8b780e9686e837416da0b6d0016ada0bc74b7807bc5003da74f7b8015f07cb4005f6ba02dbc001683a17d0eb4e5aa2d70002f2baf8007585ebdc1eabba2aba01d5e2f179d5e02f57415d0eaba00ae8755d0000adba015de05bc3a00b6f02f16de1df16d1fda14015d07d683dbed005bed007a005a01eba03ab69c0b685a03ae5e2f00703a56e80add05ae82d7c5eb4e000ed0ae9f80f5d01ef1f5b400000e8e95d057c5742ba0bcead02f7500016bdb6f0000ae8bdd79d3a0003de16ba02bab78002de0b4000beb7400af96da2d7b400074756f002d3aae81d14747407caa0754b41d1d00037c37407682db5d002f7c380bebe017f05bdc05fed74002debc05741d003abd7bdb4168b54000b6d02ba1696a978bd45e03de5e02f5007b55d002da2d007b4515d3be00e82f7b416a805ae85740754a005abcbceeaf00e9df03da0005ae5a3a2f05745ae802da00bcbca6803aae8179d5b680005743de05aeb45aa1d956b81d956b8007bc05a0b7b8ae8745ac16b38acebdcb56ba0002d740374005eb697806d4b5685bc05a742de0b78500bd4e8002ba2d1d5b40eada003d3414d0ead00e07acef4159de8bdcb5782d5500f7a8b5405aab7816d168b40b6816d02daaa5a15d0a179d0a003d742db4505b68a01d2d168000
def x4 : List ℕ := [2031103, 1048447, 579583, 524287, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q4 : List (ℕ × ℕ) := [(2031103, 1048576), (1048447, 524288), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (383, 256), (127, 64), (107, 64)]
def h4 : ℕ := 0x5e755da1815ba0ae8757af0001d615ada1815ba0ae87569d0007a756ad5a02fb7800e7f682dbc05a75c7bc3de0b6d02daf800a0b78bd78017db7816a8ead0aa0b4e74296f00001d2d5a0b6d016ad3a0b56d03ab6807bebe002db6a80bcbc1ce0383d7405bc3de53800bebeb429f0a0074b45b45740b5daa02d1d0a5e5e1d2f0000bc3dea5a00eee29d15d0707bd4a02f745a1f8a0002ba06e8b5eba02d7407c007b785e07f7bb8b7855a003ff5d007b4eb6800f7d1d4016de0f6ba0b405b6d0005ae82da00b6f715d1d6f0ea0005f45b415aade2da0ae80b57bdae800b5400b683d5745741682d3a5ae80282d7415d05740b685aae801f2d57401795d7403dbc5b407b5c0016d0e7a0ae9c02f3debd681ce805a2d2d005abce8006d4ae8ae82f05a74b6aba00283d7415f057c0b785eb55d0017ade0e96805743def68017af0bd783de002d7c03a7051796a9c7b4016ada0ae8015d1783e1fd7c016da05e7bc005e7eb5d002f2ba0bd7ada003db4142d52bda000f5785ebef50280b554b782da07f40515d0ae85b78147fe80000
def x5 : List ℕ := [1048447, 579583, 524287, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q5 : List (ℕ × ℕ) := [(1048447, 524288), (579583, 524288), (524287, 262144), (131071, 65536), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)]
def h5 : ℕ := 0xb68b4ead0075ed6e8000b56874f902dae800db6066874ebd740005e56e805e28bc003e52b5ba0180dd1dd3a005ebdf05745b782de0016f02d7c00169d5675c16d740052db416ba02b3aa2ba2ba0ae874b681d2f2d740f405abce002f3a002ba2d574bc02d7740005b7801dd5b405abde80756f05745e74e0bdf8b68015d16b8b55dc05eb68b56f15d0b6850003de2d3a70e9c16aa8bce96d0f7857fda01c003a5742da00bc516aaba000fd6da0285e0e9cb438b40ef87b78140056dd005b5d0eabab7f01ef28b6800015d39d5b6d0015d2f702f14002f2f000b5d05bc5aab4bc74f40002f55e000bd6d7403ae81ba1d5eb55f0000f6ad07aaf85ee28016b7403ba756d005b781d57416bde0f78a0017d7405b45ee016aba2daa1fad2d15d0282f740716d1780700e05bc1dd3a07ae80f79d3f005017978e8747636b42f1dc3aea5ebc1d2ba3de005bc00b4b4e2da178001d2f1596da0a03e5a0f6da02d0b4b407b4001cd0ecf5d051eba0afeba01d5eb56f000e805aa5ab40eabe0755f00b56f015f0bdc5002d356d82ba0a16ba074eada00745745bc5eb569a5740000755d05af5d007bc1403aae8005ab5681eba03de1ef02dbc02dab7f5000a2f5a002ba0f87e3e5ee5bd43de5740e0bed00074b681f0b56abbe140b55ed143de03de1dd000e9cbc29d2d1c7bc3ab40b68a2af0b4001d1d53de1f015d0e8b785e50e97807fc002de0b57fb68002f07403aba2d5b4b556d1400002bae805bc2de15d0005ef683a0ae87f5d001f2ba2de2f2f5e00179d5b7800b5d017801ed38b43805e3a740755d003ba02da71f97ad0b42d2f002b1d50ead74ae874740002d7b6d1400ee8bd6a81ed0e805b4169c05eb78005e740574155df5d000ae978700169dd0b7a85e5e16802f52fe3abc2d000ab68003b741d5ab403ab5d6f003f7c0e015d16d505745aaa2803b45b416af5e2f05af5d07bc005b407569d2f00faba2f3de756816b8f680002d3a5ae800e96f05bc5e756de00bc5e741680b4e82d0000e9ce1d3be0016ba05b7a85743de0ef82f7f7805b682da02de0bc0028281f7b5ba00500bd7adae8515d0ab5787a38178e97ad2be1eba168002df7807400b796ba5a00000bd5ba0e942f5002f1c7400
def x6 : List ℕ := [579583, 524287, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q6 : List (ℕ × ℕ) := [(579583, 524288), (524287, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (127, 64), (107, 64)]
def h6 : ℕ := 0x1d1b60e81d1d3b4003a5740e9ba74016d074e85b6f016de0ae8b56d0700e9d6de003ab7db4002da00005745aaf8add007401df069ba00b56f15d00b685e2de0bc3afa7169c005b42f17de03a2dea5e0b4bc5ab54002d1d5e168e3ba14017bdb7d02da70005e02f5745ee05ebc3a5a7a002f5e774f8007e002ba7c01d5b6ba000bd6f0005741d77403ab7805a74e85ae82ba002d61f05ae82be006e8e756ad5a02fb7800e3a5a74e80b6be005ab4e82d5b40eade01eba3a3ab68000b68eade00b474a1d280383d7405bc168f54005f7d7000e9dfada15f00bcf805abcbc077bc3b8002f0dd16bd7405ae816d5740000eb7adeb68003de2ba02da0077eaa02f3816d6dd0003d756d016a80b7ba805b5683ab681d5b400eada05ab680acf47af416bb800700b55d74056dd003dab400bdd3ab6800ae9f7b68001fd7400bd696d16ad5ae005747a7ae05a5ae07743ad01780702ba1d50bd8ede982da3ffc00b4cb5d68a2d75a29d5a1695f00f568168ed74001d00b68b4742d03a72d002d5a178b41e8b6ff78002dae800016bb3d74143a755d002d52d5a005a65ae81d3ab6801d05a74ae82f7b780016ad5a07ae8015d07c3f2de15d15d02fa3d5a5a2f00b78b56a95c003ab780eade02f5ef680bded05efc2d00bcb5682d5a007fc7aa1797d07a0bcb6828e016d0b5683ab680ea80ef87bc16ba0ae8b7da03816a817aad7e05af40005ae80b4b6d0b40075745eb4b78bd6a800005a5ae816ba03de1dd0ea8000f47477c3eb68017adbc02f00ae85f68bcb7bf016d0005aae8017da2d2dee5a01d002d0380add07569d2bab680000ae8ee8b554000
def x7 : List ℕ := [438271, 131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q7 : List (ℕ × ℕ) := [(438271, 262144), (131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64)]
def h7 : ℕ := 0x1d5e1d56d8503ae59f002da1b28b366801d74003fbc0754d5ae8001d2d5a7e00fbda2f03f07000b4754b029a019a16b7c016f0b6d057680ed0b780e03e5ae87ae85516d001edf697800757b816978e016d7c01ed3a01d3ad0000066857417dae800e9b3ae036b42da0aed057680b5d07b6969680b6f015d0e85a001d74f40701da17f038179f168eadbc2fa2800e80f6d02ade01ede071c02b740add07b55d0003b42b80af95d16ba0b4e96de000016ba0ae8ae85e740b554000367c5add00b4d3e02d5e7415d0ead076e81d5bc01d5ae805745ae0003a3ae815d02ba01796f0757f501d52f1c16daa0f7a85742aa816d15780002bae805efaba0003dee80bd6b0dad014d069f05ae81d7af801d3a5ae8016f14000dd06e81e9a02de01787cf5d00bcea83aa0b56da02d2d5a0f5c0074b4b7803a00bdd02d7405af803a74b45e74df0005743ab6d7005eeead0a0b6af02d00070b6ba00b683f1ede05742d50702be1d5a0bded3a016f0e002deae802f7e2ba142d282baae802d2d0b4015d2da0f4178383d7407406d87ae80acd01d1b2ba0ee8f5d02ba1680002ba1ef747015d1d280ae8005ae81de03a3ab4d000b5d001d6d7b5d00000dd0eab5a015d159b50ead01ed0ead03a743a2ba2ba0ae805745b40e95680016ba0beba003874bd5f00eaf7e00b7b80ae83bd740b4f815d00074740e85b6ba2801782f3f53ab6838017d34016f015d5a1ed038eb802ba14bd6d016b80b78a01b2f5e06e83a5eae8f94003a5aae8382ad74000e9cbc3a57c16ad00ead3400d2db5405a7aab4abc282d755743ade070b78bdc2abe16f1416de02f2dab780070000777816da3d5743a00565340e8d16f0700007ee5ebc0b5d03abd7ada000ae87bc70e97857c0074bc53a7e001ba0e8ead74000dd0e8eab740005742f7474bc00e95f03fa000e9dd7fede01c00bc2d01d1d2d74003a7b6a8034b7a83de5516d002d53aa5e283a5bd6a85a028b6f0005ae000
def x8 : List ℕ := [131071, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q8 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64), (107, 64)]
def h8 : ℕ := 0x322ce87406d68741d36c1dd033456e806e85af8005743ee69ba00001d5a1d074e8b56f00f6f001d3ac0e9ba017ab2c282d740bc7d68dd0757ad5b78000e97ad5b6f0001d3d742fe00e0000074df02de15d0ae85741d38000acb68515b0aa58754d003740074b56af00755d00ebf05f681d2ba07bc1d5b780003a3a00bd79d3815d0574017ad3a2ba15d05aae8015d039e0eadb4005fc1f8b78a057415401c07bded2a80000e9d6ad5bc017dbc001d5bd802dae80159ab6c1cc15d07cf6f01ed7403de2f001d2ba07f6a800eadbdd6a8000b68747403a5a2ba1d5b6d00000b5ce95ad016f2be07d6d3b816d516a8001eda05b4e0afcbc015d0ae82be2f5b402db69405b694050168178ead60757d00bcead01eb33a8acce6b554eeda00ede00281e8ea9543aa5505eea0ae850b4af96d2f1eb800ae96d500017fe3beaf8003ab6da000169569d07415ba02fb68016d15680e002f5a6e81f5e0574000b57de0b6f002da2d5741ede05f6f0e9d3d000b783a5a0feda000016ba3a05bd4074ebe000f6d14bc16d14bc7742d1d6ba01680701dd7075caf8bdedaa7515a9d56ade0ae82d5b402da17bd016d001d1ed147b450017af00007f680ead6e800fcae8fc0074e9ed7c000756d3a2de15d5b4002da0ae82800ae96d00516d0b4e00005636c28746cdd000e94dabe4016b74002f5a6e81d5e17801ff0f4ae8b56fae5a05e005aa0005755b74000e9d3dae80015d0b400758ae82b5ebc5e0b5ef1ef0016d01d3a74ae801f5745af816ba02801d3a5b6801d5d05bc5a7cf5f0000e9dd5d002db40ae95d16d0e9401eda00281f575d00a015d179d16de002de0f96da0016d7c016db400e0b568563a305e74f5d002f2daf80b5f02f2dbc1680005bc169ead00e80ec747c3ab6d001f015d0ae940365b5f29d740016da002df78d280007742d01695d02da3a01f01698eb0683b43b405743a3a5006e8029616f1d5b6f00eba1ed0074ee3dae85e5aa000ee850032e8057680e97ba8005aeba0055b5680145b6d0516a801d1ba000
def x9 : List ℕ := [126943, 8191, 6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q9 : List (ℕ × ℕ) := [(126943, 65536), (8191, 4096), (6143, 4096), (383, 256), (283, 256), (127, 64), (107, 64)]
def h9 : ℕ := 0x1d60e9969d3a06e802d51d3a1d05a74f82be056ca2ba05a6681d02d768005ae815d0002cabd5d3a002bbc00ae83e0747c1d2ba15ba01f5b4bc05a3a70e9c00178eada03abe805a5b7802ba00015ad30fe80d8e874e8382f2debc05a015f016ba2ba00ee8739d000b6d003ba0dd0069d601d576800eada1ba029794e9d0eaba0edd002ba2d7405ae80006e80f56bbe1dd016f2d001deba1f05b407b42df7800b41ed57c02d5740a01402d745b6816f001d2da0b416da000ead7780074bc1d3be1f0756de00f6a81d5af81f2f003fb40000ad698b4d7f0ef0500d9c75c717abaa074015d0169a382be14ae8e80b474b7805ebc2d3ad2d2d75e070071c0015de0b68a00169d3a1d56dd00006ce6c6cd0075fda000bcfada2d5ac5e005ae9c0ead740001d57c5ab5d2a80015d5ae800ae8074bcbe801d2ba140036656e802d6e803d7401fd0e96f0016f074b41696f1680016d606d5a86d5cebb801f2db400b55d7403b781ef005755d00b4e2da1d6d000ef8179d5ee85aa005eae87ded0002b7c02d741d5b400b68b45a2838f6d2ba0077ae8000745a574002dac16b169d500dab50dab9d73a03d3aee3d3a2ba0b4eb8f781d5e0000f9cb28eaaa968b400b6b60016abae8076f03de0075d03de0f6d02f1780b785a2da15c0e805e2f2d05b5d00a2dae8053e002da5b400016ad56dd000b4d000
def x10 : List ℕ := [71881, 63463, 8191, 7933, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q10 : List (ℕ × ℕ) := [(71881, 65536), (63463, 32768), (8191, 4096), (383, 256), (107, 64)]
def h10 : ℕ := 0x123e2c0ceed052dba000ed0f5d1c0daba1d05a74ae8159a07b6f74001ed740ae800179f28006e875d0756faaa000ae9f0add7400376f00015d07c5d17d6e8001dd5e0ae8b78b5ef0002c745af6d016f16da002ba1f2f03e1d2f02d1400b40014d74000b61d5d506d6ba0bc03f5d016d55eee8a0f8e85e70000ad6d0e9d5ae800feba0005d0bc7543ab5d15d0bc005b5d02d701c037473f74b6d000d9946caa1d69c74bc0a2baee800168a0ee80dd1eba1f1d7005756fae82ba2d500005b415d0b545e015d0f81d56e802d1d17978e581b53803a7b6801d57405b42d073aaa562d154507a142d5a1685abc02d05741d0a0b54b4f9d057c3e6d6800e95d00281d5b785aa2f5740003f6da00016b341d5bc002b2c2ba1d77400074ae82ba0fa8be807de871d00005b15d502974eaba000aea856b55d05a02b5eb78287555f06e87741a76816a8015d00076d071a0159a003af815d505bdd57400076b468d038ae8eade00dd03a000b59a15d003af3ac805ed941786cca02da3802db55400
def x11 : List ℕ := [48767, 8191, 7933, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q11 : List (ℕ × ℕ) := [(48767, 32768), (8191, 4096), (7933, 4096), (383, 256), (283, 256), (107, 64)]
def h11 : ℕ := 0x6dd036c9a0029a4d0012c0ed7401d5745745745742be15d169f0000005b1eb7403a756ba00ae8755ba01d3d7403a7ae8075eba70074eb78000007468e8e9dba00074b781d1d2de016f0b682da0742f14005745e74574af80007401fdae8029a1d5ae80050f9d7aba01d2ad2d2db4001400005ba03342dacf000b6ba00eaba2be1eba05bc2db6807b695d0e9d00007fef178a00007d5f15d57c02be0ae8bd6da05bc1d2db402f0003de002dae83af6ba5b6800000b5f01f1d2ba0f97ade280016d7402f2800074d3400a7b7400bd7d00e9fd507bc016d7401d3de05a0006dd03ba756de0006e8755f02ba0006cba02be1d3a74b4015d074f6d01457429d0015d0a075d0575ef02d74000755f00f6de00003a56f81b7415d3a3a3a5aed00000036681d3af5d003e3a5e3ab78001d1d2be019a0eadb6d0001f3a1d39c02db78001edae800bed5bc5740e8002db41eba2d340016de05ee000aed005b68e5eef83be00e9da03a71c5743874380006f81ba169a057c2bb5d002daae8b6f7a00000757dae80b4e80016be2ba74001da178a0eeadbc014003742ba15d2d5743e05a745af696a80a0056f80dd16d740015de07bcea805b400057c1ba5747a756d00016ba05a75782ba1d1796ba03db6de0017ad000381dd3d2de2bb4005aae87c0b4e8b5ede0282f5e70b43bc385a0056f80dd16de00178f5d02da381da1c28b6d02d1ef00b780076d815f03740b6dae800f6aba002f5b6f57c002be015d5bc016ba0e8003ab4502fa2d56e80b5d0ea8002bab6d00178eaba057c3ebdd0b4002d5a00b682ba1405af869ba00074003db6d002dbc0bdd6816979c2f00eda03a7178001d3b6dd0017baaf8bc7002dbc1ed740f805b42800beba03aa2a80b6db402db41d797ad169d3a0f780003b472f5aaf82ba1d5005a7af817ad00b7a81d2bb5d000bcb4b407b4000b5db40037452f3aaf82ba1d5000392c06f81ba05b5de00aeaf003eb6d7400e2dbc0b403ab4502fa2be7c5ee8003ba0eabaa03e74dd0005e2f014d0b4d0074ae80001ba74eaba0006816baaf802ba1d5741edae74b6ba005a00503e5eb5d001da03b41d2801e8b6805ae8e9402ba0e9c16de000
def x12 : List ℕ := [8191, 7933, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q12 : List (ℕ × ℕ) := [(8191, 4096), (7933, 4096), (383, 256), (283, 256), (127, 64), (107, 64)]
def h12 : ℕ := 0x1d62d606cc59aa8295aa2b5aa02cc58a6e8add0b6b300068f5ba16d34000575ba000066816d0d99b0dd0690758852a68e600347bdf5ae8000006ca2c74690eb30055b7800d348016442fa60d8ad34178a007c3745768a01b1564b00e8a0b4d5f0f9d2d74a0a01d57cf78b5d0b6ad0f680e9415d0f400003a057c0e8aed8e940bcadd01da0eaba05ab6816f1780003a75a2fa002ba0f816d5bc0bc0161d2d5154003a535f0057680ab4d968acacc1b2a96d0aae816a8a00eacad8e0567743a0b7803d1d1eb70af815d0b6f702db45a0005b5680e8b542b53ab61d0bc169f2aba0074028e74002dbc0f6da01c15d0f9e8015d07cf5d5ae80003ffdd00015d06680e8007407799a0e9eda05ae855ea00003b55d0e07000c9992d10dc193163aa29ba002581275c14cba02d1ba16d602b7c016b366036dd003eb557b81d9d3169d1ce968b56ba007b5d0000757aba0ead7400074d02ba17bbaae8e8ead0e0000f8b5d0b4e8e8017ad7b6f1fade281e80005ae8b55d16f0005747b55d0ae9d03a3a1d3a800005a3a5b416f005a7b4ea80000056dd002b342dae800b5d3aaf8003343d7c05756fb5d16ad00000add05ae816a8003b7c16d740017978b57abe0016de0000012275c431ba02e837c0f865ad80e9b336602dac0fad53aa00adf036e80d3a74eead747c00000143e15ba03742dae8016d757df680000756fb695d0000000d9d70a6e8195aa0dd3ab4d00015ad616de02dbc00b556ad740e05ae805b58e8e8a0003a0574b7802dbca1d2be050016ad6c0bdad00cd16de000e9b33aa05b6be002d63d55bc5e01599d51dd178b45a5aa55003ef785ae8016f0f8005b6d740007add03fae8001d5745e74b4a00503667542b3415f057415d3a5ad8005aae83ab680b4e003aae87ae80740005beba0057c5ab5d00bc74eeadb4000b5d02de1594001d0dd03a7016d02da2d5bc2d00007aaae9da00edd000b4365a2d36e80ae8002d74016d0ae85742da3d000b5d0ae85ae81c002be16aba00b5d000e96ba05b42d00075d01fe0bdf075402f74014d056362d0f42ba001d2ba077c038574dd017dbce8e940e97b8500ae940705742ba15d0b6874e003a5ad9a002de2d5742db40015ba050747c001de0ebd74003e3de17956d74001680006eb3400eb7c01b7416ad5e0f5d00074000
def x13 : List ℕ := [6143, 3967, 383, 283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q13 : List (ℕ × ℕ) := [(6143, 4096), (3967, 2048), (383, 256), (283, 256), (127, 64), (107, 64)]
def h13 : ℕ := 0x1ba0249601b6dd000ad993b0024832561b3a2969d3a0bc001aae86d683aa7cf800659d01b3a179d374002c74e2df5d0005eacd0fbfa001f1d5bc015da001edbc0b68bd6d057416ba5bd680038000367457c02d740eeb8f56bf1ed000ee80ae87c16f01d2f0b45b45ae2d500f6a80b4b5c5ae2d007bcb78aef85b782de0005a74b68fd5d14d0016d16ad5ab4016d0ead0179fad507eb54517aa81ed70f578e3d5e28eb4003ab6bdbc002ba70e9c0b7800567577816d5ae800e968eada0005bc5502da0dd00e95f00ae801d2f5e0eaf075680bd7da01d51ed168a05e0000001962c06ce83aa7cf8074db05740e9b5ae8007d5d3a00059e82ca755ba007545aa02db782daa017bd00b55d57407a7cb450074ace2d3ada2805000b0b28b7bd00b458d94367574500a00ead3aa6800ea9f3e0363a50e94ebba03ba50056dba002ba0169dee8038b6d02f7400b78e8000e9d0eabe00b4b0a2db41d0f9c01eab2d50bc5b40a0bef01d2d7402801b29614163428d5b5802be05741d5743a5b4003aae874b7800e8e9782f178a005ef68168b400e95d16af5b4005e57400b685a756807b400e94dbb516a9f5bc16f001ede0b5d00f80e0acea85aab4745a017978a0bef01d5b4b69c0b4aeabe875e1eda01c2dae80ebdd05e28bc0eab5d00b5d00ee8000a1d2bab6da003a5a71c0701dd066806e8aae8f54002d57c1d3a74f5d00003fae82ba015f074a2d0036757c57416a816d15d0179680bc16d15f016be05743a74b78000e0077419a01962aba3d50006ccae874dd00755d000e95d03a776873aaf8e80003f15aba61680b45741d2d3ab78001d0e850ea803ba70f685bebe005b7fb68003fe00e0b474e807acc56d406ca076f05aeada000aae85ef803a1d2d168003da62b356681ba0a03655a3a1d001dbc16de00ab78005a56d80ae874f8ae8500b416de05b5d382ba00002ccd0d90c9d30012c3ab682d1b3a06d686c341d2ba0b7da00f95d3df5c7aabd400000000d8e83a53ab6d15d0000e969d001b5340e9074321d3af83ba755d00009a00eb740001a5e2db40e9d05bc5e000ae8eeb82d5aafd0075403d2ad3a9dad73abd7145bcae801eda155c7074741c00d995d15d057405a7c69d7400755d0016ad7b6a803aa02d0b4cbd69c0bce8bcf816a8740168eaf0b400e95d07743a51d39a2db40e9680001795d0b6f0501686cd8ae8169685b40e95c50e800d95785b45aa683a2d00b4036c0dad03ba16b3401da01db4000
def x14 : List ℕ := [283, 127, 107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q14 : List (ℕ × ℕ) := [(283, 256), (127, 64), (107, 64), (31, 16)]
def h14 : ℕ := 0x24586c7660d689090e2d3e050e9555a82e8514169d0eb4f71add002f2e802dd00cba0add0b5d740015b74179aae80017adafed005ae815d0ae8001ba2bae0bed740073a0000000248516e8051f32e8065b00e4d2d74000a680166807457cb414012c5af80f96baadf000754ba0768a03ae80074d9b325a02ba0f869ed5016801cd0340243a3d755d000e87546c2da154143747b5d003aa154000155b330dd701ba0be01b34574036582ba0e9ba03a743a6e82ba2de2bab5d0beba01780015f0b6adb403ba516a8000001d6e802dbd6b9d179d280000ee9d3ab78003a74745e574001eba03a5bc02dae817bde2be2f7000b4bdeba00bd6d05745e7405ae00002bae801d3adabd7a82de003a03ae2d0000191ad5191b8dd1eb34003dbc0fa9a1d5740001f0d9a03ba36eb00b6d02d3fb5f0014d05b401d5f0005b45abcea801d57c5b780b7800e9eba015d0bdfd00716ba03a716a80be8b5d00f68e2f2f2f5b4500eaf15d0ae87474b40005b45aae80017aba16af005eb685a00b4fdd37400380037c0778ea8000642c15d015d2b740dd16d740005759a016dfc0f8e96d00b405b785a0007db7400b5f01d5745e74016f17aba000574574775ede0016aba1ef0b402d745a74016ba05741d1d3ba742d1568001696d1d01f80003e77c0ae85ae8016b82d7438b5ef0000a6b3400eba05bcdd0b5d0002db4d002816bae807c03e743baae805ae1d73a0005b5ba00756d7402de2ba1c00756da015403a3a0e94be140015d5aea974000ead2e8036ba017d7405bedb4002db4005bc000dd0f7dae801c16de0bce869b601d5f5d000e8016db680002db6d00002ba52e81da1d75f002f5745b6816800007b55d00b6d16d16f0e8f9d2ba14d0b68b40003f7c000ae80b5d01e9a1df0000ae82da2f57415d00074a1d00381d35d001f75ef00385af83e2ba001f2f2d740add01f3f7a0002f29a16d07e000ed00074ebba3a7b40ae85a741d0000b5d7c003741d00743a0e80015d0b6f03a643aa16da05a7a74b6801d2d05002be15aba1c28743c3a07d9a00056ed00d1d700e8dabae80179da2807b4d005b781405b4000
def x15 : List ℕ := [1531, 431, 383, 283, 191, 127, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q15 : List (ℕ × ℕ) := [(1531, 1024), (431, 256), (283, 256), (191, 128), (127, 64), (31, 16)]
def h15 : ℕ := 0xb6d2cd005a76f3e741e960bd6b7405a016f17ad64803aed8e8f55d0003a1d33ba0ee875b42ba7780003d3ae0eaba03d7416df6800b5dc1d2de0574005a0000003ae80cb05a565d01681d2da6803ab6db40003a002d3b56805b68169a0bd6d05e75d038bd6d740000013436e803aadd01d7c0516ba000168e8bd69f5b6ba0000b5b02ba17fa2d0016ba02ba1d5b680057474fdd028ee850016abaa5a3e16f000ee9d074741d00bd6f02f5bc17800007578b69e9782f000eb3405eae85b407f7968b4000af96ba02d74000b69d2f7e00b4bc15f0000747ceab740000d2ba16f0b68b682f2f7b405742da1c0007ef80eadb430000ae85ae85b400363e04b0000d9b0dd15ba02db40fad574574000e9d5e0ae874e874b5d01696bd768000000b5b34016ba0757ad7015f16bf1682be1e874b40015d064b076eabaae80000cba0778b6d17bd7468002d5700056e81d56c3ba17968b6be00001d5745ae0b6da016f0b474a001f5ae81dd0ea87a00e8af8f783d74b685bc02ba1da0280a03a5bc0ebf02f3a7ae80f8e801781ed002d73a16ba000bdfde028bc5516bb740005e3745bc05b43a1e82d5a39d2d000744d0cd565d0000add03af81d56e80dd16da0000668ae9ba2daf78000b5f03a74ae80b4003a75ebbc0057c5a6e8b6f0ae85003af81796da003d003a756db4003aaeba00575d00ae96a82f501eba81f7ee96a8a01d740b78287eba0066807cbc705a00ae8af8b6bd06682d74b4015d0000eb9d02b740aa7401f1da16a81d74074b6d02d00bd7838b6ade00e8e96ba0051685a07a02bf5d3d0016b740eba0b405b6d14140afbe03e5a02d741d7a003ae815d75d00000768a7470f6a8b6ba1d5bc0028ae2f5740ae850e800eada034747401d2da05a3a740bcea87b45e00ae87c2d1dd380ae8b56da005e00e9eba0179d16f6e80016bdb680145aae80b47400b685a1d0a2d740b47743aa050e8eba07a0f545501ba2baae800e8e8e945a0ae87e00e9f8b4b6d00b6802d72d6e8003a7705ee2da2a82b7437405a755d15d07403ab400778778074abf8074742f17d015f05b40a0ee8a740ae8b68281d3a29a0740574dd0000000
def x16 : List ℕ := [24571, 16381, 12241, 8191, 6143, 6121, 3061, 2971, 1531, 761, 743, 383, 283, 191, 127, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q16 : List (ℕ × ℕ) := [(24571, 16384), (16381, 8192), (12241, 8192), (2971, 2048), (761, 512), (283, 256), (191, 128)]
def h16 : ℕ := 0x3aa36e82df5d000db7403743aae8755be0000197416baf5da00001f5add0056e803743db416d7403a3a76e8016bdb400e00bc6e85b5c03742ba70168e8a1f00eaf7ae80000f6b3407af8074b79d01d179d502ba16ad50000056e8034b780eadbc01eda05745741796b8bce8003d574000e16de74016ba3d7415d179efe3d50000b68b4e9dd574000bd6ba015d0ae8b785abcb45abc001781d02f7b5d001d0000016780cf0b5ba01ba1ba1d5af800016dae802da680ae87ceaba00755f03a756de0074e8ae85eb6db40075743aa2d55000034b5d00bcb55d0000003b5d00b5d03aaf82d3aaef005a6e8ae9c03add005b416b74000000d3ab5d002b740e9d5ae801d5740ae8ae85743d74002ba17aba01c0057c5743ab5d00179d5bc03ab681ede0b78b6a800bd6be0179f3d740074b680168f9c3e516f5b4eada0003a0005b5d00756ba0756de2f7005bc002da15d0b6d02d2d5bc002f02ba16ba00169a02f2db6802f2f7bc00057c0b5d179d3f740005a7bc16adb4016da2f3aaf8002da0002d7ae800b7802d7402dbeba0001da0e8bd5c015d0ebdbc005740dd07b4b68074b682f5a00fd43a5500e9d6ada05b402d3de03ab6816a8e000f5d0ae857c2de2f5ae81dfbc05eae80f7ada000000178ead7400bd5d3ae74ae82de2da2ff5d0000000ae857415d5bc0179d2d505bc50ae83a03de002ba06e82f3a5ae0b6f0142ba1eba00000002ba0f9d15d0b5f0ae87bc3a7e3de000000f5d05ae80e9c03a1d5b68005ae807457c00745bc36d43deae8016aa803a5eb568016ba02ba07a0007787515d057cbcbc16f3a5f40000745eae801d00b683a5b56f000af85b5d00e9c015d1eff780028edd00b6805b681696ade00006e874add0037c00bd9a0037416ba0b785f6aba03e3a1c00015d0756de001d1d002dae801d3d740b5f00ae802de178b7bb8000cd00575d00ee81d5bd69d5740001eda05745bc16f15f0016abe1ede2f07b4382802803a5e7474f68001d3d05eed000ae8bc74b6d501f96d02f0015d0b5780bcb56947e2ba3db405b42f3a0005b416f16b8b68a1e8007d5d03e5b401ed2da002b39d1d1dd1d003657406683a00f4b43ba074b45a0b4074ab42d1680ee8e8168a0b45e50016f5e002f3a1d5ae800742ba16d0f68702d1c0005aae8bcdf001ba178b6f02ba003e5a1d074feda0015d1d2ba000280
def x17 : List ℕ := [16381, 12241, 8191, 6143, 6121, 3061, 2971, 1531, 761, 743, 383, 283, 191, 127, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q17 : List (ℕ × ℕ) := [(16381, 8192), (12241, 8192), (6143, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)]
def h17 : ℕ := 0x15d03d7438add071ba16d3343ab5d00015ba0ae86e8756f001d5ae805a74f69ef02d5003a3e3be1f5b685342da2d0002d50b407b78000aebd6e8002f57429a0f8eaba05ef5d2be2f3ab5d0001ed340168eada00b6d02ba1428f540001ba07c1d0e00b7dbc0057416bae801794000aead74001d5ae802d5b5f00169f8b68b682da05abc1e9c574005b45005ae80695d02d7b40b55d077c1d5017bba03ab782f705eeabc0015d0b4e9f0178eaba015d0b45742d7402de0007c5b417a803db42de002d74074f7816abaf5d000b7ba016ba05ebc2d2d2d05a5bc5bc003de2d1d5b400bd5d02f7a147b45a007ee80b5451ed168ee00bc6c743a5e2b7405ef81d7ae83be16a8003a7ef805e3eb6f002be0e9428000ee8ee87477eba0017af2be0e96800016bda05a5eb402d1d3a05e7c2da00b5f85bc5bc0fdc16bda075c38f68a05aa01d0e9dfae8002f5a5e7b400002f2ba17979d502da2f50000002be165a3a5ef6801d5b45bc00000e8dd0a683a5743aae800756de00a000347742d740756d03aba0ae8b54015d0b782f5a01edb402db40000f5d03af5f005af5f00178eadb6aba77800000e9edf7805ef7815d0000e9d5f001edf6be003d741ab6800ead169d2f2d5070002d340387b6de016aba03a005505743e7e2b1d50fb8e8fabab68001d5b68005e2db416d015d0740b4b545aa003ab780005b43da168b403a7ef80fdf05ab41d1d0017da0e17805742f503a000dd0dd2deb6bb4001400a5ab7401ba2d7402f7c0e9d5b40000003b6e81bae800cbe00754add01ba16de0179f1d7bd5d02f5ae805b45ab7800005ae81fde000bc574f5f003db680b6d077ae8756f000003a5bc15d17b80003a3a5741d5bc01d5b7801d2f0740a0ae8755f00755d05745aa01680ae8ae81d5bc03d6e805ae82b741ed3ab78000ae8bceaf74000bd5d16dbc0057c5b6d5007b5780bc005bc5743efdf000b5ede01d2d7c03f7015d168eabe005e5ee2f702ba15d0bc02b83a5e002ba2dae801ed3ab6f000b68b55c05bc15d00b6db400bd45b6801edb57801545b681fd6e800005b5d0eada02da2d00bdedf6de00015d0bd6d001d00ae9ceae80002ba2ba1d501d0b6af2da0000
def x18 : List ℕ := [6121, 3061, 2971, 1531, 761, 743, 383, 283, 191, 127, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q18 : List (ℕ × ℕ) := [(6121, 4096), (2971, 2048), (761, 512), (283, 256), (191, 128)]
def h18 : ℕ := 0x3add0e9956001bafdf05bc1795b6e80b5d3a2ba140005e1f361ba2b741c0077000036e81f16ba01f19a5658a005e347580d9be2d6dd000374ba0004d034db0eab74000dba06e8f5ba02d7c15ba0755d074ae816bdf5d0b4ee85aa0000e9785aa00000075d01d3e756be000af8756f05bc56e81dbc16d7bc05aea0001ba1d575d001eba0af8b78b4b78700576d015d1d5bc00b4e0b6f0b78ae85e005bc38b78ae85b400000e9d3aaf802ba3d740e95d57c005741695d03a05a3a5a0a0ae85bcb55d000001d3a6eaba000af8bd6ba005b56f00b4af82d74005a5aa2d5b40b55edb55d015d002800b4e97db40016f05f7801696a800eeba016db5d001697ad50b4016d0b7be005a016da02ba0e2ba0e5aee800001741d5af82b6e80755ba0bd6f16ba05f6d16bdb680bed00b402ba0000000dd5bc01d3a7bef003bc2df45a01d2da2d5e3a7b680015f0b782ba07402de2f0a1d1f002de2f3a05742d5b6800f802f0000695dbc00b7de02df45f7f0001f2ba1e8b69d0002dbd6d740003a5ae5bc00f4000df0b6b74005756d007d6f15ba075d05b4000faba2ba169dd2800b6f02d5ae80b40006b7403d7682d02da1d001edae802db68bcb5c017f7c01696b8f6ba1eda070000e96f05abce9c0b474b680a0b6db680057c0f6f00e8b569d03a50bcae801d2d6d8007474ae80ae8774000fa8b4e85a55a7005ae80b54001ede1ede00b6da0b782da002d7405b416a803db682de2f002de2d15d00005b5d003a2d740b4016945003b3431f3d6e80add0774f8cd0b5d03be1eda00000052e83bc778b7874000005aeabab4002de074755d2d57400002da387bdd6d0168d95d1681df00756d02d51681d3a2bde3a8fd5ed0eb9d2ada28a000a0b4f7b8aeaba003e05ebc2de0bc0ea9eba038741d000000
def x19 : List ℕ := [743, 383, 283, 191, 127, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q19 : List (ℕ × ℕ) := [(743, 512), (383, 256), (283, 256), (191, 128), (127, 64)]
def h19 : ℕ := 0x912092092064886c8019332124511049b21b60a02e875badd0e9d57c0000000e934016aa9911b1d16dd000cb66800e1919b515b341eba3a5aeaba00003eae80b6ba02b7406e83a75f07755d16bfbc00000b5d7400756be0b4d875df36b4001db1d702d2da2ba01c000aef03ab5d01d5f6f0015d000e8f5d01f0e95d16bda01ed17968b56f000bcbc57417ada0b79b296f17800fba96f1680017bd0b5455a05b45a2a8b474a1d28b45700003b781d5d0f5d075b686d681edef80b685740074aa0a000000b6d01be1eba2d5eae85bc5a00017d756dbc0000f9d16ba02dbc000b5d01f7b78a00eada00056dba006e8ae8f5d07ae817801d3a74e0b5d00f83ab68000bed03a1ed74740282da000534b6b740015f0b6d7c006e85b6ba000eada16bab7800ae85bef0000b7aba015ba2d74001a3740b6d03a000015d37c5f5d0002b343a755f000755f3aae8001edb405ae80e8f83aeead74000ae83a7016ba0016be07b680740ae85b5f002d0006e83e5a574282db7803a5f6800074b4e816dbc016d003d7c000eadb4179d2f00140b6d7400b4ba02b740ead7417b05017ad756800ebba75400016d7405747b683d505b7801d740741d168075eba037400ae836c16ba05a00b7b0505a07ee8745bc01eba0005b6ba006dd03745b5d00bfdf6d00140016de0af8b4e83e00fbdb415f00b5d0001d1d3b402dae801c9a0b4e80068eada000161b53ae7400346e80000015bb40b69a0346e8002d1af7b74002b7417ba0ae8755de029740ef0dd5b7801d5bc0a000001b5d00003742be3b5d00ea0000
def x20 : List ℕ := [107, 71, 31, 17, 19, 617, 43, 5, 103, 11, 13, 7, 257, 398581]
def q20 : List (ℕ × ℕ) := [(107, 64), (71, 64), (31, 16)]
def h20 : ℕ := 0x4891203636263a00484c8a243620cd99ad506ddadd3400005575d1baae834685eb78001d740e8ae856e800ee83a6e8e0126814ba0aeade01d3a5740e95d02d1d00001add014ba0b55d02de005aa0b5d02da17bdb400ea9d3e0ae86e815f057400f78af80febe1680b69740007ae81d55d05e00075dd16d168033415d0a2d7a7ac960b6b340add0140007c00e96b05bc02da00eadae800740074eb5d016f0eada01ea80005ab6be007ae815c03a74ea815b002bacd00575f016f70f803aadf01eba15d0005632c1a05a6d4ea80ae85b42d05a0f6874500000000c8b314a5b032d81ba1d742babcb179d57401d707aa0000000a5a5f003b2c550d9a9294a8e82da05bc00ae96b3400756de2d29b3f0b40001d1d0cb0e9d3a007681af80ffae8005b47dc0acae8e8740574003d7c5bc5eae8757c00016d3a07e16adb402de0075bc005b780b69d02f07557d1e815d57400075b780000dba05b569f2d740005a0b6f01d0016ad537457405e76802b5740bc5f6a851d4e802d51f1d3a1d0e0af943ac03e15d5016817f636014da9b2a8b57801d01db40aad4cb4c0bc01b1d6b3aa005b68d8e0000a686e87b7803ebcdba03ae816b63a6f800002bae816de2f5b6f00b6f02da000e95f02de0e945ae800b783a5168002ba3a5a074b5d002be70016d5650003a0363a0077817457456dd00dba0fdbe2d747b6db4000000003474eab6e800003a51a174048d9457437c1df5d003ea2daf8e002d00074a6d7400736f00ed3405b6ba5af780003e557680003bc3bef02db4005aa00edf402d503ab569a007ab6f34001ed57405740b6f001b2d16abe034b5d0ead002d01ef0b474b5f00d8ef0e2f740b685bc05e00b6d0002db6f002d747b4e8000b685e2d3ba03ea55a555e5a2ba035c0dad05b401d3a1cd056f43a7407b45a003a7680bf8e2ad50a00e02d3a74a68b5d0000ae857c56e85015ba017bdaf5ba0005006685ae802b61696d5afdd000b402d7b6815d005b42ad52aaa82d1d2f00005b6850eb602d2f75b40015d0b4505343347574501da1557874bc016fa3d05005aae8162c5acd74005afdee00014ba074d028000
def h21 : ℕ := 0x48902444888191204844c8880122222112212091044c12120889048821209110489042448209150448246200489046c412220aa993208c9903262a812612619b16186c4481848c1226c3a865824583922c0126c530d892092009120909209206c048db0dd036000931236c8186e8075d5b4b74000003a0e892240c9320032248a02dba00746c1231b1b3a06ce9d003663a741da1b5b782db4003b6ba00f5d14d1b74007b5d505ae968070ae0f5d1eb6e80015d0add0aeabe002be16dbc02da0a2ba1ef0003a0000074edbc016ba1dd1ba1d5bc005ae80eabb6d000b5ddb5eba00ae95d3a00f8bc700f7857c0b68f7daee800bea802df6bf002da000001de2a801ba15d179ba2dbc0006dd03b57ad5ae80003ab6f05741f2ba0b56af0000f6dbc01c0ae9681d07c281d7c0b428000015ba1697da758574a000ed1c0ed1540006568a36cb6e80001579d0ef16db42da00b4e86dd00ba0a68757837c16f169d3e03ab5d00bede5e5b45005b5d000a0077c5742d740f680003a6f82be2d5e0e802f7c3db45ee0b7b802de0b400066815f0b5ebaae8001f2d3a57400b54005bc74ae81d57475403be51402be1c5e3a716d0000500ad85b0b581d374001a5090e8695d0015d15d02d649a000756d0006caa6ce8ef80016802da0e85a56c3a2ba1f01e9dd0ae8a3da38015d0e8e940755d015d02db6d000740bd41faba074b782de7c005740e8363be0074e8755ba0057416d1787540b545a0ea9ef000b5d016f039a02d52d0ea9c71dd0eaf02f0b6d02de002de01ed7a05aa2baa7aae80001b60e800596800000

set_option maxRecDepth 4096 in
private theorem c0 : (search [] 55 71569 1 71569 [398581] q0 (succProd x0) x0.prod none h0).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c1 : (search [] 40 8918562 1 8918562 [] q1 (succProd x1) x1.prod none h1).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c2 : (search [(x1.prod, 8918562, succProd x1, [], q1)] 48 1697730 1 1697730 [] q2 (succProd x2) x2.prod none h2).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c3 : (search [(x2.prod, 1697730, succProd x2, [], q2)] 49 648167 1 648167 [] q3 (succProd x3) x3.prod none h3).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c4 : (search [] 42 2031104 1 2031104 [] q4 (succProd x4) x4.prod none h4).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c5 : (search [(x4.prod, 2031104, succProd x4, [], q4)] 54 1048448 1 1048448 [] q5 (succProd x5) x5.prod none h5).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c6 : (search [(x5.prod, 1048448, succProd x5, [], q5)] 52 579584 1 579584 [] q6 (succProd x6) x6.prod none h6).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c7 : (search [(x3.prod, 648167, succProd x3, [], q3)] 50 438272 1 438272 [] q7 (succProd x7) x7.prod none h7).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c8 : (search [(x7.prod, 438272, succProd x7, [], q7), (x6.prod, 579584, succProd x6, [], q6)] 59 174464 1 174464 [398581] q8 (succProd x8) x8.prod none h8).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c9 : (search [] 48 182357 1 182357 [398581] q9 (succProd x9) x9.prod none h9).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c10 : (search [] 45 71882 1 71882 [398581] q10 (succProd x10) x10.prod none h10).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c11 : (search [] 52 48768 1 48768 [398581] q11 (succProd x11) x11.prod none h11).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c12 : (search [(x11.prod, 48768, succProd x11, [398581], q11), (x10.prod, 71882, succProd x10, [398581], q10)] 57 39929 1 39929 [398581] q12 (succProd x12) x12.prod none h12).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c13 : (search [(x8.prod, 174464, succProd x8, [398581], q8), (x9.prod, 182357, succProd x9, [398581], q9)] 58 7383 1 7383 [398581] q13 (succProd x13) x13.prod none h13).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c14 : (search [(x13.prod, 7383, succProd x13, [398581], q13), (x12.prod, 39929, succProd x12, [398581], q12)] 64 317 1 317 [617, 398581] q14 (succProd x14) x14.prod none h14).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c15 : (search [] 60 1532 1 1532 [398581] q15 (succProd x15) x15.prod none h15).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c16 : (search [] 63 40392 1 40392 [398581] q16 (succProd x16) x16.prod none h16).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c17 : (search [(x16.prod, 40392, succProd x16, [398581], q16)] 65 16382 1 16382 [398581] q17 (succProd x17) x17.prod none h17).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c18 : (search [(x17.prod, 16382, succProd x17, [398581], q17)] 69 6122 1 6122 [398581] q18 (succProd x18) x18.prod none h18).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c19 : (search [(x18.prod, 6122, succProd x18, [398581], q18)] 76 744 1 744 [398581] q19 (succProd x19) x19.prod none h19).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c20 : (search [(x14.prod, 317, succProd x14, [617, 398581], q14), (x0.prod, 71569, succProd x0, [398581], q0)] 78 108 1 108 [617, 257, 398581] q20 (succProd x20) x20.prod none h20).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c21 : (search [(x20.prod, 108, succProd x20, [617, 257, 398581], q20), (x19.prod, 744, succProd x19, [398581], q19), (x15.prod, 1532, succProd x15, [398581], q15)] 81 72 1 72 (keepGe 72 xRoot) qRoot (succProd xRoot) xRoot.prod none h21).isSome = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 72 (keepGe 72 xRoot) qRoot (succProd xRoot) xRoot.prod → False := by
  have d0 : ∀ X, Inv P X 71569 [398581] q0 (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c0
  have d1 : ∀ X, Inv P X 8918562 [] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c1
  have d2 : ∀ X, Inv P X 1697730 [] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d1
      ) _ _ _ _ _ _ _ c2
  have d3 : ∀ X, Inv P X 648167 [] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d2
      ) _ _ _ _ _ _ _ c3
  have d4 : ∀ X, Inv P X 2031104 [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c4
  have d5 : ∀ X, Inv P X 1048448 [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d4
      ) _ _ _ _ _ _ _ c5
  have d6 : ∀ X, Inv P X 579584 [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      ) _ _ _ _ _ _ _ c6
  have d7 : ∀ X, Inv P X 438272 [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d3
      ) _ _ _ _ _ _ _ c7
  have d8 : ∀ X, Inv P X 174464 [398581] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      · exact d6
      ) _ _ _ _ _ _ _ c8
  have d9 : ∀ X, Inv P X 182357 [398581] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c9
  have d10 : ∀ X, Inv P X 71882 [398581] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c10
  have d11 : ∀ X, Inv P X 48768 [398581] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c11
  have d12 : ∀ X, Inv P X 39929 [398581] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d11
      · exact d10
      ) _ _ _ _ _ _ _ c12
  have d13 : ∀ X, Inv P X 7383 [398581] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d8
      · exact d9
      ) _ _ _ _ _ _ _ c13
  have d14 : ∀ X, Inv P X 317 [617, 398581] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d13
      · exact d12
      ) _ _ _ _ _ _ _ c14
  have d15 : ∀ X, Inv P X 1532 [398581] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c15
  have d16 : ∀ X, Inv P X 40392 [398581] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c16
  have d17 : ∀ X, Inv P X 16382 [398581] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d16
      ) _ _ _ _ _ _ _ c17
  have d18 : ∀ X, Inv P X 6122 [398581] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d17
      ) _ _ _ _ _ _ _ c18
  have d19 : ∀ X, Inv P X 744 [398581] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d18
      ) _ _ _ _ _ _ _ c19
  have d20 : ∀ X, Inv P X 108 [617, 257, 398581] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d14
      · exact d0
      ) _ _ _ _ _ _ _ c20
  have d21 : ∀ X, Inv P X 72 (keepGe 72 xRoot) qRoot (succProd xRoot) xRoot.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d20
      · exact d19
      · exact d15
      ) _ _ _ _ _ _ _ c21
  exact d21

set_option maxHeartbeats 1200000 in
theorem step_from_certificate
    (hRoot : ∀ {m : ℕ} {P : Finset ℕ} (_C : Ctx P m), ∀ X, Inv P X 72 (keepGe 72 xRoot) qRoot (succProd xRoot) xRoot.prod → False) :
    ∀ n : ℕ, (¬ 47 ∣ n) → (¬ 53 ∣ n) → (¬ 61 ∣ n) → (71 ∣ n) → Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    padicValNat 2 n ≤ 63 := by
  intro n absent47 absent53 absent61 hPos71 h hS he hcls _ _ _ cTarget cForbidden
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge this)) hpos
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hTargetP : 31 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, cTarget, h.2.ne'⟩⟩, by decide⟩
  have hForbiddenP : 23 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => cForbidden (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  have hPosP71 : 71 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, hPos71, h.2.ne'⟩⟩, by decide⟩
  generalize hOrigSet : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hTargetP hForbiddenP hPosP71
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
  have hAbsent61 : 61 ∉ P := fun hp => absent61 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hEqSet ▸ hp)).1))
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      forbidden23 := hForbiddenP
      forbidden47 := hAbsent47
      forbidden53 := hAbsent53
      forbidden61 := hAbsent61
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
  refine hRoot C xRoot (inv_root_ext C (J := 42) (fun x hx => ?_) (by decide) ?_ (by decide) ?_ (by norm_num) (by decide) (by decide) (by decide) ?_)
  · simp only [xRoot, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro e he
    simp only [qRoot, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide, 6, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by decide, 4, by norm_num, by norm_num, by norm_num⟩
  · intro c hc
    have hmem : c ∈ ([71, 31] : List ℕ) := by
      have : opens xRoot = [71, 31] := by decide
      rw [this] at hc
      exact hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨(71, 64), by decide, rfl⟩
    · exact ⟨(31, 16), by decide, rfl⟩
  · intro p hp hpJ hpN
    have hpp := (hP p hp).1
    interval_cases p
    all_goals first
      | exact absurd hpp (by decide)
      | (simp [xRoot]; done)
      | exact absurd hp hAbsent47
      | exact absurd hp hAbsent53
      | exact absurd hp hAbsent61
      | exact False.elim ((by norm_num : (59 : ℕ) ≠ 19) (C.s3 5 (by norm_num) (by norm_num) (by norm_num) 59 hp 19 h19P (by norm_num) (by norm_num)))
      | exact False.elim ((by norm_num : (67 : ℕ) ≠ 398581) (C.s3 17 (by norm_num) (by norm_num) (by norm_num) 67 hp 398581 h398581P (by norm_num) (by norm_num)))

end OMA.P_Erdos1052_SIB1_H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H4 := by
  refine ⟨63, ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther hArg0 hArg1 hArg2 hArg3
  exact OMA.P_Erdos1052_SIB1_H4.step_from_certificate OMA.P_Erdos1052_SIB1_H4.root_false n
    hArg0 hArg1 hArg2 hArg3
    hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther
