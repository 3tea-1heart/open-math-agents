import OMAReductions.R_oeis_a340708_R1

-- Step oeis-a340708.R1.H1: hypothesis H1 of reduction oeis-a340708.R1
-- Credit: @YaYaYaYaDenia
-- H1 := ∀ d ∈ Denominators 19, d ≤ 22233

/-!
# A340708. Upper bound for 19 unit resistors

This is a specialization of the accepted R2 proofs to the first upper bound of
Air-crypto's R1. The underlying method, its Lean development and the search
data are due to AJ Ghergich (ajghergich, math-is-hard project, with Claude
Fable 5.2) and grigiq. The public source files are identified at each section.

We share one graph library between the two certificate types. For 19 edges
the deletion and contraction bounds leave just one exceptional degree list.
Only that list needs the finer check on the denominator of the voltage drop.
The degree trie is rebuilt for 19 edges. It needs 7545 entries and only
16 simple-graph classes. The nonexceptional simple graphs have at most
22223 spanning trees under the recomputed bounds. The kernel verifies
the table and all retained graph certificates from their definitions.
-/

-- Graph and circuit lemmas, enumeration checker and the exceptional class, by ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d5e326dab61a8bd00825e02e10b638c80c49f68/proofs/oeis-a340708.R2.H3.lean#L18-L3921 (via LTS Wiki)

namespace A340708F.Enum

/- The high part of a hint describes a permutation. Repeated permutations
are stored once in 72-bit slots, ranked by frequency. Each hint carries its
index in 4, 8 or 12 bits and a skip count in 5 or 13 bits, low bits first.
The decoded list is ordinary input to ckG. No correctness assumption about
the encoder or dictionary enters the proof. -/
def perm19 (i : Nat) : Nat :=
  bif Nat.blt i 273 then (bif Nat.blt i 136 then (bif Nat.blt i 68 then (bif Nat.blt i 34 then (bif Nat.blt i 17 then (Nat.mod (Nat.shiftRight 1316428487646068935038359722931584753443091603240552366350906429113539985715181933128628610154218700069924753642897720728049548119703079826478945518207599236210062533089442466408341618038366320334993696725722405067998683678366411662386716210537209354787920272997748659088988766489228054063380525263102402792406196359781766756339547769874626472990212163 (Nat.mul 72 (Nat.sub i 0))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 5077303181906306766739546941826659507119243884938916367820212566785487755505584864897098917005464438587278208495871186142130597259997310688000297379242318121041765601587086928443171604985619122052900269284017665195307000660871558541565244298459723717193634283916135233223665171384107093671897092264016023773960364113598316165433921244909938398483472 (Nat.mul 72 (Nat.sub i 17))) 4722366482869645213696))
    else (bif Nat.blt i 51 then (Nat.mod (Nat.shiftRight 2116134324960058674246182831327952043203228119436578306132353296748034465247725760070721835384413565944061854068810567719694310266332777568770733839161946800333345614907062090080539196267951240892175530613747887522162202091396775408986098057897421494088220329096506762815353365350050248092985767355895828647160886785011292036120551722420616853134022706 (Nat.mul 72 (Nat.sub i 34))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 2118214184094815511436855049421999785574221922019899813691759854602130397242776551347641380392401053577165404728449173969665917984339859425999957364162950563703494986657292091520766653454297342214324724492586899339196021069770702536080158460670312022604273969466714165845778453707337374930817358862178003461834327677503106603700403508899327201465811728 (Nat.mul 72 (Nat.sub i 51))) 4722366482869645213696)))
    else (bif Nat.blt i 102 then (bif Nat.blt i 85 then (Nat.mod (Nat.shiftRight 44540789895912107191803651188833479559438831397311934682696536516553744673527739002464028244699624375024749216626880827192386046911451640020694794410374288553321098511505001476109606772012777127518034237850368052936146055807315336461285222157415677845389869603823272180909392809273193304086290653290092406947437880473647883900817807668906662871530369440751888 (Nat.mul 72 (Nat.sub i 68))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 1319425931693218441442827972912495679100336558244764628850626974446340412236406206339358419009251934343010009503673452303610810266324375159252105670637254950832985010550845446516847547754975808282657644742736060049610308322960046682748131101513690749793681750096989067575294632012192806997512440157246832210628076794291754874297235428162034423404319777 (Nat.mul 72 (Nat.sub i 85))) 4722366482869645213696))
    else (bif Nat.blt i 119 then (Nat.mod (Nat.shiftRight 542530031854761517499262518244912484411811868998292624456610400452740848685002080496036417178044426502190726395988871239201690647819955722550916637617730166048910825146624947397405834773850514842967006110322741016184717198078220292758631703548816569605508160604725012575089414368303506315594565714545570216281929949064263832414837693428895805640693876530 (Nat.mul 72 (Nat.sub i 102))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 156471650202464083761742307223946516380555367685352025619052271496525322551348095222835362963664100855572829937765608585089477197039585644240958535660267453674570703281662231478071315007029135191660263953250906355254241295307163817777370630311308159647313374886593523235700648921347718285375628676637127507859185812160858493310355939325126539182643000792097 (Nat.mul 72 (Nat.sub i 119))) 4722366482869645213696))))
    else (bif Nat.blt i 204 then (bif Nat.blt i 170 then (bif Nat.blt i 153 then (Nat.mod (Nat.shiftRight 5933715766806165868047892331080525338391871839057781766625783381715340497705388815803991946260927788604986684776179514375918749564942423207157024468082706079516406039498352603284477710702925014349272119626556810222964561803405649068047973681054443583521382423129833785217197793402709329984083625287675766143215504560686470767930365808735507583628867 (Nat.mul 72 (Nat.sub i 136))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 156605262310795337972629077559433877984150355905211356028612926603194372771827718347346422787969802994900965064726521955039672176630319613883601309413243521343488164230263139784677252584377017464954404566297097843494335047812094982596909525918283572458061145409981845486546814506800021135797223274531808315420701190153819852517457049368548178897948233978690 (Nat.mul 72 (Nat.sub i 153))) 4722366482869645213696))
    else (bif Nat.blt i 187 then (Nat.mod (Nat.shiftRight 173778709103101472734668581579539307901738160010259870786697432442583388604929214963156417411063097194665116653012268099018657451953559890425999165100051990435111963838193731046103452235184745338333378057185626482625003113313241278475765065575120034719620511113494727865131393524087233564980112078825475131394757116517462424779105450275612742192909228716320 (Nat.mul 72 (Nat.sub i 170))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 337805337502380144298743824714270673476210406937964344900267908882230022408642424060312183115069798736826556956632886232143903151544416501701247172027534915657403154304480076943713377410484975553349444866881985711933792674017043752606954831470892232604574178945879880935525865820080937940042872430399130732166456660129409586244575923410058056217388213264 (Nat.mul 72 (Nat.sub i 187))) 4722366482869645213696)))
    else (bif Nat.blt i 238 then (bif Nat.blt i 221 then (Nat.mod (Nat.shiftRight 474114961959088847885495832504415296791795740143057599905953269944601610004551607514348340905765250529804372388766176720347900202799304430948687210112766705597490625210561738059415976101382825705144456996816192996898892260640277932254027201394704947270452284395929409902772378006553762210954141471613799751162341142315196719669586736886383454663248012304 (Nat.mul 72 (Nat.sub i 204))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 86478703799506341592581523092591539805608994043329242798286458734765283856919266715415142853586808773625449557578406522913280497891447059245869859362083824972798065692983351655314918551584640608010306304753124173550163407837945377980809115830644396004869583508882999346607005470920389688458353375613346338228355127114639543884125866756619295272343981736497 (Nat.mul 72 (Nat.sub i 221))) 4722366482869645213696))
    else (bif Nat.blt i 255 then (Nat.mod (Nat.shiftRight 44574926975264719675067967176970169505484678685911628640636000431280668789297347471484830499494512566136162418433492746908587988251759129228618032942072882103980663030025428213433548016853578066580372134597877490182001584940579807073995789022291788272325158643392626331228545212063265184765353426858358291948052224181245972975366356910806879884217266217304384 (Nat.mul 72 (Nat.sub i 238))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 189246907753579839332743962028651047109087643584646230334235791974278554979561096169181696648797590899112070089697749151763775786779371162624595933805583411790213666076974679137651973622389493839141106771235127282724752575391612982694667886734425517709627178991152050705948825742819434951611633367677744009700259310968933011447400946493916503010899309037669932010392141737330418000 (Nat.mul 72 (Nat.sub i 255))) 4722366482869645213696)))))
    else (bif Nat.blt i 409 then (bif Nat.blt i 341 then (bif Nat.blt i 307 then (bif Nat.blt i 290 then (Nat.mod (Nat.shiftRight 26605011407081698990949354274481322994592894217535900461134648032228820788298161426388532293628661241266527001646125354687165042961944508129817309894987328796034429365686054689728085960106356064868595230398720789788601293198982404187188348886716643714065427340085150241138318569290197717563534812674285624159486073575967530818924470077041572476948932616270417 (Nat.mul 72 (Nat.sub i 273))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 44540722244211686302372580678769278256396693921203133305896295605280943549522006539579940251668787668588795858414033310984095968763747657005296549639464440233168887679848337761145825100192867320077968647550982766514643497459276309531177825794347525080335674390820733123158494481747662275098168075300100615405835031623443193329391318778398280900355832962888288 (Nat.mul 72 (Nat.sub i 290))) 4722366482869645213696))
    else (bif Nat.blt i 324 then (Nat.mod (Nat.shiftRight 602620832597535050816047796094679158279979015565779385083984728841593546007963815598865723257738402170325402841097691710670775865155277213739233979979468950063429287755318187159779936509939836016340022877263078712599042037897092198539024078385934326069916715481876725611437488061141126798123823098533411241032007659705936858479957169385975675481828508498 (Nat.mul 72 (Nat.sub i 307))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 743141389794669525141593923682337014553765101652104823764747552396341747631453438702233274511566431258038481324516552282434875435954616878474030505862596884750705037286745542364443934364016332701910315965530815220136145531417256658771095482637452297733706872282711528102836787486496110377916824138139285237141250153934486307264400367652558232955748373325401268896032 (Nat.mul 72 (Nat.sub i 324))) 4722366482869645213696)))
    else (bif Nat.blt i 375 then (bif Nat.blt i 358 then (Nat.mod (Nat.shiftRight 474644469625866932107311345749258085527192313645159758469854690366553193260229451209218250653716416413206553621053120009747139238866024326941851213950138894951590822418911332731653373622254362151552837863784437558267529894071520673352226967855382260107415953436231877526611879961293967607527985925652119342482735263921894897530106051853591771779517595936 (Nat.mul 72 (Nat.sub i 341))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 139089720288004404696427224516114109836671938251896621617718937167982878214500033943522486229616586882965499321807369040437255419218798415777999063158545956771004959407408019644408269461659417574973444450391604933965917181108330594911999947919643147381324072836601494492484918014882448619228480180169555350766633589796966553870737991533842023988980368098081 (Nat.mul 72 (Nat.sub i 358))) 4722366482869645213696))
    else (bif Nat.blt i 392 then (Nat.mod (Nat.shiftRight 174055598669852510800647165637900290655753200073414079566962280711739308895284510213010801296800098805995603745211092420689955594850997857075563218375372932806387515251856236311565287059350275742523272286611924079250530675082125157212546102846543829776676914778021292583339084513919163397614604363967729901828805603835409481018945599375750337795984037519664 (Nat.mul 72 (Nat.sub i 375))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 121441367881406336047532100061561442899822627213216986409097505371961449312961115702599005069071428127593648713714093949336333454484409312915445884995305044670030056589998285938491682047141366394101402217382178127075027120571339624352706643858060740911941125594152315804188839202896398178195977320946332920985102998140406765407264212879224395770954734850625 (Nat.mul 72 (Nat.sub i 392))) 4722366482869645213696))))
    else (bif Nat.blt i 477 then (bif Nat.blt i 443 then (bif Nat.blt i 426 then (Nat.mod (Nat.shiftRight 10259062593023226170247226016890512628108269232594206908113221313625132545286772660399288771016300795602406598343955793293519350408937644104595557610394965339103414794898872535487287317083170488868289655316511114128735852212066420924095866646249789592418834271832648258594619824264956435545837223587118820191163052615331650459498386078272660633420559732551397904 (Nat.mul 72 (Nat.sub i 409))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 173782467530902633258635038383390253183668863035959206953030602527637435563474351821089859418032718183705952625584366610412625965153553456904061437136381040683814429688511592272704611916130222564089095512982022364023120301177456288627607273349285151987303690623356362903253836679733044059781149988860139092721671916236830169566570494990313768673183725269280 (Nat.mul 72 (Nat.sub i 426))) 4722366482869645213696))
    else (bif Nat.blt i 460 then (Nat.mod (Nat.shiftRight 11406961086628403205847998444354374604802201541633589114353529589396193524023019255590909428245139924900541089236612838580031107208491176794238354348964784928491923348779575089457170623258873885245925315955731208192616977788843578624165328630556860602313589454226150229585373602517751478598674221662106349316287244752137673633698741049430471012052737371144671552 (Nat.mul 72 (Nat.sub i 443))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 2634814489771917462367286278809254760480119831123989888321998106223556728057023794486526491135246064476756373284274347376159428447478934352264455419340942118638917164168320610823708381011454461081429878467396808379938473244885247442702860507041448090217543452925073561163950936606191894681198205927301342539273540809878250939643162165694531490751390032 (Nat.mul 72 (Nat.sub i 460))) 4722366482869645213696)))
    else (bif Nat.blt i 511 then (bif Nat.blt i 494 then (Nat.mod (Nat.shiftRight 9106662537235504876487418061178027756322185509785131611427343335933708150578546965884288976002848120353119953129881711564725923422205857110663152661376135173706726949020708161077890603724510949285617704358514963885218108845163359669338026234296948995639482139446009569804216716055761154582256687227594095838390909391294223696396551519388221827431727480704221456 (Nat.mul 72 (Nat.sub i 477))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 35572964912782245017251580047210823430822611938323423784769102625674956716910393930616232243685725952825455050501619560439363152728125370978256935898538574344674517222133675330646368158041710466529917608753482150438290385951063363001817526531503197655082898176368317113945195549282915525211014881635294165071854654459606600954484760673114673179493027825332512 (Nat.mul 72 (Nat.sub i 494))) 4722366482869645213696))
    else (bif Nat.blt i 528 then (Nat.mod (Nat.shiftRight 474645509555434310482298377022386667309264246220731083238035604839067997051376972516814916831817243969928723872979039012809318164363028621298234456435699769743008447112231492557014496213874583017116575380732368909957847190934771680591382791235722455992799703164593568018572883747874050468686675642387058731622660027848150277909990012485826951173738996000 (Nat.mul 72 (Nat.sub i 511))) 4722366482869645213696)
    else (Nat.mod (Nat.shiftRight 656524698337019458729824496009333396822830042356495077495226590047912652486184648214912049101383440187882589893091323566721768217019725938380233145117369316458815531112620257742756725470584307176013019431178352527119474809220182892234452293799379588150803409692596791109815615436500137780380631094363953609015137870299675327263512228867863098872973229950202343170960678503609957 (Nat.mul 72 (Nat.sub i 528))) 4722366482869645213696)))))

def unpack19 : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z =>
    let short := Nat.beq (Nat.mod z 2) 0
    let mid := Nat.beq (Nat.mod z 4) 1
    let i := bif short then Nat.mod (Nat.div z 2) 8 else
      bif mid then Nat.mod (Nat.div z 4) 64 else Nat.mod (Nat.div z 4) 1024
    let y := Nat.shiftRight z (bif short then 4 else bif mid then 8 else 12)
    let bits := bif Nat.beq (Nat.mod y 2) 0 then 5 else 13
    let skip := Nat.mod (Nat.div y 2) (bif Nat.beq bits 5 then 16 else 4096)
    Nat.add (Nat.mul 4096 (perm19 i)) skip :: unpack19 k (Nat.shiftRight y bits)

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

theorem det_eq_of_unit_row {M M' : Matrix V V ℤ} (y : V)
    (hy : ∀ b, M y b = if b = y then 1 else 0) (hy' : ∀ b, M' y b = if b = y then 1 else 0)
    (h : ∀ a b, b ≠ y → M a b = M' a b) : M.det = M'.det := by
  have key : ∀ N : Matrix V V ℤ, (∀ b, N y b = if b = y then 1 else 0) →
      N.det = (Matrix.of fun a b => if b = y then (if a = y then (1 : ℤ) else 0) else N a b).det := by
    intro N hN
    refine det_eq_of_forall_row_eq_smul_add_const (fun a => if a = y then 0 else N a y) y
      (by simp) ?_
    intro a b
    by_cases hay : a = y
    · subst hay
      by_cases hb : b = a
      · subst hb; simp [hN]
      · simp [hN, hb]
    · by_cases hb : b = y
      · subst hb; simp [hay]
      · simp [hay, hb, hN]
  rw [key M hy, key M' hy']
  congr 1
  ext a b
  by_cases hb : b = y
  · simp [hb]
  · simp [hb, h a b hb]

theorem det_row_add_unit (M : Matrix V V ℤ) (y : V) :
    (M.updateRow y (M y + Pi.single y 1)).det = M.det + (M.updateRow y (Pi.single y 1)).det := by
  rw [det_updateRow_add, updateRow_eq_self]

theorem gmat_row_not_mem {w : V → V → ℕ} {A S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    gmat w A S a b = if b = a then 1 else 0 := by
  unfold gmat
  simp only [ha, false_and, if_false]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem tau_eq_one_of_erase_empty (w : V → V → ℕ) (A : Finset V) (g : V) (h : A.erase g = ∅) :
    tau w A g = 1 := by
  unfold tau
  have : gmat w A (A.erase g) = 1 := by
    ext a b
    rw [gmat_row_not_mem (by simp [h])]
    by_cases hab : b = a
    · subst hab; simp
    · simp [hab, Ne.symm hab, Matrix.one_apply]
  rw [this, det_one]

theorem tau_eq_zero_of_isolated {w : V → V → ℕ} {A : Finset V} {g y : V} (hy : y ∈ A) (hyg : y ≠ g)
    (h : ∀ b ∈ A, b ≠ y → w y b = 0) : tau w A g = 0 := by
  unfold tau
  refine det_eq_zero_of_row_eq_zero y ?_
  intro b
  unfold gmat
  have hyS : y ∈ A.erase g := Finset.mem_erase.mpr ⟨hyg, hy⟩
  by_cases hb : b ∈ A.erase g
  · simp only [hyS, hb, and_self, if_true]
    by_cases hyb : y = b
    · subst hyb
      simp only [if_true]
      have : deg w A y = 0 := by
        unfold deg
        refine Finset.sum_eq_zero ?_
        intro c hc
        exact h c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
      simp [this]
    · simp only [hyb, if_false]
      have := h b (Finset.mem_of_mem_erase hb) (Ne.symm hyb)
      simp [this]
  · have hyb : y ≠ b := fun e => hb (e ▸ hyS)
    simp [hb, hyb]

def dec (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if (a = y ∧ b = u) ∨ (a = u ∧ b = y) then w a b - 1 else w a b

def move (w : V → V → ℕ) (y u : V) : V → V → ℕ :=
  fun a b => if a = u then w u b + w y b else if b = u then w a u + w a y else w a b

theorem dec_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (dec w y u) := by
  intro a b
  unfold dec
  by_cases h1 : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h2 : (b = y ∧ a = u) ∨ (b = u ∧ a = y) := by tauto
    simp [h1, h2, hw a b]
  · have h2 : ¬((b = y ∧ a = u) ∨ (b = u ∧ a = y)) := by tauto
    simp [h1, h2, hw a b]

theorem move_symm {w : V → V → ℕ} (hw : Symm w) (y u : V) : Symm (move w y u) := by
  intro a b
  unfold move
  by_cases ha : a = u <;> by_cases hb : b = u
  · subst ha; subst hb; rfl
  · simp [ha, hb, hw u b, hw y b]
  · simp [ha, hb, hw a u, hw a y]
  · simp [ha, hb, hw a b]

theorem deg_dec_of_ne {w : V → V → ℕ} {A : Finset V} {y u a : V} (hay : a ≠ y) (hau : a ≠ u) :
    deg (dec w y u) A a = deg w A a := by
  unfold deg dec
  refine Finset.sum_congr rfl ?_
  intro c _
  simp [hay, hau]

theorem deg_dec_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) : deg (dec w y u) A y + 1 = deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have h1 : dec w y u y u = w y u - 1 := by simp [dec]
  have h2 : ∑ c ∈ (A.erase y).erase u, dec w y u y c = ∑ c ∈ (A.erase y).erase u, w y c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [dec, hcu, hyu]
  rw [h1, h2]
  omega

theorem deg_move {w : V → V → ℕ} {A : Finset V} {y u a : V} (hu : u ∈ A) (hyu : y ≠ u)
    (hay : a ≠ y) (hau : a ≠ u) (hy : y ∈ A) :
    deg (move w y u) (A.erase y) a = deg w A a := by
  unfold deg
  have hu1 : u ∈ (A.erase y).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hau, Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩⟩
  have hy2 : y ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hay, hy⟩
  have hu2 : u ∈ (A.erase a).erase y :=
    Finset.mem_erase.mpr ⟨Ne.symm hyu, Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩⟩
  rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hy2, ← Finset.add_sum_erase _ _ hu2]
  have e1 : move w y u a u = w a u + w a y := by simp [move, hau]
  have e2 : ((A.erase y).erase a).erase u = ((A.erase a).erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ ((A.erase a).erase y).erase u, move w y u a c =
      ∑ c ∈ ((A.erase a).erase y).erase u, w a c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase hc
    simp [move, hau, hcu]
  rw [e1, e2, e3]
  ring

theorem tau_dc {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A) (hyu : y ≠ u)
    (hpos : 1 ≤ w y u) :
    tau w A u = tau (dec w y u) A u + tau (move w y u) (A.erase y) u := by
  unfold tau
  set S := A.erase u with hS
  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyu, hy⟩
  set M₁ := gmat (dec w y u) A S with hM₁
  have hM : gmat w A S = M₁.updateRow y (M₁ y + Pi.single y 1) := by
    ext a b
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self]
      simp only [Pi.add_apply, hM₁]
      unfold gmat
      by_cases hb : b ∈ S
      · simp only [hyS, hb, and_self, if_true]
        by_cases hab : a = b
        · subst hab
          have := deg_dec_self (w := w) (A := A) hu hyu hpos
          simp only [if_true, Pi.single_eq_same]
          rw [← this]; push_cast; ring
        · have hbu : b ≠ u := Finset.ne_of_mem_erase hb
          simp [hab, Ne.symm hab, dec, hbu, hyu]
      · have hab : a ≠ b := fun e => hb (e ▸ hyS)
        simp [hb, hab, Ne.symm hab]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      unfold gmat
      by_cases hab' : a ∈ S ∧ b ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase hab'.1
        simp only [hab', and_self, if_true]
        by_cases hab : a = b
        · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau)]
        · simp [hab, dec, hay, hau]
      · simp [hab']
  rw [hM, det_row_add_unit]
  congr 1
  refine det_eq_of_unit_row y ?_ ?_ ?_
  · intro b
    rw [updateRow_self]
    by_cases hb : b = y
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro a b hby
    by_cases hay : a = y
    · subst hay
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hby, Pi.single_apply]
    · rw [updateRow_ne hay]
      simp only [hM₁]
      have hSS : (A.erase y).erase u = S.erase y := by
        rw [hS, Finset.erase_right_comm]
      rw [hSS]
      unfold gmat
      by_cases haS : a ∈ S
      · have hau : a ≠ u := Finset.ne_of_mem_erase haS
        have haA : a ∈ A := Finset.mem_of_mem_erase haS
        have haS' : a ∈ S.erase y := Finset.mem_erase.mpr ⟨hay, haS⟩
        by_cases hbS : b ∈ S
        · have hbS' : b ∈ S.erase y := Finset.mem_erase.mpr ⟨hby, hbS⟩
          have hbu : b ≠ u := Finset.ne_of_mem_erase hbS
          simp only [haS, hbS, haS', hbS', and_self, if_true]
          by_cases hab : a = b
          · simp [hab, deg_dec_of_ne (w := w) (A := A) (y := y) (u := u) (hab ▸ hay) (hab ▸ hau),
              deg_move (w := w) hu hyu (hab ▸ hay) (hab ▸ hau) hy]
          · simp [hab, dec, move, hay, hau, hbu]
        · have hbS' : b ∉ S.erase y := fun h => hbS (Finset.mem_of_mem_erase h)
          simp [hbS, hbS']
      · have haS' : a ∉ S.erase y := fun h => haS (Finset.mem_of_mem_erase h)
        simp [haS, haS']

theorem gmat_full_symm {w : V → V → ℕ} (hw : Symm w) (A : Finset V) :
    (gmat w A A)ᵀ = gmat w A A := by
  ext a b
  simp only [transpose_apply]
  unfold gmat
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : a ∈ A ∧ b ∈ A
    · have h' : b ∈ A ∧ a ∈ A := ⟨h.2, h.1⟩
      simp [h, h', hab, hba, hw b a]
    · have h' : ¬(b ∈ A ∧ a ∈ A) := fun x => h ⟨x.2, x.1⟩
      simp [h, h', hab, hba]

theorem gmat_full_mulVec {w : V → V → ℕ} (A : Finset V) :
    (gmat w A A) *ᵥ (fun a => if a ∈ A then (1 : ℤ) else 0) = 0 := by
  ext a
  simp only [mulVec, dotProduct, Pi.zero_apply]
  by_cases ha : a ∈ A
  · have h1 : ∑ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) = ∑ b ∈ A, gmat w A A a b := by
      have e : ∀ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) =
          if b ∈ A then gmat w A A a b else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.add_sum_erase _ _ ha]
    have h2 : gmat w A A a a = (deg w A a : ℤ) := by simp [gmat, ha]
    have h3 : ∑ b ∈ A.erase a, gmat w A A a b = -(deg w A a : ℤ) := by
      unfold deg
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp [gmat, ha, hb', hne]
    rw [h2, h3]; ring
  · refine Finset.sum_eq_zero ?_
    intro b _
    rw [gmat_row_not_mem ha]
    by_cases hb : b = a
    · subst hb; simp [ha]
    · simp [hb]

theorem tau_eq_adjugate {w : V → V → ℕ} {A : Finset V} {g : V} :
    tau w A g = adjugate (gmat w A A) g g := by
  rw [adjugate_apply]
  unfold tau
  refine det_eq_of_unit_row g ?_ ?_ ?_
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro b
    rw [updateRow_self]
    by_cases hb : b = g
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro a b hb
    by_cases ha : a = g
    · subst ha
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hb, Pi.single_apply]
    · rw [updateRow_ne ha]
      unfold gmat
      simp [Finset.mem_erase, ha, hb]

theorem adjugate_col_const {w : V → V → ℕ} {A : Finset V} {g a : V} (hg : g ∈ A) (ha : a ∈ A) :
    adjugate (gmat w A A) a g = adjugate (gmat w A A) g g := by
  set K := gmat w A A with hK
  set one : V → ℤ := fun a => if a ∈ A then (1 : ℤ) else 0 with hone
  set K' := K.updateRow g (K g + Pi.single g 1) with hK'
  have hmul : K' *ᵥ one = Pi.single g 1 := by
    ext c
    by_cases hc : c = g
    · subst hc
      have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_self, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_eq_same]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hone, hg]
    · have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_ne hc]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hc]
  have hadj : ∀ c, adjugate K' c g = adjugate K c g := by
    intro c
    rw [adjugate_apply, adjugate_apply, hK', updateRow_idem]
  have hcol : ∀ c, c ∈ A → adjugate K' c g = K'.det := by
    intro c hc
    have h1 : (adjugate K' * K') *ᵥ one = K'.det • one := by
      rw [adjugate_mul, smul_mulVec, one_mulVec]
    rw [← mulVec_mulVec, hmul] at h1
    have h2 := congrFun h1 c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single g] at h2
    · simpa [hone, hc] using h2
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [← hadj a, ← hadj g, hcol a ha, hcol g hg]

theorem tau_ground {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g g' : V} (hg : g ∈ A)
    (hg' : g' ∈ A) : tau w A g = tau w A g' := by
  rw [tau_eq_adjugate, tau_eq_adjugate]
  have hsymm : ∀ a b, adjugate (gmat w A A) a b = adjugate (gmat w A A) b a := by
    intro a b
    have := adjugate_transpose (gmat w A A)
    rw [gmat_full_symm hw] at this
    have h2 := congrFun (congrFun this a) b
    simpa [transpose_apply] using h2.symm
  rw [← adjugate_col_const (w := w) hg hg', hsymm g' g, adjugate_col_const (w := w) hg' hg]

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def degs (w : V → V → ℕ) (A : Finset V) : Multiset ℕ := A.val.map (deg w A)

def dsum (w : V → V → ℕ) (A : Finset V) : ℕ := ∑ a ∈ A, deg w A a

theorem degs_sum (w : V → V → ℕ) (A : Finset V) : (degs w A).sum = dsum w A := rfl

theorem degs_card (w : V → V → ℕ) (A : Finset V) : Multiset.card (degs w A) = A.card := by
  simp [degs]

def Simple (w : V → V → ℕ) (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1

theorem dec_comm (w : V → V → ℕ) (y u : V) : dec w y u = dec w u y := by
  funext a b
  unfold dec
  by_cases h : (a = y ∧ b = u) ∨ (a = u ∧ b = y)
  · have h' : (a = u ∧ b = y) ∨ (a = y ∧ b = u) := h.symm
    simp [h, h']
  · have h' : ¬((a = u ∧ b = y) ∨ (a = y ∧ b = u)) := fun x => h x.symm
    simp [h, h']

theorem le_deg {w : V → V → ℕ} {A : Finset V} {y u : V} (hu : u ∈ A) (hyu : y ≠ u) :
    w y u ≤ deg w A y := by
  unfold deg
  have hmem : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  exact Finset.single_le_sum (f := fun c => w y c) (fun _ _ => Nat.zero_le _) hmem

theorem deg_move_self {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    deg (move w y u) (A.erase y) u + w u y + w y u = deg w A u + deg w A y := by
  unfold deg
  have h1 : y ∈ A.erase u := Finset.mem_erase.mpr ⟨hyu, hy⟩
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  have e2 : (A.erase u).erase y = (A.erase y).erase u := by
    ext x; simp only [Finset.mem_erase]; tauto
  have e3 : ∑ c ∈ (A.erase y).erase u, move w y u u c =
      ∑ c ∈ (A.erase y).erase u, w u c + ∑ c ∈ (A.erase y).erase u, w y c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    simp [move]
  rw [e2, e3]
  ring

theorem val_split {A : Finset V} {y : V} (hy : y ∈ A) : A.val = y ::ₘ (A.erase y).val := by
  rw [Finset.erase_val, Multiset.cons_erase hy]

def restDegs (w : V → V → ℕ) (A : Finset V) (y u : V) : Multiset ℕ :=
  ((A.erase y).erase u).val.map (deg w A)

theorem degs_split {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) : degs w A = deg w A y ::ₘ deg w A u ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split hy, val_split h2, Multiset.map_cons, Multiset.map_cons]

theorem degs_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    degs (dec w y u) A = (deg w A y - 1) ::ₘ (deg w A u - 1) ::ₘ restDegs w A y u := by
  rw [degs_split (w := dec w y u) hy hu hyu]
  have e1 : deg (dec w y u) A y = deg w A y - 1 := by
    have := deg_dec_self (w := w) (A := A) hu hyu h1
    omega
  have e2 : deg (dec w y u) A u = deg w A u - 1 := by
    have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
    rw [dec_comm]
    omega
  have e3 : restDegs (dec w y u) A y u = restDegs w A y u := by
    unfold restDegs
    refine Multiset.map_congr rfl ?_
    intro a ha
    have ha' : a ∈ (A.erase y).erase u := ha
    have hau : a ≠ u := Finset.ne_of_mem_erase ha'
    have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
    exact deg_dec_of_ne hay hau
  rw [e1, e2, e3]

theorem degs_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    degs (move w y u) (A.erase y) =
      (deg w A u + deg w A y - w u y - w y u) ::ₘ restDegs w A y u := by
  have h2 : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  unfold degs restDegs
  rw [val_split h2, Multiset.map_cons]
  have e1 : deg (move w y u) (A.erase y) u = deg w A u + deg w A y - w u y - w y u := by
    have := deg_move_self (w := w) hy hu hyu
    omega
  rw [e1]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro a ha
  have ha' : a ∈ (A.erase y).erase u := ha
  have hau : a ≠ u := Finset.ne_of_mem_erase ha'
  have hay : a ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
  exact deg_move hu hyu hay hau hy

theorem dsum_dec {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (h1 : 1 ≤ w y u) (h2 : 1 ≤ w u y) :
    dsum (dec w y u) A + 2 = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_dec hy hu hyu h1 h2, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem dsum_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) :
    dsum (move w y u) (A.erase y) + w u y + w y u = dsum w A := by
  rw [← degs_sum, ← degs_sum, degs_move hy hu hyu, degs_split (w := w) hy hu hyu]
  simp only [Multiset.sum_cons]
  have a1 := le_deg (w := w) hu hyu
  have a2 := le_deg (w := w) hy (Ne.symm hyu)
  omega

theorem tau_nonneg : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    A.card + dsum w A ≤ n → 0 ≤ tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_le_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      by_cases hiso : ∀ b ∈ A, b ≠ y → w y b = 0
      · rw [tau_eq_zero_of_isolated hy hyg hiso]
      · push Not at hiso
        obtain ⟨u, hu, huy, hwu⟩ := hiso
        have hyu : y ≠ u := Ne.symm huy
        have h1 : 1 ≤ w y u := Nat.one_le_iff_ne_zero.mpr hwu
        have h2 : 1 ≤ w u y := by rw [hw u y]; exact h1
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have d1 := dsum_dec (w := w) hy hu hyu h1 h2
        have d2 := dsum_move (w := w) hy hu hyu
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        refine add_nonneg ?_ ?_
        · exact ih (dec w y u) A u (dec_symm hw y u) hu (by omega)
        · exact ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨huy, hu⟩) (by omega)

theorem tau_nonneg' {w : V → V → ℕ} {A : Finset V} {g : V} (hw : Symm w) (hg : g ∈ A) :
    0 ≤ tau w A g := tau_nonneg _ w A g hw hg le_rfl

def Adj (w : V → V → ℕ) (A : Finset V) (a b : V) : Prop := a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ 0 < w a b

def Conn (w : V → V → ℕ) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (Adj w A) a b

theorem conn_move {w : V → V → ℕ} {A : Finset V} {y u : V} (hw : Symm w) (hy : y ∈ A)
    (hu : u ∈ A) (hyu : y ≠ u) (hc : Conn w A) : Conn (move w y u) (A.erase y) := by
  intro a ha b hb
  have hay : a ≠ y := Finset.ne_of_mem_erase ha
  have hby : b ≠ y := Finset.ne_of_mem_erase hb
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  have step : ∀ x x', Adj w A x x' → Relation.ReflTransGen (Adj (move w y u) (A.erase y))
      (if x = y then u else x) (if x' = y then u else x') := by
    intro x x' hxx
    obtain ⟨hx, hx', hne, hpos⟩ := hxx
    by_cases hxy : x = y
    · subst hxy
      have hx'y : x' ≠ x := Ne.symm hne
      simp only [if_true, hx'y, if_false]
      by_cases hx'u : x' = u
      · subst hx'u; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨huE, Finset.mem_erase.mpr ⟨hx'y, hx'⟩, Ne.symm hx'u, ?_⟩
        simp only [move, if_true]
        omega
    · by_cases hx'y : x' = y
      · subst hx'y
        simp only [hxy, if_false, if_true]
        by_cases hxu : x = u
        · subst hxu; exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, huE, hxu, ?_⟩
          simp only [move, hxu, if_false, if_true]
          omega
      · simp only [hxy, hx'y, if_false]
        refine Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩,
          Finset.mem_erase.mpr ⟨hx'y, hx'⟩, hne, ?_⟩
        unfold move
        by_cases hxu : x = u
        · simp only [hxu, if_true]
          subst hxu
          omega
        · by_cases hx'u : x' = u
          · simp only [hxu, hx'u, if_false, if_true]
            subst hx'u
            omega
          · simp only [hxu, hx'u, if_false]
            exact hpos
  have key : ∀ a' b', Relation.ReflTransGen (Adj w A) a' b' →
      Relation.ReflTransGen (Adj (move w y u) (A.erase y))
        (if a' = y then u else a') (if b' = y then u else b') := by
    intro a' b' h0
    induction h0 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxx ih => exact ih.trans (step _ _ hxx)
  simpa [hay, hby] using key a b (hc a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))

theorem tau_pos : ∀ (n : ℕ) (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A →
    Conn w A → A.card ≤ n → 0 < tau w A g := by
  intro n
  induction n with
  | zero =>
    intro w A g _ hg _ hn
    have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  | succ n ih =>
    intro w A g hw hg hc hn
    by_cases hE : A.erase g = ∅
    · rw [tau_eq_one_of_erase_empty w A g hE]; exact zero_lt_one
    · obtain ⟨y, hyE⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : y ∈ A := Finset.mem_of_mem_erase hyE
      have hyg : y ≠ g := Finset.ne_of_mem_erase hyE
      have hpath := hc y hy g hg
      rcases Relation.ReflTransGen.cases_head hpath with h | ⟨u, hadj, _⟩
      · exact absurd h hyg
      · obtain ⟨_, hu, hyu, hpos⟩ := hadj
        have h1 : 1 ≤ w y u := hpos
        rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
        have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
        have p1 : 0 ≤ tau (dec w y u) A u := tau_nonneg' (dec_symm hw y u) hu
        have p2 : 0 < tau (move w y u) (A.erase y) u :=
          ih (move w y u) (A.erase y) u (move_symm hw y u)
            (Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩) (conn_move hw hy hu hyu hc) (by omega)
        linarith

end A340708F

namespace A340708F.Enum

structure Cls where
  v : Nat
  P : Nat
  pairs : List (Nat × Nat)
  inc : List (List Nat)
  degs : List Nat

def pos (v i j : Nat) : Nat := i * v - i * (i + 1) / 2 + (j - i - 1)

def upos (v a b : Nat) : Nat := bif Nat.blt a b then pos v a b else pos v b a

def nb (c k : Nat) : Nat := Nat.mod (Nat.shiftRight c k) 2

def pb (p b q : Nat) : Nat := nb b (Nat.sub (Nat.sub p 1) q)

def ones (p b : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs

def decd (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs

def ovr (C : Cls) (p b i : Nat) : Bool :=
  Nat.blt (C.degs.getD i 0) (ones p b (C.inc.getD i [])) ||
    Nat.blt (Nat.sub (Nat.sub C.v 1) (C.degs.getD i 0))
      (Nat.sub (decd p (C.inc.getD i [])) (ones p b (C.inc.getD i [])))

def sg (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 4 i)) 16

def permOK (C : Cls) (s : Nat) : Bool :=
  (List.range C.v).all (fun i =>
    Nat.blt (sg s i) C.v && Nat.beq (C.degs.getD (sg s i) 0) (C.degs.getD i 0)) &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    Nat.beq i j || !(Nat.beq (sg s i) (sg s j))))

def walk (v s p b : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: rest, q =>
    bif Nat.blt q p then
      bif Nat.blt (upos v (sg s i) (sg s j)) p then
        bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
          walk v s p b rest (Nat.add q 1)
        else Nat.beq (pb p b q) 1
      else false
    else false

def symCheck (C : Cls) (s p b : Nat) : Bool := permOK C s && walk C.v s p b C.pairs 0

def zipW (p ci : Nat) : List Nat → List Nat → List Nat
  | w :: ws, cj :: cs => Nat.add (Nat.mul p w) (Nat.mul ci cj) :: zipW p ci ws cs
  | _, _ => []

def elimRows (p : Nat) : List Nat → List (List Nat) → List (List Nat)
  | ci :: c', r :: rs => zipW p ci r c' :: elimRows p c' rs
  | _, _ => []

def elimMu (p mu0 : Nat) : List Nat → List Nat → List Nat
  | m :: ms, ci :: cs => Nat.add (Nat.mul p m) (Nat.mul ci mu0) :: elimMu p mu0 ms cs
  | _, _ => []

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

def detQ : Nat → List Nat → List (List Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
    match ms with
    | [] => (m0, 1)
    | _ :: _ =>
      ((detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).1,
       Nat.mul (detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).2
         (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
  | _ + 1, _, _ => (0, 0)

def rowOf (v P c i : Nat) : List Nat :=
  (List.range' (i + 1) (v - 1 - i)).map (fun j => nb c (Nat.sub (Nat.sub P 1) (pos v i j)))

def rowsOf (v P c : Nat) : List (List Nat) := (List.range v).map (rowOf v P c)

def tauLe (C : Cls) (B c : Nat) : Bool :=
  match rowsOf C.v C.P c with
  | mus :: rs =>
    Nat.blt 0 (detQ C.v mus rs).2 && Nat.ble (detQ C.v mus rs).1 (Nat.mul B (detQ C.v mus rs).2)
  | [] => false

def leafCheck (C : Cls) (B : Nat) (exc : List Nat) (c : Nat) : Bool :=
  tauLe C B c || exc.contains c

inductive Step where
  | stop (certs : List Nat)
  | fail
  | cont (certs : List Nat)

def nodeStep (C : Cls) (p b hi hj : Nat) (certs : List Nat) : Step :=
  bif ovr C p b hi || ovr C p b hj then Step.stop certs else
  match certs with
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 1048576) 0 then
      (bif symCheck C (Nat.div c 1048576) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def visit (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' => bif leafCheck C B exc b then some certs' else none
  | (i, j) :: rest, p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' =>
      match visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs' with
      | none => none
      | some c1 => visit C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1) i j c1

def visitList (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → Bool
  | [], certs => certs.isEmpty
  | (p, b, hi, hj) :: rest, certs =>
    match visit C B exc (C.pairs.drop p) p b hi hj certs with
    | some c1 => visitList C B exc rest c1
    | none => false

def chk (C : Cls) (B : Nat) (exc : List Nat) (ch : List (Nat × Nat × Nat × Nat) × List Nat) : Bool :=
  visitList C B exc ch.1 ch.2

def tiles (P : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Bool
  | [], nxt => Nat.beq nxt (Nat.pow 2 P)
  | (p, b, _, _) :: rest, nxt =>
    Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
      tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))

def wf (C : Cls) : Bool :=
  Nat.blt 1 C.v && Nat.blt C.v 16 && Nat.beq C.pairs.length C.P && Nat.beq C.degs.length C.v &&
  Nat.beq C.inc.length C.v &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    !(Nat.blt i j) || (Nat.blt (pos C.v i j) C.P && Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).1 i &&
      Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).2 j))) &&
  (List.range C.P).all (fun q =>
    Nat.blt (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 &&
    Nat.blt (C.pairs.getD q (0, 0)).2 C.v &&
    Nat.beq (pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2) q) &&
  (List.range C.v).all (fun i =>
    C.inc.getD i [] == ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j))

def lapSum (C : Cls) (c : Nat) (ys : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)

def degSum (C : Cls) (c : Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)

def pairOK (C : Cls) (T c a b : Nat) (cert : Nat × Nat × List Nat) : Bool :=
  Nat.blt 0 cert.1 && Nat.blt 0 cert.2.1 && Nat.ble cert.2.1 T &&
  Nat.ble (cert.2.2.getD b 0) (cert.2.2.getD a 0) &&
  Nat.beq (Nat.mod (Nat.mul cert.2.1 (Nat.sub (cert.2.2.getD a 0) (cert.2.2.getD b 0))) cert.1) 0 &&
  (List.range C.v).all (fun i => Nat.beq i b ||
    Nat.beq (Nat.mul (degSum C c i (List.range C.v)) (cert.2.2.getD i 0))
      (Nat.add (lapSum C c cert.2.2 i (List.range C.v)) (bif Nat.beq i a then cert.1 else 0)))

def pairsOK (C : Cls) (T c : Nat) : List (Nat × Nat) → List (Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (a, b) :: ps, cert :: cs => pairOK C T c a b cert && pairsOK C T c ps cs
  | _, _ => false

def excOK (C : Cls) (T c : Nat) (certs : List (Nat × Nat × List Nat)) : Bool :=
  pairsOK C T c C.pairs certs

end A340708F.Enum

namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def gmatW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then
      (if a = b then ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def detW (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) : ℤ := (gmatW μ w S).det

theorem gmatW_diag {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a : V} (ha : a ∈ S) :
    gmatW μ w S a a = ((μ a + ∑ c ∈ S.erase a, w a c : ℕ) : ℤ) := by
  simp [gmatW, ha]

theorem gmatW_off {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : gmatW μ w S a b = -(w a b : ℤ) := by
  simp [gmatW, ha, hb, hab]

theorem gmatW_out {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {a b : V} (h : ¬(a ∈ S ∧ b ∈ S)) :
    gmatW μ w S a b = if a = b then 1 else 0 := by
  unfold gmatW
  rw [if_neg h]

theorem tau_eq_detW {w : V → V → ℕ} {A : Finset V} {g : V} (hg : g ∈ A) :
    tau w A g = detW (fun a => w a g) w (A.erase g) := by
  unfold tau detW
  congr 1
  ext a b
  unfold gmat gmatW
  by_cases h : a ∈ A.erase g ∧ b ∈ A.erase g
  · rw [if_pos h, if_pos h]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      congr 1
      unfold deg
      have hga : g ∈ A.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase h.1).symm, hg⟩
      rw [← Finset.add_sum_erase _ _ hga]
      have e : (A.erase a).erase g = (A.erase g).erase a := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [e]
    · rw [if_neg hab, if_neg hab]
  · rw [if_neg h, if_neg h]

theorem detW_empty (μ : V → ℕ) (w : V → V → ℕ) : detW μ w ∅ = 1 := by
  unfold detW
  have : gmatW μ w ∅ = 1 := by
    ext a b
    rw [gmatW_out (by simp)]
    simp [Matrix.one_apply]
  rw [this, det_one]

def pivot (μ : V → ℕ) (w : V → V → ℕ) (S : Finset V) (x : V) : ℕ := μ x + ∑ c ∈ S.erase x, w x c

def elimW (p : ℕ) (w : V → V → ℕ) (x : V) : V → V → ℕ := fun a b => p * w a b + w a x * w x b

def elimMuF (p : ℕ) (μ : V → ℕ) (w : V → V → ℕ) (x : V) : V → ℕ := fun a => p * μ a + w a x * μ x

theorem detW_eq_zero_of_pivot {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S)
    (hp : pivot μ w S x = 0) : detW μ w S = 0 := by
  unfold detW
  refine det_eq_zero_of_row_eq_zero x ?_
  intro b
  unfold pivot at hp
  by_cases hb : b ∈ S
  · by_cases hxb : x = b
    · subst hxb
      rw [gmatW_diag hx, hp]; rfl
    · rw [gmatW_off hx hb hxb]
      have hmem : b ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxb, hb⟩
      have h1 : w x b ≤ ∑ c ∈ S.erase x, w x c :=
        Finset.single_le_sum (f := fun c => w x c) (fun _ _ => Nat.zero_le _) hmem
      have : w x b = 0 := by omega
      simp [this]
  · have hxb : x ≠ b := fun e => hb (e ▸ hx)
    rw [gmatW_out (fun h => hb h.2)]
    simp [hxb]

theorem detW_elim {μ : V → ℕ} {w : V → V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S) :
    ((pivot μ w S x : ℕ) : ℤ) ^ (S.card - 1) * detW μ w S =
      ((pivot μ w S x : ℕ) : ℤ) *
        detW (elimMuF (pivot μ w S x) μ w x) (elimW (pivot μ w S x) w x) (S.erase x) := by
  generalize hp : pivot μ w S x = p
  set M := gmatW μ w S with hM
  set T := S.erase x with hT
  set M₃ := gmatW (elimMuF p μ w x) (elimW p w x) T with hM₃
  let k : V → ℤ := fun a => if a ∈ T then (p : ℤ) else 1
  let c : V → ℤ := fun a => if a ∈ T then (w a x : ℤ) else 0
  let M₁ : Matrix V V ℤ := Matrix.of fun a b => k a * M a b
  let M₂ : Matrix V V ℤ := fun a b => M₁ a b + c a * M₁ x b
  have hxT : x ∉ T := by simp [hT]
  have hMxx : M x x = (p : ℤ) := by
    rw [hM, gmatW_diag hx, ← hp]; rfl
  have d1 : M₁.det = (p : ℤ) ^ (S.card - 1) * M.det := by
    rw [show M₁.det = (∏ a, k a) * M.det from det_mul_column k M]
    congr 1
    simp only [k]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT, Finset.card_erase_of_mem hx]
  have d2 : M₂.det = M₁.det :=
    det_eq_of_forall_row_eq_smul_add_const c x (by simp [c, hxT]) (fun _ _ => rfl)
  have hM₁x : ∀ b, M₁ x b = M x b := by
    intro b
    simp [M₁, k, hxT]

  have hrowx : ∀ b, M₂ x b = M x b := by
    intro b
    simp [M₂, c, hxT, hM₁x]
  have hout : ∀ a b, a ∉ T → a ≠ x → M₂ a b = if a = b then 1 else 0 := by
    intro a b ha hax
    have haS : a ∉ S := fun h => ha (Finset.mem_erase.mpr ⟨hax, h⟩)
    simp only [M₂, M₁, c, k, ha, if_false, Matrix.of_apply, one_mul, zero_mul, add_zero]
    rw [hM, gmatW_out (fun h => haS h.1)]
  have hin : ∀ a b, a ∈ T → M₂ a b = (p : ℤ) * M a b + (w a x : ℤ) * M x b := by
    intro a b ha
    simp only [M₂, M₁, c, k, ha, if_true, Matrix.of_apply, hxT, if_false, one_mul]
  have hcolx : ∀ a, M₂ a x = if a = x then (p : ℤ) else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax; rw [hrowx, hMxx]; simp
    · by_cases haT : a ∈ T
      · have haS : a ∈ S := Finset.mem_of_mem_erase haT
        rw [hin a x haT, hMxx, hM, gmatW_off haS hx hax, if_neg hax]
        ring
      · rw [hout a x haT hax]
        simp [hax]
  have hmain : ∀ a b, a ≠ x → b ≠ x → M₂ a b = M₃ a b := by
    intro a b hax hbx
    by_cases haT : a ∈ T
    · have haS : a ∈ S := Finset.mem_of_mem_erase haT
      rw [hin a b haT]
      by_cases hbT : b ∈ T
      · have hbS : b ∈ S := Finset.mem_of_mem_erase hbT
        by_cases hab : a = b
        · subst hab
          rw [hM, hM₃, gmatW_diag haS, gmatW_off hx haS (Ne.symm hax), gmatW_diag haT]
          have hxa : x ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hx⟩
          have e1 : (S.erase a).erase x = T.erase a := by
            ext z; simp only [hT, Finset.mem_erase]; tauto
          have h1 : ∑ c ∈ S.erase a, w a c = w a x + ∑ c ∈ T.erase a, w a c := by
            rw [← Finset.add_sum_erase _ _ hxa, e1]
          have h2 : p = μ x + (w x a + ∑ c ∈ T.erase a, w x c) := by
            rw [← hp]; unfold pivot
            rw [← Finset.add_sum_erase _ _ haT]
          have h3 : ∑ c ∈ T.erase a, elimW p w x a c =
              p * ∑ c ∈ T.erase a, w a c + w a x * ∑ c ∈ T.erase a, w x c := by
            unfold elimW
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          rw [h1, h3]
          unfold elimMuF
          have h2' : (p : ℤ) = (μ x : ℤ) + ((w x a : ℤ) + ((∑ c ∈ T.erase a, w x c : ℕ) : ℤ)) := by
            exact_mod_cast h2
          push_cast
          push_cast at h2'
          linear_combination (w a x : ℤ) * h2'
        · rw [hM, hM₃, gmatW_off haS hbS hab, gmatW_off hx hbS (Ne.symm hbx), gmatW_off haT hbT hab]
          unfold elimW
          push_cast
          ring
      · have hbS : b ∉ S := fun h => hbT (Finset.mem_erase.mpr ⟨hbx, h⟩)
        have hab : a ≠ b := fun e => hbS (e ▸ haS)
        rw [hM, hM₃, gmatW_out (fun h => hbS h.2), gmatW_out (fun h => hbS h.2),
          gmatW_out (fun h => hbT h.2)]
        have hxb : x ≠ b := Ne.symm hbx
        simp [hab, hxb]
    · rw [hout a b haT hax, hM₃, gmatW_out (fun h => haT h.1)]
  have d3 : M₂.det = (p : ℤ) * M₃.det := by
    rw [← det_transpose M₂, ← det_transpose M₃]
    have e : M₂ᵀ = (M₂ᵀ).updateRow x ((p : ℤ) • Pi.single x (1 : ℤ)) := by
      ext i j
      by_cases hi : i = x
      · subst hi
        rw [updateRow_self, transpose_apply, hcolx]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Pi.single_apply]
      · rw [updateRow_ne hi]
    rw [e, det_updateRow_smul]
    congr 1
    refine det_eq_of_unit_row x ?_ ?_ ?_
    · intro b
      rw [updateRow_self]
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb, Pi.single_apply]
    · intro b
      rw [transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
    · intro a b hb
      by_cases ha : a = x
      · subst ha
        rw [updateRow_self, transpose_apply, hM₃, gmatW_out (fun h => hxT h.2)]
        simp [hb, Pi.single_apply]
      · rw [updateRow_ne ha, transpose_apply, transpose_apply]
        exact hmain b a hb ha
  show (p : ℤ) ^ (S.card - 1) * M.det = (p : ℤ) * M₃.det
  rw [← d1, ← d2, d3]

def tri (w : V → V → ℕ) : List V → List (List ℕ)
  | [] => []
  | x :: rest => rest.map (w x) :: tri w rest

theorem tri_congr {w w' : V → V → ℕ} : ∀ (l : List V), (∀ a ∈ l, ∀ b ∈ l, w a b = w' a b) →
    tri w l = tri w' l
  | [], _ => rfl
  | x :: rest, h => by
    unfold tri
    rw [tri_congr rest (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    congr 1
    exact List.map_congr_left (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))

theorem sumL_eq : ∀ l : List ℕ, Enum.sumL l = l.sum
  | [] => rfl
  | a :: l => by
    show Nat.add a (Enum.sumL l) = (a :: l).sum
    rw [sumL_eq l, List.sum_cons]; rfl

theorem zipW_map (p ci : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.zipW p ci (l.map f) (l.map g) = l.map (fun b => p * f b + ci * g b)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul ci (g b)) :: Enum.zipW p ci (l.map f) (l.map g) = _
    rw [zipW_map p ci f g l]; rfl

theorem elimMu_map (p mu0 : ℕ) (f g : V → ℕ) : ∀ l : List V,
    Enum.elimMu p mu0 (l.map f) (l.map g) = l.map (fun b => p * f b + g b * mu0)
  | [] => rfl
  | b :: l => by
    show Nat.add (Nat.mul p (f b)) (Nat.mul (g b) mu0) :: Enum.elimMu p mu0 (l.map f) (l.map g) = _
    rw [elimMu_map p mu0 f g l]; rfl

theorem elimRows_tri (p : ℕ) (w : V → V → ℕ) (x : V) : ∀ l : List V,
    Enum.elimRows p (l.map (w x)) (tri w l) = tri (fun a b => p * w a b + w x a * w x b) l
  | [] => rfl
  | a :: l => by
    show Enum.zipW p (w x a) (l.map (w a)) (l.map (w x)) ::
      Enum.elimRows p (l.map (w x)) (tri w l) = _
    rw [elimRows_tri p w x l, zipW_map]
    rfl

theorem detQ_spec : ∀ (fuel : ℕ) (vs : List V) (μ : V → ℕ) (w : V → V → ℕ), vs.Nodup → vs ≠ [] →
    vs.length ≤ fuel → (∀ a ∈ vs, ∀ b ∈ vs, w a b = w b a) →
    0 < (Enum.detQ fuel (vs.map μ) (tri w vs)).2 ∧
    detW μ w vs.toFinset * ((Enum.detQ fuel (vs.map μ) (tri w vs)).2 : ℤ) =
      ((Enum.detQ fuel (vs.map μ) (tri w vs)).1 : ℤ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vs μ w _ hne hlen _
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest => simp at hlen
  | succ fuel ih =>
    intro vs μ w hnd hne hlen hsym
    cases vs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hxr : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hndr : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hS : (x :: rest).toFinset.erase x = rest.toFinset := by
        rw [List.toFinset_cons, Finset.erase_insert]
        simpa using hxr
      have hxS : x ∈ (x :: rest).toFinset := by simp
      have hcard : (x :: rest).toFinset.card = rest.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd]; rfl
      have hpiv : pivot μ w (x :: rest).toFinset x = μ x + Enum.sumL (rest.map (w x)) := by
        unfold pivot
        rw [hS, sumL_eq, List.sum_toFinset _ hndr]
      generalize hp : μ x + Enum.sumL (rest.map (w x)) = p at hpiv
      have hunf : Enum.detQ (fuel + 1) ((x :: rest).map μ) (tri w (x :: rest)) =
          bif Nat.beq p 0 then (0, 1) else
          match rest.map μ with
          | [] => (μ x, 1)
          | _ :: _ =>
            ((Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).1,
             Nat.mul (Enum.detQ fuel (Enum.elimMu p (μ x) (rest.map μ) (rest.map (w x)))
                (Enum.elimRows p (rest.map (w x)) (tri w rest))).2
               (Nat.pow p (Nat.sub (rest.map μ).length 1))) := by
        rw [← hp]; rfl
      rw [hunf]
      cases hb : Nat.beq p 0 with
      | true =>
        have hp0 : p = 0 := Nat.eq_of_beq_eq_true hb
        simp only [cond_true]
        refine ⟨Nat.one_pos, ?_⟩
        rw [detW_eq_zero_of_pivot hxS (by rw [hpiv, hp0])]
        simp
      | false =>
        have hp0 : p ≠ 0 := Nat.ne_of_beq_eq_false hb
        have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
        simp only [cond_false]
        have helim := detW_elim (μ := μ) (w := w) hxS
        rw [hpiv, hS, hcard, Nat.add_sub_cancel] at helim
        cases rest with
        | nil =>
          simp only [List.map_nil]
          refine ⟨Nat.one_pos, ?_⟩
          have hd : detW μ w [x].toFinset = (p : ℤ) := by
            simpa [detW_empty] using helim
          have hpx : p = μ x := by rw [← hp]; simp [Enum.sumL]
          rw [hd, hpx]; simp
        | cons y rest' =>
          simp only [List.map_cons]
          have hrest : (y :: rest') ≠ [] := by simp
          have hlen' : (y :: rest').length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hsymx : ∀ a ∈ (y :: rest'), w x a = w a x := fun a ha =>
            hsym x List.mem_cons_self a (List.mem_cons_of_mem _ ha)
          have e1 : Enum.elimMu p (μ x) ((y :: rest').map μ) ((y :: rest').map (w x)) =
              (y :: rest').map (elimMuF p μ w x) := by
            rw [elimMu_map]
            refine List.map_congr_left ?_
            intro a ha
            unfold elimMuF
            rw [hsymx a ha]
          have e2 : Enum.elimRows p ((y :: rest').map (w x)) (tri w (y :: rest')) =
              tri (elimW p w x) (y :: rest') := by
            rw [elimRows_tri]
            refine tri_congr _ ?_
            intro a ha b _
            unfold elimW
            rw [hsymx a ha]
          have hsym' : ∀ a ∈ (y :: rest'), ∀ b ∈ (y :: rest'), elimW p w x a b = elimW p w x b a := by
            intro a ha b hb
            unfold elimW
            rw [hsym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
              hsymx a ha, hsymx b hb]
            ring
          have hIH := ih (y :: rest') (elimMuF p μ w x) (elimW p w x) hndr hrest hlen' hsym'
          simp only [List.map_cons] at e1 e2 hIH
          rw [e1, e2]
          obtain ⟨hpos, hval⟩ := hIH
          refine ⟨Nat.mul_pos hpos (Nat.pow_pos (Nat.pos_of_ne_zero hp0)), ?_⟩
          have hlen2 : (List.length (μ y :: List.map μ rest')).sub 1 = rest'.length := by
            show (List.map μ rest').length + 1 - 1 = rest'.length
            simp
          have hk : (y :: rest').length = rest'.length + 1 := rfl
          rw [hk, pow_succ] at helim
          have hcancel : (p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset =
              detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
            have : (p : ℤ) * ((p : ℤ) ^ rest'.length * detW μ w (x :: y :: rest').toFinset) =
                (p : ℤ) * detW (elimMuF p μ w x) (elimW p w x) (y :: rest').toFinset := by
              rw [← helim]; ring
            exact mul_left_cancel₀ hpZ this
          rw [hlen2]
          show detW μ w (x :: y :: rest').toFinset * ((_ * p ^ rest'.length : ℕ) : ℤ) = _
          rw [← hval, ← hcancel]
          push_cast
          ring

end A340708F

namespace A340708F

open Matrix Finset OMA.S_oeis_a340708

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsRes (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ) : Prop :=
  ∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A,
    (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)

theorem IsRes.swap {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hst : s ≠ t)
    (h : IsRes w A s t r) : IsRes w A t s r := by
  obtain ⟨f, hr, hf⟩ := h
  refine ⟨fun x => -f x, by rw [hr]; ring, ?_⟩
  intro x hx
  have h1 := hf x hx
  have h2 : (∑ c ∈ A, (w x c : ℚ) * (-f x - -f c)) = -(∑ c ∈ A, (w x c : ℚ) * (f x - f c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [h2, h1]
  by_cases hxs : x = s
  · subst hxs
    simp [hst]
  · by_cases hxt : x = t
    · simp [hxt, Ne.symm hst]
    · simp [hxs, hxt]

theorem green {w : V → V → ℕ} (hw : Symm w) (A : Finset V) (f g : V → ℚ) :
    ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) =
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) := by
  have key : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) = 0 := by
    have h1 : ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) =
        ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) := Finset.sum_comm
    have h2 : ∑ x ∈ A, ∑ c ∈ A, (w c x : ℚ) * (f c * g x - g c * f x) =
        -∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hw c x]; ring
    linarith
  have hdiff : ∑ x ∈ A, g x * (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) -
      ∑ x ∈ A, f x * (∑ c ∈ A, (w x c : ℚ) * (g x - g c)) =
      ∑ x ∈ A, ∑ c ∈ A, (w x c : ℚ) * (f x * g c - g x * f c) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  linarith

theorem res_of_potential {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (y : V → ℤ) (D : ℤ)
    (hy : ∀ x ∈ A, x ≠ t → (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then D else 0)
    {r : ℚ} (hr : IsRes w A s t r) : (D : ℚ) * r = ((y s - y t : ℤ) : ℚ) := by
  obtain ⟨f, hrf, hf⟩ := hr
  have hg := green hw A (fun x => f x - f t) (fun x => (y x : ℚ))
  have hL : ∑ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
      (y s : ℚ) - (y t : ℚ) := by
    have e : ∀ x ∈ A, (y x : ℚ) * (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
        (if x = s then (y x : ℚ) else 0) - (if x = t then (y x : ℚ) else 0) := by
      intro x hx
      have e1 : (∑ c ∈ A, (w x c : ℚ) * ((f x - f t) - (f c - f t))) =
          ∑ c ∈ A, (w x c : ℚ) * (f x - f c) :=
        Finset.sum_congr rfl (fun c _ => by ring)
      rw [e1, hf x hx]
      by_cases hxs : x = s
      · have hxt : x ≠ t := fun h => hst (hxs.symm.trans h)
        simp [hxs, hst]
      · by_cases hxt : x = t
        · simp [hxt, Ne.symm hst]
        · simp [hxs, hxt]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' A s, Finset.sum_ite_eq' A t]
    simp [hs, ht]
  have hR : ∑ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
      (f s - f t) * (D : ℚ) := by
    have e : ∀ x ∈ A, (f x - f t) * (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
        if x = s then (f s - f t) * (D : ℚ) else 0 := by
      intro x hx
      by_cases hxt : x = t
      · have hxs : x ≠ s := fun h => hst (h.symm.trans hxt)
        rw [if_neg hxs, hxt]; simp
      · have h1 := hy x hx hxt
        have h2 : (∑ c ∈ A, (w x c : ℚ) * ((y x : ℚ) - (y c : ℚ))) =
            ((∑ c ∈ A, (w x c : ℤ) * (y x - y c) : ℤ) : ℚ) := by push_cast; rfl
        rw [h2, h1]
        by_cases hxs : x = s
        · simp [hxs]
        · simp [hxs]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' A s]
    simp [hs]
  have hg' : (y s : ℚ) - (y t : ℚ) = (f s - f t) * (D : ℚ) := by
    rw [← hL, ← hR]; exact hg
  rw [hrf]; push_cast; linarith

theorem den_dvd_of_mul_eq_int {r : ℚ} {q : ℕ} (hq : 0 < q) {z : ℤ} (h : (q : ℚ) * r = (z : ℚ)) :
    r.den ∣ q := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hr : r = Rat.divInt z (q : ℤ) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hq')]
    push_cast
    linarith
  have := Rat.den_dvd z (q : ℤ)
  rw [← hr] at this
  exact_mod_cast this

theorem den_dvd_tau {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) (hpos : 0 < tau w A t) :
    r.den ∣ (tau w A t).toNat := by
  set S := A.erase t with hS
  set M := gmat w A S with hM
  have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hst, hs⟩
  have htS : t ∉ S := by simp [hS]
  let y : V → ℤ := fun x => adjugate M x s
  have hMy : ∀ x, ∑ b, M x b * y b = if x = s then tau w A t else 0 := by
    intro x
    have h1 := congrFun (congrFun (mul_adjugate M) x) s
    rw [Matrix.mul_apply] at h1
    rw [h1]
    simp [Matrix.smul_apply, Matrix.one_apply, tau, hM, hS]
  have hyt : y t = 0 := by
    have h1 := hMy t
    have h2 : ∑ b, M t b * y b = y t := by
      rw [Finset.sum_eq_single t]
      · rw [hM, gmat_row_not_mem htS]; simp
      · intro b _ hb
        rw [hM, gmat_row_not_mem htS]; simp [hb]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [h2] at h1
    rw [h1, if_neg (Ne.symm hst)]
  have hpot : ∀ x ∈ A, x ≠ t →
      (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = if x = s then tau w A t else 0 := by
    intro x hx hxt
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxt, hx⟩
    rw [← hMy x]

    have r1 : ∑ b, M x b * y b = ∑ b ∈ S, M x b * y b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro b _ hb
      have hxb : x ≠ b := fun e => hb (e ▸ hxS)
      have : M x b = 0 := by
        rw [hM]; unfold gmat; simp [hb, hxb]
      rw [this, zero_mul]
    have r2 : ∑ b ∈ S, M x b * y b =
        (deg w A x : ℤ) * y x - ∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
      rw [← Finset.add_sum_erase _ _ hxS]
      have d : M x x = (deg w A x : ℤ) := by rw [hM]; unfold gmat; simp [hxS]
      have o : ∑ b ∈ S.erase x, M x b * y b = -∑ b ∈ S.erase x, (w x b : ℤ) * y b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hbS : b ∈ S := Finset.mem_of_mem_erase hb
        have hxb : x ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
        have : M x b = -(w x b : ℤ) := by rw [hM]; unfold gmat; simp [hxS, hbS, hxb]
        rw [this]; ring
      rw [d, o]; ring

    have l1 : (∑ c ∈ A, (w x c : ℤ) * (y x - y c)) = ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) := by
      symm
      refine Finset.sum_erase A ?_
      simp
    have l2 : ∑ c ∈ A.erase x, (w x c : ℤ) * (y x - y c) =
        (deg w A x : ℤ) * y x - ∑ c ∈ A.erase x, (w x c : ℤ) * y c := by
      unfold deg
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => by ring)
    have l3 : ∑ c ∈ A.erase x, (w x c : ℤ) * y c = ∑ c ∈ S.erase x, (w x c : ℤ) * y c := by
      have htx : t ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxt, ht⟩
      rw [← Finset.add_sum_erase _ _ htx, hyt, mul_zero, zero_add]
      have e : (A.erase x).erase t = S.erase x := by
        ext z; simp only [hS, Finset.mem_erase]; tauto
      rw [e]
    rw [l1, l2, l3, r1, r2]
  have hmain := res_of_potential hw hs ht hst y (tau w A t) hpot hr
  have hcast : (((tau w A t).toNat : ℕ) : ℚ) = ((tau w A t : ℤ) : ℚ) := by
    have : (((tau w A t).toNat : ℕ) : ℤ) = tau w A t := Int.toNat_of_nonneg (le_of_lt hpos)
    exact_mod_cast this
  refine den_dvd_of_mul_eq_int (z := y s - y t) ?_ ?_
  · have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
    exact_mod_cast this
  · rw [hcast]; exact hmain

theorem den_le_of_tau_le {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {s t : V} (hs : s ∈ A)
    (ht : t ∈ A) (hst : s ≠ t) (hc : Conn w A) {r : ℚ} (hr : IsRes w A s t r) {B : ℕ}
    (hB : tau w A t ≤ (B : ℤ)) : r.den ≤ B := by
  have hpos : 0 < tau w A t := tau_pos _ w A t hw ht hc le_rfl
  have hdvd := den_dvd_tau hw hs ht hst hr hpos
  have h1 : r.den ≤ (tau w A t).toNat :=
    Nat.le_of_dvd (by
      have : (0 : ℤ) < ((tau w A t).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hpos
      exact_mod_cast this) hdvd
  have h2 : (tau w A t).toNat ≤ B := by
    have : (((tau w A t).toNat : ℕ) : ℤ) ≤ (B : ℤ) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]; exact hB
    exact_mod_cast this
  exact le_trans h1 h2

end General

section Circuit

variable {n : ℕ}

def wOf (R : Resistors n) : Vertex n → Vertex n → ℕ :=
  fun a b => (Finset.univ.filter (fun e : Fin n => R e = (a, b) ∨ R e = (b, a))).card

def AOf (R : Resistors n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => ∃ e : Fin n, (R e).1 = x ∨ (R e).2 = x)

theorem wOf_symm (R : Resistors n) : Symm (wOf R) := by
  intro a b
  unfold wOf
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem mem_AOf_fst (R : Resistors n) (e : Fin n) : (R e).1 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inl rfl⟩

theorem mem_AOf_snd (R : Resistors n) (e : Fin n) : (R e).2 ∈ AOf R := by
  unfold AOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, Or.inr rfl⟩

theorem sum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n)
    (h : Vertex n → ℚ) :
    ∑ c ∈ AOf R, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, ((if (R e).1 = x then h (R e).2 else 0) + (if (R e).2 = x then h (R e).1 else 0)) := by
  have e1 : ∀ c, (wOf R x c : ℚ) * h c =
      ∑ e : Fin n, if R e = (x, c) ∨ R e = (c, x) then h c else 0 := by
    intro c
    unfold wOf
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hl := hloop e
  have h1 := mem_AOf_fst R e
  have h2 := mem_AOf_snd R e
  rcases hRe : R e with ⟨a, b⟩
  rw [hRe] at hl h1 h2
  simp only at hl h1 h2
  simp only [Prod.mk.injEq]
  by_cases hax : a = x
  · have hbx : b ≠ x := fun hb => hl (hax.trans hb.symm)
    have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
        if b = c then h c else 0 := by
      intro c _
      simp [hax, hbx]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) b]
    simp [hax, hbx, h2]
  · by_cases hbx : b = x
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) =
          if a = c then h c else 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (AOf R) a]
      simp [hax, hbx, h1]
    · have e2 : ∀ c ∈ AOf R, (if (a = x ∧ b = c) ∨ (a = c ∧ b = x) then h c else 0) = 0 := by
        intro c _
        simp [hax, hbx]
      rw [Finset.sum_congr rfl e2]
      simp [hax, hbx]

theorem wOf_self (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) (x : Vertex n) :
    wOf R x x = 0 := by
  unfold wOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  have : R e = (x, x) := by tauto
  exact hloop e (by rw [this])

theorem dsum_wOf (R : Resistors n) (hloop : ∀ e, (R e).1 ≠ (R e).2) :
    dsum (wOf R) (AOf R) = 2 * n := by
  have hdeg : ∀ x ∈ AOf R, (deg (wOf R) (AOf R) x : ℚ) =
      ∑ e : Fin n, ((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) := by
    intro x _
    have h1 : deg (wOf R) (AOf R) x = ∑ c ∈ AOf R, wOf R x c := by
      unfold deg
      exact Finset.sum_erase _ (wOf_self R hloop x)
    rw [h1]
    push_cast
    have := sum_wOf R hloop x (fun _ => 1)
    simpa using this
  have hq : (dsum (wOf R) (AOf R) : ℚ) = ((2 * n : ℕ) : ℚ) := by
    unfold dsum
    push_cast
    rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
    have he2 : ∀ e : Fin n, (∑ x ∈ AOf R,
        (((if (R e).1 = x then 1 else 0) + (if (R e).2 = x then 1 else 0)) : ℚ)) = 2 := by
      intro e
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq (AOf R) (R e).1, Finset.sum_ite_eq (AOf R) (R e).2]
      simp [mem_AOf_fst R e, mem_AOf_snd R e]
      norm_num
    rw [Finset.sum_congr rfl (fun e _ => he2 e)]
    simp
    ring
  exact_mod_cast hq

theorem bridge (hn : 0 < n) {r : ℚ} (h : IsResistance n r) :
    ∃ (w : Vertex n → Vertex n → ℕ) (A : Finset (Vertex n)) (s t : Vertex n),
      Symm w ∧ s ∈ A ∧ t ∈ A ∧ s ≠ t ∧ Conn w A ∧ dsum w A = 2 * n ∧ IsRes w A s t r := by
  obtain ⟨R, s, t, hst, hpaths, volt, hr, hkcl⟩ := h
  have hloop : ∀ e, (R e).1 ≠ (R e).2 := by
    intro e
    obtain ⟨len, vs, path, _, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    rcases hsteps j with h1 | h1
    · rw [hj] at h1; rw [h1]; exact hne
    · rw [hj] at h1; rw [h1]; exact Ne.symm hne
  have hw := wOf_symm R

  have hadj : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ j : Fin len, Adj (wOf R) (AOf R) (vs j.castSucc) (vs j.succ) := by
    intro len vs path hinj hsteps j
    have hne : vs j.castSucc ≠ vs j.succ := hinj.ne (ne_of_lt Fin.castSucc_lt_succ)
    have hpos : 0 < wOf R (vs j.castSucc) (vs j.succ) := by
      unfold wOf
      rw [Finset.card_pos]
      exact ⟨path j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsteps j⟩
    rcases hsteps j with h1 | h1
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
    · refine ⟨?_, ?_, hne, hpos⟩
      · have := mem_AOf_snd R (path j); rw [h1] at this; exact this
      · have := mem_AOf_fst R (path j); rw [h1] at this; exact this
  have hreach : ∀ (len : ℕ) (vs : Fin (len + 1) → Vertex n) (path : Fin len → Fin n),
      vs 0 = s → Function.Injective vs →
      (∀ j : Fin len, R (path j) = (vs j.castSucc, vs j.succ) ∨
        R (path j) = (vs j.succ, vs j.castSucc)) →
      ∀ i : Fin (len + 1), Relation.ReflTransGen (Adj (wOf R) (AOf R)) s (vs i) := by
    intro len vs path h0 hinj hsteps i
    induction i using Fin.induction with
    | zero => rw [h0]
    | succ j ih => exact Relation.ReflTransGen.tail ih (hadj len vs path hinj hsteps j)

  have e0 : Fin n := ⟨0, hn⟩
  obtain ⟨len, vs, path, h0, hl, hinj, hsteps, j, hj⟩ := hpaths e0
  have hsA : s ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps 0).1
      rwa [Fin.castSucc_zero, h0] at this
  have htA : t ∈ AOf R := by
    cases len with
    | zero => exact j.elim0
    | succ len' =>
      have := (hadj _ vs path hinj hsteps (Fin.last len')).2.1
      rwa [Fin.succ_last, hl] at this
  have hsymm : ∀ a b, Adj (wOf R) (AOf R) a b → Adj (wOf R) (AOf R) b a := by
    intro a b hab
    exact ⟨hab.2.1, hab.1, Ne.symm hab.2.2.1, by rw [hw b a]; exact hab.2.2.2⟩
  have hrev : ∀ a b, Relation.ReflTransGen (Adj (wOf R) (AOf R)) a b →
      Relation.ReflTransGen (Adj (wOf R) (AOf R)) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  have hfrom : ∀ a ∈ AOf R, Relation.ReflTransGen (Adj (wOf R) (AOf R)) s a := by
    intro a ha
    unfold AOf at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨e, he⟩ := ha
    obtain ⟨len, vs, path, h0, _, hinj, hsteps, j, hj⟩ := hpaths e
    have hr1 := hreach len vs path h0 hinj hsteps j.castSucc
    have hr2 := hreach len vs path h0 hinj hsteps j.succ
    rcases hsteps j with h1 | h1
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr1
      · rw [h1] at he; rw [← he]; exact hr2
    · rw [hj] at h1
      rcases he with he | he
      · rw [h1] at he; rw [← he]; exact hr2
      · rw [h1] at he; rw [← he]; exact hr1
  have hconn : Conn (wOf R) (AOf R) := by
    intro a ha b hb
    exact Relation.ReflTransGen.trans
      (hrev _ _ (hfrom a ha)) (hfrom b hb)
  refine ⟨wOf R, AOf R, s, t, hw, hsA, htA, hst, hconn, dsum_wOf R hloop, volt, hr, ?_⟩
  intro x _
  rw [← hkcl x]
  have := sum_wOf R hloop x (fun c => volt x - volt c)
  rw [this]

end Circuit

end A340708F

namespace A340708F.Enum

theorem nb_eq (c k : ℕ) : nb c k = c / 2 ^ k % 2 := by
  show (c >>> k) % 2 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem nb_le (c k : ℕ) : nb c k ≤ 1 := by
  rw [nb_eq]; omega

theorem testBit_eq (c k : ℕ) : c.testBit k = decide (nb c k = 1) := by
  rw [nb_eq]; exact Nat.testBit_eq_decide_div_mod_eq

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem blt_false {a b : ℕ} (h : ¬a < b) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; exact h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

def Pre (C : Cls) (p b c : ℕ) : Prop := p ≤ C.P ∧ c >>> (C.P - p) = b

theorem pb_full (C : Cls) (c q : ℕ) : pb C.P c q = nb c (C.P - 1 - q) := rfl

theorem pb_pre {C : Cls} {p b c q : ℕ} (h : Pre C p b c) (hq : q < p) :
    pb p b q = nb c (C.P - 1 - q) := by
  obtain ⟨hp, hb⟩ := h
  show nb b (p - 1 - q) = _
  rw [← hb]
  show ((c >>> (C.P - p)) >>> (p - 1 - q)) % 2 = (c >>> (C.P - 1 - q)) % 2
  rw [← Nat.shiftRight_add]
  congr 2
  omega

theorem ones_cons (p b q : ℕ) (qs : List ℕ) :
    ones p b (q :: qs) = if q < p then pb p b q + ones p b qs else ones p b qs := by
  show (bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem decd_cons (p q : ℕ) (qs : List ℕ) :
    decd p (q :: qs) = if q < p then decd p qs + 1 else decd p qs := by
  show (bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs) = _
  by_cases h : q < p
  · rw [blt_true h, if_pos h]; rfl
  · rw [blt_false h, if_neg h]; rfl

theorem pb_le (p b q : ℕ) : pb p b q ≤ 1 := nb_le _ _

theorem ones_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) : ∀ L : List ℕ, ones p b L ≤ ones C.P c L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons]
    have ih := ones_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

theorem decd_le {C : Cls} {p b c : ℕ} (h : Pre C p b c) :
    ∀ L : List ℕ, decd p L + ones C.P c L ≤ L.length + ones p b L
  | [] => le_rfl
  | q :: qs => by
    rw [ones_cons, ones_cons, decd_cons]
    have ih := decd_le h qs
    by_cases hq : q < p
    · have hqP : q < C.P := lt_of_lt_of_le hq h.1
      rw [if_pos hq, if_pos hq, if_pos hqP, pb_pre h hq, pb_full]
      simp only [List.length_cons]
      omega
    · rw [if_neg hq, if_neg hq]
      have := pb_le C.P c q
      simp only [List.length_cons]
      split_ifs <;> omega

structure WF (C : Cls) : Prop where
  vgt : 1 < C.v
  vlt : C.v < 16
  plen : C.pairs.length = C.P
  dlen : C.degs.length = C.v
  ilen : C.inc.length = C.v
  posOK : ∀ i j, i < j → j < C.v →
    pos C.v i j < C.P ∧ C.pairs.getD (pos C.v i j) (0, 0) = (i, j)
  pairOK : ∀ q, q < C.P → (C.pairs.getD q (0, 0)).1 < (C.pairs.getD q (0, 0)).2 ∧
    (C.pairs.getD q (0, 0)).2 < C.v ∧
    pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 = q
  incOK : ∀ i, i < C.v → C.inc.getD i [] =
    ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j)

theorem WF.of_wf {C : Cls} (h : wf C = true) : WF C := by
  unfold wf at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨lt_of_blt h1, lt_of_blt h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, ?_, ?_, ?_⟩
  · intro i j hij hj
    have := h6 i (lt_trans hij hj) j hj
    rw [blt_true hij] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨lt_of_blt a, ?_⟩
    exact Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)
  · intro q hq
    obtain ⟨⟨a, b⟩, c⟩ := h7 q hq
    exact ⟨lt_of_blt a, lt_of_blt b, Nat.eq_of_beq_eq_true c⟩
  · intro i hi
    have := h8 i hi
    simpa using this

theorem getD_nil_of_le {α : Type} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem inc_len {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    (C.inc.getD i []).length ≤ C.v - 1 := by
  rw [hwf.incOK i hi, List.length_map]
  have : ((List.range C.v).filter (fun j => !(Nat.beq j i))).length < (List.range C.v).length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp
  rw [List.length_range] at this
  omega

theorem inc_lt {C : Cls} (hwf : WF C) {i : ℕ} (hi : i < C.v) :
    ∀ q ∈ C.inc.getD i [], q < C.P := by
  intro q hq
  rw [hwf.incOK i hi, List.mem_map] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [List.mem_filter, List.mem_range] at hj
  obtain ⟨hjv, hne⟩ := hj
  have hji : j ≠ i := by
    intro e; subst e; simp at hne
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact (hwf.posOK i j h hjv).1
  · rw [blt_false h]
    have : j < i := by omega
    exact (hwf.posOK j i this hi).1

def BadDeg (C : Cls) (c : ℕ) : Prop :=
  ∃ i, i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0

theorem over_bad {C : Cls} (hwf : WF C) {p b c i : ℕ} (h : Pre C p b c) (ho : ovr C p b i = true) :
    i < C.v ∧ ones C.P c (C.inc.getD i []) ≠ C.degs.getD i 0 := by
  have hi : i < C.v := by
    by_contra hcon
    have hcon' : C.v ≤ i := not_lt.mp hcon
    have e1 : C.inc.getD i [] = [] := getD_nil_of_le (by rw [hwf.ilen]; exact hcon')
    have e2 : C.degs.getD i 0 = 0 := getD_nil_of_le (by rw [hwf.dlen]; exact hcon')
    unfold ovr at ho
    rw [e1, e2] at ho
    simp [ones, decd] at ho
  refine ⟨hi, ?_⟩
  have h1 := ones_le h (C.inc.getD i [])
  have h2 := decd_le h (C.inc.getD i [])
  have h3 := inc_len hwf hi
  unfold ovr at ho
  rw [Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · have := lt_of_blt ho
    omega
  · have := lt_of_blt ho
    change C.v - 1 - C.degs.getD i 0 <
      decd p (C.inc.getD i []) - ones p b (C.inc.getD i []) at this
    omega

def spos (C : Cls) (s k : ℕ) : ℕ :=
  upos C.v (sg s (C.pairs.getD k (0, 0)).1) (sg s (C.pairs.getD k (0, 0)).2)

theorem walk_cons (v s p b i j : ℕ) (rest : List (ℕ × ℕ)) (q : ℕ) :
    walk v s p b ((i, j) :: rest) q =
      (bif Nat.blt q p then
        bif Nat.blt (upos v (sg s i) (sg s j)) p then
          bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
            walk v s p b rest (Nat.add q 1)
          else Nat.beq (pb p b q) 1
        else false
      else false) := rfl

theorem walk_spec {C : Cls} {s p b c : ℕ} (h : Pre C p b c) :
    ∀ (rest : List (ℕ × ℕ)) (q : ℕ), walk C.v s p b rest q = true →
      ∃ k, k < rest.length ∧ q + k < p ∧
        (∀ k', k' < k → nb c (C.P - 1 - (q + k')) =
          nb c (C.P - 1 - upos C.v (sg s (rest.getD k' (0, 0)).1) (sg s (rest.getD k' (0, 0)).2))) ∧
        nb c (C.P - 1 - (q + k)) = 1 ∧
        nb c (C.P - 1 - upos C.v (sg s (rest.getD k (0, 0)).1) (sg s (rest.getD k (0, 0)).2)) = 0
  | [], q, hw => by cases hw
  | (i, j) :: rest, q, hw => by
    rw [walk_cons] at hw
    cases h1 : Nat.blt q p with
    | false => rw [h1] at hw; cases hw
    | true =>
      rw [h1] at hw
      simp only [cond_true] at hw
      have hq : q < p := lt_of_blt h1
      cases h2 : Nat.blt (upos C.v (sg s i) (sg s j)) p with
      | false => rw [h2] at hw; cases hw
      | true =>
        rw [h2] at hw
        simp only [cond_true] at hw
        have hu : upos C.v (sg s i) (sg s j) < p := lt_of_blt h2
        rw [pb_pre h hq, pb_pre h hu] at hw
        cases h3 : Nat.beq (nb c (C.P - 1 - q)) (nb c (C.P - 1 - upos C.v (sg s i) (sg s j))) with
        | true =>
          rw [h3] at hw
          simp only [cond_true] at hw
          have heq := Nat.eq_of_beq_eq_true h3
          obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h rest (q + 1) hw
          refine ⟨k + 1, by simp only [List.length_cons]; omega, by omega, ?_, ?_, ?_⟩
          · intro k' hk'
            cases k' with
            | zero => simpa using heq
            | succ k'' =>
              have := hk3 k'' (by omega)
              rw [List.getD_cons_succ]
              rw [show q + (k'' + 1) = q + 1 + k'' by omega]
              exact this
          · rw [show q + (k + 1) = q + 1 + k by omega]; exact hk4
          · rw [List.getD_cons_succ]; exact hk5
        | false =>
          rw [h3] at hw
          simp only [cond_false] at hw
          have hx : nb c (C.P - 1 - q) = 1 := Nat.eq_of_beq_eq_true hw
          have hne := Nat.ne_of_beq_eq_false h3
          have hy := nb_le c (C.P - 1 - upos C.v (sg s i) (sg s j))
          refine ⟨0, by simp, by omega, ?_, ?_, ?_⟩
          · intro k' hk'; omega
          · simpa using hx
          · simp only [List.getD_cons_zero]
            omega

def SymLt (C : Cls) (c : ℕ) : Prop :=
  ∃ s, permOK C s = true ∧ ∃ k, k < C.P ∧
    (∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k')) ∧
    nb c (C.P - 1 - k) = 1 ∧ nb c (C.P - 1 - spos C s k) = 0

theorem sym_lt {C : Cls} (hwf : WF C) {s p b c : ℕ} (h : Pre C p b c)
    (hs : symCheck C s p b = true) : SymLt C c := by
  unfold symCheck at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hperm, hwalk⟩ := hs
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := walk_spec h C.pairs 0 hwalk
  refine ⟨s, hperm, k, by rw [← hwf.plen]; exact hk1, ?_, ?_, ?_⟩
  · intro k' hk'
    have := hk3 k' hk'
    simpa [spos] using this
  · simpa using hk4
  · exact hk5

def Closed (C : Cls) (B : ℕ) (exc : List ℕ) (c : ℕ) : Prop :=
  BadDeg C c ∨ SymLt C c ∨ leafCheck C B exc c = true

theorem nodeStep_stop {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {p b c hi hj : ℕ}
    {certs r : List ℕ} (h : Pre C p b c) (hs : nodeStep C p b hi hj certs = Step.stop r) :
    Closed C B exc c := by
  unfold nodeStep at hs
  cases ho : (ovr C p b hi || ovr C p b hj) with
  | true =>
    rw [Bool.or_eq_true] at ho
    rcases ho with ho | ho
    · exact Or.inl ⟨hi, over_bad hwf h ho⟩
    · exact Or.inl ⟨hj, over_bad hwf h ho⟩
  | false =>
    rw [ho] at hs
    simp only [cond_false] at hs
    cases certs with
    | nil => cases hs
    | cons c' cs =>
      simp only at hs
      cases hm : Nat.beq (Nat.mod c' 1048576) 0 with
      | false => rw [hm] at hs; cases hs
      | true =>
        rw [hm] at hs
        simp only [cond_true] at hs
        cases hsym : symCheck C (Nat.div c' 1048576) p b with
        | false => rw [hsym] at hs; cases hs
        | true => exact Or.inr (Or.inl (sym_lt hwf h hsym))

theorem visit_sound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hi hj : ℕ) (certs certs' : List ℕ),
      visit C B exc ps p b hi hj certs = some certs' → p + ps.length = C.P →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c
  | [], p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hpP : p = C.P := by simpa using hlen
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      cases hl : leafCheck C B exc b with
      | false => rw [hl] at hv; cases hv
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        rw [hcb]
        exact Or.inr (Or.inr hl)
  | (i, j) :: rest, p, b, hi, hj, certs, certs', hv, hlen, c, hpre => by
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    rw [visit] at hv
    cases hn : nodeStep C p b hi hj certs with
    | stop r => exact nodeStep_stop hwf ⟨by omega, hpre⟩ hn
    | fail => rw [hn] at hv; cases hv
    | cont certs1 =>
      rw [hn] at hv
      simp only at hv
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      cases h0 : visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs1 with
      | none => rw [h0] at hv; cases hv
      | some c1 =>
        rw [h0] at hv
        simp only at hv
        rcases hd with hd | hd
        · exact visit_sound hwf rest (p + 1) (2 * b) i j certs1 c1 h0 hlen' c hd
        · exact visit_sound hwf rest (p + 1) (2 * b + 1) i j c1 certs' hv hlen' c hd

def RootOK (C : Cls) (B : ℕ) (exc : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ certs certs', visit C B exc (C.pairs.drop r.1) r.1 r.2.1 r.2.2.1 r.2.2.2 certs = some certs'

def RootsOK (C : Cls) (B : ℕ) (exc : List ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ r ∈ l, RootOK C B exc r

theorem visitList_ok {C : Cls} {B : ℕ} {exc : List ℕ} :
    ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (certs : List ℕ),
      visitList C B exc roots certs = true → RootsOK C B exc roots
  | [], _, _, r, hr => by cases hr
  | (p, b, hi, hj) :: rest, certs, h, r, hr => by
    rw [visitList] at h
    cases hv : visit C B exc (C.pairs.drop p) p b hi hj certs with
    | none => rw [hv] at h; cases h
    | some c1 =>
      rw [hv] at h
      simp only at h
      rcases List.mem_cons.mp hr with hr' | hr'
      · subst hr'; exact ⟨certs, c1, hv⟩
      · exact visitList_ok rest c1 h r hr'

theorem RootsOK.of_chk {C : Cls} {B : ℕ} {exc : List ℕ}
    {ch : List (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : chk C B exc ch = true) : RootsOK C B exc ch.1 :=
  visitList_ok _ _ h

theorem RootsOK.append {C : Cls} {B : ℕ} {exc : List ℕ} {l1 l2 : List (ℕ × ℕ × ℕ × ℕ)}
    (h1 : RootsOK C B exc l1) (h2 : RootsOK C B exc l2) : RootsOK C B exc (l1 ++ l2) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

theorem tiles_cover (P : ℕ) : ∀ (roots : List (ℕ × ℕ × ℕ × ℕ)) (nxt : ℕ),
    tiles P roots nxt = true → ∀ c, nxt ≤ c → c < 2 ^ P →
      ∃ r ∈ roots, r.1 ≤ P ∧ c >>> (P - r.1) = r.2.1
  | [], nxt, h, c, h1, h2 => by
    have : nxt = 2 ^ P := Nat.eq_of_beq_eq_true h
    omega
  | (p, b, hi, hj) :: rest, nxt, h, c, h1, h2 => by
    have h' : (Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
        tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨ha, hb⟩, hc⟩ := h'
    have hpP : p ≤ P := Nat.le_of_ble_eq_true ha
    have hlo : b <<< (P - p) = nxt := Nat.eq_of_beq_eq_true hb
    by_cases hlt : c < (b + 1) <<< (P - p)
    · refine ⟨(p, b, hi, hj), List.mem_cons_self, hpP, ?_⟩
      show c >>> (P - p) = b
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.shiftLeft_eq] at hlo hlt
      exact Nat.div_eq_of_lt_le (by omega) hlt
    · obtain ⟨r, hr, hr2⟩ := tiles_cover P rest _ hc c (not_lt.mp hlt) h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hr2⟩

theorem allClosed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ} {roots : List (ℕ × ℕ × ℕ × ℕ)}
    (ht : tiles C.P roots 0 = true) (hr : RootsOK C B exc roots) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c := by
  intro c hc
  obtain ⟨r, hrm, hrP, hpre⟩ := tiles_cover C.P roots 0 ht c (Nat.zero_le _) hc
  obtain ⟨certs, certs', hv⟩ := hr r hrm
  refine visit_sound hwf _ _ _ _ _ certs certs' hv ?_ c hpre
  rw [List.length_drop, hwf.plen]
  omega

end A340708F.Enum

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

structure Lab (C : Cls) (w : V → V → ℕ) (A : Finset V) (e : ℕ → V) : Prop where
  inj : ∀ i, i < C.v → ∀ j, j < C.v → e i = e j → i = j
  mem : ∀ x, x ∈ A ↔ ∃ i, i < C.v ∧ e i = x
  deg : ∀ i, i < C.v → deg w A (e i) = C.degs.getD i 0

def IsCode (C : Cls) (w : V → V → ℕ) (e : ℕ → V) (c : ℕ) : Prop :=
  c < 2 ^ C.P ∧ ∀ i j, i < j → j < C.v → nb c (C.P - 1 - pos C.v i j) = w (e i) (e j)

theorem nbeq_iff (j i : ℕ) : (!(Nat.beq j i)) = true ↔ j ≠ i := by
  cases h : Nat.beq j i with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem code_upos {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) {i j : ℕ} (hi : i < C.v) (hj : j < C.v) (hij : i ≠ j) :
    nb c (C.P - 1 - upos C.v i j) = w (e i) (e j) := by
  unfold upos
  by_cases h : i < j
  · rw [blt_true h]; exact hc.2 i j h hj
  · rw [blt_false h]
    have h' : j < i := by omega
    rw [hw (e i) (e j)]
    exact hc.2 j i h' hi

theorem Lab.memA {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) : e i ∈ A := (hl.mem _).mpr ⟨i, hi, rfl⟩

theorem erase_eq {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e) {i : ℕ}
    (hi : i < C.v) :
    A.erase (e i) = (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).toFinset := by
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    nbeq_iff, hl.mem]
  constructor
  · rintro ⟨hne, k, hk, rfl⟩
    exact ⟨k, ⟨hk, fun h => hne (by rw [h])⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
    exact ⟨fun h => hji (hl.inj j hj i hi h), j, hj, rfl⟩

theorem nodup_others {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} (hl : Lab C w A e)
    (i : ℕ) : (((List.range C.v).filter (fun j => !(Nat.beq j i))).map e).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro x hx y hy hxy
  rw [List.mem_filter, List.mem_range] at hx hy
  exact hl.inj x hx.1 y hy.1 hxy

theorem ones_full (C : Cls) (c : ℕ) : ∀ L : List ℕ, (∀ q ∈ L, q < C.P) →
    ones C.P c L = (L.map (fun q => nb c (C.P - 1 - q))).sum
  | [], _ => rfl
  | q :: qs, h => by
    rw [ones_cons, if_pos (h q List.mem_cons_self), pb_full,
      ones_full C c qs (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    simp

theorem deg_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) {i : ℕ} (hi : i < C.v) :
    deg w A (e i) = ones C.P c (C.inc.getD i []) := by
  rw [ones_full C c _ (inc_lt hwf hi), hwf.incOK i hi]
  unfold deg
  rw [erase_eq hl hi, List.sum_toFinset _ (nodup_others hl i), List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro j hj
  rw [List.mem_filter, List.mem_range, nbeq_iff] at hj
  simp only [Function.comp]
  exact (code_upos hw hc hi hj.1 (Ne.symm hj.2)).symm

theorem not_bad {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) : ¬BadDeg C c := by
  rintro ⟨i, hi, hne⟩
  exact hne (by rw [← deg_code hwf hw hl hc hi, hl.deg i hi])

theorem exists_bits : ∀ (P : ℕ) (β : ℕ → ℕ), (∀ q, q < P → β q ≤ 1) →
    ∃ c, c < 2 ^ P ∧ ∀ q, q < P → nb c (P - 1 - q) = β q := by
  intro P
  induction P with
  | zero => intro β _; exact ⟨0, by simp, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ P ih =>
    intro β hβ
    obtain ⟨c0, hc0, hb⟩ := ih β (fun q hq => hβ q (by omega))
    have hP := hβ P (by omega)
    refine ⟨2 * c0 + β P, by rw [pow_succ]; omega, ?_⟩
    intro q hq
    by_cases hqP : q = P
    · subst hqP
      rw [show q + 1 - 1 - q = 0 by omega, nb_eq]
      simp only [pow_zero, Nat.div_one]
      omega
    · have hq' : q < P := by omega
      rw [show P + 1 - 1 - q = 1 + (P - 1 - q) by omega]
      show ((2 * c0 + β P) >>> (1 + (P - 1 - q))) % 2 = β q
      rw [Nat.shiftRight_add]
      have : (2 * c0 + β P) >>> 1 = c0 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [this]
      exact hb q hq'

theorem exists_code {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    (hs : Simple w A) (hl : Lab C w A e) : ∃ c, IsCode C w e c := by
  obtain ⟨c, hc, hb⟩ := exists_bits C.P
    (fun q => w (e (C.pairs.getD q (0, 0)).1) (e (C.pairs.getD q (0, 0)).2)) (by
      intro q hq
      obtain ⟨h1, h2, _⟩ := hwf.pairOK q hq
      refine hs _ (hl.memA (lt_trans h1 h2)) _ (hl.memA h2) ?_
      intro h
      have := hl.inj _ (lt_trans h1 h2) _ h2 h
      omega)
  refine ⟨c, hc, ?_⟩
  intro i j hij hj
  obtain ⟨h1, h2⟩ := hwf.posOK i j hij hj
  rw [hb _ h1, h2]

theorem perm_facts {C : Cls} {s : ℕ} (h : permOK C s = true) :
    (∀ i, i < C.v → sg s i < C.v ∧ C.degs.getD (sg s i) 0 = C.degs.getD i 0) ∧
    (∀ i, i < C.v → ∀ j, j < C.v → sg s i = sg s j → i = j) := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ⟨lt_of_blt (h1 i hi).1, Nat.eq_of_beq_eq_true (h1 i hi).2⟩, ?_⟩
  intro i hi j hj hij
  rcases h2 i hi j hj with h | h
  · exact Nat.eq_of_beq_eq_true h
  · rw [hij] at h
    have : Nat.beq (sg s j) (sg s j) = true := by simp
    rw [this] at h
    simp at h

theorem lab_perm {C : Cls} {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {s : ℕ}
    (hl : Lab C w A e) (hp : permOK C s = true) : Lab C w A (fun i => e (sg s i)) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    exact p2 i hi j hj (hl.inj _ (p1 i hi).1 _ (p1 j hj).1 h)
  · intro x
    rw [hl.mem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have himg : (Finset.range C.v).image (sg s) = Finset.range C.v := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact Finset.mem_range.mpr (p1 i (Finset.mem_range.mp hi)).1
        · rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          exact p2 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
      have hk' : k ∈ (Finset.range C.v).image (sg s) := by
        rw [himg]; exact Finset.mem_range.mpr hk
      rw [Finset.mem_image] at hk'
      obtain ⟨i, hi, hik⟩ := hk'
      exact ⟨i, Finset.mem_range.mp hi, by rw [hik]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨sg s i, (p1 i hi).1, rfl⟩
  · intro i hi
    rw [hl.deg _ (p1 i hi).1, (p1 i hi).2]

theorem code_perm {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P) : nb c' (C.P - 1 - k) = nb c (C.P - 1 - spos C s k) := by
  obtain ⟨p1, p2⟩ := perm_facts hp
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK k hk
  have hi : (C.pairs.getD k (0, 0)).1 < C.v := lt_trans h1 h2
  have := hc'.2 _ _ h1 h2
  rw [h3] at this
  rw [this]
  unfold spos
  rw [code_upos hw hc (p1 _ hi).1 (p1 _ h2).1]
  intro h
  have := p2 _ hi _ h2 h
  omega

theorem lt_of_symLt {C : Cls} (hwf : WF C) {w : V → V → ℕ} {e : ℕ → V} {s c c' : ℕ} (hw : Symm w)
    (hp : permOK C s = true) (hc : IsCode C w e c) (hc' : IsCode C w (fun i => e (sg s i)) c')
    {k : ℕ} (hk : k < C.P)
    (h1 : ∀ k', k' < k → nb c (C.P - 1 - k') = nb c (C.P - 1 - spos C s k'))
    (h2 : nb c (C.P - 1 - k) = 1) (h3 : nb c (C.P - 1 - spos C s k) = 0) : c' < c := by
  refine Nat.lt_of_testBit (C.P - 1 - k) ?_ ?_ ?_
  · rw [testBit_eq, code_perm hwf hw hp hc hc' hk, h3]; rfl
  · rw [testBit_eq, h2]; rfl
  · intro j hj
    by_cases hjP : j < C.P
    · have hk' : C.P - 1 - j < k := by omega
      have e1 := code_perm hwf hw hp hc hc' (k := C.P - 1 - j) (by omega)
      have e2 := h1 (C.P - 1 - j) hk'
      rw [show C.P - 1 - (C.P - 1 - j) = j by omega] at e1 e2
      rw [testBit_eq, testBit_eq, e1, ← e2]
    · have hP : 2 ^ C.P ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc'.1 hP),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc.1 hP)]

theorem class_closed {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) : ∀ (c : ℕ) (e : ℕ → V), Lab C w A e → IsCode C w e c →
      ∃ e' c', Lab C w A e' ∧ IsCode C w e' c' ∧ leafCheck C B exc c' = true := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro e hl hc
    rcases hall c hc.1 with hbad | hsym | hleaf
    · exact absurd hbad (not_bad hwf hw hl hc)
    · obtain ⟨s, hp, k, hk, h1, h2, h3⟩ := hsym
      have hl' := lab_perm hl hp
      obtain ⟨c', hc'⟩ := exists_code hwf hs hl'
      exact ih c' (lt_of_symLt hwf hw hp hc hc' hk h1 h2 h3) _ hl' hc'
    · exact ⟨e, c, hl, hc, hleaf⟩

theorem tri_range' (w : V → V → ℕ) (e : ℕ → V) : ∀ (n k : ℕ),
    tri w ((List.range' k n).map e) =
      (List.range' k n).map (fun i => (List.range' (i + 1) (k + n - 1 - i)).map (fun j => w (e i) (e j)))
  | 0, k => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, List.map_cons]
    show ((List.range' (k + 1) n).map e).map (w (e k)) :: tri w ((List.range' (k + 1) n).map e) = _
    rw [tri_range' w e n (k + 1), List.map_map]
    congr 1
    · rw [show k + (n + 1) - 1 - k = n by omega]; rfl
    · refine List.map_congr_left ?_
      intro i _
      rw [show k + 1 + n - 1 - i = k + (n + 1) - 1 - i by omega]

theorem rowsOf_eq {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hc : IsCode C w e c) :
    rowsOf C.v C.P c = tri w ((List.range' 0 C.v).map e) := by
  rw [tri_range', rowsOf, List.range_eq_range']
  refine List.map_congr_left ?_
  intro i hi
  have hiv : i < C.v := by
    have := List.mem_range'_1.mp hi; omega
  unfold rowOf
  rw [show 0 + C.v - 1 - i = C.v - 1 - i by omega]
  refine List.map_congr_left ?_
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  exact hc.2 i j (by omega) (by omega)

theorem tauLe_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) :
    tau w A (e 0) ≤ (B : ℤ) := by
  have hv := hwf.vgt
  have h0 : e 0 ∈ A := hl.memA (by omega)
  set rest := (List.range' 1 (C.v - 1)).map e with hrest
  have hrange : List.range' 0 C.v = 0 :: List.range' 1 (C.v - 1) := by
    have : C.v = (C.v - 1) + 1 := by omega
    rw [this, List.range'_succ]; simp
  have hrows : rowsOf C.v C.P c = rest.map (fun a => w a (e 0)) :: tri w rest := by
    rw [rowsOf_eq hc, hrange, List.map_cons]
    show rest.map (w (e 0)) :: tri w rest = _
    congr 1
    refine List.map_congr_left ?_
    intro a _
    exact hw (e 0) a
  have hmem : ∀ x, x ∈ rest ↔ ∃ j, 1 ≤ j ∧ j < C.v ∧ e j = x := by
    intro x
    rw [hrest, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := List.mem_range'_1.mp hj
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, List.mem_range'_1.mpr (by omega), rfl⟩
  have hnd : rest.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    have hx' := List.mem_range'_1.mp hx
    have hy' := List.mem_range'_1.mp hy
    exact hl.inj x (by omega) y (by omega) hxy
  have hne : rest ≠ [] := by
    intro h
    have : rest.length = 0 := by rw [h]; rfl
    rw [hrest, List.length_map, List.length_range'] at this
    omega
  have hlen : rest.length ≤ C.v := by
    rw [hrest, List.length_map, List.length_range']; omega
  have hfin : rest.toFinset = A.erase (e 0) := by
    ext x
    rw [List.mem_toFinset, hmem, Finset.mem_erase, hl.mem]
    constructor
    · rintro ⟨j, h1, h2, rfl⟩
      refine ⟨fun h => ?_, j, h2, rfl⟩
      have := hl.inj j h2 0 (by omega) h
      omega
    · rintro ⟨hne0, j, hj, rfl⟩
      refine ⟨j, ?_, hj, rfl⟩
      by_contra hcon
      have : j = 0 := by omega
      exact hne0 (by rw [this])
  have hspec := detQ_spec C.v rest (fun a => w a (e 0)) w hnd hne hlen
    (fun a _ b _ => hw a b)
  unfold tauLe at ht
  rw [hrows] at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨_, hle⟩ := ht
  have hle' : (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 ≤
      B * (detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 := Nat.le_of_ble_eq_true hle
  obtain ⟨hpos, hval⟩ := hspec
  rw [tau_eq_detW h0, ← hfin]
  have hposZ : (0 : ℤ) < ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hpos
  have hleZ : ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).1 : ℤ) ≤
      (B : ℤ) * ((detQ C.v (rest.map (fun a => w a (e 0))) (tri w rest)).2 : ℤ) := by
    exact_mod_cast hle'
  rw [← hval] at hleZ
  exact le_of_mul_le_mul_right hleZ hposZ

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem exists_lab {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V}
    (hd : degs w A = (C.degs : Multiset ℕ)) : ∃ e, Lab C w A e := by
  have hperm : (A.toList.map (deg w A)).Perm C.degs := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact hd
  obtain ⟨l, hlp, hlm⟩ := exists_perm_map (deg w A) C.degs A.toList hperm
  have hlen : l.length = C.v := by
    rw [← hwf.dlen, ← hlm, List.length_map]
  have hnd : l.Nodup := hlp.nodup_iff.mpr A.nodup_toList
  have hne : l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; have := hwf.vgt; omega
  obtain ⟨x0, _⟩ := List.exists_mem_of_ne_nil l hne
  refine ⟨fun i => l.getD i x0, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  · intro x
    rw [← Finset.mem_toList, ← hlp.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · intro i hi
    have hi' : i < l.length := by omega
    show deg w A (l.getD i x0) = C.degs.getD i 0
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by rw [hwf.dlen]; exact hi)]
    have : (l.map (deg w A))[i]'(by rw [List.length_map]; exact hi') = deg w A l[i] := by
      simp
    rw [← this]
    congr 1

theorem class_bound {C : Cls} (hwf : WF C) {B : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) {w : V → V → ℕ} {A : Finset V} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) {g : V} (hg : g ∈ A) :
    tau w A g ≤ (B : ℤ) ∨ ∃ e c, Lab C w A e ∧ IsCode C w e c ∧ c ∈ exc := by
  obtain ⟨e, hl⟩ := exists_lab hwf hd
  obtain ⟨c, hc⟩ := exists_code hwf hs hl
  obtain ⟨e', c', hl', hc', hleaf⟩ := class_closed hwf hall hw hs c e hl hc
  unfold leafCheck at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · left
    rw [tau_ground hw hg (hl'.memA (i := 0) (by have := hwf.vgt; omega))]
    exact tauLe_sound hwf hw hl' hc' h
  · right
    exact ⟨e', c', hl', hc', by simpa using h⟩

theorem exc_tau {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V} {c B : ℕ}
    (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c) (ht : tauLe C B c = true) {g : V}
    (hg : g ∈ A) : tau w A g ≤ (B : ℤ) := by
  rw [tau_ground hw hg (hl.memA (i := 0) (by have := hwf.vgt; omega))]
  exact tauLe_sound hwf hw hl hc ht

theorem pairsOK_get (C : Cls) (T c : ℕ) : ∀ (ps : List (ℕ × ℕ)) (cs : List (ℕ × ℕ × List ℕ)),
    pairsOK C T c ps cs = true → ∀ k, k < ps.length →
      ∃ cert, pairOK C T c (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 cert = true
  | [], _, _, k, hk => by simp at hk
  | (a, b) :: ps, [], h, _, _ => by cases h
  | (a, b) :: ps, cert :: cs, h, k, hk => by
    have h' : (pairOK C T c a b cert && pairsOK C T c ps cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact ⟨cert, by simpa using h'.1⟩
    | succ k' =>
      have := pairsOK_get C T c ps cs h'.2 k' (by simp only [List.length_cons] at hk; omega)
      simpa using this

theorem degSum_cons (C : Cls) (c i j : ℕ) (js : List ℕ) :
    degSum C c i (j :: js) = if j = i then degSum C c i js
      else nb c (C.P - 1 - upos C.v i j) + degSum C c i js := by
  show (bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lapSum_cons (C : Cls) (c : ℕ) (ys : List ℕ) (i j : ℕ) (js : List ℕ) :
    lapSum C c ys i (j :: js) = if j = i then lapSum C c ys i js
      else nb c (C.P - 1 - upos C.v i j) * ys.getD j 0 + lapSum C c ys i js := by
  show (bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)) = _
  cases h : Nat.beq j i with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl

theorem lap_list {C : Cls} {w : V → V → ℕ} {e : ℕ → V} {c : ℕ} (hw : Symm w)
    (hc : IsCode C w e c) (ys : List ℕ) {i : ℕ} (hi : i < C.v) :
    ∀ J : List ℕ, (∀ k ∈ J, k < C.v) →
      ((degSum C c i J : ℕ) : ℤ) * (ys.getD i 0 : ℤ) - ((lapSum C c ys i J : ℕ) : ℤ) =
        (J.map (fun k => (w (e i) (e k) : ℤ) * ((ys.getD i 0 : ℤ) - (ys.getD k 0 : ℤ)))).sum
  | [], _ => by simp [degSum, lapSum]
  | j :: js, h => by
    have ih := lap_list hw hc ys hi js (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [degSum_cons, lapSum_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hji : j = i
    · rw [if_pos hji, if_pos hji, hji]; ring
    · rw [if_neg hji, if_neg hji,
        code_upos hw hc hi (h j List.mem_cons_self) (Ne.symm hji)]
      push_cast
      ring

theorem pairOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T a b : ℕ} {cert : ℕ × ℕ × List ℕ} (hw : Symm w) (hl : Lab C w A e) (hc : IsCode C w e c)
    (ha : a < C.v) (hb : b < C.v) (hab : a ≠ b) (hok : pairOK C T c a b cert = true) {r : ℚ}
    (hr : IsRes w A (e a) (e b) r) : r.den ≤ T := by
  obtain ⟨D, q, ys⟩ := cert
  unfold pairOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hD, hq⟩, hqT⟩, hyab⟩, hdiv⟩, hrows⟩ := hok
  have hD' : 0 < D := lt_of_blt hD
  have hq' : 0 < q := lt_of_blt hq
  have hqT' : q ≤ T := Nat.le_of_ble_eq_true hqT
  have hyab' : ys.getD b 0 ≤ ys.getD a 0 := Nat.le_of_ble_eq_true hyab
  have hdiv' : (q * (ys.getD a 0 - ys.getD b 0)) % D = 0 := Nat.eq_of_beq_eq_true hdiv

  classical
  let ι : V → ℕ := fun x => if h : ∃ k, k < C.v ∧ e k = x then Classical.choose h else 0
  have hι : ∀ k, k < C.v → ι (e k) = k := by
    intro k hk
    have hex : ∃ k', k' < C.v ∧ e k' = e k := ⟨k, hk, rfl⟩
    have hspec := Classical.choose_spec hex
    show (if h : ∃ k', k' < C.v ∧ e k' = e k then Classical.choose h else 0) = k
    rw [dif_pos hex]
    exact hl.inj _ hspec.1 _ hk hspec.2
  let y : V → ℤ := fun x => (ys.getD (ι x) 0 : ℤ)
  have hy : ∀ k, k < C.v → y (e k) = (ys.getD k 0 : ℤ) := by
    intro k hk
    show ((ys.getD (ι (e k)) 0 : ℕ) : ℤ) = _
    rw [hι k hk]
  have hA : A = (Finset.range C.v).image e := by
    ext x
    rw [hl.mem, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  have hsum : ∀ i, i < C.v → (∑ x ∈ A, (w (e i) x : ℤ) * (y (e i) - y x)) =
      ((degSum C c i (List.range C.v) : ℕ) : ℤ) * (ys.getD i 0 : ℤ) -
        ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by
    intro i hi
    rw [lap_list hw hc ys hi (List.range C.v) (fun k hk => List.mem_range.mp hk), hA,
      Finset.sum_image (fun x hx z hz hxz =>
        hl.inj x (Finset.mem_range.mp hx) z (Finset.mem_range.mp hz) hxz),
      ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    refine List.map_congr_left ?_
    intro k hk
    rw [hy i hi, hy k (List.mem_range.mp hk)]
  have hpot : ∀ x ∈ A, x ≠ e b →
      (∑ z ∈ A, (w x z : ℤ) * (y x - y z)) = if x = e a then (D : ℤ) else 0 := by
    intro x hx hxb
    obtain ⟨i, hi, rfl⟩ := (hl.mem x).mp hx
    have hib : i ≠ b := fun h => hxb (by rw [h])
    rw [hsum i hi]
    rcases hrows i hi with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) hib
    · have h' := Nat.eq_of_beq_eq_true h
      have h'' : degSum C c i (List.range C.v) * ys.getD i 0 =
          lapSum C c ys i (List.range C.v) + (bif Nat.beq i a then D else 0) := h'
      by_cases hia : i = a
      · subst hia
        have : Nat.beq i i = true := by simp
        rw [this] at h''
        simp only [cond_true] at h''
        rw [if_pos rfl]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) + D : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
      · have hne : e i ≠ e a := fun h => hia (hl.inj i hi a ha h)
        have hbeq : Nat.beq i a = false := by
          cases hh : Nat.beq i a with
          | true => exact absurd (Nat.eq_of_beq_eq_true hh) hia
          | false => rfl
        rw [hbeq] at h''
        simp only [cond_false, Nat.add_zero] at h''
        rw [if_neg hne]
        have hz : ((degSum C c i (List.range C.v) * ys.getD i 0 : ℕ) : ℤ) =
            ((lapSum C c ys i (List.range C.v) : ℕ) : ℤ) := by rw [h'']
        push_cast at hz
        linarith
  have hea : e a ∈ A := hl.memA ha
  have heb : e b ∈ A := hl.memA hb
  have hne : e a ≠ e b := fun h => hab (hl.inj a ha b hb h)
  have hmain := res_of_potential hw hea heb hne y (D : ℤ) hpot hr
  rw [hy a ha, hy b hb] at hmain
  obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hdiv'
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have hzq : (q : ℚ) * r = ((z : ℤ) : ℚ) := by
    have h1 : ((q * (ys.getD a 0 - ys.getD b 0) : ℕ) : ℚ) = ((D * z : ℕ) : ℚ) := by rw [hz]
    rw [Nat.cast_mul, Nat.cast_sub hyab', Nat.cast_mul] at h1
    have h2 : (D : ℚ) * r = (ys.getD a 0 : ℚ) - (ys.getD b 0 : ℚ) := by
      rw [show ((D : ℤ) : ℚ) = (D : ℚ) from by norm_cast] at hmain
      rw [hmain]; push_cast; ring
    have h3 : (D : ℚ) * ((q : ℚ) * r) = (D : ℚ) * (z : ℚ) := by
      rw [← h1, ← h2]; ring
    have := mul_left_cancel₀ hDq h3
    rw [this]; norm_cast
  have hdvd := den_dvd_of_mul_eq_int hq' hzq
  exact le_trans (Nat.le_of_dvd hq' hdvd) hqT'

theorem excOK_sound {C : Cls} (hwf : WF C) {w : V → V → ℕ} {A : Finset V} {e : ℕ → V}
    {c T : ℕ} {certs : List (ℕ × ℕ × List ℕ)} (hw : Symm w) (hl : Lab C w A e)
    (hc : IsCode C w e c) (hok : excOK C T c certs = true) {s t : V} (hs : s ∈ A) (ht : t ∈ A)
    (hst : s ≠ t) {r : ℚ} (hr : IsRes w A s t r) : r.den ≤ T := by
  obtain ⟨i, hi, rfl⟩ := (hl.mem s).mp hs
  obtain ⟨j, hj, rfl⟩ := (hl.mem t).mp ht
  have hij : i ≠ j := fun h => hst (by rw [h])
  have key : ∀ a b, a < b → b < C.v → ∀ r', IsRes w A (e a) (e b) r' → r'.den ≤ T := by
    intro a b hab hb r' hr'
    obtain ⟨h1, h2⟩ := hwf.posOK a b hab hb
    obtain ⟨cert, hcert⟩ := pairsOK_get C T c C.pairs certs hok (pos C.v a b)
      (by rw [hwf.plen]; exact h1)
    rw [h2] at hcert
    exact pairOK_sound hwf hw hl hc (lt_trans hab hb) hb (by omega) hcert hr'
  by_cases h : i < j
  · exact key i j h hj r hr
  · exact key j i (by omega) hi r (hr.swap hst)

end Enum

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

def ExcOK (C : Cls) (Bmax T c : ℕ) : Prop :=
  tauLe C Bmax c = true ∧ ∃ certs, excOK C T c certs = true

theorem excs_nil {P : ℕ → Prop} : ∀ c ∈ ([] : List ℕ), P c :=
  fun _ h => absurd h List.not_mem_nil

theorem excs_cons {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : P a) (ht : ∀ c ∈ l, P c) :
    ∀ c ∈ a :: l, P c :=
  List.forall_mem_cons.mpr ⟨h, ht⟩

theorem class_sb {C : Cls} (hwf : wf C = true) {B Bmax T S : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hB : B ≤ S) (hBm : Bmax ≤ S) (w : V → V → ℕ) (A : Finset V) (g : V) (hw : Symm w)
    (hs : Simple w A) (hg : g ∈ A) (hd : degs w A = (C.degs : Multiset ℕ)) :
    tau w A g ≤ (S : ℤ) := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd hg with h | ⟨e, c, hl, hc, hmem⟩
  · have : (B : ℤ) ≤ (S : ℤ) := by exact_mod_cast hB
    exact le_trans h this
  · have h := exc_tau (WF.of_wf hwf) hw hl hc (hexc c hmem).1 hg
    have : (Bmax : ℤ) ≤ (S : ℤ) := by exact_mod_cast hBm
    exact le_trans h this

theorem class_den {C : Cls} (hwf : wf C = true) {B Bmax T : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hBT : B ≤ T) {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) (hsA : s ∈ A) (htA : t ∈ A)
    (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) : r.den ≤ T := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd htA with h | ⟨e, c, hl, hcode, hmem⟩
  · exact le_trans (den_le_of_tau_le hw hsA htA hst hc hr h) hBT
  · obtain ⟨_, certs, hok⟩ := hexc c hmem
    exact excOK_sound (WF.of_wf hwf) hw hl hcode hok hsA htA hst hr

end Enum

end A340708F

namespace A340708F.Enum

def fld (x i4 : Nat) : Nat := Nat.mod (Nat.shiftRight x i4) 16

def packL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 16 (packL l))

def swp (s a4 b4 : Nat) : Nat :=
  Nat.add (Nat.sub s (Nat.add (Nat.shiftLeft (fld s a4) a4) (Nat.shiftLeft (fld s b4) b4)))
    (Nat.add (Nat.shiftLeft (fld s b4) a4) (Nat.shiftLeft (fld s a4) b4))

def expd : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, sw, s =>
    bif Nat.beq sw 0 then s
    else expd fuel (Nat.shiftRight sw 8)
      (swp s (Nat.mul 4 (Nat.mod sw 16)) (Nat.mul 4 (Nat.mod (Nat.shiftRight sw 4) 16)))

def idp : Nat := 18364758544493064720

def enc (v i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 4 i) (Nat.shiftLeft (Nat.mul 4 j) 6))
    (Nat.shiftLeft (bif Nat.beq (Nat.add j 1) v then Nat.sub (Nat.sub v 1) i else 0) 12)

def fpL (v : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: rest => enc v i j :: fpL v rest

def bitsF (c : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => nb c k :: bitsF c n (Nat.sub k 1)

def mixRow (S : Nat) : List Nat → List Nat → List Nat
  | x :: xs, a :: as => Nat.add (Nat.mul S x) a :: mixRow S xs as
  | _, _ => []

def zeros : Nat → List (List Nat)
  | 0 => []
  | n + 1 => List.replicate n 0 :: zeros n

inductive St where
  | start
  | run (fuel acc S : Nat) (mus : List Nat) (A : List (List Nat))
  | done (r : Bool)

def stepBits (v B : Nat) (bits : List Nat) : St → St
  | St.start => St.run v 1 1 bits (zeros (Nat.sub v 1))
  | St.run (fuel + 1) acc S (m0 :: ms) (a :: as) =>
    bif Nat.beq (Nat.add m0 (sumL (mixRow S bits a))) 0 then St.done (Nat.blt 0 acc) else
    match ms with
    | [] => St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))
    | _ :: _ =>
      St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S bits a))) (Nat.sub ms.length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S bits a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S bits a))) m0 ms (mixRow S bits a))
        (elimRows (Nat.add m0 (sumL (mixRow S bits a))) (mixRow S bits a) as)
  | St.run _ _ _ _ _ => St.done false
  | St.done r => St.done r

def resOf : St → Bool
  | St.done r => r
  | _ => false

def stepE (v B b' e : Nat) (st : St) : St :=
  bif Nat.beq (Nat.shiftRight e 12) 0 then st
  else stepBits v B (bitsF b' (Nat.shiftRight e 12) (Nat.sub (Nat.shiftRight e 12) 1)) st

def leafG (C : Cls) (B : Nat) (exc : List Nat) (b : Nat) (st : St) : Bool :=
  resOf (stepBits C.v B [] st) || exc.contains b

def certStep (C : Cls) (p b : Nat) : List Nat → Step
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 4096) 0 then
      (bif symCheck C (expd 16 (Nat.div c 4096) idp) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

def nodeG (C : Cls) (p b : Nat) (certs : List Nat) (k : List Nat → Option (List Nat)) :
    Option (List Nat) :=
  match certStep C p b certs with
  | Step.stop r => some r
  | Step.fail => none
  | Step.cont certs' => k certs'

def kids (dl dh : Bool) (k0 k1 : List Nat → Option (List Nat)) (certs : List Nat) :
    Option (List Nat) :=
  match (bif dl then some certs else k0 certs) with
  | none => none
  | some c1 => bif dh then some c1 else k1 c1

def visitG (C : Cls) (B : Nat) (exc : List Nat) :
    List Nat → Nat → Nat → Nat → Nat → St → List Nat → Option (List Nat)
  | [], p, b, _, _, st, certs =>
    nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none)
  | e :: rest, p, b, hr, lr, st, certs =>
    nodeG C p b certs (kids
      (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
        (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        (stepE C.v B (Nat.mul 2 b) e st) cs)
      (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
        (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
          (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
        lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs))

def stW (v B p b : Nat) : List Nat → Nat → St → St
  | [], _, st => st
  | e :: es, q, st =>
    bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
    else st

def roomH (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (C.degs.getD k 0) (ones p b (C.inc.getD k [])))

def roomL (C : Cls) (p b : Nat) : List Nat :=
  (List.range' 0 C.v).map (fun k => Nat.sub (Nat.sub (Nat.sub C.v 1) (C.degs.getD k 0))
    (Nat.sub (decd p (C.inc.getD k [])) (ones p b (C.inc.getD k []))))

def visitRoot (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) (p b : Nat)
    (certs : List Nat) : Option (List Nat) :=
  bif (List.range C.v).any (fun i => ovr C p b i) then some certs
  else visitG C B exc (fp.drop p) p b (packL (roomH C p b)) (packL (roomL C p b))
    (stW C.v B p b fp 0 St.start) certs

def runG (C : Cls) (B : Nat) (exc : List Nat) (fp : List Nat) : List Nat → List Nat → Nat → Nat
  | [], certs, nxt => bif certs.isEmpty then nxt else 0
  | r :: rest, certs, nxt =>
    bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq (Nat.shiftLeft (Nat.sub r (Nat.pow 2 (Nat.log2 r))) (Nat.sub C.P (Nat.log2 r))) nxt then
      match visitRoot C B exc fp (Nat.log2 r) (Nat.sub r (Nat.pow 2 (Nat.log2 r))) certs with
      | some c1 => runG C B exc fp rest c1
          (Nat.shiftLeft (Nat.add (Nat.sub r (Nat.pow 2 (Nat.log2 r))) 1) (Nat.sub C.P (Nat.log2 r)))
      | none => 0
    else 0

def ckG (C : Cls) (B : Nat) (exc : List Nat) (lo : Nat) (roots certs : List Nat) : Nat :=
  bif C.degs.all (fun d => Nat.blt d 16) then runG C B exc (fpL C.v C.pairs) roots certs lo else 0

def wf2 (C : Cls) : Bool :=
  Nat.beq (C.pairs.getD 0 (Nat.sub C.v 1, 0)).1 0 &&
  (List.range C.P).all (fun q =>
    Nat.beq (C.pairs.getD (Nat.add q 1) (Nat.sub C.v 1, 0)).1
      (bif Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v then Nat.add (C.pairs.getD q (0, 0)).1 1
       else (C.pairs.getD q (0, 0)).1))

def rowPairs (i : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | n + 1, j, acc => (i, j) :: rowPairs i n (Nat.add j 1) acc

def allPairs (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => rowPairs i (Nat.sub (Nat.sub v 1) i) (Nat.add i 1) (allPairs v n (Nat.add i 1))

def mkCls (v : Nat) (degs : List Nat) : Cls where
  v := v
  P := Nat.div (Nat.mul v (Nat.sub v 1)) 2
  pairs := allPairs v v 0
  inc := (List.range v).map (fun i =>
    ((List.range v).filter (fun j => !(Nat.beq j i))).map (fun j => upos v i j))
  degs := degs

end A340708F.Enum

namespace A340708F.Enum

theorem nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem nbeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b with
  | true => rfl
  | false => exact absurd h (Nat.ne_of_beq_eq_false hb)

theorem packL_cons (a : ℕ) (l : List ℕ) : packL (a :: l) = a + 16 * packL l := rfl

theorem fld_eq (x i4 : ℕ) : fld x i4 = x / 2 ^ i4 % 16 := by
  show (x >>> i4) % 16 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem pack_add (f g h : ℕ → ℕ) : ∀ (n s : ℕ), (∀ k, s ≤ k → k < s + n → f k + g k = h k) →
    packL ((List.range' s n).map f) + packL ((List.range' s n).map g) =
      packL ((List.range' s n).map h)
  | 0, _, _ => rfl
  | n + 1, s, hk => by
    have ih := pack_add f g h n (s + 1) (fun k h1 h2 => hk k (by omega) (by omega))
    have h0 := hk s (le_refl _) (by omega)
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, packL_cons, packL_cons,
      packL_cons]
    omega

theorem pack_ind (i : ℕ) : ∀ (n s : ℕ),
    packL ((List.range' s n).map (fun k => if k = i then 1 else 0)) =
      if s ≤ i ∧ i < s + n then 16 ^ (i - s) else 0
  | 0, s => by
    have : ¬(s ≤ i ∧ i < s + 0) := by omega
    rw [if_neg this]
    rfl
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, packL_cons, pack_ind i n (s + 1)]
    by_cases h1 : s = i
    · subst h1
      have h2 : ¬(s + 1 ≤ s ∧ s < s + 1 + n) := by omega
      have h3 : s ≤ s ∧ s < s + (n + 1) := by omega
      rw [if_pos rfl, if_neg h2, if_pos h3, Nat.sub_self]
      rfl
    · rw [if_neg h1]
      by_cases h2 : s + 1 ≤ i ∧ i < s + 1 + n
      · have h3 : s ≤ i ∧ i < s + (n + 1) := by omega
        rw [if_pos h2, if_pos h3]
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]
        omega
      · have h3 : ¬(s ≤ i ∧ i < s + (n + 1)) := by omega
        rw [if_neg h2, if_neg h3]

theorem fld_pack (f : ℕ → ℕ) (hf : ∀ k, f k < 16) : ∀ (n s i : ℕ), s ≤ i → i < s + n →
    fld (packL ((List.range' s n).map f)) (4 * (i - s)) = f i
  | 0, s, i, h1, h2 => by omega
  | n + 1, s, i, h1, h2 => by
    rw [List.range'_succ, List.map_cons, packL_cons, fld_eq]
    have hs := hf s
    by_cases h : i = s
    · subst h
      rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one]
      omega
    · have ih := fld_pack f hf n (s + 1) i (by omega) (by omega)
      rw [fld_eq] at ih
      have e : 4 * (i - s) = 4 + 4 * (i - (s + 1)) := by omega
      rw [e, pow_add, ← Nat.div_div_eq_div_mul]
      have e2 : (f s + 16 * packL ((List.range' (s + 1) n).map f)) / 2 ^ 4 =
          packL ((List.range' (s + 1) n).map f) := by
        norm_num
        omega
      rw [e2]
      exact ih

theorem room_fld {v : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < 16) {i : ℕ} (hi : i < v) :
    fld (packL ((List.range' 0 v).map f)) (4 * i) = f i := by
  have := fld_pack f hf v 0 i (Nat.zero_le _) (by omega)
  rwa [Nat.sub_zero] at this

theorem shl_one (i : ℕ) : 1 <<< (4 * i) = 16 ^ i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_num

theorem room_sub {v : ℕ} {f : ℕ → ℕ} {i j : ℕ} (hi : i < v) (hj : j < v) (hij : i ≠ j)
    (h1 : 1 ≤ f i) (h2 : 1 ≤ f j) :
    packL ((List.range' 0 v).map f) - (1 <<< (4 * i) + 1 <<< (4 * j)) =
      packL ((List.range' 0 v).map
        (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))) := by
  have a1 := pack_add (fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0))
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) f v 0 (by
        intro k _ _
        show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
          ((if k = i then 1 else 0) + (if k = j then 1 else 0)) = f k
        by_cases e1 : k = i
        · subst e1
          rw [if_pos rfl, if_neg hij]
          omega
        · by_cases e2 : k = j
          · subst e2
            rw [if_neg e1, if_pos rfl]
            omega
          · rw [if_neg e1, if_neg e2]
            omega)
  have a2 := pack_add (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
      (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) v 0 (fun _ _ _ => rfl)
  have hi' : 0 ≤ i ∧ i < 0 + v := by omega
  have hj' : 0 ≤ j ∧ j < 0 + v := by omega
  rw [pack_ind i v 0, pack_ind j v 0, if_pos hi', if_pos hj', Nat.sub_zero, Nat.sub_zero] at a2
  rw [shl_one, shl_one]
  omega

theorem shr_two (b x m : ℕ) (hx : x < 2) : (2 * b + x) >>> (m + 1) = b >>> m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, Nat.mul_comm (2 ^ m) 2,
    ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem pb_succ (p b x q : ℕ) (hx : x < 2) (hq : q < p) :
    pb (p + 1) (2 * b + x) q = pb p b q := by
  show ((2 * b + x) >>> (p + 1 - 1 - q)) % 2 = (b >>> (p - 1 - q)) % 2
  have e : p + 1 - 1 - q = (p - 1 - q) + 1 := by omega
  rw [e, shr_two b x _ hx]

theorem pb_last (p b x : ℕ) (hx : x < 2) : pb (p + 1) (2 * b + x) p = x := by
  show ((2 * b + x) >>> (p + 1 - 1 - p)) % 2 = x
  have e : p + 1 - 1 - p = 0 := by omega
  rw [e, Nat.shiftRight_zero]
  omega

theorem ones_step (p b x : ℕ) (hx : x < 2) : ∀ L : List ℕ,
    ones (p + 1) (2 * b + x) L = ones p b L + x * L.count p
  | [] => by
    show 0 = 0 + x * 0
    omega
  | q :: qs => by
    have ih := ones_step p b x hx qs
    rw [ones_cons, ones_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, pb_succ p b x q hx h1, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, pb_last q b x hx, List.count_cons_self, Nat.mul_succ]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem decd_step (p : ℕ) : ∀ L : List ℕ, decd (p + 1) L = decd p L + L.count p
  | [] => rfl
  | q :: qs => by
    have ih := decd_step p qs
    rw [decd_cons, decd_cons, ih]
    by_cases h1 : q < p
    · have h2 : q < p + 1 := by omega
      have h3 : q ≠ p := by omega
      rw [if_pos h1, if_pos h2, List.count_cons_of_ne h3]
      omega
    · by_cases h2 : q = p
      · subst h2
        have h3 : q < q + 1 := by omega
        rw [if_neg h1, if_pos h3, List.count_cons_self]
        omega
      · have h3 : ¬q < p + 1 := by omega
        rw [if_neg h1, if_neg h3, List.count_cons_of_ne h2]

theorem ones_step0 (p b : ℕ) (L : List ℕ) : ones (p + 1) (2 * b) L = ones p b L := by
  have h := ones_step p b 0 (by omega) L
  simpa using h

theorem ones_le_decd (p b : ℕ) : ∀ L : List ℕ, ones p b L ≤ decd p L
  | [] => le_rfl
  | q :: qs => by
    have ih := ones_le_decd p b qs
    have := pb_le p b q
    rw [ones_cons, decd_cons]
    split_ifs <;> omega

theorem mem_inc_left {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD i [] := by
  rw [hwf.incOK i (by omega), List.mem_map]
  refine ⟨j, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hj, ?_⟩
    rw [nbeq_false (by omega : j ≠ i)]
    rfl
  · unfold upos
    rw [blt_true hij]
    rfl

theorem mem_inc_right {C : Cls} (hwf : WF C) {i j : ℕ} (hij : i < j) (hj : j < C.v) :
    pos C.v i j ∈ C.inc.getD j [] := by
  rw [hwf.incOK j hj, List.mem_map]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rw [nbeq_false (by omega : i ≠ j)]
    rfl
  · unfold upos
    rw [blt_false (by omega : ¬j < i)]
    rfl

def RoomH (C : Cls) (p b hr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ hr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.degs.getD k 0 ≤ f k + ones p b (C.inc.getD k [])

def RoomL (C : Cls) (p b lr : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ k, f k < 16) ∧ lr = packL ((List.range' 0 C.v).map f) ∧
    ∀ k, k < C.v → C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
      f k + decd p (C.inc.getD k [])

section step

variable {C : Cls} (hwf : WF C) {p b i j : ℕ} (hpP : p < C.P)
  (hpair : C.pairs.getD p (0, 0) = (i, j))

include hwf hpP hpair

theorem pair_facts : i < j ∧ j < C.v ∧ 1 ≤ (C.inc.getD i []).count p ∧
    1 ≤ (C.inc.getD j []).count p := by
  obtain ⟨h1, h2, h3⟩ := hwf.pairOK p hpP
  rw [hpair] at h1 h2 h3
  have h1' : i < j := h1
  have h2' : j < C.v := h2
  have h3' : pos C.v i j = p := h3
  refine ⟨h1', h2', ?_, ?_⟩
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_left hwf h1' h2')
  · rw [← h3']
    exact List.count_pos_iff.mpr (mem_inc_right hwf h1' h2')

theorem dead_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b + 1) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step p b 1 (by omega) (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step p b 1 (by omega) (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    left
    exact blt_true (by omega)

theorem dead_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = true) :
    ∃ k, ovr C (p + 1) (2 * b) k = true := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle i (by omega)
    have h2 := ones_step0 p b (C.inc.getD i [])
    have h3 := decd_step p (C.inc.getD i [])
    refine ⟨i, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD i 0 <
      decd (p + 1) (C.inc.getD i []) - ones (p + 1) (2 * b) (C.inc.getD i [])
    omega
  · have h0 := Nat.eq_of_beq_eq_true hd
    have h1 := hle j hjv
    have h2 := ones_step0 p b (C.inc.getD j [])
    have h3 := decd_step p (C.inc.getD j [])
    refine ⟨j, ?_⟩
    unfold ovr
    rw [Bool.or_eq_true]
    right
    refine blt_true ?_
    show C.v - 1 - C.degs.getD j 0 <
      decd (p + 1) (C.inc.getD j []) - ones (p + 1) (2 * b) (C.inc.getD j [])
    omega

theorem roomH_non {hr : ℕ} (hH : RoomH C p b hr) : RoomH C (p + 1) (2 * b) hr := by
  obtain ⟨f, hf, he, hle⟩ := hH
  refine ⟨f, hf, he, fun k hk => ?_⟩
  rw [ones_step0]
  exact hle k hk

theorem roomL_edge {lr : ℕ} (hL : RoomL C p b lr) : RoomL C (p + 1) (2 * b + 1) lr := by
  obtain ⟨f, hf, he, hle⟩ := hL
  refine ⟨f, hf, he, fun k hk => ?_⟩
  have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
  have h3 := decd_step p (C.inc.getD k [])
  have h4 := hle k hk
  omega

theorem roomH_edge {hr : ℕ} (hH : RoomH C p b hr)
    (hd : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) = false) :
    RoomH C (p + 1) (2 * b + 1) (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hH
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step p b 1 (by omega) (C.inc.getD k [])
    have h4 := hle k hk
    show C.degs.getD k 0 ≤ f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
      ones (p + 1) (2 * b + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

theorem roomL_non {lr : ℕ} (hL : RoomL C p b lr)
    (hd : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) = false) :
    RoomL C (p + 1) (2 * b) (lr - (1 <<< (4 * i) + 1 <<< (4 * j))) := by
  obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
  obtain ⟨f, hf, rfl, hle⟩ := hL
  rw [room_fld hf (by omega : i < C.v), room_fld hf hjv, Bool.or_eq_false_iff] at hd
  have hfi : 1 ≤ f i := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.1)
  have hfj : 1 ≤ f j := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hd.2)
  refine ⟨fun k => f k - (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k => ?_,
    room_sub (by omega) hjv (by omega) hfi hfj, fun k hk => ?_⟩
  · have := hf k
    show f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) < 16
    omega
  · have h2 := ones_step0 p b (C.inc.getD k [])
    have h3 := decd_step p (C.inc.getD k [])
    have h4 := hle k hk
    show C.v - 1 - C.degs.getD k 0 + ones (p + 1) (2 * b) (C.inc.getD k []) ≤
      f k - (if k = i then 1 else 0) - (if k = j then 1 else 0) +
        decd (p + 1) (C.inc.getD k [])
    by_cases e1 : k = i
    · subst e1
      rw [if_pos rfl, if_neg (by omega : k ≠ j)]
      omega
    · by_cases e2 : k = j
      · subst e2
        rw [if_neg e1, if_pos rfl]
        omega
      · rw [if_neg e1, if_neg e2]
        omega

end step

theorem enc_i (v i j : ℕ) (hi : i < 16) : Nat.mod (enc v i j) 64 = 4 * i := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) % 64 = 4 * i
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_j (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.mod (Nat.shiftRight (enc v i j) 6) 64 = 4 * j := by
  show ((4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 6) % 64
    = 4 * j
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem enc_n (v i j : ℕ) (hi : i < 16) (hj : j < 16) :
    Nat.shiftRight (enc v i j) 12 = (bif Nat.beq (j + 1) v then v - 1 - i else 0) := by
  show (4 * i + (4 * j) <<< 6 + (bif Nat.beq (j + 1) v then v - 1 - i else 0) <<< 12) >>> 12 = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e6 : (2 : ℕ) ^ 6 = 64 := by norm_num
  have e12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [e6, e12]
  omega

theorem stepE_enc (v B b' i j : ℕ) (st : St) (hi : i < 16) (hj : j < 16) (hij : i < j)
    (hjv : j < v) :
    stepE v B b' (enc v i j) st =
      if j + 1 = v then stepBits v B (bitsF b' (v - 1 - i) (v - 1 - i - 1)) st else st := by
  show (bif Nat.beq (Nat.shiftRight (enc v i j) 12) 0 then st
    else stepBits v B (bitsF b' (Nat.shiftRight (enc v i j) 12)
      (Nat.sub (Nat.shiftRight (enc v i j) 12) 1)) st) = _
  rw [enc_n v i j hi hj]
  by_cases h : j + 1 = v
  · rw [if_pos h, nbeq_true h]
    simp only [cond_true]
    rw [nbeq_false (by omega : v - 1 - i ≠ 0)]
    rfl
  · rw [if_neg h, nbeq_false h]
    rfl

theorem fpL_drop (v : ℕ) : ∀ (l : List (ℕ × ℕ)) (p : ℕ), (fpL v l).drop p = fpL v (l.drop p)
  | [], p => by cases p <;> rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, p + 1 => fpL_drop v rest p

theorem drop_getD {α : Type} (d : α) : ∀ (l : List α) (p : ℕ), p < l.length →
    l.drop p = l.getD p d :: l.drop (p + 1)
  | [], p, h => by simp at h
  | a :: l, 0, _ => rfl
  | a :: l, p + 1, h => by
    have := drop_getD d l p (by simpa using h)
    show l.drop p = (a :: l).getD (p + 1) d :: l.drop (p + 1)
    rw [List.getD_cons_succ]
    exact this

theorem getD_default {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d d' : α) :
    l.getD i d = l.getD i d' := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem stW_done (v B p b : ℕ) : ∀ (es : List ℕ) (q : ℕ) (st : St), p ≤ q →
    stW v B p b es q st = st
  | [], _, _, _ => rfl
  | e :: es, q, st, h => by
    show (bif Nat.blt q p then
      stW v B p b es (Nat.add q 1) (stepE v B (Nat.shiftRight b (Nat.sub p (Nat.add q 1))) e st)
      else st) = st
    rw [blt_false (by omega)]
    rfl

theorem stW_succ (v B p b x e : ℕ) (rest : List ℕ) (hx : x < 2) :
    ∀ (es : List ℕ) (q : ℕ) (st : St), q ≤ p → es.drop (p - q) = e :: rest →
      stW v B (p + 1) (2 * b + x) es q st = stepE v B (2 * b + x) e (stW v B p b es q st)
  | [], q, st, _, hd => by simp at hd
  | e0 :: es, q, st, hq, hd => by
    have hL : stW v B (p + 1) (2 * b + x) (e0 :: es) q st = (bif Nat.blt q (p + 1) then
        stW v B (p + 1) (2 * b + x) es (q + 1)
          (stepE v B ((2 * b + x) >>> (p + 1 - (q + 1))) e0 st) else st) := rfl
    have hR : stW v B p b (e0 :: es) q st = (bif Nat.blt q p then
        stW v B p b es (q + 1) (stepE v B (b >>> (p - (q + 1))) e0 st) else st) := rfl
    rw [hL, hR]
    by_cases h : q < p
    · have e1 : p - q = (p - (q + 1)) + 1 := by omega
      rw [e1, List.drop_succ_cons] at hd
      have ih := stW_succ v B p b x e rest hx es (q + 1)
        (stepE v B (b >>> (p - (q + 1))) e0 st) (by omega) hd
      have e2 : (2 * b + x) >>> (p + 1 - (q + 1)) = b >>> (p - (q + 1)) := by
        have : p + 1 - (q + 1) = (p - (q + 1)) + 1 := by omega
        rw [this, shr_two b x _ hx]
      rw [blt_true h, blt_true (by omega : q < p + 1), e2]
      exact ih
    · have hqp : q = p := by omega
      subst hqp
      rw [Nat.sub_self, List.drop_zero] at hd
      injection hd with h1 h2
      subst h1
      rw [blt_false h, blt_true (by omega : q < q + 1), stW_done v B (q + 1) _ es (q + 1) _ (le_refl _),
        Nat.sub_self, Nat.shiftRight_zero]
      rfl

theorem nb_shr (c s k : ℕ) : nb (c >>> s) k = nb c (s + k) := by
  show ((c >>> s) >>> k) % 2 = (c >>> (s + k)) % 2
  rw [← Nat.shiftRight_add]

theorem bitsF_row (v P c i s : ℕ) : ∀ (n j0 k : ℕ),
    (∀ m, m < n → s + (k - m) = P - 1 - pos v i (j0 + m)) →
    bitsF (c >>> s) n k = (List.range' j0 n).map (fun j => nb c (P - 1 - pos v i j))
  | 0, _, _, _ => rfl
  | n + 1, j0, k, h => by
    have h0 := h 0 (by omega)
    rw [Nat.sub_zero, Nat.add_zero] at h0
    have ih := bitsF_row v P c i s n (j0 + 1) (k - 1) (fun m hm => by
      have := h (m + 1) (by omega)
      rw [show j0 + 1 + m = j0 + (m + 1) by omega, ← this]
      omega)
    show nb (c >>> s) k :: bitsF (c >>> s) n (k - 1) = _
    rw [List.range'_succ, List.map_cons, nb_shr, h0, ih]

theorem row_bits {C : Cls} {q i j : ℕ} (hq : q < C.P) (hpos : pos C.v i j = q) (hij : i < j)
    (hjv : j + 1 = C.v) (c : ℕ) :
    bitsF (c >>> (C.P - (q + 1))) (C.v - 1 - i) (C.v - 1 - i - 1) = rowOf C.v C.P c i := by
  unfold rowOf
  apply bitsF_row
  intro m hm
  subst hpos
  unfold pos at hq ⊢
  omega

structure WF2 (C : Cls) : Prop where
  row0 : (C.pairs.getD 0 (C.v - 1, 0)).1 = 0
  rowS : ∀ q, q < C.P → (C.pairs.getD (q + 1) (C.v - 1, 0)).1 =
    if (C.pairs.getD q (0, 0)).2 + 1 = C.v then (C.pairs.getD q (0, 0)).1 + 1
    else (C.pairs.getD q (0, 0)).1

theorem WF2.of_wf2 {C : Cls} (h : wf2 C = true) : WF2 C := by
  unfold wf2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun q hq => ?_⟩
  have h3 := Nat.eq_of_beq_eq_true (h2 q hq)
  by_cases hc : (C.pairs.getD q (0, 0)).2 + 1 = C.v
  · rw [if_pos hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = true := nbeq_true hc
    rw [hb] at h3
    exact h3
  · rw [if_neg hc]
    have hb : Nat.beq (Nat.add (C.pairs.getD q (0, 0)).2 1) C.v = false := nbeq_false hc
    rw [hb] at h3
    exact h3

def stF (v B : ℕ) (rows : List (List ℕ)) (st : St) : St :=
  rows.foldl (fun st x => stepBits v B x st) st

theorem path_state {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) : ∀ q, q ≤ C.P →
    stW C.v B q (c >>> (C.P - q)) (fpL C.v C.pairs) 0 St.start =
      stF C.v B ((List.range (C.pairs.getD q (C.v - 1, 0)).1).map (rowOf C.v C.P c)) St.start
  | 0, _ => by
    rw [stW_done _ _ _ _ _ _ _ (le_refl 0), hw2.row0]
    rfl
  | q + 1, hq => by
    have ih := path_state hwf hw2 B c q (by omega)
    have hqP : q < C.P := by omega
    have hpl : q < C.pairs.length := by rw [hwf.plen]; exact hqP
    obtain ⟨hij, hjv, hpos⟩ := hwf.pairOK q hqP
    have hrow := hw2.rowS q hqP
    rw [getD_default hpl (C.v - 1, 0) (0, 0)] at ih
    have hdrop : (fpL C.v C.pairs).drop (q - 0) =
        enc C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 ::
          fpL C.v (C.pairs.drop (q + 1)) := by
      rw [Nat.sub_zero, fpL_drop, drop_getD (0, 0) C.pairs q hpl]
      rfl
    generalize C.pairs.getD q (0, 0) = pr at hij hjv hpos hrow ih hdrop
    obtain ⟨i, j⟩ := pr
    have hij' : i < j := hij
    have hjv' : j < C.v := hjv
    have hpos' : pos C.v i j = q := hpos
    have hv16 := hwf.vlt
    have hx : c >>> (C.P - (q + 1)) =
        2 * (c >>> (C.P - q)) + (c >>> (C.P - (q + 1))) % 2 := by
      have e : C.P - q = (C.P - (q + 1)) + 1 := by omega
      rw [e, Nat.shiftRight_succ]
      omega
    have hs := stW_succ C.v B q (c >>> (C.P - q)) ((c >>> (C.P - (q + 1))) % 2) (enc C.v i j)
      (fpL C.v (C.pairs.drop (q + 1))) (Nat.mod_lt _ (by norm_num)) (fpL C.v C.pairs) 0 St.start
      (Nat.zero_le _) hdrop
    rw [← hx, ih, stepE_enc C.v B _ i j _ (by omega) (by omega) hij' hjv'] at hs
    rw [hs, hrow]
    show _ = stF C.v B ((List.range (if j + 1 = C.v then i + 1 else i)).map (rowOf C.v C.P c))
      St.start
    by_cases h : j + 1 = C.v
    · rw [if_pos h, if_pos h, row_bits hqP hpos' hij' h c, List.range_succ, List.map_append]
      show _ = List.foldl _ _ _
      rw [List.foldl_append]
      rfl
    · rw [if_neg h, if_neg h]

def detLe (B : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, acc, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc else
    match ms with
    | [] => Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)
    | _ :: _ =>
      detLe B fuel (Nat.mul acc (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
        (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)
  | _ + 1, _, _, _ => false

def mixRows (S : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | x :: xs, a :: as => mixRow S x a :: mixRows S xs as
  | _, _ => []

def fin (B : ℕ) : St → List (List ℕ) → Bool
  | St.start, _ => false
  | St.run fuel acc S mus A, X => detLe B fuel acc mus (mixRows S X A)
  | St.done r, _ => r

theorem zipW_mix (p ci S : ℕ) : ∀ (x a c' : List ℕ),
    zipW p ci (mixRow S x a) c' = mixRow (p * S) x (zipW p ci a c')
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x0 :: xs, a0 :: as, cj :: cs => by
    show (p * (S * x0 + a0) + ci * cj) :: zipW p ci (mixRow S xs as) cs =
      (p * S * x0 + (p * a0 + ci * cj)) :: mixRow (p * S) xs (zipW p ci as cs)
    rw [zipW_mix p ci S xs as cs]
    congr 1
    ring

theorem elimRows_mix (p S : ℕ) : ∀ (c : List ℕ) (X A : List (List ℕ)),
    elimRows p c (mixRows S X A) = mixRows (p * S) X (elimRows p c A)
  | [], X, A => by cases X <;> cases A <;> rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | ci :: c', x :: xs, a :: as => by
    show zipW p ci (mixRow S x a) c' :: elimRows p c' (mixRows S xs as) =
      mixRow (p * S) x (zipW p ci a c') :: mixRows (p * S) xs (elimRows p c' as)
    rw [zipW_mix, elimRows_mix p S c' xs as]

theorem stepBits_ne (v B : ℕ) (x : List ℕ) : ∀ st, stepBits v B x st ≠ St.start
  | St.start => fun h => by cases h
  | St.done _ => fun h => by cases h
  | St.run 0 _ _ _ _ => fun h => by cases h
  | St.run (_ + 1) _ _ [] _ => fun h => by cases h
  | St.run (_ + 1) _ _ (_ :: _) [] => fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as) => by
    show (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel _ _ _ _) ≠ St.start
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> exact fun h => by cases h

theorem fin_step (v B : ℕ) (x : List ℕ) (X : List (List ℕ)) : ∀ st, st ≠ St.start →
    fin B (stepBits v B x st) X = fin B st (x :: X)
  | St.start, h => absurd rfl h
  | St.done _, _ => rfl
  | St.run 0 _ _ _ _, _ => rfl
  | St.run (_ + 1) _ _ [] _, _ => rfl
  | St.run (_ + 1) _ _ (_ :: _) [], _ => rfl
  | St.run (fuel + 1) acc S (m0 :: []) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.done (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 <;> rfl
  | St.run (fuel + 1) acc S (m0 :: m1 :: ms) (a :: as), _ => by
    show fin B (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then St.done (Nat.blt 0 acc)
      else St.run fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S)
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) X =
      (bif Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 then Nat.blt 0 acc
      else detLe B fuel
        (Nat.mul acc (Nat.pow (Nat.add m0 (sumL (mixRow S x a))) (Nat.sub (m1 :: ms).length 1)))
        (elimMu (Nat.add m0 (sumL (mixRow S x a))) m0 (m1 :: ms) (mixRow S x a))
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) (mixRows S X as)))
    cases Nat.beq (Nat.add m0 (sumL (mixRow S x a))) 0 with
    | true => rfl
    | false =>
      show detLe B fuel _ _ (mixRows (Nat.mul (Nat.add m0 (sumL (mixRow S x a))) S) X
        (elimRows (Nat.add m0 (sumL (mixRow S x a))) (mixRow S x a) as)) = _
      rw [elimRows_mix]
      rfl

theorem detLe_nil (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ), detLe B fuel acc mus [] = false
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, _ :: _ => rfl

theorem resOf_fin (B : ℕ) : ∀ st, resOf st = fin B st []
  | St.start => rfl
  | St.done _ => rfl
  | St.run fuel acc S mus A => by
    show false = detLe B fuel acc mus (mixRows S [] A)
    rw [show mixRows S [] A = [] from rfl, detLe_nil]

theorem fin_fold (v B : ℕ) : ∀ (rows : List (List ℕ)) (st : St), st ≠ St.start →
    resOf (stF v B rows st) = fin B st rows
  | [], st, _ => resOf_fin B st
  | x :: rows, st, h => by
    show resOf (stF v B rows (stepBits v B x st)) = _
    rw [fin_fold v B rows _ (stepBits_ne v B x st), fin_step v B x rows st h]

def decr : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: decr n

theorem mixRow_zero : ∀ (x : List ℕ) (n : ℕ), x.length = n →
    mixRow 1 x (List.replicate n 0) = x
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | x0 :: xs, n + 1, h => by
    show (1 * x0 + 0) :: mixRow 1 xs (List.replicate n 0) = x0 :: xs
    rw [mixRow_zero xs n (by simpa using h)]
    simp

theorem mix_zeros : ∀ (n : ℕ) (X : List (List ℕ)), X.map List.length = decr n →
    mixRows 1 X (zeros n) = X
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [decr] at h
  | _ + 1, [], h => by simp [decr] at h
  | n + 1, x :: xs, h => by
    have h' : x.length :: xs.map List.length = n :: decr n := h
    injection h' with h1 h2
    show mixRow 1 x (List.replicate n 0) :: mixRows 1 xs (zeros n) = x :: xs
    rw [mixRow_zero x n h1, mix_zeros n xs h2]

theorem rows_len (v P c : ℕ) : ∀ (n s : ℕ), s + n = v →
    ((List.range' s n).map (rowOf v P c)).map List.length = decr n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, rows_len v P c n (s + 1) (by omega)]
    show (rowOf v P c s).length :: decr n = n :: decr n
    congr 1
    unfold rowOf
    rw [List.length_map, List.length_range']
    omega

theorem detLe_detQ (B : ℕ) : ∀ (fuel acc : ℕ) (mus : List ℕ) (rows : List (List ℕ)),
    detLe B fuel acc mus rows = (Nat.blt 0 (acc * (detQ fuel mus rows).2) &&
      Nat.ble (detQ fuel mus rows).1 (B * (acc * (detQ fuel mus rows).2)))
  | 0, acc, _, _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, [], _ => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | _ + 1, acc, _ :: _, [] => by
    show false = (Nat.blt 0 (acc * 0) && _)
    rw [Nat.mul_zero]
    rfl
  | fuel + 1, acc, m0 :: [], c :: rs => by
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else (Nat.blt 0 acc && Nat.ble m0 (Nat.mul B acc))) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else (m0, 1)).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      show (Nat.blt 0 acc && Nat.ble m0 (B * acc)) =
        (Nat.blt 0 (acc * 1) && Nat.ble m0 (B * (acc * 1)))
      rw [Nat.mul_one]
  | fuel + 1, acc, m0 :: m1 :: ms, c :: rs => by
    have ih := detLe_detQ B fuel
      (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
      (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)
    show (bif Nat.beq (Nat.add m0 (sumL c)) 0 then Nat.blt 0 acc
      else detLe B fuel (acc * (m0 + sumL c) ^ ((m1 :: ms).length - 1))
        (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)) =
      (Nat.blt 0 (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2) &&
        Nat.ble (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).1
          (B * (acc * (bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
          ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1,
           (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).2 *
             (m0 + sumL c) ^ ((m1 :: ms).length - 1))).2)))
    cases Nat.beq (Nat.add m0 (sumL c)) 0 with
    | true =>
      show Nat.blt 0 acc = (Nat.blt 0 (acc * 1) && Nat.ble 0 (B * (acc * 1)))
      rw [Nat.mul_one, Nat.ble_eq_true_of_le (Nat.zero_le _), Bool.and_true]
    | false =>
      rw [ih]
      show _ = (Nat.blt 0 (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
          (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1))) &&
        Nat.ble (detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c) (elimRows (m0 + sumL c) c rs)).1
          (B * (acc * ((detQ fuel (elimMu (m0 + sumL c) m0 (m1 :: ms) c)
            (elimRows (m0 + sumL c) c rs)).2 * (m0 + sumL c) ^ ((m1 :: ms).length - 1)))))
      rw [Nat.mul_assoc, Nat.mul_comm ((m0 + sumL c) ^ ((m1 :: ms).length - 1))]
      rfl

theorem range_last (n : ℕ) (h : 0 < n) : List.range n = List.range (n - 1) ++ [n - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ]
  rfl

theorem range_first (n : ℕ) (h : 0 < n) : List.range n = 0 :: List.range' 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ]
  rfl

theorem leaf_tau {C : Cls} (hwf : WF C) (hw2 : WF2 C) (B c : ℕ) :
    resOf (stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start)) = tauLe C B c := by
  have hv := hwf.vgt
  have h1 := path_state hwf hw2 B c C.P (le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero,
    getD_nil_of_le (by rw [hwf.plen] : C.pairs.length ≤ C.P)] at h1
  have hrows : rowsOf C.v C.P c =
      rowOf C.v C.P c 0 :: (List.range' 1 (C.v - 1)).map (rowOf C.v C.P c) := by
    unfold rowsOf
    rw [range_first C.v (by omega), List.map_cons]
  have hlast : rowOf C.v C.P c (C.v - 1) = [] := by
    unfold rowOf
    rw [Nat.sub_self]
    rfl
  have h2 : stepBits C.v B [] (stW C.v B C.P c (fpL C.v C.pairs) 0 St.start) =
      stF C.v B (rowsOf C.v C.P c) St.start := by
    rw [h1]
    unfold rowsOf
    rw [range_last C.v (by omega), List.map_append]
    show _ = List.foldl _ _ _
    rw [List.foldl_append, List.map_cons, hlast]
    rfl
  rw [h2, hrows]
  show resOf (stF C.v B ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c))
    (St.run C.v 1 1 (rowOf C.v C.P c 0) (zeros (C.v - 1)))) = _
  rw [fin_fold C.v B _ _ (fun h => by cases h)]
  show detLe B C.v 1 (rowOf C.v C.P c 0)
    (mixRows 1 ((List.range' 1 (C.v - 1)).map (rowOf C.v C.P c)) (zeros (C.v - 1))) = _
  rw [mix_zeros (C.v - 1) _ (rows_len C.v C.P c (C.v - 1) 1 (by omega)), detLe_detQ]
  unfold tauLe
  rw [hrows, Nat.one_mul]
  rfl

theorem certStep_stop {C : Cls} (hwf : WF C) {p b c : ℕ} {certs r : List ℕ} (h : Pre C p b c)
    (hs : certStep C p b certs = Step.stop r) : SymLt C c := by
  cases certs with
  | nil => cases hs
  | cons c' cs =>
    have hs' : (bif Nat.beq (Nat.mod c' 4096) 0 then
        (bif symCheck C (expd 16 (Nat.div c' 4096) idp) p b then Step.stop cs else Step.fail)
        else Step.cont (Nat.sub c' 1 :: cs)) = Step.stop r := hs
    cases hm : Nat.beq (Nat.mod c' 4096) 0 with
    | false => rw [hm] at hs'; cases hs'
    | true =>
      rw [hm] at hs'
      cases hsym : symCheck C (expd 16 (Nat.div c' 4096) idp) p b with
      | false => rw [hsym] at hs'; cases hs'
      | true => exact sym_lt hwf h hsym

theorem visitG_nil (C : Cls) (B : ℕ) (exc : List ℕ) (p b hr lr : ℕ) (st : St) (certs : List ℕ) :
    visitG C B exc [] p b hr lr st certs =
      nodeG C p b certs (fun certs' => bif leafG C B exc b st then some certs' else none) := rfl

theorem visitG_cons (C : Cls) (B : ℕ) (exc : List ℕ) (e : ℕ) (rest : List ℕ) (p b hr lr : ℕ)
    (st : St) (certs : List ℕ) :
    visitG C B exc (e :: rest) p b hr lr st certs =
      nodeG C p b certs (kids
        (Nat.beq (fld lr (Nat.mod e 64)) 0 || Nat.beq (fld lr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (Nat.beq (fld hr (Nat.mod e 64)) 0 || Nat.beq (fld hr (Nat.mod (Nat.shiftRight e 6) 64)) 0)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.mul 2 b) hr
          (Nat.sub lr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          (stepE C.v B (Nat.mul 2 b) e st) cs)
        (fun cs => visitG C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1)
          (Nat.sub hr (Nat.add (Nat.shiftLeft 1 (Nat.mod e 64))
            (Nat.shiftLeft 1 (Nat.mod (Nat.shiftRight e 6) 64))))
          lr (stepE C.v B (Nat.add (Nat.mul 2 b) 1) e st) cs)) := rfl

theorem nodeG_some {C : Cls} {p b : ℕ} {certs certs' : List ℕ}
    {k : List ℕ → Option (List ℕ)} (h : nodeG C p b certs k = some certs') :
    (∃ r, certStep C p b certs = Step.stop r) ∨
      ∃ certs1, certStep C p b certs = Step.cont certs1 ∧ k certs1 = some certs' := by
  unfold nodeG at h
  cases hn : certStep C p b certs with
  | stop r => exact Or.inl ⟨r, rfl⟩
  | fail => rw [hn] at h; cases h
  | cont c1 =>
    rw [hn] at h
    exact Or.inr ⟨c1, rfl, h⟩

theorem kids_some {dl dh : Bool} {k0 k1 : List ℕ → Option (List ℕ)} {certs certs' : List ℕ}
    (h : kids dl dh k0 k1 certs = some certs') :
    ∃ c1, (bif dl then some certs else k0 certs) = some c1 ∧
      (bif dh then some c1 else k1 c1) = some certs' := by
  unfold kids at h
  cases h0 : (bif dl then some certs else k0 certs) with
  | none => rw [h0] at h; cases h
  | some c1 =>
    rw [h0] at h
    exact ⟨c1, rfl, h⟩

theorem visitG_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) {B : ℕ} {exc : List ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (p b hr lr : ℕ) (st : St) (certs certs' : List ℕ),
      visitG C B exc (fpL C.v ps) p b hr lr st certs = some certs' →
      C.pairs.drop p = ps → p + ps.length = C.P → RoomH C p b hr → RoomL C p b lr →
      st = stW C.v B p b (fpL C.v C.pairs) 0 St.start →
      ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro ps
  induction ps with
  | nil =>
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hpP : p = C.P := by simpa using hlen
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    rw [show fpL C.v [] = [] from rfl, visitG_nil] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · cases hl : leafG C B exc b st with
      | false =>
        have hk' : (bif leafG C B exc b st then some certs1 else none) = some certs' := hk
        rw [hl] at hk'
        cases hk'
      | true =>
        have hcb : c = b := by
          rw [← hpre, hpP, Nat.sub_self]; rfl
        have hl' : (resOf (stepBits C.v B [] st) || exc.contains b) = true := hl
        rw [hst, hpP, ← hcb, leaf_tau hwf hw2] at hl'
        exact Or.inr (Or.inr hl')
  | cons ij rest ih =>
    obtain ⟨i, j⟩ := ij
    intro p b hr lr st certs certs' hv hdrop hlen hH hL hst c hpre
    have hlen' : p + 1 + rest.length = C.P := by
      simp only [List.length_cons] at hlen; omega
    have hpP : p < C.P := by omega
    have hpr : Pre C p b c := ⟨by omega, hpre⟩
    have hpl : p < C.pairs.length := by rw [hwf.plen]; exact hpP
    have hdg := drop_getD (0, 0) C.pairs p hpl
    rw [hdrop] at hdg
    injection hdg with hg1 hg2
    have hpair : C.pairs.getD p (0, 0) = (i, j) := hg1.symm
    have hdrop' : C.pairs.drop (p + 1) = rest := hg2.symm
    obtain ⟨hij, hjv, hci, hcj⟩ := pair_facts hwf hpP hpair
    have hv16 := hwf.vlt
    have hi16 : i < 16 := by omega
    have hj16 : j < 16 := by omega
    rw [show fpL C.v ((i, j) :: rest) = enc C.v i j :: fpL C.v rest from rfl, visitG_cons] at hv
    rcases nodeG_some hv with ⟨r, hn⟩ | ⟨certs1, hn, hk⟩
    · exact Or.inr (Or.inl (certStep_stop hwf hpr hn))
    · obtain ⟨c1, h0, h1⟩ := kids_some hk
      rw [enc_i C.v i j hi16, enc_j C.v i j hi16 hj16] at h0 h1
      have hd : c >>> (C.P - (p + 1)) = 2 * b ∨ c >>> (C.P - (p + 1)) = 2 * b + 1 := by
        have e : C.P - p = (C.P - (p + 1)) + 1 := by omega
        rw [e, Nat.shiftRight_succ] at hpre
        omega
      have hfd : (fpL C.v C.pairs).drop (p - 0) = enc C.v i j :: fpL C.v rest := by
        rw [Nat.sub_zero, fpL_drop, hdrop]
        rfl
      have hst0 : stepE C.v B (2 * b) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b) (fpL C.v C.pairs) 0 St.start := by
        have := stW_succ C.v B p b 0 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd
        simp only [Nat.add_zero] at this
        rw [hst, this]
      have hst1 : stepE C.v B (2 * b + 1) (enc C.v i j) st =
          stW C.v B (p + 1) (2 * b + 1) (fpL C.v C.pairs) 0 St.start := by
        rw [hst, stW_succ C.v B p b 1 (enc C.v i j) (fpL C.v rest) (by omega) (fpL C.v C.pairs) 0
          St.start (Nat.zero_le _) hfd]
      rcases hd with hd | hd
      · cases hdl : (Nat.beq (fld lr (4 * i)) 0 || Nat.beq (fld lr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_non hwf hpP hpair hL hdl
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdl] at h0
          have h0' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b) hr
              (lr - (1 <<< (4 * i) + 1 <<< (4 * j)))
              (stepE C.v B (2 * b) (enc C.v i j) st) certs1 = some c1 := h0
          exact ih (p + 1) (2 * b) _ _ _ certs1 c1 h0' hdrop' hlen'
            (roomH_non hwf hpP hpair hH) (roomL_non hwf hpP hpair hL hdl) hst0 c hd
      · cases hdh : (Nat.beq (fld hr (4 * i)) 0 || Nat.beq (fld hr (4 * j)) 0) with
        | true =>
          obtain ⟨k, hk⟩ := dead_edge hwf hpP hpair hH hdh
          exact Or.inl ⟨k, over_bad hwf ⟨by omega, hd⟩ hk⟩
        | false =>
          rw [hdh] at h1
          have h1' : visitG C B exc (fpL C.v rest) (p + 1) (2 * b + 1)
              (hr - (1 <<< (4 * i) + 1 <<< (4 * j))) lr
              (stepE C.v B (2 * b + 1) (enc C.v i j) st) c1 = some certs' := h1
          exact ih (p + 1) (2 * b + 1) _ _ _ c1 certs' h1' hdrop' hlen'
            (roomH_edge hwf hpP hpair hH hdh) (roomL_edge hwf hpP hpair hL) hst1 c hd

theorem getD_mem_or {l : List ℕ} {d : ℕ} : ∀ {k : ℕ}, l.getD k d ∈ l ∨ l.getD k d = d := by
  induction l with
  | nil => intro k; right; rfl
  | cons a l ih =>
    intro k
    cases k with
    | zero => left; exact List.mem_cons_self
    | succ k =>
      rw [List.getD_cons_succ]
      rcases ih (k := k) with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

theorem visitRoot_sound {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} {p b : ℕ} {certs certs' : List ℕ} (hp : p ≤ C.P)
    (hv : visitRoot C B exc (fpL C.v C.pairs) p b certs = some certs') :
    ∀ c, c >>> (C.P - p) = b → Closed C B exc c := by
  intro c hpre
  have hv' : (bif (List.range C.v).any (fun i => ovr C p b i) then some certs
      else visitG C B exc ((fpL C.v C.pairs).drop p) p b (packL (roomH C p b))
        (packL (roomL C p b)) (stW C.v B p b (fpL C.v C.pairs) 0 St.start) certs) =
      some certs' := hv
  cases ha : (List.range C.v).any (fun i => ovr C p b i) with
  | true =>
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp ha
    exact Or.inl ⟨k, over_bad hwf ⟨hp, hpre⟩ hk⟩
  | false =>
    rw [ha, fpL_drop] at hv'
    refine visitG_sound hwf hw2 (C.pairs.drop p) p b _ _ _ certs certs' hv' rfl ?_ ?_ ?_ rfl c hpre
    · rw [List.length_drop, hwf.plen]
      omega
    · refine ⟨fun k => C.degs.getD k 0 - ones p b (C.inc.getD k []), fun k => ?_, rfl,
        fun k _ => ?_⟩
      · have := h16 k
        show C.degs.getD k 0 - ones p b (C.inc.getD k []) < 16
        omega
      · show C.degs.getD k 0 ≤ C.degs.getD k 0 - ones p b (C.inc.getD k []) +
          ones p b (C.inc.getD k [])
        omega
    · have hv16 := hwf.vlt
      refine ⟨fun k => C.v - 1 - C.degs.getD k 0 -
        (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])), fun k => ?_, rfl, fun k _ => ?_⟩
      · show C.v - 1 - C.degs.getD k 0 -
          (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) < 16
        omega
      · have := ones_le_decd p b (C.inc.getD k [])
        show C.v - 1 - C.degs.getD k 0 + ones p b (C.inc.getD k []) ≤
          C.v - 1 - C.degs.getD k 0 - (decd p (C.inc.getD k []) - ones p b (C.inc.getD k [])) +
            decd p (C.inc.getD k [])
        omega

def Cov (C : Cls) (B : ℕ) (exc : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ c, lo ≤ c → c < hi → Closed C B exc c

theorem runG_cov {C : Cls} (hwf : WF C) (hw2 : WF2 C) (h16 : ∀ k, C.degs.getD k 0 < 16)
    {B : ℕ} {exc : List ℕ} : ∀ (roots certs : List ℕ) (nxt hi : ℕ),
      runG C B exc (fpL C.v C.pairs) roots certs nxt = hi → Cov C B exc nxt hi
  | [], certs, nxt, hi, h => by
    have h' : (bif certs.isEmpty then nxt else 0) = hi := h
    intro c h1 h2
    cases he : certs.isEmpty with
    | true =>
      rw [he] at h'
      have h3 : nxt = hi := h'
      omega
    | false =>
      rw [he] at h'
      have h3 : 0 = hi := h'
      omega
  | r :: rest, certs, nxt, hi, h => by
    have h' : (bif Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt then
        match visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
        | some c1 => runG C B exc (fpL C.v C.pairs) rest c1
            ((r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r))
        | none => 0
        else 0) = hi := h
    intro c h1 h2
    cases hg : (Nat.ble (Nat.log2 r) C.P &&
        Nat.beq ((r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r)) nxt) with
    | false =>
      rw [hg] at h'
      rw [← h'] at h2
      exact absurd h2 (by show ¬c < 0; omega)
    | true =>
      rw [hg] at h'
      simp only [cond_true] at h'
      rw [Bool.and_eq_true] at hg
      have hpP : Nat.log2 r ≤ C.P := Nat.le_of_ble_eq_true hg.1
      have hlo : (r - 2 ^ Nat.log2 r) <<< (C.P - Nat.log2 r) = nxt := Nat.eq_of_beq_eq_true hg.2
      cases hv : visitRoot C B exc (fpL C.v C.pairs) (Nat.log2 r) (r - 2 ^ Nat.log2 r) certs with
      | none =>
        rw [hv] at h'
        rw [← h'] at h2
        exact absurd h2 (by show ¬c < 0; omega)
      | some c1 =>
        rw [hv] at h'
        simp only at h'
        by_cases hlt : c < (r - 2 ^ Nat.log2 r + 1) <<< (C.P - Nat.log2 r)
        · refine visitRoot_sound hwf hw2 h16 hpP hv c ?_
          rw [Nat.shiftRight_eq_div_pow]
          rw [Nat.shiftLeft_eq] at hlo hlt
          exact Nat.div_eq_of_lt_le (by omega) hlt
        · exact runG_cov hwf hw2 h16 rest c1 _ hi h' c (not_lt.mp hlt) h2

theorem ckG_cov {C : Cls} (hwf : WF C) (hw2 : wf2 C = true) {B : ℕ} {exc : List ℕ}
    {lo hi : ℕ} {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) :
    Cov C B exc lo hi := by
  have h' : (bif C.degs.all (fun d => Nat.blt d 16) then
      runG C B exc (fpL C.v C.pairs) roots certs lo else 0) = hi := h
  cases ha : C.degs.all (fun d => Nat.blt d 16) with
  | false =>
    rw [ha] at h'
    intro c _ h2
    rw [← h'] at h2
    exact absurd h2 (by show ¬c < 0; omega)
  | true =>
    rw [ha] at h'
    have h16 : ∀ k, C.degs.getD k 0 < 16 := by
      intro k
      rcases getD_mem_or (l := C.degs) (d := 0) (k := k) with hm | hm
      · exact lt_of_blt (List.all_eq_true.mp ha _ hm)
      · rw [hm]; norm_num
    exact runG_cov hwf (WF2.of_wf2 hw2) h16 roots certs lo hi h'

theorem Cov.trans {C : Cls} {B : ℕ} {exc : List ℕ} {a b c : ℕ} (h1 : Cov C B exc a b)
    (h2 : Cov C B exc b c) : Cov C B exc a c := by
  intro x hx1 hx2
  by_cases h : x < b
  · exact h1 x hx1 h
  · exact h2 x (not_lt.mp h) hx2

theorem Cov.closed {C : Cls} {B : ℕ} {exc : List ℕ} (h : Cov C B exc 0 (2 ^ C.P)) :
    ∀ c, c < 2 ^ C.P → Closed C B exc c :=
  fun c hc => h c (Nat.zero_le c) hc

theorem cv {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi top : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) (h2 : Cov C B exc hi top) :
    Cov C B exc lo top := by
  rw [Bool.and_eq_true] at hw
  exact (ckG_cov (WF.of_wf hw.1) hw.2 h).trans h2

theorem ce {C : Cls} (hw : (wf C && wf2 C) = true) {B : ℕ} {exc : List ℕ} {lo hi : ℕ}
    {roots certs : List ℕ} (h : ckG C B exc lo roots certs = hi) : Cov C B exc lo hi := by
  rw [Bool.and_eq_true] at hw
  exact ckG_cov (WF.of_wf hw.1) hw.2 h

theorem wf_left {C : Cls} (hw : (wf C && wf2 C) = true) : wf C = true := by
  rw [Bool.and_eq_true] at hw
  exact hw.1

end A340708F.Enum

namespace A340708F

open Finset

def SBH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → g ∈ A → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → Matrix.det (fun a b : V => if a ∈ A.erase g ∧ b ∈ A.erase g then (if a = b then ((∑ c ∈ A.erase a, w a c : ℕ) : ℤ) else -(w a b : ℤ)) else if a = b then 1 else 0) ≤ (p.2 : ℤ)

def DENH (L : List (ℕ × ℕ)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ), (∀ a b, w a b = w b a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) → s ∈ A → t ∈ A → s ≠ t → (∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ 0 < w x y) a b) → (∃ f : V → ℚ, r = f s - f t ∧ ∀ x ∈ A, (∑ c ∈ A, (w x c : ℚ) * (f x - f c)) = (if x = s then 1 else if x = t then -1 else 0)) → ∀ p ∈ (L : List (ℕ × ℕ)), A.val.map (fun a => ∑ c ∈ A.erase a, w a c) = (Nat.digits 10 p.1 : Multiset ℕ) → r.den ≤ p.2

theorem sbh_nil : SBH [] := by
  intro V _ _ w A g hw hs hg p hp hd
  exact absurd hp List.not_mem_nil

theorem sbh_cons {d : List ℕ} {s n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (g : V),
      Symm w → Simple w A → g ∈ A → degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (hn : Nat.digits 10 n = d) (ht : SBH l) : SBH ((n, s) :: l) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A g hw hs hg hd
  · exact ht V w A g hw hs hg p hp hd

theorem SBH.get {L : List (ℕ × ℕ)} (h : SBH L) {V : Type} [Fintype V] [DecidableEq V]
    {d : List ℕ} {s n : ℕ} (hmem : (n, s) ∈ L) (hn : Nat.digits 10 n = d) (w : V → V → ℕ)
    (A : Finset V) (g : V) (hw : Symm w) (hs : Simple w A) (hg : g ∈ A)
    (hd : degs w A = (d : Multiset ℕ)) : tau w A g ≤ (s : ℤ) := by
  subst hn
  exact h V w A g hw hs hg (n, s) hmem hd

theorem SBH.append {L1 L2 : List (ℕ × ℕ)} (h1 : SBH L1) (h2 : SBH L2) : SBH (L1 ++ L2) := by
  intro V _ _ w A g hw hs hg p hp hd
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 V w A g hw hs hg p hp hd
  · exact h2 V w A g hw hs hg p hp hd

theorem denh_nil : DENH [] := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  exact absurd hp List.not_mem_nil

theorem denh_cons {d : List ℕ} {T n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ) (A : Finset V) (s t : V) (r : ℚ),
      Symm w → Simple w A → degs w A = (d : Multiset ℕ) → s ∈ A → t ∈ A → s ≠ t → Conn w A →
      IsRes w A s t r → r.den ≤ T)
    (hn : Nat.digits 10 n = d) (ht : DENH l) : DENH ((n, T) :: l) := by
  intro V _ _ w A s t r hw hs hsA htA hst hc hr p hp hd
  rcases List.mem_cons.mp hp with rfl | hp
  · subst hn
    exact h V w A s t r hw hs hd hsA htA hst hc hr
  · exact ht V w A s t r hw hs hsA htA hst hc hr p hp hd

theorem DENH.get {L : List (ℕ × ℕ)} (h : DENH L) {V : Type} [Fintype V] [DecidableEq V]
    {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w) (hs : Simple w A) (hsA : s ∈ A)
    (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) {d : List ℕ} {n T : ℕ}
    (hmem : (n, T) ∈ L) (hn : Nat.digits 10 n = d) (hd : degs w A = (d : Multiset ℕ)) :
    r.den ≤ T := by
  subst hn
  exact h V w A s t r hw hs hsA htA hst hc hr (n, T) hmem hd

end A340708F

namespace A340708F
open Finset
namespace Enum
namespace D3x2_4x8
def cls : Cls := mkCls 10 [3,3,4,4,4,4,4,4,4,4]
def bound : Nat := 22232
def exc : List Nat := [484102023840,487830446496,487838831008,496126237984,496219458928,17801678596748]
def K := ckG cls bound exc
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [128,258,518,16608,66436,132874,531500] (unpack19 186 212790768323342138644300525079686246589993600814892032052237774013103916587717073459244339771570796679470684173141990302962435557039237753340942948463042659783234385794373722743294737153905899250241592064002640912860619309790347012680467059385940941879771395094016723935164586463411731199704292796560279877222077098537510973265829741320782937474422899059689574213879952724836979732711381688456674848138804359418608958859186799561517192263331118846556413392046219750306113136914101918032203312627073874195505408351055185045023868696650807212841893013271857250817697004526156953622323487009144668022323392154948084545258517773876492233503385408348943418256) = 484056236032 := by decide +kernel
def c1 : K 484056236032 [531501,265751,33219,16610,132888] (unpack19 143 61339218203416129531794424371998762028655409810001702815935005632713920648218609269417759888780886669745842166652176722049738950478371766051368608066409010040096581697719306139255046492208897122227453548391221366771250962367985027671843656223956043976976243094092461169679930194975561514355670190887395571286816876945559192076785461523159900683028637740092337408941835825911760521839012725043537689148264259460007981256122038128302261251161158912861583062083066154514173878153077647563273880545859649246576324611328538046104706396084848680) = 487747223552 := by decide +kernel
def c2 : K 487747223552 [531556,2126228] (unpack19 114 136090382676695808308381304219791919179046825565029648325840129058833162577089721848933547924366208534584035313591443932254650999931295371933933607635211182145750354114295108651093202097175662337883636951438232056570681564010362531336573188693040715695625687478633180559256604874457885778373807317422264861913407682898070900930497074115934313033215348116393020379228112860334530100137109377896536038438684330706931276760288692120060700) = 487831109632 := by decide +kernel
def c3 : K 487831109632 [2126229,1063115] (unpack19 55 88803467317608001139023800803844921232038123128547860687850212070485867182796488843597340740165402047875351734120657942939206611312961448508643582724627209041791891569724207655073134660543892459897015363951128158523027711555977436613350477347243180181868411208108164) = 487881441280 := by decide +kernel
def c4 : K 487881441280 [265779,66445,33223,8306,16614] (unpack19 108 3629567917689295035545741626563848485794807441434775497557294540454934894660813246382406520047564894237450204346444733791408832228887806388506230827379082176600273475886802807889804990076920631189904093404610776411588192750283026193623944018579547620496771508388856908772537562829858612479855833508134094806213460598771705221358548753078095986725300505483390632405415064488277456091848531182328096557357701149789381469494700868834552340889283954720) = 496068722688 := by decide +kernel
def c5 : K 496068722688 [265840,2126728] (unpack19 149 14210774679094597618154611367917258958450570998083662376203775481825098239921294363145182272230445523322636993092200142193543649288626631465197637709133318942408859728225972337995029422740579336230376748518656344372019490750949781786350871960077945325959581925486182330214657492694331429351693667975436454489947801683597615217038382526597324440318177752855389098822655981747700647841578176291978619464935042814869407211688069014943322582561274302752334789006291900433967726903150528306948611068439606725606677684188559217889444741560328379920376486641832648949865649695064020950242382870741816) = 496219717632 := by decide +kernel
def c6 : K 496219717632 [2126729,1063365,531683,132921,66461,33231,2077,1039,65,33,17,9,5,384,770] (unpack19 109 5973685864558239349829940905991023377990138848174620030888129022386474035108606685013555644665678276812154424564530993163774477261837785698301584797051063617806719691086027451701416846500543317434776941952081322600045511732467919684584655734976385762728608048778944302800684642176351826787723249313831167567441312925205908753264067989973789766621095509805423760615844811177407451240608168833583533739070633303599771354136470786136698925061794430331838547676386543595716) = 17798344474624 := by decide +kernel
def c7 : K 17798344474624 [49344] (unpack19 101 138711507257591370298243155933894243935327874802246137928967446803321143819548239412605600615084840142111986440662857395096623552896463547389999979915498432790999955077303094666717221222106645527053433132787389218733201405422524631822966611077824087080660232323192111482179198458319761164860015354124850110079509077844263284839790477756596978) = 17799418216448 := by decide +kernel
def c8 : K 17799418216448 [49345,49346] (unpack19 207 742538342328939250968166893641260628182103027084603654002484935218745830353516044564198649674790655157641067060440325231952210860865673367819505965506314789615403417299825500318779177111455029500729360385896718696635747405518961608199136375770528751648418559726281642769784246431616949315828269888439900799611256170193894648488282438181038000962262927817457390555802724799618517709564775565439586549813814744031962394652879577313201704443433731411083321629652505424562650353700967141476927405087106015349217912737994389291925300867538324655271731059250053070121230267291439391094931376007242982785342744824334881745142933555752770993342248676553738267868677350621602309709255976916641686070097663781313271758208209790941020687448361) = 17801565700096 := by decide +kernel
def c9 : K 17801565700096 [789552] (unpack19 104 1972686581243485425760686800412678997566088055963290529611066172815770172554009642087809842109464458217984341878772480100059276937778519076568334609253841125096651561277000326311790967390063651249121487079640982238490805281816851411237701867130417443574057732195367415454610774301881868411285054118989354315275259236433291585661523087171409421021482277503461414285572504421229824226899668486517555856210) = 17801632808960 := by decide +kernel
def c10 : K 17801632808960 [789553,394777,197389,98695,12337,6169,3085,1543,193,97,49,25,13,7] (unpack19 138 83547348743321247442863480700509266521332744768343982950635660288398944953281269953338743992129685139440061319946761750958381769147218042490979284995662346887958209478494492161750918760497568756455992611203839213371975343942025847057047153683541185806026242051033967550170792472798659278770513802972490748266179156149913124134507233950161428318930310005301640242354857458714487286882840366170954010016249997001469452148720240084097930001908247458618462431996479051751778733133111694957980375292374018555972305145105125707395918835842369576) = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls bound exc c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (ce w c10)))))))))))
def e5 : tauLe cls 22720 17801678596748 = true := by decide +kernel
def q5 : List (Nat × Nat × List Nat) := [(22464,9,[12480,0,6240,6240,6240,6240,4992,4992,7488,7488]),(22464,936,[15432,9192,0,5616,4968,4968,6504,5640,7752,6888]),(22464,936,[15432,9192,5616,0,4968,4968,6504,5640,7752,6888]),(22464,936,[15432,9192,4968,4968,0,5616,5640,6504,6888,7752]),(22464,936,[15432,9192,4968,4968,5616,0,5640,6504,6888,7752]),(22464,39,[14400,6912,5472,5472,4608,4608,0,6336,7488,6336]),(22464,39,[14400,6912,4608,4608,5472,5472,6336,0,6336,7488]),(22464,117,[11904,6912,4224,4224,3360,3360,4992,3840,0,6336]),(22464,117,[11904,6912,3360,3360,4224,4224,3840,4992,6336,0]),(22464,936,[9192,15432,0,5616,4968,4968,7752,6888,6504,5640]),(22464,936,[9192,15432,5616,0,4968,4968,7752,6888,6504,5640]),(22464,936,[9192,15432,4968,4968,0,5616,6888,7752,5640,6504]),(22464,936,[9192,15432,4968,4968,5616,0,6888,7752,5640,6504]),(22464,117,[6912,11904,4224,4224,3360,3360,0,6336,4992,3840]),(22464,117,[6912,11904,3360,3360,4224,4224,6336,0,3840,4992]),(22464,39,[6912,14400,5472,5472,4608,4608,7488,6336,0,6336]),(22464,39,[6912,14400,4608,4608,5472,5472,6336,7488,6336,0]),(22464,2,[5616,5616,11232,0,5616,5616,5616,5616,5616,5616]),(22464,52,[4968,4968,9936,4320,0,5616,4104,5832,4104,5832]),(22464,52,[4968,4968,9936,4320,5616,0,4104,5832,4104,5832]),(22464,936,[5472,4224,11976,6360,6144,6144,0,7200,6240,5952]),(22464,936,[4608,3360,10248,4632,6144,6144,5472,0,4224,6240]),(22464,936,[4224,5472,11976,6360,6144,6144,6240,5952,0,7200]),(22464,936,[3360,4608,10248,4632,6144,6144,4224,6240,5472,0]),(22464,52,[4968,4968,4320,9936,0,5616,4104,5832,4104,5832]),(22464,52,[4968,4968,4320,9936,5616,0,4104,5832,4104,5832]),(22464,936,[5472,4224,6360,11976,6144,6144,0,7200,6240,5952]),(22464,936,[4608,3360,4632,10248,6144,6144,5472,0,4224,6240]),(22464,936,[4224,5472,6360,11976,6144,6144,6240,5952,0,7200]),(22464,936,[3360,4608,4632,10248,6144,6144,4224,6240,5472,0]),(22464,2,[5616,5616,5616,5616,11232,0,5616,5616,5616,5616]),(22464,936,[4608,3360,6144,6144,10248,4632,0,5472,6240,4224]),(22464,936,[5472,4224,6144,6144,11976,6360,7200,0,5952,6240]),(22464,936,[3360,4608,6144,6144,10248,4632,6240,4224,0,5472]),(22464,936,[4224,5472,6144,6144,11976,6360,5952,6240,7200,0]),(22464,936,[4608,3360,6144,6144,4632,10248,0,5472,6240,4224]),(22464,936,[5472,4224,6144,6144,6360,11976,7200,0,5952,6240]),(22464,936,[3360,4608,6144,6144,4632,10248,6240,4224,0,5472]),(22464,936,[4224,5472,6144,6144,6360,11976,5952,6240,7200,0]),(22464,39,[6336,6336,5472,5472,7200,7200,12672,0,5184,7488]),(22464,9,[4992,7488,6240,6240,6240,6240,12480,4992,0,7488]),(22464,117,[3840,6336,4224,4224,5952,5952,10176,4992,5184,0]),(22464,117,[3840,6336,5952,5952,4224,4224,4992,10176,0,5184]),(22464,9,[4992,7488,6240,6240,6240,6240,4992,12480,7488,0]),(22464,39,[6336,6336,5472,5472,7200,7200,5184,7488,12672,0])]
def p5 : excOK cls 22233 17801678596748 q5 = true := by decide +kernel
def e4 : tauLe cls 22720 496219458928 = true := by decide +kernel
def q4 : List (Nat × Nat × List Nat) := [(22275,11,[18225,0,10125,8100,7425,7425,7425,10800,10800,10800]),(22275,33,[13500,5400,0,4050,5400,5400,5400,6075,6075,6075]),(22275,33,[15525,5400,6075,0,5400,5400,5400,8100,8100,8100]),(22275,495,[14760,3960,6660,4635,0,5940,5940,8325,6840,6840]),(22275,495,[14760,3960,6660,4635,5940,0,5940,6840,8325,6840]),(22275,495,[14760,3960,6660,4635,5940,5940,0,6840,6840,8325]),(22275,45,[11385,3960,3960,3960,4950,3465,3465,0,5940,5940]),(22275,45,[11385,3960,3960,3960,3465,4950,3465,5940,0,5940]),(22275,45,[11385,3960,3960,3960,3465,3465,4950,5940,5940,0]),(22275,33,[5400,15525,0,6075,8100,8100,8100,5400,5400,5400]),(22275,33,[5400,13500,4050,0,6075,6075,6075,5400,5400,5400]),(22275,45,[3960,11385,3960,3960,0,5940,5940,4950,3465,3465]),(22275,45,[3960,11385,3960,3960,5940,0,5940,3465,4950,3465]),(22275,45,[3960,11385,3960,3960,5940,5940,0,3465,3465,4950]),(22275,495,[3960,14760,4635,6660,8325,6840,6840,0,5940,5940]),(22275,495,[3960,14760,4635,6660,6840,8325,6840,5940,0,5940]),(22275,495,[3960,14760,4635,6660,6840,6840,8325,5940,5940,0]),(22275,11,[6075,4050,10125,0,4050,4050,4050,6075,6075,6075]),(22275,495,[6660,3960,12060,5985,0,5940,5940,7650,6165,6165]),(22275,495,[6660,3960,12060,5985,5940,0,5940,6165,7650,6165]),(22275,495,[6660,3960,12060,5985,5940,5940,0,6165,6165,7650]),(22275,495,[3960,4635,10035,5985,5625,4140,4140,0,5940,5940]),(22275,495,[3960,4635,10035,5985,4140,5625,4140,5940,0,5940]),(22275,495,[3960,4635,10035,5985,4140,4140,5625,5940,5940,0]),(22275,495,[4635,3960,5985,10035,0,5940,5940,5625,4140,4140]),(22275,495,[4635,3960,5985,10035,5940,0,5940,4140,5625,4140]),(22275,495,[4635,3960,5985,10035,5940,5940,0,4140,4140,5625]),(22275,495,[3960,6660,5985,12060,7650,6165,6165,0,5940,5940]),(22275,495,[3960,6660,5985,12060,6165,7650,6165,5940,0,5940]),(22275,495,[3960,6660,5985,12060,6165,6165,7650,5940,5940,0]),(22275,15,[5940,5940,5940,5940,11880,0,5940,4455,7425,5940]),(22275,15,[5940,5940,5940,5940,11880,5940,0,4455,5940,7425]),(22275,99,[4950,8325,5625,7650,13275,5850,5850,0,7425,7425]),(22275,495,[3465,6840,4140,6165,10305,5850,4365,4455,0,5940]),(22275,495,[3465,6840,4140,6165,10305,4365,5850,4455,5940,0]),(22275,15,[5940,5940,5940,5940,5940,11880,0,5940,4455,7425]),(22275,495,[3465,6840,4140,6165,5850,10305,4365,0,4455,5940]),(22275,99,[4950,8325,5625,7650,5850,13275,5850,7425,0,7425]),(22275,495,[3465,6840,4140,6165,4365,10305,5850,5940,4455,0]),(22275,495,[3465,6840,4140,6165,5850,4365,10305,0,5940,4455]),(22275,495,[3465,6840,4140,6165,4365,5850,10305,5940,0,4455]),(22275,99,[4950,8325,5625,7650,5850,5850,13275,7425,7425,0]),(22275,15,[5940,5940,5940,5940,4455,7425,5940,11880,0,5940]),(22275,15,[5940,5940,5940,5940,4455,5940,7425,11880,5940,0]),(22275,15,[5940,5940,5940,5940,5940,4455,7425,5940,11880,0])]
def p4 : excOK cls 22233 496219458928 q4 = true := by decide +kernel
def e3 : tauLe cls 22720 496126237984 = true := by decide +kernel
def q3 : List (Nat × Nat × List Nat) := [(22528,11,[18432,0,9216,9216,8192,7168,7168,10240,11264,11264]),(22528,176,[14464,5248,0,5632,6528,4608,4608,7552,6656,6656]),(22528,176,[14464,5248,5632,0,6528,4608,4608,7552,6656,6656]),(22528,44,[13824,3584,5888,5888,0,5376,5376,6144,6400,6400]),(22528,16,[15488,4224,5632,5632,7040,0,5632,7040,8448,8448]),(22528,16,[15488,4224,5632,5632,7040,5632,0,7040,8448,8448]),(22528,44,[11776,3584,4864,4864,4096,3328,3328,0,6400,6400]),(22528,176,[11392,4224,3584,3584,3968,4352,4352,6016,0,5632]),(22528,176,[11392,4224,3584,3584,3968,4352,4352,6016,5632,0]),(22528,176,[5248,14464,0,5632,7552,6656,6656,6528,4608,4608]),(22528,176,[5248,14464,5632,0,7552,6656,6656,6528,4608,4608]),(22528,44,[3584,11776,4864,4864,0,6400,6400,4096,3328,3328]),(22528,176,[4224,11392,3584,3584,6016,0,5632,3968,4352,4352]),(22528,176,[4224,11392,3584,3584,6016,5632,0,3968,4352,4352]),(22528,44,[3584,13824,5888,5888,6144,6400,6400,0,5376,5376]),(22528,16,[4224,15488,5632,5632,7040,8448,8448,7040,0,5632]),(22528,16,[4224,15488,5632,5632,7040,8448,8448,7040,5632,0]),(22528,2,[5632,5632,11264,0,5632,5632,5632,5632,5632,5632]),(22528,176,[5888,4864,12416,6784,0,7296,7296,5120,6272,6272]),(22528,11,[5632,3584,10240,4608,5120,0,5632,4096,6400,6400]),(22528,11,[5632,3584,10240,4608,5120,5632,0,4096,6400,6400]),(22528,176,[4864,5888,12416,6784,5120,6272,6272,0,7296,7296]),(22528,11,[3584,5632,10240,4608,4096,6400,6400,5120,0,5632]),(22528,11,[3584,5632,10240,4608,4096,6400,6400,5120,5632,0]),(22528,176,[5888,4864,6784,12416,0,7296,7296,5120,6272,6272]),(22528,11,[5632,3584,4608,10240,5120,0,5632,4096,6400,6400]),(22528,11,[5632,3584,4608,10240,5120,5632,0,4096,6400,6400]),(22528,176,[4864,5888,6784,12416,5120,6272,6272,0,7296,7296]),(22528,11,[3584,5632,4608,10240,4096,6400,6400,5120,0,5632]),(22528,11,[3584,5632,4608,10240,4096,6400,6400,5120,5632,0]),(22528,176,[7040,6016,5120,5120,12416,0,5632,6272,7424,7424]),(22528,176,[7040,6016,5120,5120,12416,5632,0,6272,7424,7424]),(22528,11,[4096,6144,5120,5120,10240,4096,4096,0,6144,6144]),(22528,176,[3968,7040,4096,4096,10368,5376,5376,6272,0,5632]),(22528,176,[3968,7040,4096,4096,10368,5376,5376,6272,5632,0]),(22528,2,[5632,5632,5632,5632,5632,11264,0,5632,5632,5632]),(22528,176,[3328,6400,6272,6272,4096,10368,4736,0,4992,4992]),(22528,44,[4352,8448,6400,6400,5376,12800,7168,7424,0,5632]),(22528,44,[4352,8448,6400,6400,5376,12800,7168,7424,5632,0]),(22528,176,[3328,6400,6272,6272,4096,4736,10368,0,4992,4992]),(22528,44,[4352,8448,6400,6400,5376,7168,12800,7424,0,5632]),(22528,44,[4352,8448,6400,6400,5376,7168,12800,7424,5632,0]),(22528,176,[6016,7040,5120,5120,6272,7424,7424,12416,0,5632]),(22528,176,[6016,7040,5120,5120,6272,7424,7424,12416,5632,0]),(22528,2,[5632,5632,5632,5632,5632,5632,5632,5632,11264,0])]
def p3 : excOK cls 22233 496126237984 q3 = true := by decide +kernel
def e2 : tauLe cls 22720 487838831008 = true := by decide +kernel
def q2 : List (Nat × Nat × List Nat) := [(22400,25,[17024,0,8512,8512,8512,7168,6720,9856,10304,8512]),(22400,1400,[14256,5744,0,5600,4800,6128,4704,7472,6496,6400]),(22400,1400,[14256,5744,5600,0,4800,6128,4704,7472,6496,6400]),(22400,2800,[14856,6344,5400,5400,0,5128,5904,6472,7696,8000]),(22400,175,[14464,4608,6336,6336,4736,0,5888,6272,6784,7936]),(22400,2800,[14984,4680,5432,5432,6032,6408,0,6856,8064,7632]),(22400,175,[11776,4608,4992,4992,3392,3584,3648,0,6336,6592]),(22400,112,[11400,4680,3640,3640,4240,3720,4480,5960,0,5840]),(22400,2800,[11656,3144,3800,3800,4800,5128,4304,6472,6096,0]),(22400,1400,[5744,14256,0,5600,4800,7472,6496,6128,4704,6400]),(22400,1400,[5744,14256,5600,0,4800,7472,6496,6128,4704,6400]),(22400,2800,[6344,14856,5400,5400,0,6472,7696,5128,5904,8000]),(22400,175,[4608,11776,4992,4992,3392,0,6336,3584,3648,6592]),(22400,112,[4680,11400,3640,3640,4240,5960,0,3720,4480,5840]),(22400,175,[4608,14464,6336,6336,4736,6272,6784,0,5888,7936]),(22400,2800,[4680,14984,5432,5432,6032,6856,8064,6408,0,7632]),(22400,2800,[3144,11656,3800,3800,4800,6472,6096,5128,4304,0]),(22400,2,[5600,5600,11200,0,5600,5600,5600,5600,5600,5600]),(22400,112,[5400,5400,10200,4600,0,3800,6000,3800,6000,6400]),(22400,1400,[6336,4992,12464,6864,6064,0,7312,4928,6416,7664]),(22400,400,[5432,3640,10136,4536,5936,4984,0,4088,6272,5936]),(22400,1400,[4992,6336,12464,6864,6064,4928,6416,0,7312,7664]),(22400,400,[3640,5432,10136,4536,5936,4088,6272,4984,0,5936]),(22400,112,[3800,3800,10200,4600,6400,5400,6000,5400,6000,0]),(22400,112,[5400,5400,4600,10200,0,3800,6000,3800,6000,6400]),(22400,1400,[6336,4992,6864,12464,6064,0,7312,4928,6416,7664]),(22400,400,[5432,3640,4536,10136,5936,4984,0,4088,6272,5936]),(22400,1400,[4992,6336,6864,12464,6064,4928,6416,0,7312,7664]),(22400,400,[3640,5432,4536,10136,5936,4088,6272,4984,0,5936]),(22400,112,[3800,3800,4600,10200,6400,5400,6000,5400,6000,0]),(22400,2800,[4736,3392,6064,6064,9864,0,5112,4928,4216,5064]),(22400,700,[6032,4240,5936,5936,11936,7184,0,6288,6272,5536]),(22400,2800,[3392,4736,6064,6064,9864,4928,4216,0,5112,5064]),(22400,700,[4240,6032,5936,5936,11936,6288,6272,7184,0,5536]),(22400,7,[4800,4800,6400,6400,12800,8000,6400,8000,6400,0]),(22400,2800,[6408,5960,4984,4984,7184,12296,0,6472,7168,5584]),(22400,25,[3584,6272,4928,4928,4928,9856,4032,0,5824,4928]),(22400,2800,[3720,6856,4088,4088,6288,10504,5376,6472,0,4688]),(22400,2800,[5128,6472,5400,5400,8000,13064,6352,8136,7248,0]),(22400,2800,[3648,6784,6416,6416,4216,4032,10504,0,5128,5816]),(22400,25,[4480,8064,6272,6272,6272,5376,12544,7168,0,6272]),(22400,700,[4304,6096,6000,6000,6400,6352,11936,7248,5664,0]),(22400,2800,[5960,6408,4984,4984,7184,6472,7168,12296,0,5584]),(22400,2800,[6472,5128,5400,5400,8000,8136,7248,13064,6352,0]),(22400,700,[6096,4304,6000,6000,6400,7248,5664,6352,11936,0])]
def p2 : excOK cls 22233 487838831008 q2 = true := by decide +kernel
def e1 : tauLe cls 22720 487830446496 = true := by decide +kernel
def q1 : List (Nat × Nat × List Nat) := [(22233,7411,[17097,0,9210,8349,7782,7044,6525,9969,10425,8664]),(22233,7411,[13485,5598,0,5361,4011,5430,5253,6042,6069,6111]),(22233,22233,[14536,5788,6412,0,4273,6188,4492,7907,6784,6684]),(22233,7411,[15663,6348,6189,5400,0,5676,4968,8124,8232,8400]),(22233,22233,[14473,4420,6418,6125,4486,0,5401,6573,6754,7859]),(22233,7411,[15432,4860,7200,5388,4737,6360,0,7248,8595,8220]),(22233,22233,[11440,4312,3997,4811,3901,3540,3256,0,5947,6140]),(22233,7411,[11280,4608,3864,3528,3849,3561,4443,5787,0,5820]),(22233,22233,[11473,3040,4099,3621,4210,4859,4261,6173,6013,0]),(22233,7411,[5598,14808,0,6222,5439,7596,7938,5283,4854,6657]),(22233,22233,[5788,14137,5551,0,4840,7493,6316,6287,4708,6369]),(22233,7411,[6348,14130,4761,4833,0,6414,6225,5937,5589,7518]),(22233,22233,[4420,11464,4252,4820,3748,0,5920,3648,3373,6239]),(22233,7411,[4860,11385,4515,3564,3480,5841,0,3804,4695,6081]),(22233,22233,[4312,14281,4756,6431,6088,6465,6700,0,5491,7445]),(22233,7411,[4608,15033,5079,5604,6492,6942,8343,6243,0,7581]),(22233,22233,[3040,11704,3553,3936,5092,6479,6400,4868,4252,0]),(22233,22233,[6412,5551,11773,0,5623,6119,4600,7226,6076,5934]),(22233,7411,[6189,4761,10200,4050,0,4257,3726,6093,6174,6300]),(22233,22233,[6418,4252,11848,6194,5905,0,5578,5961,6115,7178]),(22233,7411,[7200,4515,12453,5280,5979,6183,0,6459,7779,7362]),(22233,22233,[3997,4756,10039,5492,5932,4152,4045,0,5920,6071]),(22233,7411,[3864,5079,9933,4236,5907,4200,5259,5814,0,5778]),(22233,22233,[4099,3553,10210,4371,6310,5540,5119,6242,6055,0]),(22233,22233,[5400,4833,4050,9673,0,3761,4749,4490,5721,5989]),(22233,22233,[6125,4820,6194,12313,6401,0,7097,4854,6158,7363]),(22233,22233,[5388,3564,5280,9880,4956,4664,0,3833,6303,6028]),(22233,22233,[4811,6431,5492,12718,7535,5259,6671,0,7070,7363]),(22233,22233,[3528,5604,4236,10312,6360,4157,6735,4664,0,5920]),(22233,7411,[3621,3936,4371,10305,6621,5355,6453,4950,5913,0]),(22233,22233,[4486,3748,5905,6401,10162,0,6109,4125,4198,5135]),(22233,7411,[4737,3480,5979,4956,9705,5652,0,4092,5331,4788]),(22233,22233,[3901,6088,5932,7535,12025,5988,6412,0,5839,5864]),(22233,7411,[3849,6492,5907,6360,12081,6117,7707,5895,0,5652]),(22233,22233,[4210,5092,6310,6621,12610,7583,7693,6449,6181,0]),(22233,22233,[6360,5841,6183,4664,5652,11761,0,6076,7242,5762]),(22233,7411,[3540,6465,4152,5259,5988,10113,4428,0,5766,4854]),(22233,22233,[3561,6942,4200,4157,6117,10315,5796,5968,0,4715]),(22233,22233,[4859,6479,5540,5355,7583,12718,6719,7459,7118,0]),(22233,22233,[3256,6700,4045,6671,6412,4428,10504,0,4600,5168]),(22233,7411,[4443,8343,5259,6735,7707,5796,13038,7134,0,6195]),(22233,22233,[4261,6400,5119,6453,7693,6719,12481,7145,5638,0]),(22233,22233,[5787,6243,5814,4664,5895,5968,7134,11734,0,5627]),(22233,22233,[6173,4868,6242,4950,6449,7459,7145,12313,6206,0]),(22233,22233,[6013,4252,6055,5913,6181,7118,5638,6206,11833,0])]
def p1 : excOK cls 22233 487830446496 q1 = true := by decide +kernel
def e0 : tauLe cls 22720 484102023840 = true := by decide +kernel
def q0 : List (Nat × Nat × List Nat) := [(22720,71,[16320,0,8480,8480,7840,7840,6400,9920,8000,8320]),(22720,2840,[14536,6696,0,5680,4760,4760,5672,6472,7688,6728]),(22720,2840,[14536,6696,5680,0,4760,4760,5672,6472,7688,6728]),(22720,2840,[15176,6696,5400,5400,0,5680,5032,7752,6888,8168]),(22720,2840,[15176,6696,5400,5400,5680,0,5032,7752,6888,8168]),(22720,355,[15296,5376,6432,6432,5152,5152,0,7040,7744,8384]),(22720,355,[11776,5376,3712,3712,4352,4352,3520,0,6464,6144]),(22720,355,[11904,3584,5056,5056,3616,3616,4352,6592,0,6400]),(22720,355,[11584,3584,3776,3776,4576,4576,4672,5952,6080,0]),(22720,2840,[6696,15176,0,5680,5400,5400,7752,5032,8168,6888]),(22720,2840,[6696,15176,5680,0,5400,5400,7752,5032,8168,6888]),(22720,2840,[6696,14536,4760,4760,0,5680,6472,5672,6728,7688]),(22720,2840,[6696,14536,4760,4760,5680,0,6472,5672,6728,7688]),(22720,355,[5376,11776,4352,4352,3712,3712,0,3520,6144,6464]),(22720,355,[5376,15296,5152,5152,6432,6432,7040,0,8384,7744]),(22720,355,[3584,11584,4576,4576,3776,3776,5952,4672,0,6080]),(22720,355,[3584,11904,3616,3616,5056,5056,6592,4352,6400,0]),(22720,2,[5680,5680,11360,0,5680,5680,5680,5680,5680,5680]),(22720,284,[5400,4760,10160,4480,0,5680,4120,6040,3960,6200]),(22720,284,[5400,4760,10160,4480,5680,0,4120,6040,3960,6200]),(22720,2840,[6432,4352,12104,6424,6064,6064,0,6240,5728,7328]),(22720,2840,[3712,5152,10184,4504,6064,6064,4320,0,5248,5888]),(22720,2840,[5056,4576,12744,7064,6544,6544,6368,7808,0,7360]),(22720,2840,[3776,3616,10504,4824,6544,6544,5728,6208,5120,0]),(22720,284,[5400,4760,4480,10160,0,5680,4120,6040,3960,6200]),(22720,284,[5400,4760,4480,10160,5680,0,4120,6040,3960,6200]),(22720,2840,[6432,4352,6424,12104,6064,6064,0,6240,5728,7328]),(22720,2840,[3712,5152,4504,10184,6064,6064,4320,0,5248,5888]),(22720,2840,[5056,4576,7064,12744,6544,6544,6368,7808,0,7360]),(22720,2840,[3776,3616,4824,10504,6544,6544,5728,6208,5120,0]),(22720,2,[5680,5680,5680,5680,11360,0,5680,5680,5680,5680]),(22720,2840,[5152,3712,6064,6064,10184,4504,0,4320,5888,5248]),(22720,2840,[4352,6432,6064,6064,12104,6424,6240,0,7328,5728]),(22720,2840,[3616,3776,6544,6544,10504,4824,6208,5728,0,5120]),(22720,2840,[4576,5056,6544,6544,12744,7064,7808,6368,7360,0]),(22720,2840,[5152,3712,6064,6064,4504,10184,0,4320,5888,5248]),(22720,2840,[4352,6432,6064,6064,6424,12104,6240,0,7328,5728]),(22720,2840,[3616,3776,6544,6544,4824,10504,6208,5728,0,5120]),(22720,2840,[4576,5056,6544,6544,7064,12744,7808,6368,7360,0]),(22720,71,[3520,7040,4320,4320,6240,6240,10560,0,5760,4800]),(22720,355,[4352,5952,6368,6368,6208,6208,12096,7296,0,5760]),(22720,355,[4672,6592,5728,5728,7808,7808,13056,7296,6720,0]),(22720,355,[6592,4672,7808,7808,5728,5728,7296,13056,0,6720]),(22720,355,[5952,4352,6208,6208,6368,6368,7296,12096,5760,0]),(22720,71,[6080,6400,5120,5120,7360,7360,6720,5760,12480,0])]
def p0 : excOK cls 22233 484102023840 q0 = true := by decide +kernel
theorem exc_ok : ∀ c ∈ exc, ExcOK cls 22720 22233 c :=
  excs_cons ⟨e0, q0, p0⟩ (excs_cons ⟨e1, q1, p1⟩ (excs_cons ⟨e2, q2, p2⟩ (excs_cons ⟨e3, q3, p3⟩ (excs_cons ⟨e4, q4, p4⟩ (excs_cons ⟨e5, q5, p5⟩ (excs_nil))))))
theorem den {V : Type*} [Fintype V] [DecidableEq V] {w' : V → V → ℕ} {A : Finset V} {s t : V}
    {r : ℚ} (hw : Symm w') (hs : Simple w' A) (hd : degs w' A = (cls.degs : Multiset ℕ))
    (hsA : s ∈ A) (htA : t ∈ A) (hst : s ≠ t) (hc : Conn w' A) (hr : IsRes w' A s t r) :
    r.den ≤ 22233 :=
  class_den (wf_left w) closed exc_ok (by decide) hw hs hd hsA htA hst hc hr
end D3x2_4x8

-- Restrict the resistance certificate to graphs with two vertices of degree three
-- and eight of degree four.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d5e326dab61a8bd00825e02e10b638c80c49f68/proofs/oeis-a340708.R2.H3.lean#L4194-L4197 (via LTS Wiki)

theorem den19 : DENH [(4444444433, 22233)] :=
  denh_cons (d := [3,3,4,4,4,4,4,4,4,4]) (T := 22233) (n := 4444444433)
    (fun V _ _ w A s t r hw hs hd hsA htA hst hc hr =>
      @D3x2_4x8.den V _ _ w A s t r hw hs hd hsA htA hst hc hr) (by norm_num) (
  denh_nil)
end Enum
end A340708F

-- Tree-count certificates by grigiq, using the shared checker above.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d5e326dab61a8bd00825e02e10b638c80c49f68/proofs/oeis-a340708.R2.H2.lean#L2726-L3297 (via LTS Wiki)

namespace A340708F
open Finset
namespace Enum
namespace G44444333333
def cls : Cls := mkCls 11 [3,3,3,3,3,3,4,4,4,4,4]
def K := ckG cls 21952 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [256,514,1030,131968,263938,527878,16892128,16892129,8446065,16892132,16892133,8446067,2111517,1055759,263940,527882,8446128,33784516,135138068] (unpack19 1159 565359370296993753634175521915227836320995559398121418775228332181152603730207171405432605395467900207283821529197695660096621609750414343954173233442976913861695349961769081586814476524402257822372030071439753116332607081542719994239876977048775464004010693799540549112709317257610365978437345152627628316023674287245001138726138864174410423938045085044652175141491060128691301773734021825748737109766274759619763115282391215016475620105531042835761122432780702593294895600971606309263185333401965106890194981203111682027204058676393096864643123835910777734285813251003205440232038706852503132815526698961614933346150266232186030703155027343924254178211669496935057532913614064490080238804507626092266517642432129358346357720958931132594702282732070112395430079048529343993771597489875596523206909048485921674965408125544874906109743601488224787018793224181809445749367211627364675373598777718737700661681342540829352877954052612096732231688815292906952615955717546286470635750381017732720647691341953371689033026160040075279405473611299580346744175568057012092259880308126431117371957610182246339423494129050137854825555268223583463018587544653167825335328130681814186093405492589932387703665896732917550854571375810094002473533234473286297531450371486491482468874791400193734435739901890007069608427349796150372414209269222725971521919335940650572556904876352592154968520533695563954427149586238626911111217623304946156420757126249834380507984734413506331272023225112508844179112262133623841726004612834338510021575973931433622917530265506892452099678040262571492062746913443451581555651335515383474608433560057869503647987501147447897857108568446994343180336739136076053237274233227736028296589808326965847304920493632973606847399924566593876323110235884775837052617150543791235764358672600472838457714700279411244666443128821217371751552783212067056958075951795884310820492576465238514528108445860009641270911245252956047650211730737562961135177336355137607127176600125454192324167241630737930690892160499087495830515433291903699888806632018304740512671358189998570036866419521212650029343681855278374710112180833462451703999584088781290980976368153179577933563797635162123917989927446782844451484283118910033053786550578489215922763611597770701713861490068873672532563686624936239100552875674374469152232670450837725241246362647820962719446098560417034868470384491206330157478965954255397903811448936070544156603740464458029141288512519292417278242359791434060046336702063456741881055044920993261044420032579276422115518267363040912879938679830694002698563437043457141462382745670220375925983525814396074566165298175702725033921200618335961450066696344871762420778885759571323835365297499936865782117759853903960775563084820681607974829155878737280075786590628506071450265749197781510115262339547189616710083204481822789353859723872541443992044919129911649700211268445623095958592204365394275498987715470293837491981630128605950460102759553455051142818342770566873706708869322743515386565751277816417221247914689123320972434632821529621850174764044461160439973417191562925998032695207068713047159470218513443116328697330654203246065909327293054230443927418140027289561387158975491105011910545373450845758177955793356609630117215736926720637327143164439740010278601852972100030700838215194872276645744367453793912988198639477537132934352856459782440469373104456526793625775450637625780254840675095817189716044734228543841521076180351307133627225096580896091697164689970929430604266401378611528687592371709588755912660367807233707417001084586461944804690940975404614848790537543516630698827443696096941985433087984669276907930687456097964361063199726907617257883219536929913363685983172062439194827983746778402793670744483182249834430072335175450163944039567820094083766104508701372486784499638146021154211943231079946237162654546159784488324574865147312296965041179742386286315815800659521549653200148309054422245894943559316352966711152601934827447726955784421805124207128591090771283579747885633900018746812505530653438222618763935581362136703279760163047756492665740532024652784863835617015372267370032436731321402496508410821471477422517472853677827494633476104722991592604620482371549500991118786587213888600607011015700991285801995334640793254265776316580294626361367493882562546714275047078117892160870624059770174337215798826712511291305652432691459871054708377192023305807872433966040948621263580029618657387812073878174162001455571939710750389591437804519390954795544708358713128726396237206189515739182990192833028632072645935104562) = 247052156010496 := by decide +kernel
def c1 : K 247052156010496 [270276138,270276139,67569035,16892259,33784520,135138084,270276170,1081104684,2162209370,2162209371,540552343,67569043] (unpack19 548 45327732917906124831508844738508082200994094988138283192297896880382426074077857696205169875121855959751951159801563355028004104819974822957980777342997730892527433638059832380435496383360832493658684689213336024798414769936732804076609102888856430500828305964118961218509511635852176015248831548963374277254644736899885212419657846047263513611278402804485396592105417044250973534673996957655302500699798541693684238415047207333395493025827148374919493302479316208143316077170934461496027126225745833180739397205361970777757502334103856962178573453267091104418018858369110014886473024686304260704950714249474609041423310225071928693108709590331786781395247400570640609488515267661732684033811431764438356166872909973480791389072499186043915861889762305023082500744715284023733355909924433367780063738334583163400164175404639014074790685222799670469770738914994426951855637825117950215690700018762558757474576692552315917632045428034962180456034369077178864761096454754798833805795765362781598327245035233654287158894900449132466147151496812077963547056242423944954259656547931371730221921513473021748863268580394368558908818989254737289866304132465473017331233487541445411836381590899983638302887882621431905057634373976617165084637552054783782652132726652452450820632566121920413229298397968743546735308375361573317939968075275206359137253574959462055904960108850061378487014595205116778923552734928941245003885350190682113937308763264166718937471279629107656208809917774181403362265335396495356397651382534136187046857267526535911078556264138122829404178050435713203786042208649926748510898680108964042154877826753301530738073065827225300466209298410432241926518265166175479435388959413849773415843298547879630915814840447983866272288794395610952870930651191474924310003984498096988251890331848482180605174760053085362022737303516088417383435601747913054141365167696990554325343733684467745583546309896815028590083785696127385054216245894630809494150776043080018511129282206618105293969524362022033750487337054327422707815531034075463428669138418158240769837078833821231105228598509736655032301056932572960167028413868915177431182570442961924691644371721394294871339262947276798325370901337560299623573065080305940456516465279935044539602108051719275551134577429705356808304329538176590800560617973972631696989669935649897107008707861615614253590858018303876651814264472228538894761266456894806637847476066691453063827012846709136608487422052737465709847293651142252817264147586882994248005717653671683179122591269433571971837803240135421486014025891966000708) = 247057256284160 := by decide +kernel
def c2 : K 247057256284160 [16892261,33784524,33784525,16892263,2111533,1055767,131971,65986,527896,4223176,67570832,135141666,270283334,2162266680,4324533362,4324533363,1081133341,540566671] (unpack19 706 1094927708590370512644707156463651611125384439788079351167108571184344926558735857887168861872505684848348647369220642480269325258900993980694788733696859828996810567535415534031804773780993198972225085599050670200112224046735358269583577530723902450067843671829336019773117922543193325354506901979790203522020516673127931259314872091832479243423637391017502997963354251438588077674182945668294531283321189341971392036312415730201855078064568460426624607426011490709116609383179890703892706669920417365208363126691755311391427110431544727692121829726708568699825035147745161221595558734582454370625907342653925139595038314714084440978482269317332853726334810787844239475346361386463351725990748225001747141927609582455346248212490906624989621202642504104109307414500193953347511328080212441243449380959200651812776004686072488448767803422456992076298050187830798660895780572110308354953239383341623734061841811912239426393680324632051765956602698364864497759075561497036469965640287522576211692139767170630117230175632035068823785166272751327900278213595795650695731027088822248418124716263331955409842980131609482945354593158305433334909889411367153555582435275328552146063933555235141115507408272589327511531895442631412703041855728444333209012437183546387877359346213428374670783197806284982212592380467311533047229918137638766142096598119510255945033530024626135341763619429382413611233711484268644474698727489125208233618220083137347672530660399092591840477625723194668713782490935436508218867731929166043018082560369999658183665063522934031679298616722061525459472498117056076947125287183390514870208298517402216922821104249030345434084986587376358995138617357017678081203810267172517280506524736998764226840021475863165976204878954987714053726319629538552126023086987345737151436842501400614914671381082972167122341048249338214893276392565409809860219204537400710069038298312933652452967782548697969258972228483961012352297300872640832549559583851875140704922109689077873635701022125788312207000002067105856884989148439438346662356779392473861940815288911270029903546927221671614530216386212679016716756828747319198622684933670716770228194013351869173717864706029417385319206470500467068122306411483937328062387718852451344290160073394781966924883251062787244683701490925462181957915101709037167432366926003357074933542374925808873195135243925419306922892946796801614080264904042844722146876718899866639255300174411525318573472736460211256318370460909129957146432475701840201795072714936636044251024007115787814657552186232143948333436235877035001654530474670950656272704988105732621137553602014698792163578987238065710661501198570559066981339516559022178923257713707095640289247190394628084275916697647117896809742446020988145722250595791975098697475928379912760640515440237627700560050801029633941490187116638349337828063954658012525411122585716179284957149623262059805472455712056367825651120289131682771340296079822709897247933291361914742608820743052349226731499674321806537700074776533691781836546616313657937155155074556466043447059470837837256835854036760757763116969660339016729129) = 248018255216640 := by decide +kernel
def c3 : K 248018255216640 [33785417,16892709,8446355,2111589,1055795,263949,131975,263952,527906,4223256,16893028,135144232,270288466,1081153868,1081153869,540576935,67572117,270288472,1081153892] (unpack19 665 122956614480069215263610395128742908510884554275445957919782263688152744263292446627377897328988461157068584214047435820599642532755556187498848286219810185241914732539998130407631488929720972756763332411199813072587371753606662920545136162524745964389124841988083833378152277313578622475464565856103712952218460002504834264956804290761933260726539937661784757048459158312616679418689751960866548257619705410424251506995445824886493679504315811201793690427421330760855786800367405999584225024869847794485584754659774838305180647988962303944271167215941298967708394165175809731196832248276505361976660115876398960983486129506594317669699997416135909264738089899666120592159400222255592556421874922406528519247000425711638189153810784402164414693238166528247357436655938176151287858573153988069452256512334085149284763873441258188646135117196796135990052454227877148828467561370522661200406996985842396908060500920581780283907656209595028908123779350281647174446165748887529946141982627578280811862701447085267468236129775776626959905777870894559705108457543306326505018093488193563976828598084480052961876235484704384739508072499219992965960175362426474719447345118695944780842460643124551310543939938275413503347206995441696798227872350829866673484653421107565678467695774463219089541946279999528171132431071893896076787474389724960819522641365765866037958667212629292786470659634908118455079605152493015573841999383955544564535706989555502740029305602497685792124001849122384222314073745989261614491857372351931046018836703947507515162879088474278996750799407325130207686406854990034231501449668632453847909135247997241702385994079390767332169401800115075349633976895981890641383309012268886872587608586480255195069752246929226943147757478582818407529070770364343853288837734073178368348799333487695410602905995173041767478730635861191931021207361513156726048907029146447297254716501306708988146074979533417044783316055378145871945666414653021403253529861976608541686636349816693095809967451623630002593218763263284309943481196470321269168246836341092328503784402593725415764590262076034740224964701188760764866863298902209063221415990759830404390616838060180984599462737473738246703280006130671993122221115360851415417362148478221778918307830653980067370090047436073266659757648842713149646160265582229264370626050305328885035599773970352481294520170064788056326040097229156629959744425864221403165866476490737049675548423557246477942023251951660361183142498182750147024086058344374795629170556951790020419043437821529646005810095353498725272911727735857551669535581839516283405195878046599398341263390710327615360561824125981531061290694178930550332111779019906180427759345142350089293355554101317714394241497217795255540841488293994822878799725243155593449545073667339271432882218) = 248707765239808 := by decide +kernel
def c4 : K 248707765239808 [1081153893,540576947,135144237,67572119,16893030,270288496,1081153988,1081153989,540576995,135144249,67572125,33786063,16893032,135144264,270288530,1081154124,2162308250,2162308251,540577063,67572133,270288536] (unpack19 320 15507015191420977559167733234447151310112053078407117238657736718740025147908384492716525131484035704732434194253326750205092522345737368047299066287797815532300294022716977561652662288882332823692478729260002439652078546741698906082865817763735962597833332384521860044744218466006611729625746368742765291744577405623443499789398534731945235425638094714803544851112124725940260060472727785515793937654251511084930012841843873701227630977823745665116664867045576057377251000522611305968488787687605898624655993556960514765319188593080613758993516836324656732602736548828000199518779328511213850449443043458369682300004684155097440480755198807871866236097983590432955971567059625186643137843783050825884459360759415935250172147447791568465602973027542904785068091884297087920694113130656725676496650608198908479088762142805563951133518464026593958024090932791130384877492463647933633881799938124252270027808781829232526215259622109928407045447627831225602256612872963184382032859119233093783469326911430112206578847245820840706434077865473606971388634698501691306802878211603443145130756561749049620546435005078550084439644254582414450418921514173989245807398219323800882854667240124773840256945693026125264727907538677383722169052701617665220586263215731736398610382919093037151074684289985839773031535907087808270792571475560068735403209977595755089554168120016192610710191122009142222550296856911923523559764672728770319375857364031632065089778392015618487874240) = 248716321619968 := by decide +kernel
def c5 : K 248716321619968 [540577074,540577075,135144269,67572135,8446517,4223259,1055815,131977,527912,4223304,16893220,67572884,67572885,33786443] (unpack19 603 2360565428449589202057016379644049598493910959265975175794915156850304838154144900105571715147867040392651619539698743988115876063118534655388382289728987272805022521982513113977449891501301631515864939768400540580778265716760482441243603644813398828455988475907307818979437545237113699631387235396167871708308817151957403232591897785412998870169809329307889556452061484372349360670835839104325634156354378230462630314137861552747453910178286709360010621958115146973874383008220110223486103139074556637208872733929372884422514777201244559054429666624273913027019015466088656879729737843686212303808768701703656079203458309340984021004066572309908350581909075022589480663162654654149585758601710121197314816012002078127048490155698806631382893215209327009429265211977266996052944214816540841320164726253838069219333581800481923318222987542589776677871952128486846302568979191296352208575402773204042412767559847855854587051572693678948965336050614135349609842677179593629380371162050334778763193559302923060993586903799213222956420047005160665643735965683148783749307216692466105284893597306916424086884778470382506467055113095492524123460727049869571280213388696018914772552362197434473894010712278032655648023082043357770045486105235748409774746502386706565951331452171967197848757054502040481698945896875281212562907358663242569959566165366862252963856141248121604034705521258937467947143883189417830276419620706286689561354983549109895730049720485676935828139957658862823156733652656738204306671807438071540080083042176814903620340540792982526490368977216266834657546927405119659255097662861919764941654500640053412004511673061206543283850861812649836183552906922311567826288716570255468813468246756419639061997354811477751324151137888524096823538103236524036943672963452449110516306727864253159719764104966896289201287280584865350695173227054805178140991172587960587332297856873482920765525837184674751572631553022705210648844073348415684588140784526304723201535556376600145978671100898228489724541958194217819039243388098674903149598993127393685616471364673670245250832957557536993641330643270750782038516707398389084654401318257487012332527130242461561515776366988425296453659596752647190466205624764895750524079690067080671043163822335546576374477943076135613651220577647541023051920586122148687443076269580982532157292745827871300648045622007090110551540564436336113266874823554503955712503040391398699055249676394678393729589078124900872287712074073684170373217073539518560769441512623188634099783975209247178347999950013046028315988440467051311361543252198003493116616748948338929637848281960110580439468100) = 249120988069888 := by decide +kernel
def c6 : K 249120988069888 [67572888,270291556,1081166228,1081166229,540583115,135145779,33786445,16893223,8446612,67572904,67572905,33786453,270291632,540583266] (unpack19 382 2570857527710172191866946945087484796720017137636966794484127592845847319760473632536925152255920612942026471789742039996799876530132136348143391914302760322412927916515436489078938499061800554613194454878611342026401089662135802175013103505070585101142513837302016987872315155197933547566141935004297154255933841315460762054573386879937640225668779400321088217257058449559813178052360016086545310520294386178673624413579766887804724610009214014250680101182011239334426228402310042530583758646743981681827241508181326003298925215085604179905092901989163374316506548472233633681365950872647464358905856748445617306970060798403465277110111104339965426225721853141428005263283884547111829522105515641396992900273754798419427064149513697201359329482809138912359166388628659394637723049587521865179170030053405749840356135650693760482505625540288866505222113960762873683523492877222946044654421513690661286986741717118467811690208398926045163074172075972393959169369635613636222894103324810159957654634256313261362731390556098175887135075857146549183024349625962939656883975653444046671671239786024456053111590256887121184323689124663604589886298637156772962274445158584967769364796439010040391332518824998598592219758063531138435842392712142724487721191052939894643271587503988347841179308807872515675904115122645083737409741503381109469803829581218455232137367662794960953584366000833639333286733099172223127751555300023436927481559642447819168441582550657408114716385547539939605655169633242100832327514335220168820830986604961510478050637845292261472915544805412070335229721981633864140662628007701683536442448670719899738713187309939207868042187606252508464049885973493611767708856538574484213895065528432930337965943587752675587036021879314343858530024962770369804573575886681455530649196562751565351012) = 249131926814720 := by decide +kernel
def c7 : K 249131926814720 [540583267,135145817,67572909,33786455,4223307,2111654,67572960,67572961,33786481,16893241,8446621,4223311,263957,131979,32995,8249,4125,2063,129,65,528,1058,16944,271120,542242,2168972] (unpack19 932 2178274956589440790975778113453372190111848137865513178331123458004311194369251132981493524166981714402226700179286608409057183683764210800116876450684128845667529355734241746521429867040537710656864594076153765016240323339176506154123179056536449035012677036712389446048404790044105414069056942536470185610389996002091133202892176024997082645507645629656830384309367131482203176697788642351692259899795586440725227890493823664568364165861573028255980190261886788494889983303527789935488287665728160010914687389575718981111290302355754337728676970251020403321032211833405428630556583716647398929890671046375345853907874196643328807489468010321722580959634006454547945042110782459623339981608010018724433102504832227283015594262860830184555795040399059135434718516896611692772768336647595536267109135410263974738956279924750294172232103664964009115993202277397985059973586238740179368292042533810426856677607277989438139840335427750768538725402192258033519005605018781831421516353257844565604222306585788260087123584149609591402421146045575442892872001984662890716949076299592073321003621923047973682502437671116757837386368060209490355717796448181142145350365295886634555778989221353679252616774379821221659363784165990169435430923807842092427220762595969129712779053106589396281445298069911537462559894961455448769699317312768648694761048655788302763459929716548062344311355909010772967593395745100984740185472564165130020748009952626326370346382927197540446192224258965216267871283163272233737034389164431111212268981383578388777980266562223075751875076543096227217249748297802284693764342140369597855049185519556794529333484409628473567333472412165840221598185687305197355822608253539858762407285729554041403440065027362381650305672135056137042551706722453572780241280637915328177609412197219486312146872653345763074793214644330784765317384860327117727109380856502180854132960424022926239643615373187074145299142278845677216669419276823060084961093770646274554510958935451018161802499830238685058987870617518041406225925541990931427002582263469689048472651581288573339369291120922422122274905961432340169378182258664740618345823072056997747340162168879871688069019509025958065153456146708844524577191891122304572973694380374353738768676622957684460463599262768249338706481473041562715348131099597981523161065101239675315898004197670580613417408334935335098814391109119989427299636556010335507782670358370354819523024510366653096211112281587134809335050437068242851540566688495386399134036631607939056692553549361464772641088551494970072514347773721681811046921591384344074304328630222477184464693259100790679878604524396639416078406367098561354950505208316546361932361904360777267096833265694713714686269978424544970129363179261596678026126790694102789270240614100677552508111614900527927987206549495555778421290562599068169865765049867307023761870296186238329164107725380866896343013376075376145306563720295151553091736416145690608896384580400717496789380123897770004505480103004822180532251294545716679194740219169166663936880744893507430210623675747205712398536148734288354709387598788867116395389404890129812702582448283019135976450297974003240810681488304481896843021861952671288597548230669866304334975566445924991040458209546230483429891896204234910657147258929019780909857957690007448704585015854251040436964433363390193133050618409918410074265067815366577067273530387338316473121721287057705030114155808975496338555232640897853739564095116788979577683683084453776400146875928575482152065209536662554228759430370209726565114706098869770052850056681656955285412014791877925911417640098388389260966751711659893094336165970368267408025905928133123736285055641633868590536111427166644132865048849887594015817837803493977598696385250215380308592639513453829711072142296346) = 1233875384664064 := by decide +kernel
def c8 : K 1233875384664064 [2168973,1084487,542244,2168980,34703696,34703697,69407396,69407397,34703699,8675925,4337963,1084491,271123,135562] (unpack19 752 3842238731588752715733405535379558499682011047585456562165205380169884263963633970912984820448041541516837629209616124340957813882207490748839028265387647357723122059692940035443573146334279852777306082114721429700436042475112544787741927746575690183254135083726620906513385034898108230745913212300798666780704957664892308445371041480835202899627190605378070173796728986067696526523079024350064284540133975769417082497228818171403658843511703704528883580437502174077558762529905685274287100892978685586752066731574493589528077969347077735998831603602132113371421011511877904779864856733299123322569348105374373367918738670796802790244028315386499171395414429447763414649220733613710207971102376539183096094148684783553356871656644562942317308396840697527775105039644840178283604777018361013743831156364588326470834603557993990772484754343057844523128757439307577692686314439366720927789314195085552204388616692478018738682217607440636664168442805239641984927028849192925190064161972713481897459898206020168336683361859151259431810886815851688740774698692635523790178992738430067172073026496014432690325876706129300374549287921225532242079042335923139069355373900743336407529342180808257339584594282087664034603608721621220385781428706549640589564537523457556193426288360592641908197074803036785626270197960411863483673033057180019066541457081792982255761811816384006079367897305370122208348612491213143152417597901417644348621089935149442600113417424701655068899655351443781004524658541862676240760334426665256756325625681569368910122685771991828981776792504234678987380704721742540264703023494418243310305794855576850188145412060988751149692983913950271567130812483449611294484534781231498287386775760540809699378771530596649848688694308730021108066135893005751358308905747869062492870489401014577030115682060925627892513171589262453049490204081760507877665542919441830902092548446041358451904504295577171166048022881007354173151286159736821464578384319305432639617595457277074430043736603716970301446076067030240857733291809681675056104431173009461861509740721198381815062273124326903325326188799996949113947773416603876154026278613464192511379572284259334556696289020255696454915026249019457562068180525059843678936903724807200849306986188989668394159710549036793408197766343136752878596694353094883616030707140523401023075557327203721087748248601926332967882722952859910469112524564824226168879794887572985990676929648463812092174371891937514464212942807172198851980917813867192704856751688467204557750717706933749716085990687409436951146093808553269250777793759404768479883181830334191363837069124990252794587785121192819199313233438026879898616515964209093891972928212374740456738185768557850252431263849936389300208178048985240874710570662152658456562107958818448776849540932796832838073488079363591569591991147186316906254313514389073856747919264369264447045221102860529713130676554892572882333261049454897103558666554033963699778547944371282670442291105875530986319188859179401552003055032739443739122689080666990783250111307708977021147221979420791797752112693836475279396613820207466110755177856877117193349527964291302384784721781768432862290791558337624232444208397630619849936506499177105901687820581107575780406976831220882057974340597327848996884043124552698019546434703659941375682064729611751954211937055433272799292281340313890278680173255036537939477203010176707998114035808736954002072938426770589936775774774040299077348924675812) = 1234476680085504 := by decide +kernel
def c9 : K 1234476680085504 [1084504,1084505,542253,271127,33891,271136,542274,1084550,34705632,138822532,1110580264,1110580265,555290133,277645067,69411267,34705634,555290160,555290161,277645081,138822541,69411271,8676409,4338205,2169103,542276,1084554] (unpack19 908 114623537740691533267190505610773879994675761428576612806975119357102232923089680619656631573528738815520267185943044592408444083660429033765672547807180083100369299553649787035237440056546966729276584517587028803880624492097414787735853784363181757261773890543243128400382146207867603366414763798123512574420918035849919072376604117139829216728244128193866023983893385477346222924259432391621752582311885926939088828949102020242865072300723901724636338516412845186857374085024852179662547698914388151544331749968994267101580638751819346403885067901145666890955443672752292278565378841257859385921245586580079629000206892169991144240004156944048231365498730699440422958006520237140299736644403955889693562067466897915301739160308374825650446811310984927091756939894556527812669851863209727198266186704346395679490657768107385869744702020693934033244441683299597869955194458374536306859969909294652776892576250033209619388353799550029650626023877855778489784813011256618780368084383653827321468369233755752331027729089577889531022792811753866455947922832936209325349648015746182387774116435233857048530644444889576079898795018107733565865722540397220961208772229146266444149353964599154449164636589591950473259605553445351561725067924789394011363733862244637238169598724849377461105061263477181814333194529877678515742926551353792229793156463809364340272281030067876421714727153111193486719146690495698518187658008402818816761445082445490519917914747777776790182459314649281244156017882794367472422974767879703277829280025567230701971325401311889231628373377948122686692598012629269898389415136077866622996643312038366328573469186184152406751509321473193457068050486763560579863504511185741180285324202322281795854560515796813340487850054543332810375670344472025801942397947845311675330263269547396305487805830467409076275426764830415203824024931690097990173543865490985416072530613870243316638655760492396256147024089510595723453235212961709511833146375995926731327240298694022532368555025327203555781019956686329798404398412910776284951645319503534817346192345527900376287990784679160836803196577772318258724782913356894598384322440809738812264895076557294118455477223722508536759154983426276325525373249086041611516572963976285283321653095641450327702437190288064229277414268325946162334971167859207742513199194135178249231368621466758008470454063761551499663130217875035351179802757635967398623660137105280651001567653455472190975760398903448460334782061897404187867556562292396355122586269279312440757401693424633780884032759709959403377907831947400459204689207927836009866705828702271430753083977578921358641842173813728889673915933719748175653930598006684570450995189648346668133273935233382009977718174609598935848326684610344376701610317481664046076112513995903699744801568454825103167511181867192216792148523374789548734263391239551722282811767203830592589955247349146895211512836722663008089654241349381172755538217776241433592701063562032303959892050639512407909827551769963466956314491636735063295097241906708744212455007062812773532522432469595193495801308842141698925907135740903688631459085693428743888368671971014806525447773633426609285116314090790830205634434660261683870988243282415755323101916315483671017424477016543350915249637453727509300733852136022322462678966458581350686338979333565451674160445139721507922083031796703869916432384468493937652425675359732978814238715635027126500174357347193271322126805311255398734922655962129534979561902722676921145914081632771658795580119367401070498709702903976531630697526738777637761140029323972810031512828951649713019378301108554797806251243023267660323858288416614491159525535528048474750543162750342385686707926935272011343625473388094356862512153731740835788568729125890576428642806274384900321292553776636103528408573566286511274525966171223403752063675913650364888872059278140384679482950909311121316878966442469544049081627107275495150011905190117806113516531543114566510050093009586223043595819306849548587098855505505729209828756896375970011820382957014027084833) = 1236229026742272 := by decide +kernel
def c10 : K 1236229026742272 [17352880,138823048,555292196,555292197,277646099,1110584400,1110584401,555292201,1110584404,1110584405,555292203,138823051,34705763,17352882] (unpack19 554 86946656364844173096222046924113276822211689935294864564418645540486141384819464447321347588070962896844923251934262383807990174796101529142452925598154909994410545162857581087993651266755689497984776078360285494140535160685866758233546171803324729864238907352580719253194971237192882941742485294290878692257154221200208899405376333598827339951026172526773073032724931718064993238167198142385121176196775114566677987714547681213789497321312818028240829723515477030263919687787748443226621032969747706100898654185706579648004478384320295565439584055141466796697293589655317561141591730767124108396941981526546428515574102233409313738630746551774694869492737297700880459959004467202192466304846371142191935551937875265669563974820686168475610747899055289237256708416263271013147497661050355195788667969098315242211816302645883857644496299558965016807981935233710758558194936514795837045554631548017429038730056883980225943338959637339278532443176185667361212140655348036995170718674211818263603242889486972198134027300295947609378412599666704728682102313660167820902328088849223581751632485691416985463257854861991453588385927139667764475933574554716334345553346775340345054880549823602306450494545270734545863193328310255050497618660408257990281281613327871298936114406560971939653373209852625617336070999044726272744429206661604113221961504512544970893320752472868131561039143731029475895232339503789257426366488268997868654807879756464093867287529428407680405315964940021312073095738140953220606055642452781945163281580766850028123092789688574982087059271643471705538593272122753416313566304472980988675846161548352105495501475475544626427181435339724786817085586013854992496378232632494396150747285056393072655984146331032588725081748034191119620181394370700134587199876552330022970251768013648454214222084608542288810523875834644081826112504660226958203891089591964327913988409733483209280157611008241304631978642929098875597490781980328532286789532411598437320310291618809516087026361136910890606805467510967510594025973558426806598902687423461397341968144394158963633020965516750284471397394963214489974242955372445125412734535146191889525121209821402229602070068988854315601013654547098284247077519879135775967303368151444486224624211811820044667643964122178394713740722318573830650671427850382597623395408149785812971904333587236278862781794127884401267371496409855906687337034590049287303059102426291421756759480340981431680750088723382322805349257555289915840738012642754389806810800387965402851506053717366221646813959635527965644506212231817657001754609557573174999276907392002976375913255932178301249750035028827371100199778140201047658563861640687736437426319948735701153736391872411216384268186299924897326176709929546507120219274587750866206834401912275433628035183653302238679543685504815775593409332258393701313284877028122206781) = 1236235469193216 := by decide +kernel
def c11 : K 1236235469193216 [277646128,277646129,138823065,69411533,34705767,34705768,34705769,17352885,8676443,2169111,271139,135570,1084568,4338276,34706216,34706217,17353109,8676555,2169139,542285,271143,33893] (unpack19 625 864561172637968380285127688123001419311006868740406983534027592354276321363973971324841295551909209694474458373094394935366930871535725771628880685008112552189441729180391960749409716257655470759523950926100742286256135158024942002946501848033145667116313947905890592720177245341376358223790730994159470502546666777019652607888814887247827285690123815063120125396313930358618744365195116519260198287370841191511891586548608499635577546400606592694015033664252416914434072272834450894252072777392950571174608045670742209773855020977971399140257886349849259431936237603586872958083318508424015121278274497962129047016464904564271255877416527803779486595721008028916313368438459396667761174387658615599838246901541343126673629678987198635243807764410717082556663665531151006203064919451538938689951695623276621021730454728981228014936984642784406606284488400299005276670726292052574720916058160161696342973031597108632850402867855959914126958719982574774348884553461192342292223773922395764487124130556666420662868357364436024284087154909346994960159626288124977546233913250542186599353961202809278596867560676691892534678768409874793166366067119121978766802060113966410874103227854164220860329829795737478770337044379044362371188368192024315842774780363895843996285966628327656096129475255875267271537963266629668089045479568079511357785614448984672890474147632267265335143802443288367570574259212528761865650994643930848190812463386499008327760104594692144686078015258245527453146807411289532022992871197057180238084124998712009758821337515372846666804883276611302137855804347931558096228636442687109920356608388146877694473491902593393239664261185525677824272080584318608725531528572851369389144453008170261737152258625731715883810999258383859739502510623468618688738229782373430083444668607001692414994724212100936810932677241808472818264045182991629491208456258936330334610313856939966233734133535923769789047380716079911221647435234226892005104519825575094316217220517726654557650210312201257212933361787168294674271006094553151091346804710599098719423219796071089419974017474376105026798831816373096296494961882151703033724743790315739056945218790089200419614190125738579752896821488996025163296228040396953847210429245343597207591368270750978494000534021187294290598380789188124650895533424041756678387945128368692627972458996792660395300111243511365843940271515678714226199997773236423284806249053690591438000256588571979374633828073607971545191356526386441928497605607096353685197473806913261533762927423821660069145810900686768877010706454049516125834734097947800869517964972686442307500930948635457487125270084794651901039973976122438169866587538965806254067752260950253649718327698510512082414550448619609621521041290826426528837792242007050539451261700292483847431321373747356390306205307335333819119975816106386171426292417923823451572600752251992891136951364) = 1238050092875776 := by decide +kernel
def c12 : K 1238050092875776 [16947,8474,135600,135601,67801,33901,16951,2119,265,133,67,17,9,5,3] (unpack19 830 27578661494784128514619131678406283402214142546638750277241824584761361504788432539848034777681728302122324879744101777667926848513198324487557342730590251722777848599463582323020628342615357176898752147139795438428546362593994307725767518727399497314169423474340882264082424578231559752649590535973969845059070580920578940402268450085571515152077432057231178600032102275696928792648797818410410561333007014413651997856562866358793395989082980297786666084992847761983402327439307434826797499865832941207083886034941254853576702056321971588581836140881426394455867895855672069014939315881227751402585567647849421038033170958692516834288717680727440382428115771033536973013612041498372108126238601260792484827056347572529761038578316770255450891168316132462291746934173664848294483517857873393437308617184063355366894004428245262862855559741160104056817330387634841029974322364858288120731611369582175997313982434878908239888632699872434516736575590510969925659920368876082685928023092482513277824667579618199874146086010341974736400695825777891788961257013306445734901036540220172147533355687682359019672980834158842875345084877242300868441035042698594517747444391581841229699183781990283408241834363152591473679697211666002017967859443817732045643634000674149963985528500022018245831650547879791064373271426024723119470682482165473361634621904904758178029022969860687573018711088829862347022641297798071054812238805272668111454550396586526198725953049432382687161210154730168938430607178633483631961984197537065381907578329880460566392928029218581195648137499084261960687381051963201956505295690822876922358033931343582186107619736522059838263335422653975025591862410243199640036828688022935572671705802493995148909549960801716716766896408368199088246852637380597532813034336943759263561596137258447292297510839147505957127812638454346054604827565436972960271291839554877267657522779218981683810716699191277409832988354958629755994923086017099326159226931174554184477531338229989906767283068242023998541999802694501476776654499801409684927306782085887891344825258559010532706744790605039735595396554668057651340399032953709528017092766932100571222188696463650391596750323948711449819755846772647598987949259788538642263662989970889928057727506884248799951475547794008861745534421822381613549584655588300382679967297395469143250865191571169299566820864039576117587221591680560254420063517759872313045214431216040917141221040118771235864985978415609327935604095180112536159953516538013144831629383446592790720264907050335100241142442987062550780198212919686988185884929854026730617896596850603042934224450247627717420749885111807138214315532644756032215709741483477883295135992510201554559685516793518710535400989002101957679057346233048656804496368963102378371019997839629225246966808843629360549335585992510268206748186493877275071444902818828688876649237000888651552681204201488626434173841123956085366529338013071513931572970656517880667347119630372391028192241883775151639885942473694472307818290803504806132288635254935037506303196576042984871323021184392886875992669710389918417565173497896442103669234118904757296194407293267545509108926378143187458090427786047671124842585806098652065862032030917782954711841241871222762823585259932850970675868828452368625023273691744638221459816688453631688200157566248135280356302503231665908661282681770585849838330568470030193948455680080044512588661891900318960901953154832998269184943116173209471863848321414693112512559939571511550038354948860578939294023128554493075953249056321950747733537) = 36028797018963968 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 21952 [] c :=
  Cov.closed (cv w c0 (cv w c1 (cv w c2 (cv w c3 (cv w c4 (cv w c5 (cv w c6 (cv w c7 (cv w c8 (cv w c9 (cv w c10 (cv w c11 (ce w c12)))))))))))))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((21952 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44444333333

namespace G633333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,3,3,6]
def K := ckG cls 1728 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 232 220715239848095568129021170139953458070015864364606424204673994120898352754392812342214009514822604700609822963987344201465551481191579872516994892307546603511939306947441885688349509012236581013028085992971795425724290142634377383352102749000724293868472495589123950657095025289447422086983961249071834047010137281048088605931578182892786248391848045601271281385798621106916283187878533710310025532697452090466149384049315278262208238631192525659164204131262766410350637530524682788944604908328769047312993910454688576546278521373081522798207629550375654974639120149342025764321862704583277667444878228703929047614338367214832902872025233313635034042180950972585793775130038296811224714868121638863952477969164479850789589435878392400939183692522745993374939580496439923263638916174781912244637410265203458677054145954680) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1728 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1728 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G633333333

namespace G5443333333
def cls : Cls := mkCls 10 [3,3,3,3,3,3,3,4,4,5]
def K := ckG cls 6552 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [128,258,518,16608,66436,132874,1063000,1063001,531501,265751,33219,8305,4153,2077,1039,260,522,16736,33474,66950,66951,66952,133906] (unpack19 1577 4798817141638839655195053558616222475529905379270049532253896645635634477186003210265638765751780590755308722064687365433805423456119276828992929803713683564458364816580544886478021624264320065422881045708363684173977830118674207759256299974829649098221090220463839682793508410504753095975452422476808129652417377204601296590201553993576676393095534414100262617523716334098649921330626302485627100144372729303967081089334000611727207544717321297066333853582097244542884564967014054060609697795978393849050662477504275882679862754303404577016047717091840149798908916997328845385142546120451056982188512737187953857430456075990409737865815827731660456282384632004777917106340177179219184902608288809917183001210262520509180218209381414620375141664085562997842397828253193950219180189232584860186074910726195161836217239189810129954953247490788868993437335088245495742807617577783522417601044291657095412523936996212062889859039614842767216186207124052861266084906685292005514000213963295008862750567430764341914570736083836786853044062020802657664640087500614609612920406068115255763293937211240923060057164563294686352146871949292841788341463839095367100573169592968753398137165412724576559823893500170475479123049393993774607904736842099072341367023280528433260110407653478074406564748085705011059058101288339854129486781871899173974517193674773774862718532238351814095916932532119732246705627815623736961928258491157880985265038013374348979724236142112795064260437612042801083034388463580063766026477824113870041831499349997267862682090653193438206667272975875401264600312691821089268978973172532716011118805487276600930940501431167706497226282303855907939591444981464099487706627282302952649933513588771672268153500029576716081844509457097566559849061348458254530404038192548799174638074626417310720319155158632459908684925674495237778193665484752307691002554240577182396436325465968515514181169638886368613051928470633385160964109821455183756468476375516923581706567962687261760352624301332624052194700749166014705442872323166436028152283928073519761789065019796964303136374724930217863936226686964592756550109714184537278022702214558258904611445120022879427998081200097637569982094243509123564112292865119682949497309714384880170489357698957554713902887448911002951835025370481894077390083105559560441102028685838376332903896464278633051128253467243441177317281338785530611564843921152424059599766274339372047077156912244045910213810378895713841126324408790819347882546417205689071380675366511325574543914806960390552962632454141836628036310326691318240665196181394552178472208842285562831437659503484991493073677410846276373240036003461659927401725990702081759915884449811990352880549974099733931233988478949436728684471321644465236886636742928478084748208892881926254598678148927924348451861146152386295444848512868860669442740132930949492313538131723073333131004723230071060824479984331137991001610918183611012218675784778446554441452137911809631154418075837118064296984604121230838733284718588247631329431968121546885892973764426825255211135954840121520805579733662012508009041856212428427069116684004854994928674250411526608320173911782256461294961135784358021052172238133293666007902028490422789862218186303831012542268705147215041743954923097795696450985149567070213199311834239252132547352019122276952235466754824166795586088818005219866692761751093462141738837091330605589781052863240627202615060339083778671520960261048076766994266024223446708458780711188430370081721956221608051975680056200268261425054376871704059064624183655351285547414909377058230402329830081425705623882771472106934496866346580269650231481977420449016093301226037276373726133366794210231183736042770082992452479715891221654996486331772270774858621591527071862300862287403774684133989336341215174681758496199001360464950834145566039899488110197431971902005015772107713000384726134151142794168341951522822255798620965264967820469860620624662042249246549241149589074717140473837669092553736805982320576383977258240781321473937462925582446932835090048325110475629463440467931952719432730598603995278613786885470506414292399745505717723074598044949117366414418387970989005144170391644445137786969911584638640971896478675965136403171640516276058590171967943986063593816468907922088111417046285580293590018915276768756428054614390701680337063405646955897611587916891098102966828404290011358216932191445441242067326713689228598093726435138654724964734626173484761064186316594157033130729361313255626821368592653401488383322025854399111856779947779016833531545920181193479462105753058071698538076158854120806418374812725968838248064585310278003487504940742040808796398825082749422479721193728497173652269216989806587975480297962412816331043560042675136459944966188509156564431743393782962164557647289690443369134333704444714640651529946369868125312904767672774030115833335648521088174029409670637572399842543133545092761391691002048800276948990242260875270406934405774733017305374558279092464168545600611531451158870030356384281757595296625371343124826509952109122011329347078771817233464586980345891437833223248688181897774116365101837469226294444173480352443837570034107010427983484886582543347984492275140977088990584310502815060195830059331565598121977905204342781643428308529243610071062700259493013606697034003364863718537422980647456401024317757129153810774865234274778497273042774950014163433365052602402976953004726410755045884405978759019612329073594506215696103138146436622791016195478243564836845358384648412779739358505484549038314573198612146713691903742215506429222655469238380878623615218105816695000792328530057720660716654162832661383639237474541481794532637692266373382437751204023497242842780434503420313123559991320363712409547838241322596853229027820129140997744583942354649003761801362511950219844511500547184763601980789701864160123943718792044950796724175594899029372339437996395923527923087856130804105165855902388440627476915086632157965223592244607066491134808052208118463450167624383521406296532743573639650838737324303125397628650206) = 761014517760 := by decide +kernel
def c1 : K 761014517760 [535628,535629,267815,66954,267820,267821,133911,16739,4185,2093,1047,262] (unpack19 992 167199340276655632988835606099499573359036655612453119548886012514193412447718032270466404461881875161089250576567461478366658724298000439932427091879024446644471679579077702108606592652450847651380331016260690510871040238501484910862293190308969647637171333880428509932581661763988998584891875154413732089982813423364890364165131821136730766556339530880906656714292004578066355091083330602184831674719670133138820226637871243728265632523327470475691972081560930773816551344112652568393400622408372856978211975042534472871955725843781292954154298110659390471885072866882375685870991124693303710930416241671789450190369198807455291458553946809275416846843915376336726267057634049411981736416211973768819695359606403467632656310978245424377379557429039906406892519943909009715295488685096214506215628947106682596205195884566662943925551856012971172415336598420233409114903001169416953221133450194631060293054051223611844358329957262116741521662137290429592775674459782765669548990433485021049566318853878294711433928600424510588822258988707078021246169569489540672939704382096367003026913802928523876511901882210225187212377346051012542717146960521999075059458724198586589411722736147902156007827457550212090068760188598669437479498852483852919605678448932518177643082862888252946858572664393773540503478401796102479647649802490664234766159054512988605754970503532265792153121485372760891911159985368334564919446765373375317552170247484405464266570913715574146546124689709173445787280874345658279524391644292593856321213559213168959226853395366826343568996874973148706657623984222522868957255493738484366087401088338573733453755550223926471485827968359951499709310403977829400956202373906227867193423416168470805952388197952740253162447679799329948696824328819840926261710898139371057123176052742020015372709438689810637103529353903267560940353894999559658863518141607950440850928662452993189650412130685268498231976362720362381782695728487589625648279828031831856916152004467519028328084985460583294078825709845037671061249638229755288295098748093534914601361124568754709482681224340304096701855684541274573275272519094425768713021244578667211132203361363607561171465709595774310420721766783151169106688516963971319653486922938090251205484325559968023886186208153847479369956752484259648468870990431303544751715485649367706161109435879589184248620570999837797310082359703620818041963173997310939839796066287573079619033848133157809928984185219736781051011982679287944962227684994894916579083124077064404133343788367937241184681226189579301618855576829162086272043414108925874630724035287725743460525976724682698248117462754363889897484683936086876157932175208835520171563699789551700534094005134024196040914884018536922353540885716632471177252751274746787591449079706253843001763640803258407558429129878909892311669666761717700371700163530844958791274387217653322811820361676393792184518371686263698917033072860304473385353588526868744476291003309661995374538886066690358391268053414117877827959960678264220227035636138406492254554378245956454196096399440912364401187242497109717007623620561520499380052070021597167504248461568135129076154181686941148623139692670425894434914942305639055071717401034208854975097767071913887909412653566022150410283760065402116503232477716389106058998152707832902322706661203001629551812435688879301138961787702245319688484114413050519189593393131119539540515480909964092019662383640664129825599249901726015798175418964022219021488564042115376412310545862732426856467410095940448729826911136096292302744700905375305156907499875650167921241892953089132941648761137172221438803183826362547324647550164790270375513667072255860562436192391239991501819322231743478503369112449012806189411279979263924581768601579890075832183441933424626321080632631438017086047648191428582972458063230131402717090701938497656390655063325341973473288884554733228079555880610469673251851289395780155573707404639248525632838080147423948425502333470860321517935534803896182204460412948563294803492068011881184999083668097700376957856524199483549645941624771165887283428463088612452067127711193492486832886889441701228147448043097914867293936736421257819043617483854414111213497899720444372217921450320413771175636815064211528574749825102104205448170515326475340886960933052961) = 962072674304 := by decide +kernel
def c2 : K 962072674304 [4208,4209,2105,1053,527,66,268,269,135,17,9,5,3] (unpack19 1190 3746615736492610489963175551078302203559826754005380049592996953722554123883650916640878637393160993805499049511364077344050245239012623892528140027950615040259036851665398072515988347958179622678859329315222672945305928444595365421253198952191837108289405870504352528372907199092724605543509231387200398078979068710627940009593444971649829351497006014075132888490493708165643594194052554475282357212369818796438740688493639572101909756501133468061876797189445596480818541269921494211893253597260893043171943841096612497353528327680885735745497968149888665764901459390253527842176815841777824507791188776631349355190902138045062637079465882330401781348275494602581230374582261959359734903406780280276608354143127183842534919530373099183500533018444942028698689546428266543647925876888634666527125013853889775299356567707912596852831714880538216053161390115366886030636555306969084976632945477222624690005838702984391179860981798369930399305436489986087428381691000985515075734469459932078568390604710010845712570773322410716980807174913642498155376915983175539277370659253761113516912307293887876436173385398096369895443463135363491660298042954303591749024289323992808518946997921331835277326560662730892210406039945315844107140237225261776903083039136495421909578693047642580716296450697389276113401306689519247652046319989514338998390546994653390827272983844696746418475146991355134376677834913642061795170242412559180269585231180184446647315183491002152806132611987440112254369106635064506531900571245907113039828060752098294526508530240687978324062879427206434943219090853313262527181445393798041389411519993936846378798290763766376160637106852261591647745378259218292700067980734389122934492738779652349501647548614408650733154942479972232812872438756313948166160752650057067199400409119833828483614580677732756646748479803290326108797175452222245761358100919759605745877648817620457020013995339235434550152337514076082241022645036511449249911996269436258575721905971688262845180405452637635375396298423334084124599940813772634332878008021316599683035393752912641681419727728466717960931281778503631458684338247044479770088389237792954098764705098949269377354669614302794697569362019443084796029009970678021326382901550058249958794073244871698538629078844967664400219679007096397248007142735289182746980311938183736047412336979660694046163246291457243775359410880522542141995624975822183021192349490057465223844142582684815576300999675128436092605054588621535995986389404945060608500043572960680915714521706760321532996669187044037422698795157082989290401564754176506215489281448207816254054722389935447686122969398124609328843261935668340226345670035288518538734675045806788249442521082872833017608447124583947170659630161078022614397480876195977667501387658146003539064086030812456723496243483545440268754334403971707643868705971097288120293052364829541166071217098074740164846922104271208230728636022216196460062040166979730704027465712014601915650865798406820695613959511587705073676634254904170626408328972012020688638347499060190162046637720659296822407449972688267074955574410425775026080559114442023005938489257540616248903525781849923915114596099455039538094147537758023544559548215061026186682549476400488386520289955024722837219512854390338488436827694453981048921947296676457720261903928381250073209411179260474627688070782327104656578356860023128615088640527794984164866541435046514890515973729082581720286125786616477169703120518714134853524507564814418804568502276790751795582452842511914062799617954796809668646649197449586036281390584787527906411916337678656579961386031430718926833857226026613921732872054879360063585667524193088468643507577269513632117543329293302328393826113439905811881623265909010043861081929352610194082467441000408363984999892349134156340337599133985826972512832969587923042413204883240983768891193422189196068263502792132365361136236345438036258235726793021201751734645803228550327423972072427114512440071127115327555798264220731070174175803658395919303716917695402510279234403961428429470374523995792324806187251825330586075071594284859333036177614785869128944273306354571335365731636096177032342227138300360745844110829733472143613743751237947577267945973972533375444895730042614849645931819746169401375624812813185668534730431851951260280415266510252176558167080172429307402322790139390033190217470320835840736523602966816063732061154999027896234464585041066598749953001336586387298895897827606706906821363095596027964899089576859680546456132607807664487174251681) = 35184372088832 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 6552 [] c :=
  Cov.closed (cv w c0 (cv w c1 (ce w c2)))
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((6552 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G5443333333

namespace G53333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,3,5]
def K := ckG cls 640 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 102 5589063475930082461730153810249571215980518715353931703661881399565395586185572367359562461966989094228167121946914889256113332730720313985046805499590577921551298711850194738975001072451160462671139763433707289855268633643129106796682638767738445636294748996724689389336231296945692370385318035789797981359480955066821898201595788906305078919086531674964) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 640 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((640 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G53333333

namespace G4333333
def cls : Cls := mkCls 7 [3,3,3,3,3,3,4]
def K := ckG cls 231 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 44 74769052604644508865537457862685494090061389199987322956177841210706498691030728783415257581361677078956141146806286901396459621807658188246068987189613036440) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 231 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((231 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G4333333

namespace G44333333
def cls : Cls := mkCls 8 [3,3,3,3,3,3,4,4]
def K := ckG cls 720 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 155 252537492354125159187677621140814331293452760183666527801052013076575963329474758866160579157711632851141552283174297008669961285063768733018818588234770354430609371383213552325816222146808539269528493387468788737007085026811331611729284376745697117632631551395577314852072089380506645768871706243660328317822501488605691951033942015684492893055040328003995161653285237888635411804791565824862744666892805326351727062755790710052074525088977075102849826476257416153667923539437746017026494432791543082774613742265365246377610578666546370635462454708579182998964295298091058100) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 720 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((720 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44333333

namespace G444333333
def cls : Cls := mkCls 9 [3,3,3,3,3,3,4,4,4]
def K := ckG cls 2223 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [32,33,17,9,5,3] (unpack19 544 4055219532453567788543117269432539140889971587363592159030685173579423752588381447184619089295991186985406783831719251414698575678141552460333663284708386955978138393010788950864323164627167263690857581047197307777237382911174924714182131697005172809331341827267603345878363089596623426881099956594649655720353992644457011475205384392448071943564826114836535135634089693703956447317847371593053606593749974846436439433962710755310554166476962029324146723226299126635585859157580514499687483623662291140096907874258620758614429211055805504812520908404589946137894610997133938514165118445734446007235619321468672255819295892495818522863036674940639254813392210567453693952665255114052058075265030287417732929054443622331522031367885891722525240919395683167347179122425946040251122175580638802562268147555942390592911404998054426337423666195444229767575534174532200716471309862824947728165321058764624152199157827011802165290977926433999248928854327490663282987927746461173889358698907662325460069190720025314141381191088644543091510744756193697906234044303744321182450732385624282536197439280500274578642691143329435339278615957157038716280088132214618610355739754449603434035822731791667671470998211714093677550074088803774173178074373713096993221387024589649180963773493803208915903687748901397919758906451991070128813346033605417365340887756879882715984476063929788847408458255658789151117231520746378581135329151597399934628609104558230123221838127083563789063067914689688763359259109563570198096402910060002360942283140021715095952958707872766631083852035978374128795000556705037851116458567449040071077838954466244784304697059300554358998596381262842729959175984642645594293235064736121210010324188410595904557938944021356896342589324300224677259606827600437014758281065295204045661373161022535525763310434563862827423557771046536516285911756662467725788979349889817389733482721541386361950364710810269718536118491609255666511011642156228223774055884132346170536182308655990129670072548257649861729761734650207854478344044647390965207321802599731914364573528097712) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2223 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2223 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444333333

namespace G544433333
def cls : Cls := mkCls 9 [3,3,3,3,3,4,4,4,5]
def K := ckG cls 3765 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [64,130,262,2104,2105,1053,527,33,136,274,1100,1101,551,69,35,9,5,3] (unpack19 1017 1490380476682583524957287902387330315874710286597291160530883444249131557459850733164352345402401465957316908758941753913871301555497392396293884095536548607766287119844690446052018101805282693755198980077825698609310518399254722206650583896142094625084496254502134724199976860360116268462996104473042171717922712866034583216460200515732051571243501316060904395305410236287940481064741631256241465656469044268081475733022544514518439808967429624151343868222939208447748209344389050603514415009190919506175479805007799101940026729645360722811430863737865385493968562711788852800429901422256742012227756835430649498612476241006399023755476499217037993372286652952242063648734876656250635167437183957670778367887881974057875330844005192727680644107946642855724027330756728733829043732294799611885535168352996271786652498125590830165579677989272363359514178606292062146594199346253267285635585311568393428178348788221812313125588808428963563463856562533717410113236102864105129244967935067915977796710652802615396721652319788265839626125290788385685419190416989146353978868023879090256667383988131346842517863530101370474813455843372865266435095623737925872357044254508411455988577306266840678620378975661656855888116245064677361359389546529657253171248070186205787844838410427143775128938996519337945391061545619556412016188910632667467114911449623384876369394417251995396948851384796821836628959905547732793554979603745744372036898146183333651030594448760017916874558994920268619313656468418097727528850408137764967157610854576614385579536814719443191258046359207292767523767514962018211646624838423340424503610693829372803378351871615100366662648204136217382237844171048278041532169134370243233873116748475072013942534830462218312057242890636181230883572411950720947102570157471984679152782745200933259996798215885481004679220446107808496204960829704017742444939465832691031430404235288950818381507307023156298563118208051083042059866050032480540841734044778857681238337281165904338780467434255570015793276394117599239527812917336531145207454225053580783271403774907415322747310950658411326266426431085426979381314137297682540427241703982745567706564667384267894657370879109173046641769955373310217009315285539571500959166656681837923018999247667882508563792190396857322488711760480802302716240950038785609331611503489407550626227804503168669213856723515014217426344652864100637532022854578798210567503933627842188350851079789789194999080957134938986926372653512669022966985627436830654686124152656920193479471351594916734712483763164571116669031499077311277802642868004356584118006349396412282594363051415801429750838404180059129821984103013857107833744974259539909122192185515927489652687188885803292159436375339575683210838517145164512450949492958132214499903791165384847602334349161021666986745365264563871943510492359444139138636460916687643041324811372593384429818339781479316558426768527814969457119575380916952950280785619602314307887635457808417697206460956197379675020229355771957857955722057795311726518470108151530002980137316318234368140595955276543764294879611663808924825614174852262338667588312319824347737538920856912108496601796891661933389276045554041710149280132559230810776578179467768452700714305615814659558179395496644984010612166729587497702389699165482158361047974115154154848381186554798228517926294310905752629223341867049520637890050677079504605054222468663086566969927136693094651906067474292101538526994789169868858946457293509130228251745279875125517837161825993629858987465749097400054247364637200770976018369888636187870323122072596653898051136949765878503207988366240063885289202070547725133748793981392561765121302506566024905935184571873962363649054817859129109638570242251678628542311489210546925729954106400465801170539638090651714151968627535444316456257220889432977640030598935966141409426511381601838983118258842841090957079829966485660833928260240076165431663564473070188767325249062759077469814679205314746860700368) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 3765 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((3765 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G544433333

namespace G54433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,5]
def K := ckG cls 1215 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 243 194985036838778423163195919747529598465220498241071097910597723985024287738124134599154450862080355376071791084993698941400889554415364205694232404588634741193452061409560820604894066639512655498526500461669521454481585483795022199886078851196636564492498037631474233842037404173021414509286009449072582667732715286041170890568729529887343868234957124446960793638606600856248109165249106055261604327704841850277502378229297989442134331529539155758359241356989981788812001738335057666499222991673259179179457096818877850400949089794755606972422370243003640889068586396504265635675260069600358730262618174111399350817768264048977989104371657737984273642646888784639136939453160398579599203694851765115997341813355048718326456413903059275815999295302549494136012020125334718677052898619889212185350248255966266839215660595886925551798153742532265165285849125073053567969796612179594317247599871102) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1215 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1215 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54433333

namespace G74433333
def cls : Cls := mkCls 8 [3,3,3,3,3,4,4,7]
def K := ckG cls 1568 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 70 41865898198133815324248777746117702878969283725755860325139790632281415240178332276326088094643804743873459037460849619786201395187968209059957376057411935935931077241630161793199936898010077818613781531814786531513920835404765210256403390535257898165125776446) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1568 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1568 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G74433333

namespace G44443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,4,4]
def K := ckG cls 1280 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 139 166855466181052106477288282081914334799117495806647785434577061806804672811371278072610180416764251574491290346420432978979049220850327219086973371490942225433238532162830909210476460263715383921905639487171802323054565839982576334005834710306638681657364176908189532405659907755858476417295173983100221375386936819919747059034163464964954456802410062399573126861667694085297721416029489746486347849595579232005077308493346034565507100830385114829411173210919496187344372013593887260969540607366032410659381333000589963297598) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 1280 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((1280 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G44443333

namespace G444443333
def cls : Cls := mkCls 9 [3,3,3,3,4,4,4,4,4]
def K := ckG cls 4032 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [8,9,5,3] (unpack19 503 1195021971782533054629902000978139384354634541728860070511109714415510792130790184092338880451939073686523539949898914041850120293389122418830753107176778553837562860175986576978688907287406129144771426342593590182748930146112278699504480567254532625794052968847615975469839307122248726891722203107799333961716079637857129998052354273853880946460116898168221648309879117841633586830002414874684284048821811230778562210785944783979111640806113135631329516116073041308781132119524410825237673629911479780097574880203019321104715351547859720830511828603649233049065401923672900344155486461522996273791309991738779251837247453904019145291193286005344266134125032345508345120999055885678979746943427984472690075603357088104087944527170160630652527603304554549407271759442299578569671721034242692081866419915918676863895436659011207133872851348749251595389254650261071268392704304194380493459254935065798808344346278308545048145614554691381330589891952188534912429056689029347560430353183016288261443182737405531307143047724631420935763116636646565985061007702772318046349347223270223054832759486334186507898336458566297029716434153609446017217487673546015370466901814553424377497672216226261447921529624813287033580488744035695341085054585176029303472760806112146448725181426108289309005661767750419158302833236417805360256821786932035830981310773981367667668718426847490945559945361147275681508953038606425420965686973410419869867618925991101208631924201887757750349359954177716029728424395209641969109965346895184136902582685423367514906513272095018172010045252409939267102371966348088081147161678691292071204190572353216675685920822114375240632396177274369928355484929365858992313626749762513449270526260610767919680938449165987197488728532221434353665228012712491965946857312748441559260840878049873086783202089699580202608518848989545748236149544539770153655755655420350812306337365637281301034974222597407343531027808427855354568217110348754331437772094714472606797854274705294354) = 68719476736 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 4032 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((4032 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G444443333

namespace G55443333
def cls : Cls := mkCls 8 [3,3,3,3,4,4,5,5]
def K := ckG cls 2025 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 244 577091106228885466774784469031349529011637039234805212967277314146195959986864350320748630333217000890070498087865561917106091288644381698177198881364650109333462375152565522574817181959055466614204546076916050366301476425813465836501474264844580915001137380607576951678926701139654048732681065699033252829033175097685219203967670102441837586037505420992986145376791701168423976842226687549749931446900117512259330369299215111271320400166400755778402031851740937722523394359307623979351210568787749117124810320937443134032836554235617058919116052086409982324547950364287726959397331054984341013110063341167929145915739351701372145864570123047078101241949313936907048867035360013638770403694849486145483144156996564092055119529706087180959179758098928069240530635308342701908939443724260244748692703262011996420281246874367472040460954488076622196171134847931425735342352630745181693653792868857600040065995098586646376201758157176627605342258226) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2025 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2025 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G55443333

namespace G6443333
def cls : Cls := mkCls 7 [3,3,3,3,4,4,6]
def K := ckG cls 585 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 23 4222908823504248096039277146861527030805243285447877378326507201632101952238501876597912) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 585 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((585 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6443333

namespace G54444333
def cls : Cls := mkCls 8 [3,3,3,4,4,4,4,5]
def K := ckG cls 2112 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 186 4643773143948729535509075203225541254420497639710741417284487959128547137374035703383092969972336035233933142979154346191205861646117699367516469576876057469809661657557485600690484721034557209883694005380849786318502877676369613665119844930055509487492854020886325472911032460690429966363395207156428267576373937830463998139517935768208912152331534467439743076846497460736635637751543883286634424368764034769083619439225409701787232743483281814255439823599656002554422130832081593031573762078585480742689912184761955186401244548657606188094826654184727891282039524552216631013250059754158320797462127484374741456206839421450148994165241393080543611334115745318722573695255671412600424222847691687744337188242111963596030) = 268435456 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 2112 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((2112 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G54444333

namespace G6544333
def cls : Cls := mkCls 7 [3,3,3,4,4,5,6]
def K := ckG cls 960 []
def w : (wf cls && wf2 cls) = true := by decide +kernel
def c0 : K 0 [1] (unpack19 19 56705023134600355728365466546350926827713471476236101948624609560030627105) = 2097152 := by decide +kernel
set_option maxRecDepth 100000 in
theorem closed : ∀ c, c < 2 ^ cls.P → Closed cls 960 [] c :=
  Cov.closed (ce w c0)
theorem sb (V : Type) [Fintype V] [DecidableEq V] (w' : V → V → ℕ) (A : Finset V) (g : V)
    (hw : Symm w') (hs : Simple w' A) (hg : g ∈ A) (hd : degs w' A = (cls.degs : Multiset ℕ)) :
    tau w' A g ≤ ((960 : ℕ) : ℤ) :=
  class_sb (Bmax := 0) (T := 0) (wf_left w) closed excs_nil (by decide) (Nat.zero_le _) w' A g hw hs hg hd
end G6544333

theorem grp1 : SBH [(44444333333, 21952)] :=
  sbh_cons (d := [3,3,3,3,3,3,4,4,4,4,4]) (s := 21952) (n := 44444333333)
    (fun V _ _ w A g hw hs hg hd => @G44444333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_nil)
theorem grp2 : SBH [(633333333, 1728), (5443333333, 6552), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (544433333, 3765), (54433333, 1215), (74433333, 1568), (44443333, 1280), (444443333, 4032), (55443333, 2025), (6443333, 585), (54444333, 2112), (6544333, 960)] :=
  sbh_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728) (n := 633333333)
    (fun V _ _ w A g hw hs hg hd => @G633333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552) (n := 5443333333)
    (fun V _ _ w A g hw hs hg hd => @G5443333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,3,5]) (s := 640) (n := 53333333)
    (fun V _ _ w A g hw hs hg hd => @G53333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4]) (s := 231) (n := 4333333)
    (fun V _ _ w A g hw hs hg hd => @G4333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4]) (s := 720) (n := 44333333)
    (fun V _ _ w A g hw hs hg hd => @G44333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223) (n := 444333333)
    (fun V _ _ w A g hw hs hg hd => @G444333333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765) (n := 544433333)
    (fun V _ _ w A g hw hs hg hd => @G544433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215) (n := 54433333)
    (fun V _ _ w A g hw hs hg hd => @G54433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568) (n := 74433333)
    (fun V _ _ w A g hw hs hg hd => @G74433333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280) (n := 44443333)
    (fun V _ _ w A g hw hs hg hd => @G44443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032) (n := 444443333)
    (fun V _ _ w A g hw hs hg hd => @G444443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025) (n := 55443333)
    (fun V _ _ w A g hw hs hg hd => @G55443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,3,4,4,6]) (s := 585) (n := 6443333)
    (fun V _ _ w A g hw hs hg hd => @G6443333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112) (n := 54444333)
    (fun V _ _ w A g hw hs hg hd => @G54444333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_cons (d := [3,3,3,4,4,5,6]) (s := 960) (n := 6544333)
    (fun V _ _ w A g hw hs hg hd => @G6544333.sb V _ _ w A g hw hs hg hd) (by norm_num) (
  sbh_nil)))))))))))))))
theorem grp : SBH ([(44444333333, 21952)] ++ [(633333333, 1728), (5443333333, 6552), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (544433333, 3765), (54433333, 1215), (74433333, 1568), (44443333, 1280), (444443333, 4032), (55443333, 2025), (6443333, 585), (54444333, 2112), (6544333, 960)]) := SBH.append grp1 grp2
end Enum
end A340708F

-- Bounds by deletion and contraction, by ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d5e326dab61a8bd00825e02e10b638c80c49f68/proofs/oeis-a340708.R2.H4.lean#L1007-L2565 (via LTS Wiki)

namespace A340708F.DP

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: l => bif Nat.ble x a then x :: a :: l else a :: ins x l

def insAll : List Nat → List Nat → List Nat
  | [], o => o
  | a :: m, o => ins a (insAll m o)

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && beqL l m
  | _, _ => false

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumN l)

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => bif Nat.ble a (maxL l) then maxL l else a

def erase1 : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, x => bif Nat.beq a x then l else a :: erase1 l x

def diffL : List Nat → List Nat → List Nat
  | l, [] => l
  | l, a :: as => diffL (erase1 l a) as

def dd : List Nat → List Nat
  | [] => []
  | a :: l => bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l

inductive Tab where
  | leaf
  | node (a y : Nat) (c s : Tab)

def sOf (y : Nat) : Nat := Nat.mod (Nat.div (Nat.sub y 1) 2) 65536

def pOf (y : Nat) : Nat := Nat.div (Nat.sub y 1) 131072

def oOf (y : Nat) : Bool := Nat.beq (Nat.mod (Nat.sub y 1) 2) 1

def Tab.find : Tab → List Nat → Option (Nat × Nat)
  | Tab.leaf, _ => none
  | Tab.node _ _ _ _, [] => none
  | Tab.node a y _ s, [x] =>
    bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y)) else s.find [x]
  | Tab.node a _ c s, x :: x' :: xs =>
    bif Nat.beq a x then c.find (x' :: xs) else s.find (x :: x' :: xs)

def Tab.ents : Tab → List Nat → List (List Nat × Nat) → List (List Nat × Nat)
  | Tab.leaf, _, acc => acc
  | Tab.node a y c s, pre, acc =>
    bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
    else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)

def Tab.all (f : List Nat → Nat → Nat → Bool → Bool) (T : Tab) : Bool :=
  (T.ents [] []).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allFrom (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo : Nat) :
    Bool :=
  ((t.ents pre []).drop lo).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.allR (f : List Nat → Nat → Nat → Bool → Bool) (t : Tab) (pre : List Nat) (lo n : Nat) :
    Bool :=
  (((t.ents pre []).drop lo).take n).all (fun e => f e.1 (sOf e.2) (pOf e.2) (oOf e.2))

def Tab.n (z : Nat) (c s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c s

def Tab.l (z : Nat) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf Tab.leaf

def Tab.c (z : Nat) (c : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) c Tab.leaf

def Tab.s (z : Nat) (s : Tab) : Tab := Tab.node (Nat.mod z 32) (Nat.div z 32) Tab.leaf s

def pickS : Option (Nat × Nat) → Option Nat
  | some sp => some sp.1
  | none => none

def pickM : Option (Nat × Nat) → Option Nat
  | some sp =>
    bif Nat.beq sp.2 0 then none
    else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)
  | none => none

def getS (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b :: l)) then some 0
    else pickS (T.find (a :: b :: l))

def getM (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else pickM (T.find (a :: b :: l))

def mods : List Nat → List (List Nat)
  | [] => []
  | a :: as => ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m)

def isSkip : Option Nat → Nat → Bool
  | some x, a => Nat.beq x a
  | none, _ => false

def subsD : Option Nat → List Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | _, [], _ + 1 => []
  | skip, a :: l, k + 1 =>
    bif isSkip skip a then subsD skip l (k + 1)
    else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1)

def addO : Option Nat → Option Nat → Option Nat
  | some b, some r => some (Nat.add b r)
  | _, _ => none

def leO : Option Nat → Nat → Bool
  | some t, s => Nat.ble t s
  | none, _ => false

def ltO : Option Nat → Nat → Bool
  | some t, s => Nat.blt t s
  | none, _ => false

def sumPieces (T : Tab) (o : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | [m] => getS T (insAll m o)
  | m :: m' :: ms => addO (getM T (insAll m o)) (sumPieces T o (m' :: ms))

def checkS (T : Tab) : List Nat → Nat → Bool
  | [], _ => true
  | δ :: rest, s =>
    bif Nat.beq δ 0 then true
    else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
    else (subsD none rest δ).all (fun as =>
      leO (sumPieces T (diffL rest as) (mods as.reverse)) s)

def checkP (T : Tab) (d : List Nat) (p : Nat) : Bool :=
  bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
  else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
    bif Nat.blt e1 e2 then true else
    (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
      leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
        (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2)))) p)))

def chkE (T : Tab) (O : List (List Nat × Nat)) (d : List Nat) (s p : Nat) (o : Bool) : Bool :=
  (bif o then O.any (fun e => beqL e.1 d && Nat.beq e.2 s) else checkS T d s) &&
    (bif Nat.beq p 0 then true else checkP T d (Nat.pred p))

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, _, left => bif Nat.beq left 0 then [[]] else []
  | fuel + 1, lo, left =>
    bif Nat.beq left 0 then [[]]
    else (List.range' lo (left + 1 - lo)).flatMap (fun x =>
      (parts fuel x (left - x)).map (fun t => x :: t))

def coarseOK (T : Tab) (m u : Nat) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => leO (getS T d) u)

def topOK (T : Tab) (m t : Nat) (tops : List (List Nat)) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t)

def uOK (U : List Nat) : Bool :=
  Nat.ble 1 (U.getD 0 0) &&
  (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
  (List.range (U.length - 2)).all (fun m =>
    Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))

end A340708F.DP

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra h'
  have h2 : Nat.ble a b = true := Nat.ble_eq_true_of_le (by omega)
  rw [h2] at h
  cases h

theorem blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have := ble_false (a := a + 1) (b := b) h
  omega

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | a :: l => by
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Perm (x :: a :: l)
    cases Nat.ble x a with
    | true => exact List.Perm.refl _
    | false => exact ((ins_perm x l).cons a).trans (List.Perm.swap x a l)

theorem ins_coe (x : ℕ) (l : List ℕ) : (↑(ins x l) : Multiset ℕ) = x ::ₘ ↑l := by
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr (ins_perm x l)

theorem insAll_coe : ∀ (m o : List ℕ), (↑(insAll m o) : Multiset ℕ) = ↑m + ↑o
  | [], o => by
    show (↑o : Multiset ℕ) = ↑([] : List ℕ) + ↑o
    rw [Multiset.coe_nil, zero_add]
  | a :: m, o => by
    show (↑(ins a (insAll m o)) : Multiset ℕ) = ↑(a :: m) + ↑o
    rw [ins_coe, insAll_coe m o, ← Multiset.cons_coe, Multiset.cons_add]

theorem ins_pairwise (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (ins x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: l, h => by
    have h' := List.pairwise_cons.mp h
    show (bif Nat.ble x a then x :: a :: l else a :: ins x l).Pairwise (· ≤ ·)
    cases hc : Nat.ble x a with
    | true =>
      have hxa : x ≤ a := Nat.le_of_ble_eq_true hc
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro b hb
      rcases List.mem_cons.mp hb with h1 | h1
      · rw [h1]; exact hxa
      · exact le_trans hxa (h'.1 b h1)
    | false =>
      have hax := ble_false hc
      refine List.pairwise_cons.mpr ⟨?_, ins_pairwise x l h'.2⟩
      intro b hb
      rcases List.mem_cons.mp ((ins_perm x l).subset hb) with h1 | h1
      · rw [h1]; omega
      · exact h'.1 b h1

theorem insAll_pairwise : ∀ m : List ℕ, (insAll m []).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: m => ins_pairwise a _ (insAll_pairwise m)

theorem beqL_eq : ∀ (a b : List ℕ), beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have h' : false = true := h
    cases h'
  | _ :: _, [], h => by
    have h' : false = true := h
    cases h'
  | a :: l, b :: m, h => by
    have h' : (Nat.beq a b && beqL l m) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Nat.eq_of_beq_eq_true h'.1, beqL_eq l m h'.2]

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: l => by
    show a + sumN l = (a :: l).sum
    rw [sumN_eq l, List.sum_cons]

theorem le_maxL : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ maxL l
  | a :: l, x, h => by
    show x ≤ (bif Nat.ble a (maxL l) then maxL l else a)
    cases hc : Nat.ble a (maxL l) with
    | true =>
      have hle : a ≤ maxL l := Nat.le_of_ble_eq_true hc
      show x ≤ maxL l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact hle
      · exact le_maxL l x h1
    | false =>
      have hlt := ble_false hc
      show x ≤ a
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]
      · have := le_maxL l x h1
        omega

theorem maxL_mem : ∀ (l : List ℕ), l ≠ [] → maxL l ∈ l
  | [], h => absurd rfl h
  | a :: l, _ => by
    show (bif Nat.ble a (maxL l) then maxL l else a) ∈ a :: l
    cases hc : Nat.ble a (maxL l) with
    | false => exact List.mem_cons_self
    | true =>
      show maxL l ∈ a :: l
      by_cases hl : l = []
      · subst hl
        have h0 : a ≤ 0 := Nat.le_of_ble_eq_true hc
        have h1 : a = 0 := by omega
        subst h1
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (maxL_mem l hl)

theorem erase1_eq : ∀ (l : List ℕ) (x : ℕ), erase1 l x = l.erase x
  | [], _ => rfl
  | a :: l, x => by
    show (bif Nat.beq a x then l else a :: erase1 l x) = (a :: l).erase x
    rw [List.erase_cons]
    cases hc : Nat.beq a x with
    | true =>
      have := Nat.eq_of_beq_eq_true hc
      subst this
      simp
    | false =>
      have := Nat.ne_of_beq_eq_false hc
      simp [this, erase1_eq l x]

theorem erase1_coe (l : List ℕ) (x : ℕ) :
    (↑(erase1 l x) : Multiset ℕ) = (↑l : Multiset ℕ).erase x := by
  rw [erase1_eq, Multiset.coe_erase]

theorem diffL_eq : ∀ (as l : List ℕ), diffL l as = l.diff as
  | [], l => by
    show l = l.diff []
    rw [List.diff_nil]
  | a :: as, l => by
    show diffL (erase1 l a) as = l.diff (a :: as)
    rw [diffL_eq as, erase1_eq, List.diff_cons]

theorem diffL_coe (l as : List ℕ) : (↑(diffL l as) : Multiset ℕ) = ↑l - ↑as := by
  rw [diffL_eq, Multiset.coe_sub]

theorem mem_dd : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ∈ dd l
  | a :: l, x, h => by
    show x ∈ (bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l)
    cases hc : l.any (fun b => Nat.beq b a) with
    | true =>
      show x ∈ dd l
      rcases List.mem_cons.mp h with h1 | h1
      · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hc
        have := Nat.eq_of_beq_eq_true hba
        rw [h1, ← this]
        exact mem_dd l b hb
      · exact mem_dd l x h1
    | false =>
      show x ∈ a :: dd l
      rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dd l x h1)

theorem ents_acc : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)) (e : List ℕ × ℕ),
    e ∈ acc → e ∈ T.ents pre acc
  | Tab.leaf, _, _, _, h => h
  | Tab.node a y c s, pre, acc, e, h => by
    have h1 := ents_acc c (a :: pre) _ e (ents_acc s pre acc e h)
    show e ∈ (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc))
    cases Nat.beq y 0 with
    | true => exact h1
    | false => exact List.mem_cons_of_mem _ h1

theorem find_ents : ∀ (T : Tab) (q : List ℕ) (sp : ℕ × ℕ) (pre : List ℕ)
    (acc : List (List ℕ × ℕ)), T.find q = some sp →
    ∃ y, (pre.reverse ++ q, y) ∈ T.ents pre acc ∧ sp = (sOf y, pOf y)
  | Tab.leaf, _, _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [], _, _, _, h => by
    have h' : (none : Option (ℕ × ℕ)) = some _ := h
    cases h'
  | Tab.node a y c s, [x], sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then (bif Nat.beq y 0 then none else some (sOf y, pOf y))
        else s.find [x]) = some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s [x] sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      cases hy : Nat.beq y 0 with
      | true =>
        rw [hy] at h'
        have h'' : (none : Option (ℕ × ℕ)) = some sp := h'
        cases h''
      | false =>
        rw [hy] at h'
        have hsp : (sOf y, pOf y) = sp := Option.some.inj h'
        refine ⟨y, ?_, hsp.symm⟩
        rw [hE, hy]
        have hr : pre.reverse ++ [a] = (a :: pre).reverse := by simp
        rw [hr]
        exact List.mem_cons_self
  | Tab.node a y c s, x :: x' :: xs', sp, pre, acc, h => by
    have hE : (Tab.node a y c s).ents pre acc = (bif Nat.beq y 0 then
        c.ents (a :: pre) (s.ents pre acc)
        else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) := rfl
    have h' : (bif Nat.beq a x then c.find (x' :: xs') else s.find (x :: x' :: xs')) =
        some sp := h
    cases hax : Nat.beq a x with
    | false =>
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents s (x :: x' :: xs') sp pre acc h'
      refine ⟨y', ?_, he⟩
      have h1 := ents_acc c (a :: pre) _ _ hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact h1
      | false => exact List.mem_cons_of_mem _ h1
    | true =>
      have hax' := Nat.eq_of_beq_eq_true hax
      subst hax'
      rw [hax] at h'
      obtain ⟨y', hm, he⟩ := find_ents c (x' :: xs') sp (a :: pre) (s.ents pre acc) h'
      refine ⟨y', ?_, he⟩
      have hr : (a :: pre).reverse ++ x' :: xs' = pre.reverse ++ a :: x' :: xs' := by simp
      rw [hr] at hm
      rw [hE]
      cases Nat.beq y 0 with
      | true => exact hm
      | false => exact List.mem_cons_of_mem _ hm

theorem find_spec (f : List ℕ → ℕ → ℕ → Bool → Bool) (T : Tab) (q : List ℕ) (sp : ℕ × ℕ)
    (h : T.find q = some sp) (ha : T.all f = true) : ∃ o, f q sp.1 sp.2 o = true := by
  obtain ⟨y, hm, he⟩ := find_ents T q sp [] [] h
  have h1 := List.all_eq_true.mp ha _ hm
  rw [he]
  exact ⟨oOf y, by simpa using h1⟩

theorem ents_append : ∀ (T : Tab) (pre : List ℕ) (acc : List (List ℕ × ℕ)),
    T.ents pre acc = T.ents pre [] ++ acc
  | Tab.leaf, _, _ => rfl
  | Tab.node a y c s, pre, acc => by
    show (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre acc)
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre acc)) =
      (bif Nat.beq y 0 then c.ents (a :: pre) (s.ents pre [])
      else ((a :: pre).reverse, y) :: c.ents (a :: pre) (s.ents pre [])) ++ acc
    rw [ents_append c (a :: pre) (s.ents pre acc), ents_append c (a :: pre) (s.ents pre []),
      ents_append s pre acc]
    cases Nat.beq y 0 with
    | true => exact (List.append_assoc _ _ _).symm
    | false =>
      show ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ (s.ents pre [] ++ acc)) =
        ((a :: pre).reverse, y) :: (c.ents (a :: pre) [] ++ s.ents pre []) ++ acc
      rw [List.cons_append, List.append_assoc]

theorem all_step {f : List ℕ → ℕ → ℕ → Bool → Bool} {t : Tab} {pre : List ℕ} {lo n : ℕ}
    (h : t.allR f pre lo n = true) (h2 : t.allFrom f pre (lo + n) = true) :
    t.allFrom f pre lo = true := by
  unfold Tab.allFrom Tab.allR at *
  have hsplit : (t.ents pre []).drop lo =
      ((t.ents pre []).drop lo).take n ++ (t.ents pre []).drop (lo + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit, List.all_append, Bool.and_eq_true]
  exact ⟨h, h2⟩

theorem all_leaf {f : List ℕ → ℕ → ℕ → Bool → Bool} {pre : List ℕ} :
    Tab.leaf.allFrom f pre 0 = true := rfl

theorem all_n {f : List ℕ → ℕ → ℕ → Bool → Bool} {z : ℕ} {c s : Tab} {pre : List ℕ}
    (h0 : (bif Nat.beq (Nat.div z 32) 0 then true
      else f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32))) = true)
    (hc : c.allFrom f (Nat.mod z 32 :: pre) 0 = true) (hs : s.allFrom f pre 0 = true) :
    (Tab.n z c s).allFrom f pre 0 = true := by
  unfold Tab.allFrom at *
  rw [List.drop_zero] at hc hs ⊢
  have hE : (Tab.n z c s).ents pre [] = (bif Nat.beq (Nat.div z 32) 0 then
      c.ents (Nat.mod z 32 :: pre) (s.ents pre [])
      else ((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
        c.ents (Nat.mod z 32 :: pre) (s.ents pre [])) := rfl
  rw [hE, ents_append c (Nat.mod z 32 :: pre) (s.ents pre [])]
  cases hy : Nat.beq (Nat.div z 32) 0 with
  | true =>
    show (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre []).all _ = true
    rw [List.all_append, hc, hs]
    rfl
  | false =>
    rw [hy] at h0
    show (((Nat.mod z 32 :: pre).reverse, Nat.div z 32) ::
      (c.ents (Nat.mod z 32 :: pre) [] ++ s.ents pre [])).all _ = true
    rw [List.all_cons, List.all_append, hc, hs]
    have h0' : f ((Nat.mod z 32 :: pre).reverse) (sOf (Nat.div z 32)) (pOf (Nat.div z 32))
        (oOf (Nat.div z 32)) = true := h0
    rw [h0']
    rfl

theorem all_top {f : List ℕ → ℕ → ℕ → Bool → Bool} {T : Tab} (h : T.allFrom f [] 0 = true) :
    Tab.all f T = true := h

theorem mods_cons (a : ℕ) (as : List ℕ) :
    mods (a :: as) = ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m) :=
  rfl

theorem mods_ne : ∀ {as : List ℕ}, as ≠ [] → mods as ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by
    rw [mods_cons]
    exact List.cons_ne_nil _ _

theorem subsD_complete : ∀ (l : List ℕ) (skip : Option ℕ) (k : ℕ) (as : List ℕ),
    as.Sublist l → as.length = k → (∀ x, skip = some x → ∀ t, as ≠ x :: t) →
    as ∈ subsD skip l k
  | [], skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | [], skip, k + 1, as, hs, hk, _ => by
    have : as = [] := List.sublist_nil.mp hs
    subst this
    simp at hk
  | a :: l, skip, 0, as, _, hk, _ => by
    have : as = [] := List.length_eq_zero_iff.mp hk
    subst this
    exact List.mem_singleton.mpr rfl
  | a :: l, skip, k + 1, as, hs, hk, hskip => by
    have hsub : (∃ t, as = a :: t ∧ t.Sublist l) ∨ ((∀ t, as ≠ a :: t) ∧ as.Sublist l) := by
      rcases List.sublist_cons_iff.mp hs with h | ⟨r, hr, hrl⟩
      · by_cases hh : ∃ t, as = a :: t
        · obtain ⟨t, ht⟩ := hh
          left
          refine ⟨t, ht, ?_⟩
          subst ht
          exact (List.sublist_cons_self a t).trans h
        · right
          exact ⟨fun t ht => hh ⟨t, ht⟩, h⟩
      · left
        exact ⟨r, hr, hrl⟩
    have hnone : as ∈ (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1) := by
      rcases hsub with ⟨t, ht, htl⟩ | ⟨hne, hl⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨t, subsD_complete l none k t htl ?_ ?_,
          ht.symm⟩)
        · subst ht
          simpa using hk
        · intro x hx
          cases hx
      · refine List.mem_append_right _ (subsD_complete l (some a) (k + 1) as hl hk ?_)
        intro x hx t
        cases hx
        exact hne t
    show as ∈ (bif isSkip skip a then subsD skip l (k + 1)
      else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
    cases skip with
    | none => exact hnone
    | some x =>
      show as ∈ (bif Nat.beq x a then subsD (some x) l (k + 1)
        else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1))
      cases hc : Nat.beq x a with
      | false => exact hnone
      | true =>
        have hxa := Nat.eq_of_beq_eq_true hc
        show as ∈ subsD (some x) l (k + 1)
        rcases hsub with ⟨t, ht, _⟩ | ⟨_, hl⟩
        · exact absurd ht (by rw [← hxa]; exact hskip x rfl t)
        · exact subsD_complete l (some x) (k + 1) as hl hk hskip

theorem parts_complete : ∀ (fuel lo left : ℕ) (d : List ℕ), 1 ≤ lo → d.length ≤ fuel →
    d.Pairwise (· ≤ ·) → (∀ x ∈ d, lo ≤ x) → d.sum = left → d ∈ parts fuel lo left
  | 0, lo, left, d, _, hlen, _, _, hsum => by
    have : d = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    have : left = 0 := by simpa using hsum.symm
    subst this
    exact List.mem_singleton.mpr rfl
  | fuel + 1, lo, left, d, hlo, hlen, hp, hge, hsum => by
    show d ∈ (bif Nat.beq left 0 then [[]] else (List.range' lo (left + 1 - lo)).flatMap
      (fun x => (parts fuel x (left - x)).map (fun t => x :: t)))
    cases d with
    | nil =>
      have : left = 0 := by simpa using hsum.symm
      subst this
      exact List.mem_singleton.mpr rfl
    | cons x d' =>
      have hx : lo ≤ x := hge x List.mem_cons_self
      have hs : x + d'.sum = left := by simpa using hsum
      rw [beq_false_of_ne (by omega : left ≠ 0)]
      show x :: d' ∈ (List.range' lo (left + 1 - lo)).flatMap
        (fun x => (parts fuel x (left - x)).map (fun t => x :: t))
      rw [List.mem_flatMap]
      have hp' := List.pairwise_cons.mp hp
      refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, List.mem_map.mpr ⟨d', ?_, rfl⟩⟩
      exact parts_complete fuel x (left - x) d' (by omega) (by simpa using hlen) hp'.2
        (fun y hy => hp'.1 y hy) (by omega)

theorem three_len_le_sum : ∀ d : List ℕ, (∀ x ∈ d, 3 ≤ x) → 3 * d.length ≤ d.sum
  | [], _ => by simp
  | a :: d, h => by
    have h1 := h a List.mem_cons_self
    have h2 := three_len_le_sum d (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, List.sum_cons]
    omega

theorem exists_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (l₂ : List β) (l : List α), (l.map g).Perm l₂ → ∃ l' : List α, l'.Perm l ∧ l'.map g = l₂
  | [], l, h => by
    have h1 := h.length_eq
    simp only [List.length_map, List.length_nil] at h1
    have : l = [] := List.eq_nil_of_length_eq_zero h1
    exact ⟨[], by rw [this], rfl⟩
  | x :: l₂, l, h => by
    have hx : x ∈ l.map g := h.symm.subset List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : ((l.erase a).map g).Perm l₂ := by
      have h3 : (g a :: (l.erase a).map g).Perm (g a :: l₂) := (h1.map g).symm.trans h
      exact List.Perm.cons_inv h3
    obtain ⟨l'', hp, hm⟩ := exists_perm_map g l₂ (l.erase a) h2
    exact ⟨a :: l'', (hp.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem leO_true {x : Option ℕ} {s : ℕ} (h : leO x s = true) : ∃ t, x = some t ∧ t ≤ s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, Nat.le_of_ble_eq_true h⟩

theorem ltO_true {x : Option ℕ} {s : ℕ} (h : ltO x s = true) : ∃ t, x = some t ∧ t < s := by
  cases x with
  | none =>
    have h' : false = true := h
    cases h'
  | some t => exact ⟨t, rfl, blt_true h⟩

theorem addO_some {x y : Option ℕ} {t : ℕ} (h : addO x y = some t) :
    ∃ b r, x = some b ∧ y = some r ∧ b + r = t := by
  cases x with
  | none =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
  | some b =>
    cases y with
    | none =>
      have h' : (none : Option ℕ) = some t := h
      cases h'
    | some r => exact ⟨b, r, rfl, rfl, Option.some.inj h⟩

theorem mem_degs {w : V → V → ℕ} {A : Finset V} {x : ℕ} :
    x ∈ degs w A ↔ ∃ a ∈ A, deg w A a = x := by
  unfold degs
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mp ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, Finset.mem_val.mpr ha, h⟩

theorem degs_cons {w : V → V → ℕ} {A : Finset V} {y : V} (hy : y ∈ A) :
    degs w A = deg w A y ::ₘ (A.erase y).val.map (deg w A) := by
  unfold degs
  rw [val_split hy, Multiset.map_cons]

theorem card_of_degs {w : V → V → ℕ} {A : Finset V} {d : List ℕ} (hd : degs w A = ↑d) :
    A.card = d.length := by
  rw [← degs_card w A, hd, Multiset.coe_card]

theorem w_zero_of_deg_zero {w : V → V → ℕ} {A : Finset V} {y : V} (hd : deg w A y = 0) :
    ∀ b ∈ A, b ≠ y → w y b = 0 := by
  intro b hb hby
  unfold deg at hd
  exact Finset.sum_eq_zero_iff.mp hd b (Finset.mem_erase.mpr ⟨hby, hb⟩)

theorem tau_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 0) (hg : g ∈ A) (hc : 2 ≤ A.card) : tau w A g = 0 := by
  have hiso := w_zero_of_deg_zero hd
  by_cases hyg : y = g
  · obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) y
    rw [tau_ground hw hg hg']
    exact tau_eq_zero_of_isolated hy (Ne.symm hne) hiso
  · exact tau_eq_zero_of_isolated hy hyg hiso

theorem tau_card_one (w : V → V → ℕ) {A : Finset V} {g : V} (hg : g ∈ A) (hc : A.card = 1) :
    tau w A g = 1 := by
  apply tau_eq_one_of_erase_empty
  apply Finset.card_eq_zero.mp
  rw [Finset.card_erase_of_mem hg, hc]

theorem tau_le_one_of_deg_zero {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V}
    (hy : y ∈ A) (hd : deg w A y = 0) (hg : g ∈ A) : tau w A g ≤ 1 := by
  by_cases hc : 2 ≤ A.card
  · rw [tau_deg_zero hw hy hd hg hc]
    exact zero_le_one
  · have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rw [tau_card_one w hg (by omega)]

theorem simple_deg_lt {w : V → V → ℕ} {A : Finset V} (hs : Simple w A) {a : V} (ha : a ∈ A) :
    deg w A a + 1 ≤ A.card := by
  have h1 : deg w A a ≤ ∑ c ∈ A.erase a, 1 := by
    unfold deg
    refine Finset.sum_le_sum ?_
    intro c hc
    exact hs a ha c (Finset.mem_of_mem_erase hc) (Ne.symm (Finset.ne_of_mem_erase hc))
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha] at h1
  have : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

theorem two_deg_le_dsum {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {a : V} (ha : a ∈ A) :
    2 * deg w A a ≤ dsum w A := by
  unfold dsum
  rw [← Finset.add_sum_erase _ _ ha]
  have : deg w A a ≤ ∑ c ∈ A.erase a, deg w A c := by
    show ∑ c ∈ A.erase a, w a c ≤ ∑ c ∈ A.erase a, deg w A c
    refine Finset.sum_le_sum ?_
    intro c hc
    rw [hw a c]
    exact le_deg ha (Finset.ne_of_mem_erase hc)
  omega

theorem map_split (S : Finset V) (us : List V) (hn : us.Nodup) (hs : ∀ u ∈ us, u ∈ S)
    (f : V → ℕ) :
    S.val.map f = ↑(us.map f) + (S.filter (fun b => b ∉ us)).val.map f := by
  have h1 := Multiset.filter_add_not (fun b => b ∈ us) S.val
  have h2 : Multiset.filter (fun b => b ∈ us) S.val = ↑us := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.filter _ S.nodup) (Multiset.coe_nodup.mpr hn)).mpr ?_
    intro a
    rw [Multiset.mem_filter, Multiset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_val.mpr (hs a h), h⟩⟩
  rw [h2] at h1
  conv_lhs => rw [← h1]
  rw [Multiset.map_add, Multiset.map_coe, Finset.filter_val]

theorem deg_eq_length {w : V → V → ℕ} {A : Finset V} {y : V} {us : List V} (hnd : us.Nodup)
    (hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1)
    (hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) : deg w A y = us.length := by
  unfold deg
  have h1 : ∀ c ∈ A.erase y, w y c = if c ∈ us then 1 else 0 := by
    intro c hc
    by_cases h : c ∈ us
    · rw [if_pos h]
      exact (hN c h).2.2
    · rw [if_neg h]
      exact hO c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) h
  rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
  have h2 : (A.erase y).filter (fun c => c ∈ us) = us.toFinset := by
    ext c
    rw [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hN c h).2.1, (hN c h).1⟩, h⟩⟩
  rw [h2, List.toFinset_card_of_nodup hnd]

theorem dec_le (w : V → V → ℕ) (y u a b : V) : dec w y u a b ≤ w a b := by
  unfold dec
  split_ifs <;> omega

theorem dec_row {w : V → V → ℕ} {y u b : V} (hyu : y ≠ u) (hbu : b ≠ u) :
    dec w y u y b = w y b := by
  simp [dec, hbu, hyu]

theorem dec_self (w : V → V → ℕ) (y u : V) : dec w y u y u = w y u - 1 := by
  simp [dec]

def MB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → A.card + dsum w A ≤ n →
    degs w A = ds → tau w A g ≤ (b : ℤ)

def SB (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (ds : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
    A.card + dsum w A ≤ n → degs w A = ds → tau w A g ≤ (b : ℤ)

def Good (V : Type*) [Fintype V] [DecidableEq V] (T : Tab) (n : ℕ) : Prop :=
  ∀ (d : List ℕ) (b : ℕ), (getM T d = some b → MB V n ↑d b) ∧ (getS T d = some b → SB V n ↑d b)

def PiecesLe (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) (O : Multiset ℕ) :
    List (List ℕ) → ℕ → Prop
  | [], _ => True
  | [m], t => SB V n (↑m + O) t
  | m :: m' :: ms, t => ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O (m' :: ms) r ∧ b + r ≤ t

theorem PiecesLe_cons {n : ℕ} {O : Multiset ℕ} (m : List ℕ) {ms : List (List ℕ)} (h : ms ≠ [])
    (t : ℕ) : PiecesLe V n O (m :: ms) t ↔
      ∃ b r, MB V n (↑m + O) b ∧ PiecesLe V n O ms r ∧ b + r ≤ t := by
  cases ms with
  | nil => exact absurd rfl h
  | cons m' ms' => exact Iff.rfl

theorem PiecesLe_map_cons (n : ℕ) (O : Multiset ℕ) (c : ℕ) : ∀ (ms : List (List ℕ)) (t : ℕ),
    PiecesLe V n O (ms.map (fun m => c :: m)) t ↔ PiecesLe V n (c ::ₘ O) ms t
  | [], _ => Iff.rfl
  | [m], t => by
    show SB V n (↑(c :: m) + O) t ↔ SB V n (↑m + c ::ₘ O) t
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  | m :: m' :: ms, t => by
    show (∃ b r, MB V n (↑(c :: m) + O) b ∧
        PiecesLe V n O ((m' :: ms).map (fun m => c :: m)) r ∧ b + r ≤ t) ↔
      (∃ b r, MB V n (↑m + c ::ₘ O) b ∧ PiecesLe V n (c ::ₘ O) (m' :: ms) r ∧ b + r ≤ t)
    rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    constructor
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mp h2, h3⟩
    · rintro ⟨b, r, h1, h2, h3⟩
      exact ⟨b, r, h1, (PiecesLe_map_cons n O c (m' :: ms) r).mpr h2, h3⟩

theorem pieces_of_sum {T : Tab} {n : ℕ} (hG : Good V T n) (o : List ℕ) :
    ∀ (ms : List (List ℕ)) (t : ℕ), sumPieces T o ms = some t → PiecesLe V n (↑o) ms t
  | [], _, _ => trivial
  | [m], t, h => by
    show SB V n (↑m + ↑o) t
    rw [← insAll_coe]
    exact (hG _ _).2 h
  | m :: m' :: ms, t, h => by
    have h' : addO (getM T (insAll m o)) (sumPieces T o (m' :: ms)) = some t := h
    obtain ⟨b, r, hb, hr, hbr⟩ := addO_some h'
    refine ⟨b, r, ?_, pieces_of_sum hG o (m' :: ms) r hr, le_of_eq hbr⟩
    rw [← insAll_coe]
    exact (hG _ _).1 hb

theorem star (n : ℕ) : ∀ (us : List V) (w : V → V → ℕ) (A : Finset V) (y g : V) (t : ℕ),
    Symm w → Simple w A → y ∈ A → g ∈ A → us.Nodup → us ≠ [] →
    (∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1) →
    (∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0) →
    A.card + dsum w A ≤ n + 1 →
    PiecesLe V n (((A.erase y).filter (fun b => b ∉ us)).val.map (deg w A))
      (mods (us.map (deg w A))) t →
    tau w A g ≤ (t : ℤ) := by
  intro us
  induction us with
  | nil =>
    intro w A y g t _ _ _ _ _ hne
    exact absurd rfl hne
  | cons u us ih =>
    intro w A y g t hw hs hy hg hnd _ hN hO hm hP
    obtain ⟨hu, huy, hwu⟩ := hN u List.mem_cons_self
    have hyu : y ≠ u := Ne.symm huy
    have h1 : 1 ≤ w y u := by omega
    have hwu' : w u y = 1 := by rw [hw u y]; exact hwu
    have h2 : 1 ≤ w u y := by omega
    obtain ⟨hunot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdy : deg w A y = us.length + 1 := by
      rw [deg_eq_length hnd hN hO, List.length_cons]
    rw [tau_ground hw hg hu, tau_dc hy hu hyu h1]
    have d1 := dsum_dec (w := w) hy hu hyu h1 h2
    have d2 := dsum_move (w := w) hy hu hyu
    have c1 : (A.erase y).card + 1 = A.card := Finset.card_erase_add_one hy
    have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
    have hfil : ((A.erase y).erase u).filter (fun b => b ∉ us) =
        (A.erase y).filter (fun b => b ∉ u :: us) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
      tauto
    have hin : ∀ x ∈ us, x ∈ (A.erase y).erase u := by
      intro x hx
      have hx' := hN x (List.mem_cons_of_mem _ hx)
      exact Finset.mem_erase.mpr ⟨fun h => hunot (by rw [← h]; exact hx),
        Finset.mem_erase.mpr ⟨hx'.2.1, hx'.1⟩⟩
    have hsplit : restDegs w A y u = ↑(us.map (deg w A)) +
        ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      unfold restDegs
      rw [map_split ((A.erase y).erase u) us hnd' hin (deg w A), hfil]
    have hmv : degs (move w y u) (A.erase y) =
        ↑((deg w A u + (us.map (deg w A)).length + 1 - 2) :: us.map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
      rw [degs_move hy hu hyu, hsplit, hdy, hwu, hwu', ← Multiset.cons_coe, Multiset.cons_add,
        List.length_map]
      congr 1
    have hmoveMeas : (A.erase y).card + dsum (move w y u) (A.erase y) ≤ n := by omega
    have hdecrow : ∀ b ∈ A, b ≠ y → b ∉ us → dec w y u y b = 0 := by
      intro b hb hby hbn
      by_cases hbu : b = u
      · rw [hbu, dec_self, hwu]
      · rw [dec_row hyu hbu]
        refine hO b hb hby ?_
        simp only [List.mem_cons, not_or]
        exact ⟨hbu, hbn⟩
    rw [List.map_cons, mods_cons] at hP
    by_cases hus : us = []
    · subst hus
      have hP' : SB V n (↑((deg w A u + (([] : List V).map (deg w A)).length + 1 - 2) ::
          ([] : List V).map (deg w A)) +
          ((A.erase y).filter (fun b => b ∉ [u])).val.map (deg w A)) t := hP
      have hdec0 : tau (dec w y u) A u = 0 :=
        tau_eq_zero_of_isolated hy hyu (fun b hb hby => hdecrow b hb hby (by simp))
      rw [hdec0, zero_add]
      refine hP' (move w y u) (A.erase y) u (move_symm hw y u) ?_ huE hmoveMeas hmv
      intro a ha b hb hab
      have haA := Finset.mem_of_mem_erase ha
      have hbA := Finset.mem_of_mem_erase hb
      have hay := Finset.ne_of_mem_erase ha
      have hby := Finset.ne_of_mem_erase hb
      unfold move
      by_cases hau : a = u
      · have hbu : b ≠ u := fun h => hab (by rw [hau, h])
        rw [if_pos hau, hO b hbA hby (by simp [hbu]), add_zero]
        exact hs u hu b hbA (Ne.symm hbu)
      · by_cases hbu : b = u
        · rw [if_neg hau, if_pos hbu, hw a y, hO a haA hay (by simp [hau]), add_zero]
          exact hs a haA u hu hau
        · rw [if_neg hau, if_neg hbu]
          exact hs a haA b hbA hab
    · have hmne : (mods (us.map (deg w A))).map (fun m => (deg w A u - 1) :: m) ≠ [] := by
        intro h
        have h' := List.map_eq_nil_iff.mp h
        exact mods_ne (by simpa using hus) h'
      rw [PiecesLe_cons _ hmne] at hP
      obtain ⟨b, r, hb, hr, hbr⟩ := hP
      have t2 : tau (move w y u) (A.erase y) u ≤ (b : ℤ) :=
        hb (move w y u) (A.erase y) u (move_symm hw y u) huE hmoveMeas hmv
      rw [PiecesLe_map_cons] at hr
      have hdegeq : us.map (deg (dec w y u) A) = us.map (deg w A) := by
        refine List.map_congr_left ?_
        intro x hx
        have hx' := hN x (List.mem_cons_of_mem _ hx)
        exact deg_dec_of_ne hx'.2.1 (fun h => hunot (by rw [← h]; exact hx))
      have hO' : ((A.erase y).filter (fun b => b ∉ us)).val.map (deg (dec w y u) A) =
          (deg w A u - 1) ::ₘ ((A.erase y).filter (fun b => b ∉ u :: us)).val.map (deg w A) := by
        have hmem : u ∈ (A.erase y).filter (fun b => b ∉ us) :=
          Finset.mem_filter.mpr ⟨huE, hunot⟩
        have hfe : ((A.erase y).filter (fun b => b ∉ us)).erase u =
            (A.erase y).filter (fun b => b ∉ u :: us) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
          tauto
        rw [val_split hmem, Multiset.map_cons, hfe]
        have e1 : deg (dec w y u) A u = deg w A u - 1 := by
          have := deg_dec_self (w := w) (A := A) hy (Ne.symm hyu) h2
          rw [dec_comm]
          omega
        rw [e1]
        congr 1
        refine Multiset.map_congr rfl ?_
        intro a ha
        have ha' := Finset.mem_filter.mp (Finset.mem_val.mp ha)
        have hau : a ≠ u := fun h => ha'.2 (by rw [h]; exact List.mem_cons_self)
        exact deg_dec_of_ne (Finset.ne_of_mem_erase ha'.1) hau
      have t1 : tau (dec w y u) A u ≤ (r : ℤ) := by
        refine ih (dec w y u) A y u r (dec_symm hw y u)
          (fun a ha b hb hab => le_trans (dec_le w y u a b) (hs a ha b hb hab)) hy hu hnd' hus
          ?_ hdecrow (by omega) ?_
        · intro x hx
          have hx' := hN x (List.mem_cons_of_mem _ hx)
          have hxu : x ≠ u := fun h => hunot (by rw [← h]; exact hx)
          exact ⟨hx'.1, hx'.2.1, by rw [dec_row hyu hxu]; exact hx'.2.2⟩
        · rw [hO', hdegeq]
          exact hr
      have hbr' : ((b : ℤ) + (r : ℤ)) ≤ (t : ℤ) := by exact_mod_cast hbr
      linarith

theorem sPart {T : Tab} {n : ℕ} (hG : Good V T n) {δ : ℕ} {rest : List ℕ} {s : ℕ} (hδ : δ ≠ 0)
    (h : checkS T (δ :: rest) s = true) : SB V (n + 1) (↑(δ :: rest)) s := by
  intro w A g hw hs hg hm hd
  have h' : (bif Nat.beq δ 0 then true
      else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
      else (subsD none rest δ).all (fun as =>
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s)) = true := h
  rw [beq_false_of_ne hδ] at h'
  have hcard : A.card = rest.length + 1 := card_of_degs hd
  cases hc : Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) with
  | true =>
    exfalso
    have hle : rest.length + 1 ≤ maxL (δ :: rest) := Nat.le_of_ble_eq_true hc
    have hmem : maxL (δ :: rest) ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have := simple_deg_lt hs ha
    omega
  | false =>
    rw [hc] at h'
    have hall : ∀ as ∈ subsD none rest δ,
        leO (sumPieces T (diffL rest as) (mods as.reverse)) s = true :=
      fun as has => List.all_eq_true.mp h' as has
    have hmem : δ ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
    have hrest : (A.erase y).val.map (deg w A) = ↑rest := by
      have h0 := degs_cons (w := w) hy
      rw [hd, hdy, ← Multiset.cons_coe] at h0
      exact ((Multiset.cons_inj_right δ).mp h0).symm
    obtain ⟨N, hNdef⟩ : ∃ N : Finset V, N = (A.erase y).filter (fun u => w y u ≠ 0) := ⟨_, rfl⟩
    have hsub : (↑(N.toList.map (deg w A)) : Multiset ℕ) ≤ ↑rest := by
      rw [← hrest, ← Multiset.map_coe, Finset.coe_toList, hNdef, Finset.filter_val]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    obtain ⟨l, hl, hlsub⟩ := Multiset.coe_le.mp hsub
    obtain ⟨us, hus, husmap⟩ := exists_perm_map (deg w A) l N.toList hl.symm
    have hnd : us.Nodup := hus.nodup_iff.mpr N.nodup_toList
    have hmemN : ∀ u, u ∈ us ↔ (u ∈ A.erase y ∧ w y u ≠ 0) := by
      intro u
      rw [hus.mem_iff, Finset.mem_toList, hNdef, Finset.mem_filter]
    have hN : ∀ u ∈ us, u ∈ A ∧ u ≠ y ∧ w y u = 1 := by
      intro u hu
      obtain ⟨huE, hne⟩ := (hmemN u).mp hu
      have huA := Finset.mem_of_mem_erase huE
      have huy := Finset.ne_of_mem_erase huE
      have := hs y hy u huA (Ne.symm huy)
      exact ⟨huA, huy, by omega⟩
    have hO : ∀ b ∈ A, b ≠ y → b ∉ us → w y b = 0 := by
      intro b hb hby hbn
      by_contra hne
      exact hbn ((hmemN b).mpr ⟨Finset.mem_erase.mpr ⟨hby, hb⟩, hne⟩)
    have hlen : us.length = δ := by rw [← hdy, deg_eq_length hnd hN hO]
    have has : l ∈ subsD none rest δ :=
      subsD_complete rest none δ l hlsub (by rw [← husmap, List.length_map, hlen])
        (fun x hx => by cases hx)
    obtain ⟨t, hsp, hts⟩ := leO_true (hall l has)
    have hne : us ≠ [] := by
      intro h0
      rw [h0] at hlen
      exact hδ hlen.symm
    have hP := pieces_of_sum hG (diffL rest l) (mods l.reverse) t hsp
    have hin : ∀ u ∈ us, u ∈ A.erase y := fun u hu => ((hmemN u).mp hu).1
    have e1 : l.reverse = us.reverse.map (deg w A) := by rw [← husmap, List.map_reverse]
    have e2 : (↑(diffL rest l) : Multiset ℕ) =
        ((A.erase y).filter (fun b => b ∉ us.reverse)).val.map (deg w A) := by
      have hfr : (A.erase y).filter (fun b => b ∉ us.reverse) =
          (A.erase y).filter (fun b => b ∉ us) := by
        ext b
        simp only [Finset.mem_filter, List.mem_reverse]
      rw [diffL_coe, ← hrest, map_split (A.erase y) us hnd hin (deg w A), husmap,
        add_tsub_cancel_left, hfr]
    rw [e1, e2] at hP
    have hfin := star n us.reverse w A y g t hw hs hy hg (List.nodup_reverse.mpr hnd)
      (by simpa using hne) (fun u hu => hN u (List.mem_reverse.mp hu))
      (fun b hb hby hbn => hO b hb hby (fun h => hbn (List.mem_reverse.mpr h))) hm hP
    have hts' : (t : ℤ) ≤ (s : ℤ) := by exact_mod_cast hts
    linarith

theorem pPart {T : Tab} {n : ℕ} (hG : Good V T n) {d : List ℕ} {p : ℕ}
    (h : checkP T d p = true) : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w →
    ¬ Simple w A → g ∈ A → A.card + dsum w A ≤ n + 1 → degs w A = ↑d → tau w A g ≤ (p : ℤ) := by
  intro w A g hw hns hg hm hd
  have h' : (bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
      else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p)))) = true := h
  have hdne : d ≠ [] := by
    intro h0
    have h1 := card_of_degs hd
    rw [h0] at h1
    have h2 : A.card = 0 := h1
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  cases hc : Nat.blt (sumN d) (Nat.mul 2 (maxL d)) with
  | true =>
    exfalso
    have hlt : sumN d < 2 * maxL d := blt_true hc
    have hmem : maxL d ∈ degs w A := by
      rw [hd]
      exact Multiset.mem_coe.mpr (maxL_mem d hdne)
    obtain ⟨a, ha, hda⟩ := mem_degs.mp hmem
    have h2 := two_deg_le_dsum hw ha
    have hsum : dsum w A = sumN d := by
      rw [← degs_sum, hd, sumN_eq, Multiset.sum_coe]
    omega
  | false =>
    rw [hc] at h'
    have hall : (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
        bif Nat.blt e1 e2 then true else
        (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
          leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
            (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2))))
            p))) = true := h'
    have hns' : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
      by_contra hcon
      apply hns
      intro a ha b hb hab
      by_contra hgt
      exact hcon ⟨a, ha, b, hb, hab, by omega⟩
    obtain ⟨a0, ha0, b0, hb0, hab0, hgt0⟩ := hns'
    obtain ⟨a, ha, b, hb, hab, hgt, hdeg⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b ∧
        deg w A b ≤ deg w A a := by
      rcases le_total (deg w A b0) (deg w A a0) with hh | hh
      · exact ⟨a0, ha0, b0, hb0, hab0, hgt0, hh⟩
      · exact ⟨b0, hb0, a0, ha0, Ne.symm hab0, by rw [hw b0 a0]; exact hgt0, hh⟩
    have hsplit := degs_split (w := w) ha hb hab
    have hwba : w b a = w a b := hw b a
    have he1 : deg w A a ∈ dd d := by
      refine mem_dd d _ ?_
      have : deg w A a ∈ degs w A := mem_degs.mpr ⟨a, ha, rfl⟩
      rw [hd] at this
      exact Multiset.mem_coe.mp this
    have hE1 : (↑(erase1 d (deg w A a)) : Multiset ℕ) = deg w A b ::ₘ restDegs w A a b := by
      rw [erase1_coe, ← hd, hsplit, Multiset.erase_cons_head]
    have he2 : deg w A b ∈ dd (erase1 d (deg w A a)) := by
      refine mem_dd _ _ (Multiset.mem_coe.mp ?_)
      rw [hE1]
      exact Multiset.mem_cons_self _ _
    have hR : (↑(erase1 (erase1 d (deg w A a)) (deg w A b)) : Multiset ℕ) = restDegs w A a b := by
      rw [erase1_coe, hE1, Multiset.erase_cons_head]
    have hmu1 : w a b ≤ deg w A b := by
      rw [← hwba]
      exact le_deg ha (Ne.symm hab)
    have hmu2 : w a b ≤ deg w A a := le_deg hb hab
    have h1 := List.all_eq_true.mp hall _ he1
    have h2 := List.all_eq_true.mp h1 _ he2
    have hblt : Nat.blt (deg w A a) (deg w A b) = false := by
      cases hb' : Nat.blt (deg w A a) (deg w A b) with
      | false => rfl
      | true =>
        have := blt_true hb'
        omega
    rw [hblt] at h2
    have h2' : (List.range' 2 (deg w A b - 1)).all (fun mu =>
        leO (addO (getM T (ins (Nat.sub (deg w A a) 1) (ins (Nat.sub (deg w A b) 1)
            (erase1 (erase1 d (deg w A a)) (deg w A b)))))
          (getM T (ins (Nat.sub (Nat.add (deg w A a) (deg w A b)) (Nat.mul 2 mu))
            (erase1 (erase1 d (deg w A a)) (deg w A b))))) p) = true := h2
    have hmem : w a b ∈ List.range' 2 (deg w A b - 1) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have h3 := List.all_eq_true.mp h2' _ hmem
    obtain ⟨t, hadd, htp⟩ := leO_true h3
    obtain ⟨x, z, hx, hz, hxz⟩ := addO_some hadd
    have w1 : 1 ≤ w a b := by omega
    have w2 : 1 ≤ w b a := by omega
    rw [tau_ground hw hg hb, tau_dc ha hb hab w1]
    have d1 := dsum_dec (w := w) ha hb hab w1 w2
    have d2 := dsum_move (w := w) ha hb hab
    have c1 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha
    have t1 : tau (dec w a b) A b ≤ (x : ℤ) := by
      refine (hG _ _).1 hx (dec w a b) A b (dec_symm hw a b) hb (by omega) ?_
      rw [degs_dec ha hb hab w1 w2, ins_coe, ins_coe, hR]
      rfl
    have t2 : tau (move w a b) (A.erase a) b ≤ (z : ℤ) := by
      refine (hG _ _).1 hz (move w a b) (A.erase a) b (move_symm hw a b)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩) (by omega) ?_
      rw [degs_move ha hb hab, ins_coe, hR]
      congr 1
      show deg w A b + deg w A a - w b a - w a b = deg w A a + deg w A b - 2 * w a b
      omega
    have hxz' : ((x : ℤ) + (z : ℤ)) ≤ (p : ℤ) := by
      have : x + z ≤ p := by omega
      exact_mod_cast this
    linarith

theorem entry_sound {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) {a b' : ℕ} {l : List ℕ}
    {sp : ℕ × ℕ} (hf : T.find (a :: b' :: l) = some sp) (ha : a ≠ 0) :
    SB V (n + 1) ↑(a :: b' :: l) sp.1 ∧
    (sp.2 ≠ 0 → ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → ¬ Simple w A → g ∈ A →
      A.card + dsum w A ≤ n + 1 → degs w A = ↑(a :: b' :: l) →
      tau w A g ≤ ((Nat.pred sp.2 : ℕ) : ℤ)) := by
  obtain ⟨o, hchk⟩ := find_spec (chkE T O) T _ sp hf hT
  have hchk' : ((bif o then O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1)
      else checkS T (a :: b' :: l) sp.1) &&
      (bif Nat.beq sp.2 0 then true else checkP T (a :: b' :: l) (Nat.pred sp.2))) = true := hchk
  rw [Bool.and_eq_true] at hchk'
  obtain ⟨hA, hB⟩ := hchk'
  constructor
  · cases o with
    | true =>
      have hA' : O.any (fun e => beqL e.1 (a :: b' :: l) && Nat.beq e.2 sp.1) = true := hA
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hA'
      rw [Bool.and_eq_true] at hbe
      have e1 := beqL_eq _ _ hbe.1
      have e2 := Nat.eq_of_beq_eq_true hbe.2
      rw [← e1, ← e2]
      exact hO e he (n + 1)
    | false =>
      have hA' : checkS T (a :: b' :: l) sp.1 = true := hA
      exact sPart hG ha hA'
  · intro hp
    rw [beq_false_of_ne hp] at hB
    have hB' : checkP T (a :: b' :: l) (Nat.pred sp.2) = true := hB
    exact pPart hG hB'

theorem good_step {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) {n : ℕ} (hG : Good V T n) : Good V T (n + 1) := by
  intro d b
  constructor
  · intro h w A g hw hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else pickM (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hf : T.find (a :: b' :: l) with
        | none =>
          rw [hf] at h'
          have h'' : (none : Option ℕ) = some b := h'
          cases h''
        | some sp =>
          rw [hf] at h'
          have h'' : (bif Nat.beq sp.2 0 then none
              else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)) =
              some b := h'
          obtain ⟨hS, hP⟩ := entry_sound hT hO hG hf ha0
          cases hp : Nat.beq sp.2 0 with
          | true =>
            rw [hp] at h''
            have h3 : (none : Option ℕ) = some b := h''
            cases h3
          | false =>
            rw [hp] at h''
            have hp0 := Nat.ne_of_beq_eq_false hp
            have hb : (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1) = b :=
              Option.some.inj h''
            have hmax : sp.1 ≤ b ∧ Nat.pred sp.2 ≤ b := by
              cases hc : Nat.ble sp.1 (Nat.pred sp.2) with
              | true =>
                rw [hc] at hb
                have h4 : sp.1 ≤ Nat.pred sp.2 := Nat.le_of_ble_eq_true hc
                have h5 : Nat.pred sp.2 = b := hb
                omega
              | false =>
                rw [hc] at hb
                have h4 := ble_false hc
                have h5 : sp.1 = b := hb
                omega
            by_cases hs : Simple w A
            · have h6 := hS w A g hw hs hg hm hd
              have h7 : (sp.1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.1
              linarith
            · have h6 := hP hp0 w A g hw hs hg hm hd
              have h7 : ((Nat.pred sp.2 : ℕ) : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmax.2
              linarith
  · intro h w A g hw hs hg hm hd
    have hcard := card_of_degs hd
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
    rcases d with _ | ⟨a, _ | ⟨b', l⟩⟩
    · have hc0 : A.card = 0 := hcard
      omega
    · have hb : 1 = b := Option.some.inj h
      rw [tau_card_one w hg (by simpa using hcard), ← hb]
      simp
    · have h' : (bif Nat.beq a 0 then some 0
          else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) then some 0
          else pickS (T.find (a :: b' :: l))) = some b := h
      have hc2 : 2 ≤ A.card := by
        rw [hcard]
        simp
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        have hb : 0 = b := Option.some.inj h'
        have ha0 := Nat.eq_of_beq_eq_true ha
        have hmem : a ∈ degs w A := by
          rw [hd]
          exact Multiset.mem_coe.mpr List.mem_cons_self
        obtain ⟨y, hy, hdy⟩ := mem_degs.mp hmem
        rw [tau_deg_zero hw hy (by rw [hdy, ha0]) hg hc2, ← hb]
        simp
      | false =>
        rw [ha] at h'
        have ha0 := Nat.ne_of_beq_eq_false ha
        cases hc : Nat.ble (Nat.add l.length 2) (maxL (a :: b' :: l)) with
        | true =>
          exfalso
          have hle : l.length + 2 ≤ maxL (a :: b' :: l) := Nat.le_of_ble_eq_true hc
          have hmem : maxL (a :: b' :: l) ∈ degs w A := by
            rw [hd]
            exact Multiset.mem_coe.mpr (maxL_mem _ (List.cons_ne_nil _ _))
          obtain ⟨x, hx, hdx⟩ := mem_degs.mp hmem
          have := simple_deg_lt hs hx
          simp at hcard
          omega
        | false =>
          rw [hc] at h'
          cases hf : T.find (a :: b' :: l) with
          | none =>
            rw [hf] at h'
            have h'' : (none : Option ℕ) = some b := h'
            cases h''
          | some sp =>
            rw [hf] at h'
            have hb : sp.1 = b := Option.some.inj h'
            obtain ⟨hS, _⟩ := entry_sound hT hO hG hf ha0
            rw [← hb]
            exact hS w A g hw hs hg hm hd

theorem good {T : Tab} {O : List (List ℕ × ℕ)} (hT : T.all (chkE T O) = true)
    (hO : ∀ e ∈ O, ∀ n, SB V n ↑e.1 e.2) : ∀ n, Good V T n
  | 0 => by
    intro d b
    constructor
    · intro _ w A g _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
    · intro _ w A g _ _ hg hm _
      have : 0 < A.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega
  | n + 1 => good_step hT hO (good hT hO n)

end DP

end A340708F

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DP

def UB (V : Type*) [Fintype V] [DecidableEq V] (U : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → g ∈ A → ∀ k, k ≤ m → dsum w A = 2 * k →
    tau w A g ≤ (U m : ℤ)

theorem not_simple {w : V → V → ℕ} {A : Finset V} (hns : ¬ Simple w A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 1 < w a b := by
  by_contra hcon
  apply hns
  intro a ha b hb hab
  by_contra hgt
  exact hcon ⟨a, ha, b, hb, hab, by omega⟩

theorem tau_deg_one {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y g : V} (hy : y ∈ A)
    (hd : deg w A y = 1) (hg : g ∈ A) :
    ∃ u ∈ A, u ≠ y ∧ tau w A g = tau (move w y u) (A.erase y) u ∧
      dsum (move w y u) (A.erase y) + 2 = dsum w A ∧ Symm (move w y u) ∧ u ∈ A.erase y := by
  have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
    have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
    omega
  obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu := Finset.mem_of_mem_erase huE
  have huy := Finset.ne_of_mem_erase huE
  have hyu : y ≠ u := Ne.symm huy
  have hle := le_deg (w := w) hu hyu
  have hwu1 : w y u = 1 := by omega
  have hwu2 : w u y = 1 := by rw [hw u y]; exact hwu1
  have h1 : 1 ≤ w y u := by omega
  have hdd := deg_dec_self (w := w) (A := A) hu hyu h1
  have hiso := w_zero_of_deg_zero (w := dec w y u) (A := A) (y := y) (by omega)
  refine ⟨u, hu, huy, ?_, ?_, move_symm hw y u, huE⟩
  · rw [tau_ground hw hg hu, tau_dc hy hu hyu h1, tau_eq_zero_of_isolated hy hyu hiso, zero_add]
  · have := dsum_move (w := w) hy hu hyu
    omega

theorem tau_dc_le {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {y u g : V} (hy : y ∈ A) (hu : u ∈ A)
    (hyu : y ≠ u) (hpos : 1 ≤ w y u) (hcase : deg w A y = 2 ∨ 2 ≤ w y u) (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) : tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
  have hsym : w u y = w y u := hw u y
  have hpos' : 1 ≤ w u y := by omega
  rw [tau_ground hw hg hu, tau_dc hy hu hyu hpos]
  have d1 := dsum_dec (w := w) hy hu hyu hpos hpos'
  have d2 := dsum_move (w := w) hy hu hyu
  have huE : u ∈ A.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyu, hu⟩
  push_cast
  by_cases hmu : 2 ≤ w y u
  · have t1 := h1 (dec w y u) A u (dec_symm hw y u) hu (m + 1) le_rfl (by omega)
    have t2 := h0 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 2 - w y u) (by omega)
      (by omega)
    linarith
  · have hmu1 : w y u = 1 := by omega
    have hdy : deg w A y = 2 := by
      rcases hcase with h | h
      · exact h
      · omega
    have hdd := deg_dec_self (w := w) (A := A) hu hyu hpos
    obtain ⟨u', hu', hu'y, htau, hds, hsym', hu'E⟩ :=
      tau_deg_one (dec_symm hw y u) hy (by omega : deg (dec w y u) A y = 1) hu
    have t1 := h0 (move (dec w y u) y u') (A.erase y) u' hsym' hu'E m le_rfl (by omega)
    have t2 := h1 (move w y u) (A.erase y) u (move_symm hw y u) huE (m + 1) le_rfl (by omega)
    rw [htau]
    linarith

theorem reduce {U : ℕ → ℕ} {m : ℕ} (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m)
    {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g : V} (hg : g ∈ A)
    (hd : dsum w A = 2 * (m + 2)) :
    tau w A g ≤ ((U (m + 1) + U m : ℕ) : ℤ) ∨ (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := by
  by_cases hlow : ∃ y ∈ A, deg w A y ≤ 2
  · left
    obtain ⟨y, hy, hdy⟩ := hlow
    have hcases : deg w A y = 0 ∨ deg w A y = 1 ∨ deg w A y = 2 := by omega
    rcases hcases with h | h | h
    · have t := tau_le_one_of_deg_zero hw hy h hg
      have h' : ((1 : ℕ) : ℤ) ≤ ((U (m + 1) + U m : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 1 ≤ U (m + 1) + U m)
      push_cast at h'
      push_cast
      linarith
    · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hy h hg
      have t := h1 (move w y u) (A.erase y) u hsym huE (m + 1) le_rfl (by omega)
      rw [htau]
      push_cast
      have : (0 : ℤ) ≤ (U m : ℤ) := Int.natCast_nonneg _
      linarith
    · have hne : ∑ c ∈ A.erase y, w y c ≠ 0 := by
        have : deg w A y = ∑ c ∈ A.erase y, w y c := rfl
        omega
      obtain ⟨u, huE, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact tau_dc_le h1 h0 hw hy (Finset.mem_of_mem_erase huE)
        (Ne.symm (Finset.ne_of_mem_erase huE)) (by omega) (Or.inl h) hg hd
  · by_cases hs : Simple w A
    · right
      refine ⟨hs, fun a ha => ?_⟩
      by_contra hlt
      exact hlow ⟨a, ha, by omega⟩
    · left
      obtain ⟨a, ha, b, hb, hab, hgt⟩ := not_simple hs
      exact tau_dc_le h1 h0 hw ha hb hab (by omega) (Or.inr (by omega)) hg hd

theorem exists_sorted (s : Multiset ℕ) :
    ∃ d : List ℕ, (↑d : Multiset ℕ) = s ∧ d.Pairwise (· ≤ ·) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  refine ⟨insAll l [], ?_, insAll_pairwise l⟩
  rw [insAll_coe, Multiset.coe_nil, add_zero]
  rfl

theorem class_mem_parts {w : V → V → ℕ} {A : Finset V} (h3 : ∀ a ∈ A, 3 ≤ deg w A a) {M : ℕ}
    (hd : dsum w A = M) (hM : M ≤ 42) : ∃ d ∈ parts 14 3 M, degs w A = ↑d := by
  obtain ⟨d, hdc, hdp⟩ := exists_sorted (degs w A)
  have hge : ∀ x ∈ d, 3 ≤ x := by
    intro x hx
    have : x ∈ degs w A := by
      rw [← hdc]
      exact Multiset.mem_coe.mpr hx
    obtain ⟨a, ha, hda⟩ := mem_degs.mp this
    rw [← hda]
    exact h3 a ha
  have hsum : d.sum = M := by
    rw [← hd, ← degs_sum, ← hdc, Multiset.sum_coe]
  have hlen := three_len_le_sum d hge
  exact ⟨d, parts_complete 14 3 M d (by omega) (by omega) hdp hge hsum, hdc.symm⟩

theorem uOK_facts {U : List ℕ} (h : uOK U = true) :
    1 ≤ U.getD 0 0 ∧ (∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) ∧
      (∀ m, m + 2 < U.length → U.getD m 0 + U.getD (m + 1) 0 ≤ U.getD (m + 2) 0) := by
  have h' : (Nat.ble 1 (U.getD 0 0) &&
      (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
      (List.range (U.length - 2)).all (fun m =>
        Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨Nat.le_of_ble_eq_true h1, ?_, ?_⟩
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h2 m (List.mem_range.mpr (by omega)))
  · intro m hm
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 m (List.mem_range.mpr (by omega)))

theorem u_mono {U : List ℕ} (hmono : ∀ m, m + 1 < U.length → U.getD m 0 ≤ U.getD (m + 1) 0) :
    ∀ k j, j ≤ k → k < U.length → U.getD j 0 ≤ U.getD k 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    have : j = 0 := by omega
    rw [this]
  | succ k ih =>
    intro j hj hk
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact le_trans (ih j (by omega) (by omega)) (hmono k hk)
    · have : j = k + 1 := by omega
      rw [this]

theorem ub_all {T : Tab} {U : List ℕ} (hG : ∀ n, Good V T n) (hU : uOK U = true)
    (hco : ∀ m, m < U.length → coarseOK T m (U.getD m 0) = true) (hlen : U.length ≤ 21) :
    ∀ m, m < U.length → UB V (fun k => U.getD k 0) m := by
  obtain ⟨hpos0, hmono, hadd⟩ := uOK_facts hU
  have hm' := u_mono hmono
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm w A g hw hg k hk hd
    show tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ)
    rcases Nat.lt_or_ge k m with hlt | hge
    · have t : tau w A g ≤ ((U.getD k 0 : ℕ) : ℤ) := ih k hlt (by omega) w A g hw hg k le_rfl hd
      have : ((U.getD k 0 : ℕ) : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        exact_mod_cast hm' m k hk hm
      exact le_trans t this
    · have hkm : k = m := by omega
      rw [hkm] at hd
      have hposm : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) hm)
      have hsimple : Simple w A → (∀ a ∈ A, 3 ≤ deg w A a) →
          tau w A g ≤ ((U.getD m 0 : ℕ) : ℤ) := by
        intro hs h3
        obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
        have hc0 : (parts 14 3 (2 * m)).all (fun d => leO (getS T d) (U.getD m 0)) = true :=
          hco m hm
        have hc : leO (getS T d) (U.getD m 0) = true := List.all_eq_true.mp hc0 d hdmem
        obtain ⟨s, hs', hsu⟩ := leO_true hc
        have t := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
        have : (s : ℤ) ≤ ((U.getD m 0 : ℕ) : ℤ) := by exact_mod_cast hsu
        exact le_trans t this
      rcases m with _ | _ | m
      · have h2 := two_deg_le_dsum hw hg
        have t := tau_le_one_of_deg_zero hw hg (by omega : deg w A g = 0) hg
        have : ((1 : ℕ) : ℤ) ≤ ((U.getD 0 0 : ℕ) : ℤ) := by exact_mod_cast hposm
        push_cast at this
        linarith
      · have h2 := two_deg_le_dsum hw hg
        have hcases : deg w A g = 0 ∨ deg w A g = 1 := by omega
        have h10 : ((U.getD 0 0 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by
          exact_mod_cast hm' 1 0 (by omega) hm
        rcases hcases with h | h
        · have t := tau_le_one_of_deg_zero hw hg h hg
          have : ((1 : ℕ) : ℤ) ≤ ((U.getD 1 0 : ℕ) : ℤ) := by exact_mod_cast hposm
          push_cast at this
          linarith
        · obtain ⟨u, hu, huy, htau, hds, hsym, huE⟩ := tau_deg_one hw hg h hg
          have t : tau (move w g u) (A.erase g) u ≤ ((U.getD 0 0 : ℕ) : ℤ) :=
            ih 0 (by omega) (by omega) (move w g u) (A.erase g) u hsym huE 0 le_rfl (by omega)
          rw [htau]
          linarith
      · have hA : UB V (fun k => U.getD k 0) (m + 1) := ih (m + 1) (by omega) (by omega)
        have hB : UB V (fun k => U.getD k 0) m := ih m (by omega) (by omega)
        have hposB : 1 ≤ U.getD m 0 := le_trans hpos0 (hm' m 0 (Nat.zero_le _) (by omega))
        have r : tau w A g ≤ ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ∨
            (Simple w A ∧ ∀ a ∈ A, 3 ≤ deg w A a) := reduce hA hB hposB hw hg hd
        rcases r with r | ⟨hs, h3⟩
        · have hadd' := hadd m hm
          have : ((U.getD (m + 1) 0 + U.getD m 0 : ℕ) : ℤ) ≤ ((U.getD (m + 2) 0 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : U.getD (m + 1) 0 + U.getD m 0 ≤ U.getD (m + 2) 0)
          exact le_trans r this
        · exact hsimple hs h3

theorem top {T : Tab} {U : ℕ → ℕ} {m t : ℕ} {tops : List (List ℕ)} (hG : ∀ n, Good V T n)
    (h1 : UB V U (m + 1)) (h0 : UB V U m) (hpos : 1 ≤ U m) (hlt : U (m + 1) + U m < t)
    (htop : topOK T (m + 2) t tops = true) (hm : m + 2 ≤ 21) {w : V → V → ℕ} (hw : Symm w)
    {A : Finset V} {g : V} (hg : g ∈ A) (hd : dsum w A = 2 * (m + 2)) :
    tau w A g < (t : ℤ) ∨ (Simple w A ∧ ∃ d ∈ tops, degs w A = ↑d) := by
  rcases reduce h1 h0 hpos hw hg hd with h | ⟨hs, h3⟩
  · left
    have : ((U (m + 1) + U m : ℕ) : ℤ) < (t : ℤ) := by exact_mod_cast hlt
    linarith
  · obtain ⟨d, hdmem, hdd⟩ := class_mem_parts h3 hd (by omega)
    have htop' : (parts 14 3 (2 * (m + 2))).all
        (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t) = true := htop
    have hc : (tops.any (fun e => beqL e d) || ltO (getS T d) t) = true :=
      List.all_eq_true.mp htop' d hdmem
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · right
      obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hc
      have := beqL_eq _ _ hbe
      exact ⟨hs, e, he, by rw [this]; exact hdd⟩
    · left
      obtain ⟨s, hs', hst⟩ := ltO_true hc
      have t' := (hG (A.card + dsum w A) d s).2 hs' w A g hw hs hg le_rfl hdd
      have : (s : ℤ) < (t : ℤ) := by exact_mod_cast hst
      linarith

end DP

end A340708F

-- The degree table and the root bound restricted to 19, adapted from ajghergich.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d5e326dab61a8bd00825e02e10b638c80c49f68/proofs/oeis-a340708.R2.H4.lean#L2629-L3175 (via LTS Wiki)

namespace A340708F.DP.Gen
open Tab
def t0 : Tab := (n 4194337 (n 1 (n 4194337 (s 4194338 (s 4194340 (l 4194342))) (n 2 (s 4194339 (l 4194341)) (n 4194339 (s 4194340 (l 4194342)) (n 4 (l 4194341) (s 4194341 (s 4194343 (l 4194409))))))) (n 4194338 (n 4194338 (s 4194338 (s 4194340 (l 4194342))) (n 3 (s 4194339 (l 4194341)) (n 4194340 (l 4194340) (s 4194342 (l 4194408))))) (n 3 (n 4194339 (s 4194340 (l 4194406)) (n 4 (l 4194405) (s 4194341 (s 4194407 (l 12582953))))) (n 4194340 (n 4194340 (l 4194404) (s 4194406 (l 12582952))) (n 5 (s 4194405 (l 12582951)) (n 4194342 (l 12582950) (s 4194408 (l 4194346)))))))) (n 2 (n 2 (n 2 (s 4194339 (l 4194341)) (n 4194339 (s 4194340 (l 4194406)) (n 4 (l 4194405) (s 4194341 (s 4194407 (l 12583145)))))) (n 4194339 (n 3 (s 4194339 (l 4194405)) (n 4194340 (l 4194404) (s 4194406 (l 12583144)))) (n 4 (s 4194405 (l 12583143)) (n 4194341 (l 12583142) (s 4194407 (l 12582953)))))) (n 4194339 (n 3 (n 4194339 (s 4194404 (l 12583206)) (n 4 (l 12583205) (s 4194405 (s 12583143 (l 25165865))))) (n 4194340 (n 4194404 (l 12583204) (s 12583142 (l 25165864))) (n 5 (s 12583141 (l 25165863)) (n 4194406 (l 25165862) (s 12582952 (l 16777258)))))) (n 4 (n 4 (s 12583141 (l 25165863)) (n 4194405 (l 25165862) (s 12582951 (l 16777257)))) (n 4194341 (n 5 (l 25165861) (s 12582950 (s 16777256 (l 20971562)))) (n 6 (s 16777255 (l 20971561)) (n 4194407 (l 20971560) (s 4194345 (l 4194347)))))))))
def t1 : Tab := (n 4194338 (n 4194338 (n 4194338 (n 4194338 (s 4194338 (s 4194340 (l 4194406))) (n 3 (s 4194339 (l 4194405)) (n 4194340 (l 4194404) (s 4194406 (l 12583208))))) (n 3 (n 4194339 (s 4194404 (l 12583270)) (n 4 (l 12583269) (s 4194405 (s 12583207 (l 33554985))))) (n 4194340 (n 4194404 (l 12583268) (s 12583206 (l 33554984))) (n 5 (s 12583205 (l 33554983)) (n 4194406 (l 33554982) (s 12583144 (l 20971562))))))) (n 3 (n 4194339 (n 3 (s 4194403 (l 12583269)) (n 4194404 (l 12583268) (s 12583206 (l 33554984)))) (n 4 (s 12583205 (l 33554983)) (n 4194405 (l 33554982) (s 12583143 (l 25165865))))) (n 4194340 (n 4194404 (s 12583204 (l 33554982)) (n 5 (l 33554981) (s 12583142 (s 25165864 (l 33554474))))) (n 5 (s 12583141 (s 25165863 (l 33554473))) (n 4194406 (s 25165862 (l 33554472)) (n 7 (l 33554471) (s 12582952 (l 4194346)))))))) (n 3 (n 4194339 (n 3 (n 4194403 (s 12583268 (l 41943846)) (n 4 (l 41943845) (s 12583205 (s 33554983 (l 58721321))))) (n 4194404 (n 12583204 (l 41943844) (s 33554982 (l 58721320))) (n 5 (s 33554981 (l 58721319)) (n 12583142 (l 58721318) (s 25165864 (l 37748778)))))) (n 4 (n 4 (s 33554981 (l 58721319)) (n 12583141 (l 58721318) (s 25165863 (l 37748777)))) (n 4194405 (n 5 (l 58721317) (s 25165862 (s 37748776 (l 50331690)))) (n 6 (s 37748775 (l 50331689)) (n 12582951 (l 50331688) (s 16777257 (l 4194347))))))) (n 4194340 (n 4194404 (n 12583140 (s 33554980 (l 58721318)) (n 5 (l 58721317) (s 25165862 (s 37748776 (l 54525994))))) (n 5 (s 25165861 (s 37748775 (l 54525993))) (n 12582950 (s 37748774 (l 54525992)) (n 7 (l 54525991) (s 16777256 (l 20971562)))))) (n 5 (n 12582949 (s 37748774 (l 54525992)) (n 6 (l 54525991) (s 16777255 (l 20971561)))) (n 4194406 (n 16777254 (l 54525990) (l 20971560)) (n 7 (s 20971559 (l 25165865)) (n 4194344 (l 25165864) (s 4194346 (l 4194348)))))))))
def t2 : Tab := (n 2 (n 2 (n 2 (n 2 (s 4194339 (l 4194405)) (n 4194339 (s 4194404 (l 12583334)) (n 4 (l 12583333) (s 4194405 (s 12583271 (l 37749353)))))) (n 4194339 (n 3 (s 4194403 (l 12583333)) (n 4194404 (l 12583332) (s 12583270 (l 41943848)))) (n 4 (s 12583269 (l 41943847)) (n 4194405 (l 41943846) (s 12583207 (l 29360169)))))) (n 4194339 (n 3 (n 4194403 (s 12583332 (l 50332774)) (n 4 (l 50332773) (s 12583269 (s 41943847 (l 88081769))))) (n 4194404 (n 12583268 (l 50332772) (s 41943846 (l 88081768))) (n 5 (s 41943845 (l 88081767)) (n 12583206 (l 88081766) (s 33554984 (l 46137386)))))) (n 4 (n 4 (s 41943845 (l 88081767)) (n 12583205 (l 88081766) (s 33554983 (l 54525993)))) (n 4194405 (n 5 (l 88081765) (s 33554982 (s 54525992 (l 71303210)))) (n 6 (s 54525991 (l 71303209)) (n 12583143 (l 71303208) (s 20971561 (l 4194347)))))))) (n 4194339 (n 3 (n 4194403 (n 3 (s 12583331 (l 50332773)) (n 12583268 (l 50332772) (s 41943846 (l 88081960)))) (n 4 (s 41943845 (l 88081959)) (n 12583205 (l 88081958) (s 33554983 (l 58720297))))) (n 4194404 (n 12583204 (s 41943844 (l 88081958)) (n 5 (l 88081957) (s 33554982 (s 58720296 (l 83886122))))) (n 5 (s 33554981 (s 58720295 (l 83886121))) (n 12583142 (s 58720294 (l 83886120)) (n 7 (l 83886119) (s 25165864 (l 29360170))))))) (n 4 (n 4 (n 4 (l 88081957) (s 33554981 (s 58720295 (l 88080425)))) (n 12583141 (s 58720294 (l 88080424)) (n 6 (l 88080423) (s 25165863 (l 33554473))))) (n 4194405 (n 5 (s 58720293 (l 88080423)) (n 25165862 (l 88080422) (s 33554472 (l 41943082)))) (n 6 (s 33554471 (l 41943081)) (n 12582951 (l 41943080) (n 8 (l 50331689) (s 4194345 (s 4194347 (l 4194349))))))))))
def t3 : Tab := (n 4194339 (n 3 (n 4194403 (n 3 (n 12583267 (s 50332772 (l 125831462)) (n 4 (l 125831461) (s 41943845 (s 88081959 (l 171969385))))) (n 12583204 (n 41943844 (l 125831460) (s 88081958 (l 171969384))) (n 5 (s 88081957 (l 171969383)) (n 33554982 (l 171969382) (s 58721320 (l 92274730)))))) (n 4 (n 4 (s 88081957 (l 171969383)) (n 33554981 (l 171969382) (s 58721319 (l 104857641)))) (n 12583141 (n 5 (l 171969381) (s 58721318 (s 104857640 (l 142606378)))) (n 6 (s 104857639 (l 142606377)) (n 25165863 (l 142606376) (s 37748777 (l 41943083))))))) (n 4194404 (n 12583140 (n 33554980 (s 88081956 (l 171969382)) (n 5 (l 171969381) (s 58721318 (s 104857640 (l 150994986))))) (n 5 (s 58721317 (s 104857639 (l 150994985))) (n 25165862 (s 104857638 (l 150994984)) (n 7 (l 150994983) (s 37748776 (l 50331690)))))) (n 5 (n 25165861 (s 104857638 (l 150994984)) (n 6 (l 150994983) (s 37748775 (l 50331689)))) (n 12582950 (n 37748774 (l 150994982) (l 50331688)) (n 7 (s 50331687 (l 62914601)) (n 16777256 (l 62914600) (s 4194346 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (l 171969381) (s 58721317 (s 104857639 (l 155189289)))) (n 25165861 (s 104857638 (l 155189288)) (n 6 (l 155189287) (s 37748775 (l 54525993))))) (n 12582949 (n 5 (s 104857637 (l 155189287)) (n 37748774 (l 155189286) (l 54525992))) (n 6 (s 54525991 (l 71303209)) (n 16777255 (l 71303208) (n 8 (l 88080425) (s 20971561 (s 4194347 (l 4194349)))))))) (n 4194405 (n 5 (n 37748773 (l 155189286) (s 54525991 (l 75497513))) (n 16777254 (s 54525990 (l 75497512)) (n 7 (s 75497511 (l 96469033)) (n 20971560 (l 96469032) (s 25165866 (l 4194348)))))) (n 6 (n 6 (s 75497511 (l 100663337)) (n 20971559 (l 100663336) (s 25165865 (l 29360171)))) (n 4194343 (n 7 (l 100663335) (s 25165864 (l 29360170))) (n 8 (l 29360169) (s 4194345 (s 4194347 (l 4194349)))))))))
def t4 : Tab := (n 4194338 (n 4194338 (n 4194338 (n 4194338 (s 4194338 (s 4194404 (l 12583398))) (n 3 (s 4194403 (l 12583397)) (n 4194404 (l 12583396) (s 12583334 (l 46138216))))) (n 3 (n 4194403 (s 12583396 (l 58721766)) (n 4 (l 58721765) (s 12583333 (s 50332775 (l 104859241))))) (n 4194404 (n 12583332 (l 58721764) (s 50332774 (l 113248296))) (n 5 (s 50332773 (l 113248295)) (n 12583270 (l 113248294) (s 37749352 (l 54525994))))))) (n 3 (n 4194403 (n 3 (s 12583395 (l 58721765)) (n 12583332 (l 58721764) (s 50332774 (l 125831272)))) (n 4 (s 50332773 (l 125831271)) (n 12583269 (l 125831270) (s 41943847 (l 71303209))))) (n 4194404 (n 12583268 (s 50332772 (l 125831270)) (n 5 (l 125831269) (s 41943846 (s 79693096 (l 104857642))))) (n 5 (s 41943845 (s 79693095 (l 121634857))) (n 12583206 (s 79693094 (l 121634856)) (n 7 (l 121634855) (s 29360168 (l 37748778)))))))) (n 3 (n 4194403 (n 3 (n 12583331 (s 58721764 (l 171969894)) (n 4 (l 171969893) (s 50332773 (s 125831463 (l 230690281))))) (n 12583268 (n 50332772 (l 171969892) (s 125831462 (l 243273768))) (n 5 (s 125831461 (l 243273767)) (n 41943846 (l 243273766) (s 88081768 (l 113246250)))))) (n 4 (n 4 (s 125831461 (l 243273767)) (n 41943845 (l 243273766) (s 88081767 (l 138412073)))) (n 12583205 (n 5 (l 243273765) (s 88081766 (s 138412072 (l 188743722)))) (n 6 (s 138412071 (l 188743721)) (n 33554983 (l 188743720) (s 46137385 (l 54525995))))))) (n 4194404 (n 12583204 (n 41943844 (s 125831460 (l 243273766)) (n 5 (l 243273765) (s 88081766 (s 142607656 (l 197132330))))) (n 5 (s 88081765 (s 142607655 (l 205520937))) (n 33554982 (s 142607654 (l 205520936)) (n 7 (l 205520935) (s 54525992 (l 62914602)))))) (n 5 (n 33554981 (s 142607654 (l 209715240)) (n 6 (l 209715239) (s 54525991 (l 71303209)))) (n 12583142 (n 54525990 (l 209715238) (l 71303208)) (n 7 (s 71303207 (l 88080425)) (n 20971560 (l 88080424) (s 4194346 (l 4194348)))))))))
def t5 : Tab := (n 3 (n 4194403 (n 3 (n 12583267 (n 3 (s 58721763 (l 171969893)) (n 50332772 (l 171969892) (s 125831462 (l 255857000)))) (n 4 (s 125831461 (l 255856999)) (n 41943845 (l 255856998) (s 88081959 (l 146800681))))) (n 12583204 (n 41943844 (s 125831460 (l 255856998)) (n 5 (l 255856997) (s 88081958 (s 159386152 (l 218103850))))) (n 5 (s 88081957 (s 159386151 (l 239075369))) (n 33554982 (s 159386150 (l 239075368)) (n 7 (l 239075367) (s 58720296 (l 71303210))))))) (n 4 (n 4 (n 4 (l 255856997) (s 88081957 (s 159386151 (l 251658281)))) (n 33554981 (s 159386150 (l 251658280)) (n 6 (l 251658279) (s 58720295 (l 83886121))))) (n 12583141 (n 5 (s 159386149 (l 251658279)) (n 58720294 (l 251658278) (s 83886120 (l 109051946)))) (n 6 (s 83886119 (l 109051945)) (n 25165863 (l 109051944) (n 8 (l 134217769) (s 29360169 (s 4194347 (l 4194349))))))))) (n 4194404 (n 12583140 (n 33554980 (n 88081956 (l 255856996) (s 159386150 (l 255854888))) (n 5 (s 159386149 (l 255854887)) (n 58720294 (l 255854886) (s 88080424 (l 117440554))))) (n 5 (n 58720293 (l 255854886) (s 88080423 (l 121634857))) (n 25165862 (s 88080422 (l 121634856)) (n 7 (s 121634855 (l 155189289)) (n 33554472 (l 155189288) (s 37748778 (l 4194348))))))) (n 5 (n 25165861 (n 5 (l 255854885) (s 88080422 (l 125829160))) (n 6 (s 125829159 (l 167772201)) (n 33554471 (l 167772200) (s 41943081 (l 46137387))))) (n 12582950 (n 33554470 (s 125829158 (l 171966504)) (n 7 (l 171966503) (s 41943080 (l 50331690)))) (n 7 (s 41943079 (l 50331689)) (n 4194344 (l 50331688) (s 4194346 (l 4194348))))))))
def t6 : Tab := (n 4194403 (n 3 (n 12583203 (n 3 (n 50332771 (s 171969892 (l 377494886)) (n 4 (l 377494885) (s 125831461 (s 255857767 (l 482352745))))) (n 41943844 (n 125831460 (l 377494884) (s 255857766 (l 532685288))) (n 5 (s 255857765 (l 532685287)) (n 88081958 (l 532685286) (s 171969384 (l 234881066)))))) (n 4 (n 4 (s 255857765 (l 532685287)) (n 88081957 (l 532685286) (s 171969383 (l 281018409)))) (n 33554981 (n 5 (l 532685285) (s 171969382 (s 281018408 (l 385876010)))) (n 6 (s 281018407 (l 385876009)) (n 58721319 (l 385876008) (s 92274729 (l 109051947))))))) (n 12583140 (n 33554980 (n 88081956 (s 255857764 (l 532685286)) (n 5 (l 532685285) (s 171969382 (s 293606120 (l 406847530))))) (n 5 (s 171969381 (s 293606119 (l 444596265))) (n 58721318 (s 293606118 (l 444596264)) (n 7 (l 444596263) (s 104857640 (l 130023466)))))) (n 5 (n 58721317 (s 293606118 (l 457179176)) (n 6 (l 457179175) (s 104857639 (l 142606377)))) (n 25165862 (n 104857638 (l 457179174) (l 142606376)) (n 7 (s 142606375 (l 180355113)) (n 37748776 (l 180355112) (s 41943082 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (l 532685285) (s 171969381 (s 293606119 (l 465567785)))) (n 58721317 (s 293606118 (l 465567784)) (n 6 (l 465567783) (s 104857639 (l 150994985))))) (n 25165861 (n 5 (s 293606117 (l 465567783)) (n 104857638 (l 465567782) (l 150994984))) (n 6 (s 150994983 (l 201326633)) (n 37748775 (l 201326632) (n 8 (l 251658281) (s 50331689 (s 54525995 (l 4194349)))))))) (n 12582949 (n 5 (n 104857637 (l 465567782) (s 150994983 (l 209715241))) (n 37748774 (s 150994982 (l 209715240)) (n 7 (s 209715239 (l 272629801)) (n 50331688 (l 272629800) (s 62914602 (l 67108908)))))) (n 6 (n 6 (s 209715239 (l 281018409)) (n 50331687 (l 281018408) (s 62914601 (l 75497515)))) (n 16777255 (n 7 (l 281018407) (s 62914600 (l 75497514))) (n 8 (l 75497513) (s 4194345 (s 4194347 (l 4194349)))))))))
def t7 : Tab := (n 4194404 (n 12582948 (n 25165860 (n 58721316 (s 171969380 (s 293606118 (l 469770088))) (n 5 (s 293606117 (l 469770087)) (n 104857638 (l 469770086) (l 155189288)))) (n 5 (n 104857637 (l 469770086) (s 155189287 (l 218103849))) (n 37748774 (s 155189286 (l 218103848)) (n 7 (s 218103847 (l 285212713)) (n 54525992 (l 285212712) (s 67108906 (l 71303212))))))) (n 5 (n 37748773 (n 5 (l 469770085) (s 155189286 (l 222298152))) (n 6 (s 222298151 (l 301989929)) (n 54525991 (l 301989928) (s 71303209 (l 83886123))))) (n 16777254 (n 54525990 (s 222298150 (l 306184232)) (n 7 (l 306184231) (s 71303208 (l 88080426)))) (n 7 (s 71303207 (l 88080425)) (n 20971560 (l 88080424) (s 4194346 (l 4194348))))))) (n 5 (n 16777253 (n 5 (s 155189285 (s 226492455 (l 310378537))) (n 54525990 (s 226492454 (l 314572840)) (n 7 (l 314572839) (s 75497512 (l 92274730))))) (n 6 (n 6 (l 318767143) (s 75497511 (l 96469033))) (n 20971559 (l 96469032) (s 25165865 (l 4194347))))) (n 4194342 (n 20971558 (n 75497510 (l 322961446) (l 100663336)) (n 7 (l 100663335) (s 25165864 (l 29360170)))) (n 7 (n 25165863 (l 130023464) (s 29360169 (l 33554475))) (n 4194344 (s 29360168 (l 33554474)) (s 4194346 (s 4194348 (l 4194350))))))))
def t8 : Tab := (n 2 (n 2 (n 2 (n 2 (s 4194403 (l 12583461)) (n 4194403 (s 12583460 (l 67110822)) (n 4 (l 67110821) (s 12583397 (s 54527143 (l 113247977)))))) (n 4194403 (n 3 (s 12583459 (l 67110821)) (n 12583396 (l 67110820) (s 58721766 (l 146803112)))) (n 4 (s 58721765 (l 155192423)) (n 12583333 (l 155192422) (s 46138215 (l 79691817)))))) (n 4194403 (n 3 (n 12583395 (s 67110820 (l 226497318)) (n 4 (l 226497317) (s 58721765 (s 171969703 (l 281022697))))) (n 12583332 (n 58721764 (l 226497316) (s 171969702 (l 343938472))) (n 5 (s 171969701 (l 343938471)) (n 50332774 (l 343938470) (s 104859240 (l 138412074)))))) (n 4 (n 4 (s 171969701 (l 348132839)) (n 50332773 (l 348132838) (s 113248295 (l 171966505)))) (n 12583269 (n 5 (l 348132837) (s 113248294 (s 188746792 (l 239075370)))) (n 6 (s 188746791 (l 272629801)) (n 37749351 (l 272629800) (s 54525993 (l 71303211)))))))) (n 4194403 (n 3 (n 12583331 (n 3 (s 67110819 (l 226497317)) (n 58721764 (l 226497316) (s 171969894 (l 352327208)))) (n 4 (s 171969893 (l 364910887)) (n 50332773 (l 364910886) (s 125831271 (l 180355113))))) (n 12583268 (n 50332772 (s 171969892 (l 364910886)) (n 5 (l 364910885) (s 125831270 (s 222301544 (l 272629802))))) (n 5 (s 125831269 (s 222301543 (l 322961449))) (n 41943846 (s 222301542 (l 322961448)) (n 7 (l 322961447) (s 71303208 (l 88080426))))))) (n 4 (n 4 (n 4 (l 364910885) (s 125831269 (s 226495911 (l 327155753)))) (n 41943845 (s 226495910 (l 343937320)) (n 6 (l 343937319) (s 79693095 (l 104857641))))) (n 12583205 (n 5 (s 226495909 (l 348131623)) (n 79693094 (l 348131622) (s 121634856 (l 138412074)))) (n 6 (s 121634855 (l 155189289)) (n 29360167 (l 155189288) (n 8 (l 188743721) (s 37748777 (s 4194347 (l 4194349))))))))))
def t9 : Tab := (n 4194403 (n 3 (n 12583267 (n 3 (n 58721763 (s 226497316 (l 545270438)) (n 4 (l 545270437) (s 171969893 (s 377494119 (l 603989097))))) (n 50332772 (n 171969892 (l 545270436) (s 377494118 (l 692071720))) (n 5 (s 377494117 (l 692071719)) (n 125831462 (l 692071718) (s 230690280 (l 289407018)))))) (n 4 (n 4 (s 377494117 (l 713043815)) (n 125831461 (l 713043814) (s 243273767 (l 360710185)))) (n 41943845 (n 5 (l 713043813) (s 243273766 (s 381687848 (l 507510826)))) (n 6 (s 381687847 (l 541065257)) (n 88081767 (l 541065256) (s 113246249 (l 138412075))))))) (n 12583204 (n 41943844 (n 125831460 (s 377494116 (l 713043814)) (n 5 (l 713043813) (s 243273766 (s 406853864 (l 520093738))))) (n 5 (s 243273765 (s 406853863 (l 591396905))) (n 88081766 (s 406853862 (l 591396904)) (n 7 (l 591396903) (s 138412072 (l 163577898)))))) (n 5 (n 88081765 (s 406853862 (l 603985192)) (n 6 (l 603985191) (s 138412071 (l 188743721)))) (n 33554982 (n 138412070 (l 603985190) (l 188743720)) (n 7 (s 188743719 (l 239075369)) (n 46137384 (l 239075368) (s 54525994 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (l 713043813) (s 243273765 (s 411048231 (l 612368425)))) (n 88081765 (s 411048230 (l 620764904)) (n 6 (l 620764903) (s 142607655 (l 197132329))))) (n 33554981 (n 5 (s 411048229 (l 624959207)) (n 142607654 (l 624959206) (l 205520936))) (n 6 (s 205520935 (l 272629801)) (n 54525991 (l 272629800) (n 8 (l 339738665) (s 62914601 (s 71303211 (l 4194349)))))))) (n 12583141 (n 5 (n 142607653 (l 629153510) (s 209715239 (l 281018409))) (n 54525990 (s 209715238 (l 289407016)) (n 7 (s 289407015 (l 373293097)) (n 71303208 (l 373293096) (s 79691818 (l 88080428)))))) (n 6 (n 6 (s 293601319 (l 381681705)) (n 71303207 (l 390070312) (s 88080425 (l 96469035)))) (n 20971559 (n 7 (l 394264615) (s 88080424 (l 104857642))) (n 8 (l 104857641) (s 4194345 (s 4194347 (l 4194349)))))))))
def t10 : Tab := (n 4194403 (n 3 (n 12583203 (n 3 (n 50332771 (n 3 (s 226497315 (l 545270437)) (n 171969892 (l 545270436) (s 377494886 (l 734015400)))) (n 4 (s 377494885 (l 784348711)) (n 125831461 (l 784348710) (s 255856999 (l 381681705))))) (n 41943844 (n 125831460 (s 377494884 (l 784348710)) (n 5 (l 784348709) (s 255856998 (s 440409064 (l 574619690))))) (n 5 (s 255856997 (s 440409063 (l 645922857))) (n 88081958 (s 440409062 (l 645922856)) (n 7 (l 645922855) (s 146800680 (l 180355114))))))) (n 4 (n 4 (n 4 (l 784348709) (s 255856997 (s 461381159 (l 683671593)))) (n 88081957 (s 461381158 (l 721431848)) (n 6 (l 721431847) (s 159386151 (l 218103849))))) (n 33554981 (n 5 (s 461381157 (l 742403367)) (n 159386150 (l 742403366) (s 239075368 (l 293601322)))) (n 6 (s 239075367 (l 314572841)) (n 58720295 (l 314572840) (n 8 (l 390070313) (s 71303209 (s 79691819 (l 4194349))))))))) (n 12583140 (n 33554980 (n 88081956 (n 255856996 (l 784348708) (s 461381158 (l 754986600))) (n 5 (s 461381157 (l 754986599)) (n 159386150 (l 754986598) (s 251658280 (l 310378538))))) (n 5 (n 159386149 (l 754986598) (s 251658279 (l 343932969))) (n 58720294 (s 251658278 (l 343932968)) (n 7 (s 343932967 (l 444596265)) (n 83886120 (l 444596264) (s 96469034 (l 104857644))))))) (n 5 (n 58720293 (n 5 (l 754986597) (s 251658278 (l 356515880))) (n 6 (s 356515879 (l 473956393)) (n 83886119 (l 473956392) (s 109051945 (l 121634859))))) (n 25165862 (n 83886118 (s 356515878 (l 486539304)) (n 7 (l 486539303) (s 109051944 (l 134217770)))) (n 7 (s 109051943 (l 134217769)) (n 29360168 (l 134217768) (s 4194346 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 461381157 (l 759181863)) (n 159386149 (l 759181862) (s 255854887 (l 364904489)))) (n 58720293 (n 5 (l 759181861) (s 255854886 (l 369098792))) (n 6 (s 369098791 (l 494927913)) (n 88080423 (l 494927912) (s 117440553 (l 130023467)))))) (n 25165861 (n 5 (s 255854885 (s 373293095 (l 515899433))) (n 88080422 (s 373293094 (l 520093736)) (n 7 (l 520093735) (s 121634856 (l 150994986))))) (n 6 (n 6 (l 524288039) (s 121634855 (l 155189289))) (n 33554471 (l 155189288) (n 8 (l 188743721) (s 37748777 (s 4194347 (l 4194349)))))))) (n 12582949 (n 5 (n 88080421 (s 377487398 (l 532676648)) (n 6 (l 536870951) (s 125829159 (l 163577897)))) (n 33554470 (n 125829158 (l 541065254) (l 167772200)) (n 7 (s 167772199 (l 209715241)) (n 41943080 (l 209715240) (s 46137386 (l 4194348)))))) (n 6 (n 6 (s 171966503 (l 218103849)) (n 41943079 (l 222298152) (s 50331689 (l 54525995)))) (n 4194343 (n 7 (l 226492455) (s 50331688 (l 58720298))) (n 8 (l 58720297) (s 4194345 (s 4194347 (l 4194349)))))))))
def t11 : Tab := (n 12583139 (n 3 (n 41943843 (n 3 (n 171969891 (s 545270436 (l 1207985254)) (n 4 (l 1207985253) (s 377494885 (s 834681319 (l 1308643433))))) (n 125831460 (n 377494884 (l 1207985252) (s 834681318 (l 1480613736))) (n 5 (s 834681317 (l 1480613735)) (n 255857766 (l 1480613734) (s 482352744 (l 612368426)))))) (n 4 (n 4 (s 834681317 (l 1539337255)) (n 255857765 (l 1539337254) (s 532685287 (l 746586153)))) (n 88081957 (n 5 (l 1539337253) (s 532685286 (s 801124712 (l 1027604522)))) (n 6 (s 801124711 (l 1111490601)) (n 171969383 (l 1111490600) (s 234881065 (l 285212715))))))) (n 33554980 (n 88081956 (n 255857764 (s 834681316 (l 1539337254)) (n 5 (l 1539337253) (s 532685286 (s 847263272 (l 1086324778))))) (n 5 (s 532685285 (s 847263271 (l 1249902633))) (n 171969382 (s 847263270 (l 1249902632)) (n 7 (l 1249902631) (s 281018408 (l 343932970)))))) (n 5 (n 171969381 (s 847263270 (l 1291866408)) (n 6 (l 1291866407) (s 281018407 (l 385876009)))) (n 58721318 (n 281018406 (l 1291866406) (l 385876008)) (n 7 (s 385876007 (l 499122217)) (n 92274728 (l 499122216) (s 109051946 (l 117440556)))))))) (n 4 (n 4 (n 4 (n 4 (l 1539337253) (s 532685285 (s 885012903 (l 1312817193)))) (n 171969381 (s 885012902 (l 1371559016)) (n 6 (l 1371559015) (s 293606119 (l 406847529))))) (n 58721317 (n 5 (s 885012901 (l 1409307751)) (n 293606118 (l 1409307750) (l 444596264))) (n 6 (s 444596263 (l 587202601)) (n 104857639 (l 587202600) (n 8 (l 738197545) (s 130023465 (s 146800683 (l 155189293)))))))) (n 25165861 (n 5 (n 293606117 (l 1421890662) (s 457179175 (l 608174121))) (n 104857638 (s 457179174 (l 620757032)) (n 7 (s 620757031 (l 801112105)) (n 142606376 (l 801112104) (s 167772202 (l 184549420)))))) (n 6 (n 6 (s 633339943 (l 822083625)) (n 142606375 (l 834666536) (s 180355113 (l 205520939)))) (n 37748775 (n 7 (l 847249447) (s 180355112 (l 218103850))) (n 8 (l 218103849) (s 41943081 (s 4194347 (l 4194349)))))))))
def t12 : Tab := (n 12582948 (n 25165860 (n 58721316 (n 171969380 (s 532685284 (s 885012902 (l 1430280744))) (n 5 (s 885012901 (l 1430280743)) (n 293606118 (l 1430280742) (l 465567784)))) (n 5 (n 293606117 (l 1430280742) (s 465567783 (l 641728553))) (n 104857638 (s 465567782 (l 641728552)) (n 7 (s 641728551 (l 834666537)) (n 150994984 (l 834666536) (s 180355114 (l 197132332))))))) (n 5 (n 104857637 (n 5 (l 1430280741) (s 465567782 (l 662700072))) (n 6 (s 662700071 (l 889192489)) (n 150994983 (l 889192488) (s 201326633 (l 230686763))))) (n 37748774 (n 150994982 (s 662700070 (l 910164008)) (n 7 (l 910164007) (s 201326632 (l 251658282)))) (n 7 (s 201326631 (l 251658281)) (n 50331688 (l 251658280) (s 54525994 (l 4194348))))))) (n 5 (n 37748773 (n 5 (s 465567781 (s 671088679 (l 922746921))) (n 150994982 (s 671088678 (l 931135528)) (n 7 (l 931135527) (s 209715240 (l 264241194))))) (n 6 (n 6 (l 939524135) (s 209715239 (l 272629801))) (n 50331687 (l 272629800) (s 62914601 (l 67108907))))) (n 16777254 (n 50331686 (n 209715238 (l 947912742) (l 281018408)) (n 7 (l 281018407) (s 62914600 (l 75497514)))) (n 7 (n 62914599 (l 364904488) (s 75497513 (l 88080427))) (n 4194344 (s 75497512 (l 88080426)) (s 4194346 (s 4194348 (l 4194350))))))))
def t13 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (s 885012901 (l 1493197223)) (n 293606117 (l 1493197222) (s 469770087 (l 675282985)))) (n 104857637 (n 5 (l 1493197221) (s 469770086 (l 738197544))) (n 6 (s 738197543 (l 981467177)) (n 155189287 (l 981467176) (s 213909545 (l 247463979)))))) (n 37748773 (n 5 (s 469770085 (s 742391847 (l 1015021609))) (n 155189286 (s 742391846 (l 1019215912)) (n 7 (l 1019215911) (s 218103848 (l 281018410))))) (n 6 (n 6 (l 1023410215) (s 218103847 (l 285212713))) (n 54525991 (l 285212712) (s 67108905 (l 71303211)))))) (n 16777253 (n 5 (n 155189285 (s 746586150 (l 1035993128)) (n 6 (l 1040187431) (s 222298151 (l 297795625)))) (n 54525990 (n 222298150 (l 1044381734) (l 301989928)) (n 7 (l 301989927) (s 71303208 (l 83886122))))) (n 6 (n 6 (l 306184231) (n 71303207 (l 402653224) (s 88080425 (l 100663339)))) (n 20971559 (n 7 (l 406847527) (s 88080424 (l 104857642))) (n 8 (l 104857641) (s 4194345 (s 4194347 (l 4194349)))))))) (n 4194341 (n 5 (n 54525989 (n 5 (s 750780453 (l 1052770343)) (n 226492454 (l 1056964646) (l 310378536))) (n 6 (l 314572839) (n 75497511 (l 415236136) (s 92274729 (l 104857643))))) (n 20971558 (n 75497510 (s 318767142 (l 423624744)) (n 7 (l 427819047) (s 96469032 (l 113246250)))) (n 7 (n 96469031 (l 557842472) (s 117440553 (l 134217771))) (n 25165864 (s 117440552 (l 138412074)) (s 4194346 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 436207655) (n 100663335 (l 570425384) (s 121634857 (l 138412075)))) (n 25165863 (n 7 (l 578813991) (s 125829160 (l 146800682))) (n 8 (l 150994985) (s 29360169 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (s 130023463 (l 155189289)) (n 29360168 (l 159383592) (s 33554474 (l 4194348)))) (n 8 (s 33554473 (l 37748779)) (n 4194345 (l 37748778) (s 4194347 (s 4194349 (l 4194351)))))))))
def t14 : Tab := (n 4194402 (n 4194402 (n 4194402 (n 4194402 (s 4194402 (s 12583524 (l 71305190))) (n 3 (s 12583523 (l 75499941)) (n 12583460 (l 75499940) (s 62916134 (l 155191848))))) (n 3 (n 12583459 (s 75499940 (l 289413606)) (n 4 (l 289413605) (s 67110821 (s 197135911 (l 322966377))))) (n 12583396 (n 67110820 (l 289413604) (s 205525542 (l 415242728))) (n 5 (s 205525541 (l 419438695)) (n 54527142 (l 419438694) (s 113247976 (l 155189290))))))) (n 3 (n 12583395 (n 3 (s 75499939 (l 289413797)) (n 67110820 (l 289413796) (s 226497126 (l 423631464)))) (n 4 (s 226497125 (l 511713831)) (n 58721765 (l 511713830) (s 146803111 (l 213909545))))) (n 12583332 (n 58721764 (s 226497124 (l 515908198)) (n 5 (l 515908197) (s 155192422 (s 272633960 (l 339738666))))) (n 5 (s 155192421 (s 285217831 (l 406847529))) (n 46138214 (s 285217830 (l 440409128)) (n 7 (l 440409127) (s 79691816 (l 104857642)))))))) (n 3 (n 12583331 (n 3 (n 67110819 (s 289413796 (l 767572646)) (n 4 (l 767572645) (s 226497317 (s 520102567 (l 742403177))))) (n 58721764 (n 226497316 (l 767572644) (s 532686438 (l 935344424))) (n 5 (s 532686437 (l 935346471)) (n 171969702 (l 935346470) (s 281022696 (l 356515882)))))) (n 4 (n 4 (s 532686437 (l 1006649831)) (n 171969701 (l 1006649830) (s 343938471 (l 448790569)))) (n 50332773 (n 5 (l 1006649829) (s 343938470 (s 541073512 (l 641728554)))) (n 6 (s 541073511 (l 742391849)) (n 104859239 (l 742391848) (s 138412073 (l 171966507))))))) (n 12583268 (n 50332772 (n 171969700 (s 532686436 (l 1010844198)) (n 5 (l 1010844197) (s 348132838 (s 532684968 (l 650117162))))) (n 5 (s 348132837 (s 566239719 (l 780140585))) (n 113248294 (s 566239718 (l 813706536)) (n 7 (l 813706535) (s 171966504 (l 205520938)))))) (n 5 (n 113248293 (s 570434022 (l 817900904)) (n 6 (l 838872423) (s 188746791 (l 239075369)))) (n 37749350 (n 188746790 (l 838872422) (l 272629800)) (n 7 (s 272629799 (l 339738665)) (n 54525992 (l 339738664) (s 71303210 (l 4194348)))))))))
def t15 : Tab := (n 3 (n 12583267 (n 3 (n 58721763 (n 3 (s 289413795 (l 767573413)) (n 226497316 (l 767573412) (s 545269670 (l 952121960)))) (n 4 (s 545269669 (l 1065371495)) (n 171969893 (l 1065371494) (s 352327207 (l 465567785))))) (n 50332772 (n 171969892 (s 545269668 (l 1086343590)) (n 5 (l 1086343589) (s 364910886 (s 587211560 (l 717226026))))) (n 5 (s 364910885 (s 599795751 (l 864026665))) (n 125831270 (s 599795750 (l 893401128)) (n 7 (l 893401127) (s 180355112 (l 222298154))))))) (n 4 (n 4 (n 4 (l 1086343589) (s 364910885 (s 645933287 (l 872415273)))) (n 125831269 (s 645933286 (l 994065384)) (n 6 (l 994065383) (s 222301543 (l 272629801))))) (n 41943845 (n 5 (s 645933285 (l 1006648487)) (n 222301542 (l 1006648486) (s 322961448 (l 373293098)))) (n 6 (s 322961447 (l 423624745)) (n 71303207 (l 423624744) (n 8 (l 524288041) (s 88080425 (s 104857643 (l 4194349))))))))) (n 12583204 (n 41943844 (n 125831268 (n 364910884 (l 1086343588) (s 650127654 (l 1010842920))) (n 5 (s 650127653 (l 1027620327)) (n 226495910 (l 1027620326) (s 327155752 (l 390070314))))) (n 5 (n 226495909 (l 1031814630) (s 343937319 (l 457179177))) (n 79693094 (s 343937318 (l 473956392)) (n 7 (s 473956391 (l 608174121)) (n 104857640 (l 608174120) (s 121634858 (l 138412076))))))) (n 5 (n 79693093 (n 5 (l 1036008933) (s 348131622 (l 478150696))) (n 6 (s 494927911 (l 641728553)) (n 121634855 (l 658505768) (s 138412073 (l 155189291))))) (n 29360166 (n 121634854 (s 499122214 (l 662700072)) (n 7 (l 679477287) (s 155189288 (l 171966506)))) (n 7 (s 155189287 (l 188743721)) (n 37748776 (l 188743720) (s 4194346 (l 4194348))))))))
def t16 : Tab := (n 12583203 (n 3 (n 50332771 (n 3 (n 226497315 (s 767573412 (l 1749057958)) (n 4 (l 1749057957) (s 545270437 (s 1107315175 (l 1598054633))))) (n 171969892 (n 545270436 (l 1749057956) (s 1157649254 (l 1954576936))) (n 5 (s 1157649253 (l 2009106727)) (n 377494118 (l 2009106726) (s 603989096 (l 759169066)))))) (n 4 (n 4 (s 1157649253 (l 2155908583)) (n 377494117 (l 2155908582) (s 692071719 (l 947912745)))) (n 125831461 (n 5 (l 2155908581) (s 692071718 (s 1077953064 (l 1367343146)))) (n 6 (s 1077953063 (l 1480589353)) (n 230690279 (l 1480589352) (s 289407017 (l 356515883))))))) (n 41943844 (n 125831460 (n 377494116 (s 1157649252 (l 2193658214)) (n 5 (l 2193658213) (s 713043814 (s 1115702376 (l 1388314666))))) (n 5 (s 713043813 (s 1161841447 (l 1614807081))) (n 243273766 (s 1161841446 (l 1690331432)) (n 7 (l 1690331431) (s 360710184 (l 432013354)))))) (n 5 (n 243273765 (s 1199590182 (l 1765829480)) (n 6 (l 1799383911) (s 381687847 (l 507510825)))) (n 88081766 (n 381687846 (l 1799383910) (l 541065256)) (n 7 (s 541065255 (l 692060201)) (n 113246248 (l 692060200) (s 138412074 (l 155189292)))))))) (n 4 (n 4 (n 4 (n 4 (l 2193658213) (s 713043813 (s 1212173415 (l 1665138729)))) (n 243273765 (s 1212173414 (l 1849716648)) (n 6 (l 1849716647) (s 406853863 (l 520093737))))) (n 88081765 (n 5 (s 1212173413 (l 1870688487)) (n 406853862 (l 1870688486) (l 591396904))) (n 6 (s 591396903 (l 775946281)) (n 138412071 (l 775946280) (n 8 (l 977272873) (s 163577897 (s 188743723 (l 205520941)))))))) (n 33554981 (n 5 (n 406853861 (l 1883271398) (s 603985191 (l 801112105))) (n 138412070 (s 603985190 (l 826277928)) (n 7 (s 826277927 (l 1061158953)) (n 188743720 (l 1061158952) (s 213909546 (l 239075372)))))) (n 6 (n 6 (s 838860839 (l 1086324777)) (n 188743719 (l 1111490600) (s 239075369 (l 264241195)))) (n 46137383 (n 7 (l 1124073511) (s 239075368 (l 289407018))) (n 8 (l 289407017) (s 54525993 (s 4194347 (l 4194349)))))))))
def t17 : Tab := (n 12583140 (n 33554980 (n 88081764 (n 243273764 (s 713043812 (s 1216368678 (l 1891660328))) (n 5 (s 1216368677 (l 1954577703)) (n 411048230 (l 1954577702) (l 612368424)))) (n 5 (n 411048229 (l 1962966310) (s 620764903 (l 851443753))) (n 142607654 (s 620764902 (l 859832360)) (n 7 (s 859832359 (l 1111490601)) (n 197132328 (l 1111490600) (s 230686762 (l 255852588))))))) (n 5 (n 142607653 (n 5 (l 1967160613) (s 624959206 (l 880803880))) (n 6 (s 889192487 (l 1186988073)) (n 205520935 (l 1195376680) (s 264241193 (l 297795627))))) (n 54525990 (n 205520934 (s 893386790 (l 1216348200)) (n 7 (l 1224736807) (s 272629800 (l 331350058)))) (n 7 (s 272629799 (l 339738665)) (n 62914600 (l 339738664) (s 71303210 (l 4194348))))))) (n 5 (n 54525989 (n 5 (s 629153509 (s 905977703 (l 1224736809))) (n 209715238 (s 910172006 (l 1249902632)) (n 7 (l 1258291239) (s 281018408 (l 348127274))))) (n 6 (n 6 (l 1275068455) (s 289407015 (l 364904489))) (n 71303207 (l 373293096) (s 79691817 (l 88080427))))) (n 20971558 (n 71303206 (n 293601318 (l 1287651366) (l 381681704)) (n 7 (l 390070311) (s 88080424 (l 96469034)))) (n 7 (n 88080423 (l 499122216) (s 104857641 (l 113246251))) (n 4194344 (s 104857640 (l 121634858)) (s 4194346 (s 4194348 (l 4194350))))))))
def t18 : Tab := (n 12583139 (n 3 (n 41943843 (n 3 (n 171969891 (n 3 (s 767573411 (l 1749061349)) (n 545270436 (l 1749061348) (s 1207981862 (l 2038464488)))) (n 4 (s 1207981861 (l 2306906407)) (n 377494885 (l 2306906406) (s 734015399 (l 1019215913))))) (n 125831460 (n 377494884 (s 1207981860 (l 2369824230)) (n 5 (l 2369824229) (s 784348710 (s 1224755880 (l 1518338090))))) (n 5 (s 784348709 (s 1287672615 (l 1753219113))) (n 255856998 (s 1287672614 (l 1858106216)) (n 7 (l 1858106215) (s 381681704 (l 465567786))))))) (n 4 (n 4 (n 4 (l 2369824229) (s 784348709 (s 1375754215 (l 1828716585)))) (n 255856997 (s 1375754214 (l 2046853224)) (n 6 (l 2046853223) (s 440409063 (l 574619689))))) (n 88081957 (n 5 (s 1375754213 (l 2118158119)) (n 440409062 (l 2118158118) (s 645922856 (l 796917802)))) (n 6 (s 645922855 (l 855638057)) (n 146800679 (l 855638056) (n 8 (l 1082130473) (s 180355113 (s 213909547 (l 230686765))))))))) (n 33554980 (n 88081956 (n 255856996 (n 784348708 (l 2369824228) (s 1413503846 (l 2155906088))) (n 5 (s 1413503845 (l 2231406055)) (n 461381158 (l 2231406054) (s 683671592 (l 826277930))))) (n 5 (n 461381157 (l 2290126310) (s 721431847 (l 935329833))) (n 159386150 (s 721431846 (l 1010827304)) (n 7 (s 1010827303 (l 1296039977)) (n 218103848 (l 1296039976) (s 255852586 (l 289407020))))))) (n 5 (n 159386149 (n 5 (l 2290126309) (s 742403366 (l 1048576040))) (n 6 (s 1069547559 (l 1375731753)) (n 239075367 (l 1396703272) (s 293601321 (l 331350059))))) (n 58720294 (n 239075366 (s 1069547558 (l 1434452008)) (n 7 (l 1455423527) (s 314572840 (l 369098794)))) (n 7 (s 314572839 (l 390070313)) (n 71303208 (l 390070312) (s 79691818 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 1413503845 (l 2311099303)) (n 461381157 (l 2311099302) (s 754986599 (l 989855785)))) (n 159386149 (n 5 (l 2311099301) (s 754986598 (l 1098907688))) (n 6 (s 1098907687 (l 1451229225)) (n 251658279 (l 1451229224) (s 310378537 (l 356515883)))))) (n 58720293 (n 5 (s 754986597 (s 1119889255 (l 1505755177))) (n 251658278 (s 1119889254 (l 1539309608)) (n 7 (l 1539309607) (s 343932968 (l 411041834))))) (n 6 (n 6 (l 1560281127) (s 343932967 (l 444596265))) (n 83886119 (l 444596264) (n 8 (l 545259561) (s 96469033 (s 104857643 (l 4194349)))))))) (n 25165861 (n 5 (n 251658277 (s 1132472166 (l 1577058344)) (n 6 (l 1589641255) (s 356515879 (l 461373481)))) (n 83886118 (n 356515878 (l 1602224166) (l 473956392)) (n 7 (s 473956391 (l 599785513)) (n 109051944 (l 599785512) (s 121634858 (l 130023468)))))) (n 6 (n 6 (s 486539303 (l 616562729)) (n 109051943 (l 629145640) (s 134217769 (l 146800683)))) (n 29360167 (n 7 (l 641728551) (s 134217768 (l 159383594))) (n 8 (l 159383593) (s 4194345 (s 4194347 (l 4194349)))))))))
def t19 : Tab := (n 12582948 (n 25165860 (n 58720292 (n 159386148 (n 461381156 (s 1413503844 (l 2374015782)) (n 5 (l 2374015781) (s 759181862 (l 1140850728)))) (n 5 (s 759181861 (s 1203784487 (l 1585446953))) (n 255854886 (s 1203784486 (l 1694498856)) (n 7 (l 1694498855) (s 364904488 (l 436207658)))))) (n 5 (n 255854885 (s 1207978790 (l 1749024808)) (n 6 (l 1753219111) (s 369098791 (l 490733609)))) (n 88080422 (n 369098790 (l 1753219110) (l 494927912)) (n 7 (s 494927911 (l 629145641)) (n 117440552 (l 629145640) (s 130023466 (l 138412076))))))) (n 5 (n 88080421 (n 5 (s 1212173093 (l 1778400615)) (n 373293094 (l 1782594918) (l 515899432))) (n 6 (s 520093735 (l 675282985)) (n 121634855 (l 679477288) (s 150994985 (l 163577899))))) (n 33554470 (n 121634854 (s 524288038 (l 700448808)) (n 7 (l 704643111) (s 155189288 (l 184549418)))) (n 7 (n 155189287 (l 918552616) (s 188743721 (l 218103851))) (n 37748776 (s 188743720 (l 222298154)) (s 4194346 (s 4194348 (l 4194350)))))))) (n 5 (n 33554469 (n 5 (n 377487397 (l 1795177830) (s 532676647 (l 704643113))) (n 125829158 (s 536870950 (l 721420328)) (n 7 (l 725614631) (s 163577896 (l 192938026))))) (n 6 (n 6 (l 738197543) (n 167772199 (l 968884264) (s 205520937 (l 234881067)))) (n 41943079 (n 7 (l 981467175) (s 209715240 (l 247463978))) (n 8 (l 251658281) (s 46137385 (s 4194347 (l 4194349))))))) (n 4194342 (n 41943078 (n 171966502 (s 750780454 (l 989855784)) (n 7 (l 1002438695) (s 218103848 (l 255852586)))) (n 7 (s 222298151 (l 268435497)) (n 50331688 (l 272629800) (s 54525994 (l 4194348))))) (n 7 (n 50331687 (l 281018408) (s 58720297 (l 62914603))) (n 4194344 (s 58720296 (l 67108906)) (n 9 (l 67108905) (s 4194346 (s 4194348 (l 4194350)))))))))
def t20 : Tab := (n 33554979 (n 3 (n 125831459 (n 3 (n 545270435 (s 1749061348 (l 4081136294)) (n 4 (l 4081136293) (s 1207985253 (s 2432737319 (l 3493909865))))) (n 377494884 (n 1207985252 (l 4081136292) (s 2655040550 (l 4169205160))) (n 5 (s 2655040549 (l 4370538343)) (n 834681318 (l 4370538342) (s 1308643432 (l 1627389994)))))) (n 4 (n 4 (s 2655040549 (l 4622200807)) (n 834681317 (l 4622200806) (s 1480613735 (l 1996488745)))) (n 255857765 (n 5 (l 4622200805) (s 1480613734 (s 2223016488 (l 2776629290)))) (n 6 (s 2223016487 (l 3061841961)) (n 482352743 (l 3061841960) (s 612368425 (l 746586155))))))) (n 88081956 (n 255857764 (n 834681316 (s 2655040548 (l 4836114470)) (n 5 (l 4836114469) (s 1539337254 (s 2382402152 (l 2910847018))))) (n 5 (s 1539337253 (s 2558566951 (l 3401580585))) (n 532685286 (s 2558566950 (l 3632323944)) (n 7 (l 3632323943) (s 746586152 (l 914358314)))))) (n 5 (n 532685285 (s 2642453030 (l 3745573992)) (n 6 (l 3829460071) (s 801124711 (l 1027604521)))) (n 171969382 (n 801124710 (l 3829460070) (l 1111490600)) (n 7 (s 1111490599 (l 1434452009)) (n 234881064 (l 1434452008) (s 285212714 (l 327155756)))))))) (n 4 (n 4 (n 4 (n 4 (l 4836114469) (s 1539337253 (s 2722146663 (l 3539992617)))) (n 532685285 (s 2722146662 (l 3967873064)) (n 6 (l 3967873063) (s 847263271 (l 1086324777))))) (n 171969381 (n 5 (s 2722146661 (l 4089512679)) (n 847263270 (l 4089512678) (l 1249902632))) (n 6 (s 1249902631 (l 1644167209)) (n 281018407 (l 1644167208) (n 8 (l 2080374825) (s 343932969 (s 398458923 (l 440401965)))))))) (n 58721317 (n 5 (n 847263269 (l 4202758886) (s 1291866407 (l 1702887465))) (n 281018406 (s 1291866406 (l 1816133672)) (n 7 (s 1816133671 (l 2323644457)) (n 385876008 (l 2323644456) (s 457179178 (l 511705132)))))) (n 6 (n 6 (s 1858076711 (l 2382364713)) (n 385876007 (l 2424307752) (s 499122217 (l 570425387)))) (n 92274727 (n 7 (l 2466250791) (s 499122216 (l 612368426))) (n 8 (l 612368425) (s 109051945 (s 117440555 (l 4194349)))))))))
def t21 : Tab := (n 25165860 (n 58721316 (n 171969380 (n 532685284 (s 1539337252 (s 2780869990 (l 4152426664))) (n 5 (s 2780869989 (l 4353757223)) (n 885012902 (l 4353757222) (l 1312817192)))) (n 5 (n 885012901 (l 4458614822) (s 1371559015 (l 1795162153))) (n 293606118 (s 1371559014 (l 1900019752)) (n 7 (s 1900019751 (l 2445279273)) (n 406847528 (l 2445279272) (s 486539306 (l 549453868))))))) (n 5 (n 293606117 (n 5 (l 4458614821) (s 1409307750 (l 1967128616))) (n 6 (s 2000683047 (l 2600468521)) (n 444596263 (l 2634022952) (s 549453865 (l 637534251))))) (n 104857638 (n 444596262 (s 2000683046 (l 2701131816)) (n 7 (l 2734686247) (s 587202600 (l 700448810)))) (n 7 (s 587202599 (l 738197545)) (n 130023464 (l 738197544) (s 146800682 (l 155189292))))))) (n 5 (n 104857637 (n 5 (s 1421890661 (s 2034261543 (l 2692743209))) (n 457179174 (s 2046844454 (l 2785017896)) (n 7 (l 2797600807) (s 608174120 (l 729808938))))) (n 6 (n 6 (l 2831155239) (s 620757031 (l 788529193))) (n 142606375 (l 801112104) (s 167772201 (l 184549419))))) (n 37748774 (n 142606374 (n 633339942 (l 2864709670) (l 822083624)) (n 7 (l 834666535) (s 180355112 (l 205520938)))) (n 7 (n 180355111 (l 1073741864) (s 218103849 (l 243269675))) (n 41943080 (s 218103848 (l 255852586)) (s 4194346 (s 4194348 (l 4194350))))))))
def t22 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (s 2780869989 (l 4555088039)) (n 885012901 (l 4555088038) (s 1430280743 (l 1891631145)))) (n 293606117 (n 5 (l 4555088037) (s 1430280742 (l 2092957736))) (n 6 (s 2092957735 (l 2768240681)) (n 465567783 (l 2768240680) (s 583008297 (l 679477291)))))) (n 104857637 (n 5 (s 1430280741 (s 2151712615 (l 2864709673))) (n 465567782 (s 2151712614 (l 3045064744)) (n 7 (l 3045064743) (s 641728552 (l 775946282))))) (n 6 (n 6 (l 3103784999) (s 641728551 (l 834666537))) (n 150994983 (l 834666536) (s 180355113 (l 197132331)))))) (n 37748773 (n 5 (n 465567781 (s 2172684134 (l 3137339432)) (n 6 (l 3158310951) (s 662700071 (l 868220969)))) (n 150994982 (n 662700070 (l 3179282470) (l 889192488)) (n 7 (l 889192487) (s 201326632 (l 230686762))))) (n 6 (n 6 (l 910164007) (n 201326631 (l 1186988072) (s 251658281 (l 281018411)))) (n 50331687 (n 7 (l 1207959591) (s 251658280 (l 301989930))) (n 8 (l 301989929) (s 54525993 (s 4194347 (l 4194349)))))))) (n 16777253 (n 5 (n 150994981 (n 5 (s 2181072741 (l 3200291367)) (n 671088678 (l 3208679974) (l 922746920))) (n 6 (l 931135527) (n 209715239 (l 1220542504) (s 264241193 (l 293601323))))) (n 50331686 (n 209715238 (s 939524134 (l 1254096936)) (n 7 (l 1262485543) (s 272629800 (l 327155754)))) (n 7 (n 272629799 (l 1648361512) (s 335544361 (l 390070315))) (n 62914600 (s 335544360 (l 398458922)) (s 67108906 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1283457063) (n 281018407 (l 1681915944) (s 348127273 (l 402653227)))) (n 62914599 (n 7 (l 1702887463) (s 356515880 (l 423624746))) (n 8 (l 432013353) (s 75497513 (s 79691819 (l 4194349)))))) (n 4194343 (n 7 (s 364904487 (l 444596265)) (n 75497512 (l 452984872) (s 88080426 (l 92274732)))) (n 8 (s 88080425 (l 100663339)) (n 4194345 (l 100663338) (s 4194347 (s 4194349 (l 4194351)))))))))
def t23 : Tab := (n 4194340 (n 16777252 (n 37748772 (n 104857636 (n 293606116 (n 885012900 (s 2780869988 (l 4680922982)) (n 5 (l 4680922981) (s 1493197222 (l 2185232424)))) (n 5 (s 1493197221 (s 2311098535 (l 3007316009))) (n 469770086 (s 2311098534 (l 3250585640)) (n 7 (l 3250585639) (s 675282984 (l 826277930)))))) (n 5 (n 469770085 (s 2374013094 (l 3342860328)) (n 6 (l 3405774887) (s 738197543 (l 918552617)))) (n 155189286 (n 738197542 (l 3405774886) (l 981467176)) (n 7 (s 981467175 (l 1241514025)) (s 213909544 (s 247463978 (l 264241196))))))) (n 5 (n 155189285 (n 5 (s 2378207397 (l 3443579175)) (n 742391846 (l 3447773478) (l 1015021608))) (n 6 (s 1019215911 (l 1325400105)) (n 218103847 (l 1329594408) (s 281018409 (l 314572843))))) (n 54525990 (n 218103846 (s 1023410214 (l 1363148840)) (n 7 (l 1367343143) (s 285212712 (l 348127274)))) (n 7 (n 285212711 (l 1778384936) (s 352321577 (l 415236139))) (n 67108904 (s 352321576 (l 419430442)) (s 71303210 (s 4194348 (l 4194350)))))))) (n 5 (n 54525989 (n 5 (n 746586149 (l 3464550694) (s 1035993127 (l 1375731753))) (n 222298150 (s 1040187430 (l 1396703272)) (n 7 (l 1400897575) (s 297795624 (l 364904490))))) (n 6 (n 6 (l 1417674791) (n 301989927 (l 1862271016) (s 381681705 (l 448790571)))) (n 71303207 (n 7 (l 1879048231) (s 385876008 (l 465567786))) (n 8 (l 469762089) (s 83886121 (s 88080427 (l 4194349))))))) (n 20971558 (n 71303206 (n 306184230 (s 1434452006 (l 1895825448)) (n 7 (l 1912602663) (s 398458920 (l 482345002)))) (n 7 (s 402653223 (l 499122217)) (n 88080424 (l 503316520) (s 100663338 (l 104857644))))) (n 7 (n 88080423 (l 515899432) (s 104857641 (l 117440555))) (n 4194344 (s 104857640 (l 121634858)) (n 9 (l 121634857) (s 4194346 (s 4194348 (l 4194350))))))))) (n 5 (n 20971557 (n 5 (n 226492453 (n 5 (l 3477133605) (s 1052770342 (l 1430257704))) (n 6 (l 1447034919) (n 310378535 (l 1912602664) (s 398458921 (l 469762091))))) (n 75497510 (n 314572838 (s 1459617830 (l 1946157096)) (n 7 (l 1958740007) (s 411041832 (l 503316522)))) (n 7 (s 415236135 (l 515899433)) (n 92274728 (l 520093736) (s 104857642 (l 109051948)))))) (n 6 (n 6 (n 6 (l 1988100135) (s 423624743 (l 532676649))) (n 96469031 (l 545259560) (s 113246249 (l 125829163)))) (n 25165863 (n 7 (l 553648167) (s 117440552 (l 134217770))) (n 8 (l 138412073) (s 4194345 (s 4194347 (l 4194349))))))) (n 4194342 (n 25165862 (n 100663334 (n 432013350 (l 2013265958) (l 557842472)) (n 7 (l 566231079) (s 121634856 (l 138412074)))) (n 7 (s 125829159 (l 146800681)) (n 29360168 (l 150994984) (s 4194346 (l 4194348))))) (n 7 (n 29360167 (l 155189288) (s 33554473 (l 4194347))) (n 4194344 (s 33554472 (l 37748778)) (n 9 (l 37748777) (s 4194346 (s 4194348 (l 4194350)))))))))
def t24 : Tab := (n 2 (n 2 (n 2 (n 2 (s 12583587 (l 79694309)) (n 12583523 (s 83889124 (l 322968550)) (n 4 (l 331359013) (s 71305189 (s 205524647 (l 339743849)))))) (n 12583459 (n 3 (s 83889123 (l 360719205)) (n 75499940 (l 360719204) (s 255857702 (l 473963880)))) (n 4 (s 264247717 (l 608184295)) (n 62916133 (l 608186982) (s 155191847 (l 230686761)))))) (n 12583395 (n 3 (n 75499939 (s 360719396 (l 1027624614)) (n 4 (l 1040208869) (s 289413605 (s 616573031 (l 885011689))))) (n 67110820 (n 289413604 (l 1040208868) (s 734016614 (l 1145062824))) (n 5 (s 734016613 (l 1388337127)) (n 197135910 (l 1388337126) (s 322966376 (l 423624746)))))) (n 4 (n 4 (s 738210981 (l 1312839719)) (n 205525541 (l 1421892070) (s 415242727 (l 549453865)))) (n 54527141 (n 5 (l 1426086373) (s 419438694 (s 675293288 (l 809500714)))) (n 6 (s 696266791 (l 943718441)) (n 113247975 (l 1010843688) (s 155189289 (l 205520939)))))))) (n 12583331 (n 3 (n 67110819 (n 3 (s 360719395 (l 1052792101)) (n 289413796 (l 1052792100) (s 742405350 (l 1161840296)))) (n 4 (s 754989413 (l 1451252647)) (n 226497125 (l 1451255654) (s 423631463 (l 566231081))))) (n 58721764 (n 226497124 (s 754989412 (l 1535141926)) (n 5 (l 1535141925) (s 511713830 (s 725625704 (l 893386794))))) (n 5 (s 511713829 (s 880817639 (l 1086324777))) (n 146803110 (s 880817638 (l 1279282280)) (n 7 (l 1279282279) (s 213909544 (l 272629802))))))) (n 4 (n 4 (n 4 (l 1539336293) (s 515908197 (s 847263271 (l 1094713385)))) (n 155192421 (s 910178214 (l 1308643048)) (n 6 (l 1375752743) (s 272633959 (l 339738665))))) (n 46138213 (n 5 (s 914372517 (l 1379947111)) (n 285217830 (l 1405112934) (s 406847528 (l 473956394)))) (n 6 (s 440409127 (l 541065257)) (n 79691815 (l 608174120) (n 8 (l 742391849) (s 104857641 (s 138412075 (l 4194349))))))))))
def t25 : Tab := (n 12583267 (n 3 (n 58721763 (n 3 (n 289413795 (s 1052792868 (l 2411768806)) (n 4 (l 2462104421) (s 767572645 (s 1468030183 (l 1958769897))))) (n 226497316 (n 767572644 (l 2462104420) (s 1606446822 (l 2495649512))) (n 5 (s 1606446821 (l 2827007591)) (n 520102566 (l 2827007590) (s 742403176 (l 926941226)))))) (n 4 (n 4 (s 1627418917 (l 2852173991)) (n 532686437 (l 2952840166) (s 935344423 (l 1178599465)))) (n 171969701 (n 5 (l 2990588901) (s 935346470 (s 1447057000 (l 1723858986)))) (n 6 (s 1447059495 (l 2021654569)) (n 281022695 (l 2051047464) (s 356515881 (l 440401963))))))) (n 50332772 (n 171969700 (n 532686436 (s 1627418916 (l 3003172134)) (n 5 (l 3003172133) (s 1006649830 (s 1455445736 (l 1740636202))))) (n 5 (s 1006649829 (s 1635804327 (l 2101346345))) (n 343938470 (s 1635804326 (l 2353040616)) (n 7 (l 2353040615) (s 448790568 (l 541065258)))))) (n 5 (n 343938469 (s 1648387430 (l 2327874984)) (n 6 (l 2428539239) (s 541073511 (l 641728553)))) (n 104859238 (n 541073510 (l 2441122150) (l 742391848)) (n 7 (s 742391847 (l 943718441)) (n 138412072 (l 943718440) (s 171966506 (l 205520940)))))))) (n 4 (n 4 (n 4 (n 4 (l 3007367397) (s 1010844197 (s 1652581863 (l 2105540649)))) (n 348132837 (s 1673553638 (l 2466288616)) (n 6 (l 2499843495) (s 532684967 (l 650117161))))) (n 113248293 (n 5 (s 1677747941 (l 2520815335)) (n 566239718 (l 2537592550) (l 780140584))) (n 6 (s 813706535 (l 1044381737)) (n 171966503 (l 1077936168) (n 8 (l 1346371625) (s 205520937 (s 239075371 (l 272629805)))))))) (n 37749349 (n 5 (n 570434021 (l 2562758630) (s 817900903 (l 1048576041))) (n 188746790 (s 838872422 (l 1115684904)) (n 7 (s 1149239335 (l 1447034921)) (n 239075368 (l 1480589352) (s 272629802 (l 306184236)))))) (n 6 (n 6 (s 1153443431 (l 1451229225)) (n 272629799 (l 1518338088) (s 306184233 (l 339738667)))) (n 54525991 (n 7 (l 1522532391) (s 339738664 (l 373293098))) (n 8 (l 406847529) (s 71303209 (s 4194347 (l 4194349)))))))))
def t26 : Tab := (n 12583203 (n 3 (n 50332771 (n 3 (n 226497315 (n 3 (s 1052792867 (l 2512437029)) (n 767573412 (l 2512437028) (s 1648390502 (l 2537593640)))) (n 4 (s 1698725349 (l 3057697767)) (n 545269669 (l 3091258470) (s 952121959 (l 1220542505))))) (n 171969892 (n 545269668 (s 1698725348 (l 3309363494)) (n 5 (l 3309363493) (s 1065371494 (s 1547721896 (l 1891631146))))) (n 5 (s 1065371493 (s 1765830439 (l 2311061545))) (n 352327206 (s 1765830438 (l 2554370600)) (n 7 (l 2554370599) (s 465567784 (l 574619690))))))) (n 4 (n 4 (n 4 (l 3347113125) (s 1086343589 (s 1790996839 (l 2327838761)))) (n 364910885 (s 1870690918 (l 2726339688)) (n 6 (l 2806035495) (s 587211559 (l 717226025))))) (n 125831269 (n 5 (s 1908439653 (l 2915087975)) (n 599795750 (l 2994779750) (s 864026664 (l 1010827306)))) (n 6 (s 893401127 (l 1161822249)) (n 180355111 (l 1212153896) (n 8 (l 1514143785) (s 222298153 (s 272629803 (l 306184237))))))))) (n 41943844 (n 125831268 (n 364910884 (n 1086343588 (l 3347113124) (s 1921022886 (l 2772477800))) (n 5 (s 1921022885 (l 3057695719)) (n 645933286 (l 3057695718) (s 872415272 (l 1035993130))))) (n 5 (n 645933285 (l 3078667558) (s 994065383 (l 1233125417))) (n 222301542 (s 994065382 (l 1363148840)) (n 7 (s 1363148839 (l 1732247593)) (n 272629800 (l 1732247592) (s 322961450 (l 373293100))))))) (n 5 (n 222301541 (n 5 (l 3091250469) (s 1006648486 (l 1375731752))) (n 6 (s 1426081319 (l 1832910889)) (n 322961447 (l 1883242536) (s 373293097 (l 423624747))))) (n 71303206 (n 322961446 (s 1438664230 (l 1895825448)) (n 7 (l 1946157095) (s 423624744 (l 473956394)))) (n 7 (s 423624743 (l 524288041)) (n 88080424 (l 524288040) (s 104857642 (l 4194348)))))))) (n 4 (n 4 (n 4 (n 4 (s 1925218149 (l 3099639399)) (n 650127653 (l 3162557734) (s 1010842919 (l 1258291241)))) (n 226495909 (n 5 (l 3175140645) (s 1027620326 (l 1459617832))) (n 6 (s 1476415975 (l 1950351401)) (n 327155751 (l 1967128616) (s 390070313 (l 457179179)))))) (n 79693093 (n 5 (s 1031814629 (s 1497387815 (l 1979711529))) (n 343937318 (s 1509970726 (l 2063597608)) (n 7 (l 2080374823) (s 457179176 (l 524288042))))) (n 6 (n 6 (l 2101364711) (s 473956391 (l 591396905))) (n 104857639 (l 608174120) (n 8 (l 742391849) (s 121634857 (s 138412075 (l 4194349)))))))) (n 29360165 (n 5 (n 348131621 (s 1530942502 (l 2101346344)) (n 6 (l 2151704871) (s 478150695 (l 608174121)))) (n 121634854 (n 494927910 (l 2168482086) (l 641728552)) (n 7 (s 658505767 (l 809500713)) (n 138412072 (l 826277928) (s 155189290 (l 171966508)))))) (n 6 (n 6 (s 662700071 (l 826277929)) (n 155189287 (l 859832360) (s 171966505 (l 188743723)))) (n 37748775 (n 7 (l 864026663) (s 188743720 (l 205520938))) (n 8 (l 222298153) (s 4194345 (s 4194347 (l 4194349)))))))))
def t27 : Tab := (n 41943843 (n 3 (n 171969891 (n 3 (n 767573411 (s 2512440420 (l 5381388454)) (n 4 (l 5603698469) (s 1749057957 (s 3141585319 (l 4290838889))))) (n 545270436 (n 1749057956 (l 5603698468) (s 3510693926 (l 5335238376))) (n 5 (s 3510693925 (l 5997953639)) (n 1107315174 (l 5997953638) (s 1598054632 (l 2034237482)))))) (n 4 (n 4 (s 3573611749 (l 6157339303)) (n 1157649253 (l 6329316326) (s 1954576935 (l 2503999529)))) (n 377494117 (n 5 (l 6543225829) (s 2009106726 (s 2973807336 (l 3674210346)))) (n 6 (s 3057698407 (l 4064280617)) (n 603989095 (l 4253091880) (s 759169065 (l 926941227))))))) (n 125831460 (n 377494116 (n 1157649252 (s 3573611748 (l 6622919462)) (n 5 (l 6622919461) (s 2155908582 (s 3049305960 (l 3711959082))))) (n 5 (s 2155908581 (s 3410024487 (l 4370464809))) (n 692071718 (s 3410024486 (l 4806748456)) (n 7 (l 4806748455) (s 947912744 (l 1145045034)))))) (n 5 (n 692071717 (s 3489717990 (l 4991299560)) (n 6 (l 5104550951) (s 1077953063 (l 1367343145)))) (n 230690278 (n 1077953062 (l 5217797158) (l 1480589352)) (n 7 (s 1480589351 (l 1900019753)) (n 289407016 (l 1900019752) (s 356515882 (l 423624748)))))))) (n 4 (n 4 (n 4 (n 4 (l 6681642789) (s 2193658213 (s 3527465959 (l 4471128105)))) (n 713043813 (s 3640715558 (l 5238766568)) (n 6 (l 5389767463) (s 1115702375 (l 1388314665))))) (n 243273765 (n 5 (s 3699435813 (l 5540763431)) (n 1161841446 (l 5674981158) (l 1614807080))) (n 6 (s 1690331431 (l 2134900777)) (n 360710183 (l 2269118504) (n 8 (l 2839543849) (s 432013353 (s 507510827 (l 574619693)))))))) (n 88081765 (n 5 (n 1199590181 (l 5712730726) (s 1765829479 (l 2193621033))) (n 381687846 (s 1799383910 (l 2420113448)) (n 7 (s 2453667879 (l 3074424873)) (n 507510824 (l 3107979304) (s 583008298 (l 658505772)))))) (n 6 (n 6 (s 2491438119 (l 3149922345)) (n 541065255 (l 3258974248) (s 658505769 (l 734003243)))) (n 113246247 (n 7 (l 3296722983) (s 692060200 (l 809500714))) (n 8 (l 843055145) (s 138412073 (s 155189291 (l 4194349)))))))))
def t28 : Tab := (n 33554980 (n 88081764 (n 243273764 (n 713043812 (s 2193658212 (s 3720408806 (l 5352014568))) (n 5 (s 3720408805 (l 5784037927)) (n 1212173414 (l 5784037926) (l 1665138728)))) (n 5 (n 1212173413 (l 5880509670) (s 1849716647 (l 2327838761))) (n 406853862 (s 1849716646 (l 2537553960)) (n 7 (s 2537553959 (l 3242197033)) (n 520093736 (l 3242197032) (s 616562730 (l 708837420))))))) (n 5 (n 406853861 (n 5 (l 5901481189) (s 1870688486 (l 2600468520))) (n 6 (s 2646639335 (l 3451912233)) (n 591396903 (l 3510632488) (s 717226025 (l 817889323))))) (n 138412070 (n 591396902 (s 2667610854 (l 3573547048)) (n 7 (l 3619684391) (s 775946280 (l 918552618)))) (n 7 (s 775946279 (l 977272873)) (n 163577896 (l 977272872) (s 188743722 (l 205520940))))))) (n 5 (n 138412069 (n 5 (s 1883271397 (s 2696971559 (l 3548381225))) (n 603985190 (s 2717943078 (l 3678404648)) (n 7 (l 3703570471) (s 801112104 (l 952107050))))) (n 6 (n 6 (l 3753935015) (s 826277927 (l 1035993129))) (n 188743719 (l 1061158952) (s 213909545 (l 239075371))))) (n 46137382 (n 188743718 (n 838860838 (l 3800072358) (l 1086324776)) (n 7 (l 1111490599) (s 239075368 (l 264241194)))) (n 7 (n 239075367 (l 1421869096) (s 289407017 (l 314572843))) (n 54525992 (s 289407016 (l 339738666)) (s 4194346 (s 4194348 (l 4194350))))))))
def t29 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (s 3783325285 (l 5922451367)) (n 1216368677 (l 6107008294) (s 1891660327 (l 2407530537)))) (n 411048229 (n 5 (l 6232837413) (s 1954577702 (l 2722103336))) (n 6 (s 2843783143 (l 3636461609)) (n 612368423 (l 3816816680) (s 746586153 (l 868220971)))))) (n 142607653 (n 5 (s 1962966309 (s 2948641575 (l 3741319209))) (n 620764902 (s 2957030182 (l 4051697704)) (n 7 (l 4060086311) (s 851443752 (l 1010827306))))) (n 6 (n 6 (l 4114648359) (s 859832359 (l 1103101993))) (n 197132327 (l 1111490600) (s 230686761 (l 255852587)))))) (n 54525989 (n 5 (n 624959205 (s 2986390694 (l 4148166696)) (n 6 (l 4198550887) (s 880803879 (l 1145045033)))) (n 205520934 (n 889192486 (l 4219522406) (l 1186988072)) (n 7 (l 1195376679) (s 264241192 (l 297795626))))) (n 6 (n 6 (l 1216348199) (n 272629799 (l 1589641256) (s 331350057 (l 364904491)))) (n 62914599 (n 7 (l 1610612775) (s 339738664 (l 398458922))) (n 8 (l 406847529) (s 71303209 (s 4194347 (l 4194349)))))))) (n 20971557 (n 5 (n 209715237 (n 5 (s 3003167909 (l 4253077671)) (n 905977702 (l 4278243494) (l 1224736808))) (n 6 (l 1249902631) (n 281018407 (l 1639972904) (s 348127273 (l 381681707))))) (n 71303206 (n 289407014 (s 1266679846 (l 1677721640)) (n 7 (l 1694498855) (s 364904488 (l 432013354)))) (n 7 (n 373293095 (l 2206203944) (s 448790569 (l 515899435))) (n 79691816 (s 457179176 (l 532676650)) (s 88080426 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 1728053287) (n 381681703 (l 2256535592) (s 465567785 (l 532676651)))) (n 88080423 (n 7 (l 2290090023) (s 482345000 (l 566231082))) (n 8 (l 583008297) (s 96469033 (s 104857643 (l 4194349)))))) (n 4194343 (n 7 (s 490733607 (l 599785513)) (n 104857640 (l 608174120) (s 113246250 (l 121634860)))) (n 8 (s 121634857 (l 130023467)) (n 4194345 (l 138412074) (s 4194347 (s 4194349 (l 4194351)))))))))
def t30 : Tab := (n 33554979 (n 3 (n 125831459 (n 3 (n 545270435 (n 3 (s 2512440419 (l 5826003301)) (n 1749061348 (l 5826003300) (s 3636524838 (l 5528180008)))) (n 4 (s 3858831461 (l 6597748135)) (n 1207981861 (l 6849418086) (s 2038464487 (l 2696937513))))) (n 377494884 (n 1207981860 (s 3858831460 (l 7273047014)) (n 5 (l 7273047013) (s 2306906406 (s 3300968232 (l 4018143274))))) (n 5 (s 2306906405 (s 3695241575 (l 4752146473))) (n 734015398 (s 3695241574 (l 5263933544)) (n 7 (l 5263933543) (s 1019215912 (l 1220542506))))))) (n 4 (n 4 (n 4 (l 7486960677) (s 2369824229 (s 3854627239 (l 4911530025)))) (n 784348709 (s 4034989606 (l 5779840232)) (n 6 (l 6048284519) (s 1224755879 (l 1518338089))))) (n 255856997 (n 5 (s 4177595941 (l 6283169383)) (n 1287672614 (l 6467718758) (s 1753219112 (l 2160066602)))) (n 6 (s 1858106215 (l 2332033065)) (n 381681703 (l 2499805224) (n 8 (l 3145728041) (s 465567785 (s 566231083 (l 650117165))))))))) (n 88081956 (n 255856996 (n 784348708 (n 2369824228 (l 7486960676) (s 4257289574 (l 5905671464))) (n 5 (s 4257289573 (l 6685825383)) (n 1375754214 (l 6685825382) (s 1828716584 (l 2210398250))))) (n 5 (n 1375754213 (l 6807464998) (s 2046853223 (l 2545942569))) (n 440409062 (s 2046853222 (l 2835349544)) (n 7 (s 2835349543 (l 3623878697)) (n 574619688 (l 3623878696) (s 683671594 (l 792723500))))))) (n 5 (n 440409061 (n 5 (l 6920711205) (s 2118158118 (l 2948595752))) (n 6 (s 3061890343 (l 3854565417)) (n 645922855 (l 4081057832) (s 796917801 (l 910164011))))) (n 146800678 (n 645922854 (s 3120610598 (l 4194304040)) (n 7 (l 4253024295) (s 855638056 (l 1023410218)))) (n 7 (s 855638055 (l 1082130473)) (n 180355112 (l 1082130472) (s 213909546 (l 230686764)))))))) (n 4 (n 4 (n 4 (n 4 (s 4316012901 (l 6870378983)) (n 1413503845 (l 7071712614) (s 2155906087 (l 2650800169)))) (n 461381157 (n 5 (l 7235290469) (s 2231406054 (l 3087007784))) (n 6 (s 3204498791 (l 4051697705)) (n 683671591 (l 4278190120) (s 826277929 (l 968884267)))))) (n 159386149 (n 5 (s 2290126309 (s 3313551719 (l 4206886953))) (n 721431846 (s 3389049190 (l 4546625576)) (n 7 (l 4605345831) (s 935329832 (l 1124073514))))) (n 6 (n 6 (l 4672495271) (s 1010827303 (l 1220542505))) (n 218103847 (l 1296039976) (n 8 (l 1598029865) (s 255852585 (s 289407019 (l 306184237)))))))) (n 58720293 (n 5 (n 742403365 (s 3447770278 (l 4638900264)) (n 6 (l 4773183975) (s 1048576039 (l 1262485545)))) (n 239075366 (n 1069547558 (l 4819321318) (l 1375731752)) (n 7 (s 1396703271 (l 1736441897)) (n 293601320 (l 1757413416) (s 331350058 (l 364904492)))))) (n 6 (n 6 (s 1434452007 (l 1778384937)) (n 314572839 (l 1837105192) (s 369098793 (l 406847531)))) (n 71303207 (n 7 (l 1874853927) (s 390070312 (l 444596266))) (n 8 (l 465567785) (s 79691817 (s 4194347 (l 4194349)))))))))
def t31 : Tab := (n 25165860 (n 58720292 (n 159386148 (n 461381156 (n 1413503844 (s 4316012900 (l 7331763686)) (n 5 (l 7331763685) (s 2311099302 (l 3204448296)))) (n 5 (s 2311099301 (s 3477132967 (l 4424990761))) (n 754986598 (s 3477132966 (l 4777312296)) (n 7 (l 4777312295) (s 989855784 (l 1178599466)))))) (n 5 (n 754986597 (s 3573604710 (l 4940890152)) (n 6 (l 5121326247) (s 1098907687 (l 1342177321)))) (n 251658278 (n 1098907686 (l 5230378150) (l 1451229224)) (n 7 (s 1451229223 (l 1837105193)) (n 310378536 (l 1837105192) (s 356515882 (l 390070316))))))) (n 5 (n 251658277 (n 5 (s 3594576229 (l 5284905511)) (n 1119889254 (l 5318459942) (l 1505755176))) (n 6 (s 1539309607 (l 1958740009)) (n 343932967 (l 1992294440) (s 411041833 (l 457179179))))) (n 83886118 (n 343932966 (s 1560281126 (l 2046820392)) (n 7 (l 2080374823) (s 444596264 (l 511705130)))) (n 7 (n 444596263 (l 2688548904) (s 545259561 (l 612368427))) (n 96469032 (s 545259560 (l 645922858)) (s 104857642 (s 4194348 (l 4194350)))))))) (n 5 (n 83886117 (n 5 (n 1132472165 (l 5368792422) (s 1577058343 (l 2038431785))) (n 356515878 (s 1589641254 (l 2122317864)) (n 7 (l 2134900775) (s 461373480 (l 536870954))))) (n 6 (n 6 (l 2172649511) (n 473956391 (l 2843738152) (s 587202601 (l 662700075)))) (n 109051943 (n 7 (l 2881486887) (s 599785512 (l 713031722))) (n 8 (l 725614633) (s 121634857 (s 130023467 (l 4194349))))))) (n 29360166 (n 109051942 (n 486539302 (s 2202009638 (l 2906652712)) (n 7 (l 2936012839) (s 616562728 (l 738197546)))) (n 7 (s 629145639 (l 767557673)) (n 134217768 (l 780140584) (s 146800682 (l 155189292))))) (n 7 (n 134217767 (l 796917800) (s 159383593 (l 171966507))) (n 4194344 (s 159383592 (l 184549418)) (n 9 (l 184549417) (s 4194346 (s 4194348 (l 4194350)))))))))
def t32 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 7457598629) (s 2374015781 (s 3615546407 (l 4622123049)))) (n 759181861 (s 3741381158 (l 5184159784)) (n 6 (l 5482041895) (s 1140850727 (l 1421869097))))) (n 255854885 (n 5 (s 3863015973 (l 5645621159)) (n 1203784486 (l 5754673062) (l 1585446952))) (n 6 (s 1694498855 (l 2071986217)) (n 364904487 (l 2181038120) (s 436207657 (l 490733611)))))) (n 88080421 (n 5 (n 1207978789 (l 5813397926) (s 1749024807 (l 2151677993))) (n 369098790 (s 1753219110 (l 2315255848)) (n 7 (l 2319450151) (s 490733608 (l 570425386))))) (n 6 (n 6 (l 2373976103) (n 494927911 (l 3074424872) (s 624951337 (l 704643115)))) (n 117440551 (n 7 (l 3128950823) (s 629145640 (l 759169066))) (n 8 (l 763363369) (s 130023465 (s 138412075 (l 4194349)))))))) (n 33554469 (n 5 (n 373293093 (n 5 (l 5838563749) (s 1778400614 (l 2394947624))) (n 6 (l 2424307751) (n 515899431 (l 3158310952) (s 650117161 (l 738197547))))) (n 121634854 (n 520093734 (s 2449473574 (l 3238002728)) (n 7 (l 3263168551) (s 675282984 (l 817889322)))) (n 7 (s 679477287 (l 843055145)) (n 150994984 (l 847249448) (s 163577898 (l 171966508)))))) (n 6 (n 6 (n 6 (l 3313500199) (s 700448807 (l 868220969))) (n 155189287 (l 893386792) (s 184549417 (l 197132331)))) (n 37748775 (n 7 (l 914358311) (s 188743720 (l 218103850))) (n 8 (l 222298153) (s 4194345 (s 4194347 (l 4194349)))))))) (n 4194341 (n 5 (n 125829157 (n 5 (s 1790983525 (l 2478833703)) (n 532676646 (s 2495610918 (l 3326083112)) (n 7 (l 3342860327) (s 704643112 (l 851443754))))) (n 6 (n 6 (l 3397386279) (s 721420327 (l 905969705))) (n 163577895 (l 922746920) (s 192938025 (l 205520939))))) (n 41943078 (n 167772198 (n 734003238 (l 3443523622) (l 952107048)) (n 7 (l 964689959) (s 205520936 (l 234881066)))) (n 7 (n 209715239 (l 1237319720) (s 247463977 (l 276824107))) (n 46137384 (s 251658280 (l 289407018)) (s 4194346 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 985661479) (n 218103847 (l 1266679848) (s 255852585 (l 285212715)))) (n 50331687 (n 7 (l 1287651367) (s 268435496 (l 306184234))) (n 8 (l 318767145) (s 54525993 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (s 276824103 (l 327155753)) (n 58720296 (l 335544360) (s 62914602 (l 4194348)))) (n 8 (s 67108905 (l 71303211)) (n 4194345 (l 75497514) (s 4194347 (s 4194349 (l 4194351)))))))))
def t33 : Tab := (n 3 (n 88081955 (n 3 (n 377494883 (n 3 (n 1749061347 (l 5826019044) (s 4081136293 (l 6832631847))) (n 1207985252 (s 4081136292 (l 7830900902)) (n 5 (l 7830900901) (s 2432737318 (s 3493909864 (l 4320133162)))))) (n 4 (n 4 (l 8166452197) (s 2655040549 (s 4169205159 (l 5335154729)))) (n 834681317 (s 4370538342 (l 6232832488)) (n 6 (l 6446748519) (s 1308643431 (l 1627389993)))))) (n 255857764 (n 834681316 (n 2655040548 (l 8166452196) (s 4622200806 (l 6509660200))) (n 5 (s 4622200805 (l 7252069351)) (n 1480613734 (l 7252069350) (s 1996488744 (l 2428502058))))) (n 5 (n 1480613733 (l 7415659110) (s 2223016487 (l 2776629289))) (n 482352742 (s 2223016486 (l 3061841960)) (n 7 (s 3061841959 (l 3946840105)) (n 612368424 (l 3946840104) (s 746586154 (l 889192492)))))))) (n 4 (n 4 (n 4 (s 4836114469 (l 7554063207)) (n 1539337253 (l 7826700902) (s 2382402151 (l 2910847017)))) (n 532685285 (n 5 (l 8090942053) (s 2558566950 (l 3401580584))) (n 6 (s 3632323943 (l 4475322409)) (n 746586151 (l 4789895208) (s 914358313 (l 1077936171)))))) (n 171969381 (n 5 (s 2642453029 (s 3745573991 (l 4647288873))) (n 801124710 (s 3829460070 (l 5213519912)) (n 7 (l 5213519911) (s 1027604520 (l 1249902634))))) (n 6 (n 6 (l 5398153959) (s 1111490599 (l 1350565929))) (n 234881063 (l 1434452008) (n 8 (l 1774190633) (s 285212713 (s 327155755 (l 343932973))))))))) (n 58721316 (n 171969380 (n 532685284 (n 1539337252 (s 4836114468 (l 8212582438)) (n 5 (l 8212582437) (s 2722146662 (l 3539992616)))) (n 5 (s 2722146661 (s 3967873063 (l 4877975593))) (n 847263270 (s 3967873062 (l 5356126248)) (n 7 (l 5356126247) (s 1086324776 (l 1308622890)))))) (n 5 (n 847263269 (s 4089512678 (l 5666504744)) (n 6 (l 5821785127) (s 1249902631 (l 1480589353)))) (n 281018406 (n 1249902630 (l 5985362982) (l 1644167208)) (n 7 (s 1644167207 (l 2080374825)) (n 343932968 (l 2080374824) (s 398458922 (l 440401964))))))) (n 5 (n 281018405 (n 5 (s 4202758885 (l 6044085479)) (n 1291866406 (l 6157331686) (l 1702887464))) (n 6 (s 1816133671 (l 2210398249)) (n 385876007 (l 2323644456) (s 457179177 (l 511705131))))) (n 92274726 (n 385876006 (s 1858076710 (l 2382364712)) (n 7 (l 2424307751) (s 499122216 (l 570425386)))) (n 7 (n 499122215 (l 3103785000) (s 612368425 (l 683671595))) (n 109051944 (s 612368424 (l 725614634)) (s 117440554 (s 4194348 (l 4194350)))))))))
def t34 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (l 8413921765) (s 2780869989 (s 4152426663 (l 5104468009)))) (n 885012901 (s 4353757222 (l 5872025640)) (n 6 (l 6132168103) (s 1312817191 (l 1568669737))))) (n 293606117 (n 5 (s 4458614821 (l 6358666215)) (n 1371559014 (l 6463523814) (l 1795162152))) (n 6 (s 1900019751 (l 2340421673)) (n 406847527 (l 2445279272) (s 486539305 (l 549453867)))))) (n 104857637 (n 5 (n 1409307749 (l 6564191270) (s 1967128615 (l 2428502057))) (n 444596262 (s 2000683046 (l 2600468520)) (n 7 (l 2634022951) (s 549453864 (l 637534250))))) (n 6 (n 6 (l 2701131815) (n 587202599 (l 3485466664) (s 700448809 (l 788529195)))) (n 130023463 (n 7 (l 3548381223) (s 738197544 (l 851443754))) (n 8 (l 889192489) (s 146800681 (s 155189291 (l 4194349)))))))) (n 37748773 (n 5 (n 457179173 (n 5 (l 6597745701) (s 2034261542 (l 2692743208))) (n 6 (l 2785017895) (n 608174119 (l 3607101480) (s 729808937 (l 826277931))))) (n 142606374 (n 620757030 (s 2818572326 (l 3703570472)) (n 7 (l 3758096423) (s 788529192 (l 918552618)))) (n 7 (s 801112103 (l 977272873)) (n 167772200 (l 989855784) (s 184549418 (l 192938028)))))) (n 6 (n 6 (n 6 (l 3821010983) (s 822083623 (l 1006633001))) (n 180355111 (l 1040187432) (s 205520937 (l 222298155)))) (n 41943079 (n 7 (l 1061158951) (s 218103848 (l 243269674))) (n 8 (l 255852585) (s 4194345 (s 4194347 (l 4194349))))))))
def t35 : Tab := (n 16777252 (n 37748772 (n 104857636 (n 293606116 (n 885012900 (n 2780869988 (l 8413921764) (s 4555088038 (l 6194987048))) (n 5 (s 4555088037 (l 6731963815)) (n 1430280742 (l 6731963814) (l 1891631144)))) (n 5 (n 1430280741 (l 6933297446) (s 2092957735 (l 2566914089))) (n 465567782 (s 2092957734 (l 2768240680)) (n 7 (l 2768240679) (s 583008296 (l 679477290)))))) (n 5 (n 465567781 (n 5 (l 7113652517) (s 2151712614 (l 2864709672))) (n 6 (l 3045064743) (n 641728551 (l 3921674280) (s 775946281 (l 880803883))))) (n 150994982 (n 641728550 (s 3103784998 (l 4018143272)) (n 7 (l 4076863527) (s 834666536 (l 977272874)))) (n 7 (s 834666535 (l 1035993129)) (n 180355112 (l 1035993128) (s 197132330 (l 205520940))))))) (n 5 (n 150994981 (n 5 (s 2172684133 (l 3137339431)) (n 662700070 (s 3158310950 (l 4152361000)) (n 7 (l 4173332519) (s 868220968 (l 1019215914))))) (n 6 (n 6 (l 4265607207) (s 889192487 (l 1111490601))) (n 201326631 (l 1132462120) (s 230686761 (l 247463979))))) (n 50331686 (n 201326630 (n 910164006 (l 4320133158) (l 1166016552)) (n 7 (l 1186988071) (s 251658280 (l 281018410)))) (n 7 (n 251658279 (l 1514143784) (s 301989929 (l 331350059))) (n 54525992 (s 301989928 (l 352321578)) (s 4194346 (s 4194348 (l 4194350)))))))) (n 5 (n 50331685 (n 5 (n 671088677 (s 3200291366 (l 4290773032)) (n 6 (l 4366270503) (s 922746919 (l 1157627945)))) (n 209715238 (n 931135526 (l 4408213542) (l 1212153896)) (n 7 (l 1220542503) (s 264241192 (l 293601322))))) (n 6 (n 6 (l 1254096935) (n 272629799 (l 1606418472) (s 327155753 (l 356515883)))) (n 62914599 (n 7 (l 1639972903) (s 335544360 (l 390070314))) (n 8 (l 398458921) (s 67108905 (s 4194347 (l 4194349))))))) (n 4194342 (n 62914598 (n 281018406 (s 1275068454 (l 1652555816)) (n 7 (l 1673527335) (s 348127272 (l 402653226)))) (n 7 (s 356515879 (l 423624745)) (n 75497512 (l 432013352) (s 79691818 (l 4194348))))) (n 7 (n 75497511 (l 444596264) (s 88080425 (l 92274731))) (n 4194344 (s 88080424 (l 100663338)) (n 9 (l 100663337) (s 4194346 (s 4194348 (l 4194350)))))))))
def t36 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (s 4680922981 (l 7025574439)) (n 1493197221 (l 7407260646) (s 2185232423 (l 2713714729)))) (n 469770085 (n 5 (l 7650530277) (s 2311098534 (l 3007316008))) (n 6 (l 3250585639) (n 675282983 (l 4185915432) (s 826277929 (l 939524139)))))) (n 155189285 (n 5 (s 2374013093 (l 3342860327)) (n 738197542 (s 3405774886 (l 4424990760)) (n 7 (l 4487905319) (s 918552616 (l 1086324778))))) (n 6 (n 6 (l 4580180007) (s 981467175 (l 1178599465))) (n 213909543 (l 1241514024) (s 247463977 (l 264241195)))))) (n 54525989 (n 5 (n 742391845 (s 3443579174 (l 4567597096)) (n 6 (l 4869586983) (s 1015021607 (l 1228931113)))) (n 218103846 (n 1019215910 (l 4966055974) (l 1325400104)) (n 7 (l 1329594407) (s 281018408 (l 314572842))))) (n 6 (n 6 (l 1363148839) (n 285212711 (l 1740636200) (s 348127273 (l 381681707)))) (n 67108903 (n 7 (l 1774190631) (s 352321576 (l 415236138))) (n 8 (l 419430441) (s 71303209 (s 4194347 (l 4194349)))))))) (n 20971557 (n 5 (n 222298149 (n 5 (s 3460356389 (l 5016387623)) (n 1035993126 (l 5037359142) (l 1375731752))) (n 6 (l 1396703271) (n 297795623 (l 1790967848) (s 364904489 (l 398458923))))) (n 71303206 (n 301989926 (s 1413480486 (l 1841299496)) (n 7 (l 1858076711) (s 381681704 (l 448790570)))) (n 7 (s 385876007 (l 465567785)) (n 83886120 (l 469762088) (s 88080426 (l 4194348)))))) (n 6 (n 6 (n 6 (l 1891631143) (s 398458919 (l 482345001))) (n 88080423 (l 499122216) (s 100663337 (l 104857643)))) (n 4194343 (n 7 (l 511705127) (s 104857640 (l 117440554))) (n 8 (l 121634857) (s 4194345 (s 4194347 (l 4194349)))))))) (n 4194341 (n 5 (n 75497509 (n 5 (n 1048576037 (l 5083580070) (l 1430257703)) (n 310378534 (s 1442840614 (l 1895825448)) (n 7 (l 1908408359) (s 398458920 (l 469762090))))) (n 6 (n 6 (l 1941962791) (s 411041831 (l 503316521))) (n 92274727 (l 515899432) (s 104857641 (l 109051947))))) (n 25165862 (n 96469030 (n 419430438 (l 1971322918) (l 532676648)) (n 7 (l 541065255) (s 113246248 (l 125829162)))) (n 7 (n 117440551 (l 683671592) (s 134217769 (l 146800683))) (n 4194344 (s 138412072 (l 155189290)) (s 4194346 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 553648167) (n 121634855 (l 700448808) (s 138412073 (l 150994987)))) (n 29360167 (n 7 (l 713031719) (s 146800680 (l 163577898))) (n 8 (l 171966505) (s 4194345 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (s 150994983 (l 176160809)) (n 33554472 (l 180355112) (s 4194346 (l 4194348)))) (n 8 (s 37748777 (l 4194347)) (n 4194345 (l 41943082) (s 4194347 (s 4194349 (l 4194351)))))))))
def t37 : Tab := (n 8389090 (n 8389154 (n 8389218 (n 8389282 (s 8389346 (s 88083492 (l 331357286))) (n 3 (s 92278371 (l 398468517)) (n 79694308 (l 406859492) (s 264246438 (l 490741352))))) (n 3 (n 83889123 (s 440413988 (l 1187010598)) (n 4 (l 1375760741) (s 322968549 (s 675294183 (l 985676521))))) (n 71305188 (n 331359012 (l 1379955108) (s 859847654 (l 1338003752))) (n 5 (s 834685925 (l 1690331623)) (n 205524646 (l 1614840486) (s 339743848 (l 457179178))))))) (n 3 (n 75499939 (n 3 (s 440414179 (l 1384149477)) (n 360719204 (l 1396733924) (s 868236390 (l 1354781224)))) (n 4 (s 1019235877 (l 1757441511)) (n 255857701 (l 2118159398) (s 473963879 (l 650117161))))) (n 62916132 (n 264247716 (s 1023430244 (l 1979747430)) (n 5 (l 2155908709) (s 608184294 (s 868234216 (l 1094713386))))) (n 5 (s 599798373 (s 1086341671 (l 1354760233))) (n 155191846 (s 1073762406 (l 1614831720)) (n 7 (l 1652584487) (s 230686760 (l 306184234)))))))) (n 3 (n 67110819 (n 3 (n 360719395 (s 1409317156 (l 3229671462)) (n 4 (l 3418422885) (s 1027624613 (s 1774218983 (l 2369817961))))) (n 289413604 (n 1040208868 (l 3439394980) (s 2189463654 (l 3074472168))) (n 5 (s 2189467813 (l 3825265383)) (n 616573030 (l 3825272934) (s 885011688 (l 1128267818)))))) (n 4 (n 4 (s 2285936997 (l 3833654119)) (n 734016613 (l 4169207398) (s 1145062823 (l 1455423529)))) (n 197135909 (n 5 (l 4181790501) (s 1388337126 (s 1807772648 (l 2168455210)))) (n 6 (s 2155905575 (l 2562719785)) (n 322966375 (l 2957029480) (s 423624745 (l 541065259))))))) (n 54527140 (n 205525540 (n 738210980 (s 2290131364 (l 4185984934)) (n 5 (l 4215345445) (s 1312839718 (s 1816161384 (l 2185232426))))) (n 5 (s 1421892069 (s 2151711975 (l 2646605865))) (n 415242726 (s 2281736614 (l 3124804392)) (n 7 (l 3259023975) (s 549453864 (l 675282986)))))) (n 5 (n 419438693 (s 2285930982 (l 3036723624)) (n 6 (l 3305162023) (s 675293287 (l 809500713)))) (n 113247974 (n 696266790 (l 3254830246) (l 943718440)) (n 7 (s 1010843687 (l 1212153897)) (n 155189288 (l 1346371624) (s 205520938 (l 272629804)))))))))
def t38 : Tab := (n 3 (n 58721763 (n 3 (n 289413795 (n 3 (s 1409317923 (l 3460366565)) (n 1052792100 (l 3510702948) (s 2206241190 (l 3116415848)))) (n 4 (s 2369825125 (l 3959485351)) (n 742405349 (l 4429260070) (s 1161840295 (l 1488977961))))) (n 226497124 (n 754989412 (s 2390797220 (l 4454426470)) (n 5 (l 4576064741) (s 1451252646 (s 1916826216 (l 2353004586))))) (n 5 (s 1451255653 (s 2378207079 (l 2898264105))) (n 423631462 (s 2378211622 (l 3464548008)) (n 7 (l 3464552487) (s 566231080 (l 708837418))))))) (n 4 (n 4 (n 4 (l 4626396709) (s 1535141925 (s 2386595815 (l 2915041321)))) (n 511713829 (s 2638259814 (l 3552629736)) (n 6 (l 3984650599) (s 725625703 (l 893386793))))) (n 146803109 (n 5 (s 2650842917 (l 3875598887)) (n 880817638 (l 4072732326) (s 1086324776 (l 1279262762)))) (n 6 (s 1279282279 (l 1480589353)) (n 213909543 (l 1681915944) (n 8 (l 2084569129) (s 272629801 (s 339738667 (l 406847533))))))))) (n 46138212 (n 155192420 (n 515908196 (n 1539336292 (l 4630591972) (s 2655037350 (l 3506492456))) (n 5 (s 2680203493 (l 4114676135)) (n 847263270 (l 4169202790) (s 1094713384 (l 1296039978))))) (n 5 (n 910178213 (l 4190174630) (s 1308643047 (l 1556086825))) (n 272633958 (s 1375752742 (l 1820327976)) (n 7 (s 1887464743 (l 2353004585)) (n 339738664 (l 2420113448) (s 406847530 (l 473956396))))))) (n 5 (n 285217829 (n 5 (l 4215340709) (s 1379947110 (l 1795162152))) (n 6 (s 1929408423 (l 2424307753)) (n 406847527 (l 2558525480) (s 473956393 (l 541065259))))) (n 79691814 (n 440409126 (s 1921019878 (l 2533359656)) (n 7 (l 2600500903) (s 541065256 (l 608174122)))) (n 7 (s 608174119 (l 675282985)) (n 104857640 (l 742391848) (s 138412074 (l 4194348))))))))
def t39 : Tab := (n 50332771 (n 3 (n 226497315 (n 3 (n 1052792867 (s 3561035556 (l 7193355942)) (n 4 (l 7763800229) (s 2411768805 (s 4001429479 (l 5205210729))))) (n 767572644 (n 2462104420 (l 7826718052) (s 4701893926 (l 6618714344))) (n 5 (s 4701903397 (l 7977693351)) (n 1468030182 (l 7977708454) (s 1958769896 (l 2436890666)))))) (n 4 (n 4 (s 5003894501 (l 8053191975)) (n 1606446821 (l 8866907878) (s 2495649511 (l 3107979305)))) (n 520102565 (n 5 (l 8946601381) (s 2827007590 (s 3854624296 (l 4617928746)))) (n 6 (s 4316006695 (l 5486149673)) (n 742403175 (l 5909865000) (s 926941225 (l 1145045035))))))) (n 171969700 (n 532686436 (n 1627418916 (s 5041644132 (l 8984349350)) (n 5 (l 9173098213) (s 2852173990 (s 3871401768 (l 4651483178))))) (n 5 (s 2952840165 (s 4508947879 (l 5653921833))) (n 935344422 (s 4672532070 (l 6467715944)) (n 7 (l 6597747751) (s 1178599464 (l 1430257706)))))) (n 5 (n 935346469 (s 4735447206 (l 6438356136)) (n 6 (l 7092679079) (s 1447056999 (l 1723858985)))) (n 281022694 (n 1447059494 (l 7130428390) (l 2021654568)) (n 7 (s 2051047463 (l 2621440041)) (n 356515880 (l 2688548904) (s 440401962 (l 541065260)))))))) (n 4 (n 4 (n 4 (n 4 (l 9252791461) (s 3003172133 (s 4555085991 (l 5662310441)))) (n 1006649829 (s 4974524262 (l 6757127400)) (n 6 (l 7436616295) (s 1455445735 (l 1740636201))))) (n 343938469 (n 5 (s 4995496101 (l 7486948903)) (n 1635804326 (l 7587613542) (l 2101346344))) (n 6 (s 2353040615 (l 2860515369)) (n 448790567 (l 3091202088) (n 8 (l 3829399593) (s 541065257 (s 641728555 (l 742391853)))))))) (n 104859237 (n 5 (n 1648387429 (l 7663111782) (s 2327874983 (l 2839543849))) (n 541073510 (s 2428539238 (l 3204448296)) (n 7 (s 3305158183 (l 4131389481)) (n 641728552 (l 4232052776) (s 742391850 (l 843055148)))))) (n 6 (n 6 (s 3317741287 (l 4143972393)) (n 742391847 (l 4345298984) (s 843055145 (l 943718443)))) (n 138412071 (n 7 (l 4357919463) (s 943718440 (l 1044381738))) (n 8 (l 1145045033) (s 171966505 (s 205520939 (l 4194349)))))))))
def t40 : Tab := (n 37749348 (n 113248292 (n 348132836 (n 1010844196 (s 3007367396 (s 5016467942 (l 6811654504))) (n 5 (s 5079387237 (l 7705055847)) (n 1652581862 (l 7734426086) (l 2105540648)))) (n 5 (n 1673553637 (l 8057388326) (s 2466288615 (l 3007316009))) (n 532684966 (s 2499843494 (l 3405774888)) (n 7 (s 3439380199 (l 4399824937)) (n 650117160 (l 4433379368) (s 775946282 (l 910164012))))))) (n 5 (n 566239717 (n 5 (l 8107720357) (s 2520815334 (l 3422552104))) (n 6 (s 3556822503 (l 4580180009)) (n 780140583 (l 4747952168) (s 910164009 (l 1044381739))))) (n 171966502 (n 813706534 (s 3573600038 (l 4764729384)) (n 7 (l 4865453479) (s 1044381736 (l 1178599466)))) (n 7 (s 1077936167 (l 1312817193)) (n 205520936 (l 1346371624) (s 239075370 (l 272629804))))))) (n 5 (n 188746789 (n 5 (s 2541787109 (s 3594571815 (l 4630511657))) (n 817900902 (s 3644904230 (l 4932501544)) (n 7 (l 4999680999) (s 1048576040 (l 1212153898))))) (n 6 (n 6 (l 5037430311) (s 1115684903 (l 1379926057))) (n 239075367 (l 1447034920) (s 272629801 (l 306184235))))) (n 54525990 (n 272629798 (n 1119888998 (l 5091957030) (l 1451229224)) (n 7 (l 1484783655) (s 306184232 (l 339738666)))) (n 7 (n 339738663 (l 1887436840) (s 373293097 (l 406847531))) (n 71303208 (s 406847528 (l 440401962)) (s 4194346 (s 4194348 (l 4194350))))))))
def t41 : Tab := (n 41943843 (n 3 (n 171969891 (n 3 (n 767573411 (n 3 (s 3561038947 (l 7889631141)) (n 2512437028 (l 8111944548) (s 4785781478 (l 6765517928)))) (n 4 (s 5255557541 (l 8472629351)) (n 1648390501 (l 9504453222) (s 2537593639 (l 3250585641))))) (n 545269668 (n 1698725348 (s 5318475364 (l 9663838886)) (n 5 (l 9898733733) (s 3057697766 (s 4097897960 (l 5003804714))))) (n 5 (s 3091258469 (s 4924189927 (l 6169821225))) (n 952121958 (s 4924198758 (l 7033955560)) (n 7 (l 7138823783) (s 1220542504 (l 1514143786))))))) (n 4 (n 4 (n 4 (l 10192336869) (s 3309363493 (s 4999688551 (l 6203375657)))) (n 1065371493 (s 5561738726 (l 7415643048)) (n 6 (l 8212578599) (s 1547721895 (l 1891631145))))) (n 352327205 (n 5 (s 5641432229 (l 8313243623)) (n 1765830438 (l 8590074598) (s 2311061544 (l 2730491946)))) (n 6 (s 2554370599 (l 3179282473)) (n 465567783 (l 3359637544) (n 8 (l 4198498345) (s 574619689 (s 708837419 (l 843055149))))))))) (n 125831268 (n 364910884 (n 1086343588 (n 3347113124 (l 10251060196) (s 5679180198 (l 7516307880))) (n 5 (s 5830179429 (l 8762038183)) (n 1790996838 (l 9026288678) (s 2327838760 (l 2772434986))))) (n 5 (n 1870690917 (l 9177284646) (s 2726339687 (l 3330277417))) (n 587211558 (s 2806035494 (l 3745513512)) (n 7 (s 3879792679 (l 4819255337)) (n 717226024 (l 5037359144) (s 859832362 (l 1010827308))))))) (n 5 (n 599795749 (n 5 (l 9407972197) (s 2915087974 (l 3766485032))) (n 6 (s 4181785447 (l 5054136361)) (n 864026663 (l 5490343976) (s 1010827305 (l 1161822251))))) (n 180355110 (n 893401126 (s 4219534758 (l 5528092712)) (n 7 (l 5679158311) (s 1161822248 (l 1312817194)))) (n 7 (s 1212153895 (l 1463812137)) (n 222298152 (l 1514143784) (s 272629802 (l 306184236)))))))) (n 4 (n 4 (n 4 (n 4 (s 5909872677 (l 8875286183)) (n 1921022885 (l 9500252390) (s 2772477799 (l 3359637545)))) (n 645933285 (n 5 (l 9596724133) (s 3057695718 (l 3988783144))) (n 6 (s 4383114919 (l 5372903465)) (n 872415271 (l 5758779432) (s 1035993129 (l 1228931115)))))) (n 222301541 (n 5 (s 3078667557 (s 4433447527 (l 5414846505))) (n 994065382 (s 4513140326 (l 6048186408)) (n 7 (l 6136353767) (s 1233125416 (l 1430257706))))) (n 6 (n 6 (l 6199269287) (s 1363148839 (l 1631584297))) (n 272629799 (l 1732247592) (n 8 (l 2134900777) (s 322961449 (s 373293099 (l 406847533)))))))) (n 71303205 (n 5 (n 1006648485 (s 4576055654 (l 6119489576)) (n 6 (l 6367043623) (s 1375731751 (l 1652555817)))) (n 322961446 (n 1426081318 (l 6429958950) (l 1832910888)) (n 7 (s 1883242535 (l 2302672937)) (n 373293096 (l 2353004584) (s 423624746 (l 473956396)))))) (n 6 (n 6 (s 1895825447 (l 2353004585)) (n 423624743 (l 2453667880) (s 473956393 (l 524288043)))) (n 88080423 (n 7 (l 2466250791) (s 524288040 (l 574619690))) (n 8 (l 624951337) (s 104857641 (s 4194347 (l 4194349)))))))))
def t42 : Tab := (n 29360164 (n 79693092 (n 226495908 (n 650127652 (n 1925218148 (s 5972789156 (l 9638665830)) (n 5 (l 9886139237) (s 3099639398 (l 4064280616)))) (n 5 (s 3162557733 (s 4609610791 (l 5737807913))) (n 1010842918 (s 4697697510 (l 6354370600)) (n 7 (l 6534828839) (s 1258291240 (l 1488977962)))))) (n 5 (n 1027620325 (s 4899024934 (l 6446645288)) (n 6 (l 6996206695) (s 1459617831 (l 1753219113)))) (n 327155750 (n 1476415974 (l 7050733478) (l 1950351400)) (n 7 (s 1967128615 (l 2453667881)) (n 390070312 (l 2470445096) (s 457179178 (l 507510828))))))) (n 5 (n 343937317 (n 5 (s 4936774053 (l 7080094247)) (n 1497387814 (l 7163981350) (l 1979711528))) (n 6 (s 2063597607 (l 2604662825)) (n 457179175 (l 2688548904) (s 524288041 (l 591396907))))) (n 104857638 (n 473956390 (s 2084587494 (l 2717909032)) (n 7 (l 2785017895) (s 591396904 (l 658505770)))) (n 7 (n 608174119 (l 3573547048) (s 725614633 (l 792723499))) (n 121634856 (s 742391848 (l 859832362)) (s 138412074 (s 4194348 (l 4194350)))))))) (n 5 (n 121634853 (n 5 (n 1514165285 (l 7235285478) (s 2101346343 (l 2667577385))) (n 478150694 (s 2134927654 (l 2835349544)) (n 7 (l 2868903975) (s 608174120 (l 692060202))))) (n 6 (n 6 (l 2906652711) (n 641728551 (l 3808428072) (s 775946281 (l 859832363)))) (n 138412071 (n 7 (l 3846176807) (s 809500712 (l 943718442))) (n 8 (l 977272873) (s 155189289 (s 171966507 (l 4194349))))))) (n 37748774 (n 155189286 (n 645922854 (s 2957010278 (l 3879731240)) (n 7 (l 3930062887) (s 826277928 (l 977272874)))) (n 7 (s 843055143 (l 1027604521)) (n 171966504 (l 1044381736) (s 188743722 (l 205520940))))) (n 7 (n 188743719 (l 1061158952) (s 205520937 (l 222298155))) (n 4194344 (s 222298152 (l 239075370)) (n 9 (l 255852585) (s 4194346 (s 4194348 (l 4194350)))))))))
def t43 : Tab := (n 125831459 (n 3 (n 545270435 (n 3 (n 2512440419 (s 8334249380 (l 15842156454)) (n 4 (l 17624794213) (s 5381388453 (s 8665570983 (l 11446430697))))) (n 1749057956 (n 5603698468 (l 18065203108) (s 10230078630 (l 14348937256))) (n 5 (s 10481757093 (l 16991397095)) (n 3141585318 (l 16991421926) (s 4290838888 (l 5389680682)))))) (n 4 (n 4 (s 11127684133 (l 17268224807)) (n 3510693925 (l 19025682278) (s 5335238375 (l 6681526313)))) (n 1107315173 (n 5 (l 19302518245) (s 5997953638 (s 8048992808 (l 9839837226)))) (n 6 (s 8954980775 (l 11123294249)) (n 1598054631 (l 12188835112) (s 2034237481 (l 2436890667))))))) (n 377494116 (n 1157649252 (n 3573611748 (s 11341597796 (l 19440922342)) (n 5 (l 20132998757) (s 6157339302 (s 8199990184 (l 9911140394))))) (n 5 (s 6329316325 (s 9630273127 (l 11811160105))) (n 1954576934 (s 9814838630 (l 13593947816)) (n 7 (l 13992425959) (s 2503999528 (l 3032481834)))))) (n 5 (n 2009106725 (s 10313964646 (l 13820443688)) (n 6 (l 15024238887) (s 2973807335 (l 3674210345)))) (n 603989094 (n 3057698406 (l 15275902310) (l 4064280616)) (n 7 (s 4253091879 (l 5255462953)) (n 759169064 (l 5557452840) (s 926941226 (l 1128267820)))))))) (n 4 (n 4 (n 4 (n 4 (l 20527268901) (s 6622919461 (s 9756104359 (l 12012486697)))) (n 2155908581 (s 10938920614 (l 14286018920)) (n 6 (l 15946991719) (s 3049305959 (l 3711959081))))) (n 692071717 (n 5 (s 11060560229 (l 16311900903)) (n 3410024486 (l 16651653862) (l 4370464808))) (n 6 (s 4806748455 (l 5876219945)) (n 947912743 (l 6345981992) (n 8 (l 7923040297) (s 1145045033 (s 1363148843 (l 1581252653)))))))) (n 230690277 (n 5 (n 3489717989 (l 16957840294) (s 4991299559 (l 5955911721))) (n 1077953062 (s 5104550950 (l 6798966824)) (n 7 (s 7025569831 (l 8610906153)) (n 1367343144 (l 9063890984) (s 1589641258 (l 1816133676)))))) (n 6 (n 6 (s 7252063975 (l 8837398569)) (n 1480589351 (l 9516875816) (s 1816133673 (l 2042626091)))) (n 289407015 (n 7 (l 9630204967) (s 1900019752 (l 2269118506))) (n 8 (l 2353004585) (s 356515881 (s 423624747 (l 457179181)))))))))
def t44 : Tab := (n 88081764 (n 243273764 (n 713043812 (n 2193658212 (s 6681642788 (s 11123474214 (l 14520903656))) (n 5 (s 11345782437 (l 16819423271)) (n 3527465958 (l 17209510630) (l 4471128104)))) (n 5 (n 3640715557 (l 17758970150) (s 5238766567 (l 6312427561))) (n 1115702374 (s 5389767462 (l 7117733928)) (n 7 (s 7335953447 (l 9047113769)) (n 1388314664 (l 9516875816) (s 1648361514 (l 1933574188))))))) (n 5 (n 1161841445 (n 5 (l 18216153445) (s 5540763430 (l 7289700392))) (n 6 (s 7856052263 (l 9659482153)) (n 1614807079 (l 10322182184) (s 1946157097 (l 2243952683))))) (n 360710182 (n 1690331430 (s 7893801766 (l 10510925864)) (n 7 (l 10624305127) (s 2134900776 (l 2545942570)))) (n 7 (s 2269118503 (l 2705326121)) (n 432013352 (l 2839543848) (s 507510826 (l 574619692))))))) (n 5 (n 381687845 (n 5 (s 5712730725 (s 7948328359 (l 9885974569))) (n 1765829478 (s 8174823334 (l 10783555624)) (n 7 (l 10993432551) (s 2193621032 (l 2600468522))))) (n 6 (n 6 (l 11144428903) (s 2420113447 (l 2864709673))) (n 507510823 (l 3074424872) (s 583008297 (l 658505771))))) (n 113246246 (n 541065254 (n 2457883686 (l 11328980646) (l 3149922344)) (n 7 (l 3225419815) (s 658505768 (l 734003242)))) (n 7 (n 692060199 (l 4106223656) (s 809500713 (l 884998187))) (n 138412072 (s 843055144 (l 960495658)) (s 155189290 (s 4194348 (l 4194350))))))))
def t45 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (s 11643582245 (l 17213692775)) (n 3720408805 (l 18534929382) (s 5352014567 (l 6467616809)))) (n 1212173413 (n 5 (l 18811760485) (s 5784037926 (l 7625244712))) (n 6 (s 8225157927 (l 10162798633)) (n 1665138727 (l 10825498664) (s 2000683049 (l 2353004587)))))) (n 406853861 (n 5 (s 5880509669 (s 8401321191 (l 10427039785))) (n 1849716646 (s 8611044838 (l 11421089832)) (n 7 (l 11849094887) (s 2327838760 (l 2759852074))))) (n 6 (n 6 (l 12138504167) (s 2537553959 (l 3049259049))) (n 520093735 (l 3242197032) (s 616562729 (l 708837419)))))) (n 138412069 (n 5 (n 1870688485 (s 8854315878 (l 11676942376)) (n 6 (l 12541162279) (s 2600468519 (l 3141533737)))) (n 591396902 (n 2646639334 (l 12662798502) (l 3451912232)) (n 7 (l 3510632487) (s 717226024 (l 817889322))))) (n 6 (n 6 (l 3573547047) (n 775946279 (l 4626317352) (s 918552617 (l 1019215915)))) (n 163577895 (n 7 (l 4689231911) (s 977272872 (l 1119879210))) (n 8 (l 1178599465) (s 188743721 (s 205520939 (l 4194349)))))))) (n 46137381 (n 5 (n 603985189 (n 5 (s 8950785701 (l 12729908583)) (n 2696971558 (l 12859934118) (l 3548381224))) (n 6 (l 3678404647) (n 801112103 (l 4794089512) (s 952107049 (l 1069547563))))) (n 188743718 (n 826277926 (s 3728769190 (l 4890558504)) (n 7 (l 4961861671) (s 1035993128 (l 1203765290)))) (n 7 (n 1061158951 (l 6425673768) (s 1287651369 (l 1455423531))) (n 213909544 (s 1312817192 (l 1539309610)) (s 239075370 (s 255852588 (l 4194350))))))) (n 6 (n 6 (n 6 (l 5045747751) (n 1086324775 (l 6580863016) (s 1321205801 (l 1505755179)))) (n 239075367 (n 7 (l 6664749095) (s 1371537448 (l 1623195690))) (n 8 (l 1673527337) (s 264241193 (s 289407019 (l 306184237)))))) (n 54525991 (n 7 (s 1396703271 (l 1707081769)) (n 289407016 (l 1732247592) (s 314572842 (l 339738668)))) (n 8 (s 339738665 (l 364904491)) (n 4194345 (l 390070314) (s 4194347 (s 4194349 (l 4194351)))))))))
def t46 : Tab := (n 20971556 (n 54525988 (n 142607652 (n 411048228 (n 1216368676 (n 3783325284 (s 11769417188 (l 18904037478)) (n 5 (l 19398981541) (s 5922451366 (l 7822377000)))) (n 5 (s 6107008293 (s 8795590887 (l 10955522089))) (n 1891660326 (s 9068233766 (l 12008292392)) (n 7 (l 12595693351) (s 2407530536 (l 2864709674)))))) (n 5 (n 1954577701 (s 9382807974 (l 12276727848)) (n 6 (l 13367452903) (s 2722103335 (l 3334471721)))) (n 612368422 (n 2843783142 (l 13459728998) (l 3636461608)) (n 7 (s 3816816679 (l 4609540137)) (s 746586152 (s 868220970 (l 977272876))))))) (n 5 (n 620764901 (n 5 (s 9668025253 (l 13564587815)) (n 2948641574 (l 13874980006) (l 3741319208))) (n 6 (s 4051697703 (l 4911530025)) (n 851443751 (l 5184159784) (s 1010827305 (l 1136656427))))) (n 197132326 (n 859832358 (s 4106259750 (l 5326766120)) (n 7 (l 5419040807) (s 1103101992 (l 1279262762)))) (n 7 (n 1111490599 (l 6962544680) (s 1371537449 (l 1547698219))) (n 230686760 (s 1379926056 (l 1639972906)) (s 255852586 (s 272629804 (l 4194350)))))))) (n 5 (n 205520933 (n 5 (n 2978002085 (l 14273441126) (s 4148166695 (l 5066719273))) (n 880803878 (s 4190162278 (l 5511315496)) (n 7 (l 5553258535) (s 1145045032 (l 1329594410))))) (n 6 (n 6 (l 5649727527) (n 1186988071 (l 7348420648) (s 1463812137 (l 1665138731)))) (n 264241191 (n 7 (l 7444889639) (s 1505755176 (l 1799356458))) (n 8 (l 1841299497) (s 297795625 (s 322961451 (l 339738669))))))) (n 62914598 (n 272629798 (n 1207959590 (s 5733663654 (l 7495221288)) (n 7 (l 7579107367) (s 1547698216 (l 1849688106)))) (n 7 (s 1581252647 (l 1933574185)) (n 331350056 (l 1967128616) (s 364904490 (l 390070316))))) (n 7 (n 339738663 (l 2009071656) (s 398458921 (l 432013355))) (n 71303208 (s 406847528 (l 465567786)) (n 9 (l 473956393) (s 4194346 (s 4194348 (l 4194350))))))))) (n 5 (n 71303205 (n 5 (n 897589093 (n 5 (l 14378305829) (s 4253077670 (l 5666504744))) (n 6 (l 5800722471) (n 1224736807 (l 7566524456) (s 1522532393 (l 1732247595))))) (n 281018406 (n 1241514022 (s 5863688486 (l 7721713704)) (n 7 (l 7813988391) (s 1614807080 (l 1925185578)))) (n 7 (s 1631584295 (l 2017460265)) (n 348127272 (l 2034237480) (s 381681706 (l 406847532)))))) (n 6 (n 6 (n 6 (l 7939817511) (s 1669333031 (l 2076180521))) (n 364904487 (l 2143289384) (s 432013353 (l 465567787)))) (n 79691815 (n 7 (l 2181038119) (s 448790568 (l 515899434))) (n 8 (l 532676649) (s 88080425 (s 4194347 (l 4194349))))))) (n 4194342 (n 88080422 (n 373293094 (n 1702887462 (l 8057328166) (l 2197815336)) (n 7 (l 2231369767) (s 465567784 (l 532676650)))) (n 7 (s 473956391 (l 566231081)) (n 96469032 (l 574619688) (s 104857642 (l 4194348))))) (n 7 (n 104857639 (l 591396904) (s 113246249 (l 121634859))) (n 4194344 (s 121634856 (l 130023466)) (n 9 (l 138412073) (s 4194346 (s 4194348 (l 4194350)))))))))
def t47 : Tab := (n 88081955 (n 3 (n 377494883 (n 3 (n 1749061347 (n 3 (s 8334265123 (l 18505611813)) (n 5826003300 (l 19537449124) (s 10464962342 (l 14827097192)))) (n 4 (s 11802985253 (l 18291651367)) (n 3636524837 (l 20384662182) (s 5528180007 (l 7159676969))))) (n 1207981860 (n 3858831460 (s 12243394148 (l 21085120614)) (n 5 (l 21852707685) (s 6597748134 (s 8824951592 (l 10695475242))))) (n 5 (s 6849418085 (s 10397843303 (l 12838764585))) (n 2038464486 (s 10536268454 (l 14663512168)) (n 7 (l 14835492839) (s 2696937512 (l 3250585642))))))) (n 4 (n 4 (n 4 (l 22586710309) (s 7273047013 (s 10674671015 (l 13157531689)))) (n 2306906405 (s 11844909990 (l 15758241640)) (n 6 (l 17394056615) (s 3300968231 (l 4018143273))))) (n 734015397 (n 5 (s 12033665573 (l 17897381671)) (n 3695241574 (l 18342002470) (s 4752146472 (l 5830082602)))) (n 6 (s 5263933543 (l 6392119337)) (n 1019215911 (l 6928990248) (n 8 (l 8698986537) (s 1220542505 (s 1488977963 (l 1774190637))))))))) (n 255856996 (n 784348708 (n 2369824228 (n 7486960676 (l 22859357156) (s 12172069670 (l 16035069928))) (n 5 (s 12650232421 (l 18664947751)) (n 3854627238 (l 19243780966) (s 4911530024 (l 5918162986))))) (n 5 (n 4034989605 (l 20275591142) (s 5779840231 (l 6912213033))) (n 1224755878 (s 6048284518 (l 7818182696)) (n 7 (s 8254519975 (l 9965666345)) (n 1518338088 (l 10649337896) (s 1824522282 (l 2151677996))))))) (n 5 (n 1287672613 (n 5 (l 20548227877) (s 6283169382 (l 8044675112))) (n 6 (s 8841732839 (l 10649337897)) (n 1753219111 (l 11668553768) (s 2160066601 (l 2495610923))))) (n 381681702 (n 1858106214 (s 9013704486 (l 12008292392)) (n 7 (l 12348224551) (s 2332033064 (l 2835349546)))) (n 7 (s 2499805223 (l 2977955881)) (n 465567784 (l 3145728040) (s 566231082 (l 650117164)))))))) (n 4 (n 4 (n 4 (n 4 (s 13044502565 (l 19063414311)) (n 4257289573 (l 20732782374) (s 5905671463 (l 7117733929)))) (n 1375754213 (n 5 (l 21097701669) (s 6685825382 (l 8396996648))) (n 6 (s 9265360679 (l 11165237289)) (n 1828716583 (l 12121538600) (s 2210398249 (l 2613051435)))))) (n 440409061 (n 5 (s 6807464997 (s 9630269863 (l 11492393001))) (n 2046853222 (s 9856771814 (l 13027508264)) (n 7 (l 13380038823) (s 2545942568 (l 3066036266))))) (n 6 (n 6 (l 13707197607) (s 2835349543 (l 3351248937))) (n 574619687 (l 3623878696) (n 8 (l 4496293929) (s 683671593 (s 792723499 (l 876609581)))))))) (n 146800677 (n 5 (n 2118158117 (s 10129403814 (l 13140754472)) (n 6 (l 14168577127) (s 2948595751 (l 3451912233)))) (n 645922854 (n 3061890342 (l 14508318374) (l 3854565416)) (n 7 (s 4081057831 (l 4869586985)) (n 796917800 (l 5096079400) (s 910164010 (l 1019215916)))))) (n 6 (n 6 (s 4194304039 (l 4987027497)) (n 855638055 (l 5326766120) (s 1023410217 (l 1136656427)))) (n 180355111 (n 7 (l 5440012327) (s 1082130472 (l 1249902634))) (n 8 (l 1308622889) (s 213909545 (s 230686763 (l 4194349)))))))))
def t48 : Tab := (n 58720292 (n 159386148 (n 461381156 (n 1413503844 (n 4316012900 (s 13245841892 (l 21374520038)) (n 5 (l 22209213733) (s 6870378982 (l 8640266280)))) (n 5 (s 7071712613 (s 9953238631 (l 12058624041))) (n 2155906086 (s 10255238566 (l 13430161448)) (n 7 (l 14005000551) (s 2650800168 (l 3175088170)))))) (n 5 (n 2231406053 (s 10691451878 (l 13895729192)) (n 6 (l 14881625447) (s 3087007783 (l 3665821737)))) (n 683671590 (n 3204498790 (l 15254927270) (l 4051697704)) (n 7 (s 4278190119 (l 5142216745)) (n 826277928 (l 5368709160) (s 968884266 (l 1094713388))))))) (n 5 (n 721431845 (n 5 (s 10985057317 (l 15410112551)) (n 3313551718 (l 15749862758) (l 4206886952))) (n 6 (s 4546625575 (l 5473566761)) (n 935329831 (l 5813305384) (s 1124073513 (l 1270874155))))) (n 218103846 (n 1010827302 (s 4596997798 (l 5968494632)) (n 7 (l 6064963623) (s 1220542504 (l 1426063402)))) (n 7 (n 1296039975 (l 7788822568) (s 1522532393 (l 1728053291))) (n 255852584 (s 1598029864 (l 1824522282)) (s 289407018 (s 306184236 (l 4194350)))))))) (n 5 (n 239075365 (n 5 (n 3426798757 (l 16114770150) (s 4638900263 (l 5687476265))) (n 1048576038 (s 4752212454 (l 6165626920)) (n 7 (l 6278873127) (s 1262485544 (l 1484783658))))) (n 6 (n 6 (l 6371147815) (n 1375731751 (l 8275361832) (s 1623195689 (l 1862271019)))) (n 293601319 (n 7 (l 8367636519) (s 1736441896 (l 2000683050))) (n 8 (l 2113929257) (s 331350057 (s 364904491 (l 381681709))))))) (n 71303206 (n 314572838 (n 1413480486 (s 6526394278 (l 8426356776)) (n 7 (l 8581546023) (s 1778384936 (l 2059403306)))) (n 7 (s 1816133671 (l 2214592553)) (n 369098792 (l 2252341288) (s 406847530 (l 440401964))))) (n 7 (n 390070311 (l 2294284328) (s 444596265 (l 482345003))) (n 79691816 (s 465567784 (l 520093738)) (n 9 (l 541065257) (s 4194346 (s 4194348 (l 4194350)))))))))
def t49 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 22947426405) (s 7331763685 (s 10347508135 (l 12461277225)))) (n 2311099301 (s 11207360038 (l 14596177960)) (n 6 (l 15607251111) (s 3204448295 (l 3825205289))))) (n 754986597 (n 5 (s 11484191141 (l 16202847207)) (n 3477132966 (l 16664238118) (l 4424990760))) (n 6 (s 4777312295 (l 5775556649)) (n 989855783 (l 6127878184) (s 1178599465 (l 1354760235)))))) (n 251658277 (n 5 (n 3573604709 (l 17180144294) (s 4940890151 (l 5997854761))) (n 1098907686 (s 5121326246 (l 6513754152)) (n 7 (l 6887047207) (s 1342177320 (l 1577058346))))) (n 6 (n 6 (l 7038042151) (n 1451229223 (l 9013559336) (s 1728053289 (l 1979711531)))) (n 310378535 (n 7 (l 9164554279) (s 1837105192 (l 2130706474))) (n 8 (l 2239758377) (s 356515881 (s 390070315 (l 406847533)))))))) (n 83886117 (n 5 (n 1119889253 (n 5 (l 17645718885) (s 5284905510 (l 6731857960))) (n 6 (l 7268728871) (n 1505755175 (l 9328132136) (s 1795162153 (l 2063597611))))) (n 343932966 (n 1539309606 (s 7361068262 (l 9546235944)) (n 7 (l 9709813799) (s 1958740008 (l 2281701418)))) (n 7 (s 1992294439 (l 2445279273)) (n 411041832 (l 2478833704) (s 457179178 (l 490733612)))))) (n 6 (n 6 (n 6 (l 9869197351) (s 2046820391 (l 2512388137))) (n 444596263 (l 2600468520) (s 511705129 (l 557842475)))) (n 96469031 (n 7 (l 2654994471) (s 545259560 (l 612368426))) (n 8 (l 645922857) (s 104857641 (s 4194347 (l 4194349)))))))) (n 29360165 (n 5 (n 356515877 (n 5 (s 5356209509 (l 7440695335)) (n 1577058342 (s 7524685030 (l 9881780264)) (n 7 (l 9965666343) (s 2038431784 (l 2373976106))))) (n 6 (n 6 (l 10137632807) (s 2122317863 (l 2617245737))) (n 461373479 (l 2701131816) (s 536870953 (l 583008299))))) (n 109051942 (n 473956390 (n 2160066598 (l 10301300710) (l 2780823592)) (n 7 (l 2831155239) (s 587202600 (l 662700074)))) (n 7 (n 599785511 (l 3615490088) (s 713031721 (l 788529195))) (n 121634856 (s 725614632 (l 838860842)) (s 130023466 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (l 2894069799) (n 616562727 (l 3716153384) (s 738197545 (l 813695019)))) (n 134217767 (n 7 (l 3779067943) (s 767557672 (l 889192490))) (n 8 (l 918552617) (s 146800681 (s 155189291 (l 4194349)))))) (n 4194343 (n 7 (s 784334887 (l 943718441)) (n 159383592 (l 960495656) (s 171966506 (l 180355116)))) (n 8 (s 184549417 (l 197132331)) (n 4194345 (l 209715242) (s 4194347 (s 4194349 (l 4194351)))))))))
def t50 : Tab := (n 33554468 (n 88080420 (n 255854884 (n 759181860 (n 2374015780 (s 7457598628 (s 11576468134 (l 15116271656))) (n 5 (s 11958160165 (l 17012368807)) (n 3615546406 (l 17691858534) (l 4622123048)))) (n 5 (n 3741381157 (l 18253904102) (s 5184159783 (l 6329204777))) (n 1140850726 (s 5482041894 (l 6845104168)) (n 7 (l 7335837735) (s 1421869096 (l 1665138730)))))) (n 5 (n 1203784485 (n 5 (l 18836921573) (s 5645621158 (l 7088373800))) (n 6 (l 7742685223) (n 1585446951 (l 9936306216) (s 1908408361 (l 2197815339))))) (n 364904486 (n 1694498854 (s 7835028774 (l 10166992936)) (n 7 (l 10330570791) (s 2071986216 (l 2428502058)))) (n 7 (s 2181038119 (l 2592079913)) (n 436207656 (l 2701131816) (s 490733610 (l 524288044))))))) (n 5 (n 369098789 (n 5 (s 5809203621 (l 7914651687)) (n 1749024806 (s 8216771366 (l 10510925864)) (n 7 (l 11035213863) (s 2151677992 (l 2529165354))))) (n 6 (n 6 (l 11278483495) (s 2315255847 (l 2772434985))) (n 490733607 (l 2936012840) (s 570425385 (l 624951339))))) (n 117440550 (n 494927910 (n 2369781798 (l 11521853286) (l 3015704616)) (n 7 (l 3070230567) (s 624951336 (l 704643114)))) (n 7 (n 629145639 (l 3904897064) (s 759169065 (l 838860843))) (n 130023464 (s 763363368 (l 893386794)) (s 138412074 (s 4194348 (l 4194350)))))))) (n 5 (n 121634853 (n 5 (n 1774206309 (s 8460043238 (l 10796138536)) (n 6 (l 11634999335) (s 2394947623 (l 2885681193)))) (n 515899430 (n 2420113446 (l 11781903398) (l 3128950824)) (n 7 (l 3154116647) (s 650117160 (l 738197546))))) (n 6 (n 6 (l 3233808423) (n 675282983 (l 4135583784) (s 817889321 (l 905969707)))) (n 150994983 (n 7 (l 4215275559) (s 843055144 (l 985661482))) (n 8 (l 1010827305) (s 163577897 (s 171966507 (l 4194349))))))) (n 37748774 (n 155189286 (n 696254502 (s 3284140070 (l 4248829992)) (n 7 (l 4299161639) (s 868220968 (l 1019215914)))) (n 7 (s 889192487 (l 1069547561)) (n 184549416 (l 1090519080) (s 197132330 (l 205520940))))) (n 7 (n 188743719 (l 1115684904) (s 218103849 (l 230686763))) (n 4194344 (s 222298152 (l 251658282)) (n 9 (l 255852585) (s 4194346 (s 4194348 (l 4194350)))))))))
def t51 : Tab := (n 5 (n 41943077 (n 5 (n 528482341 (n 5 (s 8539742117 (l 11895046183)) (n 2474639398 (l 12360809126) (l 3242197032))) (n 6 (l 3321888807) (n 704643111 (l 4265607208) (s 851443753 (l 947912747))))) (n 163577894 (n 717226022 (s 3376414758 (l 4378853416)) (n 7 (l 4433379367) (s 905969704 (l 1061158954)))) (n 7 (s 918552615 (l 1115684905)) (n 192938024 (l 1128267816) (s 205520938 (l 213909548)))))) (n 6 (n 6 (n 6 (l 4521459751) (s 947912743 (l 1149239337))) (n 205520935 (l 1191182376) (s 234881065 (l 247463979)))) (n 46137383 (n 7 (l 1220542503) (s 247463976 (l 276824106))) (n 8 (l 289407017) (s 4194345 (s 4194347 (l 4194349))))))) (n 4194342 (n 50331686 (n 213909542 (n 968884262 (l 4601151526) (l 1228931112)) (n 7 (l 1249902631) (s 255852584 (l 285212714)))) (n 7 (s 264241191 (l 306184233)) (n 54525992 (l 314572840) (s 4194346 (l 4194348))))) (n 7 (n 58720295 (l 322961448) (s 62914601 (l 4194347))) (n 4194344 (s 67108904 (l 71303210)) (n 9 (l 75497513) (s 4194346 (s 4194348 (l 4194350))))))))
def t52 : Tab := (n 255857763 (n 3 (n 1207985251 (n 3 (n 5826019043 (n 3 (s 672099 (l 1232677)) (n 20569281060 (l 1342116) (s 37363493990 (l 833000)))) (n 4 (s 42061225381 (l 1038951)) (n 12683802853 (l 1211046) (s 18643989287 (l 24759362665))))) (n 4081136292 (n 13715624420 (s 43554453156 (l 1255974)) (n 5 (l 1372261) (s 22880307878 (l 30975420648)))) (n 5 (s 23656292133 (s 36319058087 (l 708969))) (n 6832631878 (s 36885330022 (l 809256)) (n 7 (l 852519) (s 9303111528 (l 11475615786))))))) (n 4 (n 4 (n 4 (l 1422309) (s 25275295301 (s 37585762023 (l 739369)))) (n 7830900901 (s 41092298918 (l 889384)) (n 6 (l 1005223) (s 11463213863 (l 14243856425))))) (n 2432737349 (n 5 (s 41209796773 (l 1057895)) (n 12662813222 (l 1137510) (s 17066885416 (l 20359151658)))) (n 6 (s 18354565927 (l 23202889769)) (n 3493909863 (l 24637725864) (s 4320133161 (l 5209325611))))))) (n 834681348 (n 2655040580 (n 8166452228 (n 25732516772 (l 1404996) (s 41843087014 (l 908392))) (n 5 (s 44619774629 (l 1075751)) (n 13258414054 (l 1152870) (s 17545047848 (l 20971520042))))) (n 5 (n 13715615653 (l 1206310) (s 20527249575 (l 25077743657))) (n 4169205158 (s 21164809446 (l 28714649576)) (n 7 (l 29473842023) (n 5335154728 (l 596520) (l 6442450986)))))) (n 5 (n 4370538341 (n 5 (l 1252517) (s 22171467110 (l 29838741352))) (n 6 (l 32279883431) (n 6232832487 (l 677672) (l 7524581417)))) (n 1308643430 (n 6446748518 (s 33085229862 (l 705704)) (n 7 (l 746535) (l 8434745384))) (n 7 (s 8728482983 (l 10871636009)) (n 1627389992 (l 11307843624) (s 1962934314 (l 2373976108)))))))) (n 4 (n 4 (n 4 (n 4 (s 46054254693 (l 1103847)) (n 14424452485 (l 1233830) (s 21047351463 (l 25786581033)))) (n 4622200837 (n 5 (l 1321445) (s 23547203302 (l 30686004136))) (n 6 (l 33533991207) (n 6509660231 (l 694504) (l 7818182697))))) (n 1480613733 (n 5 (s 24327370725 (l 35715055847)) (n 7252069350 (s 36545562086 (l 752104)) (n 7 (l 789543) (l 9252634664)))) (n 6 (n 6 (l 826855) (s 10146181607 (l 12289310761))) (n 1996488743 (l 13396607016) (n 8 (l 16768827433) (s 2428502057 (s 2898264107 (l 3376414765)))))))) (n 482352741 (n 5 (n 7415659109 (s 37770311590 (l 767272)) (n 6 (l 838567) (s 10649506663 (l 12687769641)))) (n 2223016486 (n 11270276326 (l 872294) (l 14466154536)) (n 7 (s 15296863911 (l 18371051561)) (n 2776629288 (l 19453181992) (s 3405774890 (l 3909091372)))))) (n 6 (n 6 (s 15569505319 (l 18882756649)) (n 3061841959 (l 20728250408) (s 3678404649 (l 4420796459)))) (n 612368423 (n 7 (l 20971851815) (s 3946840104 (l 4664066090))) (n 8 (l 4932501545) (s 746586153 (s 889192491 (l 989855789)))))))))
def t53 : Tab := (n 171969380 (n 532685284 (n 1539337252 (n 4836114500 (n 14697099332 (s 841828 (l 1274534)) (n 5 (l 1367781) (s 23769514662 (l 31692651944)))) (n 5 (s 24889420453 (l 36302272935)) (n 7554063206 (s 37086642918 (l 773928)) (n 7 (l 810855) (l 9529458728))))) (n 5 (n 7826700933 (s 39552929638 (l 812072)) (n 6 (l 885863) (s 11115078887 (l 13270777897)))) (n 2382402182 (n 11429663014 (l 940070) (l 14973665320)) (n 7 (s 15611442535 (l 19092471849)) (n 2910847016 (l 20048773160) (s 3514826794 (l 4123000876))))))) (n 5 (n 2558566949 (n 5 (s 40404396389 (l 907431)) (n 12461473190 (l 958950) (l 15707668520))) (n 6 (s 17104637479 (l 20522729513)) (n 3401580583 (l 22234005544) (s 4022337577 (l 4819255339))))) (n 746586150 (n 3632323942 (s 17444388710 (l 23106420776)) (n 7 (l 23505246375) (s 4475322408 (l 5263851562)))) (n 7 (s 4789895207 (l 5700059177)) (n 914358312 (l 6014631976) (s 1077936170 (l 1228931116))))))) (n 5 (n 801124709 (n 5 (n 12461480165 (l 978982) (s 17490519207 (l 21139292201))) (n 3745573990 (s 18056763174 (l 23475519528)) (n 7 (l 24075680871) (s 4647288872 (l 5435818026))))) (n 6 (n 6 (l 25040379815) (s 5213519911 (l 6060769321))) (n 1027604519 (n 7 (l 503527) (l 6627000360)) (s 1249902633 (l 1417674795))))) (n 234881062 (n 1111490598 (n 5314267878 (l 25438845158) (n 7 (l 512551) (l 6798966824))) (n 7 (l 7138705447) (s 1350565928 (l 1589641258)))) (n 7 (n 1434452007 (l 9063890984) (s 1690304553 (l 1929379883))) (n 285212712 (s 1774190632 (l 2030043178)) (s 327155754 (s 343932972 (l 4194350))))))))
def t54 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (l 1422309) (s 25774439589 (l 37673830631))) (n 8212582469 (s 40832210918 (l 835304)) (n 6 (l 910695) (s 11513545447 (l 13740539945))))) (n 2722146661 (n 5 (s 42207986917 (l 957159)) (n 12524394278 (l 1009638) (l 16231956520))) (n 6 (s 17486328231 (l 21357396009)) (n 3539992615 (l 23035117608) (s 4215275561 (l 5024776235)))))) (n 847263269 (n 5 (n 12889313573 (l 1040550) (s 18509753959 (l 22334668841))) (n 3967873094 (s 19122136422 (l 24834474024)) (n 7 (l 25728260775) (s 4877975592 (l 5775556650))))) (n 6 (n 6 (l 26340647399) (s 5356126247 (l 6387925033))) (n 1086324775 (n 7 (l 559527) (l 6866075688)) (s 1308622889 (l 1514143787)))))) (n 281018405 (n 5 (n 4089512677 (n 5 (l 1078309) (s 19910674534 (l 25660751912))) (n 6 (l 27372456103) (s 5666504743 (l 6631194665)))) (n 1249902630 (n 5821785126 (l 27959675558) (n 7 (l 587559) (l 7419723816))) (n 7 (l 7730102311) (s 1480589352 (l 1757413418))))) (n 6 (n 6 (n 6 (l 597479) (l 7931428903)) (n 1644167207 (l 10137632808) (s 1916796969 (l 2210398251)))) (n 343932967 (n 7 (l 10297016359) (s 2080374824 (l 2369781802))) (n 8 (l 2533359657) (s 398458921 (s 440401963 (l 457179181)))))))) (n 92274725 (n 5 (n 1291866405 (n 5 (s 20367864037 (l 28190355047)) (n 6044085478 (l 28869847910) (n 7 (l 600679) (l 7650410536)))) (n 6 (n 6 (l 613799) (l 8183087143)) (n 1702887463 (l 10485760040) (s 1988100137 (l 2306867243))))) (n 385876006 (n 1816133670 (n 8355175462 (l 622182) (l 10758389800)) (n 7 (l 10938744871) (s 2210398248 (l 2537553962)))) (n 7 (n 2323644455 (l 14080278568) (s 2759852073 (l 3103785003))) (n 457179176 (s 2873098280 (l 3326083114)) (s 511705130 (s 553648172 (l 570425390))))))) (n 6 (n 6 (n 6 (l 11182014503) (n 2382364711 (l 14428405800) (s 2831155241 (l 3200253995)))) (n 499122215 (n 7 (l 14671675431) (s 3003121704 (l 3493855274))) (n 8 (l 3665821737) (s 570425385 (s 624951339 (l 666894381)))))) (n 109051943 (n 7 (s 3061841959 (l 3737124905)) (n 612368424 (l 3795845160) (s 683671594 (l 738197548)))) (n 8 (s 725614633 (l 796917803)) (n 117440553 (l 838860842) (s 4194347 (s 4194349 (l 4194351)))))))))
def t55 : Tab := (n 37748772 (n 104857636 (n 293606116 (n 885012900 (n 2780869988 (n 8413921764 (s 26609135716 (s 42807759782 (l 868392))) (n 5 (s 44749768741 (l 990631)) (n 13166131942 (l 1051622) (l 16961765416)))) (n 5 (n 14000812901 (l 1114726) (s 19143103655 (l 23215472681))) (n 4152426662 (s 19923259558 (l 25736249384)) (n 7 (l 26743297639) (s 5104468008 (l 6064963626)))))) (n 5 (n 4353757221 (n 5 (l 1155877) (s 20887965670 (l 27120369704))) (n 6 (l 28727239911) (s 5872025639 (l 6987710505)))) (n 1312817190 (n 6132168102 (l 29461265510) (n 7 (l 624807) (l 7721713704))) (n 7 (s 8120172583 (l 9818865705)) (s 1568669736 (s 1853882410 (l 2101346348))))))) (n 5 (n 1371559013 (n 5 (s 21462602533 (l 29830355559)) (n 6358666214 (l 30958647590) (n 7 (l 644775) (l 8090812456)))) (n 6 (n 6 (l 671527) (s 8753512487 (l 10540285993))) (n 1795162151 (l 11202986024) (s 2113929257 (l 2453667883))))) (n 406847526 (n 1900019750 (n 8980147174 (l 691110) (l 11450449960)) (n 7 (l 12025069607) (s 2340421672 (l 2701131818)))) (n 7 (n 2445279271 (l 15325986856) (s 2927624233 (l 3305111595))) (n 486539304 (s 3032481832 (l 3531604010)) (s 549453866 (s 591396908 (l 608174126)))))))) (n 5 (n 444596261 (n 5 (n 6530636837 (l 31935933926) (n 6 (l 686439) (s 9068085287 (l 10896801833)))) (n 1967128614 (n 9340860774 (l 712614) (l 11874074664)) (n 7 (l 12360613927) (s 2428502056 (l 2810183722))))) (n 6 (n 6 (l 12708741159) (n 2600468519 (l 16252928040) (s 3124756521 (l 3548381227)))) (n 549453863 (n 7 (l 16567500839) (s 3296722984 (l 3862954026))) (n 8 (l 4034920489) (s 637534249 (s 700448811 (l 742391853))))))) (n 130023462 (n 587202598 (n 2663383078 (s 12935384358 (l 16676552744)) (n 7 (l 16936599591) (s 3384803368 (l 3972005930)))) (n 7 (s 3447717927 (l 4232052777)) (n 700448808 (l 4294967336) (s 788529194 (l 851443756))))) (n 7 (n 738197543 (l 4383047720) (s 851443753 (l 939524139))) (n 146800680 (s 889192488 (l 1002438698)) (n 9 (l 1040187433) (s 155189290 (s 4194348 (l 4194350))))))))) (n 5 (n 142606373 (n 5 (n 2021678629 (n 5 (s 32615433509 (l 706471)) (n 9605104870 (l 735654) (l 12314476584))) (n 6 (l 13065256999) (n 2692743207 (l 16756244520) (s 3250585641 (l 3695181867))))) (n 608174118 (n 2751463462 (s 13258387110 (l 17230200872)) (n 7 (l 17460887591) (s 3514826792 (l 4135583786)))) (n 7 (s 3573547047 (l 4399824937)) (n 729808936 (l 4458545192) (s 826277930 (l 889192492)))))) (n 6 (n 6 (n 6 (l 17779654695) (s 3665821735 (l 4525654057))) (n 788529191 (l 4676649000) (s 918552617 (l 1015021611)))) (n 167772199 (n 7 (l 4768923687) (s 977272872 (l 1107296298))) (n 8 (l 1166016553) (s 184549417 (s 192938027 (l 4194349))))))) (n 41943078 (n 180355110 (n 809500710 (n 3753902118 (l 18060883494) (l 4806672424)) (n 7 (l 4894752807) (s 1006633000 (l 1145045034)))) (n 7 (s 1027604519 (l 1233125417)) (n 205520936 (l 1254096936) (s 222298154 (l 230686764))))) (n 7 (n 218103847 (l 1283457064) (s 243269673 (l 260046891))) (n 4194344 (s 255852584 (l 281018410)) (n 9 (l 293601321) (s 4194346 (s 4194348 (l 4194350)))))))))
def t56 : Tab := (n 4 (n 4 (n 4 (n 4 (n 4 (n 4 (s 784485 (l 1037607)) (n 14537698981 (l 1168742) (s 20065867047 (l 24301797417)))) (n 4555088037 (n 5 (l 1240037) (s 22007863270 (l 28106031144))) (n 6 (l 30291738855) (s 6194987047 (l 7344226345))))) (n 1430280741 (n 5 (s 22754471973 (l 31382283239)) (n 6731963814 (l 32862893862) (n 7 (l 686311) (l 8434745384)))) (n 6 (n 6 (l 714471) (s 9181331495 (l 11031019561))) (n 1891631143 (l 11777605672) (s 2243952681 (l 2600468523)))))) (n 465567781 (n 5 (n 6933297445 (l 33932461222) (n 6 (l 736295) (s 9504292903 (l 11530141737)))) (n 2092957734 (n 9965821734 (l 769894) (l 12490637352)) (n 7 (l 13174308903) (s 2566914088 (l 2990538794))))) (n 6 (n 6 (l 13497270311) (n 2768240679 (l 17272143912) (s 3313500201 (l 3779067947)))) (n 583008295 (n 7 (l 17595105319) (s 3514826792 (l 4102029354))) (n 8 (l 4303355945) (s 679477289 (s 750780459 (l 792723501)))))))) (n 150994981 (n 5 (n 2151712613 (n 5 (s 35060752805 (l 756199)) (n 10263624102 (l 793126) (l 12943622184))) (n 6 (l 14071889959) (n 2864709671 (l 18006147112) (s 3443523625 (l 3938451499))))) (n 641728550 (n 3045064742 (s 14369913254 (l 18459131944)) (n 7 (l 19314769959) (s 3741319208 (l 4391436330)))) (n 7 (s 3921674279 (l 4689231913)) (n 775946280 (l 4869586984) (s 880803882 (l 952107052)))))) (n 6 (n 6 (n 6 (l 19742588967) (s 4018143271 (l 4819255337))) (n 834666535 (l 5096079400) (s 977272873 (l 1082130475)))) (n 180355111 (n 7 (l 5192548391) (s 1035993128 (l 1178599466))) (n 8 (l 1237319721) (s 197132329 (s 205520939 (l 4194349)))))))) (n 50331685 (n 5 (n 662700069 (n 5 (n 10536260709 (l 817190) (l 14508097575)) (n 3137339430 (s 14957121318 (l 19075694632)) (n 7 (l 19855835175) (s 3879731240 (l 4571791402))))) (n 6 (n 6 (l 20342374439) (s 4152360999 (l 5007999017))) (n 868220967 (l 5280628776) (s 1019215913 (l 1132462123))))) (n 201326630 (n 889192486 (n 4244635686 (l 20703325670) (l 5419040808)) (n 7 (l 5511315495) (s 1111490600 (l 1270874154)))) (n 7 (s 1132462119 (l 1363148841)) (n 230686760 (l 1384120360) (s 247463978 (l 255852588)))))) (n 6 (n 6 (n 6 (l 5645533223) (s 1166016551 (l 1405091881))) (n 251658279 (l 1459617832) (s 281018409 (l 297795627)))) (n 54525991 (n 7 (l 1493172263) (s 301989928 (l 331350058))) (n 8 (l 352321577) (s 4194345 (s 4194347 (l 4194349))))))))
def t57 : Tab := (n 4194341 (n 5 (n 209715237 (n 5 (n 3191902757 (n 5 (l 856293) (s 15368173542 (l 19704840232))) (n 6 (l 21168652327) (s 4290773031 (l 5200937001)))) (n 922746918 (n 4345298982 (l 21580036582) (l 5611978792)) (n 7 (l 5666504743) (s 1157627944 (l 1325400106))))) (n 6 (n 6 (l 5804916775) (s 1212153895 (l 1463812137))) (n 264241191 (l 1518338088) (s 293601321 (l 310378539))))) (n 62914598 (n 272629798 (n 1245708326 (n 5905580070 (l 346406) (l 7633633320)) (s 1564475432 (l 1832910890))) (n 7 (l 1598029863) (n 327155752 (l 1967128616) (s 356515882 (l 373293100))))) (n 7 (s 335544359 (l 390070313)) (n 67108904 (s 398458920 (l 452984874)) (s 4194346 (s 4194348 (l 4194350))))))) (n 6 (n 6 (n 6 (n 6 (l 7893680167) (s 1644167207 (l 1992294441))) (n 348127271 (l 2071986216) (s 402653225 (l 432013355)))) (n 75497511 (s 423624744 (l 478150698)) (n 8 (l 499122217) (s 79691817 (s 4194347 (l 4194349)))))) (n 4194343 (n 7 (l 436207655) (n 88080424 (l 524288040) (s 92274730 (l 4194348)))) (n 8 (s 100663337 (l 104857643)) (n 4194345 (l 113246250) (s 4194347 (s 4194349 (l 4194351))))))))
def t58 : Tab := (n 54525988 (n 155189284 (n 469770084 (n 1493197220 (n 4680922980 (n 14919402468 (s 844580 (l 1234406)) (n 5 (l 1314085) (s 23366841062 (l 29657923624)))) (n 5 (s 24797123109 (l 33378800871)) (n 7025574438 (l 34976852006) (n 7 (l 725223) (l 8904507432))))) (n 5 (n 7407260645 (l 36335834662) (n 6 (l 784231) (s 10263461927 (l 12079595561)))) (n 2185232422 (n 10561421990 (l 815206) (l 13438550056)) (n 7 (s 13958643751 (l 17049845801)) (s 2713714728 (s 3179282474 (l 3615490092))))))) (n 5 (n 2311098533 (n 5 (s 37434771621 (l 828007)) (n 10855032102 (l 847590) (l 13908312104))) (n 6 (s 15007219751 (l 18098421801)) (n 3007316007 (l 19197329448) (s 3649044521 (l 4194304043))))) (n 675282982 (n 3250585638 (s 15301062118 (l 19667091496)) (n 7 (l 20464009255) (s 3942645800 (l 4664066090)))) (n 7 (s 4185915431 (l 4957667369)) (n 826277928 (l 5200937000) (s 939524138 (l 1019215916))))))) (n 5 (n 738197541 (n 5 (n 11190585637 (l 889062) (s 15447621671 (l 18756927529))) (n 3342860326 (s 16051854758 (l 20296237096)) (n 7 (l 21453864999) (s 4089446440 (l 4852809770))))) (n 6 (n 6 (l 21894266919) (s 4424990759 (l 5293211689))) (n 918552615 (l 5628756008) (s 1086324777 (l 1207959595))))) (n 213909542 (n 981467174 (n 4517265446 (l 22376967206) (l 5775556648)) (n 7 (l 5867831335) (s 1178599464 (l 1354760234)))) (n 7 (s 1241514023 (l 1447034921)) (n 247463976 (l 1509949480) (s 264241194 (l 272629804))))))) (n 5 (n 218103845 (n 5 (n 3439384869 (n 5 (l 923365) (s 16530015462 (l 20942159912))) (n 6 (l 22758293543) (s 4567597095 (l 5498732585)))) (n 1015021606 (n 4869586982 (l 23236809574) (l 5976883240)) (n 7 (l 6278873127) (s 1228931112 (l 1413480490))))) (n 6 (n 6 (s 6421479463 (l 7721713705)) (s 1325400103 (s 1556086825 (l 1749024811)))) (n 281018407 (l 1652555816) (n 8 (l 1988100137) (s 314572841 (s 331350059 (l 339738669))))))) (n 67108902 (n 285212710 (n 1358954534 (n 6568280102 (l 421862) (l 8367636520)) (s 1702887464 (l 1950351402))) (n 7 (s 1736441895 (l 2097152041)) (n 348127272 (l 2130706472) (s 381681706 (l 398458924))))) (n 7 (s 352321575 (s 415236137 (l 448790571))) (n 71303208 (s 419430440 (l 482345002)) (n 9 (l 486539305) (s 4194346 (s 4194348 (l 4194350)))))))))
def t59 : Tab := (n 5 (n 71303205 (n 5 (n 1031798821 (n 5 (s 16978816165 (l 23446159399)) (n 5016387622 (l 24113434214) (l 6186598440))) (n 6 (s 6635388967 (l 8006926377)) (s 1375731751 (s 1623195689 (l 1824522283))))) (n 297795622 (n 1392508966 (n 6782189606 (l 534630) (l 8665432104)) (s 1769996328 (l 2034237482))) (n 7 (s 1786773543 (l 2181038121)) (n 364904488 (l 2197815336) (s 398458922 (l 415236140)))))) (n 6 (n 6 (n 6 (l 9026142247) (s 1837105191 (l 2248146985))) (n 381681703 (l 2315255848) (s 448790569 (l 482345003)))) (n 83886119 (s 465567784 (l 532676650)) (n 8 (l 549453865) (s 88080425 (s 4194347 (l 4194349))))))) (n 4194342 (n 88080422 (n 394264614 (n 1870659622 (s 9160359974 (l 11848908840)) (s 2382364712 (l 2826960938))) (n 7 (l 2415919143) (n 482345000 (l 2994733096) (s 549453866 (l 583008300))))) (n 7 (s 494927911 (l 583008297)) (n 100663336 (s 595591208 (l 683671594)) (s 104857642 (s 4194348 (l 4194350)))))) (n 7 (n 104857639 (l 612368424) (s 117440553 (l 121634859))) (n 4194344 (n 121634856 (l 746586152) (s 134217770 (l 138412076))) (n 9 (l 138412073) (n 4194346 (l 155189290) (s 4194348 (s 4194350 (l 4194352)))))))))
def t60 : Tab := (n 5 (n 25165861 (n 5 (n 306184229 (n 5 (n 5066802853 (l 24780348262) (s 6853492775 (l 8304721961))) (n 1426063398 (n 7319060518 (l 557542) (l 8971616296)) (s 1841299496 (l 2122317866)))) (n 6 (n 6 (s 9655287847 (l 11605639209)) (s 1891631143 (s 2340421673 (l 2638217259)))) (n 398458919 (l 2390753320) (n 8 (l 2906652713) (s 469762089 (s 503316523 (l 520093741))))))) (n 92274726 (n 406847526 (n 1925185574 (s 9776922662 (l 12595494952)) (s 2462056488 (l 2944401450))) (n 7 (s 2495610919 (l 3066036265)) (n 503316520 (l 3099590696) (s 574619690 (l 608174124))))) (n 7 (s 511705127 (s 608174121 (l 679477291))) (n 104857640 (s 616562728 (l 713031722)) (n 9 (l 721420329) (s 109051946 (s 4194348 (l 4194350)))))))) (n 6 (n 6 (n 6 (n 6 (l 12931039271) (s 2550136871 (l 3158310953))) (n 528482343 (l 3246391336) (s 629145641 (l 700448811)))) (n 113246247 (s 654311464 (l 754974762)) (n 8 (l 780140585) (s 125829161 (s 130023467 (l 4194349)))))) (n 4194343 (n 7 (s 671088679 (l 801112105)) (n 134217768 (l 817889320) (s 146800682 (l 150994988)))) (n 8 (s 155189289 (l 167772203)) (n 4194345 (l 176160810) (s 4194347 (s 4194349 (l 4194351)))))))) (n 6 (n 29360166 (n 117440550 (n 541065254 (s 2596274214 (l 3326083112)) (n 7 (l 3372220455) (s 675282984 (l 780140586)))) (n 7 (s 687865895 (l 826277929)) (n 138412072 (l 838860840) (s 150994986 (l 155189292))))) (n 7 (n 142606375 (l 859832360) (s 163577897 (l 176160811))) (n 4194344 (s 167772200 (l 188743722)) (n 9 (l 192938025) (s 4194346 (s 4194348 (l 4194350))))))) (n 7 (n 33554471 (s 171966504 (l 192938026)) (n 8 (l 201326633) (s 4194345 (s 4194347 (l 4194349))))) (n 8 (n 37748776 (l 205520936) (s 4194346 (l 4194348))) (n 9 (s 41943081 (l 4194347)) (c 10 (l 46137386)))))))
def T : Tab := (n 1 (n 4194401 (n 1 (n 4194337 (n 1 (n 4194337 (n 1 t0 t1) (n 2 t2 t3)) (n 4194338 (n 4194338 t4 t5) (n 3 t6 t7))) (n 2 (n 2 (n 2 t8 t9) t10) (n 4194403 (n 3 t11 t12) t13))) (n 4194402 (n 4194402 (n 4194402 (n 4194402 t14 t15) (n 3 t16 t17)) (n 3 t18 t19)) (n 3 (n 12582947 (n 3 t20 t21) t22) t23))) (n 2 (n 2 (n 2 (n 2 (n 2 t24 t25) t26) (n 12583139 (n 3 t27 t28) t29)) (n 12582947 (n 3 t30 t31) t32)) (n 4194339 (n 3 (n 25165859 t33 t34) t35) t36))) (n 2 (n 12582946 (n 8388834 (n 8388898 (n 8388962 (n 8389026 t37 t38) (n 3 t39 t40)) (n 3 t41 t42)) (n 3 (n 33554979 (n 3 t43 t44) t45) t46)) (n 3 (n 25165859 (n 3 t47 t48) t49) (n 4194340 t50 t51))) (n 3 (n 16777251 (n 3 (n 58721315 (n 3 t52 t53) t54) t55) (n 4 t56 t57)) (n 4 (n 20971556 t58 t59) t60))))
def O : List (List Nat × Nat) := [([3,3,3,3,3,3,3,3,6], 1728), ([3,3,3,3,3,3,3,4,4,5], 6552), ([3,3,3,3,3,3,3,5], 640), ([3,3,3,3,3,3,4], 231), ([3,3,3,3,3,3,4,4], 720), ([3,3,3,3,3,3,4,4,4], 2223), ([3,3,3,3,3,3,4,4,4,4,4], 21952), ([3,3,3,3,3,4,4,4,5], 3765), ([3,3,3,3,3,4,4,5], 1215), ([3,3,3,3,3,4,4,7], 1568), ([3,3,3,3,4,4,4,4], 1280), ([3,3,3,3,4,4,4,4,4], 4032), ([3,3,3,3,4,4,5,5], 2025), ([3,3,3,3,4,4,6], 585), ([3,3,3,4,4,4,4,5], 2112), ([3,3,3,4,4,5,6], 960)]
def U : List Nat := [1,1,2,3,5,8,16,24,45,81,135,231,432,725,1280,2311,4111,7361,13196]
def tops19 : List (List Nat) := [[3,3,4,4,4,4,4,4,4,4]]
def F := chkE T O
def k0 : t0.allR F [1,1,1,1,1,1,1] 0 50 = true := by decide +kernel
def k1 : t0.allFrom F [1,1,1,1,1,1,1] 50 = true := by decide +kernel
def k2 : t1.allR F [1,1,1,1,1,1] 0 43 = true := by decide +kernel
def k3 : t1.allR F [1,1,1,1,1,1] 43 44 = true := by decide +kernel
def k4 : t1.allFrom F [1,1,1,1,1,1] 87 = true := by decide +kernel
def k5 : t2.allR F [2,1,1,1,1,1] 0 38 = true := by decide +kernel
def k6 : t2.allR F [2,1,1,1,1,1] 38 38 = true := by decide +kernel
def k7 : t2.allFrom F [2,1,1,1,1,1] 76 = true := by decide +kernel
def k8 : t3.allR F [1,1,1,1,1] 0 41 = true := by decide +kernel
def k9 : t3.allR F [1,1,1,1,1] 41 41 = true := by decide +kernel
def k10 : t3.allFrom F [1,1,1,1,1] 82 = true := by decide +kernel
def k11 : t4.allR F [2,2,1,1,1,1] 0 43 = true := by decide +kernel
def k12 : t4.allR F [2,2,1,1,1,1] 43 44 = true := by decide +kernel
def k13 : t4.allFrom F [2,2,1,1,1,1] 87 = true := by decide +kernel
def k14 : t5.allR F [2,1,1,1,1] 0 35 = true := by decide +kernel
def k15 : t5.allR F [2,1,1,1,1] 35 35 = true := by decide +kernel
def k16 : t5.allFrom F [2,1,1,1,1] 70 = true := by decide +kernel
def k17 : t6.allR F [3,1,1,1,1] 0 41 = true := by decide +kernel
def k18 : t6.allR F [3,1,1,1,1] 41 41 = true := by decide +kernel
def k19 : t6.allFrom F [3,1,1,1,1] 82 = true := by decide +kernel
def k20 : t7.allR F [1,1,1,1] 0 41 = true := by decide +kernel
def k21 : t7.allFrom F [1,1,1,1] 41 = true := by decide +kernel
def k22 : t8.allR F [2,2,2,1,1,1] 0 38 = true := by decide +kernel
def k23 : t8.allR F [2,2,2,1,1,1] 38 38 = true := by decide +kernel
def k24 : t8.allFrom F [2,2,2,1,1,1] 76 = true := by decide +kernel
def k25 : t9.allR F [2,2,1,1,1] 0 41 = true := by decide +kernel
def k26 : t9.allR F [2,2,1,1,1] 41 41 = true := by decide +kernel
def k27 : t9.allFrom F [2,2,1,1,1] 82 = true := by decide +kernel
def k28 : t10.allR F [2,1,1,1] 0 43 = true := by decide +kernel
def k29 : t10.allR F [2,1,1,1] 43 43 = true := by decide +kernel
def k30 : t10.allR F [2,1,1,1] 86 43 = true := by decide +kernel
def k31 : t10.allFrom F [2,1,1,1] 129 = true := by decide +kernel
def k32 : t11.allR F [3,3,1,1,1] 0 41 = true := by decide +kernel
def k33 : t11.allR F [3,3,1,1,1] 41 41 = true := by decide +kernel
def k34 : t11.allFrom F [3,3,1,1,1] 82 = true := by decide +kernel
def k35 : t12.allR F [3,1,1,1] 0 41 = true := by decide +kernel
def k36 : t12.allFrom F [3,1,1,1] 41 = true := by decide +kernel
def k37 : t13.allR F [1,1,1] 0 38 = true := by decide +kernel
def k38 : t13.allR F [1,1,1] 38 39 = true := by decide +kernel
def k39 : t13.allFrom F [1,1,1] 77 = true := by decide +kernel
def k40 : t14.allR F [2,2,2,2,1,1] 0 43 = true := by decide +kernel
def k41 : t14.allR F [2,2,2,2,1,1] 43 44 = true := by decide +kernel
def k42 : t14.allFrom F [2,2,2,2,1,1] 87 = true := by decide +kernel
def k43 : t15.allR F [2,2,2,1,1] 0 35 = true := by decide +kernel
def k44 : t15.allR F [2,2,2,1,1] 35 35 = true := by decide +kernel
def k45 : t15.allFrom F [2,2,2,1,1] 70 = true := by decide +kernel
def k46 : t16.allR F [3,2,2,1,1] 0 41 = true := by decide +kernel
def k47 : t16.allR F [3,2,2,1,1] 41 41 = true := by decide +kernel
def k48 : t16.allFrom F [3,2,2,1,1] 82 = true := by decide +kernel
def k49 : t17.allR F [2,2,1,1] 0 41 = true := by decide +kernel
def k50 : t17.allFrom F [2,2,1,1] 41 = true := by decide +kernel
def k51 : t18.allR F [3,2,1,1] 0 43 = true := by decide +kernel
def k52 : t18.allR F [3,2,1,1] 43 43 = true := by decide +kernel
def k53 : t18.allR F [3,2,1,1] 86 43 = true := by decide +kernel
def k54 : t18.allFrom F [3,2,1,1] 129 = true := by decide +kernel
def k55 : t19.allR F [2,1,1] 0 37 = true := by decide +kernel
def k56 : t19.allR F [2,1,1] 37 38 = true := by decide +kernel
def k57 : t19.allFrom F [2,1,1] 75 = true := by decide +kernel
def k58 : t20.allR F [3,3,3,1,1] 0 41 = true := by decide +kernel
def k59 : t20.allR F [3,3,3,1,1] 41 41 = true := by decide +kernel
def k60 : t20.allFrom F [3,3,3,1,1] 82 = true := by decide +kernel
def k61 : t21.allR F [3,3,1,1] 0 41 = true := by decide +kernel
def k62 : t21.allFrom F [3,3,1,1] 41 = true := by decide +kernel
def k63 : t22.allR F [3,1,1] 0 38 = true := by decide +kernel
def k64 : t22.allR F [3,1,1] 38 39 = true := by decide +kernel
def k65 : t22.allFrom F [3,1,1] 77 = true := by decide +kernel
def k66 : t23.allR F [1,1] 0 44 = true := by decide +kernel
def k67 : t23.allR F [1,1] 44 44 = true := by decide +kernel
def k68 : t23.allR F [1,1] 88 44 = true := by decide +kernel
def k69 : t23.allFrom F [1,1] 132 = true := by decide +kernel
def k70 : t24.allR F [2,2,2,2,2,1] 0 38 = true := by decide +kernel
def k71 : t24.allR F [2,2,2,2,2,1] 38 38 = true := by decide +kernel
def k72 : t24.allFrom F [2,2,2,2,2,1] 76 = true := by decide +kernel
def k73 : t25.allR F [2,2,2,2,1] 0 41 = true := by decide +kernel
def k74 : t25.allR F [2,2,2,2,1] 41 41 = true := by decide +kernel
def k75 : t25.allFrom F [2,2,2,2,1] 82 = true := by decide +kernel
def k76 : t26.allR F [2,2,2,1] 0 43 = true := by decide +kernel
def k77 : t26.allR F [2,2,2,1] 43 43 = true := by decide +kernel
def k78 : t26.allR F [2,2,2,1] 86 43 = true := by decide +kernel
def k79 : t26.allFrom F [2,2,2,1] 129 = true := by decide +kernel
def k80 : t27.allR F [3,3,2,2,1] 0 41 = true := by decide +kernel
def k81 : t27.allR F [3,3,2,2,1] 41 41 = true := by decide +kernel
def k82 : t27.allFrom F [3,3,2,2,1] 82 = true := by decide +kernel
def k83 : t28.allR F [3,2,2,1] 0 41 = true := by decide +kernel
def k84 : t28.allFrom F [3,2,2,1] 41 = true := by decide +kernel
def k85 : t29.allR F [2,2,1] 0 38 = true := by decide +kernel
def k86 : t29.allR F [2,2,1] 38 39 = true := by decide +kernel
def k87 : t29.allFrom F [2,2,1] 77 = true := by decide +kernel
def k88 : t30.allR F [3,3,2,1] 0 43 = true := by decide +kernel
def k89 : t30.allR F [3,3,2,1] 43 43 = true := by decide +kernel
def k90 : t30.allR F [3,3,2,1] 86 43 = true := by decide +kernel
def k91 : t30.allFrom F [3,3,2,1] 129 = true := by decide +kernel
def k92 : t31.allR F [3,2,1] 0 37 = true := by decide +kernel
def k93 : t31.allR F [3,2,1] 37 38 = true := by decide +kernel
def k94 : t31.allFrom F [3,2,1] 75 = true := by decide +kernel
def k95 : t32.allR F [2,1] 0 48 = true := by decide +kernel
def k96 : t32.allR F [2,1] 48 49 = true := by decide +kernel
def k97 : t32.allFrom F [2,1] 97 = true := by decide +kernel
def k98 : t33.allR F [3,3,3,1] 0 48 = true := by decide +kernel
def k99 : t33.allR F [3,3,3,1] 48 49 = true := by decide +kernel
def k100 : t33.allFrom F [3,3,3,1] 97 = true := by decide +kernel
def k101 : t34.allR F [3,3,1] 0 42 = true := by decide +kernel
def k102 : t34.allFrom F [3,3,1] 42 = true := by decide +kernel
def k103 : t35.allR F [3,1] 0 44 = true := by decide +kernel
def k104 : t35.allR F [3,1] 44 44 = true := by decide +kernel
def k105 : t35.allFrom F [3,1] 88 = true := by decide +kernel
def k106 : t36.allR F [1] 0 40 = true := by decide +kernel
def k107 : t36.allR F [1] 40 40 = true := by decide +kernel
def k108 : t36.allR F [1] 80 40 = true := by decide +kernel
def k109 : t36.allFrom F [1] 120 = true := by decide +kernel
def k110 : t37.allR F [2,2,2,2,2,2] 0 43 = true := by decide +kernel
def k111 : t37.allR F [2,2,2,2,2,2] 43 44 = true := by decide +kernel
def k112 : t37.allFrom F [2,2,2,2,2,2] 87 = true := by decide +kernel
def k113 : t38.allR F [2,2,2,2,2] 0 35 = true := by decide +kernel
def k114 : t38.allR F [2,2,2,2,2] 35 35 = true := by decide +kernel
def k115 : t38.allFrom F [2,2,2,2,2] 70 = true := by decide +kernel
def k116 : t39.allR F [3,2,2,2,2] 0 41 = true := by decide +kernel
def k117 : t39.allR F [3,2,2,2,2] 41 41 = true := by decide +kernel
def k118 : t39.allFrom F [3,2,2,2,2] 82 = true := by decide +kernel
def k119 : t40.allR F [2,2,2,2] 0 41 = true := by decide +kernel
def k120 : t40.allFrom F [2,2,2,2] 41 = true := by decide +kernel
def k121 : t41.allR F [3,2,2,2] 0 43 = true := by decide +kernel
def k122 : t41.allR F [3,2,2,2] 43 43 = true := by decide +kernel
def k123 : t41.allR F [3,2,2,2] 86 43 = true := by decide +kernel
def k124 : t41.allFrom F [3,2,2,2] 129 = true := by decide +kernel
def k125 : t42.allR F [2,2,2] 0 37 = true := by decide +kernel
def k126 : t42.allR F [2,2,2] 37 38 = true := by decide +kernel
def k127 : t42.allFrom F [2,2,2] 75 = true := by decide +kernel
def k128 : t43.allR F [3,3,3,2,2] 0 41 = true := by decide +kernel
def k129 : t43.allR F [3,3,3,2,2] 41 41 = true := by decide +kernel
def k130 : t43.allFrom F [3,3,3,2,2] 82 = true := by decide +kernel
def k131 : t44.allR F [3,3,2,2] 0 41 = true := by decide +kernel
def k132 : t44.allFrom F [3,3,2,2] 41 = true := by decide +kernel
def k133 : t45.allR F [3,2,2] 0 38 = true := by decide +kernel
def k134 : t45.allR F [3,2,2] 38 39 = true := by decide +kernel
def k135 : t45.allFrom F [3,2,2] 77 = true := by decide +kernel
def k136 : t46.allR F [2,2] 0 44 = true := by decide +kernel
def k137 : t46.allR F [2,2] 44 44 = true := by decide +kernel
def k138 : t46.allR F [2,2] 88 44 = true := by decide +kernel
def k139 : t46.allFrom F [2,2] 132 = true := by decide +kernel
def k140 : t47.allR F [3,3,3,2] 0 43 = true := by decide +kernel
def k141 : t47.allR F [3,3,3,2] 43 43 = true := by decide +kernel
def k142 : t47.allR F [3,3,3,2] 86 43 = true := by decide +kernel
def k143 : t47.allFrom F [3,3,3,2] 129 = true := by decide +kernel
def k144 : t48.allR F [3,3,2] 0 37 = true := by decide +kernel
def k145 : t48.allR F [3,3,2] 37 38 = true := by decide +kernel
def k146 : t48.allFrom F [3,3,2] 75 = true := by decide +kernel
def k147 : t49.allR F [3,2] 0 48 = true := by decide +kernel
def k148 : t49.allR F [3,2] 48 49 = true := by decide +kernel
def k149 : t49.allFrom F [3,2] 97 = true := by decide +kernel
def k150 : t50.allR F [4,2] 0 43 = true := by decide +kernel
def k151 : t50.allR F [4,2] 43 44 = true := by decide +kernel
def k152 : t50.allFrom F [4,2] 87 = true := by decide +kernel
def k153 : t51.allR F [2] 0 33 = true := by decide +kernel
def k154 : t51.allFrom F [2] 33 = true := by decide +kernel
def k155 : t52.allR F [3,3,3,3,3] 0 40 = true := by decide +kernel
def k156 : t52.allR F [3,3,3,3,3] 40 40 = true := by decide +kernel
def k157 : t52.allR F [3,3,3,3,3] 80 40 = true := by decide +kernel
def k158 : t52.allFrom F [3,3,3,3,3] 120 = true := by decide +kernel
def k159 : t53.allR F [3,3,3,3] 0 48 = true := by decide +kernel
def k160 : t53.allFrom F [3,3,3,3] 48 = true := by decide +kernel
def k161 : t54.allR F [3,3,3] 0 43 = true := by decide +kernel
def k162 : t54.allR F [3,3,3] 43 43 = true := by decide +kernel
def k163 : t54.allFrom F [3,3,3] 86 = true := by decide +kernel
def k164 : t55.allR F [3,3] 0 47 = true := by decide +kernel
def k165 : t55.allR F [3,3] 47 48 = true := by decide +kernel
def k166 : t55.allR F [3,3] 95 47 = true := by decide +kernel
def k167 : t55.allFrom F [3,3] 142 = true := by decide +kernel
def k168 : t56.allR F [4,3] 0 46 = true := by decide +kernel
def k169 : t56.allR F [4,3] 46 47 = true := by decide +kernel
def k170 : t56.allFrom F [4,3] 93 = true := by decide +kernel
def k171 : t57.allR F [3] 0 35 = true := by decide +kernel
def k172 : t57.allFrom F [3] 35 = true := by decide +kernel
def k173 : t58.allR F [4,4] 0 46 = true := by decide +kernel
def k174 : t58.allR F [4,4] 46 46 = true := by decide +kernel
def k175 : t58.allFrom F [4,4] 92 = true := by decide +kernel
def k176 : t59.allR F [4] 0 37 = true := by decide +kernel
def k177 : t59.allFrom F [4] 37 = true := by decide +kernel
def k178 : t60.allR F [] 0 37 = true := by decide +kernel
def k179 : t60.allR F [] 37 38 = true := by decide +kernel
def k180 : t60.allFrom F [] 75 = true := by decide +kernel
theorem all_ok : Tab.all (chkE T O) T = true :=
  all_top (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k0 k1) (all_step k2 (all_step k3 k4))) (all_n rfl (all_step k5 (all_step k6 k7)) (all_step k8 (all_step k9 k10)))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k11 (all_step k12 k13)) (all_step k14 (all_step k15 k16))) (all_n rfl (all_step k17 (all_step k18 k19)) (all_step k20 k21)))) (all_n rfl (all_n rfl (all_n rfl (all_step k22 (all_step k23 k24)) (all_step k25 (all_step k26 k27))) (all_step k28 (all_step k29 (all_step k30 k31)))) (all_n (by decide +kernel) (all_n rfl (all_step k32 (all_step k33 k34)) (all_step k35 k36)) (all_step k37 (all_step k38 k39))))) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k40 (all_step k41 k42)) (all_step k43 (all_step k44 k45))) (all_n rfl (all_step k46 (all_step k47 k48)) (all_step k49 k50))) (all_n rfl (all_step k51 (all_step k52 (all_step k53 k54))) (all_step k55 (all_step k56 k57)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k58 (all_step k59 k60)) (all_step k61 k62)) (all_step k63 (all_step k64 k65))) (all_step k66 (all_step k67 (all_step k68 k69)))))) (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_n rfl (all_step k70 (all_step k71 k72)) (all_step k73 (all_step k74 k75))) (all_step k76 (all_step k77 (all_step k78 k79)))) (all_n (by decide +kernel) (all_n rfl (all_step k80 (all_step k81 k82)) (all_step k83 k84)) (all_step k85 (all_step k86 k87)))) (all_n (by decide +kernel) (all_n rfl (all_step k88 (all_step k89 (all_step k90 k91))) (all_step k92 (all_step k93 k94))) (all_step k95 (all_step k96 k97)))) (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_step k98 (all_step k99 k100)) (all_step k101 k102)) (all_step k103 (all_step k104 k105))) (all_step k106 (all_step k107 (all_step k108 k109)))))) (all_n rfl (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_n (by decide +kernel) (all_step k110 (all_step k111 k112)) (all_step k113 (all_step k114 k115))) (all_n rfl (all_step k116 (all_step k117 k118)) (all_step k119 k120))) (all_n rfl (all_step k121 (all_step k122 (all_step k123 k124))) (all_step k125 (all_step k126 k127)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k128 (all_step k129 k130)) (all_step k131 k132)) (all_step k133 (all_step k134 k135))) (all_step k136 (all_step k137 (all_step k138 k139))))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k140 (all_step k141 (all_step k142 k143))) (all_step k144 (all_step k145 k146))) (all_step k147 (all_step k148 k149))) (all_n (by decide +kernel) (all_step k150 (all_step k151 k152)) (all_step k153 k154)))) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_n (by decide +kernel) (all_n rfl (all_step k155 (all_step k156 (all_step k157 k158))) (all_step k159 k160)) (all_step k161 (all_step k162 k163))) (all_step k164 (all_step k165 (all_step k166 k167)))) (all_n rfl (all_step k168 (all_step k169 k170)) (all_step k171 k172))) (all_n rfl (all_n (by decide +kernel) (all_step k173 (all_step k174 k175)) (all_step k176 k177)) (all_step k178 (all_step k179 k180))))))
def u_ok : uOK U = true := by decide +kernel
def coarse0 : coarseOK T 0 1 = true := by decide +kernel
def coarse1 : coarseOK T 1 1 = true := by decide +kernel
def coarse2 : coarseOK T 2 2 = true := by decide +kernel
def coarse3 : coarseOK T 3 3 = true := by decide +kernel
def coarse4 : coarseOK T 4 5 = true := by decide +kernel
def coarse5 : coarseOK T 5 8 = true := by decide +kernel
def coarse6 : coarseOK T 6 16 = true := by decide +kernel
def coarse7 : coarseOK T 7 24 = true := by decide +kernel
def coarse8 : coarseOK T 8 45 = true := by decide +kernel
def coarse9 : coarseOK T 9 81 = true := by decide +kernel
def coarse10 : coarseOK T 10 135 = true := by decide +kernel
def coarse11 : coarseOK T 11 231 = true := by decide +kernel
def coarse12 : coarseOK T 12 432 = true := by decide +kernel
def coarse13 : coarseOK T 13 725 = true := by decide +kernel
def coarse14 : coarseOK T 14 1280 = true := by decide +kernel
def coarse15 : coarseOK T 15 2311 = true := by decide +kernel
def coarse16 : coarseOK T 16 4111 = true := by decide +kernel
def coarse17 : coarseOK T 17 7361 = true := by decide +kernel
def coarse18 : coarseOK T 18 13196 = true := by decide +kernel
def top_ok19 : topOK T 19 22233 tops19 = true := by decide +kernel
end A340708F.DP.Gen

namespace A340708F
open Finset OMA.S_oeis_a340708
namespace Final
open DP

def LS : List (ℕ × ℕ) := [(44444333333, 21952)] ++ [(633333333, 1728), (5443333333, 6552), (53333333, 640), (4333333, 231), (44333333, 720), (444333333, 2223), (544433333, 3765), (54433333, 1215), (74433333, 1568), (44443333, 1280), (444443333, 4032), (55443333, 2025), (6443333, 585), (54444333, 2112), (6544333, 960)]

theorem o_nil {V : Type} [Fintype V] [DecidableEq V] :
    ∀ e ∈ ([] : List (List ℕ × ℕ)), ∀ n, SB V n ↑e.1 e.2 :=
  fun _ h => absurd h List.not_mem_nil

theorem o_cons {V : Type} [Fintype V] [DecidableEq V] {d : List ℕ} {s : ℕ} {l : List (List ℕ × ℕ)}
    (h : ∀ (w : V → V → ℕ) (A : Finset V) (g : V), Symm w → Simple w A → g ∈ A →
      degs w A = (d : Multiset ℕ) → tau w A g ≤ (s : ℤ))
    (ht : ∀ e ∈ l, ∀ n, SB V n ↑e.1 e.2) : ∀ e ∈ (d, s) :: l, ∀ n, SB V n ↑e.1 e.2 := by
  intro e he n
  rcases List.mem_cons.mp he with h1 | h1
  · rw [h1]
    intro w A g hw hs hg _ hd
    exact h w A g hw hs hg hd
  · exact ht e h1 n

theorem oracle_ok {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) :
    ∀ e ∈ DP.Gen.O, ∀ n, SB V n ↑e.1 e.2 :=
  o_cons (d := [3,3,3,3,3,3,3,3,6]) (s := 1728)
    (hS.get (n := 633333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,4,4,5]) (s := 6552)
    (hS.get (n := 5443333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,3,5]) (s := 640)
    (hS.get (n := 53333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4]) (s := 231)
    (hS.get (n := 4333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4]) (s := 720)
    (hS.get (n := 44333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4,4]) (s := 2223)
    (hS.get (n := 444333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,3,4,4,4,4,4]) (s := 21952)
    (hS.get (n := 44444333333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,4,5]) (s := 3765)
    (hS.get (n := 544433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,5]) (s := 1215)
    (hS.get (n := 54433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,3,4,4,7]) (s := 1568)
    (hS.get (n := 74433333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,4,4]) (s := 1280)
    (hS.get (n := 44443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,4,4,4]) (s := 4032)
    (hS.get (n := 444443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,5,5]) (s := 2025)
    (hS.get (n := 55443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,3,4,4,6]) (s := 585)
    (hS.get (n := 6443333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,4,4,5]) (s := 2112)
    (hS.get (n := 54444333) (by decide) (by norm_num)) (
  o_cons (d := [3,3,3,4,4,5,6]) (s := 960)
    (hS.get (n := 6544333) (by decide) (by norm_num)) (
  o_nil))))))))))))))))

theorem good_all {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) (n : ℕ) :
    Good V DP.Gen.T n :=
  good DP.Gen.all_ok (oracle_ok hS) n

theorem coarse_all : ∀ m, m < DP.Gen.U.length → coarseOK DP.Gen.T m (DP.Gen.U.getD m 0) = true
  | 0, _ => DP.Gen.coarse0
  | 1, _ => DP.Gen.coarse1
  | 2, _ => DP.Gen.coarse2
  | 3, _ => DP.Gen.coarse3
  | 4, _ => DP.Gen.coarse4
  | 5, _ => DP.Gen.coarse5
  | 6, _ => DP.Gen.coarse6
  | 7, _ => DP.Gen.coarse7
  | 8, _ => DP.Gen.coarse8
  | 9, _ => DP.Gen.coarse9
  | 10, _ => DP.Gen.coarse10
  | 11, _ => DP.Gen.coarse11
  | 12, _ => DP.Gen.coarse12
  | 13, _ => DP.Gen.coarse13
  | 14, _ => DP.Gen.coarse14
  | 15, _ => DP.Gen.coarse15
  | 16, _ => DP.Gen.coarse16
  | 17, _ => DP.Gen.coarse17
  | 18, _ => DP.Gen.coarse18
  | m + 19, h => by
    have h' : m + 19 < 19 := h
    omega

theorem ub {V : Type} [Fintype V] [DecidableEq V] (hS : SBH LS) (m : ℕ) (hm : m < 19) :
    UB V (fun k => DP.Gen.U.getD k 0) m :=
  ub_all (good_all hS) DP.Gen.u_ok coarse_all (by decide) m hm

theorem upper19 {LD : List (ℕ × ℕ)} (hS : SBH LS) (hD : DENH LD)
    (hm : ∀ p ∈ [(4444444433, 22233)], p ∈ LD) : ∀ d ∈ Denominators 19, d ≤ 22233 := by
  intro d hd
  obtain ⟨r, hr, rfl⟩ := hd
  obtain ⟨w, A, s, t, hw, hs, ht, hst, hc, hds, hres⟩ := bridge (by decide : 0 < 19) hr
  have h1 : UB (Vertex 19) (fun k => DP.Gen.U.getD k 0) (17 + 1) := ub hS (17 + 1) (by decide)
  have h0 : UB (Vertex 19) (fun k => DP.Gen.U.getD k 0) 17 := ub hS 17 (by decide)
  rcases top (m := 17) (t := 22233) (tops := DP.Gen.tops19) (good_all hS) h1 h0 (by decide)
    (by decide) DP.Gen.top_ok19 (by decide) hw ht hds with h | ⟨hsimple, dl, hdm, hdd⟩
  · exact den_le_of_tau_le hw hs ht hst hc hres (le_of_lt h)
  · have hdm' : dl ∈ [[3, 3, 4, 4, 4, 4, 4, 4, 4, 4]] := hdm
    rcases List.mem_cons.mp hdm' with h' | hdm'
    · subst h'
      exact hD.get hw hsimple hs ht hst hc hres (n := 4444444433) (T := 22233)
        (hm _ (by decide)) (by norm_num) hdd
    exact absurd hdm' List.not_mem_nil

end Final
end A340708F

theorem OMA.solution : OMA.R_oeis_a340708_R1.H1 :=
  A340708F.Final.upper19 A340708F.Enum.grp A340708F.Enum.den19 (fun _ h => h)
