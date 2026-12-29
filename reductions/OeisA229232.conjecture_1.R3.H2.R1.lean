import OMAReductions.R_OeisA229232_conjecture_1_R3
import Mathlib

-- Reduction OeisA229232.conjecture_1.R3.H2.R1 of step OeisA229232.conjecture_1.R3.H2
-- Credit: @para1lel

/-!
## Odd prime cycles from a table of prime pairs

For n = 2m+1 lay out the m even numbers in the fixed order
2,8,14,... then 4,10,16,... then 6,12,18,... . Row i stands for
the gap starting just after e = 2i+2. The index of the next even
is i+3 if available and (i+1) mod 3 otherwise. The row-rank
permutation and its conjugate of finRotate certify this description.

A column is a list of odd numbers. Column zero is [1,3], with
1*3-1 = 2. Every other column x is the singleton [2x+3].
These columns use each odd label exactly once, as required at odd
sizes. An incidence means both ends of the block can be joined
to the boundary evens. This is an explicit table of primality tests.

H1 asks for two distinct interior rows with distinct compatible
ordinary blocks, satisfying the two extra endpoint tests. H2 asks
for expansion by two, capped at m. Neither hypothesis quantifies
over a permutation or an old cycle. Hall with two rows restricted to
singletons assigns all columns. Cut before both prescribed blocks
and reverse the cycle. The even endpoints now face n+2 and the odd
ones face n+1, the orientation required by R3.H2.

The initial range 15 through 4093 is proved unconditionally.
A kernel certificate checks 2040 odd splices with a base-4096
encoding. A code r + 2i + 8192j specifies reverse flag r, rotation
i and first arc length j. The join theorem is from the parent R3.
The coding, rotation and reservation arguments adapt the companion
work on R3.H1. See also Sun, arXiv:1309.1679, Conjecture 3.16.
-/

namespace OMA.R_OeisA229232_conjecture_1_R3_H2_R1
open Finset Relation OMA.R_OeisA229232_conjecture_1_R3

/-- Two interior gaps, with distinct ordinary representatives, that
also meet the two new endpoint tests. No permutation is involved. -/
def H1 : Prop :=
  ∀ m : ℕ, 2047 ≤ m →
    let mark := fun i x : Fin m =>
      i.val + 3 < m ∧ x.val ≠ 0 ∧
      ((2*m+3)*(2*i.val+2)-1).Prime ∧ ((2*m+2)*(2*x.val+3)-1).Prime ∧
      ((2*i.val+2)*(2*x.val+3)-1).Prime ∧ ((2*i.val+8)*(2*x.val+3)-1).Prime
    ∃ i j x y : Fin m, i ≠ j ∧ x ≠ y ∧ mark i x ∧ mark j y

/-- Expansion in one explicit table. Every nonempty family of rows
sees at least two spare columns, up to saturation. Each entry is a
pair of primality tests on old labels. Column zero represents [1,3]. -/
def H2 : Prop :=
  ∀ m : ℕ, 2047 ≤ m →
    let t := fun i : Fin m => univ.filter fun x : Fin m =>
      let j := if i.val + 3 < m then i.val + 3 else (i.val+1)%3
      ((2*i.val+2)*(if x.val = 0 then 1 else 2*x.val+3)-1).Prime ∧
      ((2*j+2)*(2*x.val+3)-1).Prime
    ∀ S : Finset (Fin m), S.Nonempty → min m (S.card + 2) ≤ (S.biUnion t).card

lemma swap_cycle {α : Type*} {R : α → α → Prop} (a b : List α)
    (c : (a++b).IsChain R ∧ ∀ x ∈ (a++b).getLast?, ∀ y ∈ (a++b).head?, R x y) :
    (b++a).IsChain R ∧ ∀ x ∈ (b++a).getLast?, ∀ y ∈ (b++a).head?, R x y := by
  by_cases ha : a = []
  · simpa [ha] using c
  by_cases hb : b = []
  · simpa [hb] using c
  rw [List.isChain_append,List.head?_append_of_ne_nil _ ha,
    List.getLast?_append_of_ne_nil _ hb] at c
  rw [List.isChain_append,List.head?_append_of_ne_nil _ hb,
    List.getLast?_append_of_ne_nil _ ha]
  exact ⟨⟨c.1.2.1,c.1.1,c.2⟩,c.1.2.2⟩

lemma fast {p q : ℕ} (h : p < q^2) :
    (if p ≤ q then decide p.Prime else p.gcd (Nat.factorial q) == 1) = true ↔ p.Prime := by
  by_cases lt : p ≤ q
  · simp [lt]
  rw [if_neg lt,beq_iff_eq]
  change p.Coprime (Nat.factorial q) ↔ _
  rw [Nat.coprime_factorial_iff (by
    have : 0 < q := by by_contra! u; simp [show q = 0 by omega] at h
    omega : p ≠ 1)]
  constructor
  · intro he
    by_contra np
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) np
    exact h.not_ge ((Nat.pow_le_pow_left he.le 2).trans hm)
  · intro hp
    rw [hp.minFac_eq];omega

section
variable (E : List ℕ → ℕ) (nil : E [] = 0) (step : ∀ x l, E (x::l) = x + 4096 * E l)
include nil step

lemma enc_append (a b : List ℕ) : E (a++b) = E a + 4096^a.length * E b := by
  induction a with
  | nil => simp [nil]
  | cons x xs ih =>
    simp only [List.cons_append,step,ih,List.length_cons,pow_succ]
    ring

lemma enc_lt {a : List ℕ} (h : ∀ x ∈ a, x < 4096) : E a < 4096 ^ a.length := by
  induction a with
  | nil => simp [nil]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    rw [step,List.length_cons,pow_succ]
    have := ih h.2
    omega

lemma enc_split (a b : List ℕ) (h : ∀ x ∈ a++b, x < 4096) :
    E (a++b) % 4096^a.length = E a ∧ E (a++b) / 4096^a.length = E b := by
  have lt := enc_lt E nil step (a := a) (fun p hp => h p (List.mem_append_left _ hp))
  rw [enc_append E nil step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  exact ⟨rfl,rfl⟩

lemma enc_head {a : List ℕ} (h : ∀ x ∈ a, x < 4096) :
    E a % 4096 = a.head?.getD 0 := by
  cases a with
  | nil => simp [nil]
  | cons x xs =>
    rw [step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h x (by simp))]
    rfl

lemma enc_rot {l : List ℕ} {n i : ℕ} (len : l.length = n)
    (hi : i < n) (h : ∀ x ∈ l, x < 4096) :
    E l / 4096^i + E l % 4096^i * 4096^(n-i) = E (l.rotate i) ∧
    E l.reverse / 4096^(n-i) + E l.reverse % 4096^(n-i) * 4096^i =
      E (l.rotate i).reverse := by
  let a := l.take i
  let b := l.drop i
  have hl : a ++ b = l := List.take_append_drop i l
  have la : a.length = i := List.length_take_of_le (by omega)
  have lb : b.length = n-i := by simp [b,len]
  have lr : l.rotate i = b ++ a := List.rotate_eq_drop_append_take (by omega)
  have ab := enc_split E nil step a b (by rwa [hl])
  have ba := enc_split E nil step b.reverse a.reverse (by
    rw [← List.reverse_append,hl]
    simpa using h)
  rw [la,hl] at ab
  rw [List.length_reverse,lb,← List.reverse_append,hl] at ba
  rw [lr,List.reverse_append,ab.1,ab.2,ba.1,ba.2,enc_append E nil step,
    enc_append E nil step,List.length_reverse,la,lb]
  constructor <;> ring

lemma enc_split_at {l : List ℕ} {n j : ℕ} (len : l.length = n)
    (hj : j < n) (h : ∀ x ∈ l, x < 4096) :
    E l % 4096^j = E (l.take j) ∧ E l / 4096^j = E (l.drop j) ∧
    E l.reverse % 4096^(n-j) = E (l.drop j).reverse ∧
    E l.reverse / 4096^(n-j) = E (l.take j).reverse := by
  have ab := enc_split E nil step (l.take j) (l.drop j) (by simpa using h)
  have ba := enc_split E nil step (l.drop j).reverse (l.take j).reverse (by
    rw [← List.reverse_append,List.take_append_drop]
    simpa using h)
  rw [List.length_take_of_le (by omega),List.take_append_drop] at ab
  rw [List.length_reverse,List.length_drop,len,← List.reverse_append,List.take_append_drop] at ba
  exact ⟨ab.1,ab.2,ba⟩
end

lemma rotate_cycle {n : ℕ} {l : List ℕ} (i : ℕ) (r : Bool)
    (h : l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) :
    let u := (if r then l.reverse else l).rotate i
    u.Perm ((List.range n).map (·+1)) ∧
      u.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ u.getLast?, ∀ y ∈ u.head?, (x*y-1).Prime := by
  let v := if r then l.reverse else l
  have vp : v.Perm l := by unfold v;split;exact List.reverse_perm _;exact .refl _
  have vc : v.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ v.getLast?, ∀ y ∈ v.head?, (x*y-1).Prime := by
    unfold v;split
    · exact rev h.2
    exact h.2
  refine ⟨((List.rotate_perm v i).trans vp).trans h.1,?_⟩
  rw [List.rotate_eq_drop_append_take_mod]
  exact swap_cycle _ _ (by simpa [v] using vc)



set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
lemma initial (m : ℕ) (hm : 14 ≤ m) (he : m%2 = 1) (hi : m ≤ 4093) :
    ∃ a b : List ℕ, ((a ++ b).Perm ((List.range m).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
      a ≠ [] ∧ b ≠ [] ∧
      ((m+1)*a.getLast?.getD 0-1).Prime ∧ ((m+1)*b.getLast?.getD 0-1).Prime ∧
      ((m+2)*a.head?.getD 0-1).Prime ∧ ((m+2)*b.head?.getD 0-1).Prime := by
  let E := fun l : List ℕ => l.foldr (fun a b => a+4096*b) 0
  have e0 : E [] = 0 := rfl
  have es (x l) : E (x::l) = x + 4096 * E l := rfl
  let ok := fun p : ℕ => decide (p < 4096^2) &&
    (if p ≤ 4096 then (if p ≤ 65 then decide p.Prime else p.gcd (Nat.factorial 65) == 1)
     else p.gcd (Nat.factorial 4096) == 1)
  have po {p} (h : ok p = true) : Nat.Prime p := by
    obtain ⟨lt,pr⟩ := Bool.and_eq_true_iff.mp h
    by_cases sm : p ≤ 4096
    · rw [if_pos sm] at pr
      exact (fast (q:=65) (by omega : p < 65^2)).mp pr
    apply (fast (q:=4096) (of_decide_eq_true lt : p < 4096^2)).mp
    simpa only [if_neg sm] using pr
  let shift := fun z i j : ℕ => z / 4096^i + z % 4096^i * 4096^j
  let verify := fun s : List (Bool × ℕ × ℕ) =>
    s.foldr (fun d (rest : ℕ → ℕ → ℕ → Bool) n x y =>
      let i := d.2.1
      let j := d.2.2
      let u := shift (if d.1 then y else x) i (n-i)
      let v := shift (if d.1 then x else y) (n-i) i
      let a := u % 4096^j
      let b := u / 4096^j
      let ar := v / 4096^(n-j)
      let br := v % 4096^(n-j)
      (decide (n ≤ 4093 ∧ i < n ∧ 0 < j ∧ j < n) &&
        ok ((n+1)*(ar%4096)-1) && ok ((n+1)*(br%4096)-1) &&
        ok ((n+2)*(a%4096)-1) && ok ((n+2)*(b%4096)-1)) &&
        rest (n+2) ((n+1)+4096*(ar+4096^j*((n+2)+4096*b)))
          (br+4096^(n-j)*((n+2)+4096*(a+4096^j*(n+1)))))
      (fun _ _ _ => true)
  let win := fun n (l : List ℕ) =>
    l.Perm ((List.range n).map (·+1)) ∧
    l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
    ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime
  suffices go : ∀ (s : List (Bool × ℕ × ℕ)) (n : ℕ) (l : List ℕ), win n l →
      verify s n (E l) (E l.reverse) = true → n ≤ m → m < n+2*s.length → n%2=m%2 →
      ∃ a b : List ℕ, win m (a++b) ∧ a ≠ [] ∧ b ≠ [] ∧
      ((m+1)*a.getLast?.getD 0-1).Prime ∧ ((m+1)*b.getLast?.getD 0-1).Prime ∧
      ((m+2)*a.head?.getD 0-1).Prime ∧ ((m+2)*b.head?.getD 0-1).Prime from by
    let seed := [1,6,5,4,15,10,11,12,9,2,7,14,13,8,3]
    let moves : List (Bool × ℕ × ℕ) := ([16407,49159,16405,49176,81942,32809,49178,32804,172040,73748,32814,32802,262148,213000,32804,
        41003,229382,213009,262164,131121,98340,122903,245810,49152,41003,49219,49159,270399,188456,32843,
        32779,385047,81979,237643,49222,483352,311358,245828,163950,467000,32830,401415,466968,450591,278535,
        262224,106584,65578,229529,16529,524304,729107,16520,163959,647235,32997,49324,294978,245852,811035,
        180322,278688,483479,344222,368659,82066,417883,581724,729131,278615,131310,958487,114788,336027,884763,
        475337,663588,589886,647340,901222,262324,860216,712836,549019,196834,483383,114994,114739,164098,1146945,
        393232,1114156,1335332,909340,1056783,540791,909364,868398,491801,377122,82204,622827,884751,417988,311398,
        376976,1089716,1056836,1417327,442563,270643,65568,360527,450583,868531,205064,409954,688370,491877,344207,
        229467,745584,803038,115061,196869,573600,32979,2039827,164023,1302592,786770,827472,1540150,1294344,311532,
        98407,1204380,819248,802875,1335327,1171456,65591,524431,2056283,114855,16520,1024120,147726,82384,835834,
        66014,1310957,2465827,606541,213237,1523792,262681,2121804,16642,819345,1892419,1196413,786885,1302787,524602,
        532563,450648,926159,1826856,16575,1614127,524634,1794152,33307,442435,2678843,573905,1573165,1294373,917728,
        1384708,1163542,1917016,278576,246253,1540457,1114541,147544,958820,1196367,680315,2146331,1761315,524599,246158,
        1524089,2597032,262893,557633,770602,2089072,1171488,1204352,1933479,721100,1229170,2130176,1573273,2416848,2031919,
        1630231,491826,1442201,1065244,2662519,1819038,852393,2105367,1081842,311408,311604,614600,319616,114728,32914,
        82356,49444,32922,934036,573444,360540,442672,507912,16448,65572,229544,65646,868420,589836,147456,
        1605720,114788,409724,147496,606224,491592,131088,393312,16388,278580,213080,442392,196660,180236,409644,
        909388,1663124,229416,49276,295060,368720,1065074,16488,16392,802952,16400,82000,770144,491600,311296,
        868404,180416,16476,16416,557120,393228,1351796,49200,32768,688140,98496,147530,671752,49216,16420,
        376848,131124,180252,229476,147492,49180,196700,704516,294944,229432,16428,163968,475272,1810636,147636,
        204880,507930,196608,983484,164048,245836,32784,425992,98352,622680,737376,606220,82004,794688,221244,
        1777700,114732,49152,1056908,65598,114700,426064,475148,147516,49256,229596,65592,229416,524308,458784,
        164052,147636,65592,131080,98356,589824,622786,311360,147476,589912,245784,229380,163900,98424,507948,
        278700,229416,180340,213012,508184,802852,65660,589860,81964,197066,229468,311384,753712,1442056,131096,
        16544,524328,639000,16504,360664,81924,303140,82046,32828,557092,81980,294932,278768,65572,311444,
        344236,360464,213120,1843268,196622,229376,376952,163912,163840,491536,360516,1245188,393256,344104,131248,
        164408,327840,294916,459242,262220,540676,147724,376932,32784,688408,114768,573480,802940,180264,114732,
        16460,114804,630928,65738,32844,278556,32904,360472,1015808,131120,458772,278716,606276,360480,114748,
        114880,327744,197148,753970,16604,540736,32800,278584,294948,1065020,426132,311456,377208,852052,65668,
        2375902,278616,589872,180252,393336,1343540,1310824,49160,720988,475392,507924,245760,507932,966808,98332,
        32796,1884352,2334732,606310,458860,933888,606620,737340,131096,16500,409744,868380,163852,360516,213012,
        278652,33020,32776,942440,712736,163894,884892,32860,426064,376908,311504,1065068,65564,229384,819204,
        65600,409736,212996,426328,425996,32844,65600,163844,376888,229564,1122320,933946,966720,491584,1376428,
        901152,639144,393276,999592,573512,229508,114792,540676,180396,540720,163904,327780,2367672,294960,16638,
        65732,2326612,147456,557136,262156,1835068,164388,819376,213196,262212,229448,98344,868356,622804,81956,
        417932,122904,106504,245790,213140,278576,344148,639032,229424,49176,245908,81932,163872,753672,180264,
        180244,196840,213000,131292,32904,770088,1310804,213020,442424,180344,82180,311312,1630344,458982,540680,
        1064996,98400,49328,49292,114868,524296,32940,16400,376856,131096,32852,1016008,196812,458760,753664,
        98676,720968,655588,344510,32784,671748,426056,65640,540680,753808,114744,376836,934032,999672,180224,
        393236,16516,1179652,491600,294972,1081476,229516,213076,786468,426024,1130532,524316,32948,245816,82136,
        196612,1138700,999606,32956,16556,475136,16428,65560,1179776,114744,245928,1065356,344132,245772,409976,
        344100,229688,33112,278934,344116,770068,229392,393220,32996,196644,819248,590036,16440,147556,32796,
        98384,819224,294948,163960,98420,327708,589864,409612,704528,180264,278576,671756,49428,196976,81920,
        1106184,663616,163922,1524324,2277412,442404,16424,311304,327772,1393076,16484,180252,524356,589836,163856,
        426180,589852,163892,851980,98456,606372,720948,98336,196688,360528,540712,131092,16508,213218,81928,
        2113844,1146956,2408548,229444,262404,983060,311356,82092,1425412,1458236,114760,114876,393272,540784,131280,
        1130620,81964,475152,868672,589852,606268,1662996,499744,213126,442916,98432,295076,163860,1556492,278648,
        770156,82120,82148,885420,98824,434220,16498,442396,98424,508048,294972,278764,16884,737344,2031992,
        147480,196628,1294340,294936,720956,278540,803120,262196,278568,311584,278596,49160,229484,770120,475228,
        327720,147520,892976,1196458,557136,245764,852056,213060,1392812,32888,376872,49240,2179152,491632,180244,
        131192,442416,1097748,573808,2244688,1130652,262208,196632,835776,82320,524464,1990712,1220624,311382,344080,
        49432,98332,508036,507924,475164,294924,311404,49228,884836,114700,589984,983128,213068,180444,573460,
        2048404,65992,917508,1376420,426136,114820,360556,442468,360536,213414,589844,1032276,66052,2457720,1622016,
        917788,180256,65696,786468,82220,16416,196704,245768,164120,704836,278648,147564,114808,114880,311300,
        180678,16652,688160,999616,606224,327780,278708,131204,81980,163908,753676,81952,2703440,1343596,753804,
        163892,655436,163856,82160,49184,49268,606308,737300,65536,573548,147700,16436,163876,467456,295038,
        721396,32864,524444,868728,65624,65704,180544,262272,65544,737400,32776,262148,311336,114708,311364,
        81932,81992,508016,409776,295252,16460,656018,114720,180260,606216,327744,16420,131448,770132,327800,
        147504,49172,442560,98824,49404,81944,65588,196640,131228,376964,49420,278560,540960,164008,163888,
        180376,163992,163888,745532,114732,434212,557170,278540,1916948,32780,49168,16852,1736776,671904,278628,
        753908,606340,213076,491556,344108,1638464,245816,442496,573572,475296,622656,1228832,360492,655596,442368,
        311644,65592,2490388,327748,164004,147488,442436,901292,868352,16636,942184,16472,655514,65596,344232,
        409884,344140,213076,16420,16392,278724,49188,933928,327720,33096,81968,1343504,196716,1032320,131212,
        180580,147480,49300,278544,639104,16396,65548,655420,49216,819280,245860,704604,114976,835644,1081448,
        81948,508132,311356,991320,16528,319488,1261814,98376,131088,1179704,98324,508036,999452,1523920,131144,
        49192,229400,3571720,163944,229588,180232,98536,131116,49256,557112,163888,49300,606404,115028,98312,
        328068,229412,114688,196860,180260,1081396,1196148,524532,16456,164080,581744,3326166,278588,524332,16404,
        1573012,213224,966684,360528,294956,32776,1409048,966668,49172,16472,704668,852104,1327136,524360,589832,
        540992,262180,16660,16716,589852,934036,32792,245800,147684,98324,573852,671744,49400,360628,98404,
        245776,901140,245768,507960,180558,245880,213172,524304,1441808,245868,81960,32828,213536,49248,33048,
        344324,409676,426048,393248,884808,376848,131400,49260,1114232,704836,1130604,1016032,524300,311332,163996,
        81932,49168,131120,1441840,344188,589984,376948,491600,180308,2433132,294924,376860,688272,114824,778272,
        525018,770132,507932,65728,344292,229424,409888,1277976,802848,49212,32792,262292,16432,671800,98392,
        32816,393236,377104,1310728,16412,852152,49236,49240,147488,475284,344176,770108,1474612,180340,278564,
        16428,426236,1048600,410048,720916,311356,1106012,16400,98474,164036,262148,589876,655412,16576,852008,
        278560,360472,114848,49356,33016,245800,164104,475332,16528,262296,557072,688140,933980,16396,573460,
        33004,1671284,32780,1360044,458800,557160,1917288,376836,1441836,16404,311336,1130536,131188,16732,81956,
        557200,1507352,1065080,426248,229530,163848,246356,2195492,2474232,770116,213228,278528,360504,16504,65616,
        344964,376892,131304,196788,163892,246216,361072,557088,278660,966668,753848,82000,114744,721530,163940,
        885008,966664,1114552,589944,213276,213008,835836,196624,1474576,65712,327708,98488,426408,49200,819272,
        459084,770136,245772,377068,98348,475308,508164,147476,229696,196740,1114212,229616,729184,294928,131108,
        3285016,295028,557136,2400416,671760,376860,245836,254004,508034,147764,868540,1114136,491668,933988,278572,
        704604,802864,114696,901388,180392,81996,393264,901160,311304,65820,81968,393300,294948,819464,458812,
        999548,377320,786764,540688,1507884,1343500,2359580,491616,1409028,65612,327832,98304,180348,376860,16408,
        32892,213386,442404,147640,1916952,49336,49228,65648,114708,33152,573744,98388,639312,163856,245996,
        459024,213112,163876,966676,163848,524288,197224,508004,737332,311360,33016,344296,1097812,753704,114748,
        376932,344272,32992,1908996,491576,188556,131382,491544,180368,590136,1146884,311408,426316,819324,245940,
        983704,311424,933900,1654908,131108,65536,147504,1327128,213336,131380,1179652,295180,770148,1556780,262172,
        82416,229580,786472,1802244,131264,688196,115048,131088,1212494,344124,196912,1065020,196688,442500,114696,
        1425532,966908,622836,2261376,196632,770092,311708,376852,1130768,1015928,278628,360748,278572,1114576,2146336,
        49200,1064988,294920,32820,540692,344204,213420,1507472,1261568,344156,180460,344064,98708,507984,393296,
        164138,1851640,180284,1392964,213212,655360,737476,16432,32876,49180,66012,671840,246288,1098092,835612,
        770196,229408,65560,1589396,458828,49292,245816,16396,541028,1343560,884820,294968,49340,672252,65540,
        377036,344164,589840,967294,262196,786472,704652,65552,262252,1458516,163916,475708,82072,459236,82000,
        737632,65544,16384,491584,770252,213064,49308,1163272,426032,524540,1786112,180416,1163332,33132,114956,
        2064540,589864,262200,950540,344196,393500,213020,458888,262168,81928,1908808,164170,737484,114744,1179732,
        2113708,606532,32852,1032588,98568,622824,737596,622788,147548,180272,409624,1409512,852012,196748,1048588,
        1245276,278872,213204,802976,426028,180352,1425536,966752,1901100,360492,1130752,2753210,81936,147536,164120,
        147800,295100,16508,1540164,868372,557264,442424,540760,196924,704756,278816,327728,3276884,507916,983188,
        16600,1589440,884800,458820,16400,262320,802868,557068,82104,410012,2261176,16420,245872,16480,16388,
        81948,655448,131128,475164,196612,81984,737400,524316,2195456,507928,475256,1015848,409908,704640,311320,
        1884188,549300,114758,147564,196668,884856,819260,426176,704632,655456,327768,32796,98528,49500,1507448,
        1327160,2932752,426112,459060,1376296,213064,1212500,393684,344448,213048,933908,491556,458792,1081380,229464,
        950340,196652,16472,524492,81956,409664,16660,377036,852012,901156,475768,327848,409632,163852,311632,
        2465864,262194,98516,1704212,163848,1327128,540748,639164,147604,1835140,164060,475240,98344,491608,1064984,
        4702216,213164,360532,1851512,376836,360548,16448,163960,393216,327784,1671232,163932,933924,262304,65676,
        1425432,344072,32772,164052,950440,426012,16580,311312,49260,868580,98524,2457632,933900,295044,81996,
        508016,163948,491564,2310212,606248,1032360,344116,376928,1441792,573760,1720352,1081384,213072,1589260,82152,
        999428,999440,458836,1441988,287260,1179878,245896,245868,704636,164076,98760,82424,1015900,409840,999496,
        262984,131356,98304,737660,442460,344376,196660,1163360,327864,16540,278668,1343624,262216,1065116,16420,
        1490952,409836,1605660,802848,114852,278812,262292,295036,32776,442388,393264,868456,295220,1253404,98368,
        655554,278764,163856,704828,98336,147560,65676,458856,180232,442500,98316,180264,82052,409808,672056,
        82384,1376664,32892,65636,868464,459016,491692,409696,344148,196732,1474600,245868,753796,753704,934064,
        753916,507924,606444,82264,65696,1032224,442456,557240,786624,1720680,557124,393216,49188,180288,114876,
        278540,16752,295098,3506452,901132,311304,884880,163992,1458192,196684,1130760,884756,1884304,262156,180292,
        2867332,98368,196608,16448,278552,868356,507952,163852,2637872,720940,393312,49508,278588,753776,82044,
        2015504,65656,114700,311552,164004,33128,442448,278544,98424,2310388,180388,426004,131272,442884,409656,
        1049320,802832,1015932,16588,688172,1015892,1589456,819212,557080,1319116,622762,65656,16472,49336,262188,
        213136,999440,65536,131132,114800,442448,753808,639016,491772,32792,442460,1736776,1458368,49320,16412,
        83636,507980,32768,4128884,491548,180308,131240,737348,1294392,16784,524504,2228512,409720,720960,409744,
        327724,311324,1196172,1753168,213092,442416,1015836,65676,786484,344120,361004,2580584,573488,925760,540806,
        229492,1261676,49176,819220,491652,49536,1245376,802832,147632,1458524,245868,114780,2195784,246140,131112,
        1966268,491572,475156,1507484,655444,1392856,1589460,81940,180272,1376464,950620,933924,573492,180288,32768,
        344076,557108,442388,32772,884780,147632,114972,327996,1294368,245872,65556,540744,262460,1065212,540812,
        589840,98336,507908,361172,876972,983274,377220,786788,16576,1097856,180372,508064,245784,688248,966868,
        2031680,721028,1523796,16780,180284,1507444,1262116,213124,16404,294940,114708,688572,1523784,196616,294920,
        32968,819268,327760,2998348,458856,229404,180612,295140,540756,98404,262212,2457628,1343684,213160,229500,
        475204,81956,753884,573632,229396,475208,131392,245908,82284,934210,1097856,65584,917628,1654796,49320,
        180272,114972,475224,983620,229568,163864,278552,278560,491556,622736,770124,1540324,33356,704612,1179672,
        377328,65564,983048,65640,262180,1245192,49216,98348,737436,1359904,720924,196616,33336,1015940,82092,
        147692,245924,360560,278684,655604,180224,852212,212996,16440,491636,163848,49200,98320,475212,98364,
        65732,213100,376852,1589356,147624,2654316,1876584,860316,204800,278778,786524,1294344,180240,999548,573532,
        622908,49672,163880,737336,475152,934036,1818652,737452,196608,1818688,131244,163952,1360448,1917240,16404,
        491592,229388,213000,164028,1605756,409632,1327308,229532,32820,81984,196952,606256,344116,2261080,376904,
        409640,245796,360496,1065096,163968,229468,590036,573468,49216,573484,754440,639004,278704,1114316,147596,
        82536,98364,475152,49164,360644,1490960,835600,458784,114688,229484,450836,614436,590266,524344,229376] : List ℕ).map
      (fun d => (d % 2 == 1, d / 2 % 4096, d / 8192))
    have count : moves.length = 2040 := by rfl
    have checked : verify moves 15 (E seed) (E seed.reverse) = true := by
      unfold verify moves E seed shift ok
      decide +kernel
    have seedgood : seed.Perm ((List.range 15).map (·+1)) ∧
        seed.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
        (seed.getLast?.getD 0 * seed.head?.getD 0 - 1).Prime := by
      unfold seed
      decide +kernel
    have seedwin : win 15 seed := by
      refine ⟨seedgood.1,seedgood.2.1,?_⟩
      intro x hx y hy
      change seed.getLast? = some x at hx
      change seed.head? = some y at hy
      simpa only [hx,hy,Option.getD_some] using seedgood.2.2
    exact go moves 15 seed seedwin checked (by omega) (by rw [count];omega) (by omega)
  intro s
  induction s with
  | nil => intro n l _ _ lo hi';simp at hi';omega
  | cons d s ih =>
    obtain ⟨r,i,j⟩ := d
    intro n l hl valid lo upper even
    rw [List.length_cons] at upper
    let v := if r then l.reverse else l
    let u := v.rotate i
    have w : win n u := rotate_cycle i r hl
    have vl : v.length = n := by
      have := hl.1.length_eq
      simp at this
      unfold v;split <;> simp [this]
    have ul : u.length = n := by simp [u,vl]
    change (_ && verify s _ _ _) = true at valid
    simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨sm,ib,jp,jb⟩,pa⟩,pb⟩,qa⟩,qb⟩,rest⟩ := valid
    have vu : ∀ x ∈ u, x < 4096 := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (w.1.mem_iff.mp hx)
      have := List.mem_range.mp ht
      omega
    have vv : ∀ x ∈ v, x < 4096 := fun x hx =>
      vu x ((List.rotate_perm v i).mem_iff.mpr hx)
    have rot1 : shift (if r then E l.reverse else E l) i (n-i) = E u := by
      rw [show (if r then E l.reverse else E l) = E v by unfold v;split <;> rfl]
      exact (enc_rot E e0 es vl ib vv).1
    have rot2 : shift (if r then E l else E l.reverse) (n-i) i = E u.reverse := by
      rw [show (if r then E l else E l.reverse) = E v.reverse by cases r <;> simp [v]]
      exact (enc_rot E e0 es vl ib vv).2
    obtain ⟨fm,fd,rm,rd⟩ := enc_split_at E e0 es ul jb vu
    simp only [rot1,rot2,fm,fd,rm,rd] at pa pb qa qb rest
    let a := u.take j
    let b := u.drop j
    have ab : a++b = u := List.take_append_drop j u
    have al : a.length = j := List.length_take_of_le (by omega)
    have bl : b.length = n-j := by simp [b,ul]
    have va : ∀ x ∈ a, x < 4096 := fun x hx =>
      vu x (ab ▸ List.mem_append_left b hx)
    have vb : ∀ x ∈ b, x < 4096 := fun x hx =>
      vu x (ab ▸ List.mem_append_right a hx)
    have ra : ∀ x ∈ a.reverse, x < 4096 := by simpa using va
    have rb : ∀ x ∈ b.reverse, x < 4096 := by simpa using vb
    rw [enc_head E e0 es ra,List.head?_reverse] at pa
    rw [enc_head E e0 es rb,List.head?_reverse] at pb
    rw [enc_head E e0 es va] at qa
    rw [enc_head E e0 es vb] at qb
    have neA : a ≠ [] := by intro e;rw [e,List.length_nil] at al;omega
    have neB : b ≠ [] := by intro e;rw [e,List.length_nil] at bl;omega
    have old : win n (a++b) := ab.symm ▸ w
    by_cases eq : n = m
    · rw [← eq]; exact ⟨a,b,old,neA,neB,po pa,po pb,po qa,po qb⟩
    have next := OMA.R_OeisA229232_conjecture_1_R3.join (n := n) (a := a) (b := b)
      old ⟨neA,neB,po pa,po pb,po qa,po qb⟩
    refine ih _ _ next ?_ (by omega) (by omega) (by omega)
    have revEq : ((n+1)::(a.reverse ++ (n+2)::b)).reverse =
        b.reverse ++ (n+2)::(a ++ [n+1]) := by simp [List.reverse_append]
    rw [revEq,es,enc_append E e0 es,List.length_reverse,al,es,
      enc_append E e0 es,List.length_reverse,bl,es,enc_append E e0 es,al,es,e0,
      mul_zero,add_zero]
    exact rest



/-- Cut before two distinct elements after a cyclic rotation. -/
lemma two_arcs {α : Type*} {R : α → α → Prop} {l : List α}
    (c : l.IsChain R ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, R x y)
    {i j : α} (h : i ≠ j) (hi : i ∈ l) (hj : j ∈ l) :
    ∃ a b, ((i::a) ++ j::b).Perm l ∧ ((i::a) ++ j::b).IsChain R ∧
      ∀ x ∈ ((i::a) ++ j::b).getLast?, ∀ y ∈ ((i::a) ++ j::b).head?, R x y := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hi
  have p := List.perm_append_comm (l₁:=i::t) (l₂:=s)
  have cyc := swap_cycle _ _ c
  obtain ⟨a,b,e⟩ := List.append_of_mem (show j ∈ t ++ s by
    have mem := p.mem_iff.mpr hj
    simpa [h.symm] using mem)
  refine ⟨a,b,?_,?_⟩
  · simpa only [List.cons_append,e] using p
  simpa only [List.cons_append,e] using cyc

/-- Expansion by two up to saturation lets us fix any two independent
incidences in advance. Hall is applied with two singleton rows. -/
lemma reserve {m : ℕ} (t : Fin m → Finset (Fin m))
    (exp : ∀ S : Finset (Fin m), S.Nonempty → min m (S.card + 2) ≤ (S.biUnion t).card)
    {i j x y : Fin m} (ij : i ≠ j) (xy : x ≠ y) (ix : x ∈ t i) (jy : y ∈ t j) :
    ∃ f : Equiv.Perm (Fin m), (∀ p, f p ∈ t p) ∧ f i = x ∧ f j = y := by
  let u := fun p : Fin m => if p = i then ({x} : Finset _) else if p = j then {y} else t p
  have hall (S : Finset (Fin m)) : S.card ≤ (S.biUnion u).card := by
    let A := S \ {i,j}
    by_cases ne : A.Nonempty
    · have sub : A.biUnion t ⊆ S.biUnion u := by
        intro q hq
        obtain ⟨p,hp,h⟩ := mem_biUnion.mp hq
        obtain ⟨ps,pne⟩ := mem_sdiff.mp hp
        simp only [mem_insert,mem_singleton,not_or] at pne
        exact mem_biUnion.mpr ⟨p,ps,by simpa [u,pne.1,pne.2] using h⟩
      have sz : S.card ≤ A.card + 2 := by
        have h : S ⊆ A ∪ {i,j} := by intro p hp; simp [A,hp];tauto
        exact (card_le_card h).trans ((card_union_le _ _).trans (by simp [ij]))
      exact (le_min (by simpa using card_le_univ S) sz).trans ((exp A ne).trans (card_le_card sub))
    have sub : S ⊆ {i,j} := fun p hp => by
      by_contra no;exact ne ⟨p,mem_sdiff.mpr ⟨hp,no⟩⟩
    let g := fun p : Fin m => if p = i then x else y
    have both (p) (hp : p ∈ S) : p = i ∨ p = j := by simpa using sub hp
    have inj : Set.InjOn g (S : Set _) := by
      intro a ha b hb eq
      rcases both a ha with rfl|rfl <;> rcases both b hb with rfl|rfl <;>
        simp_all only [g,if_true,if_false,Ne.symm ij,Ne.symm xy,eq_self]
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    refine mem_biUnion.mpr ⟨p,hp,?_⟩
    rcases both p hp with rfl|rfl <;> simp [g,u,ij.symm]
  obtain ⟨f,hf,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' u).mp hall
  have fi : f i = x := by simpa [u] using mem i
  have fj : f j = y := by simpa [u,ij.symm] using mem j
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),?_,fi,fj⟩
  intro p
  change f p ∈ t p
  by_cases pi : p = i
  · simpa [pi,fi] using ix
  by_cases pj : p = j
  · simpa [pj,fj] using jy
  simpa [u,pi,pj] using mem p



set_option maxHeartbeats 5000000 in
theorem tail_case (marked : H1) (room : H2) (m : ℕ) (start : 2047 ≤ m) :
    ∃ a b : List ℕ, ((a ++ b).Perm ((List.range (2*m+1)).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
      a ≠ [] ∧ b ≠ [] ∧
      ((2*m+2)*a.getLast?.getD 0-1).Prime ∧ ((2*m+2)*b.getLast?.getD 0-1).Prime ∧
      ((2*m+3)*a.head?.getD 0-1).Prime ∧ ((2*m+3)*b.head?.getD 0-1).Prime := by

  /- The rank among the three consecutive runs of evens of step six. -/
  let row {m : ℕ} (i : Fin m) : Fin m :=
    ⟨i.val / 3 + (if i.val % 3 = 0 then 0 else if i.val % 3 = 1 then
       (m+2)/3 else (m+2)/3 + (m+1)/3), by split_ifs <;> omega⟩

  have row_inj (m : ℕ) : Function.Injective (@row m) := by
    intro i j e
    apply Fin.ext
    have a := congrArg Fin.val e
    unfold row at a
    simp only at a
    split_ifs at a <;> omega

  let rows (m : ℕ) : Equiv.Perm (Fin m) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (row_inj m))

  let move (m : ℕ) : Equiv.Perm (Fin m) :=
    (rows m).trans ((finRotate m).trans (rows m).symm)

  let successor {m : ℕ} (i : Fin m) : ℕ :=
    if i.val + 3 < m then i.val + 3 else (i.val+1)%3

  have next_row {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
      (move m i).val = successor i := by
    let j : Fin m := ⟨successor i, by unfold successor; split <;> omega⟩
    have hr : rows m j = finRotate m (rows m i) := by
      apply Fin.ext
      cases m with
      | zero => omega
      | succ m =>
        have add : (finRotate (m+1) (rows (m+1) i)).val =
            if (row i).val < m then (row i).val + 1 else 0 := by
          change (finRotate _ (row i)).val = _
          generalize row i = z
          obtain ⟨k,hk⟩ := z
          change _ = if k < m then k+1 else 0
          split
          next h => rw [finRotate_of_lt h]
          next h => have eq : k = m := by omega
                    subst k; rw [finRotate_last']
        rw [add]
        change (row j).val = _
        simp only [row, j, successor]
        split_ifs <;> omega
    have e : move m i = j := by
      change (rows m).symm (finRotate m (rows m i)) = _
      rw [← hr, Equiv.symm_apply_apply]
    exact congrArg Fin.val e

  have order_exists {m : ℕ} (hm : 3 ≤ m) :
      ∃ l : List (Fin m), l.Nodup ∧ (∀ i, i ∈ l) ∧
        l.IsChain (fun i j => move m i = j) ∧
        ∀ i ∈ l.getLast?, ∀ j ∈ l.head?, move m i = j := by
    cases m with
    | zero => omega
    | succ n =>
      let r := rows (n+1)
      let l := (List.finRange (n+1)).map r.symm
      have len : l.length = n+1 := by simp [l]
      have val (i : ℕ) (h : i < l.length) :
          l[i] = r.symm ⟨i, by omega⟩ := by simp [l,List.getElem_finRange]
      refine ⟨l, (List.nodup_finRange _).map r.symm.injective, ?_, ?_, ?_⟩
      · intro i
        exact List.mem_map.mpr ⟨r i,List.mem_finRange _,r.symm_apply_apply _⟩
      · rw [List.isChain_iff_getElem]
        intro i hi
        rw [val, val]
        change r.symm (finRotate _ (r (r.symm _))) = r.symm _
        rw [r.apply_symm_apply, finRotate_of_lt (by omega : i < n)]
      · intro i hi j hj
        rw [List.getLast?_eq_getElem?, len, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega : n < l.length), val] at hi
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < l.length),val] at hj
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hj
        change r.symm (finRotate _ (r (r.symm _))) = r.symm _
        rw [r.apply_symm_apply,finRotate_last']

  let oddStart (x : ℕ) : ℕ := if x = 0 then 1 else 2*x+3

  let block (x y : ℕ) : List ℕ :=
    if x = 0 then [1,3,2*y+2] else [2*x+3,2*y+2]

  have in_block (x y z : ℕ) : z ∈ block x y ↔
      (x = 0 ∧ z = 1) ∨ z = 2*x+3 ∨ z = 2*y+2 := by
    unfold block; split <;> simp_all

  have distinct_block (x y : ℕ) : (block x y).Nodup := by
    unfold block; split <;> simp; omega

  have start_block (x y : ℕ) : (block x y).head? = some (oddStart x) := by
    unfold block oddStart; split <;> rfl

  have end_block (x y : ℕ) : (block x y).getLast? = some (2*y+2) := by
    unfold block; split <;> rfl

  have block_ne (x y : ℕ) : block x y ≠ [] := by
    unfold block; split <;> simp

  have block_chain (x y : ℕ) (e : ((2*y+2)*(2*x+3)-1).Prime) :
      (block x y).IsChain (fun a b : ℕ => (a*b-1).Prime) := by
    by_cases h : x = 0
    · subst x
      exact List.isChain_cons_cons.mpr ⟨by decide,List.isChain_cons_cons.mpr
        ⟨flipEdge e, List.isChain_singleton _⟩⟩
    · simp only [block,if_neg h]
      exact List.isChain_cons_cons.mpr ⟨flipEdge e,List.isChain_singleton _⟩

  have all_labels {m : ℕ} (hm : 3 ≤ m) {l : List (Fin m)}
      (nd : l.Nodup) (all : ∀ i, i ∈ l) (σ f : Equiv.Perm (Fin m)) :
      (l.flatMap (fun i => block (f i).val (σ i).val)).Perm
        ((List.range (2*m+1)).map (·+1)) := by
    have nod : (l.flatMap (fun i => block (f i).val (σ i).val)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun _ _ => distinct_block .., ?_⟩
      apply List.Pairwise.imp _ nd
      intro i j ne
      have ff : (f i).val ≠ (f j).val := fun e => ne (f.injective (Fin.ext e))
      have ss : (σ i).val ≠ (σ j).val := fun e => ne (σ.injective (Fin.ext e))
      intro x hx hy
      rw [in_block] at hx hy
      omega
    apply (List.perm_ext_iff_of_nodup nod (List.nodup_range.map (by
      intro x y h; change x+1 = y+1 at h; omega))).mpr
    intro x
    rw [List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨i,_,hx⟩
      rw [in_block] at hx
      exact ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
    rintro ⟨a,ha,rfl⟩
    have lt := List.mem_range.mp ha
    by_cases even : a % 2 = 0
    · let w : Fin m := ⟨(a-2)/2,by omega⟩
      refine ⟨f.symm w,all _,?_⟩
      rw [in_block,Equiv.apply_symm_apply]
      simp only [w]
      omega
    let w : Fin m := ⟨a/2,by omega⟩
    refine ⟨σ.symm w,all _,?_⟩
    rw [in_block,Equiv.apply_symm_apply]
    simp only [w]
    omega

  have chain_blocks {m : ℕ} (σ f : Equiv.Perm (Fin m))
      (pr : ∀ i, ((2*i.val+2)*oddStart (f i).val-1).Prime ∧
        ((2*(σ i).val+2)*(2*(f i).val+3)-1).Prime)
      {l : List (Fin m)} (h : l.IsChain (fun i j => σ i = j)) :
      (l.flatMap fun i => block (f i).val (σ i).val).IsChain
        (fun a b : ℕ => (a*b-1).Prime) := by
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨link,chain⟩ := List.isChain_cons.mp h
      rw [List.flatMap_cons,List.isChain_append]
      refine ⟨block_chain _ _ (pr x).2,ih chain,?_⟩
      intro a ha b hb
      rw [end_block] at ha
      obtain rfl := Option.some.inj ha
      cases xs with
      | nil => simp at hb
      | cons p ps =>
        rw [List.flatMap_cons,List.head?_append_of_ne_nil _ (block_ne _ _),start_block] at hb
        obtain rfl := Option.some.inj hb
        rw [link p rfl]
        exact (pr p).1

  have end_blocks {m : ℕ} (σ f : Equiv.Perm (Fin m))
      (x : Fin m) (a : List (Fin m)) {y : Fin m}
      (hy : ∀ z ∈ (x::a).getLast?, σ z = y) :
      ((x::a).flatMap (fun i => block (f i).val (σ i).val)).getLast? =
        some (2*y.val+2) := by
    induction a generalizing x with
    | nil => simp [hy x rfl,end_block]
    | cons z a ih =>
      rw [List.getLast?_cons_of_ne_nil (by simp)] at hy
      rw [List.flatMap_cons,List.getLast?_append_of_ne_nil _ (by
        simp [List.flatMap_cons,block_ne])]
      exact ih z hy

  have construct {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (ij : i ≠ j)
      (σ f : Equiv.Perm (Fin m)) (l : List (Fin m)) (nd : l.Nodup) (mem : ∀ i, i ∈ l)
      (ch : l.IsChain (fun i j => σ i = j)) (cl : ∀ i ∈ l.getLast?, ∀ j ∈ l.head?, σ i = j)
      (pr : ∀ i, ((2*i.val+2)*oddStart (f i).val-1).Prime ∧
        ((2*(σ i).val+2)*(2*(f i).val+3)-1).Prime)
      (hi : ((2*m+3)*(2*i.val+2)-1).Prime) (hj : ((2*m+3)*(2*j.val+2)-1).Prime)
      (ui : ((2*m+2)*oddStart (f i).val-1).Prime) (uj : ((2*m+2)*oddStart (f j).val-1).Prime) :
      ∃ a b : List ℕ, ((a ++ b).Perm ((List.range (2*m+1)).map (·+1)) ∧
        (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
        ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
        a ≠ [] ∧ b ≠ [] ∧
        ((2*m+2)*a.getLast?.getD 0-1).Prime ∧ ((2*m+2)*b.getLast?.getD 0-1).Prime ∧
        ((2*m+3)*a.head?.getD 0-1).Prime ∧ ((2*m+3)*b.head?.getD 0-1).Prime := by
    obtain ⟨a,b,perm,chain,wrap⟩ := two_arcs ⟨ch,cl⟩ ij (mem i) (mem j)
    let g := fun z : Fin m => block (f z).val (σ z).val
    let A := (i::a).flatMap g
    let B := (j::b).flatMap g
    have endA : A.getLast? = some (2*j.val+2) :=
      end_blocks σ f i a (fun z hz => (List.isChain_append.mp chain).2.2 z hz j rfl)
    rw [List.getLast?_append_of_ne_nil _ (by simp),List.head?_append_of_ne_nil _ (by simp)] at wrap
    have endB : B.getLast? = some (2*i.val+2) :=
      end_blocks σ f j b (fun z hz => wrap z hz i rfl)
    have startA : A.head? = some (oddStart (f i).val) := by
      unfold A g
      rw [List.flatMap_cons,List.head?_append_of_ne_nil _ (block_ne _ _),start_block]
    have startB : B.head? = some (oddStart (f j).val) := by
      unfold B g
      rw [List.flatMap_cons,List.head?_append_of_ne_nil _ (block_ne _ _),start_block]
    have na : A ≠ [] := by intro e; simp [e] at startA
    have nb : B ≠ [] := by intro e; simp [e] at startB
    have pm : (A++B).Perm ((List.range (2*m+1)).map (·+1)) := by
      unfold A B
      rw [← List.flatMap_append]
      exact all_labels hm (nd.perm perm.symm) (fun z => perm.mem_iff.mpr (mem z)) σ f
    have hchain : (A++B).IsChain (fun x y : ℕ => (x*y-1).Prime) := by
      unfold A B
      rw [← List.flatMap_append]
      exact chain_blocks σ f pr chain
    have hc : ∀ x ∈ (A++B).getLast?, ∀ y ∈ (A++B).head?, (x*y-1).Prime := by
      rw [List.getLast?_append_of_ne_nil _ nb,List.head?_append_of_ne_nil _ na,endB,startA]
      simpa using (pr i).1
    have hrev := rev ⟨hchain,hc⟩
    refine ⟨B.reverse,A.reverse,?_,by simpa using nb,by simpa using na,?_,?_,?_,?_⟩
    · rw [← List.reverse_append]
      exact ⟨(List.reverse_perm _).trans pm,hrev⟩
    · simpa only [List.getLast?_reverse,startB,Option.getD_some] using uj
    · simpa only [List.getLast?_reverse,startA,Option.getD_some] using ui
    · simpa only [List.head?_reverse,endB,Option.getD_some] using hi
    · simpa only [List.head?_reverse,endA,Option.getD_some] using hj

  obtain ⟨i,j,x,y,ij,xy,⟨ai,xx,hi,hx,pi,qi⟩,⟨aj,yy,hj,hy,pj,qj⟩⟩ := marked m start
  have hm : 3 ≤ m := by omega
  obtain ⟨l,nd,all,ch,cl⟩ := order_exists hm
  let t := fun p : Fin m => univ.filter fun q : Fin m =>
    ((2*p.val+2) * oddStart q.val - 1).Prime ∧
    ((2*successor p+2)*(2*q.val+3)-1).Prime
  have ix : x ∈ t i := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · simpa [oddStart,xx] using pi
    rw [show 2 * successor i + 2 = 2 * i.val + 8 by
      simp only [successor,if_pos ai];omega]
    exact qi
  have jy : y ∈ t j := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · simpa [oddStart,yy] using pj
    rw [show 2 * successor j + 2 = 2 * j.val + 8 by
      simp only [successor,if_pos aj];omega]
    exact qj
  obtain ⟨f,mem,fx,fy⟩ := reserve t (room m start) ij xy ix jy
  refine construct hm ij (move m) f l nd all ch cl ?_ hi hj ?_ ?_
  · intro p
    rw [next_row hm]
    exact (mem_filter.mp (mem p)).2
  · simpa [fx,oddStart,xx] using hx
  · simpa [fy,oddStart,yy] using hy



theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_1_R3.H2 := by
  intro h1 h2 n lo par _
  by_cases small : n ≤ 4093
  · exact initial n lo par small
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2,by omega⟩
  exact tail_case h1 h2 m (by omega)


end OMA.R_OeisA229232_conjecture_1_R3_H2_R1
