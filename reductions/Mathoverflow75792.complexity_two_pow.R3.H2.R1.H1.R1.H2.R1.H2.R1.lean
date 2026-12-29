import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1_H2_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1

-- Credit: @MonMothma1ABY, PR 396562 for the product decomposition,
-- logarithmic test, and the starting residue estimates.
/-
Strip the three offsets from the expressions in the parent hypothesis.
At 187 and 197 a fifth unit of cost is already impossible. Removing
a fourth unit leaves enough factors of three for a successive residue
test, taking one variable out at a time. K and J give the last two
depths, and R and G the two earlier cutoffs at each endpoint.

For the other exponents combine b and c into one block K. After taking
a divisor U out of the original number, write the quotient as S+W.
In every placement W=x+r*L with L dividing S. A short W can be
charged without either offset. For a longer W, the reduced denominator
of S/(W-x) divides r, and x is the low digit of W modulo the gcd.
This leaves two one-block estimates. The cost of a multiple uses a
separate lower bound, since complexity need not be monotone.
-/

/-- A short gap between a divisor quotient and a single block K.
The third sum is either a factor of that block's multiplier or
part of the divisor. No choice of the two earlier offsets remains. -/
def H1 : Prop :=
  ∀ n d p v K U : ℕ, 189 ≤ n → n ≠ 197 → n%2=1 →
    0 < d → 0 < p → 0 < v → 0 < K → 730 ≤ U → U ∣ 2^n-1 →
    730 ≤ p+v → p^14 < v → 14*complexity p < complexity v →
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v) →
    2^(127*(complexity p+complexity v)) < (p+v)^256 →
    let S := (p+v)*K*d/U
    let W := (2^n-1)/U-S
    let h := max 2 (Nat.clog 3 ((W^3+7)/8))
    2 ≤ W → 288*2^n ≤ 289*(v*K*d) →
    485*(h+complexity p+Nat.sqrt n+1) ≤ 52*n+7 →
    (n ≤ 199 → h+complexity p ≤ 5) → (n=189 ∨ n=199 → h+complexity p ≤ 4) →
    ((U=d ∧ d^256 ≤ 2^(127*complexity d) ∧ 20 ≤ complexity d ∧
       2029*(h+complexity p+Nat.sqrt n+1)+124*complexity d ≤ 218*n+20 ∧ (n ≤ 195 → d < 2^33)) ∨
      (U=(p+v)*d ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))) →
    2*n ≤ h+complexity p+complexity v+(if K=1 then 0 else complexity K)+
      (if d=1 then 0 else complexity d)+Nat.sqrt n

/-- For a longer gap, test its reduced denominator against the known
leading block. The gcd replaces the free choice of an intermediate factor. -/
def H2 : Prop :=
  ∀ n d p v K U x : ℕ, 189 ≤ n → n ≠ 197 → n%2=1 →
    0 < d → 0 < p → 0 < v → 0 < K → 730 ≤ U → U ∣ 2^n-1 →
    730 ≤ p+v → p^14 < v → 14*complexity p < complexity v →
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v) →
    2^(127*(complexity p+complexity v)) < (p+v)^256 →
    let S := (p+v)*K*d/U
    let W := (2^n-1)/U-S
    let G := Nat.gcd S (W-x)
    let j := (W-x)/G
    let h := complexity x+min (complexity j) (Nat.clog 3 ((2*j)^3))
    0 < x → x < G → 2*x < W → W%G=x → 0 < j → j*G+x=W → (S/G).Coprime j →
    8*3^h < W^3 → 288*2^n ≤ 289*(v*K*d) →
    485*(h+complexity p+Nat.sqrt n+1) ≤ 52*n+7 →
    (n ≤ 199 → h+complexity p ≤ 5) → (n=189 ∨ n=199 → h+complexity p ≤ 4) →
    ((U=d ∧ d^256 ≤ 2^(127*complexity d) ∧ 20 ≤ complexity d ∧
       2029*(h+complexity p+Nat.sqrt n+1)+124*complexity d ≤ 218*n+20 ∧ (n ≤ 195 → d < 2^33)) ∨
      (U=(p+v)*d ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))) →
    2*n ≤ h+complexity p+complexity v+(if K=1 then 0 else complexity K)+
      (if d=1 then 0 else complexity d)+Nat.sqrt n

/- At the first odd endpoint, the congruence and the size constraint
together eliminate the entire unstripped last factor. -/
set_option maxRecDepth 4000 in
lemma endpoint_divisor {d : ℕ} (hd : d ∣ 2^187-1)
    (h : (3^106*d ≤ 2^187 ∧ 2^187%27=(1+d)%27) ∨
        (3^100*d ≤ 2^187 ∧ 2^187%3^11=(1+d)%3^11)) : False := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ht : ∀ k j : Fin 140, ¬ (19+27*(140*k.val+j.val)) ∣ 2^187-1 := by
      decide +kernel
    let q := d/27
    have hq : q < 140*140 := by unfold q; omega
    have hu := ht ⟨q/140,by omega⟩ ⟨q%140,by omega⟩
    dsimp only at hu
    have he : 19+27*(140*(q/140)+q%140) = d := by unfold q; omega
    rw [he] at hu
    exact hu hd
  have ht : ∀ i : Fin 2150, ¬ (2^187%3^11+3^11*i.val-1) ∣ 2^187-1 := by
    decide +kernel
  have hu := ht ⟨(1+d)/3^11,by omega⟩
  dsimp only at hu
  rw [h2,Nat.mod_add_div,show 1+d-1=d by omega] at hu
  exact hu hd

/- At the higher endpoint the normalized interval is very short. The
division test rules out a common divisor in the required residue class. -/
set_option maxRecDepth 4000 in
lemma next_divisor {d : ℕ} (hd : d ∣ 2^197-1)
    (h : (3^112*d ≤ 2^197 ∧ 2^197%9=(1+d)%9) ∨
        (3^106*d ≤ 2^197 ∧ 2^197%3^11=(1+d)%3^11)) : False := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ho : ¬ 2 ∣ d := fun he => (by decide +kernel : ¬ 2 ∣ 2^197-1) (he.trans hd)
    have ht : ∀ k j : Fin 202, ¬ (13+18*(202*k.val+j.val)) ∣ 2^197-1 := by
      decide +kernel
    let q := d/18
    have hq : q < 202*202 := by unfold q; omega
    have hu := ht ⟨q/202,by omega⟩ ⟨q%202,by omega⟩
    dsimp only at hu
    have he : 13+18*(202*(q/202)+q%202) = d := by unfold q; omega
    rw [he] at hu
    exact hu hd
  have ht : ∀ i : Fin 3020, ¬ (2^197%3^11+3^11*i.val-1) ∣ 2^197-1 := by
    decide +kernel
  have hu := ht ⟨(1+d)/3^11,by omega⟩
  dsimp only at hu
  rw [h2,Nat.mod_add_div,show 1+d-1=d by omega] at hu
  exact hu hd

lemma surplus {n m k u C : ℕ} (hr : 2^n%m ≤ 1+C*u) (hu : 3^k*u ≤ 2^n)
    (hbad : 3^k+C*2^n < (2^n%m)*3^k) : False := by
  have hz := Nat.mul_le_mul_right (3^k) hr
  rw [add_mul,one_mul,mul_assoc,mul_comm u] at hz
  exact (not_le.mpr hbad) (hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C hu) _))

lemma small_residue (m : ℕ) {a : ℕ} (ha : 0 < a) : a%m+1 ≤ 2*a := by
  have := Nat.mod_le a m
  omega

lemma deepest {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a d : ℕ} (ha : 0 < a) (hs : a*d ≤ 2^n) (hg : 3^K ∣ a)
    (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(8*d)) : False := by
  have h := hr (3^K)
  rw [Nat.mod_eq_zero_of_dvd hg,zero_add,one_mul] at h
  exact surplus (k:=K) h ((Nat.mul_le_mul_right _ (Nat.le_of_dvd ha hg)).trans hs)
    (by rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel)

lemma two_high {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a*b*d ≤ 2^n)
    (hg : 3^(K+J) ∣ a*b) (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(b%m+1)*(4*d)) : False := by
  rcases power_split (k:=K) (l:=J) hg with h|h
  · apply deepest hn (d:=b*d) ha (by rwa [← mul_assoc]) h
    intro m
    apply (hr m).trans
    apply Nat.add_le_add_left
    calc
      _ ≤ (a%m+1)*(2*b)*(4*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (small_residue m hb))
      _ = _ := by ring
  have hg' : 3^(K+J) ∣ b*a := by rw [mul_comm]; exact hg
  rcases power_split (k:=K) (l:=J) hg' with h'|h'
  · apply deepest hn (d:=a*d) hb (by rwa [← mul_assoc,mul_comm b]) h'
    intro m
    apply (hr m).trans
    apply Nat.add_le_add_left
    calc
      _ ≤ (2*a)*(b%m+1)*(4*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (small_residue m ha))
      _ = _ := by ring
  have ht := hr (3^(J+1))
  rw [Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_zero_of_dvd h',zero_add,one_mul,one_mul] at ht
  exact surplus (k:=K+J) ht ((Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos ha hb) hg)).trans hs)
    (by rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel)

lemma mid_exit {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a*b*c*d ≤ 2^n) (hg : 3^(K+J) ∣ a*b)
    (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(b%m+1)*(c%m+1)*(2*d)) : False := by
  apply two_high hn (d:=c*d) ha hb (by rwa [← mul_assoc]) hg
  intro m
  apply (hr m).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (a%m+1)*(b%m+1)*(2*c)*(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (small_residue m hc))
    _ = _ := by ring

lemma three_high {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a*b*c*d ≤ 2^n)
    (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(b%m+1)*(c%m+1)*(2*d))
    (hg : 3^(K+J+R) ∣ a*b*c ∨ (3^(K+J+10) ∣ a*b*c ∧ d ∣ 2^n-1 ∧
        (3^11 ∣ a → 3^11 ∣ b → 3^11 ∣ c → 2^n%3^11=(1+d)%3^11))) : False := by
  have hp := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have split : ∃ l : ℕ, 3^(K+J+l) ∣ a*b*c ∧ ¬ (3^(l+1) ∣ a ∧ 3^(l+1) ∣ b ∧ 3^(l+1) ∣ c) := by
    rcases hg with hg|⟨hg,hd,he⟩
    · refine ⟨R,hg,?_⟩
      rintro ⟨h1,h2,h3⟩
      have ht := hr (3^(R+1))
      rw [Nat.mod_eq_zero_of_dvd h1,Nat.mod_eq_zero_of_dvd h2,Nat.mod_eq_zero_of_dvd h3,
        zero_add,one_mul,one_mul,one_mul] at ht
      exact surplus (k:=K+J+R) ht ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hg)).trans hs)
        (by rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel)
    refine ⟨10,hg,?_⟩
    rintro ⟨h1,h2,h3⟩
    have hv := And.intro ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hg)).trans hs) (he h1 h2 h3)
    rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact endpoint_divisor hd (.inr hv)
    exact next_divisor hd (.inr hv)
  obtain ⟨l,hl,ht⟩ := split
  rcases power_split (k:=K+J) (l:=l) hl with hab|hc'
  · exact mid_exit hn ha hb hc hs hab hr
  rw [mul_right_comm a b c] at hl
  rcases power_split (k:=K+J) (l:=l) hl with hac|hb'
  · exact mid_exit hn ha hc hb (by rwa [mul_right_comm a c b]) hac
      (fun m => by rw [mul_right_comm (a%m+1) (c%m+1)]; exact hr m)
  rw [mul_comm a c,mul_comm _ b,← mul_assoc] at hl
  have hbc := (power_split (k:=K+J) (l:=l) hl).resolve_right (fun h => ht ⟨h,hb',hc'⟩)
  exact mid_exit hn (d:=d) hb hc ha (by rw [mul_comm (b*c) a,← mul_assoc a b c]; exact hs) hbc
    (fun m => by rw [mul_comm ((b%m+1)*(c%m+1)) (a%m+1),← mul_assoc (a%m+1) (b%m+1) (c%m+1)]; exact hr m)

lemma fourth_exit {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c f d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hs : a*b*c*f*d ≤ 2^n) (hg : 3^(K+J+R) ∣ a*b*c)
    (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(b%m+1)*(c%m+1)*(f%m+1)*d) : False := by
  apply three_high hn ha hb hc (d:=f*d) (by rwa [← mul_assoc]) _ (.inl hg)
  intro m
  apply (hr m).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (a%m+1)*(b%m+1)*(c%m+1)*(2*f)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (small_residue m hf))
    _ = _ := by ring

lemma four_high {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c f d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hs : a*b*c*f*d ≤ 2^n) (hd : d ∣ 2^n-1) (hg : 3^(K+J+R+G) ∣ a*b*c*f)
    (hr : ∀ m : ℕ, 2^n%m ≤ 1+(a%m+1)*(b%m+1)*(c%m+1)*(f%m+1)*d)
    (he : 3^(G+1) ∣ a → 3^(G+1) ∣ b → 3^(G+1) ∣ c → 3^(G+1) ∣ f → 2^n%3^(G+1)=(1+d)%3^(G+1)) : False := by
  rcases power_split (k:=K+J+R) (l:=G) hg with h|hf'
  · exact fourth_exit hn (d:=d) ha hb hc hf hs h hr
  rw [mul_right_comm (a*b) c f] at hg
  rcases power_split (k:=K+J+R) (l:=G) hg with h|hc'
  · exact fourth_exit hn (d:=d) ha hb hf hc (by rwa [mul_right_comm (a*b) f c]) h
      (fun m => by rw [mul_right_comm _ (f%m+1) (c%m+1)]; exact hr m)
  rw [mul_right_comm a b f,mul_right_comm (a*f) b c,mul_right_comm a f c] at hg
  rcases power_split (k:=K+J+R) (l:=G) hg with h|hb'
  · exact fourth_exit hn (d:=d) ha hc hf hb (by convert hs using 2; ac_rfl) h
      (fun m => by convert hr m using 3; ac_rfl)
  rw [show a*c*f*b=b*c*f*a by ac_rfl] at hg
  rcases power_split (k:=K+J+R) (l:=G) hg with h|ha'
  · exact fourth_exit hn (d:=d) hb hc hf ha (by convert hs using 2; ac_rfl) h
      (fun m => by convert hr m using 3; ac_rfl)
  have h0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hf) ha
  have h1 := Nat.mul_le_mul_right d (Nat.le_of_dvd h0 hg)
  rw [show b*c*f*a=a*b*c*f by ac_rfl] at h1
  have hv := And.intro (h1.trans hs) (he ha' hb' hc' hf')
  rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact endpoint_divisor hd (.inl hv)
  exact next_divisor hd (.inl hv)

lemma straight {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d E : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a*b*c*d < 2^n) (hd : d ∣ 2^n-1) (hd3 : ¬3 ∣ d)
    (hg : (E=2 ∧ 3^(K+J+R+G) ∣ a*b*c*d) ∨ (E=1 ∧ 3^(K+J+10) ∣ a*b*c*d))
    (hr : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ 2^n%m=(1+k*d)%m ∧
      k ≤ (a%m+1)*(b%m+1)*(c%m+1)*E) : False := by
  have he : E ≤ 2 := by rcases hg with h|h <;> omega
  refine three_high hn ha hb hc hs.le ?_ ?_
  · intro m
    obtain ⟨k,_,hk,h⟩ := hr m
    rw [hk,← mul_assoc _ 2 d]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ he))) _)
  have h3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hd3
  rcases hg with ⟨_,hg⟩|⟨rfl,hg⟩
  · exact .inl ((h3.pow_left (K+J+R)).dvd_of_dvd_mul_right
      ((pow_dvd_pow _ (by omega : K+J+R ≤ K+J+R+G)).trans hg))
  refine .inr ⟨(h3.pow_left (K+J+10)).dvd_of_dvd_mul_right hg,hd,?_⟩
  intro ha' hb' hc'
  obtain ⟨k,hk,he,hu⟩ := hr (3^11)
  rw [Nat.mod_eq_zero_of_dvd ha',Nat.mod_eq_zero_of_dvd hb',Nat.mod_eq_zero_of_dvd hc'] at hu
  rw [show k=1 by omega,one_mul] at he
  exact he

lemma four_cover {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c f d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hs : a*b*c*f*d < 2^n) (hd : d ∣ 2^n-1) (hd3 : ¬3 ∣ d)
    (hg : 3^(K+J+R+G) ∣ a*b*c*f*d)
    (hr : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ 2^n%m=(1+k*d)%m ∧
      k ≤ (a%m+1)*(b%m+1)*(c%m+1)*(f%m+1)) : False := by
  have h3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hd3
  refine four_high hn ha hb hc hf hs.le hd ((h3.pow_left _).dvd_of_dvd_mul_right hg) ?_ ?_
  · intro m
    obtain ⟨k,_,he,hu⟩ := hr m
    rw [he]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)
  intro ha' hb' hc' hf'
  obtain ⟨k,hk,he,hu⟩ := hr (3^(G+1))
  rw [Nat.mod_eq_zero_of_dvd ha',Nat.mod_eq_zero_of_dvd hb',Nat.mod_eq_zero_of_dvd hc',
    Nat.mod_eq_zero_of_dvd hf'] at hu
  rw [show k=1 by omega,one_mul] at he
  exact he

lemma internal_sum {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hs : a*b*c*d < 2^n) (hd : d ∣ 2^n-1) (hd3 : ¬3 ∣ d)
    (hg : ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ a=(1+y)*z ∧ 3^(K+J+R+G) ∣ y*z*(b*c*d))
    (hr : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ 2^n%m=(1+k*d)%m ∧
      k ≤ (a%m+1)*(b%m+1)*(c%m+1)*1) : False := by
  obtain ⟨y,z,hy,hz,rfl,hg⟩ := hg
  have hh : y*z*b*c*d < 2^n := by
    apply lt_of_le_of_lt _ hs
    gcongr
    omega
  apply four_cover hn hy hz hb hc hh hd hd3 (by simpa only [mul_assoc] using hg)
  intro m
  obtain ⟨k,hk,he,hu⟩ := hr m
  rw [mul_one] at hu
  refine ⟨k,hk,he,hu.trans ?_⟩
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have hy' : y ≡ y%m [MOD m] := (Nat.mod_mod _ _).symm
  have hz' : z ≡ z%m [MOD m] := (Nat.mod_mod _ _).symm
  have h : ((1+y)*z)%m=((1+y%m)*(z%m))%m := ((Nat.ModEq.refl _).add hy').mul hz'
  rw [h]
  have hh' := Nat.mod_le ((1+y%m)*(z%m)) m
  rw [add_comm 1] at hh' ⊢
  rw [mul_add,mul_one]
  omega

lemma external_sum {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a*b*c*d < 2^n) (hd : d ∣ 2^n-1) (hd3 : ¬3 ∣ d)
    (hg : ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ d=(1+y)*z ∧ 3^(K+J+R+G) ∣ y*z*(a*b*c))
    (hr : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ 2^n%m=(1+k*d)%m ∧
      k ≤ (a%m+1)*(b%m+1)*(c%m+1)*1) : False := by
  obtain ⟨y,z,hy,hz,rfl,hg⟩ := hg
  have hh : a*b*c*y*z < 2^n := by
    rw [mul_assoc (a*b*c)]
    apply lt_of_le_of_lt _ hs
    gcongr
    omega
  have hd' : z ∣ 2^n-1 := (dvd_mul_left _ _).trans hd
  have h3 : ¬3 ∣ z := fun h => hd3 (dvd_mul_of_dvd_right h _)
  apply four_cover hn ha hb hc hy hh hd' h3 (by rw [mul_comm (y*z),← mul_assoc] at hg; exact hg)
  intro m
  obtain ⟨k,hk,he,hu⟩ := hr m
  rw [mul_one] at hu
  refine ⟨k*(y%m+1),by positivity,?_,Nat.mul_le_mul_right _ hu⟩
  rw [he,← mul_assoc k,add_comm 1 y]
  have hy' : y ≡ y%m [MOD m] := (Nat.mod_mod _ _).symm
  exact (Nat.ModEq.refl _).add (((Nat.ModEq.refl _).mul (hy'.add (Nat.ModEq.refl _))).mul
    (Nat.ModEq.refl _))

/- Strip the leading power of two, so each remaining mantissa occurs
at just one exponent. The checks only concern elementary integer inequalities. -/
set_option maxRecDepth 4500 in
lemma close_terminal {a b n m f : ℕ} (hu : n ≤ 199)
    (hm : (m=1 ∧ f=0) ∨ (m=25 ∧ f=10 ∨ m=35 ∧ f=11 ∨ m=49 ∧ f=12) ∨
      ∃ r s : ℕ, r < 8 ∧ s < 5 ∧ m=1+2^r*3^s ∧ f=1+2*r+3*s)
    (h : 150*2^n ≤ 151*(2^a*3^b*m)) (h' : 2^a*3^b*m < 2^n)
    (hc : 2*a+3*b+f+5+Nat.sqrt n < 2*n) : False := by
  have hb : b < 133 := by omega
  have hp : 0 < m := by
    rcases hm with hm|hm|⟨r,s,_,_,rfl,_⟩ <;> omega
  rw [mul_assoc (2^a)] at h h'
  apply gap_near (c:=3*b+f+1) (by decide) (by decide) (by positivity) h h' (by omega)
  intro j hj h0
  have tab : ∀ i : Fin 133, ∀ v : Fin 44,
      let p := if v.val=0 then 1 else if v.val=1 then 25 else if v.val=2 then 35
               else if v.val=3 then 49 else 1+2^((v.val-4)%8)*3^((v.val-4)/8)
      let q := if v.val=0 then 0 else if v.val < 4 then 9+v.val
               else 1+2*((v.val-4)%8)+3*((v.val-4)/8)
      let w := 3^i.val*p
      let k := Nat.log 2 w+1
      k ≤ 199 → 150*2^k ≤ 151*w → 2*k ≤ 3*i.val+q+1+Nat.sqrt k+4 := by decide +kernel
  rcases hm with ⟨rfl,rfl⟩|(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨r,s,hr,hs,rfl,rfl⟩
  · exact tab ⟨b,hb⟩ 0 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 1 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 2 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 3 (hj.trans hu) h0
  have ht := tab ⟨b,hb⟩ ⟨4+r+8*s,by omega⟩
  dsimp only at ht
  rw [if_neg (by omega : 4+r+8*s ≠ 0),if_neg (by omega : 4+r+8*s ≠ 1),
    if_neg (by omega : 4+r+8*s ≠ 2),if_neg (by omega : 4+r+8*s ≠ 3),
    if_neg (by omega : 4+r+8*s ≠ 0),if_neg (by omega : ¬4+r+8*s < 4),show (4+r+8*s-4)%8=r by omega,
    show (4+r+8*s-4)/8=s by omega] at ht
  exact ht (hj.trans hu) h0

lemma far_terminal {a b n : ℕ} (hu : n ≤ 199)
    (h : 149*2^n ≤ 151*(2^a*3^b)) (h' : 2^a*3^b < 2^n)
    (hc : 2*a+3*b+6+Nat.sqrt n < 2*n) : False := by
  apply gap_near (c:=3*b+2) (by decide) (by decide) (by positivity) h h' (by omega)
  intro j hj h0
  have tab : ∀ i : Fin 133,
      let w := 3^i.val
      let k := Nat.log 2 w+1
      k ≤ 199 → 149*2^k ≤ 151*w → 2*k ≤ 3*i.val+2+Nat.sqrt k+4 := by decide +kernel
  exact tab ⟨b,by omega⟩ (hj.trans hu) h0

theorem fifth_gap {n P c : ℕ} (hl : 187 ≤ n) (hu : n ≤ 199)
    (h : 150*2^n ≤ 151*P) (h' : P < 2^n)
    (hs : 5+c+Nat.sqrt n < 2*n) (hp : Reachable P c ∨ P=1 ∧ c=0)
    (hsmall : 100*3^c < 476*P^3) : False := by
  rcases hp with hp|⟨rfl,rfl⟩
  · rcases close_shape hp hsmall with ⟨a,b,rfl,he⟩|⟨a,b,r,s,rfl,he⟩|⟨a,b,m,f,hf,rfl,he⟩
    · exact close_terminal (a:=a) (b:=b) (m:=1) (f:=0) hu (.inl ⟨rfl,rfl⟩)
        (by simpa using h) (by simpa using h') (by omega)
    · by_cases hm : 149 ≤ 2^r*3^s
      · have hb := Nat.mul_le_mul_left (2^a*3^b) hm
        rw [mul_add,mul_one] at h h'
        rw [mul_comm _ 149] at hb
        apply far_terminal (a:=a+r) (b:=b+s) hu _ _ (by omega)
        · rw [pow_add,pow_add,show 2^a*2^r*(3^b*3^s)=2^a*3^b*(2^r*3^s) by ring]
          omega
        rw [pow_add,pow_add,show 2^a*2^r*(3^b*3^s)=2^a*3^b*(2^r*3^s) by ring]
        omega
      have hr : r < 8 := by
        have hu := Nat.le_mul_of_pos_right (2^r) (by positivity : 0 < 3^s)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have ht : s < 5 := by
        have hu := Nat.le_mul_of_pos_left (3^s) (by positivity : 0 < 2^r)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
      exact close_terminal (f:=1+2*r+3*s) hu (.inr (.inr ⟨r,s,hr,ht,rfl,rfl⟩)) h h' (by omega)
    exact close_terminal (f:=f) hu (.inr (.inl hf)) h h' (by omega)
  have hl' := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  omega

lemma endpoint_fifth {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {P c : ℕ} (h : 150*2^n ≤ 151*P) (h' : P < 2^n)
    (hs : 5+c+Nat.sqrt n < 2*n) (hp : Reachable P c ∨ P=1 ∧ c=0) : False := by
  apply fifth_gap (by omega) (by omega) h h' hs hp
  have h3 := Nat.pow_le_pow_left h 3
  rw [mul_pow,mul_pow] at h3
  rcases hn with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show Nat.sqrt 187=13 by decide +kernel] at hs
    have hb := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : c ≤ 355)
    omega
  rw [show Nat.sqrt 197=14 by decide +kernel] at hs
  have hb := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : c ≤ 374)
  omega

lemma small_price {x : ℕ} (hx : 0 < x) (h1 : complexity x ≤ 2) : x ≤ complexity x := by
  have hr := Reachable.complexity hx
  by_cases hh : complexity x ≤ 1
  · obtain ⟨_,_,_,hc⟩ := hr.dec
    have h := unit_offset hr hh
    omega
  have h := (cube_bound hr).trans (Nat.pow_le_pow_right (by decide) h1)
  have h2 : x < 3 := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
  omega

lemma three_prices {x r p E : ℕ} (hx : 0 < x) (hr : 0 < r) (hp : 0 < p) (he : E ≤ 2)
    (h : complexity x+complexity r+complexity p ≤ E+2) :
    x ≤ E ∧ r ≤ E ∧ p ≤ E ∧ x*p ≤ E ∧ r*p ≤ E := by
  obtain ⟨_,_,_,ix⟩ := (Reachable.complexity hx).dec
  obtain ⟨_,_,_,ir⟩ := (Reachable.complexity hr).dec
  obtain ⟨_,_,_,ip⟩ := (Reachable.complexity hp).dec
  have hx' := small_price hx (by omega)
  have hr' := small_price hr (by omega)
  have hp' := small_price hp (by omega)
  by_cases hp1 : p=1
  · rw [hp1,mul_one,mul_one]; omega
  rw [show x=1 by omega,show r=1 by omega,one_mul]
  omega

lemma representation {n x r p v b c d E : ℕ} (hx : 0 < x) (hp : 0 < p)
    (hb : x ≤ E ∧ r ≤ E ∧ p ≤ E ∧ x*p ≤ E ∧ r*p ≤ E)
    (h : 1+(x+(r+(p+v)*b)*c)*d=2^n ∨ 1+(x+(r+c)*((p+v)*b))*d=2^n ∨
      1+(x+(r+b)*c)*((p+v)*d)=2^n) (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 2^n%m=(1+k*d)%m ∧ k ≤ (v%m+1)*(b%m+1)*(c%m+1)*E := by
  obtain ⟨hx',hr',hp',hxp,hrp⟩ := hb
  have hv : v ≡ v%m [MOD m] := (Nat.mod_mod _ _).symm
  have hb : b ≡ b%m [MOD m] := (Nat.mod_mod _ _).symm
  have hc : c ≡ c%m [MOD m] := (Nat.mod_mod _ _).symm
  have h1 : 1 ≤ E := by omega
  have h0 : 1 ≡ 1 [MOD m] := Nat.ModEq.refl _
  have hpx : p+v ≡ p+v%m [MOD m] := (Nat.ModEq.refl _).add hv
  rcases h with h|h|h
  · refine ⟨x+(r+(p+v%m)*(b%m))*(c%m),by positivity,?_,?_⟩
    · rw [← h]
      exact h0.add (((Nat.ModEq.refl _).add (((Nat.ModEq.refl _).add
        (hpx.mul hb)).mul hc)).mul (Nat.ModEq.refl _))
    calc
      _ = x+r*(c%m)+p*(b%m)*(c%m)+1*(v%m)*(b%m)*(c%m) := by ring
      _ ≤ E+E*(c%m)+E*(b%m)*(c%m)+E*(v%m)*(b%m)*(c%m) := by gcongr
      _ ≤ _ := by ring_nf; omega
  · refine ⟨x+(r+c%m)*((p+v%m)*(b%m)),by positivity,?_,?_⟩
    · rw [← h]
      exact h0.add (((Nat.ModEq.refl _).add (((Nat.ModEq.refl _).add hc).mul
        (hpx.mul hb))).mul (Nat.ModEq.refl _))
    calc
      _ = x+(r*p)*(b%m)+p*(b%m)*(c%m)+r*(v%m)*(b%m)+1*(v%m)*(b%m)*(c%m) := by ring
      _ ≤ E+E*(b%m)+E*(b%m)*(c%m)+E*(v%m)*(b%m)+E*(v%m)*(b%m)*(c%m) := by gcongr
      _ ≤ _ := by ring_nf; omega
  refine ⟨(x+(r+b%m)*(c%m))*(p+v%m),by positivity,?_,?_⟩
  · rw [← h,← mul_assoc]
    exact h0.add ((((Nat.ModEq.refl _).add (((Nat.ModEq.refl _).add hb).mul hc)).mul hpx).mul
      (Nat.ModEq.refl _))
  calc
    _ = x*p+x*(v%m)+r*p*(c%m)+r*(v%m)*(c%m)+p*(b%m)*(c%m)+1*(v%m)*(b%m)*(c%m) := by ring
    _ ≤ E+E*(v%m)+E*(c%m)+E*(v%m)*(c%m)+E*(b%m)*(c%m)+E*(v%m)*(b%m)*(c%m) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- One more large sum would cost at least the fifth unit, so already
at price four the exterior decomposition has to expose a high power of three. -/
theorem fourth_power {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {P c : ℕ} (h : 200*2^n ≤ 201*P) (h' : P < 2^n)
    (hs : 4+c+Nat.sqrt n < 2*n) (hp : Reachable P c ∨ P=1 ∧ c=0) : 3^(K+J+R+G) ∣ P := by
  rcases split_any hp with ⟨r,t,B,e,he,hc,hb⟩|⟨x,y,z,i,j,k,hxy,hd,he,hc,hx,hy,hz,hl⟩
  · have ht := charge_more (a:=4) h he hc hb
      (by omega)
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
      · rw [show Nat.sqrt 187=13 by decide +kernel] at ht
        omega
      rw [show Nat.sqrt 197=14 by decide +kernel] at ht
      omega : K+J+R+G ≤ t)) _) _
  obtain ⟨_,_,hx1,hi⟩ := hx.dec
  have hh := shorten (z:=z) (by omega : 0 < x) hd (inner_small hx hy hxy hd hl).2
  rw [he] at hh
  have hle : y*z ≤ P := by rw [← he,add_mul]; omega
  exact (endpoint_fifth hn (by omega : 150*2^n ≤ 151*(y*z)) (hle.trans_lt h') (by omega)
    (pack (.inl hy) hz)).elim

lemma position {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {w T j l : ℕ} (hw : Reachable w j ∨ w=1 ∧ j=0)
    (hT : Reachable T l ∨ T=1 ∧ l=0) (h : 288*2^n ≤ 289*(w*T)) (h' : w*T < 2^n)
    (hs : 3+(j+l)+Nat.sqrt n < 2*n) :
    (∃ a t B e : ℕ, 2^a*3^t*B=w ∧ 2*a+3*t+e ≤ j ∧ B^256 ≤ 2^(127*e)) ∨
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ w=(1+y)*z ∧ 3^(K+J+R+G) ∣ y*z*T) := by
  rcases split_any hw with h0|⟨x,y,z,i,k,f,hxy,hd,he,hc,hx,hy,hz,hl⟩
  · exact .inl h0
  obtain ⟨_,_,hx1,hi⟩ := hx.dec
  have hh := Nat.mul_le_mul_right T (shorten (z:=z) (by omega : 0 < x) hd
    (inner_small hx hy hxy hd hl).2)
  rw [he,mul_assoc 729,mul_assoc 730] at hh
  have hh' : y*z*T < 2^n := by
    apply lt_of_le_of_lt _ h'
    apply Nat.mul_le_mul_right
    rw [← he,add_mul]
    omega
  have hp := pack (pack (.inl hy) hz) hT
  have hi' : i ≤ 1 := by
    by_contra! hmore
    exact endpoint_fifth hn (by omega) hh' (by omega) hp
  have hx' := unit_offset hx hi'
  rw [show x=1 by omega] at he
  exact .inr ⟨y,z,unit_pos (i:=k) (.inl hy),unit_pos hz,he.symm,fourth_power hn (by omega) hh' (by omega) hp⟩

lemma pair_powers {x y i j : ℕ}
    (hx : ∃ a t B e : ℕ, 2^a*3^t*B=x ∧ 2*a+3*t+e ≤ i ∧ B^256 ≤ 2^(127*e))
    (hy : ∃ a t B e : ℕ, 2^a*3^t*B=y ∧ 2*a+3*t+e ≤ j ∧ B^256 ≤ 2^(127*e)) :
    ∃ a t B e : ℕ, 2^a*3^t*B=x*y ∧ 2*a+3*t+e ≤ i+j ∧ B^256 ≤ 2^(127*e) := by
  obtain ⟨a,t,B,e,hx',hi,hb⟩ := hx
  obtain ⟨b,s,F,g,hy',hj,hf⟩ := hy
  refine ⟨a+b,t+s,B*F,e+g,?_,by omega,?_⟩
  · rw [← hx',← hy',pow_add,pow_add]; ring
  rw [mul_pow,mul_add,pow_add]
  exact Nat.mul_le_mul hb hf

theorem unit_case {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {a b c d i j k l : ℕ}
    (ha : Reachable a i ∨ a=1 ∧ i=0) (hb : Reachable b j ∨ b=1 ∧ j=0)
    (hc : Reachable c k ∨ c=1 ∧ k=0) (hd : Reachable d l ∨ d=1 ∧ l=0)
    (hs : a*b*c*d < 2^n) (hd' : d ∣ 2^n-1) (hd3 : ¬3 ∣ d)
    (hf : 288*2^n ≤ 289*(a*b*c*d)) (hp : 3+(i+j+k+l)+Nat.sqrt n < 2*n)
    (hr : ∀ m : ℕ, ∃ t : ℕ, 0 < t ∧ 2^n%m=(1+t*d)%m ∧
      t ≤ (a%m+1)*(b%m+1)*(c%m+1)*1) : False := by
  have ha' := unit_pos ha
  have hb' := unit_pos hb
  have hc' := unit_pos hc
  have e1 : a*(b*c*d)=a*b*c*d := by ac_rfl
  have e2 : b*(a*c*d)=a*b*c*d := by ac_rfl
  have e3 : c*(a*b*d)=a*b*c*d := by ac_rfl
  have e4 : d*(a*b*c)=a*b*c*d := by ac_rfl
  rcases position hn ha (pack (pack hb hc) hd) (by rwa [e1]) (by rwa [e1]) (by omega) with ha1|ha1
  case inr => exact internal_sum hn hb' hc' hs hd' hd3 ha1 hr
  rcases position hn hb (pack (pack ha hc) hd) (by rwa [e2]) (by rwa [e2]) (by omega) with hb1|hb1
  case inr =>
    exact internal_sum hn (a:=b) (d:=d) ha' hc' (by rwa [mul_comm b a]) hd' hd3 hb1
      (fun m => by rw [mul_comm (b%m+1) (a%m+1)]; exact hr m)
  rcases position hn hc (pack (pack ha hb) hd) (by rwa [e3]) (by rwa [e3]) (by omega) with hc1|hc1
  case inr =>
    exact internal_sum hn (a:=c) (d:=d) ha' hb'
      (by rw [show c*a*b=a*b*c by ac_rfl]; exact hs) hd' hd3 hc1
      (fun m => by rw [show (c%m+1)*(a%m+1)*(b%m+1)=(a%m+1)*(b%m+1)*(c%m+1) by ac_rfl]; exact hr m)
  rcases position hn hd (pack (pack ha hb) hc) (by rwa [e4]) (by rwa [e4]) (by omega) with hd1|hd1
  case inr => exact external_sum hn ha' hb' hc' hs hd' hd3 hd1 hr
  obtain ⟨r,t,B,e,hB,hl,hb2⟩ := pair_powers (pair_powers (pair_powers ha1 hb1) hc1) hd1
  have ht := charge_more (a:=3) (by omega : 200*2^n ≤ 201*(a*b*c*d)) hB hl hb2
    (by omega)
  apply straight hn (E:=1) ha' hb' hc' hs hd' hd3 (.inr ⟨rfl,?_⟩) hr
  rw [← hB]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
    rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    · rw [show Nat.sqrt 187=13 by decide +kernel] at ht
      omega
    rw [show Nat.sqrt 197=14 by decide +kernel] at ht
    omega : K+J+10 ≤ t)) _) _

/-- All three placements of the sum, including an additional efficient
sum in any of the four pieces of the leading product. -/
theorem both_endpoints {n K J R G : ℕ}
    (hn : (n=187 ∧ K=61 ∧ J=29 ∧ R=14 ∧ G=2) ∨ (n=197 ∧ K=66 ∧ J=30 ∧ R=15 ∧ G=1))
    {x r p v b c d : ℕ}
    (hx : 0 < x) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hd3 : ¬3 ∣ d) (hd' : d ∣ 2^n-1)
    (h : 1+(x+(r+(p+v)*b)*c)*d=2^n ∨ 1+(x+(r+c)*((p+v)*b))*d=2^n ∨
      1+(x+(r+b)*c)*((p+v)*d)=2^n)
    (hf : 288*2^n ≤ 289*(v*b*c*d)) (hu : v*b*c*d < 2^n)
    (hs : complexity x+complexity r+complexity p+
      (complexity v+(if b=1 then 0 else complexity b)+
        (if c=1 then 0 else complexity c)+(if d=1 then 0 else complexity d))+Nat.sqrt n < 2*n) :
    False := by
  obtain ⟨_,_,_,ix⟩ := (Reachable.complexity hx).dec
  obtain ⟨_,_,_,ir⟩ := (Reachable.complexity hr).dec
  obtain ⟨_,_,_,ip⟩ := (Reachable.complexity hp).dec
  have hv' : Reachable v (complexity v) ∨ v=1 ∧ complexity v=0 := .inl (Reachable.complexity hv)
  have hh := pack (pack (pack hv' (empty_reach hb)) (empty_reach hc)) (empty_reach hd)
  have ht : complexity x+complexity r+complexity p ≤ 4 := by
    by_contra! hl
    exact endpoint_fifth hn (by omega) hu (by omega) hh
  by_cases hi : complexity x+complexity r+complexity p ≤ 3
  · have hl := three_prices (E:=1) hx hr hp (by decide) (by omega)
    exact unit_case hn hv' (empty_reach hb) (empty_reach hc) (empty_reach hd) hu hd' hd3 hf
      (by omega) (representation hx hp hl h)
  have hl := three_prices (E:=2) hx hr hp (by decide) (by omega)
  have hg := fourth_power hn (by omega) hu (by omega) hh
  exact straight hn hv hb hc hu hd' hd3 (.inl ⟨rfl,hg⟩) (representation hx hp hl h)

lemma end_range {n P a c : ℕ} (hn : 189 ≤ n) (ho : n%2=1)
    (hl : 288*2^n ≤ 289*P) (hu : P < 2^n)
    (hs : a+c+Nat.sqrt n < 2*n) (hr : Reachable P c ∨ P=1 ∧ c=0) :
    (n ≤ 199 → a ≤ 5) ∧ (n=189 ∨ n=199 → a ≤ 4) := by
  have h5 (hm : n ≤ 199) (hc : (if n=189 ∨ n=199 then 5 else 6) ≤ a) : False := by
    have hf : 5 ≤ a := by split at hc <;> omega
    apply fifth_gap (by omega) hm (by omega) hu (by omega) hr
    have h' := Nat.pow_le_pow_left (by omega : 150*2^n ≤ 151*P) 3
    rw [mul_pow,mul_pow] at h'
    let k := if n=189 ∨ n=199 then 5 else 6
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 3)
      (by unfold k; omega : c ≤ 2*n-Nat.sqrt n-k-1)
    have tab : ∀ i : Fin 6,
        let m := 189+2*i.val
        let u := if m=189 ∨ m=199 then 5 else 6
        100*151^3*3^(2*m-Nat.sqrt m-u-1) < 476*150^3*(2^m)^3 := by decide +kernel
    have ht := tab ⟨(n-189)/2,by omega⟩
    dsimp only at ht
    rw [show 189+2*((n-189)/2)=n by omega] at ht
    unfold k at h3
    omega
  constructor
  · intro hm
    by_contra! h
    exact h5 hm (by split <;> omega)
  intro h
  by_contra! h'
  exact h5 (by omega) (by rw [if_pos h]; omega)

lemma short_price {W x r : ℕ} (hx : 0 < x) (hr : 0 < r)
    (hs : W^3 ≤ 8*3^(complexity x+complexity r)) :
    max 2 (Nat.clog 3 ((W^3+7)/8)) ≤ complexity x+complexity r := by
  obtain ⟨_,_,_,hi⟩ := (Reachable.complexity hx).dec
  obtain ⟨_,_,_,hj⟩ := (Reachable.complexity hr).dec
  exact max_le (by omega) (Nat.clog_le_of_le_pow (by omega))

/-- The denominator after cancelling the common factor divides the
original offset. Paying it directly or paying for a multiple gives the
following lower bound, without assuming monotonicity of complexity. -/
lemma multiple_price {j r : ℕ} (hj : 0 < j) (hr : 0 < r) (hd : j ∣ r) :
    1 ≤ min (complexity j) (Nat.clog 3 ((2*j)^3)) ∧
    min (complexity j) (Nat.clog 3 ((2*j)^3)) ≤ complexity r := by
  obtain ⟨_,_,_,hi⟩ := (Reachable.complexity hj).dec
  have hc : 1 ≤ Nat.clog 3 ((2*j)^3) := by
    have hh := Nat.le_pow_clog (by decide : 1 < 3) ((2*j)^3)
    by_contra! hl
    rw [show Nat.clog 3 ((2*j)^3)=0 by omega] at hh
    have := Nat.pow_le_pow_left (by omega : 2 ≤ 2*j) 3
    omega
  refine ⟨by omega,?_⟩
  obtain ⟨m,hm⟩ := hd
  by_cases hm1 : m=1
  · rw [hm,hm1,mul_one]
    exact min_le_left _ _
  have hm2 : 2 ≤ m := by
    by_contra! hm'
    rw [hm,show m=0 by omega,mul_zero] at hr
    omega
  have h2 : 2*j ≤ r := by rw [hm,mul_comm 2]; exact Nat.mul_le_mul_left _ hm2
  exact (min_le_right _ _).trans
    (Nat.clog_le_of_le_pow ((Nat.pow_le_pow_left h2 3).trans (cube_bound (Reachable.complexity hr))))

lemma gcd_digit {W S x r L : ℕ} (hx : 0 < x) (hr : 0 < r) (hl : 0 < L)
    (hL : L ∣ S) (he : W=x+r*L) (hlarge : 8*3^(complexity x+complexity r) < W^3) :
    let G := Nat.gcd S (W-x)
    let j := (W-x)/G
    x < G ∧ 2*x < W ∧ W%G=x ∧ 0 < j ∧ j ∣ r ∧ j*G+x=W ∧ (S/G).Coprime j ∧
      1 ≤ min (complexity j) (Nat.clog 3 ((2*j)^3)) ∧
      min (complexity j) (Nat.clog 3 ((2*j)^3)) ≤ complexity r := by
  have hxL : x < L := by
    by_contra! h
    have hu : W ≤ 2*(x*r) := by
      have ht := Nat.mul_le_mul_left r h
      rw [mul_comm r x] at ht
      have := Nat.le_mul_of_pos_right x hr
      omega
    apply (not_le.mpr hlarge)
    apply (Nat.pow_le_pow_left hu 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (cube_bound ((Reachable.complexity hx).mul (Reachable.complexity hr)))
  let G := Nat.gcd S (W-x)
  let j := (W-x)/G
  have hval : W-x=r*L := by omega
  have hd : L ∣ G := Nat.dvd_gcd hL (by rw [hval]; exact dvd_mul_left _ _)
  have hpos : 0 < W-x := by rw [hval]; exact Nat.mul_pos hr hl
  have hG : 0 < G := Nat.gcd_pos_of_pos_right S hpos
  have hxl : x < G := hxL.trans_le (Nat.le_of_dvd hG hd)
  have hjG : j*G = W-x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hj : 0 < j := Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hG
  have hdiv : j ∣ r := by
    obtain ⟨m,hm⟩ := hd
    refine ⟨m,Nat.eq_of_mul_eq_mul_right hl ?_⟩
    rw [← hval,← hjG,mul_assoc,mul_comm m L,← hm]
  refine ⟨hxl,by have := Nat.le_mul_of_pos_left L hr; omega,?_,hj,hdiv,by
    change j*G+x=W; omega,Nat.coprime_div_gcd_div_gcd hG,multiple_price hj hr hdiv⟩
  change W%G=x
  conv => lhs; lhs; rw [show W=x+G*j by rw [mul_comm G]; omega]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hxl]

/-- Keep the payment of a residual factor instead of applying
the cubic bound indiscriminately to the full product. -/
lemma residual_budget {A B n c e i : ℕ} (ha : A^3 ≤ 3^c)
    (hb : B^256 ≤ 2^(127*e)) (hl : 288*2^n ≤ 289*(A*B))
    (hs : i+(c+e)+Nat.sqrt n < 2*n) :
    2029*(i+Nat.sqrt n+1)+124*e ≤ 218*n+20 := by
  have hscale := power_ratio hl (by decide)
    (by decide +kernel : (289:ℕ)^3840 ≤ 2^20*288^3840)
  have hx : A^3840 ≤ 2^(2029*c) := by
    calc
      _ = (A^3)^1280 := by rw [← pow_mul]
      _ ≤ (3^c)^1280 := Nat.pow_le_pow_left ha _
      _ = (3^1280)^c := by rw [← pow_mul,← pow_mul,mul_comm c]
      _ ≤ (2^2029)^c := Nat.pow_le_pow_left (by decide +kernel) _
      _ = _ := (pow_mul _ _ _).symm
  have hy : B^3840 ≤ 2^(1905*e) := by
    have hp := Nat.pow_le_pow_left hb 15
    rw [← pow_mul,← pow_mul,show 127*e*15=1905*e by omega] at hp
    exact hp
  have hp := Nat.mul_le_mul hx hy
  rw [← mul_pow,← pow_add] at hp
  have h2 := hscale.trans (Nat.mul_le_mul_left _ hp)
  rw [← pow_mul,← pow_add] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

lemma residual_window {A d n i c : ℕ} (hi : 3 ≤ i)
    (hd : 730 ≤ d) (hA : A^3 ≤ 3^c) (hd' : d^256 ≤ 2^(127*complexity d))
    (hl : 288*2^n ≤ 289*(A*d)) (hs : i+(c+complexity d)+Nat.sqrt n < 2*n) :
    20 ≤ complexity d ∧ 2029*(i+Nat.sqrt n+1)+124*complexity d ≤ 218*n+20 ∧
    (n ≤ 195 → 187 ≤ n → d < 2^33) := by
  have h := residual_budget hA hd' hl hs
  refine ⟨?_,h,?_⟩
  · by_contra! hlt
    have h1 := (Nat.pow_le_pow_left hd 256).trans hd'
    have h2 := h1.trans (Nat.pow_le_pow_right (by decide) (by omega : 127*complexity d ≤ 127*19))
    exact (not_le.mpr (by decide +kernel)) h2
  · intro hn hn'
    have hroot := Nat.sqrt_le_sqrt hn'
    rw [show Nat.sqrt 187=13 by decide +kernel] at hroot
    apply (Nat.pow_lt_pow_iff_left (by decide : 256 ≠ 0)).mp
    apply hd'.trans_lt
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

lemma bounded_charge {n d p v K U x r : ℕ}
    (hn : 189 ≤ n) (ho : n%2=1)
    (hd : 0 < d) (hp : 0 < p) (hv : 0 < v) (hk : 0 < K) (hx : 0 < x) (hr : 0 < r)
    (hg : 288*2^n ≤ 289*(v*K*d)) (hu : v*K*d < 2^n)
    (hb : 485*(complexity x+complexity r+complexity p+Nat.sqrt n+1) ≤ 52*n+7)
    (hc : ((U=d ∧ 730 ≤ d ∧ d^256 ≤ 2^(127*complexity d)) ∨
      (U=(p+v)*d ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))))
    (hs : complexity x+complexity r+complexity p+complexity v+(if K=1 then 0 else complexity K)+
      (if d=1 then 0 else complexity d)+Nat.sqrt n < 2*n) :
    ∀ h : ℕ, h ≤ complexity x+complexity r →
    485*(h+complexity p+Nat.sqrt n+1) ≤ 52*n+7 ∧
    (n ≤ 199 → h+complexity p ≤ 5) ∧ (n=189 ∨ n=199 → h+complexity p ≤ 4) ∧
    ((U=d ∧ d^256 ≤ 2^(127*complexity d) ∧ 20 ≤ complexity d ∧
       2029*(h+complexity p+Nat.sqrt n+1)+124*complexity d ≤ 218*n+20 ∧ (n ≤ 195 → d < 2^33)) ∨
      (U=(p+v)*d ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))) := by
  have hvK := pack (Or.inl (Reachable.complexity hv)) (empty_reach hk)
  have hh := pack hvK (empty_reach hd)
  obtain ⟨h5,h4⟩ := end_range (a:=complexity x+complexity r+complexity p) hn ho hg hu
    (by omega) hh
  intro h hh'
  refine ⟨by omega,fun hl => by have := h5 hl; omega,fun hl => by have := h4 hl; omega,?_⟩
  rcases hc with ⟨he,h730,hpow⟩|hc
  · obtain ⟨_,_,_,hi⟩ := (Reachable.complexity hx).dec
    obtain ⟨_,_,_,hj⟩ := (Reachable.complexity hr).dec
    obtain ⟨_,_,_,hl⟩ := (Reachable.complexity hp).dec
    rw [if_neg (by omega : d ≠ 1)] at hs
    obtain ⟨h20,hs',hd'⟩ := residual_window (i:=complexity x+complexity r+complexity p)
      (by omega) h730 (unit_cube hvK) hpow hg (by omega)
    exact .inl ⟨he,hpow,h20,by omega,fun hl => hd' hl (by omega)⟩
  exact .inr hc

/-- Collect the two smaller summands into W. The intermediate factor L
is only used to produce a divisor of both S and W-x. -/
theorem quotient_blocks (hA : H1) (hB : H2) {n d p v K U x r L : ℕ}
    (hn : 189 ≤ n) (h197 : n ≠ 197) (ho : n%2=1)
    (hd : 0 < d) (hp : 0 < p) (hv : 0 < v) (hk : 0 < K)
    (hx : 0 < x) (hr : 0 < r) (hl : 0 < L)
    (hu : 730 ≤ U) (hdv : U ∣ 2^n-1)
    (hsum : 730 ≤ p+v) (hsmall : p^14 < v) (h14 : 14*complexity p < complexity v)
    (hfac : ∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v)
    (hh : 2^(127*(complexity p+complexity v)) < (p+v)^256)
    (hg : 288*2^n ≤ 289*(v*K*d)) (hlt : v*K*d < 2^n)
    (hb : 485*(complexity x+complexity r+complexity p+Nat.sqrt n+1) ≤ 52*n+7)
    (hc : ((U=d ∧ 730 ≤ d ∧ d^256 ≤ 2^(127*complexity d)) ∨
      (U=(p+v)*d ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))))
    (hL : L ∣ (p+v)*K*d/U)
    (he : (2^n-1)/U-((p+v)*K*d/U)=x+r*L)
    (hs : complexity x+complexity r+complexity p+complexity v+(if K=1 then 0 else complexity K)+
      (if d=1 then 0 else complexity d)+Nat.sqrt n < 2*n) : False := by
  have close {a : ℕ} (ha : a ≤ complexity x+complexity r)
      (he' : 2*n ≤ a+complexity p+complexity v+(if K=1 then 0 else complexity K)+
        (if d=1 then 0 else complexity d)+Nat.sqrt n) : False := by omega
  have hpay := bounded_charge hn ho hd hp hv hk hx hr hg hlt hb hc hs
  let S := (p+v)*K*d/U
  let W := (2^n-1)/U-S
  change W=x+r*L at he
  by_cases hshort : W^3 ≤ 8*3^(complexity x+complexity r)
  · have h2 : 2 ≤ W := by have := Nat.mul_pos hr hl; omega
    have hf := short_price hx hr hshort
    obtain ⟨h1,h5,h4,hd'⟩ := hpay _ hf
    have hf' := hA n d p v K U hn h197 ho hd hp hv hk hu hdv hsum hsmall h14 hfac hh h2
      hg h1 h5 h4 hd'
    exact close hf hf'
  have hm := lt_of_not_ge hshort
  let G := Nat.gcd S (W-x)
  let j := (W-x)/G
  have hr' := gcd_digit hx hr hl hL he hm
  obtain ⟨hxg,h2,hmod,hj,_,he',hgcd,_,hprice⟩ := hr'
  let h := complexity x+min (complexity j) (Nat.clog 3 ((2*j)^3))
  have hh' : h ≤ complexity x+complexity r := Nat.add_le_add_left hprice _
  have hs' : 8*3^h < W^3 :=
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hh')).trans_lt hm
  obtain ⟨h1,h5,h4,hd'⟩ := hpay _ hh'
  have hf := hB n d p v K U x hn h197 ho hd hp hv hk hu hdv hsum hsmall h14 hfac hh
    hx hxg h2 hmod hj he' hgcd hs' hg h1 h5 h4 hd'
  exact close hh' hf

/-- In the two inner locations take U=d and the scale equal to c or
(p+v)*b. For the last location move the factor p+v into the divisor. -/
theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro hA hB n x r p v b c d hn ho hx hr hp hv hb hc hd hd3 h730 hsmall h14 hfac hh h _ hf hbnd
  by_contra! hs
  have he : 1+(x+(r+(p+v)*b)*c)*d=2^n ∨ 1+(x+(r+c)*((p+v)*b))*d=2^n ∨
      1+(x+(r+b)*c)*((p+v)*d)=2^n := by
    rcases h with ⟨h|h,_⟩|⟨h,_⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr h)
  have hd' : d ∣ 2^n-1 := by
    rcases he with he|he|he <;> rw [← he,Nat.add_sub_cancel_left]
    · exact dvd_mul_left _ _
    · exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hu : v*b*c*d < 2^n := by
    rcases he with he|he|he <;> rw [← he] <;> ring_nf <;> omega
  by_cases h187 : n=187
  · exact both_endpoints (K:=61) (J:=29) (R:=14) (G:=2)
      (.inl ⟨h187,rfl,rfl,rfl,rfl⟩) hx hr hp hv hb hc hd hd3 hd' he hf hu hs
  by_cases h197 : n=197
  · exact both_endpoints (K:=66) (J:=30) (R:=15) (G:=1)
      (.inr ⟨h197,rfl,rfl,rfl,rfl⟩) hx hr hp hv hb hc hd hd3 hd' he hf hu hs
  have hn' : 189 ≤ n := by omega
  have hk := Nat.mul_pos hb hc
  have hmin := empty_min (pack (empty_reach hb) (empty_reach hc))
  have hcst : complexity x+complexity r+complexity p+complexity v+
      (if b*c=1 then 0 else complexity (b*c))+(if d=1 then 0 else complexity d)+Nat.sqrt n <
      2*n := by omega
  rw [mul_assoc v b c] at hf hu
  rcases h with ⟨h,hsize,hpow⟩|⟨h,h3,h8⟩
  · have hval : (p+v)*(b*c)*d/d=(p+v)*b*c := by rw [Nat.mul_div_cancel _ hd,← mul_assoc]
    rcases h with h|h
    · apply quotient_blocks hA hB hn' h197 ho hd hp hv hk hx hr hc hsize hd' h730 hsmall h14
        hfac hh hf hu hbnd (.inl ⟨rfl,hsize,hpow⟩) _ _ hcst
      · rw [hval]
        exact dvd_mul_left _ _
      rw [hval,← h,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hd,add_mul]
      omega
    have hpos := Nat.mul_pos (by omega : 0 < p+v) hb
    apply quotient_blocks hA hB hn' h197 ho hd hp hv hk hx hr hpos hsize hd' h730 hsmall h14
      hfac hh hf hu hbnd (.inl ⟨rfl,hsize,hpow⟩) _ _ hcst
    · rw [hval]
      exact dvd_mul_right _ _
    rw [hval,← h,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hd,add_mul r c,mul_comm c]
    omega
  have hsize := h730.trans (Nat.le_mul_of_pos_right _ hd)
  have hpos : 0 < (p+v)*d := by omega
  have hvd : (p+v)*d ∣ 2^n-1 := by rw [← h,Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
  have hval : (p+v)*(b*c)*d/((p+v)*d)=b*c := by
    rw [mul_right_comm (p+v) (b*c) d,Nat.mul_div_cancel_left _ hpos]
  apply quotient_blocks hA hB hn' h197 ho hd hp hv hk hx hr hc hsize hvd h730 hsmall h14
    hfac hh hf hu hbnd (.inr ⟨rfl,h3,h8⟩) _ _ hcst
  · rw [hval]
    exact dvd_mul_left _ _
  rw [hval,← h,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hpos,add_mul r b]
  omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1_H2_R1
