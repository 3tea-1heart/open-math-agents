import OMAStatements.S_sync_merge_given_state_linear
import Mathlib

/-!
反例用两个字母。clock 让两条链前进，第一条链在末端停住，
第二条链的最后 4c 个位置构成一个环。gate 把状态送回起始区域。
长串 clock 之后，gate 把第一条链的末端送到第二条链的起点，
把环上的点（除出口外）压到离起点至少 c 的一段。

与 Nazeeh Abdul-Hadi 的《Superlinear state avoidance in binary synchronizing
automata》一样，这里用两个字母控制一次操作的代价。合并问题需要
对任意两条有关的轨迹保持分离，下面用环距的下界实现这一点。
-/

namespace MergeCounterexample

inductive Point where
  | hub
  | lane (i : ℕ)
  | pos (i : ℕ)

open Point

def Valid (c : ℕ) : Point → Prop
  | hub => True
  | lane i => i ≤ 5*c
  | pos i => i < 9*c

def tick (c : ℕ) : Point → Point
  | hub => hub
  | lane i => lane (min (i+1) (5*c))
  | pos i => pos (if i+1 = 9*c then 5*c else i+1)

def project (c i : ℕ) : ℕ :=
  if i < 4*c then i else if i < 5*c then i-4*c else c+(i-5*c)/3

def gate (c : ℕ) : Point → Point
  | hub => lane 0
  | lane i => if i = 5*c then pos 0 else hub
  | pos i => if i+1 = 9*c then hub else pos (project c i)

def step (c : ℕ) (p : Point) (a : Fin 2) : Point :=
  if a = 0 then tick c p else gate c p

def walk (c : ℕ) (p : Point) (w : List (Fin 2)) : Point := w.foldl (step c) p

variable {c d e t k x y : ℕ} {p q : Point}

theorem walk_append (c : ℕ) (p : Point) (u v : List (Fin 2)) :
    walk c p (u ++ v) = walk c (walk c p u) v := List.foldl_append

-- 自上次 gate 起已经读了 t 个 clock，计数在 5c 处饱和。
def Window (c t : ℕ) : Point → Prop
  | hub => True
  | lane i => i = t
  | pos i => t ≤ i ∧ i < t+4*c

def Gap (c d x y : ℕ) : Prop :=
  (x+d ≤ y ∨ y+d ≤ x) ∧ x+d ≤ y+4*c ∧ y+d ≤ x+4*c

def Apart (c d : ℕ) : Point → Point → Prop
  | hub, hub => False
  | lane _, lane _ => False
  | pos i, pos j => Gap c d i j
  | _, _ => True

theorem apart_ne (hd : 0 < d) (h : Apart c d p q) : p ≠ q := by
  rintro rfl
  cases p <;> simp [Apart, Gap] at h
  omega

theorem tick_valid (h : Valid c p) : Valid c (tick c p) := by
  cases p <;> simp only [Valid, tick] at * <;> first | trivial | (split_ifs <;> omega) | omega

theorem tick_window (ht : t ≤ 5*c) (h : Window c t p) :
    Window c (min (t+1) (5*c)) (tick c p) := by
  cases p <;> simp only [Window, tick] at * <;> first | trivial | (split_ifs <;> omega) | omega

theorem tick_apart (ht : t ≤ 5*c) (hp : Window c t p) (hq : Window c t q)
    (h : Apart c d p q) : Apart c d (tick c p) (tick c q) := by
  cases p <;> cases q <;> simp only [Window, tick, Apart] at *
  unfold Gap at *
  split_ifs <;> omega

theorem project_bound (hx : x < 9*c) : project c x < 4*c := by
  unfold project
  split_ifs <;> omega

theorem gate_window (hc : 0 < c) (h : Valid c p) : Window c 0 (gate c p) := by
  cases p with
  | hub => exact rfl
  | lane i =>
    simp only [gate]
    split <;> simp [Window]
    omega
  | pos i =>
    have hi : i < 9*c := h
    simp only [gate]
    split
    · trivial
    · exact ⟨Nat.zero_le _, by simpa using project_bound hi⟩

theorem window_valid (ht : t ≤ 5*c) (h : Window c t p) : Valid c p := by
  cases p <;> simp only [Window, Valid] at * <;> first | trivial | omega

theorem step_valid (hc : 0 < c) (h : Valid c p) (a : Fin 2) : Valid c (step c p a) := by
  unfold step
  split
  · exact tick_valid h
  · exact window_valid (Nat.zero_le _) (gate_window hc h)

-- 短串只会引起循环平移。长串后环距仍至少为原环距的三分之一（向下取整）。
theorem project_gap (hx : x < 9*c) (hy : y < 9*c) (h : Gap c d x y)
    (cost : (x < 5*c ∧ y < 5*c ∧ e ≤ d) ∨ 3*e ≤ d) :
    Gap c e (project c x) (project c y) := by
  unfold Gap at *
  unfold project
  split_ifs <;> omega

theorem lane_pos (ht : t ≤ 5*c) (hx : t ≤ x ∧ x < t+4*c) (he : e ≤ c) :
    Apart c e (gate c (lane t)) (gate c (pos x)) := by
  simp only [gate]
  split_ifs <;> simp only [Apart, Gap, project] <;> first | trivial | omega | (split_ifs <;> omega)

theorem apart_comm (h : Apart c d p q) : Apart c d q p := by
  cases p <;> cases q <;> simp only [Apart] at *
  unfold Gap at *
  omega

theorem gate_apart (ht : t ≤ 5*c) (hp : Window c t p) (hq : Window c t q)
    (h : Apart c d p q) (hd : 0 < d) (he : e ≤ c)
    (cost : (t < c ∧ e ≤ d) ∨ 3*e ≤ d) :
    Apart c e (gate c p) (gate c q) := by
  cases p <;> cases q <;> simp only [Window, Apart] at hp hq h
  case lane.pos i j =>
    subst i
    exact lane_pos ht hq he
  case pos.lane i j =>
    subst j
    exact apart_comm (lane_pos ht hp he)
  case pos.pos i j =>
    have hij : i ≠ j := by unfold Gap at h; omega
    simp only [gate]
    split_ifs
    · omega
    · trivial
    · trivial
    · exact project_gap (by omega) (by omega) h (by omega)
  all_goals simp only [gate]; split <;> trivial

-- 剩余字长连同当前计数小于 (k+1)c 时，至多还能承受 k 次有代价的投影。
theorem protected_walk (hc : 0 < c) (w : List (Fin 2))
    (ht : t ≤ 5*c) (hp : Window c t p) (hq : Window c t q)
    (hk : 3^k ≤ c) (h : Apart c (3^k) p q) (len : w.length + t < (k+1)*c) :
    walk c p w ≠ walk c q w := by
  induction w generalizing p q t k with
  | nil => exact apart_ne (by positivity) h
  | cons a w ih =>
    rw [List.length_cons] at len
    change walk c (step c p a) w ≠ walk c (step c q a) w
    unfold step
    split
    · exact ih (min_le_right _ _) (tick_window ht hp) (tick_window ht hq) hk
        (tick_apart ht hp hq h) (by omega)
    · have up := gate_window hc (window_valid ht hp)
      have uq := gate_window hc (window_valid ht hq)
      by_cases short : t < c
      · exact ih (Nat.zero_le _) up uq hk
          (gate_apart ht hp hq h (by positivity) hk (.inl ⟨short, le_rfl⟩)) (by omega)
      · cases k with
        | zero => simp at len; omega
        | succ j =>
          rw [pow_succ] at hk h
          have hj : 3^j ≤ c := by omega
          rw [Nat.succ_mul] at len
          exact ih (Nat.zero_le _) up uq hj
            (gate_apart ht hp hq h (by positivity) hj (.inr (by omega))) (by omega)

theorem hub_separated (hc : 0 < c) (hk : 3^k ≤ c) (w : List (Fin 2))
    (hp : Valid c p) (hne : p ≠ hub) (len : w.length < (k+1)*c) :
    walk c hub w ≠ walk c p w := by
  induction w generalizing p with
  | nil => exact Ne.symm hne
  | cons a w ih =>
    rw [List.length_cons] at len
    change walk c (step c hub a) w ≠ walk c (step c p a) w
    unfold step
    split
    · exact ih (tick_valid hp) (by cases p <;> simp_all [tick]) (by omega)
    · apply protected_walk hc w (Nat.zero_le _) (gate_window hc (p := hub) trivial)
        (gate_window hc hp) hk _ (by omega)
      cases p with
      | hub => contradiction
      | lane i => simp only [gate]; split <;> trivial
      | pos i => simp only [gate]; split <;> trivial

-- 同步字和强连通性。
def clocks (n : ℕ) : List (Fin 2) := List.replicate n 0

theorem walk_gate (c : ℕ) (p : Point) : walk c p [1] = gate c p := by
  simp [walk, step]

theorem walk_clocks (c n : ℕ) (p : Point) :
    walk c p (clocks (n+1)) = walk c (tick c p) (clocks n) := by
  simp [clocks, List.replicate_succ, walk, step]

theorem walk_hub (c n : ℕ) : walk c hub (clocks n) = hub := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk_clocks, tick]; exact ih

theorem walk_lane {n : ℕ} (h : x+n ≤ 5*c) :
    walk c (lane x) (clocks n) = lane (x+n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk_clocks, tick, min_eq_left (by omega), ih (by omega)]
    congr 1
    omega

theorem walk_pos {n : ℕ} (h : x+n < 9*c) :
    walk c (pos x) (clocks n) = pos (x+n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk_clocks, tick, if_neg (by omega), ih (by omega)]
    congr 1
    omega

def block (c : ℕ) := clocks (5*c) ++ [1]

theorem block_hub (c : ℕ) : walk c hub (block c) = lane 0 := by
  rw [block, walk_append, walk_hub, walk_gate, gate]

theorem block_lane (c : ℕ) : walk c (lane 0) (block c) = pos 0 := by
  rw [block, walk_append, walk_lane (by omega), walk_gate]
  simp [gate]

theorem block_pos (hx : x < 4*c) :
    walk c (pos x) (block c) =
      if x+1 = 4*c then hub else pos (c + x/3) := by
  rw [block, walk_append, walk_pos (by omega), walk_gate, gate]
  unfold project
  split_ifs <;> first | rfl | omega | (congr 1; omega)

-- 对 c = 2r+1，x ↦ c + ⌊x/3⌋ 的唯一固定点是 3r+1。
-- 为出口、hub 和 lane 依次分配更大的权重，保证它们也进入收敛区。
def weight (c : ℕ) : Point → ℕ
  | hub => 4*c+2
  | lane _ => 4*c+1
  | pos i => if i+1 = 4*c then 4*c+3 else (i - 3*c/2) + (3*c/2 - i)

theorem weight_bound (hp : Window c 0 p) : weight c p ≤ 4*c+3 := by
  cases p <;> simp only [Window, weight] at * <;> try omega
  split <;> omega

theorem weight_zero (hp : Window c 0 p) (hz : weight c p ≤ 0) :
    p = pos (3*c/2) := by
  cases p <;> simp only [Window, weight] at *
  · omega
  · omega
  · congr 1
    split at hz <;> omega

theorem block_decreases {r m : ℕ} (hc : c = 2*r+1)
    (hp : Window c 0 p) (hw : weight c p ≤ m+1) :
    Window c 0 (walk c p (block c)) ∧ weight c (walk c p (block c)) ≤ m := by
  cases p with
  | hub =>
    rw [block_hub]
    refine ⟨rfl, ?_⟩
    simp only [weight] at hw ⊢
    omega
  | lane i =>
    have hi : i = 0 := hp
    rw [hi, block_lane]
    simp only [Window, weight] at *
    split <;> omega
  | pos i =>
    have hi : i < 4*c := by simpa [Window] using hp
    rw [block_pos hi]
    split <;> simp [Window, weight] at hw ⊢ <;> split_ifs at * <;> omega

def blocks (c : ℕ) : ℕ → List (Fin 2)
  | 0 => []
  | m+1 => block c ++ blocks c m

theorem walk_blocks {r : ℕ} (hc : c = 2*r+1) (m : ℕ)
    (hp : Window c 0 p) (hw : weight c p ≤ m) :
    walk c p (blocks c m) = pos (3*c/2) := by
  induction m generalizing p with
  | zero => exact weight_zero hp hw
  | succ m ih =>
    rw [blocks, walk_append]
    obtain ⟨h, h'⟩ := block_decreases hc hp hw
    exact ih h h'

def reset (c : ℕ) : List (Fin 2) := [1] ++ blocks c (4*c+3)

theorem walk_reset {r : ℕ} (hc : c = 2*r+1) (hp : Valid c p) :
    walk c p (reset c) = pos (3*c/2) := by
  rw [reset, walk_append, walk_gate]
  have h := gate_window (by omega) hp
  exact walk_blocks hc _ h (weight_bound h)

theorem to_hub {r : ℕ} (hc : c = 2*r+1) (hp : Valid c p) :
    ∃ u, walk c p u = hub := by
  refine ⟨reset c ++ (clocks (9*c-1-3*c/2) ++ [1]), ?_⟩
  rw [walk_append, walk_reset hc hp, walk_append, walk_pos (by omega), walk_gate,
    gate, if_pos (by omega)]

theorem from_hub (hp : Valid c p) : ∃ v, walk c hub v = p := by
  cases p with
  | hub => exact ⟨[], rfl⟩
  | lane i =>
    have hi : i ≤ 5*c := hp
    refine ⟨[1] ++ clocks i, ?_⟩
    rw [walk_append, walk_gate, gate, walk_lane (by omega), zero_add]
  | pos i =>
    have hi : i < 9*c := hp
    refine ⟨([1] ++ block c) ++ clocks i, ?_⟩
    rw [walk_append, walk_append, walk_gate, gate, block_lane, walk_pos (by omega), zero_add]

-- 依次编号 hub、lane 0 到 lane (5c)、pos 0 到 pos (9c-1)。
open OMA.S_sync_merge_given_state_linear

abbrev Index (c : ℕ) := Fin (14*c+2)

def decode (i : Index c) : Point :=
  if i.val = 0 then hub
  else if i.val ≤ 5*c+1 then lane (i.val-1)
  else pos (i.val-(5*c+2))

theorem decode_valid (i : Index c) : Valid c (decode i) := by
  have hi := i.isLt
  unfold decode
  split_ifs <;> simp only [Valid] <;> first | trivial | omega

def number (c : ℕ) : Point → ℕ
  | hub => 0
  | lane i => i+1
  | pos i => 5*c+2+i

def encode (p : Point) (hp : Valid c p) : Index c :=
  ⟨number c p, by cases p <;> simp only [number, Valid] at * <;> omega⟩

theorem decode_encode (p : Point) (hp : Valid c p) : decode (encode p hp) = p := by
  cases p with
  | hub => simp [decode, encode, number]
  | lane i =>
    have hi : i ≤ 5*c := hp
    simp only [decode, encode, number, if_neg (show i+1 ≠ 0 by omega),
      if_pos (show i+1 ≤ 5*c+1 by omega), Nat.add_sub_cancel]
  | pos i =>
    have hi : 5*c+2+i > 5*c+1 := by omega
    simp only [decode, encode, number, if_neg (show 5*c+2+i ≠ 0 by omega),
      if_neg (not_le.mpr hi), Nat.add_sub_cancel_left]

theorem number_decode (i : Index c) : number c (decode i) = i.val := by
  unfold decode
  split_ifs <;> simp only [number] <;> omega

theorem decode_injective : Function.Injective (decode (c := c)) := by
  intro i j h
  apply Fin.ext
  rw [← number_decode i, ← number_decode j, h]

def transition (hc : 0 < c) (i : Index c) (a : Fin 2) : Index c :=
  encode _ (step_valid hc (decode_valid i) a)

theorem decode_run (hc : 0 < c) (i : Index c) (w : List (Fin 2)) :
    decode (run (transition hc) i w) = walk c (decode i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    change decode (run (transition hc) (transition hc i a) w) =
      walk c (step c (decode i) a) w
    rw [ih, transition, decode_encode]

theorem connected {r : ℕ} (hc : 0 < c) (ho : c = 2*r+1) :
    IsStronglyConnected (transition hc) := by
  intro i j
  obtain ⟨u, hu⟩ := to_hub ho (decode_valid i)
  obtain ⟨v, hv⟩ := from_hub (decode_valid j)
  refine ⟨u ++ v, decode_injective ?_⟩
  rw [decode_run, walk_append, hu, hv]

theorem synchronizing {r : ℕ} (hc : 0 < c) (ho : c = 2*r+1) :
    IsSynchronizing (transition hc) := by
  refine ⟨reset c, ?_⟩
  intro i j
  apply decode_injective
  rw [decode_run, decode_run, walk_reset ho (decode_valid i), walk_reset ho (decode_valid j)]

end MergeCounterexample

open MergeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_sync_merge_given_state_linear.main) := by
  rintro ⟨C, hC⟩
  let k := 16*C
  let c := 2*3^k+1
  have hc : 0 < c := by unfold c; omega
  have ho : c = 2*3^k+1 := rfl
  let i : Index c := encode Point.hub (by trivial)
  have hi : decode i = Point.hub := decode_encode _ _
  obtain ⟨j, hji, w, hw, heq⟩ := hC (14*c+2) 2 (transition hc) (by omega)
    (connected hc ho) (synchronizing hc ho) i
  have hj : decode j ≠ Point.hub := fun h => hji (decode_injective (h.trans hi.symm))
  have len : w.length < (k+1)*c := by
    calc
      w.length ≤ C*(14*c+2) := hw
      _ ≤ C*(16*c) := Nat.mul_le_mul_left _ (by omega)
      _ = k*c := by unfold k; ring
      _ < (k+1)*c := by rw [Nat.succ_mul]; omega
  have eq := congrArg decode heq
  rw [decode_run, decode_run, hi] at eq
  exact hub_separated hc (k := k) (by omega) w (decode_valid j) hj len eq
