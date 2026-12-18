import Init

/-!
An exact, Mathlib-free certificate for the finite OptCOV counterexample.
Weights (1,1,3,2) describe a four-letter i.i.d. request distribution with
denominator 7. A request that first destroys full coverage is counted.
-/

namespace OptCOVCore

inductive Request where
  | a | b | c | d
  deriving DecidableEq

inductive Camera where
  | ab | ac | d
  deriving DecidableEq

structure Stock where
  ab : Nat
  ac : Nat
  d : Nat
  deriving DecidableEq

def Stock.live (s : Stock) : Bool :=
  decide (0 < s.ab ∧ 0 < s.ac ∧ 0 < s.d)

def Stock.total (s : Stock) : Nat := s.ab + s.ac + s.d

def Stock.spend (s : Stock) : Camera → Stock
  | .ab => { s with ab := s.ab - 1 }
  | .ac => { s with ac := s.ac - 1 }
  | .d => { s with d := s.d - 1 }

def Stock.afterA (s : Stock) : Bool → Stock
  | true => s.spend .ab
  | false => s.spend .ac

theorem spend_drops_one (s : Stock) (c : Camera) (hl : s.live = true) :
    (s.spend c).total + 1 = s.total := by
  have hp : 0 < s.ab ∧ 0 < s.ac ∧ 0 < s.d := of_decide_eq_true hl
  rcases hp with ⟨hb, hc, hd⟩
  cases c <;> simp only [Stock.spend, Stock.total] <;> omega

/-- Each action in a valid trail starts under full coverage. -/
def LiveTrail : Stock → List Camera → Prop
  | _, [] => True
  | s, c :: w => s.live = true ∧ LiveTrail (s.spend c) w

/-- A horizon equal to total charge includes all counted requests. -/
theorem live_trail_le_stock (s : Stock) (w : List Camera) (h : LiveTrail s w) :
    w.length ≤ s.total := by
  induction w generalizing s with
  | nil => exact Nat.zero_le _
  | cons c w ih =>
    have hh := ih (s.spend c) h.2
    have hs := spend_drops_one s c h.1
    simp only [List.length_cons]
    omega

/-- Coverage box charges count potential activations, not independent cameras. -/
structure Box where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Stock.coverage (s : Stock) : Box := ⟨s.ab + s.ac, s.ab, s.ac, s.d⟩

def Box.live (s : Box) : Bool :=
  decide (0 < s.a ∧ 0 < s.b ∧ 0 < s.c ∧ 0 < s.d)

theorem coverage_live_agrees (s : Stock) : s.coverage.live = s.live := by
  apply Bool.eq_iff_iff.2
  constructor
  · intro h
    have hh : 0 < s.ab + s.ac ∧ 0 < s.ab ∧ 0 < s.ac ∧ 0 < s.d :=
      of_decide_eq_true h
    exact decide_eq_true hh.2
  · intro h
    have hh : 0 < s.ab ∧ 0 < s.ac ∧ 0 < s.d := of_decide_eq_true h
    exact decide_eq_true (show 0 < s.ab + s.ac ∧
        0 < s.ab ∧ 0 < s.ac ∧ 0 < s.d from ⟨by omega, hh⟩)

def Box.total (s : Box) : Nat := s.a + s.b + s.c + s.d

def Box.decrement (s : Box) : Request → Box
  | .a => { s with a := s.a - 1 }
  | .b => { s with b := s.b - 1 }
  | .c => { s with c := s.c - 1 }
  | .d => { s with d := s.d - 1 }

theorem box_decrement_drops_one (s : Box) (r : Request) (hl : s.live = true) :
    (s.decrement r).total + 1 = s.total := by
  have hp : 0 < s.a ∧ 0 < s.b ∧ 0 < s.c ∧ 0 < s.d := of_decide_eq_true hl
  rcases hp with ⟨ha, hb, hc, hd⟩
  cases r <;> simp only [Box.decrement, Box.total] <;> omega

/-- Weighted count of request prefixes that have not yet exhausted a box. -/
def survival : Nat → Box → Nat
  | 0, s => if s.live then 1 else 0
  | t + 1, s =>
    if s.live then
      survival t (s.decrement .a) + survival t (s.decrement .b) +
      3 * survival t (s.decrement .c) + 2 * survival t (s.decrement .d)
    else 0

theorem survival_zero_past_capacity (t : Nat) (s : Box) (hs : s.total < t + 4) :
    survival t s = 0 := by
  induction t generalizing s with
  | zero =>
    by_cases hl : s.live = true
    · have hp : 0 < s.a ∧ 0 < s.b ∧ 0 < s.c ∧ 0 < s.d := of_decide_eq_true hl
      rcases hp with ⟨ha, hb, hc, hd⟩
      unfold Box.total at hs
      omega
    · simp [survival, hl]
  | succ t ih =>
    by_cases hl : s.live = true
    · have hh (r : Request) : survival t (s.decrement r) = 0 := by
        apply ih
        have hd := box_decrement_drops_one s r hl
        omega
      simp only [survival, hl, ite_true, hh, Nat.mul_zero, Nat.add_zero]
    · simp [survival, hl]

/-- The expected first exhaustion time times 7^t once all later tails vanish. -/
def tailNum : Nat → Box → Nat
  | 0, s => survival 0 s
  | t + 1, s => 7 * tailNum t s + survival (t + 1) s

def initial : Stock := ⟨2, 3, 1⟩
def postAB : Stock := initial.spend .ab
def postAC : Stock := initial.spend .ac

theorem exact_box_poststates :
    postAB.coverage = ⟨4, 1, 3, 1⟩ ∧ postAC.coverage = ⟨4, 2, 2, 1⟩ := by decide

theorem exact_box_prefixes :
    (List.range 6).map (fun n => survival n postAB.coverage) = [1,4,16,37,66,90] ∧
    (List.range 6).map (fun n => survival n postAC.coverage) = [1,5,15,31,52,60] := by decide

theorem exact_box_zero_tail (t : Nat) (ht : 6 ≤ t) :
    survival t postAB.coverage = 0 ∧ survival t postAC.coverage = 0 := by
  have h₁ : postAB.coverage.total = 9 := by decide
  have h₂ : postAC.coverage.total = 9 := by decide
  exact ⟨survival_zero_past_capacity t _ (by omega),
    survival_zero_past_capacity t _ (by omega)⟩

theorem exact_box_comparison :
    7 ^ 6 = 117649 ∧ tailNum 6 postAB.coverage = 239848 ∧
    tailNum 6 postAC.coverage = 251300 ∧ tailNum 6 postAB.coverage < tailNum 6 postAC.coverage :=
  by decide

/-- Six times the local OptCOV score of each camera compatible with request A. -/
def scoreAB6 (s : Stock) : Nat :=
  let c := (s.spend .ab).coverage
  min (42 * c.a) (42 * c.b)

def scoreAC6 (s : Stock) : Nat :=
  let c := (s.spend .ac).coverage
  min (42 * c.a) (14 * c.c)

theorem exact_local_scores :
    scoreAB6 initial = 6 * 7 ∧ 3 * scoreAC6 initial = 6 * 14 ∧
    scoreAC6 initial < scoreAB6 initial := by decide

/-- Remaining steps after the present request, observed history, current charges.
Only A has a choice; B, C and D force AB, AC and D respectively. -/
abbrev Policy := Nat → List Request → Stock → Bool

/-- If all four successors have numerator over 7^h, the resulting numerator
is over 7^(h+1); the current (possibly exhausting) request counts once. -/
def mix (h a b c d : Nat) : Nat := 7 ^ (h + 1) + a + b + 3 * c + 2 * d

theorem mix_mono {h a b c d a' b' c' d' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    mix h a b c d ≤ mix h a' b' c' d' :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ha) hb)
    (Nat.mul_le_mul_left 3 hc)) (Nat.mul_le_mul_left 2 hd)

def policyNum (P : Policy) : Nat → List Request → Stock → Nat
  | 0, _, _ => 0
  | h + 1, history, s => if s.live then
      mix h
        (policyNum P h (.a :: history) (s.afterA (P h history s)))
        (policyNum P h (.b :: history) (s.spend .ab))
        (policyNum P h (.c :: history) (s.spend .ac))
        (policyNum P h (.d :: history) (s.spend .d))
    else 0

def bellmanNum : Nat → Stock → Nat
  | 0, _ => 0
  | h + 1, s => if s.live then
      mix h
        (max (bellmanNum h (s.spend .ab)) (bellmanNum h (s.spend .ac)))
        (bellmanNum h (s.spend .ab))
        (bellmanNum h (s.spend .ac))
        (bellmanNum h (s.spend .d))
    else 0

theorem every_policy_le_bellman (P : Policy) (h : Nat) (history : List Request) (s : Stock) :
    policyNum P h history s ≤ bellmanNum h s := by
  induction h generalizing history s with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    by_cases hl : s.live = true
    · simp only [policyNum, bellmanNum, hl, ite_true]
      apply mix_mono
      · cases hP : P h history s with
        | false =>
          simp only [Stock.afterA]
          exact Nat.le_trans (ih (.a :: history) (s.spend .ac)) (Nat.le_max_right _ _)
        | true =>
          simp only [Stock.afterA]
          exact Nat.le_trans (ih (.a :: history) (s.spend .ab)) (Nat.le_max_left _ _)
      · exact ih _ _
      · exact ih _ _
      · exact ih _ _
    · simp [policyNum, bellmanNum, hl]

def bestPolicy : Policy :=
  fun h _ s => decide (bellmanNum h (s.spend .ac) ≤ bellmanNum h (s.spend .ab))

theorem best_afterA (h : Nat) (history : List Request) (s : Stock) :
    bellmanNum h (s.afterA (bestPolicy h history s)) =
      max (bellmanNum h (s.spend .ab)) (bellmanNum h (s.spend .ac)) := by
  by_cases hb : bellmanNum h (s.spend .ac) ≤ bellmanNum h (s.spend .ab)
  · simp [bestPolicy, hb, Stock.afterA, Nat.max_eq_left hb]
  · have hc : bellmanNum h (s.spend .ab) ≤ bellmanNum h (s.spend .ac) := Nat.le_of_not_ge hb
    simp [bestPolicy, hb, Stock.afterA, Nat.max_eq_right hc]

theorem best_policy_attains_bellman (h : Nat) (history : List Request) (s : Stock) :
    policyNum bestPolicy h history s = bellmanNum h s := by
  induction h generalizing history s with
  | zero => rfl
  | succ h ih =>
    by_cases hl : s.live = true
    · simp only [policyNum, bellmanNum, hl, ite_true, ih, best_afterA]
    · simp [policyNum, bellmanNum, hl]

/-- Global score after a charge update, scaled by six. -/
def globalScore6 (s : Stock) : Nat :=
  let c := s.coverage
  min (min (42 * c.a) (42 * c.b)) (min (14 * c.c) (21 * c.d))

/-- For A, the fallback applies exactly when D is the unique global bottleneck.
All three cameras are charged whenever the network is live. -/
def fallbackForA (s : Stock) : Bool :=
  let c := s.coverage
  decide (21 * c.d < min (min (42 * c.a) (42 * c.b)) (14 * c.c))

def optCov : Policy := fun _ _ s =>
  if fallbackForA s then decide (scoreAC6 s ≤ scoreAB6 s)
  else decide (globalScore6 (s.spend .ac) ≤ globalScore6 (s.spend .ab))

theorem exact_global_scores :
    fallbackForA initial = true ∧
    globalScore6 postAB = 21 ∧ globalScore6 postAC = 21 := by decide

theorem optcov_selects_AB : optCov 5 [] initial = true := by decide

/-- Continuation after the known A request: 93/49 versus 2.
The budget of each poststate is five and the denominator is 7^5. -/
theorem exact_operational_postvalues :
    postAB.total = 5 ∧ postAC.total = 5 ∧
    bellmanNum 5 postAB = 93 * 7 ^ 3 ∧ bellmanNum 5 postAC = 2 * 7 ^ 5 ∧
    bellmanNum 5 postAB < bellmanNum 5 postAC := by decide

/-- Before any request: 828/343 optimal, 823/343 under the local rule. -/
theorem exact_ex_ante_values :
    initial.total = 6 ∧ bellmanNum 6 initial = 828 * 7 ^ 3 ∧
    policyNum optCov 6 [] initial = 823 * 7 ^ 3 := by decide

theorem optcov_strictly_suboptimal :
    policyNum optCov 6 [] initial < policyNum bestPolicy 6 [] initial := by
  rw [best_policy_attains_bellman, exact_ex_ante_values.2.1, exact_ex_ante_values.2.2]
  decide

#print axioms spend_drops_one
#print axioms live_trail_le_stock
#print axioms coverage_live_agrees
#print axioms box_decrement_drops_one
#print axioms survival_zero_past_capacity
#print axioms exact_box_poststates
#print axioms exact_box_prefixes
#print axioms exact_box_zero_tail
#print axioms exact_box_comparison
#print axioms exact_local_scores
#print axioms every_policy_le_bellman
#print axioms best_policy_attains_bellman
#print axioms exact_global_scores
#print axioms optcov_selects_AB
#print axioms exact_operational_postvalues
#print axioms exact_ex_ante_values
#print axioms optcov_strictly_suboptimal

end OptCOVCore
