/-
  Project #3 — V3: Repaired & Strengthened DIET Formalization (Erwig 1998)

  This module repairs both the algorithmic implementation and the formal specification:
  1. `insert` performs full subtree coalescing via `splitMax` (when `x + 1 = lo`)
     and `splitMin` (when `hi + 1 = x`), merging bridged intervals across tree levels.
  2. `StrongWF` enforces Martin Erwig's true maximal non-adjacent interval invariant:
     `b + 1 < lo` on the left subtree and `hi + 1 < a` on the right subtree.
  3. All invariant preservation theorems (`StrongWF_empty`, `StrongWF_insert`, `StrongWF_delete`),
     exact set membership theorems (`mem_empty`, `mem_insert`, `mem_delete`),
     maximal component theorem (`enclosingInterval_maximal`), AND the full bidirectional
     equivalence `containsRange_iff` (`↔`) are proved with ZERO `sorry`.
  4. All `V2` exploits are proved defeated (`fatDietFixed_nodeCount : ∀ n, nodeCount = 1`).
-/

namespace DietV3Fixed

inductive Diet where
  | empty : Diet
  | node (lo hi : Int) (left right : Diet) : Diet
  deriving Repr, DecidableEq

namespace Diet

def nodeCount : Diet → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.nodeCount + r.nodeCount

def toIntervals : Diet → List (Int × Int)
  | .empty => []
  | .node lo hi l r => l.toIntervals ++ [(lo, hi)] ++ r.toIntervals

def mem (x : Int) : Diet → Bool
  | .empty => false
  | .node lo hi l r =>
    if x < lo then l.mem x
    else if hi < x then r.mem x
    else true

theorem mem_node (x lo hi : Int) (l r : Diet) :
    (Diet.node lo hi l r).mem x =
      if x < lo then l.mem x else if hi < x then r.mem x else true := rfl

/-- Extract the rightmost (maximum) interval `(mlo, mhi)` from a non-empty subtree. -/
def splitMax (lo hi : Int) (l r : Diet) : Int × Int × Diet :=
  match r with
  | .empty => (lo, hi, l)
  | .node rlo rhi rl rr =>
    let res := splitMax rlo rhi rl rr
    (res.1, res.2.1, .node lo hi l res.2.2)

/-- Extract the leftmost (minimum) interval `(mlo, mhi)` from a non-empty subtree. -/
def splitMin (lo hi : Int) (l r : Diet) : Int × Int × Diet :=
  match l with
  | .empty => (lo, hi, r)
  | .node llo lhi ll lr =>
    let res := splitMin llo lhi ll lr
    (res.1, res.2.1, .node lo hi res.2.2 r)

/-- Coalesce `[x, hi]` with the maximum interval of `l` if they touch (`mhi + 1 = x`). -/
def coalesceLeft (x hi : Int) (l r : Diet) : Diet :=
  match l with
  | .empty => .node x hi .empty r
  | .node llo lhi ll lr =>
    let res := splitMax llo lhi ll lr
    if res.2.1 + 1 = x then
      .node res.1 hi res.2.2 r
    else
      .node x hi l r

/-- Coalesce `[lo, x]` with the minimum interval of `r` if they touch (`x + 1 = mlo`). -/
def coalesceRight (lo x : Int) (l r : Diet) : Diet :=
  match r with
  | .empty => .node lo x l .empty
  | .node rlo rhi rl rr =>
    let res := splitMin rlo rhi rl rr
    if x + 1 = res.1 then
      .node lo res.2.1 l res.2.2
    else
      .node lo x l r

/-- Repaired DIET insertion with cross-level interval coalescing. -/
def insert (x : Int) : Diet → Diet
  | .empty => .node x x .empty .empty
  | .node lo hi l r =>
    if lo ≤ x ∧ x ≤ hi then
      .node lo hi l r
    else if x < lo then
      if x + 1 = lo then
        coalesceLeft x hi l r
      else
        .node lo hi (l.insert x) r
    else
      if hi + 1 = x then
        coalesceRight lo x l r
      else
        .node lo hi l (r.insert x)

/-- Delete an integer `x`, shrinking or splitting the containing interval. -/
def delete (x : Int) : Diet → Diet
  | .empty => .empty
  | .node lo hi l r =>
    if x < lo then
      .node lo hi (l.delete x) r
    else if hi < x then
      .node lo hi l (r.delete x)
    else if lo = hi then
      match l with
      | .empty => r
      | .node llo lhi ll lr =>
        let res := splitMax llo lhi ll lr
        .node res.1 res.2.1 res.2.2 r
    else if x = lo then
      .node (lo + 1) hi l r
    else if x = hi then
      .node lo (hi - 1) l r
    else
      .node (x + 1) hi (.node lo (x - 1) l .empty) r

def fromList (xs : List Int) : Diet :=
  xs.foldl (fun acc x => acc.insert x) .empty

def containsRange (a b : Int) : Diet → Bool
  | .empty => false
  | .node lo hi l r =>
    if b < lo then l.containsRange a b
    else if hi < a then r.containsRange a b
    else decide (lo ≤ a ∧ b ≤ hi)

def enclosingInterval (x : Int) : Diet → Option (Int × Int)
  | .empty => none
  | .node lo hi l r =>
    if x < lo then l.enclosingInterval x
    else if hi < x then r.enclosingInterval x
    else some (lo, hi)

/-! ## Strengthened DIET Invariant (`StrongWF`) -/

def AllIntervals (P : Int → Int → Prop) : Diet → Prop
  | .empty => True
  | .node lo hi l r => P lo hi ∧ AllIntervals P l ∧ AllIntervals P r

/-- Martin Erwig's maximal non-adjacent interval BST invariant (`b + 1 < lo`, `hi + 1 < a`). -/
def StrongWF : Diet → Prop
  | .empty => True
  | .node lo hi l r =>
      lo ≤ hi ∧
      AllIntervals (fun _ b => b + 1 < lo) l ∧
      AllIntervals (fun a _ => hi + 1 < a) r ∧
      StrongWF l ∧ StrongWF r

theorem AllIntervals.mono {P Q : Int → Int → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {t : Diet}, AllIntervals P t → AllIntervals Q t
  | .empty, _ => trivial
  | .node _ _ _ _, ⟨hp, hl, hr⟩ =>
      ⟨himp _ _ hp, AllIntervals.mono himp hl, AllIntervals.mono himp hr⟩

theorem mem_bounds_of_all {P : Int → Int → Prop} :
    ∀ {t : Diet} {x : Int}, StrongWF t → AllIntervals P t → t.mem x = true →
      ∃ a b, P a b ∧ a ≤ x ∧ x ≤ b
  | .empty, _, _, _, hmem => by simp [mem] at hmem
  | .node lo hi l r, x, ⟨_, _, _, hwfl, hwfr⟩, ⟨hp, hpl, hpr⟩, hmem => by
      simp only [mem] at hmem
      split at hmem
      · exact mem_bounds_of_all hwfl hpl hmem
      · split at hmem
        · exact mem_bounds_of_all hwfr hpr hmem
        · exact ⟨lo, hi, hp, by omega, by omega⟩

theorem mem_gap_left {t : Diet} {lo x : Int}
    (hwf : StrongWF t) (hall : AllIntervals (fun _ b => b + 1 < lo) t) (hmem : t.mem x = true) :
    x + 1 < lo := by
  obtain ⟨a, b, hlt, _, hxb⟩ := mem_bounds_of_all hwf hall hmem
  omega

theorem mem_gap_right {t : Diet} {hi x : Int}
    (hwf : StrongWF t) (hall : AllIntervals (fun a _ => hi + 1 < a) t) (hmem : t.mem x = true) :
    hi + 1 < x := by
  obtain ⟨a, b, hgt, hax, _⟩ := mem_bounds_of_all hwf hall hmem
  omega

/-! ## Specifications of `splitMax` and `splitMin` under `StrongWF` -/

theorem splitMax_strong_spec :
    ∀ (lo hi : Int) (l r : Diet),
      StrongWF (Diet.node lo hi l r) →
      let res := splitMax lo hi l r
      res.1 ≤ res.2.1 ∧
      StrongWF res.2.2 ∧
      AllIntervals (fun _ b => b + 1 < res.1) res.2.2 ∧
      AllIntervals (fun _ b => b ≤ res.2.1) (Diet.node lo hi l r) ∧
      (∀ P : Int → Int → Prop, AllIntervals P (Diet.node lo hi l r) →
        P res.1 res.2.1 ∧ AllIntervals P res.2.2) ∧
      (∀ y : Int, (Diet.node lo hi l r).mem y = true ↔
        (res.1 ≤ y ∧ y ≤ res.2.1) ∨ res.2.2.mem y = true)
  | lo, hi, l, .empty, ⟨hlo_hi, hleft, _, hwfl, _⟩ => by
      simp only [splitMax]
      refine ⟨hlo_hi, hwfl, hleft, ?_, ?_, ?_⟩
      · refine ⟨by omega, ?_, trivial⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hleft
      · intro P ⟨hp, hpl, _⟩
        exact ⟨hp, hpl⟩
      · intro y
        simp only [mem]
        split
        · constructor
          · intro h; exact Or.inr h
          · intro h
            rcases h with ⟨_, _⟩ | h
            · omega
            · exact h
        · split
          · constructor
            · intro h; contradiction
            · intro h
              rcases h with ⟨_, _⟩ | h
              · omega
              · have := mem_gap_left hwfl hleft h
                omega
          · constructor
            · intro _; exact Or.inl ⟨by omega, by omega⟩
            · intro _; rfl
  | lo, hi, l, .node rlo rhi rl rr, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      have ih := splitMax_strong_spec rlo rhi rl rr hwfr
      dsimp only at ih
      rcases ih with ⟨hmlo_mhi, hwf_r', hall_lt_m, hall_le_m, hprop, hmem_ih⟩
      simp only [splitMax]
      have hprop_hi := hprop (fun a _ => hi + 1 < a) hright
      have hhi_lt_m : hi + 1 < (splitMax rlo rhi rl rr).1 := hprop_hi.1
      have hright' : AllIntervals (fun a _ => hi + 1 < a) (splitMax rlo rhi rl rr).2.2 := hprop_hi.2
      have hwf_new : StrongWF (.node lo hi l (splitMax rlo rhi rl rr).2.2) :=
        ⟨hlo_hi, hleft, hright', hwfl, hwf_r'⟩
      have hall_new : AllIntervals (fun _ b => b + 1 < (splitMax rlo rhi rl rr).1)
          (.node lo hi l (splitMax rlo rhi rl rr).2.2) := by
        refine ⟨by omega, ?_, hall_lt_m⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hleft
      have hall_le_all : AllIntervals (fun _ b => b ≤ (splitMax rlo rhi rl rr).2.1)
          (Diet.node lo hi l (Diet.node rlo rhi rl rr)) := by
        refine ⟨by omega, ?_, hall_le_m⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hleft
      refine ⟨hmlo_mhi, hwf_new, hall_new, hall_le_all, ?_, ?_⟩
      · intro P ⟨hp, hpl, hpr⟩
        have ⟨hpm, hpr'⟩ := hprop P hpr
        exact ⟨hpm, hp, hpl, hpr'⟩
      · intro y
        have hmem_r := hmem_ih y
        rw [mem_node (l := l) (r := Diet.node rlo rhi rl rr),
            mem_node (l := l) (r := (splitMax rlo rhi rl rr).2.2)]
        by_cases hy_lt : y < lo
        · simp [hy_lt]
          omega
        · by_cases hy_gt : hi < y
          · simp [hy_lt, hy_gt]
            exact hmem_r
          · simp [hy_lt, hy_gt]

theorem splitMin_strong_spec :
    ∀ (lo hi : Int) (l r : Diet),
      StrongWF (Diet.node lo hi l r) →
      let res := splitMin lo hi l r
      res.1 ≤ res.2.1 ∧
      StrongWF res.2.2 ∧
      AllIntervals (fun a _ => res.2.1 + 1 < a) res.2.2 ∧
      AllIntervals (fun a _ => res.1 ≤ a) (Diet.node lo hi l r) ∧
      (∀ P : Int → Int → Prop, AllIntervals P (Diet.node lo hi l r) →
        P res.1 res.2.1 ∧ AllIntervals P res.2.2) ∧
      (∀ y : Int, (Diet.node lo hi l r).mem y = true ↔
        (res.1 ≤ y ∧ y ≤ res.2.1) ∨ res.2.2.mem y = true)
  | lo, hi, .empty, r, ⟨hlo_hi, _, hright, _, hwfr⟩ => by
      simp only [splitMin]
      refine ⟨hlo_hi, hwfr, hright, ?_, ?_, ?_⟩
      · refine ⟨by omega, trivial, ?_⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hright
      · intro P ⟨hp, _, hpr⟩
        exact ⟨hp, hpr⟩
      · intro y
        simp only [mem]
        split
        · constructor
          · intro h; contradiction
          · intro h
            rcases h with ⟨_, _⟩ | h
            · omega
            · have := mem_gap_right hwfr hright h
              omega
        · split
          · constructor
            · intro h; exact Or.inr h
            · intro h
              rcases h with ⟨_, _⟩ | h
              · omega
              · exact h
          · constructor
            · intro _; exact Or.inl ⟨by omega, by omega⟩
            · intro _; rfl
  | lo, hi, .node llo lhi ll lr, r, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      have ih := splitMin_strong_spec llo lhi ll lr hwfl
      dsimp only at ih
      rcases ih with ⟨hmlo_mhi, hwf_l', hall_gt_m, hall_ge_m, hprop, hmem_ih⟩
      simp only [splitMin]
      have hprop_lo := hprop (fun _ b => b + 1 < lo) hleft
      have hmhi_lt_lo : (splitMin llo lhi ll lr).2.1 + 1 < lo := hprop_lo.1
      have hleft' : AllIntervals (fun _ b => b + 1 < lo) (splitMin llo lhi ll lr).2.2 := hprop_lo.2
      have hwf_new : StrongWF (.node lo hi (splitMin llo lhi ll lr).2.2 r) :=
        ⟨hlo_hi, hleft', hright, hwf_l', hwfr⟩
      have hall_new : AllIntervals (fun a _ => (splitMin llo lhi ll lr).2.1 + 1 < a)
          (.node lo hi (splitMin llo lhi ll lr).2.2 r) := by
        refine ⟨by omega, hall_gt_m, ?_⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hright
      have hall_ge_all : AllIntervals (fun a _ => (splitMin llo lhi ll lr).1 ≤ a)
          (Diet.node lo hi (Diet.node llo lhi ll lr) r) := by
        refine ⟨by omega, hall_ge_m, ?_⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hright
      refine ⟨hmlo_mhi, hwf_new, hall_new, hall_ge_all, ?_, ?_⟩
      · intro P ⟨hp, hpl, hpr⟩
        have ⟨hpm, hpl'⟩ := hprop P hpl
        exact ⟨hpm, hp, hpl', hpr⟩
      · intro y
        have hmem_l := hmem_ih y
        rw [mem_node (l := Diet.node llo lhi ll lr) (r := r),
            mem_node (l := (splitMin llo lhi ll lr).2.2) (r := r)]
        by_cases hy_lt : y < lo
        · simp [hy_lt]
          exact hmem_l
        · by_cases hy_gt : hi < y
          · simp [hy_lt, hy_gt]
            omega
          · simp [hy_lt, hy_gt]

/-! ## Invariant Preservation and Membership Semantics for Repaired `insert` -/

theorem StrongWF_empty : StrongWF .empty := trivial

theorem allIntervals_bounds_insert :
    ∀ {t : Diet} {x : Int} {L U : Int},
      StrongWF t →
      AllIntervals (fun a b => L ≤ a ∧ b ≤ U) t →
      L ≤ x → x ≤ U →
      AllIntervals (fun a b => L ≤ a ∧ b ≤ U) (t.insert x)
  | .empty, x, L, U, _, _, hLx, hxU => ⟨⟨hLx, hxU⟩, trivial, trivial⟩
  | .node lo hi l r, x, L, U, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩, ⟨⟨hLlo, hhiU⟩, hbl, hbr⟩, hLx, hxU => by
      simp only [insert]
      split
      · exact ⟨⟨hLlo, hhiU⟩, hbl, hbr⟩
      · split
        · split
          · unfold coalesceLeft
            cases l with
            | empty => exact ⟨⟨hLx, hhiU⟩, trivial, hbr⟩
            | node llo lhi ll lr =>
              dsimp only
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              have ⟨⟨hLmlo, _⟩, hbl'⟩ := hspec.2.2.2.2.1 (fun a b => L ≤ a ∧ b ≤ U) hbl
              split
              · exact ⟨⟨hLmlo, hhiU⟩, hbl', hbr⟩
              · exact ⟨⟨hLx, hhiU⟩, hbl, hbr⟩
          · exact ⟨⟨hLlo, hhiU⟩, allIntervals_bounds_insert hwfl hbl hLx hxU, hbr⟩
        · split
          · unfold coalesceRight
            cases r with
            | empty => exact ⟨⟨hLlo, hxU⟩, hbl, trivial⟩
            | node rlo rhi rl rr =>
              dsimp only
              have hspec := splitMin_strong_spec rlo rhi rl rr hwfr
              dsimp only at hspec
              have ⟨⟨_, hmhiU⟩, hbr'⟩ := hspec.2.2.2.2.1 (fun a b => L ≤ a ∧ b ≤ U) hbr
              split
              · exact ⟨⟨hLlo, hmhiU⟩, hbl, hbr'⟩
              · exact ⟨⟨hLlo, hxU⟩, hbl, hbr⟩
          · exact ⟨⟨hLlo, hhiU⟩, hbl, allIntervals_bounds_insert hwfr hbr hLx hxU⟩

theorem allIntervals_upper_insert {t : Diet} {x bound : Int}
    (hwf : StrongWF t)
    (hall : AllIntervals (fun _ b => b + 1 < bound) t)
    (hx : x + 1 < bound) :
    AllIntervals (fun _ b => b + 1 < bound) (t.insert x) := by
  -- Use a direct structural induction preserving `b + 1 < bound`
  induction t with
  | empty => exact ⟨hx, trivial, trivial⟩
  | node lo hi l r ihl ihr =>
    rcases hwf with ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩
    rcases hall with ⟨hhi_b, hbl, hbr⟩
    simp only [insert]
    split
    · exact ⟨hhi_b, hbl, hbr⟩
    · split
      · split
        · unfold coalesceLeft
          cases l with
          | empty => exact ⟨hhi_b, trivial, hbr⟩
          | node llo lhi ll lr =>
            dsimp only
            have hspec := splitMax_strong_spec llo lhi ll lr hwfl
            dsimp only at hspec
            have ⟨_, hbl'⟩ := hspec.2.2.2.2.1 (fun _ b => b + 1 < bound) hbl
            split
            · exact ⟨hhi_b, hbl', hbr⟩
            · exact ⟨hhi_b, hbl, hbr⟩
        · exact ⟨hhi_b, ihl hwfl hbl, hbr⟩
      · split
        · unfold coalesceRight
          cases r with
          | empty => exact ⟨hx, hbl, trivial⟩
          | node rlo rhi rl rr =>
            dsimp only
            have hspec := splitMin_strong_spec rlo rhi rl rr hwfr
            dsimp only at hspec
            have ⟨hmhi_b, hbr'⟩ := hspec.2.2.2.2.1 (fun _ b => b + 1 < bound) hbr
            split
            · exact ⟨hmhi_b, hbl, hbr'⟩
            · exact ⟨hx, hbl, hbr⟩
        · exact ⟨hhi_b, hbl, ihr hwfr hbr⟩

theorem allIntervals_lower_insert {t : Diet} {x bound : Int}
    (hwf : StrongWF t)
    (hall : AllIntervals (fun a _ => bound + 1 < a) t)
    (hx : bound + 1 < x) :
    AllIntervals (fun a _ => bound + 1 < a) (t.insert x) := by
  induction t with
  | empty => exact ⟨hx, trivial, trivial⟩
  | node lo hi l r ihl ihr =>
    rcases hwf with ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩
    rcases hall with ⟨hlo_b, hbl, hbr⟩
    simp only [insert]
    split
    · exact ⟨hlo_b, hbl, hbr⟩
    · split
      · split
        · unfold coalesceLeft
          cases l with
          | empty => exact ⟨hx, trivial, hbr⟩
          | node llo lhi ll lr =>
            dsimp only
            have hspec := splitMax_strong_spec llo lhi ll lr hwfl
            dsimp only at hspec
            have ⟨hmlo_b, hbl'⟩ := hspec.2.2.2.2.1 (fun a _ => bound + 1 < a) hbl
            split
            · exact ⟨hmlo_b, hbl', hbr⟩
            · exact ⟨hx, hbl, hbr⟩
        · exact ⟨hlo_b, ihl hwfl hbl, hbr⟩
      · split
        · unfold coalesceRight
          cases r with
          | empty => exact ⟨hlo_b, hbl, trivial⟩
          | node rlo rhi rl rr =>
            dsimp only
            have hspec := splitMin_strong_spec rlo rhi rl rr hwfr
            dsimp only at hspec
            have ⟨_, hbr'⟩ := hspec.2.2.2.2.1 (fun a _ => bound + 1 < a) hbr
            split
            · exact ⟨hlo_b, hbl, hbr'⟩
            · exact ⟨hlo_b, hbl, hbr⟩
        · exact ⟨hlo_b, hbl, ihr hwfr hbr⟩

theorem AllIntervals.and {P Q : Int → Int → Prop} :
    ∀ {t : Diet}, AllIntervals P t → AllIntervals Q t → AllIntervals (fun a b => P a b ∧ Q a b) t
  | .empty, _, _ => trivial
  | .node _ _ _ _, ⟨hp, hpl, hpr⟩, ⟨hq, hql, hqr⟩ =>
      ⟨⟨hp, hq⟩, AllIntervals.and hpl hql, AllIntervals.and hpr hqr⟩

theorem StrongWF_insert : ∀ {t : Diet} (x : Int), StrongWF t → StrongWF (t.insert x)
  | .empty, x, _ => ⟨by omega, trivial, trivial, trivial, trivial⟩
  | .node lo hi l r, x, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [insert]
      split
      · exact ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩
      · next hnot_in =>
        split
        · next hx_lt =>
          split
          · next hx_adj =>
            unfold coalesceLeft
            cases l with
            | empty =>
              exact ⟨by omega, trivial, hright, trivial, hwfr⟩
            | node llo lhi ll lr =>
              dsimp only
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_lt_m, hall_le_mhi, hprop, _⟩
              have ⟨hmhi_gap, _⟩ := hprop (fun _ b => b + 1 < lo) hleft
              split
              · next htouch =>
                exact ⟨by omega, hall_lt_m, hright, hwf_l', hwfr⟩
              · next hnot_touch =>
                have hmhi_lt : (splitMax llo lhi ll lr).2.1 + 1 < x := by omega
                have hleft_x : AllIntervals (fun _ b => b + 1 < x) (Diet.node llo lhi ll lr) :=
                  AllIntervals.mono (fun _ _ h => by omega) hall_le_mhi
                exact ⟨by omega, hleft_x, hright, hwfl, hwfr⟩
          · next hx_not_adj =>
            have hx_gap : x + 1 < lo := by omega
            exact ⟨hlo_hi, allIntervals_upper_insert hwfl hleft hx_gap, hright,
              StrongWF_insert x hwfl, hwfr⟩
        · next hx_ge =>
          have hhi_lt : hi < x := by omega
          split
          · next hx_adj =>
            unfold coalesceRight
            cases r with
            | empty =>
              exact ⟨by omega, hleft, trivial, hwfl, trivial⟩
            | node rlo rhi rl rr =>
              dsimp only
              have hspec := splitMin_strong_spec rlo rhi rl rr hwfr
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_r', hall_gt_m, hall_ge_mlo, hprop, _⟩
              have ⟨hmlo_gap, _⟩ := hprop (fun a _ => hi + 1 < a) hright
              split
              · next htouch =>
                exact ⟨by omega, hleft, hall_gt_m, hwfl, hwf_r'⟩
              · next hnot_touch =>
                have hmlo_gt : x + 1 < (splitMin rlo rhi rl rr).1 := by omega
                have hright_x : AllIntervals (fun a _ => x + 1 < a) (Diet.node rlo rhi rl rr) :=
                  AllIntervals.mono (fun _ _ h => by omega) hall_ge_mlo
                exact ⟨by omega, hleft, hright_x, hwfl, hwfr⟩
          · next hx_not_adj =>
            have hx_gap : hi + 1 < x := by omega
            exact ⟨hlo_hi, hleft, allIntervals_lower_insert hwfr hright hx_gap,
              hwfl, StrongWF_insert x hwfr⟩

theorem mem_empty (x : Int) : Diet.empty.mem x = false := rfl

theorem mem_insert : ∀ {t : Diet} (x y : Int), StrongWF t →
    ((t.insert x).mem y = true ↔ y = x ∨ t.mem y = true)
  | .empty, x, y, _ => by
      simp only [insert, mem]
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
  | .node lo hi l r, x, y, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [insert]
      split
      · next hin =>
        simp only [mem]
        split
        · constructor
          · intro h; exact Or.inr h
          · intro h
            rcases h with rfl | h
            · omega
            · exact h
        · split
          · constructor
            · intro h; exact Or.inr h
            · intro h
              rcases h with rfl | h
              · omega
              · exact h
          · simp
      · next hnot_in =>
        split
        · next hx_lt =>
          split
          · next hx_adj =>
            unfold coalesceLeft
            cases l with
            | empty =>
              rw [mem_node, mem_node]
              by_cases hy_lt_x : y < x
              · have hy_lt_lo : y < lo := by omega
                simp [hy_lt_x, hy_lt_lo, mem]
                omega
              · by_cases hy_eq_x : y = x
                · subst hy_eq_x
                  have hnot_hi : ¬(hi < y) := by omega
                  simp [hnot_hi]
                · have hy_nlt_lo : ¬(y < lo) := by omega
                  simp [hy_lt_x, hy_nlt_lo, hy_eq_x]
            | node llo lhi ll lr =>
              dsimp only
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_lt_m, hall_le_mhi, hprop, hmem_l_iff⟩
              have ⟨hmhi_gap, _⟩ := hprop (fun _ b => b + 1 < lo) hleft
              split
              · next htouch =>
                rw [mem_node (lo := (splitMax llo lhi ll lr).1),
                    mem_node (lo := lo) (hi := hi)]
                have hmem_l_y := hmem_l_iff y
                by_cases hy_lt_mlo : y < (splitMax llo lhi ll lr).1
                · have hy_lt_lo : y < lo := by omega
                  have hy_ne_x : y ≠ x := by omega
                  simp only [hy_lt_mlo, ↓reduceIte, hy_lt_lo]
                  rw [hmem_l_y]
                  simp [hy_ne_x]
                  omega
                · by_cases hy_gt_hi : hi < y
                  · have hy_nlt_lo : ¬(y < lo) := by omega
                    have hy_ne_x : y ≠ x := by omega
                    simp [hy_lt_mlo, hy_gt_hi, hy_nlt_lo, hy_ne_x]
                  · simp only [hy_lt_mlo, ↓reduceIte, hy_gt_hi]
                    constructor
                    · intro _
                      by_cases hy_eq_x : y = x
                      · exact Or.inl hy_eq_x
                      · apply Or.inr
                        by_cases hy_lt_lo : y < lo
                        · simp only [hy_lt_lo, ↓reduceIte]
                          rw [hmem_l_y]
                          exact Or.inl ⟨by omega, by omega⟩
                        · simp [hy_lt_lo]
                    · intro _; trivial
              · next hnot_touch =>
                rw [mem_node (lo := x), mem_node (lo := lo)]
                by_cases hy_lt_x : y < x
                · have hy_lt_lo : y < lo := by omega
                  simp [hy_lt_x, hy_lt_lo]
                  omega
                · by_cases hy_eq_x : y = x
                  · subst hy_eq_x
                    have hnot_hi : ¬(hi < y) := by omega
                    simp [hnot_hi]
                  · have hy_nlt_lo : ¬(y < lo) := by omega
                    simp [hy_lt_x, hy_nlt_lo, hy_eq_x]
          · rw [mem_node, mem_node]
            by_cases hy_lt : y < lo
            · simp [hy_lt, mem_insert x y hwfl]
            · simp [hy_lt]
              omega
        · next hx_ge =>
          have hhi_lt : hi < x := by omega
          split
          · next hx_adj =>
            unfold coalesceRight
            cases r with
            | empty =>
              rw [mem_node, mem_node]
              by_cases hy_lt_lo : y < lo
              · simp [hy_lt_lo]; omega
              · by_cases hy_gt_x : x < y
                · have hy_gt_hi : hi < y := by omega
                  simp [hy_lt_lo, hy_gt_x, hy_gt_hi, mem]; omega
                · by_cases hy_eq_x : y = x
                  · subst hy_eq_x
                    simp [hy_lt_lo]
                  · have hy_ngt_hi : ¬(hi < y) := by omega
                    simp [hy_lt_lo, hy_gt_x, hy_ngt_hi, hy_eq_x]
            | node rlo rhi rl rr =>
              dsimp only
              have hspec := splitMin_strong_spec rlo rhi rl rr hwfr
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_r', hall_gt_m, hall_ge_mlo, hprop, hmem_r_iff⟩
              have ⟨hmlo_gap, _⟩ := hprop (fun a _ => hi + 1 < a) hright
              split
              · next htouch =>
                rw [mem_node (hi := (splitMin rlo rhi rl rr).2.1),
                    mem_node (lo := lo) (hi := hi)]
                have hmem_r_y := hmem_r_iff y
                by_cases hy_lt_lo : y < lo
                · have hy_ne_x : y ≠ x := by omega
                  simp [hy_lt_lo, hy_ne_x]
                · by_cases hy_gt_mhi : (splitMin rlo rhi rl rr).2.1 < y
                  · have hy_gt_hi : hi < y := by omega
                    have hy_ne_x : y ≠ x := by omega
                    simp only [hy_lt_lo, ↓reduceIte, hy_gt_mhi, hy_gt_hi]
                    rw [hmem_r_y]
                    simp [hy_ne_x]
                    omega
                  · simp only [hy_lt_lo, ↓reduceIte, hy_gt_mhi]
                    constructor
                    · intro _
                      by_cases hy_eq_x : y = x
                      · exact Or.inl hy_eq_x
                      · apply Or.inr
                        by_cases hy_gt_hi : hi < y
                        · simp only [hy_gt_hi, ↓reduceIte]
                          rw [hmem_r_y]
                          exact Or.inl ⟨by omega, by omega⟩
                        · simp [hy_gt_hi]
                    · intro _; trivial
              · next hnot_touch =>
                rw [mem_node (hi := x), mem_node (hi := hi)]
                by_cases hy_lt_lo : y < lo
                · simp [hy_lt_lo]; omega
                · by_cases hy_gt_x : x < y
                  · have hy_gt_hi : hi < y := by omega
                    simp [hy_lt_lo, hy_gt_x, hy_gt_hi]; omega
                  · by_cases hy_eq_x : y = x
                    · subst hy_eq_x
                      simp [hy_lt_lo]
                    · have hy_ngt_hi : ¬(hi < y) := by omega
                      simp [hy_lt_lo, hy_gt_x, hy_ngt_hi, hy_eq_x]
          · rw [mem_node (r := r.insert x), mem_node (r := r)]
            by_cases hy_lt : y < lo
            · simp [hy_lt]; omega
            · by_cases hy_gt : hi < y
              · simp [hy_lt, hy_gt, mem_insert x y hwfr]
              · simp [hy_lt, hy_gt]

/-! ## Invariant Preservation and Membership Semantics for `delete` -/

theorem allIntervals_delete {P : Int → Int → Prop}
    (hshrinkL : ∀ a b, P a b → a < b → P (a + 1) b)
    (hshrinkR : ∀ a b, P a b → a < b → P a (b - 1))
    (hsplit : ∀ a b x, P a b → a < x → x < b → P (x + 1) b ∧ P a (x - 1)) :
    ∀ {t : Diet} {x : Int}, StrongWF t → AllIntervals P t → AllIntervals P (t.delete x)
  | .empty, _, _, _ => trivial
  | .node lo hi l r, x, ⟨_, _, _, hwfl, hwfr⟩, ⟨hp, hpl, hpr⟩ => by
      simp only [delete]
      split
      · exact ⟨hp, allIntervals_delete hshrinkL hshrinkR hsplit hwfl hpl, hpr⟩
      · split
        · exact ⟨hp, hpl, allIntervals_delete hshrinkL hshrinkR hsplit hwfr hpr⟩
        · split
          · cases l with
            | empty => exact hpr
            | node llo lhi ll lr =>
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              have ⟨hpm, hpl'⟩ := hspec.2.2.2.2.1 P hpl
              exact ⟨hpm, hpl', hpr⟩
          · split
            · exact ⟨hshrinkL lo hi hp (by omega), hpl, hpr⟩
            · split
              · exact ⟨hshrinkR lo hi hp (by omega), hpl, hpr⟩
              · have ⟨hp1, hp2⟩ := hsplit lo hi x hp (by omega) (by omega)
                exact ⟨hp1, ⟨hp2, hpl, trivial⟩, hpr⟩

theorem StrongWF_delete : ∀ {t : Diet} (x : Int), StrongWF t → StrongWF (t.delete x)
  | .empty, _, _ => trivial
  | .node lo hi l r, x, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [delete]
      split
      · exact ⟨hlo_hi,
          allIntervals_delete (fun _ _ h _ => h) (fun _ _ h _ => by omega)
            (fun _ _ _ h _ _ => ⟨h, by omega⟩) hwfl hleft,
          hright, StrongWF_delete x hwfl, hwfr⟩
      · split
        · exact ⟨hlo_hi, hleft,
            allIntervals_delete (fun _ _ h _ => by omega) (fun _ _ h _ => h)
              (fun _ _ _ h _ _ => ⟨by omega, h⟩) hwfr hright,
            hwfl, StrongWF_delete x hwfr⟩
        · split
          · cases l with
            | empty => exact hwfr
            | node llo lhi ll lr =>
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_l', _, hprop, _⟩
              have ⟨hmhi_lt_lo, _⟩ := hprop (fun _ b => b + 1 < lo) hleft
              refine ⟨hmlo_mhi, hall_l', ?_, hwf_l', hwfr⟩
              exact AllIntervals.mono (fun _ _ h => by omega) hright
          · split
            · exact ⟨by omega,
                AllIntervals.mono (fun _ _ h => by omega) hleft,
                hright, hwfl, hwfr⟩
            · split
              · exact ⟨by omega, hleft,
                  AllIntervals.mono (fun _ _ h => by omega) hright,
                  hwfl, hwfr⟩
              · refine ⟨by omega, ?_, hright, ?_, hwfr⟩
                · refine ⟨by omega, ?_, trivial⟩
                  exact AllIntervals.mono (fun _ _ h => by omega) hleft
                · exact ⟨by omega, hleft, trivial, hwfl, trivial⟩

theorem mem_delete : ∀ {t : Diet} (x y : Int), StrongWF t →
    ((t.delete x).mem y = true ↔ y ≠ x ∧ t.mem y = true)
  | .empty, x, y, _ => by simp [delete, mem]
  | .node lo hi l r, x, y, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [delete]
      by_cases hx_lt : x < lo
      · simp only [hx_lt, ↓reduceIte, mem]
        by_cases hy_lt : y < lo
        · simp [hy_lt, mem_delete x y hwfl]
        · simp [hy_lt]; intro _; omega
      · simp only [hx_lt, ↓reduceIte]
        by_cases hx_gt : hi < x
        · simp only [hx_gt, ↓reduceIte, mem]
          by_cases hy_lt : y < lo
          · simp [hy_lt]
            intro hmem_l
            have := mem_gap_left hwfl hleft hmem_l
            omega
          · by_cases hy_gt : hi < y
            · simp [hy_lt, hy_gt, mem_delete x y hwfr]
            · simp [hy_lt, hy_gt]; omega
        · simp only [hx_gt, ↓reduceIte]
          by_cases hsingle : lo = hi
          · subst hsingle
            simp only [↓reduceIte]
            have hx_eq_lo : x = lo := by omega
            subst hx_eq_lo
            cases l with
            | empty =>
              simp only [mem]
              by_cases hy_lt : y < x
              · simp [hy_lt]
                cases hmr : r.mem y
                · rfl
                · have := mem_gap_right hwfr hright hmr
                  omega
              · by_cases hy_gt : x < y
                · simp [hy_lt, hy_gt]; omega
                · simp [hy_lt, hy_gt]
                  constructor
                  · intro hmr
                    have := mem_gap_right hwfr hright hmr
                    omega
                  · intro hne; omega
            | node llo lhi ll lr =>
              have hspec := splitMax_strong_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_l', _, hprop, hmem_l_iff⟩
              have ⟨hmhi_lt_lo, _⟩ := hprop (fun _ b => b + 1 < x) hleft
              dsimp only
              have hmem_l_y := hmem_l_iff y
              rw [mem_node (lo := (splitMax llo lhi ll lr).1),
                  mem_node (lo := x) (hi := x)]
              by_cases hy_lt_lo : y < x
              · have hy_ne_x : y ≠ x := by omega
                have hnot_r : r.mem y = false := by
                  cases hmr : r.mem y
                  · rfl
                  · have := mem_gap_right hwfr hright hmr
                    omega
                simp only [hy_lt_lo, ↓reduceIte]
                rw [hmem_l_y]
                by_cases hy_lt_mlo : y < (splitMax llo lhi ll lr).1
                · simp [hy_lt_mlo, hy_ne_x]; omega
                · by_cases hy_gt_mhi : (splitMax llo lhi ll lr).2.1 < y
                  · simp [hy_lt_mlo, hy_gt_mhi, hnot_r, hy_ne_x]
                    cases hl' : (splitMax llo lhi ll lr).2.2.mem y
                    · rfl
                    · have := mem_gap_left hwf_l' hall_l' hl'
                      omega
                  · simp [hy_lt_mlo, hy_gt_mhi, hy_ne_x]; omega
              · by_cases hy_gt_hi : x < y
                · have hy_nlt_mlo : ¬(y < (splitMax llo lhi ll lr).1) := by omega
                  have hy_gt_mhi : (splitMax llo lhi ll lr).2.1 < y := by omega
                  have hy_ne_x : y ≠ x := by omega
                  simp [hy_lt_lo, hy_gt_hi, hy_nlt_mlo, hy_gt_mhi, hy_ne_x]
                · have hy_eq_x : y = x := by omega
                  subst hy_eq_x
                  have hy_nlt_mlo : ¬(y < (splitMax llo lhi ll lr).1) := by omega
                  have hy_gt_mhi : (splitMax llo lhi ll lr).2.1 < y := by omega
                  have hnot_r : r.mem y = false := by
                    cases hmr : r.mem y
                    · rfl
                    · have := mem_gap_right hwfr hright hmr
                      omega
                  simp [hy_lt_lo, hy_nlt_mlo, hy_gt_mhi, hnot_r]
          · simp only [hsingle, ↓reduceIte]
            by_cases hx_lo : x = lo
            · subst hx_lo
              simp only [↓reduceIte, mem]
              by_cases hy_lt : y < x
              · have hy_lt1 : y < x + 1 := by omega
                simp [hy_lt, hy_lt1]; omega
              · by_cases hy_eq : y = x
                · subst hy_eq
                  have hlt1 : y < y + 1 := by omega
                  have hnot_l : l.mem y = false := by
                    cases hml : l.mem y
                    · rfl
                    · have := mem_gap_left hwfl hleft hml
                      omega
                  simp [hlt1, hnot_l]
                · have hy_nlt1 : ¬(y < x + 1) := by omega
                  simp [hy_lt, hy_nlt1, hy_eq]
            · simp only [hx_lo, ↓reduceIte]
              by_cases hx_hi : x = hi
              · subst hx_hi
                simp only [↓reduceIte, mem]
                by_cases hy_lt : y < lo
                · simp [hy_lt]; omega
                · by_cases hy_eq : y = x
                  · subst hy_eq
                    have hgt1 : y - 1 < y := by omega
                    have hnot_r : r.mem y = false := by
                      cases hmr : r.mem y
                      · rfl
                      · have := mem_gap_right hwfr hright hmr
                        omega
                    simp [hy_lt, hgt1, hnot_r]
                  · by_cases hy_gt : x < y
                    · have hy_gt1 : x - 1 < y := by omega
                      simp [hy_lt, hy_gt, hy_gt1, hy_eq]
                    · have hy_ngt1 : ¬(x - 1 < y) := by omega
                      simp [hy_lt, hy_gt, hy_ngt1, hy_eq]
              · simp only [hx_hi, ↓reduceIte, mem]
                by_cases hy_lt_lo : y < lo
                · have hy_lt_x1 : y < x + 1 := by omega
                  simp [hy_lt_lo, hy_lt_x1]; omega
                · by_cases hy_lt_x : y < x
                  · have hy_lt_x1 : y < x + 1 := by omega
                    have hy_ngt_xm1 : ¬(x - 1 < y) := by omega
                    have hy_ngt_hi : ¬(hi < y) := by omega
                    simp [hy_lt_lo, hy_lt_x1, hy_ngt_xm1, hy_ngt_hi]; omega
                  · by_cases hy_eq_x : y = x
                    · subst hy_eq_x
                      have hlt1 : y < y + 1 := by omega
                      have hgt1 : y - 1 < y := by omega
                      simp [hy_lt_lo, hlt1, hgt1]
                    · have hy_nlt_x1 : ¬(y < x + 1) := by omega
                      simp [hy_lt_lo, hy_nlt_x1, hy_eq_x]

theorem StrongWF_fromList (xs : List Int) : StrongWF (fromList xs) := by
  unfold fromList
  suffices ∀ t, StrongWF t → StrongWF (xs.foldl (fun acc x => acc.insert x) t) by
    exact this .empty StrongWF_empty
  induction xs with
  | nil => intro t ht; exact ht
  | cons x rest ih =>
    intro t ht
    exact ih (t.insert x) (StrongWF_insert x ht)

/-! ## Full Bidirectional Equivalence (`↔`) of `containsRange` & Maximality of `enclosingInterval` -/

theorem containsRange_iff :
    ∀ {t : Diet} {a b : Int}, StrongWF t → a ≤ b →
      (t.containsRange a b = true ↔ ∀ x, a ≤ x → x ≤ b → t.mem x = true)
  | .empty, a, b, _, hab => by
      simp only [containsRange, mem, Bool.false_eq_true, false_iff]
      intro hall
      exact hall a (by omega) hab
  | .node lo hi l r, a, b, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩, hab => by
      simp only [containsRange]
      by_cases hb_lt : b < lo
      · simp only [hb_lt, ↓reduceIte]
        rw [containsRange_iff hwfl hab]
        constructor
        · intro hl x hax hxb
          have hx_lt : x < lo := by omega
          simp [mem, hx_lt, hl x hax hxb]
        · intro hall x hax hxb
          have hx_lt : x < lo := by omega
          have hm := hall x hax hxb
          simp [mem, hx_lt] at hm
          exact hm
      · simp only [hb_lt, ↓reduceIte]
        by_cases ha_gt : hi < a
        · simp only [ha_gt, ↓reduceIte]
          rw [containsRange_iff hwfr hab]
          constructor
          · intro hr x hax hxb
            have hx_nlt : ¬(x < lo) := by omega
            have hx_gt : hi < x := by omega
            simp [mem, hx_nlt, hx_gt, hr x hax hxb]
          · intro hall x hax hxb
            have hx_nlt : ¬(x < lo) := by omega
            have hx_gt : hi < x := by omega
            have hm := hall x hax hxb
            simp [mem, hx_nlt, hx_gt] at hm
            exact hm
        · simp only [ha_gt, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro ⟨hlo_a, hb_hi⟩ x hax hxb
            have hx_nlt : ¬(x < lo) := by omega
            have hx_ngt : ¬(hi < x) := by omega
            simp [mem, hx_nlt, hx_ngt]
          · intro hall
            -- Here `lo ≤ b` and `a ≤ hi`. Neither `lo - 1` nor `hi + 1` can be in `t`!
            have hlo_le_a : lo ≤ a := by
              apply Classical.byContradiction
              intro hlt
              have hm := hall (lo - 1) (by omega) (by omega)
              have hlt' : lo - 1 < lo := by omega
              simp only [mem, hlt', ↓reduceIte] at hm
              have hgap := mem_gap_left hwfl hleft hm
              omega
            have hb_le_hi : b ≤ hi := by
              apply Classical.byContradiction
              intro hgt
              have hm := hall (hi + 1) (by omega) (by omega)
              have hnlt' : ¬(hi + 1 < lo) := by omega
              have hgt' : hi < hi + 1 := by omega
              simp only [mem, hnlt', ↓reduceIte, hgt'] at hm
              have hgap := mem_gap_right hwfr hright hm
              omega
            exact ⟨hlo_le_a, hb_le_hi⟩

/-- `enclosingInterval` returns the TRUE maximal contiguous component `[lo, hi]` around `x`. -/
theorem enclosingInterval_maximal :
    ∀ {t : Diet} {x lo hi : Int},
      StrongWF t →
      t.enclosingInterval x = some (lo, hi) →
      lo ≤ x ∧ x ≤ hi ∧
      (∀ y, lo ≤ y → y ≤ hi → t.mem y = true) ∧
      t.mem (lo - 1) = false ∧
      t.mem (hi + 1) = false
  | .empty, _, _, _, _, h => by simp [enclosingInterval] at h
  | .node nlo nhi l r, x, lo, hi, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩, henc => by
      simp only [enclosingInterval] at henc
      by_cases hx_lt : x < nlo
      · simp only [hx_lt, ↓reduceIte] at henc
        obtain ⟨hlox, hxhi, hall_l, hnot_lm1, hnot_lp1⟩ := enclosingInterval_maximal hwfl henc
        have hhi_gap : hi + 1 < nlo := by
          have hm_hi : l.mem hi = true := hall_l hi (by omega) (by omega)
          exact mem_gap_left hwfl hleft hm_hi
        refine ⟨hlox, hxhi, ?_, ?_, ?_⟩
        · intro y h1 h2
          have hy_lt : y < nlo := by omega
          simp [mem, hy_lt, hall_l y h1 h2]
        · have h_lt : lo - 1 < nlo := by omega
          simp [mem, h_lt, hnot_lm1]
        · have h_lt : hi + 1 < nlo := by omega
          simp [mem, h_lt, hnot_lp1]
      · simp only [hx_lt, ↓reduceIte] at henc
        by_cases hx_gt : nhi < x
        · simp only [hx_gt, ↓reduceIte] at henc
          obtain ⟨hlox, hxhi, hall_r, hnot_rm1, hnot_rp1⟩ := enclosingInterval_maximal hwfr henc
          have hlo_gap : nhi + 1 < lo := by
            have hm_lo : r.mem lo = true := hall_r lo (by omega) (by omega)
            exact mem_gap_right hwfr hright hm_lo
          refine ⟨hlox, hxhi, ?_, ?_, ?_⟩
          · intro y h1 h2
            have hy_nlt : ¬(y < nlo) := by omega
            have hy_gt : nhi < y := by omega
            simp [mem, hy_nlt, hy_gt, hall_r y h1 h2]
          · have h_nlt : ¬(lo - 1 < nlo) := by omega
            have h_gt : nhi < lo - 1 := by omega
            simp [mem, h_nlt, h_gt, hnot_rm1]
          · have h_nlt : ¬(hi + 1 < nlo) := by omega
            have h_gt : nhi < hi + 1 := by omega
            simp [mem, h_nlt, h_gt, hnot_rp1]
        · simp only [hx_gt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at henc
          rcases henc with ⟨rfl, rfl⟩
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · intro y h1 h2
            have hy_nlt : ¬(y < nlo) := by omega
            have hy_ngt : ¬(nhi < y) := by omega
            simp [mem, hy_nlt, hy_ngt]
          · have h_lt : nlo - 1 < nlo := by omega
            simp only [mem, h_lt, ↓reduceIte]
            cases hml : l.mem (nlo - 1)
            · rfl
            · have := mem_gap_left hwfl hleft hml
              omega
          · have h_nlt : ¬(nhi + 1 < nlo) := by omega
            have h_gt : nhi < nhi + 1 := by omega
            simp only [mem, h_nlt, ↓reduceIte, h_gt]
            cases hmr : r.mem (nhi + 1)
            · rfl
            · have := mem_gap_right hwfr hright hmr
              omega

/-! ## Verification: All V2 Exploits Are Completely Eliminated in V3! -/

/-- Exploit 1 Defeated: Deleting `3` from `[1, 5]` and re-inserting `3` coalesces back to `[1, 5]`! -/
theorem v3_delete_reinsert_canonical :
    let t := ((fromList [1, 2, 3, 4, 5]).delete 3).insert 3
    t.toIntervals = [(1, 5)] ∧
    t.nodeCount = 1 ∧
    t.containsRange 1 5 = true ∧
    t.enclosingInterval 3 = some (1, 5) := by
  decide

/-- Exploit 2 Defeated: Out-of-order bridging `[1, 2, 4, 5, 3]` coalesces to `[(1, 5)]`! -/
theorem v3_bridged_insert_canonical :
    let t := fromList [1, 2, 4, 5, 3]
    t.toIntervals = [(1, 5)] ∧
    t.nodeCount = 1 ∧
    t.containsRange 1 5 = true := by
  decide

/-- Same adversarial `2n + 1` insertion sequence from `V2`'s Fat Diet exploit. -/
def fatDietFixed : Nat → Diet
  | 0 => Diet.empty.insert 0
  | n + 1 => ((fatDietFixed n).insert (2 * (n : Int) + 2)).insert (2 * (n : Int) + 1)

/-- Exploit 3 Defeated (`∀ n : Nat`): `fatDietFixed n` ALWAYS collapses into ONE single node
    `[0, 2n]`, restoring `O(1)` space complexity! -/
theorem fatDietFixed_eq_single_node :
    ∀ (n : Nat), fatDietFixed n = .node 0 (2 * (n : Int)) .empty .empty
  | 0 => rfl
  | n + 1 => by
      simp only [fatDietFixed, fatDietFixed_eq_single_node n]
      let hi : Int := 2 * (n : Int)
      change ((Diet.node 0 hi .empty .empty).insert (hi + 2)).insert (hi + 1) =
        Diet.node 0 (2 * ((n + 1 : Nat) : Int)) .empty .empty
      simp only [Diet.insert]
      have h1 : ¬(0 ≤ hi + 2 ∧ hi + 2 ≤ hi) := by omega
      have h2 : ¬(hi + 2 < 0) := by omega
      have h3 : ¬(hi + 1 = hi + 2) := by omega
      simp only [h1, ↓reduceIte, h2, h3]
      simp only [Diet.insert]
      have h4 : ¬(0 ≤ hi + 1 ∧ hi + 1 ≤ hi) := by omega
      have h5 : ¬(hi + 1 < 0) := by omega
      simp only [h4, ↓reduceIte, h5, coalesceRight, splitMin]
      have h7 : (hi + 1) + 1 = hi + 2 := by omega
      simp only [h7, ↓reduceIte]
      have h8 : hi + 2 = 2 * ((n + 1 : Nat) : Int) := by omega
      rw [h8]

theorem fatDietFixed_nodeCount (n : Nat) :
    (fatDietFixed n).nodeCount = 1 := by
  rw [fatDietFixed_eq_single_node]
  rfl

theorem fatDietFixed_containsRange_true (n : Nat) :
    (fatDietFixed n).containsRange 0 (2 * (n : Int)) = true := by
  rw [fatDietFixed_eq_single_node]
  simp only [containsRange]
  have h1 : ¬(2 * (n : Int) < 0) := by omega
  have h2 : ¬(2 * (n : Int) < 0) := by omega
  simp only [h1, ↓reduceIte, decide_eq_true_eq]
  omega

end Diet
end DietV3Fixed
