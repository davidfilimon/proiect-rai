/-
  Project #3 — V1: SOTA AI Formalization of Discrete Interval Encoding Trees (DIET)
  Reference: Martin Erwig, "Diets for Fat Sets", Journal of Functional Programming, 8(6), 1998.

  This module contains a complete, `sorry`-free Lean 4 formalization of a DIET
  supporting `empty`, `mem`, `insert`, `delete`, `fromList`, `containsRange`,
  and `enclosingInterval`, along with representation invariant preservation proofs
  (`WF_empty`, `WF_insert`, `WF_delete`) and functional correctness theorems
  (`mem_empty`, `mem_insert`, `mem_delete`, `containsRange_sound`).
-/

namespace DietV1

/-- A Discrete Interval Encoding Tree storing closed integer intervals `[lo, hi]`. -/
inductive Diet where
  | empty : Diet
  | node (lo hi : Int) (left right : Diet) : Diet
  deriving Repr, DecidableEq

namespace Diet

/-- Number of interval nodes stored in the tree. -/
def nodeCount : Diet → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- In-order list of closed intervals `(lo, hi)` stored in the tree. -/
def toIntervals : Diet → List (Int × Int)
  | .empty => []
  | .node lo hi l r => l.toIntervals ++ [(lo, hi)] ++ r.toIntervals

/-- Membership query in `O(height)` time via interval binary search. -/
def mem (x : Int) : Diet → Bool
  | .empty => false
  | .node lo hi l r =>
    if x < lo then l.mem x
    else if hi < x then r.mem x
    else true

theorem mem_node (x lo hi : Int) (l r : Diet) :
    (Diet.node lo hi l r).mem x =
      if x < lo then l.mem x else if hi < x then r.mem x else true := rfl

/-- Insert an integer `x`, merging with an endpoint if `x` is immediately adjacent. -/
def insert (x : Int) : Diet → Diet
  | .empty => .node x x .empty .empty
  | .node lo hi l r =>
    if lo ≤ x ∧ x ≤ hi then
      .node lo hi l r
    else if x < lo then
      if x + 1 = lo ∧ !(l.mem x) then
        .node x hi l r
      else
        .node lo hi (l.insert x) r
    else
      if hi + 1 = x ∧ !(r.mem x) then
        .node lo x l r
      else
        .node lo hi l (r.insert x)

/-- Extract the rightmost (maximum) interval `(mlo, mhi)` from a non-empty subtree. -/
def splitMax (lo hi : Int) (l r : Diet) : Int × Int × Diet :=
  match r with
  | .empty => (lo, hi, l)
  | .node rlo rhi rl rr =>
    let res := splitMax rlo rhi rl rr
    (res.1, res.2.1, .node lo hi l res.2.2)

/-- Delete an integer `x`, shrinking or splitting the containing interval if needed. -/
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

/-- Build a DIET from a list of integers. -/
def fromList (xs : List Int) : Diet :=
  xs.foldl (fun acc x => acc.insert x) .empty

/-- Fast `O(height)` check whether the non-empty closed range `[a, b]` (`a ≤ b`) is in the set. -/
def containsRange (a b : Int) : Diet → Bool
  | .empty => false
  | .node lo hi l r =>
    if b < lo then l.containsRange a b
    else if hi < a then r.containsRange a b
    else decide (lo ≤ a ∧ b ≤ hi)

/-- Return the stored interval `(lo, hi)` containing `x`, if `x` belongs to the tree. -/
def enclosingInterval (x : Int) : Diet → Option (Int × Int)
  | .empty => none
  | .node lo hi l r =>
    if x < lo then l.enclosingInterval x
    else if hi < x then r.enclosingInterval x
    else some (lo, hi)

/-! ## Representation Invariant (`WF`) -/

/-- Predicate asserting `P lo hi` holds for every interval node `[lo, hi]` in the tree. -/
def AllIntervals (P : Int → Int → Prop) : Diet → Prop
  | .empty => True
  | .node lo hi l r => P lo hi ∧ AllIntervals P l ∧ AllIntervals P r

/-- Well-formedness invariant: valid non-empty intervals `[lo, hi]` strictly ordered as a BST. -/
def WF : Diet → Prop
  | .empty => True
  | .node lo hi l r =>
      lo ≤ hi ∧
      AllIntervals (fun _ b => b < lo) l ∧
      AllIntervals (fun a _ => hi < a) r ∧
      WF l ∧ WF r

/-! ## Structural Helper Lemmas -/

theorem AllIntervals.mono {P Q : Int → Int → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {t : Diet}, AllIntervals P t → AllIntervals Q t
  | .empty, _ => trivial
  | .node _ _ _ _, ⟨hp, hl, hr⟩ =>
      ⟨himp _ _ hp, AllIntervals.mono himp hl, AllIntervals.mono himp hr⟩

theorem mem_bounds_of_all {P : Int → Int → Prop} :
    ∀ {t : Diet} {x : Int}, WF t → AllIntervals P t → t.mem x = true →
      ∃ a b, P a b ∧ a ≤ x ∧ x ≤ b
  | .empty, _, _, _, hmem => by simp [mem] at hmem
  | .node lo hi l r, x, ⟨hlo_hi, _, _, hwfl, hwfr⟩, ⟨hp, hpl, hpr⟩, hmem => by
      simp only [mem] at hmem
      split at hmem
      · exact mem_bounds_of_all hwfl hpl hmem
      · split at hmem
        · exact mem_bounds_of_all hwfr hpr hmem
        · exact ⟨lo, hi, hp, by omega, by omega⟩

theorem mem_lt_of_all_lt {t : Diet} {bound x : Int}
    (hwf : WF t) (hall : AllIntervals (fun _ b => b < bound) t) (hmem : t.mem x = true) :
    x < bound := by
  obtain ⟨a, b, hlt, _, hxb⟩ := mem_bounds_of_all hwf hall hmem
  omega

theorem mem_gt_of_all_gt {t : Diet} {bound x : Int}
    (hwf : WF t) (hall : AllIntervals (fun a _ => bound < a) t) (hmem : t.mem x = true) :
    bound < x := by
  obtain ⟨a, b, hgt, hax, _⟩ := mem_bounds_of_all hwf hall hmem
  omega

/-- Every endpoint of a well-formed interval node is actually a member of that tree. -/
theorem allIntervals_mem_endpoints :
    ∀ {t : Diet}, WF t → AllIntervals (fun a b => t.mem a = true ∧ t.mem b = true) t
  | .empty, _ => trivial
  | .node lo hi l r, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · simp only [mem]
          split
          · omega
          · split
            · omega
            · rfl
        · simp only [mem]
          split
          · omega
          · split
            · omega
            · rfl
      · refine AllIntervals.mono ?_ (allIntervals_mem_endpoints hwfl)
        intro a b ⟨hma, hmb⟩
        have ha_lt : a < lo := mem_lt_of_all_lt hwfl hleft hma
        have hb_lt : b < lo := mem_lt_of_all_lt hwfl hleft hmb
        simp [mem, ha_lt, hb_lt, hma, hmb]
      · refine AllIntervals.mono ?_ (allIntervals_mem_endpoints hwfr)
        intro a b ⟨hma, hmb⟩
        have ha_gt : hi < a := mem_gt_of_all_gt hwfr hright hma
        have hb_gt : hi < b := mem_gt_of_all_gt hwfr hright hmb
        have ha_nlt : ¬(a < lo) := by omega
        have hb_nlt : ¬(b < lo) := by omega
        simp [mem, ha_nlt, hb_nlt, ha_gt, hb_gt, hma, hmb]

theorem AllIntervals.and {P Q : Int → Int → Prop} :
    ∀ {t : Diet}, AllIntervals P t → AllIntervals Q t → AllIntervals (fun a b => P a b ∧ Q a b) t
  | .empty, _, _ => trivial
  | .node _ _ _ _, ⟨hp, hpl, hpr⟩, ⟨hq, hql, hqr⟩ =>
      ⟨⟨hp, hq⟩, AllIntervals.and hpl hql, AllIntervals.and hpr hqr⟩

/-! ## Correctness of `insert` -/

theorem allIntervals_insert {P : Int → Int → Prop} :
    ∀ {t : Diet} {x : Int},
      AllIntervals P t →
      P x x →
      (∀ a b, P a b → P x b) →
      (∀ a b, P a b → P a x) →
      AllIntervals P (t.insert x)
  | .empty, x, _, hxx, _, _ => ⟨hxx, trivial, trivial⟩
  | .node lo hi l r, x, ⟨hp, hpl, hpr⟩, hxx, hleft_ext, hright_ext => by
      simp only [insert]
      split
      · exact ⟨hp, hpl, hpr⟩
      · split
        · split
          · exact ⟨hleft_ext lo hi hp, hpl, hpr⟩
          · exact ⟨hp, allIntervals_insert hpl hxx hleft_ext hright_ext, hpr⟩
        · split
          · exact ⟨hright_ext lo hi hp, hpl, hpr⟩
          · exact ⟨hp, hpl, allIntervals_insert hpr hxx hleft_ext hright_ext⟩

theorem WF_empty : WF .empty := trivial

theorem WF_insert : ∀ {t : Diet} (x : Int), WF t → WF (t.insert x)
  | .empty, x, _ => ⟨by omega, trivial, trivial, trivial, trivial⟩
  | .node lo hi l r, x, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [insert]
      split
      · exact ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩
      · next hnot_in =>
        split
        · next hx_lt =>
          split
          · next hadj =>
            rcases hadj with ⟨hx_eq, hnot_mem⟩
            have hnot_mem' : l.mem x = false := by
              cases hm : l.mem x <;> simp_all
            have hleft_x : AllIntervals (fun _ b => b < x) l := by
              have hends := allIntervals_mem_endpoints hwfl
              refine AllIntervals.mono ?_ (AllIntervals.and hleft hends)
              intro a b ⟨hb_lt, _, hmb⟩
              have hne : b ≠ x := by
                intro heq
                rw [heq] at hmb
                rw [hmb] at hnot_mem'
                contradiction
              omega
            exact ⟨by omega, hleft_x, AllIntervals.mono (fun _ _ h => by omega) hright, hwfl, hwfr⟩
          · exact ⟨hlo_hi,
              allIntervals_insert
                (P := fun _ b => b < lo) hleft hx_lt (fun _ _ h => h) (fun _ _ _ => hx_lt),
              hright, WF_insert x hwfl, hwfr⟩
        · next hx_ge =>
          have hhi_lt_x : hi < x := by omega
          split
          · next hadj =>
            rcases hadj with ⟨hx_eq, hnot_mem⟩
            have hnot_mem' : r.mem x = false := by
              cases hm : r.mem x <;> simp_all
            have hright_x : AllIntervals (fun a _ => x < a) r := by
              have hends := allIntervals_mem_endpoints hwfr
              refine AllIntervals.mono ?_ (AllIntervals.and hright hends)
              intro a b ⟨ha_gt, hma, _⟩
              have hne : a ≠ x := by
                intro heq
                rw [heq] at hma
                rw [hma] at hnot_mem'
                contradiction
              omega
            exact ⟨by omega, AllIntervals.mono (fun _ _ h => by omega) hleft, hright_x, hwfl, hwfr⟩
          · exact ⟨hlo_hi, hleft,
              allIntervals_insert
                (P := fun a _ => hi < a) hright hhi_lt_x (fun _ _ _ => hhi_lt_x) (fun _ _ h => h),
              hwfl, WF_insert x hwfr⟩

theorem mem_empty (x : Int) : Diet.empty.mem x = false := rfl

theorem mem_insert : ∀ {t : Diet} (x y : Int), WF t →
    ((t.insert x).mem y = true ↔ y = x ∨ t.mem y = true)
  | .empty, x, y, _ => by
      simp only [insert, mem]
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
  | .node lo hi l r, x, y, hwf => by
      rcases hwf with ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩
      simp only [insert]
      split
      · next hin =>
        simp only [mem]
        split
        · next hy_lt =>
          constructor
          · intro h; exact Or.inr h
          · intro h
            rcases h with rfl | h
            · omega
            · exact h
        · split
          · next hy_gt =>
            constructor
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
          · next hadj =>
            rcases hadj with ⟨hx_eq, hnot_mem⟩
            have hnot_mem' : l.mem x = false := by
              cases hm : l.mem x <;> simp_all
            simp only [mem]
            by_cases hy_lt_x : y < x
            · have hy_lt_lo : y < lo := by omega
              simp [hy_lt_x, hy_lt_lo]
              omega
            · by_cases hy_eq_x : y = x
              · subst hy_eq_x
                have hnot_hi : ¬(hi < y) := by omega
                simp [hnot_hi]
              · have hy_gt_x : x < y := by omega
                have hy_nlt_lo : ¬(y < lo) := by omega
                simp [hy_lt_x, hy_nlt_lo]
                omega
          · simp only [mem]
            split
            · next hy_lt =>
              rw [mem_insert x y hwfl]
            · split
              · next hy_gt =>
                constructor
                · intro h; exact Or.inr h
                · intro h
                  rcases h with rfl | h
                  · omega
                  · exact h
              · constructor
                · intro _; exact Or.inr rfl
                · intro _; rfl
        · next hx_ge =>
          have hhi_lt_x : hi < x := by omega
          split
          · next hadj =>
            rcases hadj with ⟨hx_eq, hnot_mem⟩
            have hnot_mem' : r.mem x = false := by
              cases hm : r.mem x <;> simp_all
            simp only [mem]
            by_cases hy_lt_lo : y < lo
            · simp [hy_lt_lo]
              omega
            · by_cases hy_gt_x : x < y
              · have hy_gt_hi : hi < y := by omega
                simp [hy_lt_lo, hy_gt_x, hy_gt_hi]
                omega
              · by_cases hy_eq_x : y = x
                · subst hy_eq_x
                  simp [hy_lt_lo]
                · have hy_le_hi : ¬(hi < y) := by omega
                  have hy_nlt_x : ¬(x < y) := by omega
                  simp [hy_lt_lo, hy_le_hi, hy_nlt_x]
          · simp only [mem]
            split
            · next hy_lt =>
              constructor
              · intro h; exact Or.inr h
              · intro h
                rcases h with rfl | h
                · omega
                · exact h
            · split
              · next hy_gt =>
                rw [mem_insert x y hwfr]
              · constructor
                · intro _; exact Or.inr rfl
                · intro _; rfl

/-! ## Correctness of `splitMax` and `delete` -/

theorem splitMax_spec :
    ∀ (lo hi : Int) (l r : Diet),
      WF (Diet.node lo hi l r) →
      let res := splitMax lo hi l r
      res.1 ≤ res.2.1 ∧
      WF res.2.2 ∧
      AllIntervals (fun _ b => b < res.1) res.2.2 ∧
      (∀ P : Int → Int → Prop, AllIntervals P (Diet.node lo hi l r) →
        P res.1 res.2.1 ∧ AllIntervals P res.2.2) ∧
      (∀ y : Int, (Diet.node lo hi l r).mem y = true ↔
        (res.1 ≤ y ∧ y ≤ res.2.1) ∨ res.2.2.mem y = true)
  | lo, hi, l, .empty, ⟨hlo_hi, hleft, _, hwfl, _⟩ => by
      simp only [splitMax]
      refine ⟨hlo_hi, hwfl, hleft, ?_, ?_⟩
      · intro P ⟨hp, hpl, _⟩
        exact ⟨hp, hpl⟩
      · intro y
        simp only [mem]
        split
        · next hy_lt =>
          constructor
          · intro h; exact Or.inr h
          · intro h
            rcases h with ⟨_, _⟩ | h
            · omega
            · exact h
        · split
          · next hy_gt =>
            constructor
            · intro h; contradiction
            · intro h
              rcases h with ⟨_, _⟩ | h
              · omega
              · have hlt := mem_lt_of_all_lt hwfl hleft h
                omega
          · constructor
            · intro _; exact Or.inl ⟨by omega, by omega⟩
            · intro _; rfl
  | lo, hi, l, .node rlo rhi rl rr, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      have ih := splitMax_spec rlo rhi rl rr hwfr
      dsimp only at ih
      rcases ih with ⟨hmlo_mhi, hwf_r', hall_lt_m, hprop, hmem_ih⟩
      simp only [splitMax]
      have hprop_hi := hprop (fun a _ => hi < a) hright
      have hhi_lt_m : hi < (splitMax rlo rhi rl rr).1 := hprop_hi.1
      have hright' : AllIntervals (fun a _ => hi < a) (splitMax rlo rhi rl rr).2.2 := hprop_hi.2
      have hwf_new : WF (.node lo hi l (splitMax rlo rhi rl rr).2.2) :=
        ⟨hlo_hi, hleft, hright', hwfl, hwf_r'⟩
      have hall_new : AllIntervals (fun _ b => b < (splitMax rlo rhi rl rr).1)
          (.node lo hi l (splitMax rlo rhi rl rr).2.2) := by
        refine ⟨by omega, ?_, hall_lt_m⟩
        exact AllIntervals.mono (fun _ _ h => by omega) hleft
      refine ⟨hmlo_mhi, hwf_new, hall_new, ?_, ?_⟩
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

theorem allIntervals_delete {P : Int → Int → Prop}
    (hshrinkL : ∀ a b, P a b → a < b → P (a + 1) b)
    (hshrinkR : ∀ a b, P a b → a < b → P a (b - 1))
    (hsplit : ∀ a b x, P a b → a < x → x < b → P (x + 1) b ∧ P a (x - 1)) :
    ∀ {t : Diet} {x : Int}, WF t → AllIntervals P t → AllIntervals P (t.delete x)
  | .empty, _, _, _ => trivial
  | .node lo hi l r, x, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩, ⟨hp, hpl, hpr⟩ => by
      simp only [delete]
      split
      · exact ⟨hp, allIntervals_delete hshrinkL hshrinkR hsplit hwfl hpl, hpr⟩
      · split
        · exact ⟨hp, hpl, allIntervals_delete hshrinkL hshrinkR hsplit hwfr hpr⟩
        · split
          · cases l with
            | empty => exact hpr
            | node llo lhi ll lr =>
              have hspec := splitMax_spec llo lhi ll lr hwfl
              dsimp only at hspec
              have ⟨hpm, hpl'⟩ := hspec.2.2.2.1 P hpl
              exact ⟨hpm, hpl', hpr⟩
          · split
            · exact ⟨hshrinkL lo hi hp (by omega), hpl, hpr⟩
            · split
              · exact ⟨hshrinkR lo hi hp (by omega), hpl, hpr⟩
              · have ⟨hp1, hp2⟩ := hsplit lo hi x hp (by omega) (by omega)
                exact ⟨hp1, ⟨hp2, hpl, trivial⟩, hpr⟩

theorem WF_delete : ∀ {t : Diet} (x : Int), WF t → WF (t.delete x)
  | .empty, _, _ => trivial
  | .node lo hi l r, x, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [delete]
      split
      · exact ⟨hlo_hi,
          allIntervals_delete (fun _ _ h _ => h) (fun _ _ h _ => by omega)
            (fun _ _ _ h _ _ => ⟨h, by omega⟩) hwfl hleft,
          hright, WF_delete x hwfl, hwfr⟩
      · split
        · exact ⟨hlo_hi, hleft,
            allIntervals_delete (fun _ _ h _ => by omega) (fun _ _ h _ => h)
              (fun _ _ _ h _ _ => ⟨by omega, h⟩) hwfr hright,
            hwfl, WF_delete x hwfr⟩
        · split
          · next hsingle =>
            cases l with
            | empty => exact hwfr
            | node llo lhi ll lr =>
              have hspec := splitMax_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_l', hprop, _⟩
              have ⟨hmhi_lt_lo, _⟩ := hprop (fun _ b => b < lo) hleft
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

theorem mem_delete : ∀ {t : Diet} (x y : Int), WF t →
    ((t.delete x).mem y = true ↔ y ≠ x ∧ t.mem y = true)
  | .empty, x, y, _ => by simp [delete, mem]
  | .node lo hi l r, x, y, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩ => by
      simp only [delete]
      by_cases hx_lt : x < lo
      · simp only [hx_lt, ↓reduceIte, mem]
        by_cases hy_lt : y < lo
        · simp [hy_lt, mem_delete x y hwfl]
        · simp [hy_lt]
          intro _
          omega
      · simp only [hx_lt, ↓reduceIte]
        by_cases hx_gt : hi < x
        · simp only [hx_gt, ↓reduceIte, mem]
          by_cases hy_lt : y < lo
          · simp [hy_lt]
            intro hmem_l
            have := mem_lt_of_all_lt hwfl hleft hmem_l
            omega
          · by_cases hy_gt : hi < y
            · simp [hy_lt, hy_gt, mem_delete x y hwfr]
            · simp [hy_lt, hy_gt]
              omega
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
                · have := mem_gt_of_all_gt hwfr hright hmr
                  omega
              · by_cases hy_gt : x < y
                · simp [hy_lt, hy_gt]
                  omega
                · simp [hy_lt, hy_gt]
                  constructor
                  · intro hmr
                    have := mem_gt_of_all_gt hwfr hright hmr
                    omega
                  · intro hne
                    omega
            | node llo lhi ll lr =>
              have hspec := splitMax_spec llo lhi ll lr hwfl
              dsimp only at hspec
              rcases hspec with ⟨hmlo_mhi, hwf_l', hall_l', hprop, hmem_l_iff⟩
              have hprop_lo := hprop (fun _ b => b < x) hleft
              have hmhi_lt_lo : (splitMax llo lhi ll lr).2.1 < x := hprop_lo.1
              dsimp only
              have hmem_l_y := hmem_l_iff y
              rw [mem_node (lo := (splitMax llo lhi ll lr).1),
                  mem_node (lo := x) (hi := x)]
              by_cases hy_lt_lo : y < x
              · have hy_ne_x : y ≠ x := by omega
                have hnot_r : r.mem y = false := by
                  cases hmr : r.mem y
                  · rfl
                  · have := mem_gt_of_all_gt hwfr hright hmr
                    omega
                simp only [hy_lt_lo, ↓reduceIte]
                rw [hmem_l_y]
                by_cases hy_lt_mlo : y < (splitMax llo lhi ll lr).1
                · simp [hy_lt_mlo, hy_ne_x]
                  omega
                · by_cases hy_gt_mhi : (splitMax llo lhi ll lr).2.1 < y
                  · simp [hy_lt_mlo, hy_gt_mhi, hnot_r, hy_ne_x]
                    cases hl' : (splitMax llo lhi ll lr).2.2.mem y
                    · rfl
                    · have := mem_lt_of_all_lt hwf_l' hall_l' hl'
                      omega
                  · simp [hy_lt_mlo, hy_gt_mhi, hy_ne_x]
                    omega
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
                    · have := mem_gt_of_all_gt hwfr hright hmr
                      omega
                  simp [hy_lt_lo, hy_nlt_mlo, hy_gt_mhi, hnot_r]
          · simp only [hsingle, ↓reduceIte]
            by_cases hx_lo : x = lo
            · subst hx_lo
              simp only [↓reduceIte, mem]
              by_cases hy_lt : y < x
              · have hy_lt1 : y < x + 1 := by omega
                simp [hy_lt, hy_lt1]
                omega
              · by_cases hy_eq : y = x
                · subst hy_eq
                  have hlt1 : y < y + 1 := by omega
                  have hnot_l : l.mem y = false := by
                    cases hml : l.mem y
                    · rfl
                    · have := mem_lt_of_all_lt hwfl hleft hml
                      omega
                  simp [hlt1, hnot_l]
                · have hy_nlt1 : ¬(y < x + 1) := by omega
                  simp [hy_lt, hy_nlt1, hy_eq]
            · simp only [hx_lo, ↓reduceIte]
              by_cases hx_hi : x = hi
              · subst hx_hi
                simp only [↓reduceIte, mem]
                by_cases hy_lt : y < lo
                · simp [hy_lt]
                  omega
                · by_cases hy_eq : y = x
                  · subst hy_eq
                    have hgt1 : y - 1 < y := by omega
                    have hnot_r : r.mem y = false := by
                      cases hmr : r.mem y
                      · rfl
                      · have := mem_gt_of_all_gt hwfr hright hmr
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
                  simp [hy_lt_lo, hy_lt_x1]
                  omega
                · by_cases hy_lt_x : y < x
                  · have hy_lt_x1 : y < x + 1 := by omega
                    have hy_ngt_xm1 : ¬(x - 1 < y) := by omega
                    have hy_ngt_hi : ¬(hi < y) := by omega
                    simp [hy_lt_lo, hy_lt_x1, hy_ngt_xm1, hy_ngt_hi]
                    omega
                  · by_cases hy_eq_x : y = x
                    · subst hy_eq_x
                      have hlt1 : y < y + 1 := by omega
                      have hgt1 : y - 1 < y := by omega
                      simp [hy_lt_lo, hlt1, hgt1]
                    · have hy_nlt_x1 : ¬(y < x + 1) := by omega
                      simp [hy_lt_lo, hy_nlt_x1, hy_eq_x]

theorem WF_fromList (xs : List Int) : WF (fromList xs) := by
  unfold fromList
  suffices ∀ t, WF t → WF (xs.foldl (fun acc x => acc.insert x) t) by
    exact this .empty WF_empty
  induction xs with
  | nil => intro t ht; exact ht
  | cons x rest ih =>
    intro t ht
    exact ih (t.insert x) (WF_insert x ht)

/-! ## Range Query Soundness -/

theorem mem_of_node_range {lo hi : Int} {l r : Diet} {x : Int}
    (hx : lo ≤ x ∧ x ≤ hi) :
    (Diet.node lo hi l r).mem x = true := by
  simp only [mem]
  split
  · omega
  · split
    · omega
    · rfl

theorem containsRange_sound :
    ∀ {t : Diet} {a b : Int}, WF t → a ≤ b → t.containsRange a b = true →
      ∀ x, a ≤ x → x ≤ b → t.mem x = true
  | .empty, _, _, _, _, hcr, _, _, _ => by simp [containsRange] at hcr
  | .node lo hi l r, a, b, ⟨hlo_hi, hleft, hright, hwfl, hwfr⟩, hab, hcr, x, hax, hxb => by
      simp only [containsRange] at hcr
      split at hcr
      · next hb_lt =>
        have hmem_l := containsRange_sound hwfl hab hcr x hax hxb
        have hx_lt : x < lo := by omega
        simp [mem, hx_lt, hmem_l]
      · split at hcr
        · next ha_gt =>
          have hmem_r := containsRange_sound hwfr hab hcr x hax hxb
          have hx_nlt : ¬(x < lo) := by omega
          have hx_gt : hi < x := by omega
          simp [mem, hx_nlt, hx_gt, hmem_r]
        · simp only [decide_eq_true_eq] at hcr
          exact mem_of_node_range ⟨by omega, by omega⟩

/-! ## Basic Sanity Tests (all passing!) -/

#guard (fromList [1, 2, 3, 4, 5]).toIntervals == [(1, 5)]
#guard (fromList [5, 4, 3, 2, 1]).toIntervals == [(1, 5)]
#guard (fromList [1, 2, 3, 4, 5]).containsRange 1 5 == true
#guard ((fromList [1, 2, 3, 4, 5]).delete 3).toIntervals == [(1, 2), (4, 5)]

end Diet
end DietV1
