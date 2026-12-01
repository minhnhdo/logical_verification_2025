/- Copyright © 2018–2025 Anne Baanen, Alexander Bentkamp, Jasmin Blanchette,
Xavier Généreux, Johannes Hölzl, and Jannis Limperg. See `LICENSE.txt`. -/

import LoVe.LoVe09_OperationalSemantics_ExerciseSheet
import LoVe.LoVe10_HoareLogic_Demo


/- # LoVe Homework 10 (10 points + 1 bonus point): Hoare Logic

Replace the placeholders (e.g., `:= sorry`) with your solutions. -/


set_option autoImplicit false
set_option tactic.hygienic false

namespace LoVe


/- ## Question 1 (5 points): Factorial

The following WHILE program is intended to compute the factorial of `n₀`, leaving
the result in `r`. -/

def FACT : Stmt :=
  Stmt.assign "i" (fun _ ↦ 0);
  Stmt.assign "r" (fun _ ↦ 1);
  Stmt.whileDo (fun s ↦ s "i" ≠ s "n")
    (Stmt.assign "i" (fun s ↦ s "i" + 1);
     Stmt.assign "r" (fun s ↦ s "r" * s "i"))

/- Recall the definition of the `fact` function: -/

#print fact

/- Let us register its recursive equations as simplification rules to
strengthen the simplifier and `aesop`, using some new Lean syntax: -/

attribute [simp] fact

/- Prove the correctness of `FACT` using `vcg`.

Hint: Remember to strengthen the loop invariant with `s "n" = n₀` to
capture the fact that the variable `n` does not change. -/

theorem FACT_correct (n₀ : ℕ) :
    {* fun s ↦ s "n" = n₀ *} (FACT) {* fun s ↦ s "r" = fact n₀ *} :=
  show {* fun s ↦ s "n" = n₀ *}
    (Stmt.assign "i" (fun _ ↦ 0);
     Stmt.assign "r" (fun _ ↦ 1);
     Stmt.invWhileDo
      (fun s ↦ s "n" = n₀ ∧ s "r" = fact (s "i"))
      (fun s ↦ s "i" ≠ s "n")
      (Stmt.assign "i" (fun s ↦ s "i" + 1);
       Stmt.assign "r" (fun s ↦ s "r" * s "i")))
    {* fun s ↦ s "r" = fact n₀ *} from
  by
    vcg
    { simp
      intro s hn hr hne
      apply And.intro
      { exact hn }
      { have hpos : s "i" + 1 > 0 := by apply Nat.succ_pos
        rw [mul_comm, mul_left_cancel_iff_of_pos hpos]
        exact hr }}
    { aesop }
    { aesop }


/- ## Question 2 (5 points + 1 bonus point):
## Hoare Logic for the Guarded Command Language

Recall the definition of GCL from exercise 9: -/

namespace GCL

#check Stmt
#check BigStep

/- The definition of Hoare triples for partial correctness is unsurprising: -/

def PartialHoare (P : State → Prop) (S : Stmt) (Q : State → Prop) : Prop :=
  ∀s t, P s → (S, s) ⟹ t → Q t

macro (priority := high) "{*" P:term " *} " "(" S:term ")" " {* " Q:term " *}" :
  term =>
  `(PartialHoare $P $S $Q)

namespace PartialHoare

/- 2.1 (5 points). Prove the following Hoare rules: -/

theorem consequence {P P' Q Q' S} (h : {* P *} (S) {* Q *})
      (hp : ∀s, P' s → P s) (hq : ∀s, Q s → Q' s) :
    {* P' *} (S) {* Q' *} :=
  by
    intro _ _ hp' _
    have hp := hp s hp'
    apply hq
    apply h s <;> assumption

theorem assign_intro {P x a} :
    {* fun s ↦ P (s[x ↦ a s]) *} (Stmt.assign x a) {* P *} :=
  by
    intro _ _ _ hstep
    cases hstep
    assumption

theorem assert_intro {P Q : State → Prop} :
    {* fun s ↦ Q s → P s *} (Stmt.assert Q) {* P *} :=
  by
    intro _ _ hpre hstep
    cases hstep
    apply hpre
    assumption

theorem seq_intro {P Q R S T}
      (hS : {* P *} (S) {* Q *}) (hT : {* Q *} (T) {* R *}) :
    {* P *} (Stmt.seq S T) {* R *} :=
  by
    intro s _ _ hstep
    cases hstep with
    | seq _ _ _ s' =>
      apply hT s'
      { apply hS s s' <;> assumption }
      { assumption }

theorem choice_intro {P Q Ss}
      (h : ∀i (hi : i < List.length Ss), {* P *} (Ss[i]'hi) {* Q *}) :
    {* P *} (Stmt.choice Ss) {* Q *} :=
  by
    intro s _ _ hstep
    cases hstep with
    | choice _ _ _ i hless =>
      apply h i hless s <;> assumption

/- 2.2 (1 bonus point). Prove the rule for `loop`. Notice the similarity with
the rule for `while` in the WHILE language. -/

theorem loop_intro {P S} (h : {* P *} (S) {* P *}) :
    {* P *} (Stmt.loop S) {* P *} :=
  by
    intro s _ hpre hstep
    generalize ls_eq : (Stmt.loop S, s) = Ss
    rw [ls_eq] at hstep
    induction hstep generalizing s with
    | assign => cases ls_eq
    | assert => cases ls_eq
    | seq => cases ls_eq
    | choice => cases ls_eq
    | no_loop =>
      cases ls_eq
      exact hpre
    | loop _ s₁ s₂ _ hbody _ _ ih_rest =>
      cases ls_eq
      apply ih_rest s₂
      { exact h s₁ s₂ hpre hbody }
      { rfl }

end PartialHoare

end GCL

end LoVe
