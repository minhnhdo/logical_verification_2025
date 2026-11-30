/- Copyright © 2018–2025 Anne Baanen, Alexander Bentkamp, Jasmin Blanchette,
Xavier Généreux, Johannes Hölzl, and Jannis Limperg. See `LICENSE.txt`. -/

import LoVe.LoVe10_HoareLogic_Demo


/- # LoVe Exercise 10: Hoare Logic

Replace the placeholders (e.g., `:= sorry`) with your solutions. -/


set_option autoImplicit false
set_option tactic.hygienic false

namespace LoVe


/- ## Question 1: Program Verification

1.1. The following WHILE program takes two numbers `a` and `b` and increments
`b` until it reaches `a`: -/

def COUNT_UP : Stmt :=
  Stmt.whileDo (fun s ↦ s "b" ≠ s "a")
    (Stmt.assign "b" (fun s ↦ s "b" + 1))

/- Prove the following Hoare triple. The main difficulty is to figure out which
invariant to use for the while loop. The invariant should capture both the work
that has been done already (the intermediate result) and the work that remains
to be done. Use a `show` command to annotate the program with a loop invariant.

Hint: If a variable `x` does not change in a program, it might be useful to
record this in the invariant, by adding a conjunct `s "x" = x₀`. -/

theorem COUNT_UP_correct (a₀ : ℕ) :
    {* fun s ↦ s "a" = a₀ *} (COUNT_UP) {* fun s ↦ s "a" = a₀ ∧ s "b" = a₀ *} :=
  show {* fun s ↦ s "a" = a₀ *}
    (Stmt.invWhileDo
      (fun s ↦ s "a" = a₀)
      (fun s ↦ s "b" ≠ s "a")
      (Stmt.assign "b" (fun s ↦ s "b" + 1)))
    {* fun s ↦ s "a" = a₀ ∧ s "b" = a₀ *} from
  by
    vcg <;> aesop

/- 1.2. What happens if the program is run with `b > a`? How is this captured
by the Hoare triple? -/

-- enter your solution here

/- 1.3. The following WHILE program is intended to compute the Gaussian sum up
to `n`, leaving the result in `r`. -/

def GAUSS (N : ℕ) : Stmt :=
  Stmt.assign "r" (fun _ ↦ 0);
  Stmt.assign "n" (fun _ ↦ 0);
  Stmt.whileDo (fun s ↦ s "n" ≠ N)
    (Stmt.assign "n" (fun s ↦ s "n" + 1);
     Stmt.assign "r" (fun s ↦ s "r" + s "n"))

/- Here is a functional implementation of the same function: -/

def sumUpTo : ℕ → ℕ
  | 0     => 0
  | n + 1 => n + 1 + sumUpTo n

/- Invoke `vcg` on `GAUSS` using a suitable loop invariant and prove the
emerging verification conditions. -/

theorem GAUSS_correct (N : ℕ) :
    {* fun _ ↦ True *} (GAUSS N) {* fun s ↦ s "r" = sumUpTo N *} :=
  show {* fun s ↦ True *}
    (Stmt.assign "r" (fun _ ↦ 0);
     Stmt.assign "n" (fun _ ↦ 0);
     Stmt.invWhileDo
      (fun s ↦ s "r" = sumUpTo (s "n"))
      (fun s ↦ s "n" ≠ N)
      (Stmt.assign "n" (fun s ↦ s "n" + 1);
       Stmt.assign "r" (fun s ↦ s "r" + s "n")))
    {* fun s ↦ s "r" = sumUpTo N *} from
  by
    vcg
    { simp [sumUpTo]
      intros
      show s "r" + (s "n" + 1) = s "n" + 1 + sumUpTo (s "n")
      rw [add_comm, add_left_cancel_iff]
      assumption }
    { aesop }
    { aesop }

/- 1.4 (**optional**). The following program `MUL` is intended to compute the
product of `n` and `m`, leaving the result in `r`. Invoke `vcg` on `MUL` using a
suitable loop invariant and prove the emerging verification conditions. -/

def MUL : Stmt :=
  Stmt.assign "r" (fun _ ↦ 0);
  Stmt.whileDo (fun s ↦ s "n" ≠ 0)
    (Stmt.assign "r" (fun s ↦ s "r" + s "m");
     Stmt.assign "n" (fun s ↦ s "n" - 1))

theorem MUL_correct (n₀ m₀ : ℕ) :
    {* fun s ↦ s "n" = n₀ ∧ s "m" = m₀ *} (MUL) {* fun s ↦ s "r" = n₀ * m₀ *} :=
  show {* fun s ↦ s "n" = n₀ ∧ s "m" = m₀ *}
    (Stmt.assign "r" (fun _ ↦ 0);
     Stmt.invWhileDo
      (fun s ↦ s "m" = m₀ ∧ s "r" + s "n" * m₀ = n₀ * m₀)
      (fun s ↦ s "n" ≠ 0)
      (Stmt.assign "r" (fun s ↦ s "r" + s "m");
       Stmt.assign "n" (fun s ↦ s "n" - 1)))
    {* fun s ↦ s "r" = n₀ * m₀ *} from
  by
    vcg
    { simp
      intro _ hm ih hne
      apply And.intro
      { assumption }
      { show s "r" + s "m" + (s "n" - 1) * m₀ = n₀ * m₀
        calc s "r" + s "m" + (s "n" - 1) * m₀ = s "r" + m₀ + (s "n" - 1) * m₀ := by rw [hm]
          _ = s "r" + ((s "n" - 1) * m₀ + m₀) := by rw [add_assoc, add_comm m₀]
          _ = s "r" + ((s "n" - 1 + 1) * m₀) := by rw [add_one_mul]
          _ = s "r" + s "n" * m₀ := by
            rw [Nat.sub_one_add_one_eq_of_pos]
            exact pos_of_ne_zero hne
        exact ih }}
    { aesop }
    { aesop }


/- ## Question 2: Hoare Triples for Total Correctness

The following definition captures Hoare triples for total correctness for
deterministic languages: -/

def TotalHoare (P : State → Prop) (S : Stmt) (Q : State → Prop) : Prop :=
  ∀s, P s → ∃t, (S, s) ⟹ t ∧ Q t

macro "[*" P:term " *] " "(" S:term ")" " [* " Q:term " *]" : term =>
  `(TotalHoare $P $S $Q)

namespace TotalHoare

/- 2.1. Prove the consequence rule. -/

theorem consequence {P P' Q Q' S}
      (hS : [* P *] (S) [* Q *]) (hP : ∀s, P' s → P s) (hQ : ∀s, Q s → Q' s) :
    [* P' *] (S) [* Q' *] :=
  by
    intro s hP'
    have hpre := hP s hP'
    have ⟨t, step, hpost⟩ := hS s hpre
    apply Exists.intro t
    exact And.intro step (hQ t hpost)

/- 2.2. Prove the rule for `skip`. -/

theorem skip_intro {P} :
    [* P *] (Stmt.skip) [* P *] :=
  by
    intro s hP
    apply Exists.intro s
    apply And.intro
    { apply BigStep.skip }
    { assumption }

/- 2.3. Prove the rule for `assign`. -/

theorem assign_intro {P x a} :
    [* fun s ↦ P (s[x ↦ a s]) *] (Stmt.assign x a) [* P *] :=
  by
    intro s hP
    apply Exists.intro (s[x ↦ a s])
    apply And.intro
    { apply BigStep.assign }
    { assumption }

/- 2.4. Prove the rule for `seq`. -/

theorem seq_intro {P Q R S T} (hS : [* P *] (S) [* Q *])
      (hT : [* Q *] (T) [* R *]) :
    [* P *] (S; T) [* R *] :=
  by
    intro s hP
    have ⟨t, step₁, hQ⟩ := hS s hP
    have ⟨u, step₂, hR⟩ := hT t hQ
    apply Exists.intro u
    apply And.intro
    { exact BigStep.seq S T s t u step₁ step₂ }
    { exact hR }

/- 2.5. Complete the proof of the rule for `if`–`then`–`else`.

Hint: The proof requires a case distinction on the truth value of `B s`. -/

theorem if_intro {B P Q S T}
      (hS : [* fun s ↦ P s ∧ B s *] (S) [* Q *])
      (hT : [* fun s ↦ P s ∧ ¬ B s *] (T) [* Q *]) :
    [* P *] (Stmt.ifThenElse B S T) [* Q *] :=
  by
    intro s _
    by_cases B s
    { have ⟨t, _, _⟩ := hS s
        (by
          simp
          apply And.intro <;> assumption)
      apply Exists.intro t
      apply And.intro
      { apply BigStep.if_true <;> assumption }
      { assumption }}
    { have ⟨t, _, _⟩ := hT s
        (by
          simp
          apply And.intro <;> assumption)
      apply Exists.intro t
      apply And.intro
      { apply BigStep.if_false <;> assumption }
      { assumption }}

/- 2.6 (**optional**). Try to prove the rule for `while`.

The rule is parameterized by a loop invariant `I` and by a variant `V` that
decreases with each iteration of the loop body.

Before we prove the desired theorem, we introduce an auxiliary theorem. Its
proof requires induction by pattern matching and recursion. When using
`var_while_intro_aux` as induction hypothesis we recommend to do it directly
after proving that the argument is less than `v₀`:

    have ih : ∃u, (Stmt.whileDo B S, t) ⟹ u ∧ I u ∧ ¬ B u :=
      have _ : V t < v₀ :=
        …
      var_while_intro_aux I V h_inv (V t) …

Similarly to `if`--`then`--`else`, the proof requires a case distinction on the
truth value of `B s`. -/

theorem var_while_intro_aux {B} (I : State → Prop) (V : State → ℕ) {S}
    (h_inv : ∀v₀,
       [* fun s ↦ I s ∧ B s ∧ V s = v₀ *] (S) [* fun s ↦ I s ∧ V s < v₀ *]) :
    ∀v₀ s, V s = v₀ → I s → ∃t, (Stmt.whileDo B S, s) ⟹ t ∧ I t ∧ ¬ B t
  | v₀, s, V_eq, hs =>
    by
      by_cases hcond : B s
      { have ⟨t, step, hI, V_lt⟩ := h_inv v₀ s
          (by
            simp
            (repeat' apply And.intro) <;> assumption)
        have ⟨u, hrest, hI, hnot⟩ : ∃u, (Stmt.whileDo B S, t) ⟹ u ∧ I u ∧ ¬ B u :=
          by
            apply var_while_intro_aux I V h_inv (V t)
            { rfl }
            { exact hI }
        apply Exists.intro u
        repeat' apply And.intro
        { exact BigStep.while_true (hcond := hcond) (hbody := step) (hrest := hrest) }
        { exact hI }
        { exact hnot }}
      { apply Exists.intro s
        repeat' apply And.intro
        { apply BigStep.while_false
          assumption }
        { assumption }
        { assumption }}

theorem var_while_intro {B} (I : State → Prop) (V : State → ℕ) {S}
    (hinv : ∀v₀,
       [* fun s ↦ I s ∧ B s ∧ V s = v₀ *] (S) [* fun s ↦ I s ∧ V s < v₀ *]) :
    [* I *] (Stmt.whileDo B S) [* fun s ↦ I s ∧ ¬ B s *] :=
  by
    intro s hI
    show ∃t, (Stmt.whileDo B S, s) ⟹ t ∧ I t ∧ ¬ B t
    apply var_while_intro_aux I V hinv (V s)
    { rfl }
    { exact hI }

end TotalHoare

end LoVe
