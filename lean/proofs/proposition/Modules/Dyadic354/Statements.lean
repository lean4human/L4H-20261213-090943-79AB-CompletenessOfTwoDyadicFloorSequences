/-
Erdős Problem 354(i): Strong Completeness of Two Dyadic Floor Sequences
https://github.com/Andrewyzzz/erdos354

Copyright 2026 Yingzhe Yu and Kani Chen.

This work was developed with assistance from ChatGPT and OpenAI Codex, using GPT-6 (Astra).
The scope of the mathematical and formalization assistance is described in CREDITS.md.

Our software contributions are licensed under the Apache License, Version 2.0.
Our manuscripts and explanatory prose are licensed under Creative Commons
Attribution 4.0 International. LICENSING.md defines the component scope;
LICENSE and LICENSE-CC-BY-4.0 contain the complete license texts.

This project includes definitions adapted or extracted from
google-deepmind/formal-conjectures:
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

The upstream revision is a748dd915c908b21c4d864abf239f61049fa9d96.
The original license is preserved in formalization/LICENSE.upstream.
formalization/UPSTREAM.md identifies the source files and local adaptations.

This notice records attribution and does not modify the applicable licenses.
Source revision c735d9389a79a2aa20fc04103d8890dd330b531e.
-/
/-
Definitions adapted from The Formal Conjectures Authors, copyright 2025,
Apache-2.0. See UPSTREAM.md and LICENSE.upstream.
Reference commit a748dd915c908b21c4d864abf239f61049fa9d96.
Only definitions are reproduced; no upstream conjecture theorem is imported.
-/
import Dyadic354.Basic
import Mathlib.NumberTheory.Real.Irrational

namespace Dyadic354

noncomputable def floorMultiples (a γ : ℝ) (n : ℕ) : ℤ := ⌊γ ^ n * a⌋

noncomputable def interleave (a b γ : ℝ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then floorMultiples a γ (n / 2)
  else floorMultiples b γ (n / 2)

/-- The definition of IsAddCompleteNatSeq' at the pinned upstream revision. -/
def IndexedComplete (w : ℕ → ℤ) : Prop :=
  ∀ᶠ k in Filter.atTop, IsSubsetSum w k

/-- The right-hand side of the pinned upstream part (i), without answer wrappers. -/
def PartI : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → Irrational (α / β) →
    IndexedComplete (interleave α β 2)

def SetComplete (A : Set ℤ) : Prop :=
  ∀ᶠ k in Filter.atTop, ∃ s : Finset ℤ, (s : Set ℤ) ⊆ A ∧ k = ∑ x ∈ s, x

def SetStronglyComplete (A : Set ℤ) : Prop :=
  ∀ B : Set ℤ, B.Finite → SetComplete (A \ B)

noncomputable def dyadicValueSet (α β : ℝ) : Set ℤ :=
  Set.range (interleave α β 2) \ {0}

/-- The manuscript's stronger set statement, with arbitrary finite value deletions. -/
def StrongCompleteness : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → Irrational (α / β) →
    SetStronglyComplete (dyadicValueSet α β)

theorem indexedComplete_iff (w : ℕ → ℤ) :
    IndexedComplete w ↔ ∃ N : ℤ, ∀ k ≥ N, ∃ s : Finset ℕ, k = ∑ i ∈ s, w i := by
  exact Filter.eventually_atTop

end Dyadic354
