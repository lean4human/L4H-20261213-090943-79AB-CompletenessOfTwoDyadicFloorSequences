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
import Dyadic354.FECounting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Dyadic354.CyclicBoundary

variable {G : Type*} [AddCommGroup G] [Fintype G]

def missing [DecidableEq G] (S : Finset G) (x : G) : ℤ := if x ∈ S then 0 else 1

def variation (f : G → ℤ) (t : G) : ℤ := ∑ x, |f (x + t) - f x|

def exits [DecidableEq G] (S : Finset G) (t : G) : Finset G :=
  Finset.univ.filter (fun x => x ∈ S ∧ x + t ∉ S)

theorem sum_shift (f : G → ℤ) (t : G) : (∑ x, f (x + t)) = ∑ x, f x := by
  apply Fintype.sum_bijective (fun x => x + t)
    ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - t, by simp⟩⟩
  intro x
  rfl

theorem variation_nonneg (f : G → ℤ) (t : G) : 0 ≤ variation f t :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem variation_zero (f : G → ℤ) : variation f 0 = 0 := by simp [variation]

theorem variation_neg (f : G → ℤ) (t : G) : variation f (-t) = variation f t := by
  have h := sum_shift (fun x => |f (x + -t) - f x|) t
  unfold variation
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  simp only [add_neg_cancel_right, abs_sub_comm]

theorem variation_add_le (f : G → ℤ) (s t : G) :
    variation f (s + t) ≤ variation f s + variation f t := by
  calc
    _ ≤ ∑ x, (|f ((x + t) + s) - f (x + t)| + |f (x + t) - f x|) := by
      apply Finset.sum_le_sum
      intro x _
      have he : x + (s + t) = (x + t) + s := by abel
      rw [he]
      exact abs_sub_le _ _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_shift (fun x => |f (x + s) - f x|) t]
      rfl

omit [AddCommGroup G] [Fintype G] in
theorem missing_bounds [DecidableEq G] (S : Finset G) (x : G) : 0 ≤ missing S x ∧ missing S x ≤ 1 := by
  unfold missing
  split_ifs <;> omega

/-- Variation counts twice the represented-to-missing transitions. -/
theorem variation_missing [DecidableEq G] (S : Finset G) (t : G) :
    variation (missing S) t = 2 * (exits S t).card := by
  have hp (x : G) : |missing S (x + t) - missing S x| =
      2 * (if x ∈ S ∧ x + t ∉ S then (1 : ℤ) else 0) -
        (missing S (x + t) - missing S x) := by
    by_cases hx : x ∈ S <;> by_cases ht : x + t ∈ S <;> simp [missing, hx, ht]
  unfold variation
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_shift]
  simp only [sub_self, sub_zero]
  congr 1
  simp [exits]

theorem variation_double (f : G → ℤ) (t : G) : variation f (t + t) ≤ 2 * variation f t := by
  have h := variation_add_le f t t
  omega

theorem variation_shift (f : G → ℤ) (s t : G) :
    variation (fun x => f (x + s)) t = variation f t := by
  have h := sum_shift (fun x => |f (x + t) - f x|) s
  calc
    _ = ∑ x, |f ((x + s) + t) - f (x + s)| := by
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      abel
    _ = _ := h

/-- Translating the unit-boundary word costs at most twice the corresponding
translation of the original word. -/
theorem variation_boundary_le (f : G → ℤ) (s t : G) :
    variation (fun x => |f (x + s) - f x|) t ≤ 2 * variation f t := by
  calc
    _ ≤ ∑ x, (|f ((x + s) + t) - f (x + s)| + |f (x + t) - f x|) := by
      apply Finset.sum_le_sum
      intro x _
      have h := abs_abs_sub_abs_le_abs_sub (f ((x + t) + s) - f (x + t)) (f (x + s) - f x)
      have he : (x + t) + s = (x + s) + t := by abel
      rw [he] at h
      change abs (abs (f ((x + t) + s) - f (x + t)) - abs (f (x + s) - f x)) ≤ _
      rw [he]
      apply le_trans h
      have he' : f ((x + s) + t) - f (x + t) - (f (x + s) - f x) =
          (f ((x + s) + t) - f (x + s)) - (f (x + t) - f x) := by ring
      rw [he']
      exact abs_sub _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_shift (fun x => |f (x + t) - f x|) s]
      unfold variation
      ring

end Dyadic354.CyclicBoundary
