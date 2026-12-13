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
import Dyadic354.UnitMesh
import Dyadic354.BlockLength

namespace Dyadic354.LowGap

open FloorSequence FloorDescent

/-- Low old cyclic gap plus a qualifying block yields actual indexed
completeness, not just a full residue set in one modulus. -/
theorem long_block_complete (α β : ℝ) (n ℓ : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hℓ : 0 < ℓ)
    (hzero : ∀ i, i + 1 < ℓ → ExactBlock.digits α β (n + i) = (false, false))
    (hevent : ExactBlock.IsEvent α β (n + ℓ))
    (hK : InitialMesh.threshold (pCoord α β n) (qCoord α β n) ≤ (2 : ℤ) ^ ℓ)
    (hlow : gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 ≤ 1) :
    IndexedComplete (interleave α β 2) := by
  let r := n + ℓ + 3
  obtain ⟨W, hW, hsub, hgap, hspan⟩ := long_block_mesh α β n ℓ hb0 hba0 hab0
    hℓ hzero hevent hK
  have hsub' : W ⊆ PermanentMesh.prefixSums (PairReindex.sortedTail α β r) (2 * r) := by
    change W ⊆ PermanentMesh.prefixSums (fun j => interleave α β 2 (PairReindex.swapAfter r j)) (2 * r)
    rw [PairReindex.prefixSums_reindex]
    exact hsub
  have hnext : PairReindex.sortedTail α β r (2 * r) ≤ Mesh.span W hW := by
    have he := PairReindex.sortedTail_even α β r 0
    simp only [Nat.mul_zero, Nat.add_zero] at he
    rw [he]
    exact hspan
  have hcomplete := UnitMesh.unit_mesh_complete (PairReindex.sortedTail α β r) (2 * r)
    W hW hsub' (by omega) hnext
    (PairReindex.sortedTail_positive α β r hb0 hba0 hab0)
    (PairReindex.sortedTail_doubling α β r hb0 hba0 hab0)
  exact (PairReindex.indexedComplete_reindex_iff (interleave α β 2) r).mp hcomplete

theorem next_event_length_complete (α β : ℝ) (n m : ℕ)
    (hb0 : 0 < term β 0) (hba0 : term β 0 < term α 0) (hab0 : term α 0 < 2 * term β 0)
    (hnm : n < m) (hno : ∀ t, n < t → t < m → ¬ ExactBlock.IsEvent α β t)
    (hm : ExactBlock.IsEvent α β m) (hlen : 2 * n + BlockLength.growthConstant α ≤ m - n)
    (hlow : gapAt α β n (normalized_bounds α β hb0 hba0 hab0 n).1 ≤ 1) :
    IndexedComplete (interleave α β 2) := by
  have he : n + (m - n) = m := Nat.add_sub_of_le (le_of_lt hnm)
  exact long_block_complete α β n (m - n) hb0 hba0 hab0 (by omega)
    (ExactBlock.no_events_zero_digits α β n m hno) (by rwa [he])
    (BlockLength.threshold_of_length α β n (m - n) hb0 hba0 hab0 hlen) hlow

end Dyadic354.LowGap
