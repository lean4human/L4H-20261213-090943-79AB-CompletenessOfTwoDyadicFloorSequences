# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 354 (i) — Completeness of two dyadic floor sequences

## Original statement

    Interleave the two sequences $\bigl(\lfloor 2^n\alpha\rfloor\bigr)_{n\ge 0}$ and $\bigl(\lfloor 2^n\beta\rfloor\bigr)_{n\ge 0}$. Is the resulting sequence complete for every pair of parameters satisfying the assumptions? In other words, can every sufficiently large integer $m$ be written as
    $$
    m=\sum_{i\in I}\lfloor 2^i\alpha\rfloor+\sum_{j\in J}\lfloor 2^j\beta\rfloor
    $$
    for some finite sets $I,J\subseteq\mathbb{N}$?

## Source or original work

    Ronald L. Graham, On Sums of Integers Taken from a Fixed Sequence, Proceedings of the Washington State University Conference on Number Theory (1971), 22–40, p. 36, Problem 12, first question.

## Definitions and assumptions

    The parameters $\alpha$ and $\beta$ are positive real numbers, and $\alpha/\beta$ is irrational. The exponents range over $\mathbb{N}=\{0,1,2,\ldots\}$. Each sequence position may be used at most once in a sum. Positions with equal values may be used separately.
