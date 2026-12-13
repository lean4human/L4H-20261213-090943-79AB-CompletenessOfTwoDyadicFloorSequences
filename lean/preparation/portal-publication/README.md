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

## Source attribution

Authors: Ronald L. Graham

Location: Graham (1971), Printed p. 36, Problem 12, first question on base two.

Graham posed the question in 1971. Yingzhe Yu and Kani Chen proved the full indexed statement in 2026 and obtained strong completeness of the set of nonzero values under finite deletions.

Previous manuscript commit: `c64a63e23a8d027ef1df1d52c9bd25e9262e0785`

## 中文题名

Erdős 第 354 题第一问（两个二倍增长取整序列的完备性）

## 中文题面

把序列 $\bigl(\lfloor 2^n\alpha\rfloor\bigr)_{n\ge 0}$ 和 $\bigl(\lfloor 2^n\beta\rfloor\bigr)_{n\ge 0}$ 交错排列。对每一对满足假设的参数，所得序列都完备吗？也就是说，每个充分大的整数 $m$ 是否都能写成
$$
m=\sum_{i\in I}\lfloor 2^i\alpha\rfloor+\sum_{j\in J}\lfloor 2^j\beta\rfloor
$$
其中 $I,J\subseteq\mathbb{N}$ 是有限集合？

## 中文假设

$\alpha$ 和 $\beta$ 为正实数，且 $\alpha/\beta$ 为无理数。指数取遍 $\mathbb{N}=\{0,1,2,\ldots\}$。每次求和时，每个位置至多选一次，数值相同的不同位置可以分别选取。

## 中文来源说明

Ronald L. Graham，《On Sums of Integers Taken from a Fixed Sequence》，华盛顿州立大学数论会议论文集（1971），第 22–40 页，第 36 页第 12 题第一问。
