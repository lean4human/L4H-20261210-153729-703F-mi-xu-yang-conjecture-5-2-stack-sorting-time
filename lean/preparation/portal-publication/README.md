# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mi–Xu–Yang Conjecture 5.2 on the sorting time of a partially restricted stack machine

## Original statement

    Let $S_n$ be the permutations of $\{1,\ldots,n\}$. Let $m_{s\circ t}(\pi)$ be the least nonnegative integer $j$ for which $(s\circ t)^j(\pi)=12\cdots n$, where one application of $s\circ t$ applies $t$ first and then $s$.
    
    For every integer $n\ge 3$ and every $\pi\in S_n$, is $m_{s\circ t}(\pi)=2n-5$ equivalent to $\pi=2\,\sigma\,1\,n$, where $\sigma$ is a permutation of $\{3,\ldots,n-1\}$ that avoids $213$? The middle word $\sigma$ is empty when $n=3$.

## Source or original work

    Jared Mi, Jeffrey Xu, and Jason Yang. Partially Restricted Stacks as Functions. Enumerative Combinatorics and Applications 5(3), Article #S2R22, 2025. DOI 10.54550/eca2025v5s3r22. §5, Conjecture 5.2, p. 7.

## Definitions and assumptions

    Read each stack from top to bottom. A word contains a pattern if it has a subsequence with the same relative order. It avoids the pattern if no such subsequence exists. Both maps start with an empty stack and read the input from left to right. Push the next entry if the resulting stack is allowed. Otherwise, pop the top entry to the output and retry the same input entry. Once the input is exhausted, pop the remaining stack to the output.
    
    For West’s map $s$, the stack must avoid $21$. For $t=s_{(\{12,21\},1)}$, the stack may contain at most one of the two distinct patterns $12$ and $21$.
