# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can weight-isometric stabilizer codes be locally unitarily equivalent and locally Clifford inequivalent?

## Original statement

    Do there exist two stabilizer codes on the same number $n\ge 1$ of qubits whose additive label codes $C$ and $D$ admit a Hamming-weight-preserving additive bijection $f\colon C\to D$, whose codespaces are equivalent under a product of single-qubit unitaries composed with a qubit permutation, and whose label codes are inequivalent under all monomial maps?
    
    The universal alternative asserts that whenever a weight-isometric pair of stabilizer codes has locally unitarily equivalent codespaces up to permutation, some monomial map sends $C$ onto $D$. This map may induce any isometry between the two label codes.

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, version one, page eleven, the general part of Question Five dot Four.

## Definitions and assumptions

    Use the Pauli label alphabet $A=\mathbb F_2^2$. The additive codes $C,D\le A^n$ are self-orthogonal for
    $$
    \langle u,v\rangle=\sum_{i=1}^{n}(a_i b_i'-a_i' b_i),\qquad u_i=(a_i,b_i),\quad v_i=(a_i',b_i').
    $$
    Hamming weight is $\operatorname{wt}(u)=\#\{i:u_i\ne 0\}$. Weight preservation means $\operatorname{wt}(f(u))=\operatorname{wt}(u)$ for every $u\in C$.
    
    For a label $(a,b)$ use $P(a,b)=\mathrm{i}^{ab}X^a Z^b$ with the standard single-qubit Pauli matrices $X$ and $Z$. A stabilizer above $C$ consists of the signed tensor Pauli words $\varepsilon_C(c)\bigotimes_i P(c_i)$ for $c\in C$, with $\varepsilon_C(c)\in\{1,-1\}$. Choose the signs so that the joint positive-one eigenspace is nonzero. Make the same choice for $D$. Local-unitary equivalence means that some $U_1\otimes\cdots\otimes U_n$ with each $U_i\in\mathrm U(2)$, composed with a qubit permutation, maps one whole joint eigenspace onto the other.
    
    A monomial map has the form $u\mapsto(\tau_i(u_{\pi^{-1}(i)}))_{i=1}^n$ with $\pi\in S_n$ and each $\tau_i\in\operatorname{Sp}(2,2)=\operatorname{GL}(2,2)$. This is the label action of local Cliffords with permutations. Pauli conjugations can implement changes of stabilizer signs. The length and stabilizer dimension are arbitrary, and identically zero label coordinates are allowed.
