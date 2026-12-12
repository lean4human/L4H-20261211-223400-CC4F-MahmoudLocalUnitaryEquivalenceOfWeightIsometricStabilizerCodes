# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can weight-isometric stabilizer codes be locally unitarily equivalent and locally Clifford inequivalent?

## Original statement

    Do there exist two stabilizer codes on the same number $n\ge 1$ of qubits whose additive label codes $C$ and $D$ admit a Hamming-weight-preserving additive bijection $f\colon C\to D$, whose codespaces are equivalent under a product of single-qubit unitaries composed with a qubit permutation, and whose label codes are inequivalent under all monomial maps?
    
    The universal alternative asserts that whenever a weight-isometric pair of stabilizer codes has locally unitarily equivalent codespaces up to permutation, some monomial map sends $C$ onto $D$. The monomial map can be chosen independently of the weight-preserving bijection in the hypothesis.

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

## Source attribution

Authors: Ali Assem Mahmoud

Location: Page eleven, Question Five dot Four, the general question after the two specified pairs. The code and equivalence conventions are on pages five and six, and the qubit scope is stated at the start of Section Five on page nine.

Ali Assem Mahmoud posed the weight-isometric question. He credits T. Pllaha with connecting symplectic extension to the local-unitary versus local-Clifford problem and cites the work of Z. Ji, J. Chen, Z. Wei and M. Ying, and of M. Van den Nest, J. Dehaene and B. De Moor, for the stabilizer-state setting.

Previous manuscript commit: `68c507041db3518ff8839120c5ab5d4cffcb0d17`

## 中文题面

是否存在同为 $n\ge 1$ 个量子比特的两个稳定子码，使其加性标签码 $C$ 和 $D$ 之间存在保持汉明重量的加性双射 $f\colon C\to D$，其码空间可由单量子比特酉算符的张量积复合量子比特置换相互映射，且任一单项映射都不能将 $C$ 映到 $D$？

原文给出的另一种可能是，任取一对重量等距的稳定子码，若其码空间在允许置换的局域酉作用下等价，就必有某个单项映射将 $C$ 映到 $D$。单项映射可独立于假设中的保重量双射选取。
