# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The exact minimum abelian Cayley host order of the Petersen graph

## Original statement

    What is the smallest order of a finite abelian group whose Cayley graph contains an isometric copy of the Petersen graph $P$? Write
    $$\nu(P)=\min_{(\Gamma,S,f)}|\Gamma|,$$
    where the minimum is over the admissible triples described below. Fokam Souop and Bitjoka give the bounds $11\le \nu(P)\le 16$ and ask for the exact value. The Lean target states $\nu(P)=16$, the value obtained by a separate finite enumeration.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Dimension and Order Bounds for Isometric Embeddings of Graphs into Abelian Cayley Graphs, and the Abelian Dividend, arXiv:2607.07939v1, 8 July 2026. Section Six, Remark Three, on page eighteen poses the question. Section One on page four defines the minimum. Section Seven on page nineteen repeats the question. Page numbering agrees with the PDF.

## Definitions and assumptions

    Use the model of $P$ whose vertices are the two-element subsets of $\{1,2,3,4,5\}$ and whose edges join disjoint subsets. An admissible triple consists of any finite abelian group $\Gamma$ written additively, any connection set $S\subseteq\Gamma$, and an injection $f\colon V(P)\hookrightarrow\Gamma$. The undirected simple graph $\operatorname{Cay}(\Gamma,S)$ joins distinct vertices $a,b$ when $b-a\in S$ or $a-b\in S$. The injection must satisfy
    $$d_{\operatorname{Cay}(\Gamma,S)}(f(u),f(v))=d_P(u,v)\qquad\text{for all }u,v\in V(P).$$
    Here $d$ is the shortest-path distance in the indicated graph.
