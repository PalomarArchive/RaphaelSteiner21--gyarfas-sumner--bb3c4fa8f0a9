module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

public section

/-!
# A proof of the Gyárfás-Sumner-conjecture

For each finite tree T and each positive integer k, a single bound c on the
chromatic number works for every finite simple graph with clique number at most
k that contains no induced copy of T. The bound is chosen before the host graph.
A graph embedding is injective and both preserves and reflects adjacency.

## Statement from the authors

We have been working on the Gyárfás–Sumner conjecture since October 2026 with the help of large language models (LLMs), making steady progress along the way. We would like to stress that while we provided high-level guidance, all new ideas in the proof are due to the LLMs we used.

What we make available here is, for the time being, only a Lean certificate demonstrating the existence of a formal proof of the conjecture. We are committed to digesting the proof, preparing our own human-written exposition and making it public, as well as to giving talks on the proof in the coming months.

— Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner
-/

open SimpleGraph

/-- Forbidding an induced copy of any fixed finite tree gives a χ-bounded
class of finite simple graphs. -/
theorem GS.gyarfas_sumner {W : Type} [Finite W] (T : SimpleGraph W) (ht : T.IsTree)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c := by
  sorry
