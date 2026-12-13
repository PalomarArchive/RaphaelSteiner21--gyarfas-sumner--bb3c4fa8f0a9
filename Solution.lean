module

public import GSProof

public section

open SimpleGraph

/-- The Gyárfás–Sumner conjecture for finite simple graphs. -/
theorem GS.gyarfas_sumner {W : Type} [Finite W] (T : SimpleGraph W) (ht : T.IsTree)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c :=
  GS.fullResult.1 T ht k hk
