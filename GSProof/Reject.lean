module

public import GSProof.Forest
public import GSProof.Batch

@[expose] public section

namespace GS.Batch
open SimpleGraph

/-- The uniform forest obstruction required to obtain (21). -/
def Reject (c : Ctx) (h : ℕ) :=
  ∀ b, ∃ M, ∀ n (R : (c.g n).V → (c.g n).V → Prop) (S : ℕ → Set (c.g n).V),
    Forest R (c.R n) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x

variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}

theorem o18Reject (sub : T ⊴ Full d h) (g : ℕ → Graph)
    (free : ∀ n, ¬ T ⊴ (g n).G) (clique : ∀ n, (g n).G.cliqueNum ≤ k) :
    Reject (ordinary g) h := by
  intro b
  obtain ⟨m,hm⟩ := o18Forest sub k b
  exact ⟨m,fun n R S => hm (g n).G R S ((clique_iff _ _).mp (clique n)) (free n)⟩

theorem a18Reject (sub : T ⊴ Full d h) (e : Bool) (f : ℕ → Frame T k) :
    Reject (arrow e f) h := by
  intro b
  obtain ⟨m,hm⟩ := a18Forest sub k b
  exact ⟨m,fun n R S => hm (f n) e R S⟩

end GS.Batch
