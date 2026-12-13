module

public import GSProof.Convert
public import GSProof.Play
public import GSProof.Forced
public import GSProof.Covered
public import GSProof.Claim
public import GSProof.Mark

@[expose] public section

namespace GS
open SimpleGraph

variable {W : Type} [Finite W] {T : SimpleGraph W}

/-- Ordinary case of Appendix A, including the finite realizations of every word test. -/
theorem ordinary18 (ht : T.IsTree) (k : ℕ) : Ordinary18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply ordinaryRealized
  intro g free clique play
  obtain ⟨t,s⟩ := Batch.ordPlay g play (Batch.partition (Batch.o18Reject sub g free clique))
  obtain ⟨a,ha⟩ := Batch.ordLimit g free clique t s
  exact ⟨_,_,a,sub,ha⟩

/-- Ordered case of Appendix A, with the original arrows retained throughout. -/
theorem ordered18 (ht : T.IsTree) (k : ℕ) : Arrow18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply arrowRealized
  intro e f X _ play
  obtain ⟨t,s⟩ := Batch.arrPlay e f X play (Batch.partition (Batch.a18Reject sub e f))
  obtain ⟨a,ha⟩ := Batch.arrLimit e f t s
  exact ⟨_,_,a,sub,ha⟩

theorem theorem17 (ht : T.IsTree) : Ordered17 T :=
  ordered17 (fun k _ => ordered18 ht k) (fun k _ => profiles ht k)

theorem listBound (ht : T.IsTree) : ListBound T := lemma3 ht (theorem17 ht)

theorem lemma6 (ht : T.IsTree) (k a : ℕ) (s : Shadow.System T a)
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) : Shadow.Conclusion s :=
  Shadow.lemma6 ht s k clique Sampling.epsilonNet

theorem theorem9 (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  Mark.theorem9 ht a

theorem vertexSuccessor {k F β h} (ht : T.IsTree) (a : Normal T k F β)
    (c : Cover F h) : Vertex F (h+1) :=
  Layer.vertexStep a (Layer.fromClaim7 a (lemma6 ht k) (Layer.claim7 a (listBound ht))) c
end GS
