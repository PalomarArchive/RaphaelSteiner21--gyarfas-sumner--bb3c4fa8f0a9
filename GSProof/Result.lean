module

public import GSProof.Expanded
public import GSProof.Reference
public import GSProof.Appendix
public import GSProof.GeneralMark
public import GSProof.Serving
public import GSProof.Intersection
public import GSProof.Upper
public import GSProof.Designation
public import GSProof.Assembly

@[expose] public section

/-! Theorem 1 of Gyarfas-Sumner-simplified.pdf, followed by two
equivalent formulations. All implications are discharged here. -/
namespace GS
open SimpleGraph Records Positions Overlap Designation

theorem afterInitial {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β) :
    AfterInitial F k := by
  constructor
  · intro d _ r _ σ K w s _ _ _ rich esc prod
    let m := (k+d).choose k
    let B := 1+σ+r*(m*m)
    have term := lowTerm (s := s) (fun i => a.clique _ (s.member i)) m B le_rfl
    have endChain := stops term (0+B*B)
    have large : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) Finset.univ) 0 ∧
        j < (s.p i).κ W U ∧ ∀ Z : Set (s.g i).V, Z ⊆ U → True := by
      intro j
      obtain ⟨i,W,U,sub,ls,big⟩ := rich j
      exact ⟨i,W,U,sub,ls,big,fun _ _ => trivial⟩
    obtain ⟨c,ready⟩ := claim16 (H := fun _ _ => True) large endChain
    exact Designation.star (designate esc (prod m le_rfl _ (Nat.le_add_right _ _)) ready _)
  · intro h d hd r _ σ K w s _ _ _ _ cov L t good initial
    let a := d^(h+2)+Nat.card (Addr d h)
    let n := max a (max (places d (h+1)) (Nat.card (Addr d (h+2))))
    obtain ⟨e,B,E,large,prod⟩ := initial n (le_max_of_le_right (le_max_left _ _))
    let H := fun i U => Clean (s.p i) (h+2) n K U e
    have rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) L) t ∧
        j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z := by
      intro j
      obtain ⟨i,W,U,sub,ls,big,clean⟩ := large j
      exact ⟨i,W,U,sub,ls,big,fun Z sz Y sy => clean Y (sy.trans sz)⟩
    have term := highTerm (s := s) hd cov n B (le_max_of_le_right (le_max_right _ _))
    obtain ⟨c,ready⟩ := claim16 (H := H) rich (stops term (E+B*B))
    have book := designate good.escape (prod _ (Nat.le_add_right _ _)) ready (r*2*d^(h+2))
    exact Designation.high hd (book.reduce (le_max_left _ _))

theorem coverSteps {W : Type} [Finite W] {T : SimpleGraph W} {k F β}
    (ht : T.IsTree) (a : Normal T k F β) : Steps F :=
  stepsFromRounds a (roundsOfInitial a (lemma6 ht k) (theorem9 ht)
    (markedSequence ht a) (claim14 a) (afterInitial a)) (fun _ => vertexSuccessor ht a)

theorem fullResult : Paper ∧ Registry ∧ Forcing :=
  fromOrdinary18 (fun _ ht k _ => ordinary18 ht k) (fun _ ht => GS.listBound ht)
    (fun _ ht _ _ _ _ a => coverSteps ht a)

theorem registryResult : Registry := fullResult.2.1

theorem forcingResult : Forcing := fullResult.2.2
end GS

namespace GS

theorem paperResult : Paper := fullResult.1

theorem expandedResult : Expanded.Statement := Expanded.paper_iff.mp paperResult

theorem reference_eq : Registry = GyarfasSumnerConjecture.Expected := rfl

end GS

namespace GyarfasSumnerConjecture
open SimpleGraph

/-- The public formal-conjectures statement with a proof. -/
theorem gyarfas_sumner_conjecture :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      T.IsTree → ∃ f : ℕ → ℕ, IsChiBoundedBy T f :=
  GS.registryResult

end GyarfasSumnerConjecture
