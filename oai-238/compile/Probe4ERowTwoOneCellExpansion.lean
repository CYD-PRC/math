import Probe4ERowThree

/-!
C-4 assembly: the `(2),(1)` finite LR expansion with the two occurrences
kept as explicit premises.  The polynomial identity and both multiplicity
bounds/evaluations are proved separately; no general LR rule is assumed.
-/

namespace OAI

noncomputable section

namespace Saxl

/-- The row-three representative in the finite expansion support. -/
def rowThreeSupportEntry : Σ lam : YoungDiagram, Tableau 3 lam :=
  ⟨rowThreeDiagram, rowThreeTableau⟩

/-- The L-shaped representative in the finite expansion support. -/
def lShapeSupportEntry : Σ lam : YoungDiagram, Tableau 3 lam :=
  ⟨lShapeDiagram, lShapeTableau⟩

/-- One representative tableau per three-cell diagram in this expansion. -/
def rowTwoOneCellSupport : Finset (Σ lam : YoungDiagram, Tableau 3 lam) := by
  classical
  exact {rowThreeSupportEntry, lShapeSupportEntry}

/-- The two support entries differ at the cell `(0,2)`. -/
lemma rowTwoOneCellSupportEntries_ne : rowThreeSupportEntry ≠ lShapeSupportEntry := by
  intro heq
  have hd := congrArg Sigma.fst heq
  change rowThreeDiagram = lShapeDiagram at hd
  have hc : (0, 2) ∈ rowThreeDiagram.cells :=
    (rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl))
  have hnot : (0, 2) ∉ lShapeDiagram.cells := by
    intro hc'
    rcases (lShape_mem_iff _).mp hc' with hc0 | hc1 | hc2
    · simp at hc0
    · simp at hc1
    · simp at hc2
  exact hnot (hd ▸ hc)

/-- The finite `(2),(1)` LR expansion, conditional only on the two occurrences. -/
theorem rowTwoOneCell_expansion_of_occurs (h m : ℕ)
    (hrow : LROccursFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau)
    (hl : LROccursFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau) :
    superSchur3Product rowTwoOneCellShape h m =
      ∑ v ∈ rowTwoOneCellSupport,
        (lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor v.2 : ℂ) •
          superSchur3 v.1 h m := by
  classical
  rw [superSchur3Product_rowTwo_oneCell, rowTwoOneCellSupport,
    Finset.sum_pair rowTwoOneCellSupportEntries_ne]
  simp [rowThreeSupportEntry, lShapeSupportEntry,
    lrMultiplicityFamily_rowThree_eq_one_of_occurs hrow,
    lrMultiplicityFamily_lShape_eq_one_of_occurs hl]

end Saxl

end

end OAI

#print axioms OAI.Saxl.rowTwoOneCellSupportEntries_ne
#print axioms OAI.Saxl.rowTwoOneCell_expansion_of_occurs
