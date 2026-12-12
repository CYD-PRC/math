import Probe4ELShapeBasis

/-!
C-4: occurrence-specialized multiplicities for the `(2),(1)` family.
Occurrence remains an explicit premise.  The row-three source is one-dimensional,
so its restricted orbit contains a basis vector already at the identity.
-/

namespace OAI

noncomputable section

namespace Saxl

/-- The horizontal three-box Young diagram. -/
def rowThreeDiagram : YoungDiagram := YoungDiagram.ofRowLens [3] (by decide)

/-- A representative tableau for the horizontal three-box diagram. -/
def rowThreeTableau : Tableau 3 rowThreeDiagram := canonicalTableau _ (by decide)

/-- Every permutation preserves the polytabloid of a single-row three-cell diagram. -/
lemma rowThree_orbit_smul (t : Tableau 3 rowThreeDiagram) :
    ∀ g : Equiv.Perm (Fin 3), ∃ c : ℂ,
      wordRep 3 (rowThreeDiagram.colLen 0) g (polytabloid t) = c • polytabloid t := by
  intro g
  refine ⟨1, ?_⟩
  rw [one_smul]
  have hrows : rowThreeDiagram.rowLens = [3] := by
    apply YoungDiagram.rowLens_ofRowLens_eq_self
    intro a ha
    simp at ha
    omega
  have hcol : rowThreeDiagram.colLen 0 = 1 := by
    rw [← YoungDiagram.length_rowLens, hrows]
    rfl
  classical
  unfold polytabloid
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro h _hh
  have hc (p : Equiv.Perm (Fin 3)) :
      rowWord t ∘ ((p : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) = rowWord t := by
    funext i
    apply Fin.ext
    have h₁ : ((rowWord t ∘ ((p : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3))) i).val < 1 := by
      rw [← hcol]
      exact ((rowWord t ∘ ((p : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3))) i).isLt
    have h₂ : (rowWord t i).val < 1 := by
      rw [← hcol]
      exact (rowWord t i).isLt
    omega
  simp only [wordRep_single, hc]

/-- The row-three Specht module has an explicit singleton basis. -/
def rowThreeBasis : Module.Basis Unit ℂ (Specht rowThreeTableau) :=
  specht_basis_unit_of_orbit_smul rowThreeTableau (rowThree_orbit_smul rowThreeTableau)

/-- A nonzero generator for the row-three restricted source. -/
def rowThreeRestrictedGenerator : Specht rowThreeTableau := rowThreeBasis ()

/-- In a one-dimensional source, the identity already puts a basis vector in the
restricted orbit. -/
theorem rowThree_restrictedCyclic :
    Submodule.span ℂ (Set.range fun g : ∀ i : Fin 2, Equiv.Perm (Fin (rowTwoOneCellSize i)) =>
      (spechtRep rowThreeTableau) (familyPermHom rowTwoOneCellFamilyEquiv g)
        rowThreeRestrictedGenerator) = ⊤ := by
  apply top_unique
  rw [← rowThreeBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hi : i = () := Subsingleton.elim _ _
  subst i
  apply Submodule.subset_span
  refine ⟨fun _ => 1, ?_⟩
  apply Subtype.ext
  change wordRep 3 (rowThreeDiagram.colLen 0)
    (familyPermHom rowTwoOneCellFamilyEquiv 1) (rowThreeRestrictedGenerator.val) =
      rowThreeRestrictedGenerator.val
  simp only [map_one, Module.End.one_apply]

/-- The row-three LR multiplicity is at most one. -/
theorem lrMultiplicityFamily_rowThree_le_one :
    lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau ≤ 1 :=
  lrMultiplicityFamily_le_one_of_basis rowThreeRestrictedGenerator
    rowThree_restrictedCyclic rowTwoOneCellFactorBasis

/-- For row three, any separately proved positivity implies multiplicity one. -/
theorem lrMultiplicityFamily_rowThree_pos_iff_eq_one :
    0 < lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau ↔
      lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau = 1 :=
  lrMultiplicityFamily_pos_iff_eq_one_of_basis rowThreeRestrictedGenerator
    rowThree_restrictedCyclic rowTwoOneCellFactorBasis

/-- Occurrence supplies the nonpositivity gap for the L-shaped target. -/
theorem lrMultiplicityFamily_lShape_eq_one_of_occurs
    (hocc : LROccursFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau) :
    lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau = 1 :=
  lrMultiplicityFamily_lShape_pos_iff_eq_one.mp (lrMultiplicityFamily_pos_of_occurs hocc)

/-- Occurrence supplies the nonpositivity gap for the row-three target. -/
theorem lrMultiplicityFamily_rowThree_eq_one_of_occurs
    (hocc : LROccursFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau) :
    lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor rowThreeTableau = 1 :=
  lrMultiplicityFamily_rowThree_pos_iff_eq_one.mp (lrMultiplicityFamily_pos_of_occurs hocc)

end Saxl

end

end OAI

#print axioms OAI.Saxl.rowThreeBasis
#print axioms OAI.Saxl.rowThree_restrictedCyclic
#print axioms OAI.Saxl.lrMultiplicityFamily_rowThree_le_one
#print axioms OAI.Saxl.lrMultiplicityFamily_rowThree_pos_iff_eq_one
#print axioms OAI.Saxl.lrMultiplicityFamily_lShape_eq_one_of_occurs
#print axioms OAI.Saxl.lrMultiplicityFamily_rowThree_eq_one_of_occurs
