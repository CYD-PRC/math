import Probe4ERestrictedCyclic
import Probe4CBLShape

/-!
C-3, first slice: an explicit two-vector basis of the `(2,1)` Specht module.
The proof enumerates the six permutations of three positions.  It does not use
an unproved standard-tableau basis theorem or a numerical LR fact.
-/

namespace OAI

noncomputable section

namespace Saxl

/-- Positions `0,1` are the first row; position `2` is below position `0`. -/
def lShapeTableau : Tableau 3 lShapeDiagram where
  toFun := ![⟨(0, 0), (lShape_mem_iff _).mpr (Or.inl rfl)⟩,
    ⟨(0, 1), (lShape_mem_iff _).mpr (Or.inr (Or.inl rfl))⟩,
    ⟨(1, 0), (lShape_mem_iff _).mpr (Or.inr (Or.inr rfl))⟩]
  invFun := fun c => if c.val = (0, 0) then 0 else if c.val = (0, 1) then 1 else 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    intro c
    apply Subtype.ext
    rcases (lShape_mem_iff c.val).mp c.property with hc | hc | hc
    · simp [hc]
    · simp [hc]
    · simp [hc]

lemma lShape_rowLens : lShapeDiagram.rowLens = [2, 1] := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro a ha
  simp at ha
  omega

lemma lShape_colLen_zero : lShapeDiagram.colLen 0 = 2 := by
  rw [← YoungDiagram.length_rowLens, lShape_rowLens]
  rfl

def lShapeLetter (a : Fin 2) : Fin (lShapeDiagram.colLen 0) :=
  Fin.cast lShape_colLen_zero.symm a

def lShapeWordA : Fin 3 → Fin (lShapeDiagram.colLen 0) :=
  fun i => lShapeLetter ((![1, 0, 0] : Fin 3 → Fin 2) i)

def lShapeWordB : Fin 3 → Fin (lShapeDiagram.colLen 0) :=
  fun i => lShapeLetter ((![0, 1, 0] : Fin 3 → Fin 2) i)

def lShapeWordC : Fin 3 → Fin (lShapeDiagram.colLen 0) :=
  fun i => lShapeLetter ((![0, 0, 1] : Fin 3 → Fin 2) i)

lemma lShape_rowWord : rowWord lShapeTableau = lShapeWordC := by
  funext i
  fin_cases i <;> apply Fin.ext <;> rfl

/-- The column group has exactly the identity and the swap of positions `0,2`. -/
def lShapeColumnEquiv : Fin 2 ≃ columnGroup lShapeTableau where
  toFun := ![⟨1, by intro i; rfl⟩,
    ⟨Equiv.swap 0 2, by intro i; fin_cases i <;> rfl⟩]
  invFun := fun g => if (g : Equiv.Perm (Fin 3)) 0 = 0 then 0 else 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    intro g
    have hg1 : (g : Equiv.Perm (Fin 3)) 1 = 1 := by
      have h := g.property 1
      rcases (lShape_mem_iff (lShapeTableau ((g : Equiv.Perm (Fin 3)) 1)).val).mp
        (lShapeTableau ((g : Equiv.Perm (Fin 3)) 1)).property with hc | hc | hc
      · rw [hc] at h
        norm_num [lShapeTableau] at h
      · apply lShapeTableau.injective
        apply Subtype.ext
        exact hc
      · rw [hc] at h
        norm_num [lShapeTableau] at h
    have hg0 : (g : Equiv.Perm (Fin 3)) 0 = 0 ∨ (g : Equiv.Perm (Fin 3)) 0 = 2 := by
      have h := g.property 0
      rcases (lShape_mem_iff (lShapeTableau ((g : Equiv.Perm (Fin 3)) 0)).val).mp
        (lShapeTableau ((g : Equiv.Perm (Fin 3)) 0)).property with hc | hc | hc
      · apply Or.inl
        apply lShapeTableau.injective
        apply Subtype.ext
        exact hc
      · rw [hc] at h
        norm_num [lShapeTableau] at h
      · apply Or.inr
        apply lShapeTableau.injective
        apply Subtype.ext
        exact hc
    apply Subtype.ext
    by_cases h0 : (g : Equiv.Perm (Fin 3)) 0 = 0
    · have hg2 : (g : Equiv.Perm (Fin 3)) 2 = 2 := by
        have hne0 : (g : Equiv.Perm (Fin 3)) 2 ≠ 0 := by
          intro h2
          have hh := (g : Equiv.Perm (Fin 3)).injective (h2.trans h0.symm)
          norm_num at hh
        have hne1 : (g : Equiv.Perm (Fin 3)) 2 ≠ 1 := by
          intro h2
          have hh := (g : Equiv.Perm (Fin 3)).injective (h2.trans hg1.symm)
          norm_num at hh
        have hlt := ((g : Equiv.Perm (Fin 3)) 2).isLt
        omega
      simp only [h0, ite_eq_left]
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0.symm
      · exact hg1.symm
      · exact hg2.symm
    · have hg02 : (g : Equiv.Perm (Fin 3)) 0 = 2 := hg0.resolve_left h0
      have hg2 : (g : Equiv.Perm (Fin 3)) 2 = 0 := by
        have hne1 : (g : Equiv.Perm (Fin 3)) 2 ≠ 1 := by
          intro h2
          have hh := (g : Equiv.Perm (Fin 3)).injective (h2.trans hg1.symm)
          norm_num at hh
        have hne2 : (g : Equiv.Perm (Fin 3)) 2 ≠ 2 := by
          intro h2
          have hh := (g : Equiv.Perm (Fin 3)).injective (h2.trans hg02.symm)
          norm_num at hh
        have hlt := ((g : Equiv.Perm (Fin 3)) 2).isLt
        omega
      simp only [h0]
      apply Equiv.ext
      intro i
      fin_cases i
      · exact hg02.symm
      · exact hg1.symm
      · exact hg2.symm

/-- The first explicit polytabloid, as a difference of two basis words. -/
def lShapeP : WordSpace 3 (lShapeDiagram.colLen 0) :=
  Pi.single lShapeWordC 1 - Pi.single lShapeWordA 1

/-- The second explicit vector, obtained by swapping positions `1,2`. -/
def lShapeQ : WordSpace 3 (lShapeDiagram.colLen 0) :=
  Pi.single lShapeWordB 1 - Pi.single lShapeWordA 1

lemma lShape_polytabloid : polytabloid lShapeTableau = lShapeP := by
  classical
  let _ := Fintype.ofFinite (columnGroup lShapeTableau)
  unfold polytabloid
  let f : columnGroup lShapeTableau → WordSpace 3 (lShapeDiagram.colLen 0) :=
    fun g => (((Equiv.Perm.sign (g : Equiv.Perm (Fin 3))) : ℤ) : ℂ) •
      wordRep 3 (lShapeDiagram.colLen 0) (g : Equiv.Perm (Fin 3))
        (Pi.single (rowWord lShapeTableau) 1)
  change ∑ g, f g = lShapeP
  rw [← Equiv.sum_comp lShapeColumnEquiv f, Fin.sum_univ_two]
  have hswap : lShapeWordC ∘ (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = lShapeWordA := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  have hone : lShapeWordC ∘ (Equiv.symm (1 : Equiv.Perm (Fin 3))) =
      lShapeWordC := by rfl
  simp [f, lShapeColumnEquiv, lShapeP, wordRep_single,
    lShape_rowWord, hswap, hone, sub_eq_add_neg]

lemma lShapeQ_eq_wordRep :
    wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 1 2)
      (polytabloid lShapeTableau) = lShapeQ := by
  rw [lShape_polytabloid]
  have hC : lShapeWordC ∘ ((Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordB := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  have hA : lShapeWordA ∘ ((Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordA := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA]

/-- Every full symmetric-group translate lies in the span of the two vectors. -/
lemma lShape_orbit_mem_span (g : Equiv.Perm (Fin 3)) :
    wordRep 3 (lShapeDiagram.colLen 0) g lShapeP ∈
      Submodule.span ℂ {lShapeP, lShapeQ} := by
  let S := Submodule.span ℂ {lShapeP, lShapeQ}
  have hp : lShapeP ∈ S := Submodule.subset_span (by simp)
  have hq : lShapeQ ∈ S := Submodule.subset_span (by simp)
  change wordRep 3 (lShapeDiagram.colLen 0) g lShapeP ∈ S
  have hg : g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨
      g = Equiv.swap 1 2 ∨ g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      g = Equiv.swap 0 2 * Equiv.swap 1 2 := by
    fin_cases g <;> decide
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · have hC : lShapeWordC ∘ ((1 : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) =
        lShapeWordC := by rfl
    have hA : lShapeWordA ∘ ((1 : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) =
        lShapeWordA := by rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0) 1 lShapeP = lShapeP by
      simp only [lShapeP, map_sub, wordRep_single, hC, hA]]
    exact hp
  · have hC : lShapeWordC ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordC := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    have hA : lShapeWordA ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordB := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 0 1) lShapeP =
      lShapeP - lShapeQ by
        simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA]
        module]
    exact S.sub_mem hp hq
  · have hC : lShapeWordC ∘ ((Equiv.swap 0 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordA := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    have hA : lShapeWordA ∘ ((Equiv.swap 0 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordC := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 0 2) lShapeP = -lShapeP by
      simp only [lShapeP, map_sub, wordRep_single, hC, hA, neg_sub]]
    exact S.neg_mem hp
  · have hC : lShapeWordC ∘ ((Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordB := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    have hA : lShapeWordA ∘ ((Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordA := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 1 2) lShapeP = lShapeQ by
      simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA]]
    exact hq
  · have hC : lShapeWordC ∘ ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordA := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    have hA : lShapeWordA ∘ ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordB := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0)
      (Equiv.swap 0 1 * Equiv.swap 1 2) lShapeP = -lShapeQ by
        simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA, neg_sub]]
    exact S.neg_mem hq
  · have hC : lShapeWordC ∘ ((Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordB := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    have hA : lShapeWordA ∘ ((Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ :
        Equiv.Perm (Fin 3)) = lShapeWordC := by
      funext i
      fin_cases i <;> apply Fin.ext <;> rfl
    rw [show wordRep 3 (lShapeDiagram.colLen 0)
      (Equiv.swap 0 2 * Equiv.swap 1 2) lShapeP = lShapeQ - lShapeP by
        simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA]
        module]
    exact S.sub_mem hq hp

lemma lShape_spechtSub_eq_span :
    (spechtSub lShapeTableau).toSubmodule = Submodule.span ℂ {lShapeP, lShapeQ} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    rw [lShape_polytabloid]
    exact lShape_orbit_mem_span g
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [← lShape_polytabloid]
      exact mem_cyclic _ _
    · rw [← lShapeQ_eq_wordRep]
      exact (spechtSub lShapeTableau).apply_mem_toSubmodule _ (mem_cyclic _ _)

/-- The two explicit vectors as elements of the Specht submodule. -/
def lShapeBasisVectors : Fin 2 → Specht lShapeTableau
  | 0 => ⟨lShapeP, by rw [← lShape_polytabloid]; exact mem_cyclic _ _⟩
  | 1 => ⟨lShapeQ, by
      rw [← lShapeQ_eq_wordRep]
      exact (spechtSub lShapeTableau).apply_mem_toSubmodule _ (mem_cyclic _ _)⟩

lemma lShapeBasisVectors_zero : (lShapeBasisVectors 0).val = lShapeP := rfl
lemma lShapeBasisVectors_one : (lShapeBasisVectors 1).val = lShapeQ := rfl

lemma lShapeWordC_ne_A : lShapeWordC ≠ lShapeWordA := by
  intro h
  have hh := congrArg Fin.val (congrFun h 0)
  simp [lShapeWordC, lShapeWordA, lShapeLetter] at hh

lemma lShapeWordC_ne_B : lShapeWordC ≠ lShapeWordB := by
  intro h
  have hh := congrArg Fin.val (congrFun h 2)
  simp [lShapeWordC, lShapeWordB, lShapeLetter] at hh

lemma lShapeWordB_ne_A : lShapeWordB ≠ lShapeWordA := by
  intro h
  have hh := congrArg Fin.val (congrFun h 0)
  simp [lShapeWordB, lShapeWordA, lShapeLetter] at hh

lemma lShapeWordB_ne_C : lShapeWordB ≠ lShapeWordC := lShapeWordC_ne_B.symm

lemma lShapeBasisVectors_linearIndependent :
    LinearIndependent ℂ lShapeBasisVectors := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun (congrArg Subtype.val hc) lShapeWordC
  have h1 := congrFun (congrArg Subtype.val hc) lShapeWordB
  simp [Fin.sum_univ_two, lShapeBasisVectors_zero, lShapeBasisVectors_one,
    lShapeP, lShapeQ, lShapeWordC_ne_A, lShapeWordC_ne_B,
    lShapeWordB_ne_A, lShapeWordB_ne_C] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

lemma lShapeBasisVectors_span :
    Submodule.span ℂ (Set.range lShapeBasisVectors) = ⊤ := by
  apply top_unique
  intro x _hx
  have hxmem : x.val ∈ Submodule.span ℂ {lShapeP, lShapeQ} := by
    rw [← lShape_spechtSub_eq_span]
    exact x.property
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxmem
  have he : a • lShapeBasisVectors 0 + b • lShapeBasisVectors 1 = x :=
    Subtype.ext hab
  rw [← he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- An explicit two-vector basis of the `(2,1)` Specht module. -/
def lShapeBasis : Module.Basis (Fin 2) ℂ (Specht lShapeTableau) :=
  Module.Basis.mk lShapeBasisVectors_linearIndependent lShapeBasisVectors_span.ge

lemma lShape_finrank : Module.finrank ℂ (Specht lShapeTableau) = 2 := by
  rw [Module.finrank_eq_nat_card_basis lShapeBasis]
  simp

/-- The block equivalence for the `(2),(1)` family. -/
def rowTwoOneCellFamilyEquiv : Fin 3 ≃ Σ i : Fin 2, Fin (rowTwoOneCellSize i) where
  toFun := ![⟨0, (0 : Fin 2)⟩, ⟨0, (1 : Fin 2)⟩, ⟨1, (0 : Fin 1)⟩]
  invFun := fun z => if z.1 = 0 then if z.2.val = 0 then 0 else 1 else 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases i
    · change Fin 2 at j
      fin_cases j <;> rfl
    · change Fin 1 at j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

/-- The nonidentity element of the first block, with the second block fixed. -/
def rowTwoOneCellSwap : ∀ i, Equiv.Perm (Fin (rowTwoOneCellSize i)) :=
  fun i => Fin.cases (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (fun _ => 1) i

lemma familyPermHom_rowTwoOneCellSwap :
    familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap = Equiv.swap 0 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

lemma lShapeP_swap01 :
    wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 0 1) lShapeP = lShapeP - lShapeQ := by
  have hC : lShapeWordC ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordC := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  have hA : lShapeWordA ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordB := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  simp only [lShapeP, lShapeQ, map_sub, wordRep_single, hC, hA]
  module

lemma lShapeQ_swap01 :
    wordRep 3 (lShapeDiagram.colLen 0) (Equiv.swap 0 1) lShapeQ = -lShapeQ := by
  have hB : lShapeWordB ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordA := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  have hA : lShapeWordA ∘ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ :
      Equiv.Perm (Fin 3)) = lShapeWordB := by
    funext i
    fin_cases i <;> apply Fin.ext <;> rfl
  simp only [lShapeQ, map_sub, wordRep_single, hB, hA, neg_sub]

/-- The proposed cyclic generator for the restricted `(2),(1)` action. -/
def lShapeRestrictedGenerator : Specht lShapeTableau :=
  lShapeBasisVectors 0 + lShapeBasisVectors 1

lemma lShapeRestrictedGenerator_swap :
    spechtRep lShapeTableau (familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap)
      lShapeRestrictedGenerator =
        lShapeBasisVectors 0 - (2 : ℂ) • lShapeBasisVectors 1 := by
  apply Subtype.ext
  change wordRep 3 (lShapeDiagram.colLen 0)
    (familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap) (lShapeP + lShapeQ) =
      lShapeP - (2 : ℂ) • lShapeQ
  rw [familyPermHom_rowTwoOneCellSwap, map_add, lShapeP_swap01, lShapeQ_swap01]
  module

/-- The restricted orbit of `p+q` spans the whole two-dimensional module. -/
theorem lShape_restrictedCyclic :
    Submodule.span ℂ (Set.range fun g : ∀ i : Fin 2, Equiv.Perm (Fin (rowTwoOneCellSize i)) =>
      (spechtRep lShapeTableau) (familyPermHom rowTwoOneCellFamilyEquiv g)
        lShapeRestrictedGenerator) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun g : ∀ i : Fin 2,
    Equiv.Perm (Fin (rowTwoOneCellSize i)) =>
      (spechtRep lShapeTableau) (familyPermHom rowTwoOneCellFamilyEquiv g)
        lShapeRestrictedGenerator)
  have hv : lShapeRestrictedGenerator ∈ S := by
    apply Submodule.subset_span
    refine ⟨fun _ => 1, ?_⟩
    apply Subtype.ext
    change wordRep 3 (lShapeDiagram.colLen 0)
      (familyPermHom rowTwoOneCellFamilyEquiv 1) (lShapeP + lShapeQ) =
        lShapeP + lShapeQ
    simp only [map_one, Module.End.one_apply]
  have hsv : spechtRep lShapeTableau
      (familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap)
        lShapeRestrictedGenerator ∈ S := by
    exact Submodule.subset_span ⟨rowTwoOneCellSwap, rfl⟩
  have hp : lShapeBasisVectors 0 ∈ S := by
    have he : lShapeBasisVectors 0 = ((2 : ℂ) / 3) • lShapeRestrictedGenerator +
        ((1 : ℂ) / 3) • spechtRep lShapeTableau
          (familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap)
            lShapeRestrictedGenerator := by
      rw [lShapeRestrictedGenerator_swap]
      dsimp [lShapeRestrictedGenerator]
      module
    rw [he]
    exact S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hsv)
  have hq : lShapeBasisVectors 1 ∈ S := by
    have he : lShapeBasisVectors 1 = ((1 : ℂ) / 3) •
        (lShapeRestrictedGenerator - spechtRep lShapeTableau
          (familyPermHom rowTwoOneCellFamilyEquiv rowTwoOneCellSwap)
            lShapeRestrictedGenerator) := by
      rw [lShapeRestrictedGenerator_swap]
      dsimp [lShapeRestrictedGenerator]
      module
    rw [he]
    exact S.smul_mem _ (S.sub_mem hv hsv)
  apply top_unique
  rw [← lShapeBasisVectors_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hp
  · exact hq

/-- The restricted cyclic witness bounds the `(2),(1)` LR multiplicity by one. -/
theorem lrMultiplicityFamily_lShape_le_one :
    lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau ≤ 1 :=
  lrMultiplicityFamily_le_one_of_basis lShapeRestrictedGenerator
    lShape_restrictedCyclic rowTwoOneCellFactorBasis

/-- For this instance, any separately proved positivity would imply multiplicity one. -/
theorem lrMultiplicityFamily_lShape_pos_iff_eq_one :
    0 < lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau ↔
      lrMultiplicityFamily rowTwoOneCellFamilyEquiv rowTwoOneCellFactor lShapeTableau = 1 :=
  lrMultiplicityFamily_pos_iff_eq_one_of_basis lShapeRestrictedGenerator
    lShape_restrictedCyclic rowTwoOneCellFactorBasis

end Saxl

end

end OAI

#print axioms OAI.Saxl.lShape_polytabloid
#print axioms OAI.Saxl.lShape_orbit_mem_span
#print axioms OAI.Saxl.lShape_spechtSub_eq_span
#print axioms OAI.Saxl.lShapeBasis
#print axioms OAI.Saxl.lShape_finrank
#print axioms OAI.Saxl.lShape_restrictedCyclic
#print axioms OAI.Saxl.lrMultiplicityFamily_lShape_le_one
#print axioms OAI.Saxl.lrMultiplicityFamily_lShape_pos_iff_eq_one
