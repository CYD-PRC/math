import Probe4ERowTwoOneCell

/-!
Row-three algebra for the `(2),(1)` product instance.  The cube expansion is
proved by equality/order cases; no general Berele--Regev identity is assumed.
-/

namespace OAI

noncomputable section

namespace Saxl

section RowThreeAlgebra

variable {A R : Type*} [Fintype A] [LinearOrder A] [CommRing R]

/-- Diagonal triple terms with a weight on the repeated letter. -/
def weightedDiagonalTriple (w f : A → R) : R := ∑ a : A, w a * f a ^ 3

/-- Exactly-two-equal terms with a weight on the repeated letter. -/
def weightedOffDiagonal (w f : A → R) : R :=
  ∑ a : A, ∑ b : A, if a ≠ b then f a * (w b * f b ^ 2) else 0

/-- Strictly increasing triple terms. -/
def strictTripleSum (f : A → R) : R :=
  ∑ a : A, ∑ b : A, ∑ c : A, if a < b ∧ b < c then f a * f b * f c else 0

/-- The same strict terms with the middle position named second. -/
def middleStrictTripleSum (f : A → R) : R :=
  ∑ a : A, ∑ b : A, ∑ c : A, if a < c ∧ c < b then f a * f b * f c else 0

/-- The same strict terms with the smallest position named last. -/
def lowerStrictTripleSum (f : A → R) : R :=
  ∑ a : A, ∑ b : A, ∑ c : A, if c < a ∧ a < b then f a * f b * f c else 0

lemma sum_mul_weighted_sq (w f : A → R) :
    (∑ a : A, f a) * (∑ a : A, w a * f a ^ 2) =
      weightedDiagonalTriple w f + weightedOffDiagonal w f := by
  have hdiag : weightedDiagonalTriple w f =
      ∑ a : A, ∑ b : A, if b = a then f a * (w b * f b ^ 2) else 0 := by
    unfold weightedDiagonalTriple
    apply Finset.sum_congr rfl
    intro a _ha
    simp [mul_left_comm]
    ring
  rw [hdiag, Finset.sum_mul_sum]
  unfold weightedOffDiagonal
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab : a = b
  · subst b
    simp
  · simp [hab, Ne.symm hab]

lemma weightedOffDiagonal_one_as_triple (f : A → R) :
    weightedOffDiagonal (fun _ => 1) f =
      ∑ a : A, ∑ b : A, ∑ c : A,
        if a < b ∧ (c = a ∨ c = b) then f a * f b * f c else 0 := by
  have hsplit : weightedOffDiagonal (fun _ => 1) f =
      (∑ a : A, ∑ b : A, if a < b then f a * f b ^ 2 else 0) +
        (∑ a : A, ∑ b : A, if b < a then f a * f b ^ 2 else 0) := by
    unfold weightedOffDiagonal
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    rcases lt_trichotomy a b with hab | hab | hba
    · simp [hab, hab.ne, not_lt_of_ge (le_of_lt hab)]
    · subst b
      simp
    · simp [hba, hba.ne', not_lt_of_ge (le_of_lt hba)]
  have hswap : (∑ a : A, ∑ b : A, if b < a then f a * f b ^ 2 else 0) =
      ∑ a : A, ∑ b : A, if a < b then f a ^ 2 * f b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hab : a < b <;> simp [hab, mul_comm]
  rw [hsplit, hswap]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab : a < b
  · simp only [hab, true_and, ite_true]
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun x : A => x = a ∨ x = b) = {a, b} := by
      ext x
      simp
    rw [hset, Finset.sum_pair hab.ne]
    ring
  · simp [hab]

lemma strictTriple_middle (f : A → R) :
    strictTripleSum f = middleStrictTripleSum f := by
  unfold strictTripleSum middleStrictTripleSum
  apply Finset.sum_congr rfl
  intro a _ha
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _hb
  apply Finset.sum_congr rfl
  intro c _hc
  split_ifs <;> simp_all [mul_comm, mul_left_comm]

lemma strictTriple_lower (f : A → R) :
    strictTripleSum f = lowerStrictTripleSum f := by
  calc
    strictTripleSum f = ∑ b : A, ∑ c : A, ∑ a : A,
        if a < b ∧ b < c then f a * f b * f c else 0 := by
      unfold strictTripleSum
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _hb
      conv_lhs => rw [Finset.sum_comm]
    _ = lowerStrictTripleSum f := by
      unfold lowerStrictTripleSum
      apply Finset.sum_congr rfl
      intro a _ha
      apply Finset.sum_congr rfl
      intro b _hb
      apply Finset.sum_congr rfl
      intro c _hc
      split_ifs <;> simp_all [mul_comm, mul_left_comm]

lemma two_strictPair_mul_sum (f : A → R) :
    (2 : ℕ) • strictPairSum f * (∑ c : A, f c) =
      2 • weightedOffDiagonal (fun _ => 1) f + 6 • strictTripleSum f := by
  have hlhs : (2 : ℕ) • strictPairSum f * (∑ c : A, f c) =
      2 • ∑ a : A, ∑ b : A, ∑ c : A,
        if a < b then f a * f b * f c else 0 := by
    calc
      (2 : ℕ) • strictPairSum f * (∑ c : A, f c) =
          2 • (strictPairSum f * (∑ c : A, f c)) := by rw [smul_mul_assoc]
      _ = _ := by
        apply congrArg (fun x : R => (2 : ℕ) • x)
        unfold strictPairSum
        rw [Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _ha
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _hb
        apply Finset.sum_congr rfl
        intro c _hc
        by_cases hab : a < b <;> simp [hab, mul_assoc]
  rw [hlhs]
  calc
    (2 • ∑ a : A, ∑ b : A, ∑ c : A,
        if a < b then f a * f b * f c else 0) =
        2 • ((∑ a : A, ∑ b : A, ∑ c : A,
          if a < b ∧ (c = a ∨ c = b) then f a * f b * f c else 0) +
            strictTripleSum f + middleStrictTripleSum f + lowerStrictTripleSum f) := by
      apply congrArg (fun x : R => (2 : ℕ) • x)
      unfold strictTripleSum middleStrictTripleSum lowerStrictTripleSum
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _ha
      apply Finset.sum_congr rfl
      intro b _hb
      apply Finset.sum_congr rfl
      intro c _hc
      by_cases hab : a < b
      · rcases lt_trichotomy c a with hca | hca | hac
        · have hcb : c < b := lt_trans hca hab
          simp [hab, hca, hcb, hca.ne, hcb.ne,
            not_lt_of_ge (le_of_lt hca), not_lt_of_ge (le_of_lt hcb)]
        · subst c
          simp [hab, not_lt_of_ge (le_of_lt hab)]
        · rcases lt_trichotomy c b with hcb | hcb | hbc
          · simp [hab, hac, hcb, hac.ne', hcb.ne,
              not_lt_of_ge (le_of_lt hac), not_lt_of_ge (le_of_lt hcb)]
          · subst c
            simp [hab, not_lt_of_ge (le_of_lt hab)]
          · have hac : a < c := lt_trans hab hbc
            simp [hab, hbc, hac, hac.ne', hbc.ne',
              not_lt_of_ge (le_of_lt hbc), not_lt_of_ge (le_of_lt hac)]
      · have hmid : ¬ (a < c ∧ c < b) := by
          intro h
          exact hab (lt_trans h.1 h.2)
        simp [hab, hmid]
    _ = 2 • weightedOffDiagonal (fun _ => 1) f + 6 • strictTripleSum f := by
      rw [weightedOffDiagonal_one_as_triple, ← strictTriple_middle, ← strictTriple_lower]
      module

lemma sum_cube_decomposition (f : A → R) :
    (∑ a : A, f a) ^ 3 =
      weightedDiagonalTriple (fun _ => 1) f + 3 • weightedOffDiagonal (fun _ => 1) f +
        6 • strictTripleSum f := by
  have hD : diagonalPairSum (fun _ => True) f = ∑ a : A, (1 : R) * f a ^ 2 := by
    rw [diagonalPairSum_single]
    simp [pow_two]
  have hsq : (∑ a : A, (1 : R) * f a ^ 2) * (∑ a : A, f a) =
      weightedDiagonalTriple (fun _ => 1) f + weightedOffDiagonal (fun _ => 1) f := by
    rw [mul_comm, sum_mul_weighted_sq]
  calc
    (∑ a : A, f a) ^ 3 = (∑ a : A, f a) ^ 2 * (∑ a : A, f a) := by ring
    _ = (diagonalPairSum (fun _ => True) f + (2 : ℕ) • strictPairSum f) *
        (∑ a : A, f a) := by rw [sum_sq_diagonal_add_two_strictPairSum]
    _ = _ := by
      rw [add_mul, hD, hsq, two_strictPair_mul_sum]
      module

end RowThreeAlgebra

/-- The sign of a squared letter under the three-alphabet substitution. -/
def superSign2 (h : ℕ) {m : ℕ} (a : Fin (2 * h + m)) :
    MvPolynomial (Fin (2 * h + m)) ℂ :=
  if isTranspose3 h a then -1 else 1

/-- Only ordinary letters can repeat along a row. -/
def ordinaryRowWeight (h : ℕ) {m : ℕ} (a : Fin (2 * h + m)) :
    MvPolynomial (Fin (2 * h + m)) ℂ :=
  if isTranspose3 h a then 0 else 1

lemma superPsum_two_as_weight (h m : ℕ) :
    superPsum h m 2 = ∑ a : Fin (2 * h + m), superSign2 h a * (MvPolynomial.X (R := ℂ) a) ^ 2 := by
  unfold superPsum superSign2
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases ht : isTranspose3 h a <;> simp [ht]

lemma weightedDiagonal_one_add_sign (h m : ℕ) :
    weightedDiagonalTriple (fun _ : Fin (2 * h + m) => (1 : MvPolynomial (Fin (2 * h + m)) ℂ))
        (fun a => MvPolynomial.X (R := ℂ) a) +
      weightedDiagonalTriple (superSign2 h) (fun a => MvPolynomial.X (R := ℂ) a) =
        2 • weightedDiagonalTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) := by
  simp only [weightedDiagonalTriple, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases ht : isTranspose3 h a <;> (simp [superSign2, ordinaryRowWeight, ht]; try ring)

lemma weightedOffDiagonal_one_add_sign (h m : ℕ) :
    weightedOffDiagonal (fun _ : Fin (2 * h + m) => (1 : MvPolynomial (Fin (2 * h + m)) ℂ))
        (fun a => MvPolynomial.X (R := ℂ) a) +
      weightedOffDiagonal (superSign2 h) (fun a => MvPolynomial.X (R := ℂ) a) =
        2 • weightedOffDiagonal (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) := by
  simp only [weightedOffDiagonal, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab : a = b
  · subst b
    simp
  · by_cases ht : isTranspose3 h b <;>
      (simp [hab, superSign2, ordinaryRowWeight, ht]; try ring)

/-- The explicit `h₃` formula in diagonal, exactly-two-equal and strict terms. -/
theorem superPsum_h3_formula (h m : ℕ) :
    (6 : ℂ)⁻¹ • ((superPsum h m 1) ^ 3 + 3 * superPsum h m 1 * superPsum h m 2 +
      2 * superPsum h m 3) =
        weightedDiagonalTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
          weightedOffDiagonal (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
            strictTripleSum (fun a : Fin (2 * h + m) => MvPolynomial.X (R := ℂ) a) := by
  have hp12 : 3 * superPsum h m 1 * superPsum h m 2 =
      3 * (weightedDiagonalTriple (superSign2 h) (fun a => MvPolynomial.X (R := ℂ) a) +
        weightedOffDiagonal (superSign2 h) (fun a => MvPolynomial.X (R := ℂ) a)) := by
    rw [mul_assoc, superPsum_one, superPsum_two_as_weight, sum_mul_weighted_sq]
  have hp3 : superPsum h m 3 =
      weightedDiagonalTriple (fun _ : Fin (2 * h + m) => (1 : MvPolynomial (Fin (2 * h + m)) ℂ))
        (fun a => MvPolynomial.X (R := ℂ) a) := by
    rw [superPsum_three]
    unfold weightedDiagonalTriple
    simp
  rw [hp12, superPsum_one, sum_cube_decomposition, hp3]
  have hd := weightedDiagonal_one_add_sign h m
  have hp := weightedOffDiagonal_one_add_sign h m
  simp only [nsmul_eq_mul] at hd hp
  apply (smul_right_injective (MvPolynomial (Fin (2 * h + m)) ℂ)
    (by norm_num : (6 : ℂ) ≠ 0))
  norm_num [smul_smul]
  simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]
  linear_combination 3 * hd + 3 * hp

section RowThreeRepeats

variable {A R : Type*} [Fintype A] [LinearOrder A] [CommRing R]

/-- A repeated lower letter in a row-valid triple. -/
def lowerRepeatTriple (w f : A → R) : R :=
  ∑ a : A, ∑ b : A, ∑ c : A,
    if a = b ∧ a < c then w a * (f a * f b * f c) else 0

/-- A repeated higher letter in a row-valid triple. -/
def higherRepeatTriple (w f : A → R) : R :=
  ∑ a : A, ∑ b : A, ∑ c : A,
    if a < c ∧ b = c then w c * (f a * f b * f c) else 0

lemma lowerRepeatTriple_as_pairs (w f : A → R) :
    lowerRepeatTriple w f = ∑ a : A, ∑ c : A,
      if a < c then w a * f a ^ 2 * f c else 0 := by
  unfold lowerRepeatTriple
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_eq_single a]
  · simp [pow_two, mul_assoc]
  · intro b _hb hne
    simp [Ne.symm hne]
  · simp

lemma higherRepeatTriple_as_pairs (w f : A → R) :
    higherRepeatTriple w f = ∑ a : A, ∑ c : A,
      if a < c then w c * f a * f c ^ 2 else 0 := by
  unfold higherRepeatTriple
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [Finset.sum_eq_single c]
  · simp [pow_two, mul_assoc]
  · intro b _hb hne
    simp [hne]
  · simp

lemma weightedOffDiagonal_eq_repeats (w f : A → R) :
    weightedOffDiagonal w f = lowerRepeatTriple w f + higherRepeatTriple w f := by
  have hsplit : weightedOffDiagonal w f =
      (∑ a : A, ∑ b : A, if a < b then w b * f a * f b ^ 2 else 0) +
        (∑ a : A, ∑ b : A, if b < a then w b * f a * f b ^ 2 else 0) := by
    unfold weightedOffDiagonal
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    rcases lt_trichotomy a b with hab | hab | hba
    · (simp [hab, hab.ne, not_lt_of_ge (le_of_lt hab), mul_assoc]; ring)
    · subst b
      simp
    · (simp [hba, hba.ne', not_lt_of_ge (le_of_lt hba), mul_assoc]; ring)
  have hswap : (∑ a : A, ∑ b : A, if b < a then w b * f a * f b ^ 2 else 0) =
      ∑ a : A, ∑ b : A, if a < b then w a * f a ^ 2 * f b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    by_cases hab : a < b <;> simp [hab, mul_comm, mul_left_comm, mul_assoc]
  rw [hsplit, hswap, lowerRepeatTriple_as_pairs, higherRepeatTriple_as_pairs]
  module

end RowThreeRepeats

lemma rowThree_mem_iff (c : ℕ × ℕ) :
    c ∈ rowThreeDiagram.cells ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (0, 2) := by
  constructor
  · intro hc
    have hc' : c ∈ YoungDiagram.ofRowLens [3] (by decide) := hc
    rw [YoungDiagram.mem_ofRowLens] at hc'
    obtain ⟨hi, hj⟩ := hc'
    have hi0 : c.1 = 0 := by
      simp only [List.length_singleton] at hi
      omega
    have hj3 : c.2 < 3 := by simpa [hi0] using hj
    have hjcases : c.2 = 0 ∨ c.2 = 1 ∨ c.2 = 2 := by omega
    rcases hjcases with hj0 | hj1 | hj2
    · exact Or.inl (Prod.ext hi0 hj0)
    · exact Or.inr (Or.inl (Prod.ext hi0 hj1))
    · exact Or.inr (Or.inr (Prod.ext hi0 hj2))
  · intro hc
    have hc' : c ∈ YoungDiagram.ofRowLens [3] (by decide) := by
      apply YoungDiagram.mem_ofRowLens.mpr
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    exact hc'

lemma rowThree_cells : rowThreeDiagram.cells = {(0, 0), (0, 1), (0, 2)} := by
  ext c
  rw [rowThree_mem_iff]
  simp

/-- Triples satisfying the two horizontal steps of a three-cell row. -/
abbrev RowThreeLetters (h m : ℕ) :=
  {p : Fin (2 * h + m) × Fin (2 * h + m) × Fin (2 * h + m) //
    rowStep3 h p.1 p.2.1 ∧ rowStep3 h p.2.1 p.2.2}

/-- Three-cell row tableaux are exactly their three letters and two row steps. -/
def rowThreeSuperSSYT3Equiv (h m : ℕ) :
    SuperSSYT3 rowThreeDiagram h m ≃ RowThreeLetters h m where
  toFun T :=
    ⟨(T.evalAt (0, 0) ((rowThree_mem_iff _).mpr (Or.inl rfl)),
      T.evalAt (0, 1) ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl))),
      T.evalAt (0, 2) ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))),
      T.row_step' ((rowThree_mem_iff _).mpr (Or.inl rfl))
        ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl))),
      T.row_step' ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl)))
        ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))⟩
  invFun p :=
    { fill := fun c => if c.val = (0, 0) then p.1.1 else if c.val = (0, 1) then p.1.2.1 else p.1.2.2
      row_step := by
        intro i j hi hi'
        rcases (rowThree_mem_iff _).mp hi with h | h | h <;>
          rcases (rowThree_mem_iff _).mp hi' with h' | h' | h' <;> simp_all
        all_goals first | exact p.property.1 | exact p.property.2
      col_step := by
        intro i j hi hi'
        rcases (rowThree_mem_iff _).mp hi with h | h | h <;>
          rcases (rowThree_mem_iff _).mp hi' with h' | h' | h' <;> simp_all }
  left_inv T := by
    apply SuperSSYT3.ext
    funext c
    rcases (rowThree_mem_iff c.val).mp c.property with hc | hc | hc
    · change (if c.val = (0, 0) then T.evalAt (0, 0) ((rowThree_mem_iff _).mpr (Or.inl rfl))
        else if c.val = (0, 1) then T.evalAt (0, 1) ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl)))
        else T.evalAt (0, 2) ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))) = T.fill c
      rw [ite_eq_left hc]
      exact congrArg T.fill (Subtype.ext hc.symm)
    · change (if c.val = (0, 0) then T.evalAt (0, 0) ((rowThree_mem_iff _).mpr (Or.inl rfl))
        else if c.val = (0, 1) then T.evalAt (0, 1) ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl)))
        else T.evalAt (0, 2) ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))) = T.fill c
      rw [ite_eq_right (by rw [hc]; decide), ite_eq_left hc]
      exact congrArg T.fill (Subtype.ext hc.symm)
    · change (if c.val = (0, 0) then T.evalAt (0, 0) ((rowThree_mem_iff _).mpr (Or.inl rfl))
        else if c.val = (0, 1) then T.evalAt (0, 1) ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl)))
        else T.evalAt (0, 2) ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))) = T.fill c
      rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc]; decide)]
      exact congrArg T.fill (Subtype.ext hc.symm)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl

lemma rowThree3_content {h m : ℕ} (T : SuperSSYT3 rowThreeDiagram h m) :
    T.content =
      Finsupp.single (T.evalAt (0, 0) ((rowThree_mem_iff _).mpr (Or.inl rfl))) 1 +
        Finsupp.single (T.evalAt (0, 1) ((rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl)))) 1 +
          Finsupp.single (T.evalAt (0, 2) ((rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl)))) 1 := by
  classical
  let f : ℕ × ℕ → Fin (2 * h + m) →₀ ℕ := fun c =>
    if hc : c ∈ rowThreeDiagram.cells then Finsupp.single (T.evalAt c hc) 1 else 0
  calc
    T.content = ∑ c ∈ rowThreeDiagram.cells, f c := by
      calc
        T.content = ∑ c : rowThreeDiagram.cells, f c.val := by
          unfold SuperSSYT3.content
          apply Finset.sum_congr rfl
          intro c _hc
          simp [f, SuperSSYT3.evalAt]
        _ = ∑ c ∈ rowThreeDiagram.cells, f c := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach rowThreeDiagram.cells f
    _ = ∑ c ∈ ({(0, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)), f c := by rw [rowThree_cells]
    _ = _ := by
      have h00 : (0, 0) ∈ rowThreeDiagram := (rowThree_mem_iff _).mpr (Or.inl rfl)
      have h01 : (0, 1) ∈ rowThreeDiagram := (rowThree_mem_iff _).mpr (Or.inr (Or.inl rfl))
      have h02 : (0, 2) ∈ rowThreeDiagram := (rowThree_mem_iff _).mpr (Or.inr (Or.inr rfl))
      simp [f, h00, h01, h02, SuperSSYT3.evalAt, add_assoc]

/-- The four equality/order types of a row-valid triple. -/
theorem rowThree_terms (h m : ℕ) :
    (∑ a : Fin (2 * h + m), ∑ b : Fin (2 * h + m), ∑ c : Fin (2 * h + m),
      if rowStep3 h a b ∧ rowStep3 h b c then
        MvPolynomial.X (R := ℂ) a * MvPolynomial.X (R := ℂ) b * MvPolynomial.X (R := ℂ) c
      else 0) =
        weightedDiagonalTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
          lowerRepeatTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
          higherRepeatTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
            strictTripleSum (fun a : Fin (2 * h + m) => MvPolynomial.X (R := ℂ) a) := by
  have hdiag : (∑ a : Fin (2 * h + m), ∑ b : Fin (2 * h + m), ∑ c : Fin (2 * h + m),
      if a = b ∧ b = c then ordinaryRowWeight h a *
        (MvPolynomial.X (R := ℂ) a * MvPolynomial.X (R := ℂ) b * MvPolynomial.X (R := ℂ) c)
      else 0) = weightedDiagonalTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) := by
    unfold weightedDiagonalTriple
    apply Finset.sum_congr rfl
    intro a _ha
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [pow_three, mul_assoc]
      · intro c _hc hne
        simp [Ne.symm hne]
      · simp
    · intro b _hb hne
      simp [Ne.symm hne]
    · simp
  rw [← hdiag]
  unfold lowerRepeatTriple higherRepeatTriple strictTripleSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hle : a ≤ b ∧ b ≤ c
  · rcases hle with ⟨hab, hbc⟩
    by_cases heqab : a = b
    · subst b
      by_cases heqac : a = c
      · subst c
        by_cases ht : isTranspose3 h a <;>
          simp [rowStep3, ordinaryRowWeight, ht]
      · have hlt : a < c := lt_of_le_of_ne hbc heqac
        by_cases ht : isTranspose3 h a <;>
          simp [rowStep3, ordinaryRowWeight, ht, hlt, hlt.ne, hlt.le]
    · by_cases heqbc : b = c
      · subst c
        have hlt : a < b := lt_of_le_of_ne hab heqab
        by_cases ht : isTranspose3 h b <;>
          simp [rowStep3, ordinaryRowWeight, ht, hlt, hlt.ne, hlt.le]
      · have hltab : a < b := lt_of_le_of_ne hab heqab
        have hltbc : b < c := lt_of_le_of_ne hbc heqbc
        simp [rowStep3, hltab, hltbc, heqab, heqbc, hltab.le, hltbc.le]
  · have hnot : ¬ (rowStep3 h a b ∧ rowStep3 h b c) := by
      intro hs
      exact hle ⟨rowStep3_le hs.1, rowStep3_le hs.2⟩
    have hd : ¬ (a = b ∧ b = c) := by
      intro h
      exact hle ⟨h.1.le, h.2.le⟩
    have hlow : ¬ (a = b ∧ a < c) := by
      intro h
      exact hle ⟨h.1.le, h.1 ▸ le_of_lt h.2⟩
    have hhigh : ¬ (a < c ∧ b = c) := by
      intro h
      exact hle ⟨h.2.symm ▸ le_of_lt h.1, h.2.le⟩
    have hstrict : ¬ (a < b ∧ b < c) := by
      intro h
      exact hle ⟨h.1.le, h.2.le⟩
    simp [hnot, hd, hlow, hhigh, hstrict]

/-- The horizontal three-cell generating sum in equality/order components. -/
theorem superSchur3_rowThree_combinatorial (h m : ℕ) :
    superSchur3 rowThreeDiagram h m =
      weightedDiagonalTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
        lowerRepeatTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
        higherRepeatTriple (ordinaryRowWeight h) (fun a => MvPolynomial.X (R := ℂ) a) +
          strictTripleSum (fun a : Fin (2 * h + m) => MvPolynomial.X (R := ℂ) a) := by
  classical
  unfold superSchur3
  calc
    (∑ T : SuperSSYT3 rowThreeDiagram h m, MvPolynomial.monomial T.content (1 : ℂ)) =
        ∑ p : RowThreeLetters h m,
          MvPolynomial.X (R := ℂ) p.1.1 * MvPolynomial.X (R := ℂ) p.1.2.1 *
            MvPolynomial.X (R := ℂ) p.1.2.2 := by
      apply Fintype.sum_equiv (rowThreeSuperSSYT3Equiv h m)
      intro T
      rw [rowThree3_content]
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rfl
    _ = ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * h + m) × Fin (2 * h + m) × Fin (2 * h + m) =>
        rowStep3 h p.1 p.2.1 ∧ rowStep3 h p.2.1 p.2.2),
        MvPolynomial.X (R := ℂ) p.1 * MvPolynomial.X (R := ℂ) p.2.1 * MvPolynomial.X (R := ℂ) p.2.2 := by
      symm
      apply Finset.sum_subtype
      intro p
      simp
    _ = ∑ p : Fin (2 * h + m) × Fin (2 * h + m) × Fin (2 * h + m),
        if rowStep3 h p.1 p.2.1 ∧ rowStep3 h p.2.1 p.2.2 then
          MvPolynomial.X (R := ℂ) p.1 * MvPolynomial.X (R := ℂ) p.2.1 * MvPolynomial.X (R := ℂ) p.2.2
        else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ a : Fin (2 * h + m), ∑ b : Fin (2 * h + m), ∑ c : Fin (2 * h + m),
        if rowStep3 h a b ∧ rowStep3 h b c then
          MvPolynomial.X (R := ℂ) a * MvPolynomial.X (R := ℂ) b * MvPolynomial.X (R := ℂ) c
        else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Fintype.sum_prod_type]
    _ = _ := rowThree_terms h m

/-- Level-3 row instance: `(3)` agrees with `(p₁³ + 3p₁p₂ + 2p₃)/6`. -/
theorem superSchur3_rowThree_eq_superPsum (h m : ℕ) :
    superSchur3 rowThreeDiagram h m =
      (6 : ℂ)⁻¹ • ((superPsum h m 1) ^ 3 + 3 * superPsum h m 1 * superPsum h m 2 +
        2 * superPsum h m 3) := by
  rw [superSchur3_rowThree_combinatorial, superPsum_h3_formula,
    weightedOffDiagonal_eq_repeats]
  ac_rfl

/-- The `(2)·(1) = (3) + (2,1)` polynomial identity in the three-alphabet model. -/
theorem superSchur3Product_rowTwo_oneCell (h m : ℕ) :
    superSchur3Product rowTwoOneCellShape h m =
      superSchur3 rowThreeDiagram h m + superSchur3 lShapeDiagram h m := by
  simp [superSchur3Product, Fin.prod_univ_two, rowTwoOneCellShape]
  rw [superSchur3_rowTwo_eq_superPsum, superSchur3_oneCell_eq_superPsum_one,
    superSchur3_rowThree_eq_superPsum, superSchur3_lShape_eq_superPsum]
  apply (smul_right_injective (MvPolynomial (Fin (2 * h + m)) ℂ)
    (by norm_num : (6 : ℂ) ≠ 0))
  norm_num [smul_smul]
  simp only [MvPolynomial.smul_eq_C_mul]
  have hc : (MvPolynomial.C (1 / 2) : MvPolynomial (Fin (2 * h + m)) ℂ) * 6 = 3 := by
    have h6 : (6 : MvPolynomial (Fin (2 * h + m)) ℂ) = MvPolynomial.C 6 :=
      (map_ofNat MvPolynomial.C 6).symm
    rw [h6, ← MvPolynomial.C_mul]
    norm_num
    exact map_ofNat MvPolynomial.C 3
  simp only [map_ofNat]
  linear_combination (superPsum h m 1 * superPsum h m 2 + superPsum h m 1 ^ 3) * hc

end Saxl

end

end OAI

#print axioms OAI.Saxl.weightedOffDiagonal_eq_repeats
#print axioms OAI.Saxl.sum_mul_weighted_sq
#print axioms OAI.Saxl.weightedOffDiagonal_one_as_triple
#print axioms OAI.Saxl.strictTriple_middle
#print axioms OAI.Saxl.strictTriple_lower
#print axioms OAI.Saxl.two_strictPair_mul_sum
#print axioms OAI.Saxl.sum_cube_decomposition
#print axioms OAI.Saxl.superPsum_h3_formula
#print axioms OAI.Saxl.rowThree_terms
#print axioms OAI.Saxl.superSchur3_rowThree_combinatorial
#print axioms OAI.Saxl.superSchur3_rowThree_eq_superPsum
#print axioms OAI.Saxl.superSchur3Product_rowTwo_oneCell
