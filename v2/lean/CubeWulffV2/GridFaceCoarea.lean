module

public import CubeWulffV2.GridThreshold

@[expose] public section

/-! Unique grid neighbors and explicit exposed-face semantics at a threshold. -/

namespace CubeWulffV2

open MeasureTheory Set

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

theorem next_right_unique {a b c : G.Index} {i : Fin n}
    (hb : G.Next a b i) (hc : G.Next a c i) : b = c := by
  funext j
  by_cases hj : j = i
  · subst j
    have hbi := hb.1
    have hci := hc.1
    exact Fin.ext (by omega)
  · exact (hb.2 j hj).symm.trans (hc.2 j hj)

theorem next_left_unique {a b c : G.Index} {i : Fin n}
    (hb : G.Next b a i) (hc : G.Next c a i) : b = c := by
  funext j
  by_cases hj : j = i
  · subst j
    have hbi := hb.1
    have hci := hc.1
    exact Fin.ext (by omega)
  · exact (hb.2 j hj).trans (hc.2 j hj).symm

noncomputable def rightNeighbor (a : G.Index) (i : Fin n) : Option G.Index := by
  classical
  exact if h : ∃ b, G.Next a b i then some (Classical.choose h) else none

noncomputable def leftNeighbor (a : G.Index) (i : Fin n) : Option G.Index := by
  classical
  exact if h : ∃ b, G.Next b a i then some (Classical.choose h) else none

theorem rightNeighbor_eq_some_iff (a b : G.Index) (i : Fin n) :
    G.rightNeighbor a i = some b ↔ G.Next a b i := by
  classical
  unfold rightNeighbor
  split_ifs with h
  · constructor
    · intro heq
      have hchoose := Classical.choose_spec h
      exact (Option.some.inj heq).symm ▸ hchoose
    · intro hb
      exact congrArg some (G.next_right_unique (Classical.choose_spec h) hb)
  · constructor
    · intro heq
      cases heq
    · intro hb
      exact (h ⟨b, hb⟩).elim

theorem leftNeighbor_eq_some_iff (a b : G.Index) (i : Fin n) :
    G.leftNeighbor a i = some b ↔ G.Next b a i := by
  classical
  unfold leftNeighbor
  split_ifs with h
  · constructor
    · intro heq
      have hchoose := Classical.choose_spec h
      exact (Option.some.inj heq).symm ▸ hchoose
    · intro hb
      exact congrArg some (G.next_left_unique (Classical.choose_spec h) hb)
  · constructor
    · intro heq
      cases heq
    · intro hb
      exact (h ⟨b, hb⟩).elim

/-- The existential in the actual `facePerimeter` definition checks the
unique right neighbor, if one exists. -/
theorem exists_occupied_next_right_iff (A : Finset G.Index)
    (a : G.Index) (i : Fin n) :
    (∃ b ∈ A, G.Next a b i) ↔
      ∃ b, G.rightNeighbor a i = some b ∧ b ∈ A := by
  constructor
  · rintro ⟨b, hbA, hb⟩
    exact ⟨b, (G.rightNeighbor_eq_some_iff a b i).mpr hb, hbA⟩
  · rintro ⟨b, hb, hbA⟩
    exact ⟨b, hbA, (G.rightNeighbor_eq_some_iff a b i).mp hb⟩

theorem exists_occupied_next_left_iff (A : Finset G.Index)
    (a : G.Index) (i : Fin n) :
    (∃ b ∈ A, G.Next b a i) ↔
      ∃ b, G.leftNeighbor a i = some b ∧ b ∈ A := by
  constructor
  · rintro ⟨b, hbA, hb⟩
    exact ⟨b, (G.leftNeighbor_eq_some_iff a b i).mpr hb, hbA⟩
  · rintro ⟨b, hb, hbA⟩
    exact ⟨b, hbA, (G.leftNeighbor_eq_some_iff a b i).mp hb⟩

noncomputable def neighborBit (E : Set (Space n))
    (o : Option G.Index) (t : ℝ) : ℝ :=
  o.elim 0 (fun b => levelBit (G.occupiedFraction E b) t)

noncomputable def rightFaceFlag (E : Set (Space n)) (t : ℝ)
    (a : G.Index) (i : Fin n) : ℝ := by
  classical
  exact if ∃ b ∈ G.thresholdOccupancy E t, G.Next a b i then 0 else 1

noncomputable def leftFaceFlag (E : Set (Space n)) (t : ℝ)
    (a : G.Index) (i : Fin n) : ℝ := by
  classical
  exact if ∃ b ∈ G.thresholdOccupancy E t, G.Next b a i then 0 else 1

theorem right_face_flag_eq_neighborBit (E : Set (Space n)) (t : ℝ)
    (a : G.Index) (i : Fin n) :
    G.rightFaceFlag E t a i =
      1 - G.neighborBit E (G.rightNeighbor a i) t := by
  classical
  unfold rightFaceFlag
  cases hopt : G.rightNeighbor a i with
  | none =>
      have hnone : ¬ ∃ b ∈ G.thresholdOccupancy E t, G.Next a b i := by
        intro h
        obtain ⟨b, hb, hnext⟩ := h
        have hh := (G.rightNeighbor_eq_some_iff a b i).mpr hnext
        rw [hopt] at hh
        cases hh
      simp [neighborBit, hnone]
  | some b =>
      have hiff : (∃ c ∈ G.thresholdOccupancy E t, G.Next a c i) ↔
          t < G.occupiedFraction E b := by
        rw [G.exists_occupied_next_right_iff]
        simp [hopt, thresholdOccupancy]
      by_cases hb : t < G.occupiedFraction E b
      · simp [neighborBit, hiff.mpr hb, levelBit, hb]
      · simp [neighborBit, hiff, levelBit, hb]

theorem left_face_flag_eq_neighborBit (E : Set (Space n)) (t : ℝ)
    (a : G.Index) (i : Fin n) :
    G.leftFaceFlag E t a i =
      1 - G.neighborBit E (G.leftNeighbor a i) t := by
  classical
  unfold leftFaceFlag
  cases hopt : G.leftNeighbor a i with
  | none =>
      have hnone : ¬ ∃ b ∈ G.thresholdOccupancy E t, G.Next b a i := by
        intro h
        obtain ⟨b, hb, hnext⟩ := h
        have hh := (G.leftNeighbor_eq_some_iff a b i).mpr hnext
        rw [hopt] at hh
        cases hh
      simp [neighborBit, hnone]
  | some b =>
      have hiff : (∃ c ∈ G.thresholdOccupancy E t, G.Next c a i) ↔
          t < G.occupiedFraction E b := by
        rw [G.exists_occupied_next_left_iff]
        simp [hopt, thresholdOccupancy]
      by_cases hb : t < G.occupiedFraction E b
      · simp [neighborBit, hiff.mpr hb, levelBit, hb]
      · simp [neighborBit, hiff, levelBit, hb]

/-- Re-express the actual exposed-face perimeter as a sum over every grid
cell, multiplying each face flag by that cell's occupancy bit. -/
theorem facePerimeter_threshold_eq_bits (E : Set (Space n)) (t : ℝ) :
    G.facePerimeter (G.thresholdOccupancy E t) =
      (∑ a : G.Index, ∑ i : Fin n,
        G.faceArea a i * levelBit (G.occupiedFraction E a) t *
          (G.rightFaceFlag E t a i + G.leftFaceFlag E t a i)) / 2 := by
  classical
  have hbit (a : G.Index) :
      levelBit (G.occupiedFraction E a) t =
        if a ∈ G.thresholdOccupancy E t then 1 else 0 := by
    by_cases ha : a ∈ G.thresholdOccupancy E t
    · have hat : t < G.occupiedFraction E a :=
        (Finset.mem_filter.mp ha).2
      simp [levelBit, hat, ha]
    · have hat : ¬t < G.occupiedFraction E a := by
        intro ht
        apply ha
        simp [thresholdOccupancy, ht]
      simp [levelBit, hat, ha]
  unfold facePerimeter
  change (∑ a ∈ G.thresholdOccupancy E t, ∑ i : Fin n,
      G.faceArea a i *
        (G.rightFaceFlag E t a i + G.leftFaceFlag E t a i)) / 2 = _
  congr 1
  simp_rw [hbit]
  simp only [mul_ite, mul_one, mul_zero]
  simp

noncomputable def orientedFractionCost (E : Set (Space n))
    (a : G.Index) (o : Option G.Index) : ℝ :=
  o.elim (G.occupiedFraction E a)
    (fun b => max (G.occupiedFraction E a - G.occupiedFraction E b) 0)

theorem integrableOn_neighbor_exposed (E : Set (Space n))
    (a : G.Index) (o : Option G.Index) :
    IntegrableOn (fun t : ℝ =>
      levelBit (G.occupiedFraction E a) t *
        (1 - G.neighborBit E o t)) (Set.Ioo (0 : ℝ) 1) := by
  cases o with
  | none =>
      simpa [neighborBit] using integrableOn_levelBit (G.occupiedFraction E a)
  | some b =>
      have ha := integrableOn_levelBit (G.occupiedFraction E a)
      have hb := integrableOn_levelBit (G.occupiedFraction E b)
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
        exact integrableOn_const (by simp [Real.volume_Ioo])
      have hbounded : ∀ t : ℝ, |levelBit (G.occupiedFraction E a) t| ≤ 1 := by
        intro t
        unfold levelBit
        split_ifs <;> norm_num
      have hprod := (hconst.sub hb).bdd_mul ha.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hbounded t)
      change Integrable _ (volume.restrict (Set.Ioo (0 : ℝ) 1))
      simpa only [neighborBit, Option.elim_some, Pi.sub_apply] using hprod

/-- Exact integral of one oriented exposed-face bit, including an exterior
boundary face when no neighboring cell exists. -/
theorem integral_neighbor_exposed (E : Set (Space n))
    (a : G.Index) (o : Option G.Index) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      levelBit (G.occupiedFraction E a) t *
        (1 - G.neighborBit E o t)) =
      G.orientedFractionCost E a o := by
  cases o with
  | none =>
      simpa [neighborBit, orientedFractionCost] using
        integral_levelBit (G.occupiedFraction_nonneg E a)
          (G.occupiedFraction_le_one E a)
  | some b =>
      simpa [neighborBit, orientedFractionCost] using
        integral_levelBit_exposed (G.occupiedFraction_nonneg E a)
          (G.occupiedFraction_le_one E a)
          (G.occupiedFraction_nonneg E b)
          (G.occupiedFraction_le_one E b)

noncomputable def thresholdFaceBitCost (E : Set (Space n))
    (t : ℝ) (a : G.Index) (i : Fin n) : ℝ :=
  G.faceArea a i *
    (levelBit (G.occupiedFraction E a) t *
        (1 - G.neighborBit E (G.rightNeighbor a i) t) +
      levelBit (G.occupiedFraction E a) t *
        (1 - G.neighborBit E (G.leftNeighbor a i) t))

theorem facePerimeter_threshold_eq_faceBitCost (E : Set (Space n)) (t : ℝ) :
    G.facePerimeter (G.thresholdOccupancy E t) =
      (∑ a : G.Index, ∑ i : Fin n, G.thresholdFaceBitCost E t a i) / 2 := by
  rw [G.facePerimeter_threshold_eq_bits]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [G.right_face_flag_eq_neighborBit E t a i,
    G.left_face_flag_eq_neighborBit E t a i]
  unfold thresholdFaceBitCost
  ring

theorem integrableOn_thresholdFaceBitCost (E : Set (Space n))
    (a : G.Index) (i : Fin n) :
    IntegrableOn (fun t => G.thresholdFaceBitCost E t a i)
      (Set.Ioo (0 : ℝ) 1) := by
  unfold thresholdFaceBitCost
  exact ((G.integrableOn_neighbor_exposed E a (G.rightNeighbor a i)).add
    (G.integrableOn_neighbor_exposed E a (G.leftNeighbor a i))).const_mul _

theorem integral_thresholdFaceBitCost (E : Set (Space n))
    (a : G.Index) (i : Fin n) :
    (∫ t in Set.Ioo (0 : ℝ) 1, G.thresholdFaceBitCost E t a i) =
      G.faceArea a i *
        (G.orientedFractionCost E a (G.rightNeighbor a i) +
          G.orientedFractionCost E a (G.leftNeighbor a i)) := by
  unfold thresholdFaceBitCost
  rw [integral_const_mul,
    integral_add
      (G.integrableOn_neighbor_exposed E a (G.rightNeighbor a i))
      (G.integrableOn_neighbor_exposed E a (G.leftNeighbor a i)),
    G.integral_neighbor_exposed E a (G.rightNeighbor a i),
    G.integral_neighbor_exposed E a (G.leftNeighbor a i)]

/-- Exact threshold coarea identity for the actual finite-grid exposed-face
perimeter. Missing neighbors contribute their cell occupancy as exterior
boundary terms; present neighbors contribute oriented positive differences. -/
theorem integral_facePerimeter_threshold (E : Set (Space n)) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      G.facePerimeter (G.thresholdOccupancy E t)) =
      (∑ a : G.Index, ∑ i : Fin n,
        G.faceArea a i *
          (G.orientedFractionCost E a (G.rightNeighbor a i) +
            G.orientedFractionCost E a (G.leftNeighbor a i))) / 2 := by
  have hpoint (t : ℝ) := G.facePerimeter_threshold_eq_faceBitCost E t
  simp_rw [hpoint]
  rw [integral_div]
  rw [integral_finsetSum]
  · apply congrArg (fun x : ℝ => x / 2)
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact G.integral_thresholdFaceBitCost E a i
    · intro i _
      exact G.integrableOn_thresholdFaceBitCost E a i
  · intro a _
    exact integrable_finsetSum _ (fun i _ => G.integrableOn_thresholdFaceBitCost E a i)

end RectangularGrid

end CubeWulffV2
