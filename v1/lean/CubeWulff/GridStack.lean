module

public import CubeWulff.GridAnchor
public import CubeWulff.PrismComparison
public import CubeWulff.Algebra
public import Mathlib.Order.Hom.Set

@[expose] public section

/-! Exact positive-section averaging for finite grids and actual unit prisms. -/

namespace CubeWulff.RectangularGrid
open MeasureTheory
open scoped symmDiff

variable {n : ℕ} (G : RectangularGrid (n + 1))

noncomputable def positiveLayers (A : Finset G.Index) : Finset G.LayerIndex := by
  classical
  exact Finset.univ.filter fun j => 0 < G.sectionMass A j

theorem mem_positiveLayers (A : Finset G.Index) (j : G.LayerIndex) :
    j ∈ G.positiveLayers A ↔ 0 < G.sectionMass A j := by
  classical
  simp [positiveLayers]

theorem mass_eq_zero_outside_positiveLayers (A : Finset G.Index)
    {j : G.LayerIndex} (hj : j ∉ G.positiveLayers A) : G.sectionMass A j = 0 := by
  have hh : ¬ 0 < G.sectionMass A j := by rwa [← G.mem_positiveLayers A j]
  exact le_antisymm (le_of_not_gt hh) (G.sectionMass_nonneg A j)

theorem sum_positiveLayers (A : Finset G.Index) (f : G.LayerIndex → ℝ)
    (hf : ∀ j, G.sectionMass A j = 0 → f j = 0) :
    (∑ j ∈ G.positiveLayers A, f j) = ∑ j : G.LayerIndex, f j := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun j _ hj => hf j (G.mass_eq_zero_outside_positiveLayers A hj))

theorem normalized_positive_layer_mass (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) :
    (∑ j ∈ G.positiveLayers A, G.layerWidth j * G.sectionMass A j) = 1 := by
  rw [G.sum_positiveLayers A _ (by intro j hj; simp [hj])]
  exact G.normalized_layer_mass A hvol

def sectionPrism (A : Finset G.Index) (j : G.LayerIndex) : Set (Space (n + 1)) :=
  prism n ((G.baseGrid).realize (G.layerOccupancy A j)) 0 (G.sectionMass A j)⁻¹

theorem volume_sectionPrism (A : Finset G.Index) (j : G.LayerIndex)
    (hp : 0 < G.sectionMass A j) : volume (G.sectionPrism A j) = 1 := by
  rw [sectionPrism, volume_prism n _ _ _
    ((G.baseGrid).measurableSet_realize _).nullMeasurableSet]
  have hv : volume ((G.baseGrid).realize (G.layerOccupancy A j)) =
      ENNReal.ofReal (G.sectionMass A j) := by
    rw [G.sectionMass_eq_baseVolume, ENNReal.ofReal_toReal
      ((G.baseGrid).volume_realize_ne_top _)]
  rw [hv, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  norm_num

theorem alpha_anchorPrism_le_section (A : Finset G.Index)
    (jstar j : G.LayerIndex) (hM : 0 < G.sectionMass A jstar)
    (hp : 0 < G.sectionMass A j) (hpM : G.sectionMass A j ≤ G.sectionMass A jstar) :
    alpha (n + 1) (G.sectionPrism A jstar) ≤ alpha (n + 1) (G.sectionPrism A j) +
      2 * (G.sectionMass A jstar - G.sectionMass A j +
        (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar)) /
        G.sectionMass A jstar := by
  have hd := unit_prism_distance_le
    ((G.baseGrid).measurableSet_realize (G.layerOccupancy A jstar))
    ((G.baseGrid).measurableSet_realize (G.layerOccupancy A j))
    ((G.baseGrid).volume_realize_ne_top _) ((G.baseGrid).volume_realize_ne_top _)
    hM hp hpM (G.sectionMass_eq_baseVolume A j).symm
    (show (volume ((G.baseGrid).realize (G.layerOccupancy A jstar) ∆
      (G.baseGrid).realize (G.layerOccupancy A j))).toReal ≤
      G.sectionMass A jstar - G.sectionMass A j +
        2 * (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) by
      rw [G.section_symmetricDifference_eq_fiberDistance]
      have h := GridFibers.sectionDistance_le_sigma G.baseMass
        (fun b => G.baseMass_nonneg b) (G.fiber A) jstar.val j.val
        (G.sectionMass_eq_fiberMass A jstar).symm rfl
      rwa [← G.sectionMass_eq_fiberMass A j] at h)
  have hl := alpha_lipschitz (n + 1) (G.volume_sectionPrism A jstar hM)
    (G.volume_sectionPrism A j hp)
  change (volume (G.sectionPrism A jstar ∆ G.sectionPrism A j)).toReal ≤ _ at hd
  linarith [abs_le.mp hl]

/-- The actual weighted Step 2 comparison, with no geometric premise left. -/
theorem alpha_anchorPrism_le_average (A : Finset G.Index) (jstar : G.LayerIndex)
    (hvol : volume (G.realize A) = 1) (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar) :
    alpha (n + 1) (G.sectionPrism A jstar) ≤
      (∑ j ∈ G.positiveLayers A, G.layerWidth j * G.sectionMass A j *
        alpha (n + 1) (G.sectionPrism A j)) +
      2 * ((∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
        (G.sectionMass A jstar - G.sectionMass A j)) +
        (GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar)) /
        G.sectionMass A jstar := by
  let μ := fun j => G.layerWidth j * G.sectionMass A j
  let a := fun j => alpha (n + 1) (G.sectionPrism A j)
  let M := G.sectionMass A jstar
  let σ := GridFibers.verticalPerimeter G.baseMass (G.fiber A) - M
  have hterm : (∑ j ∈ G.positiveLayers A, μ j * a jstar) ≤
      ∑ j ∈ G.positiveLayers A, μ j * (a j + 2 * (M - G.sectionMass A j + σ) / M) := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
      (G.alpha_anchorPrism_le_section A jstar j hM ((G.mem_positiveLayers A j).mp hj) (hmax j))
    exact mul_nonneg (G.layerWidth_pos j).le (G.sectionMass_nonneg A j)
  have hmass : (∑ j ∈ G.positiveLayers A, μ j) = 1 := G.normalized_positive_layer_mass A hvol
  have hleft : (∑ j ∈ G.positiveLayers A, μ j * a jstar) = a jstar := by
    rw [← Finset.sum_mul, hmass, one_mul]
  rw [hleft] at hterm
  have hsplit : (∑ j ∈ G.positiveLayers A, μ j *
      (a j + 2 * (M - G.sectionMass A j + σ) / M)) =
      (∑ j ∈ G.positiveLayers A, μ j * a j) +
      2 * ((∑ j : G.LayerIndex, μ j * (M - G.sectionMass A j)) + σ) / M := by
    calc
      _ = (∑ j ∈ G.positiveLayers A, μ j * a j) +
          (2 / M) * ((∑ j ∈ G.positiveLayers A, μ j * (M - G.sectionMass A j)) +
            σ * (∑ j ∈ G.positiveLayers A, μ j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        have he : (∑ j ∈ G.positiveLayers A, μ j * (M - G.sectionMass A j)) =
            ∑ j : G.LayerIndex, μ j * (M - G.sectionMass A j) :=
          G.sum_positiveLayers A _ (by intro j hj; simp [μ, hj])
        rw [hmass, mul_one, he]
        ring
  rw [hsplit] at hterm
  exact hterm

theorem layerOccupancy_empty_of_mass_zero (A : Finset G.Index) (j : G.LayerIndex)
    (hp : G.sectionMass A j = 0) : G.layerOccupancy A j = ∅ := by
  classical
  have hz : (∑ a ∈ G.layerOccupancy A j, (G.baseGrid).cellMass a) = 0 := by
    rw [← (G.baseGrid).volume_realize_real, ← G.sectionMass_eq_baseVolume]
    exact hp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hpos : 0 < (G.baseGrid).cellMass a :=
    Finset.prod_pos (fun i _ => (G.baseGrid).width_pos a i)
  have hle := Finset.single_le_sum (fun b _ => (G.baseGrid).cellMass_nonneg b) ha
  linarith

/-- The exact deficit decomposition into unit-section-prism deficits and the
vertical/profile remainder. Empty sections contribute zero. -/
theorem face_deficit_prism_decomposition (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) (jstar : G.LayerIndex) :
    G.facePerimeter A - ((n : ℝ) + 1) =
      (∑ j ∈ G.positiveLayers A, (G.layerWidth j * G.sectionMass A j) *
        ((G.baseGrid).facePerimeter (G.layerOccupancy A j) / G.sectionMass A j +
          G.sectionMass A j - ((n : ℝ) + 1))) +
      ((GridFibers.verticalPerimeter G.baseMass (G.fiber A) - G.sectionMass A jstar) +
        ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
          (G.sectionMass A jstar - G.sectionMass A j)) := by
  have hd := deficit_decomposition (Finset.univ : Finset G.LayerIndex)
    G.layerWidth (G.sectionMass A)
    (fun j => (G.baseGrid).facePerimeter (G.layerOccupancy A j))
    (GridFibers.verticalPerimeter G.baseMass (G.fiber A)) ((n : ℝ) + 1)
    (by simpa using G.normalized_layer_mass A hvol)
    (by
      intro j _ hp
      rw [G.layerOccupancy_empty_of_mass_zero A j hp]
      simp [facePerimeter])
  rw [G.facePerimeter_eq_slices_add_runs, hd]
  rw [G.sum_positiveLayers A _ (by intro j hj; simp [hj])]
  have he := G.normalized_eta_identity A (G.sectionMass A jstar) hvol
  linarith

end CubeWulff.RectangularGrid

/-! The directed interface formula (19) of Lemma 1. Summation by parts turns the number
of occupied runs in each vertical fiber into the weighted entries and exits. -/

namespace CubeWulff

open Finset MeasureTheory

private def bitMass (b : Bool) : ℝ := if b then 1 else 0

/-- The transition entering an occupied layer from an unoccupied layer. -/
private def entry (a b : Bool) : ℝ := if b && !a then 1 else 0

private theorem starts_ofFn {N : ℕ} (f : Fin (N + 1) → Bool) (a : Bool) :
    (GridFibers.starts a (List.ofFn f) : ℝ) =
      entry a (f 0) + ∑ i : Fin N, entry (f i.castSucc) (f i.succ) := by
  induction N generalizing a with
  | zero =>
    rw [List.ofFn_succ]
    cases f 0 <;> cases a <;> simp [List.ofFn_zero, GridFibers.starts, entry]
  | succ n ih =>
    rw [List.ofFn_succ, GridFibers.starts, Nat.cast_add,
      ih (fun i => f i.succ) (f 0), Fin.sum_univ_succ]
    cases hx : f 0 <;> cases a <;> simp [entry, hx]

private theorem weighted_bits {N : ℕ} (b : Fin (N + 1) → ℝ)
    (s : Fin (N + 2) → ℝ) (h0 : s 0 = 0) (h1 : s (Fin.last _) = 1) :
    (∑ i, (s i.succ - s i.castSucc) * b i) =
      b 0 + ∑ i : Fin N, (1 - s i.succ.castSucc) * (b i.succ - b i.castSucc) := by
  calc
    _ = (∑ i : Fin (N + 1), (1 - s i.castSucc) * b i) -
        (∑ i : Fin (N + 1), (1 - s i.succ) * b i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Fin.sum_univ_succ (fun i : Fin (N + 1) => (1 - s i.castSucc) * b i),
        Fin.sum_univ_castSucc (fun i : Fin (N + 1) => (1 - s i.succ) * b i)]
      simp only [Fin.castSucc_zero, h0, sub_zero, one_mul, Fin.succ_last,
        h1, sub_self, zero_mul, add_zero, Fin.castSucc_succ]
      rw [add_sub_assoc, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl (fun i _ => by ring)

private theorem fiber_directed_variation {N : ℕ} (f : Fin (N + 1) → Bool)
    (μ : Fin (N + 1) → ℝ) (s : Fin (N + 2) → ℝ)
    (h0 : s 0 = 0) (h1 : s (Fin.last _) = 1)
    (hμ : ∀ i, s i.succ - s i.castSucc = μ i) :
    (GridFibers.runs (List.ofFn f) : ℝ) - ∑ i, μ i * bitMass (f i) =
      ∑ i : Fin N, (s i.succ.castSucc * entry (f i.castSucc) (f i.succ) +
        (1 - s i.succ.castSucc) * entry (f i.succ) (f i.castSucc)) := by
  have h := weighted_bits (fun i => bitMass (f i)) s h0 h1
  simp_rw [hμ] at h
  rw [h, GridFibers.runs, starts_ofFn]
  have hstart : entry false (f 0) = bitMass (f 0) := by cases f 0 <;> rfl
  rw [hstart, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases f i.castSucc <;> cases f i.succ <;> simp [bitMass, entry]

namespace RectangularGrid

private theorem realize_sdiff_grid {m : ℕ} (G : RectangularGrid m) (A B : Finset G.Index) :
    G.realize (A \ B) = G.realize A \ G.realize B := by
  classical
  ext x
  simp only [G.mem_realize, Finset.mem_sdiff, Set.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, hxa⟩
    refine ⟨⟨a, ha, hxa⟩, ?_⟩
    rintro ⟨b, hB, hxb⟩
    exact hb ((G.index_unique hxa hxb).symm ▸ hB)
  · rintro ⟨⟨a, ha, hxa⟩, hx⟩
    exact ⟨a, ⟨ha, fun hb => hx ⟨a, hb, hxa⟩⟩, hxa⟩

private theorem section_directed_difference {m : ℕ} (G : RectangularGrid (m + 1))
    (A : Finset G.Index) (i j : G.LayerIndex) :
    (volume (G.baseGrid.realize (G.layerOccupancy A j) \
        G.baseGrid.realize (G.layerOccupancy A i))).toReal =
      ∑ b : G.BaseIndex, G.baseMass b *
        entry (decide (G.join b i ∈ A)) (decide (G.join b j ∈ A)) := by
  classical
  rw [← realize_sdiff_grid, G.baseGrid.volume_realize_real]
  symm
  calc
    _ = ∑ b : G.BaseIndex, if b ∈ G.layerOccupancy A j \ G.layerOccupancy A i
        then G.baseMass b else 0 := by
      apply sum_congr rfl
      intro b _
      by_cases hi : G.join b i ∈ A <;> by_cases hj : G.join b j ∈ A <;>
        simp [entry, Finset.mem_sdiff, G.mem_layerOccupancy, hi, hj]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, baseGrid_cellMass]

/-- List the occupied layers in a fiber along any order-preserving indexing of the cuts. -/
theorem fiber_eq_ofFn_reindex {m N : ℕ} (G : RectangularGrid (m + 1)) (A : Finset G.Index)
    (e : G.LayerIndex ≃o Fin N) (b : G.BaseIndex) :
    G.fiber A b = List.ofFn (fun j : Fin N => decide (G.join b (e.symm j) ∈ A)) := by
  have hc : G.count (Fin.last m) = N := by simpa using Fintype.card_congr e.toEquiv
  have he : e.symm = Fin.castOrderIso hc.symm := Subsingleton.elim _ _
  unfold fiber
  rw [he]
  exact List.ofFn_congr hc _

/-- Formula (19) for a stack, with the layers indexed from bottom to top by
an order isomorphism and with cumulative layer masses `s`. -/
theorem directed_variation_identity {m N : ℕ} (G : RectangularGrid (m + 1))
    (A : Finset G.Index) (e : G.LayerIndex ≃o Fin (N + 1))
    (s : Fin (N + 2) → ℝ) (h0 : s 0 = 0) (h1 : s (Fin.last _) = 1)
    (hμ : ∀ i, s i.succ - s i.castSucc =
      G.layerWidth (e.symm i) * G.sectionMass A (e.symm i)) :
    let R := fun i => G.baseGrid.realize (G.layerOccupancy A (e.symm i))
    GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
      ∑ i, (G.layerWidth (e.symm i) * G.sectionMass A (e.symm i)) * G.sectionMass A (e.symm i) =
      ∑ i : Fin N, (s i.succ.castSucc * (volume (R i.succ \ R i.castSucc)).toReal +
        (1 - s i.succ.castSucc) * (volume (R i.castSucc \ R i.succ)).toReal) := by
  classical
  dsimp only
  let f (b : G.BaseIndex) (i : Fin (N + 1)) := decide (G.join b (e.symm i) ∈ A)
  let μ (i : Fin (N + 1)) := G.layerWidth (e.symm i) * G.sectionMass A (e.symm i)
  have hf b : G.fiber A b = List.ofFn (f b) := G.fiber_eq_ofFn_reindex A e b
  have hp i : G.sectionMass A (e.symm i) = ∑ b, G.baseMass b * bitMass (f b i) := by
    simp [sectionMass, f, bitMass]
  have hpr : (∑ i, μ i * G.sectionMass A (e.symm i)) =
      ∑ b, G.baseMass b * (∑ i, μ i * bitMass (f b i)) := by
    simp_rw [hp, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    ring
  change GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
    (∑ i, μ i * G.sectionMass A (e.symm i)) = _
  rw [hpr, GridFibers.verticalPerimeter, ← sum_sub_distrib]
  simp_rw [hf, ← mul_sub, fiber_directed_variation _ μ s h0 h1 hμ, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [section_directed_difference, mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  change _ = _ * (_ * entry (f b i.castSucc) (f b i.succ)) +
    _ * (_ * entry (f b i.succ) (f b i.castSucc))
  ring

/-- The directed interface identity (19) on a rectangular grid. -/
alias directed_variational_identity := directed_variation_identity

end RectangularGrid
end CubeWulff
