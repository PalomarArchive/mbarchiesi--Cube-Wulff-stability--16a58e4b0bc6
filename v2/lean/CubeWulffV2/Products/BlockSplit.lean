module

public import CubeWulffV2.Products.Basics

@[expose] public section

/-! Since `K` is a product, `h_K(ν) = ∑ h_{K_i}(ν_i)`: the perimeter splits into the
contributions of the blocks. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

variable {d m : ℕ}

private theorem isAddHaarMeasure_volume_prodSpace :
    (volume : Measure (ProdSpace d m)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (Block d)))

attribute [local instance] isAddHaarMeasure_volume_prodSpace

theorem blockDivergence_zero (i : Fin m) (x : ProdSpace d m) :
    blockDivergence i (fun _ : ProdSpace d m => (0 : Block d)) x = 0 := by
  simp [blockDivergence, divergence_zero]

theorem isBlockTestField_zero {L : Set (Block d)} (h : (0 : Block d) ∈ closure L) :
    IsBlockTestField L (fun _ : ProdSpace d m => (0 : Block d)) := by
  exact ⟨contDiff_const, HasCompactSupport.zero, fun _ => h⟩

theorem le_blockPerimeter {L : Set (Block d)} {i : Fin m} {E : Set (ProdSpace d m)}
    {ξ : ProdSpace d m → Block d} (hξ : IsBlockTestField L ξ) :
    ENNReal.ofReal (∫ x in E, blockDivergence i ξ x) ≤ blockPerimeter L i E := by
  exact le_iSup₂
    (f := fun ξ (_ : IsBlockTestField L ξ) => ENNReal.ofReal (∫ x in E, blockDivergence i ξ x))
    ξ hξ

theorem continuous_blockDivergence (i : Fin m) {ξ : ProdSpace d m → Block d}
    (hξ : ContDiff ℝ 1 ξ) : Continuous (blockDivergence i ξ) := by
  have h_eq : blockDivergence i ξ =
      fun x => ∑ k, fderiv ℝ ξ x (Pi.single i (Pi.single k 1)) k := by
    ext x
    exact blockDivergence_eq (hξ.differentiable one_ne_zero x) i
  rw [h_eq]
  refine continuous_finsetSum _ fun k _ => ?_
  have hf : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  exact (continuous_apply k).comp (hf.clm_apply continuous_const)

theorem hasCompactSupport_blockDivergence (i : Fin m) {ξ : ProdSpace d m → Block d}
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) :
    HasCompactSupport (blockDivergence i ξ) := by
  have h_eq : blockDivergence i ξ =
      (fun L : ProdSpace d m →L[ℝ] Block d =>
        ∑ k, L (Pi.single i (Pi.single k 1)) k) ∘ fderiv ℝ ξ := by
    ext x
    exact blockDivergence_eq (hξ.differentiable one_ne_zero x) i
  rw [h_eq]
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (by simp)

theorem integrable_blockDivergence (i : Fin m) {ξ : ProdSpace d m → Block d}
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) :
    Integrable (blockDivergence i ξ) volume := by
  exact (continuous_blockDivergence i hξ).integrable_of_hasCompactSupport
    (hasCompactSupport_blockDivergence i hξ hc)

theorem IsTestField.isBlockTestField_pi {K : Fin m → Set (Block d)}
    {X : ProdSpace d m → ProdSpace d m} (hX : IsTestField (Set.pi univ K) X) (i : Fin m) :
    IsBlockTestField (K i) (fun x => X x i) := by
  refine ⟨contDiff_pi.1 hX.contDiff i, ?_, ?_⟩
  · exact hX.hasCompactSupport.comp_left (g := fun v : ProdSpace d m => v i) rfl
  · intro x
    have hx := hX.mem_closure x
    rw [closure_pi_set] at hx
    exact hx i (mem_univ i)

theorem isTestField_pi_of_isBlockTestField {K : Fin m → Set (Block d)}
    {ξ : Fin m → ProdSpace d m → Block d} (hξ : ∀ i, IsBlockTestField (K i) (ξ i)) :
    IsTestField (Set.pi univ K) (fun x i => ξ i x) := by
  refine ⟨contDiff_pi.2 fun i => (hξ i).contDiff, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_iUnion fun i => (hξ i).hasCompactSupport)
      fun x hx => ?_
    funext i
    simp only [mem_iUnion, not_exists] at hx
    exact image_eq_zero_of_notMem_tsupport (hx i)
  · intro x
    rw [closure_pi_set, mem_univ_pi]
    intro i
    exact (hξ i).mem_closure x

private theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (by gcongr)

private theorem blockPerimeter_add_le {L : Set (Block d)} (hL : (0 : Block d) ∈ closure L)
    {i : Fin m} {E : Set (ProdSpace d m)} {B C : ℝ≥0∞}
    (h : ∀ ξ, IsBlockTestField L ξ →
      ENNReal.ofReal (∫ x in E, blockDivergence i ξ x) + B ≤ C) :
    blockPerimeter L i E + B ≤ C := by
  have h0 : IsBlockTestField L (fun _ : ProdSpace d m => (0 : Block d)) := isBlockTestField_zero hL
  have hBC : B ≤ C := le_add_self.trans (h _ h0)
  rcases eq_or_ne B ∞ with rfl | hB
  · rw [top_le_iff.1 hBC]
    exact le_top
  · have hle : blockPerimeter L i E ≤ C - B :=
      iSup₂_le fun ξ hξ => ENNReal.le_sub_of_add_le_right hB (h ξ hξ)
    exact (by gcongr : blockPerimeter L i E + B ≤ C - B + B).trans (tsub_add_cancel_of_le hBC).le

private theorem sum_blockPerimeter_add_le {K : Fin m → Set (Block d)}
    (hK : ∀ i, (0 : Block d) ∈ closure (K i)) (E : Set (ProdSpace d m))
    (s : Finset (Fin m)) {D C : ℝ≥0∞}
    (h : ∀ ξ : Fin m → ProdSpace d m → Block d, (∀ i ∈ s, IsBlockTestField (K i) (ξ i)) →
      D + ∑ i ∈ s, ENNReal.ofReal (∫ x in E, blockDivergence i (ξ i) x) ≤ C) :
    D + ∑ i ∈ s, blockPerimeter (K i) i E ≤ C := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    simpa using h (fun _ _ => 0) (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc]
    refine ih fun ξ hξ => ?_
    rw [add_right_comm, add_comm]
    refine blockPerimeter_add_le (hK a) fun η hη => ?_
    let ξ' : Fin m → ProdSpace d m → Block d := Function.update ξ a η
    have hξ' : ∀ i ∈ insert a s, IsBlockTestField (K i) (ξ' i) := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simpa [ξ'] using hη
      · have hia : i ≠ a := fun h' => ha (h' ▸ hi)
        simpa [ξ', hia] using hξ i hi
    have hsum : ∑ i ∈ insert a s, ENNReal.ofReal (∫ x in E, blockDivergence i (ξ' i) x) =
        ENNReal.ofReal (∫ x in E, blockDivergence a η x) +
          ∑ i ∈ s, ENNReal.ofReal (∫ x in E, blockDivergence i (ξ i) x) := by
      rw [Finset.sum_insert ha]
      congr 1
      · simp [ξ']
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h' => ha (h' ▸ hi)
        simp [ξ', hia]
    refine le_trans (le_of_eq ?_) (h ξ' hξ')
    rw [hsum]
    ring

theorem anisoPerimeter_pi_eq_sum_blockPerimeter {K : Fin m → Set (Block d)}
    (hK : ∀ i, (0 : Block d) ∈ closure (K i)) (E : Set (ProdSpace d m)) :
    anisoPerimeter (Set.pi univ K) E = ∑ i, blockPerimeter (K i) i E := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun X hX => ?_
    have hdiv : ∀ x, divergence X x = ∑ i, blockDivergence i (fun y => X y i) x :=
      fun x => divergence_prodSpace (hX.contDiff.differentiable one_ne_zero x)
    have hint : ∫ x in E, divergence X x =
        ∑ i, ∫ x in E, blockDivergence i (fun y => X y i) x := by
      simp_rw [hdiv]
      refine integral_finsetSum _ fun i _ => ?_
      have hi := hX.isBlockTestField_pi i
      exact (integrable_blockDivergence i hi.contDiff hi.hasCompactSupport).integrableOn
    rw [hint]
    refine (ofReal_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => le_blockPerimeter (hX.isBlockTestField_pi i)
  · have h := sum_blockPerimeter_add_le hK E Finset.univ (D := 0)
      (C := anisoPerimeter (Set.pi univ K) E) ?_
    · simpa using h
    · intro ξ hξ
      rw [zero_add]
      let ξ' : Fin m → ProdSpace d m → Block d := fun i =>
        if 0 ≤ ∫ x in E, blockDivergence i (ξ i) x then ξ i else fun _ => 0
      have hξ' : ∀ i, IsBlockTestField (K i) (ξ' i) := by
        intro i
        dsimp [ξ']
        split_ifs
        · exact hξ i (Finset.mem_univ i)
        · exact isBlockTestField_zero (hK i)
      have hnonneg : ∀ i, 0 ≤ ∫ x in E, blockDivergence i (ξ' i) x := by
        intro i
        dsimp [ξ']
        split_ifs with hi
        · exact hi
        · simp [blockDivergence_zero]
      have hofReal : ∀ i, ENNReal.ofReal (∫ x in E, blockDivergence i (ξ i) x) =
          ENNReal.ofReal (∫ x in E, blockDivergence i (ξ' i) x) := by
        intro i
        dsimp [ξ']
        split_ifs with hi
        · rfl
        · simp [blockDivergence_zero, ENNReal.ofReal_eq_zero.2 (le_of_not_ge hi)]
      simp_rw [hofReal]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
      let X : ProdSpace d m → ProdSpace d m := fun x i => ξ' i x
      have hX : IsTestField (Set.pi univ K) X := isTestField_pi_of_isBlockTestField hξ'
      have hdiv : ∀ x, divergence X x = ∑ i, blockDivergence i (ξ' i) x :=
        fun x => divergence_prodSpace (hX.contDiff.differentiable one_ne_zero x)
      have hint : ∫ x in E, divergence X x = ∑ i, ∫ x in E, blockDivergence i (ξ' i) x := by
        simp_rw [hdiv]
        refine integral_finsetSum _ fun i _ => ?_
        exact (integrable_blockDivergence i (hξ' i).contDiff (hξ' i).hasCompactSupport).integrableOn
      rw [← hint]
      exact le_anisoPerimeter hX

end CubeWulffV2
