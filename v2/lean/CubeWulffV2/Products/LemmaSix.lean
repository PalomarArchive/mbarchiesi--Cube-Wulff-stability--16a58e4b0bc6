module

public import CubeWulffV2.Products.DeficitIdentity
public import CubeWulffV2.Products.SliceUpper

@[expose] public section

/-! The section perimeter and exact deficit decomposition in Lemma 6. -/

namespace CubeWulffV2.Products

open MeasureTheory Set
open scoped ENNReal

variable {d m : ℕ}

private theorem sliced_eq_and_finite {K : Fin m → Set (Block d)}
    (hK : ∀ i, IsWulffShape (K i))
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) :
    anisoPerimeter (Set.pi univ K) E = ∑ i, slicedPerimeter (K i) i E ∧
      ∀ i, slicedPerimeter (K i) i E ≠ ∞ := by
  have hEq : anisoPerimeter (Set.pi univ K) E = ∑ i, slicedPerimeter (K i) i E := by
    rw [anisoPerimeter_pi_eq_sum_blockPerimeter (fun i => (hK i).zero_mem_closure) E]
    exact Finset.sum_congr rfl fun i _ =>
      le_antisymm (blockPerimeter_le_slicedPerimeter (K i) i hE)
        (slicedPerimeter_le_blockPerimeter (hK i) i hE hb)
  refine ⟨hEq, fun i => ne_top_of_le_ne_top hP ?_⟩
  rw [hEq]
  exact Finset.single_le_sum (f := fun j => slicedPerimeter (K j) j E)
    (fun _ _ => by simp) (Finset.mem_univ i)

/-- Equation (47) on a bounded Borel unit-volume set. Integrating the section quantities
over the set incorporates the factor given by the volume of each section. -/
theorem summed_deficit_identity (hd : 1 ≤ d)
    {K : Fin m → Set (Block d)} (hK : ∀ i, IsWulffShape (K i))
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hvol : volume E = 1) (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) :
    (anisoPerimeter (Set.pi univ K) E).toReal - (d : ℝ) * m =
      -(∑ i, ∫ x in E, Real.log (sectionVolume E i x)) +
        (d : ℝ) * ∑ i, ∫ x in E, sectionDeficit (K i) E i x := by
  obtain ⟨hEq, hS⟩ := sliced_eq_and_finite hK hE hb hP
  have hR : (anisoPerimeter (Set.pi univ K) E).toReal =
      ∑ i, (slicedPerimeter (K i) i E).toReal := by
    rw [hEq, ENNReal.toReal_sum (fun i _ => hS i)]
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hTerm (i : Fin m) :
      (d : ℝ) * (∫ x in E, sectionDeficit (K i) E i x) =
        (slicedPerimeter (K i) i E).toReal - d +
          (∫ x in E, Real.log (sectionVolume E i x)) := by
    rw [integral_sectionDeficit hd (hK i).zero_mem_closure i hE hb (hS i),
      hvol, ENNReal.toReal_one]
    field_simp [hdne]
  rw [hR, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hTerm i),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A section has finite anisotropic perimeter for almost every point in the ordinary
product measure on the complementary blocks, as stated in Lemma 6. -/
theorem ae_finite_perimeter_over_complementary_base
    {K : Fin m → Set (Block d)} (hK : ∀ i, IsWulffShape (K i))
    {E : Set (ProdSpace d m)} (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) (i : Fin m) :
    ∀ᵐ y ∂(Measure.pi (fun _ : ↥({i}ᶜ : Finset (Fin m)) => (volume : Measure (Block d)))),
      anisoPerimeter (K i)
        (blockSection E i (Function.updateFinset (0 : ProdSpace d m) {i}ᶜ y)) ≠ ∞ := by
  have hS := (sliced_eq_and_finite hK hE hb hP).2 i
  have hg := (measurable_anisoPerimeter_blockSection (hK i).zero_mem_closure i hE hb).comp
    (measurable_updateFinset (s := ({i}ᶜ : Finset (Fin m))) (x := (0 : ProdSpace d m)))
  change (∫⁻ y : (↥({i}ᶜ : Finset (Fin m)) → Block d),
      anisoPerimeter (K i)
        (blockSection E i (Function.updateFinset (0 : ProdSpace d m) {i}ᶜ y))
        ∂(Measure.pi (fun _ : ↥({i}ᶜ : Finset (Fin m)) => (volume : Measure (Block d))))) ≠ ∞ at hS
  exact (ae_lt_top hg hS).mono fun _ hy => hy.ne

end CubeWulffV2.Products
