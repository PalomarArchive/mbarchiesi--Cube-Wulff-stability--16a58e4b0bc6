module

public import CubeWulffV2.PerimeterCalculus
public import CubeWulffV2.SetScaling
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Homogeneity of the dual directional variations and the cube perimeter. -/

namespace CubeWulffV2

open MeasureTheory
open scoped ENNReal Pointwise

theorem dilateSet_eq_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (E : Set (Space n)) :
    dilateSet a E = a • E := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  simp [dilateSet, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm]

private def pullTest {n : ℕ} {a : ℝ} (ha : 0 < a) (φ : PerimeterTest n) :
    PerimeterTest n :=
  ⟨fun y => φ.val (a • y),
    by simpa [Function.comp] using! φ.property.1.comp (contDiff_const_smul a),
    φ.property.2.1.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne'),
    fun y => φ.property.2.2 _⟩

private theorem pullTest_surjective {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Function.Surjective (pullTest (n := n) ha) := by
  intro φ
  refine ⟨pullTest (inv_pos.mpr ha) φ, Subtype.ext ?_⟩
  funext x
  simp [pullTest, smul_smul, ha.ne']

private theorem testIntegral_dilateSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (E : Set (Space n)) (i : Fin n) (φ : PerimeterTest n) :
    (∫ x in dilateSet a E, (fderiv ℝ φ.val x) (Pi.single i 1)) =
      a ^ (n - 1) * ∫ x in E, (fderiv ℝ (pullTest ha φ).val x) (Pi.single i 1) := by
  let f := fun x : Space n => (fderiv ℝ φ.val x) (Pi.single i 1)
  have hderiv (x : Space n) : (fderiv ℝ (pullTest ha φ).val x) (Pi.single i 1) =
      a * f (a • x) := by
    have h := fderiv_comp_smul (𝕜 := ℝ) (f := φ.val) (x := x) a
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1)) h
  have hchange : (∫ x in E, f (a • x)) = (a ^ n)⁻¹ * ∫ x in a • E, f x := by
    simpa [Space] using Measure.setIntegral_comp_smul_of_pos volume f E ha
  have hpow : a ^ (n - 1) * a = a ^ n := by
    rw [← pow_succ]; congr 1; omega
  rw [dilateSet_eq_smul ha, integral_congr_ae (Filter.Eventually.of_forall hderiv),
    integral_const_mul, hchange, ← mul_assoc, hpow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

/-- Scaling the set multiplies its directional variation by the surface Jacobian. -/
theorem directionalVariation_dilateSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (E : Set (Space n)) (i : Fin n) :
    directionalVariation (dilateSet a E) i =
      ENNReal.ofReal (a ^ (n - 1)) * directionalVariation E i := by
  unfold directionalVariation
  simp_rw [testIntegral_dilateSet hn ha E i, abs_mul, abs_of_pos (pow_pos ha _),
    ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  rw [← ENNReal.mul_iSup]
  congr 1
  exact (pullTest_surjective ha).iSup_comp (fun φ : PerimeterTest n =>
    ENNReal.ofReal |∫ x in E, (fderiv ℝ φ.val x) (Pi.single i 1)|)

theorem perimeterENN_dilateSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (E : Set (Space n)) :
    perimeterENN (dilateSet a E) = ENNReal.ofReal (a ^ (n - 1)) * perimeterENN E := by
  unfold perimeterENN
  simp_rw [directionalVariation_dilateSet hn ha]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem perimeter_dilateSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (E : Set (Space n)) : perimeter (dilateSet a E) = a ^ (n - 1) * perimeter E := by
  rw [perimeter, perimeterENN_dilateSet hn ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  rfl

theorem HasFinitePerimeter.dilateSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {E : Set (Space n)} (hE : HasFinitePerimeter E) : HasFinitePerimeter (dilateSet a E) := by
  constructor
  · have h := hE.1.preimage (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space n)) (inv_ne_zero ha.ne'))
    simpa [CubeWulffV2.dilateSet, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  · rw [perimeterENN_dilateSet hn ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.2

end CubeWulffV2
