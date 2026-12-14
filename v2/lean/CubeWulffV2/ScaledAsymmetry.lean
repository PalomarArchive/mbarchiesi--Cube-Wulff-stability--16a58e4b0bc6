module

public import CubeWulffV2.Asymmetry
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Asymmetry with a varying reference volume.  These estimates concern actual
Lebesgue-measurable cubes and arbitrary finite-volume sets, not abstract errors.
They allow recovery sequences to remain unnormalised. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped symmDiff

def scaledCube (n : ℕ) (r : ℝ) (z : Space n) : Set (Space n) :=
  Set.pi Set.univ (fun i => Set.Ioo (z i - r / 2) (z i + r / 2))

noncomputable def cubeMismatch (n : ℕ) (E : Set (Space n)) (r : ℝ) : ℝ :=
  sInf (Set.range fun z : Space n => (volume (E ∆ scaledCube n r z)).toReal)

theorem scaledCube_one (n : ℕ) (z : Space n) :
    scaledCube n 1 z = translatedCube n z := (translatedCube_eq_pi n z).symm

theorem cubeMismatch_one (n : ℕ) (E : Set (Space n)) :
    cubeMismatch n E 1 = alpha n E := by
  simp only [cubeMismatch, scaledCube_one, alpha]

theorem measurableSet_scaledCube (n : ℕ) (r : ℝ) (z : Space n) :
    MeasurableSet (scaledCube n r z) := by
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

theorem volume_scaledCube (n : ℕ) (r : ℝ) (z : Space n) :
    volume (scaledCube n r z) = ENNReal.ofReal r ^ n := by
  rw [scaledCube, volume_pi_pi]
  simp only [Real.volume_Ioo]
  have h (i : Fin n) : z i + r / 2 - (z i - r / 2) = r := by ring
  simp_rw [h]
  simp

theorem volume_scaledCube_ne_top (n : ℕ) (r : ℝ) (z : Space n) :
    volume (scaledCube n r z) ≠ ⊤ := by
  rw [volume_scaledCube]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem volume_scaledCube_real (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (z : Space n) :
    (volume (scaledCube n r z)).toReal = r ^ n := by
  simp [volume_scaledCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

theorem scaledCube_mono (n : ℕ) {r s : ℝ} (hrs : r ≤ s) (z : Space n) :
    scaledCube n r z ⊆ scaledCube n s z := by
  intro x hx i hi
  have hx' := hx i hi
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

theorem scaledCube_symmDiff (n : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (z : Space n) :
    (volume (scaledCube n r z ∆ scaledCube n s z)).toReal = |r ^ n - s ^ n| := by
  have main {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
      (volume (scaledCube n r z ∆ scaledCube n s z)).toReal = s ^ n - r ^ n := by
    have hsub := scaledCube_mono n hrs z
    rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hsub, Set.empty_union]
    change volume.real (scaledCube n s z \ scaledCube n r z) = _
    rw [measureReal_sdiff hsub (measurableSet_scaledCube n r z)
      (volume_scaledCube_ne_top n s z)]
    simp only [Measure.real, volume_scaledCube_real n hr, volume_scaledCube_real n hs]
  rcases le_total r s with hrs | hsr
  · rw [main hr hs hrs, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr hrs n))]
    ring
  · rw [symmDiff_comm, main hs hr hsr,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hsr n))]

theorem cubeMismatch_nonneg (n : ℕ) (E : Set (Space n)) (r : ℝ) :
    0 ≤ cubeMismatch n E r := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  exact ENNReal.toReal_nonneg

theorem cubeMismatch_le_candidate (n : ℕ) (E : Set (Space n)) (r : ℝ) (z : Space n) :
    cubeMismatch n E r ≤ (volume (E ∆ scaledCube n r z)).toReal := by
  have h : BddBelow (Set.range fun w : Space n =>
      (volume (E ∆ scaledCube n r w)).toReal) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact ENNReal.toReal_nonneg
  exact csInf_le h ⟨z, rfl⟩

/-- Joint continuity estimate for the set and the reference cube's volume. -/
theorem cubeMismatch_lipschitz (n : ℕ) {E F : Set (Space n)}
    (hE : volume E ≠ ⊤) (hF : volume F ≠ ⊤)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |cubeMismatch n E r - cubeMismatch n F s| ≤
      (volume (E ∆ F)).toReal + |r ^ n - s ^ n| := by
  have one_way {E F : Set (Space n)} (hE : volume E ≠ ⊤) (hF : volume F ≠ ⊤)
      {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
      cubeMismatch n E r ≤ cubeMismatch n F s +
        ((volume (E ∆ F)).toReal + |r ^ n - s ^ n|) := by
    suffices hh : cubeMismatch n E r -
        ((volume (E ∆ F)).toReal + |r ^ n - s ^ n|) ≤ cubeMismatch n F s by linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    have h₁ := measureReal_symmDiff_le (μ := volume) (s := E) (t := F)
      (scaledCube n r z) hE hF
    have h₂ := measureReal_symmDiff_le (μ := volume) (s := F)
      (t := scaledCube n s z) (scaledCube n r z) hF (volume_scaledCube_ne_top n s z)
    simp only [Measure.real] at h₁ h₂
    rw [scaledCube_symmDiff n hs hr z, abs_sub_comm (s ^ n) (r ^ n)] at h₂
    have h₃ := cubeMismatch_le_candidate n E r z
    linarith
  have h₁ := one_way hE hF hr hs
  have h₂ := one_way hF hE hs hr
  rw [symmDiff_comm F E, abs_sub_comm (s ^ n) (r ^ n)] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cubeMismatch_alpha_bound (n : ℕ) {E F : Set (Space n)}
    (hE : volume E = 1) (hF : volume F ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    |cubeMismatch n F r - alpha n E| ≤
      (volume (F ∆ E)).toReal + |r ^ n - 1| := by
  have he : volume E ≠ ⊤ := by rw [hE]; norm_num
  simpa only [cubeMismatch_one, one_pow] using
    cubeMismatch_lipschitz n hF he hr (show (0 : ℝ) ≤ 1 by norm_num)

end CubeWulffV2
