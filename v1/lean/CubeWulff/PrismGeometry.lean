module

public import CubeWulff.BoxGeometry
public import CubeWulff.Prism
public import CubeWulff.ScaledAsymmetry
public import CubeWulff.TranslationGeometry
public import CubeWulff.SetScaling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! Actual prisms in coordinate space, with factorized volume and distance. -/

namespace CubeWulff

open MeasureTheory Set
open scoped symmDiff

def prism (m : ℕ) (R : Set (Space m)) (a b : ℝ) : Set (Space (m + 1)) :=
  {x | x (Fin.last m) ∈ Ioo a b ∧ (fun i => x i.castSucc) ∈ R}

private theorem prism_eq_preimage (m : ℕ) (R : Set (Space m)) (a b : ℝ) :
    prism m R a b =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)) ⁻¹'
        (Ioo a b ×ˢ R) := by
  ext x
  simp [prism, MeasurableEquiv.piFinSuccAbove]
  intro _ _
  rfl

theorem volume_prism (m : ℕ) (R : Set (Space m)) (a b : ℝ)
    (hR : NullMeasurableSet R volume) :
    volume (prism m R a b) = ENNReal.ofReal (b - a) * volume R := by
  rw [prism_eq_preimage]
  have hprod : NullMeasurableSet (Ioo a b ×ˢ R) volume :=
    measurableSet_Ioo.nullMeasurableSet.prod hR
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
    (Fin.last m)).measure_preimage hprod]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ioo]

theorem prism_symmDiff_same_interval (m : ℕ) (R S : Set (Space m)) (a b : ℝ) :
    prism m R a b ∆ prism m S a b = prism m (R ∆ S) a b := by
  ext x
  simp only [prism, Set.mem_symmDiff, Set.mem_ofPred_eq]
  tauto

theorem volume_prism_symmDiff (m : ℕ) (R S : Set (Space m)) (a b : ℝ)
    (hR : NullMeasurableSet R volume) (hS : NullMeasurableSet S volume) :
    volume (prism m R a b ∆ prism m S a b) =
      ENNReal.ofReal (b - a) * volume (R ∆ S) := by
  rw [prism_symmDiff_same_interval]
  exact volume_prism m (R ∆ S) a b (hR.symmDiff hS)

def prismLengths (m : ℕ) (c h : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun _ => c) h

noncomputable def prismShift (m : ℕ) (z : Space m) (h : ℝ) : Space (m + 1) :=
  Fin.snoc z (h / 2)

theorem prism_scaledCube_eq_translate_centeredBox (m : ℕ)
    (c h : ℝ) (z : Space m) :
    prism m (scaledCube m c z) 0 h =
      translateSet (centeredBox (m + 1) (prismLengths m c h)) (prismShift m z h) := by
  ext x
  simp only [prism, scaledCube, centeredBox, translateSet, Set.mem_ofPred_eq,
    Set.mem_preimage, Set.mem_Ioo, Set.mem_pi, Set.mem_univ, true_implies,
    Pi.sub_apply, Fin.forall_iff_castSucc, prismLengths, prismShift,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨⟨hx0, hxh⟩, hb⟩
    constructor
    · constructor <;> linarith
    · intro i
      have hi := hb i
      constructor <;> linarith [hi.1, hi.2]
  · rintro ⟨hv, hb⟩
    constructor
    · constructor <;> linarith [hv.1, hv.2]
    · intro i
      have hi := hb i
      constructor <;> linarith [hi.1, hi.2]

theorem alpha_prism_scaledCube (m : ℕ) (c h : ℝ)
    (hc : 0 < c) (hh : 0 < h) (z : Space m)
    (hvol : volume (prism m (scaledCube m c z) 0 h) = 1) :
    alpha (m + 1) (prism m (scaledCube m c z) 0 h) =
      2 * (1 - (min c 1) ^ m * min h 1) := by
  have hcenter : volume (centeredBox (m + 1) (prismLengths m c h)) = 1 := by
    rw [prism_scaledCube_eq_translate_centeredBox,
      volume_translateSet] at hvol
    exact hvol
  have hlen : ∀ i : Fin (m + 1), 0 < prismLengths m c h i := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [prismLengths] using hh
    | cast j => simpa [prismLengths] using hc
  rw [prism_scaledCube_eq_translate_centeredBox, alpha_translateSet]
  rw [alpha_centeredBox (m + 1) (prismLengths m c h) hlen hcenter]
  simp only [Fin.prod_univ_castSucc, prismLengths, Fin.snoc_castSucc,
    Fin.snoc_last, Finset.prod_const, Finset.card_fin]

theorem prism_cube_overlap_beta (m : ℕ) (hm : 0 < m)
    (p : ℝ) (hp : 0 < p) :
    (min (p ^ ((1 : ℝ) / (m : ℝ))) 1) ^ m * min p⁻¹ 1 =
      min p p⁻¹ := by
  let c := p ^ ((1 : ℝ) / (m : ℝ))
  have hcnonneg : 0 ≤ c := (Real.rpow_pos_of_pos hp _).le
  have hmne : m ≠ 0 := Nat.ne_of_gt hm
  have hcpow : c ^ m = p := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hp.le hmne
  by_cases hcase : p ≤ 1
  · have hc : c ≤ 1 := (pow_le_one_iff_of_nonneg hcnonneg hmne).mp (by rw [hcpow]; exact hcase)
    have hpinv : 1 ≤ p⁻¹ := (one_le_inv₀ hp).mpr hcase
    rw [min_eq_left hc, min_eq_right hpinv, min_eq_left (hcase.trans hpinv), hcpow, mul_one]
  · have hpone : 1 ≤ p := le_of_lt (lt_of_not_ge hcase)
    have hc : 1 ≤ c := (one_le_pow_iff_of_nonneg hcnonneg hmne).mp (by rw [hcpow]; exact hpone)
    have hpinv : p⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr hpone
    rw [min_eq_right hc, min_eq_left hpinv, min_eq_right (hpinv.trans hpone), one_pow, one_mul]

theorem volume_unit_scaledCube_prism (m : ℕ) (hm : 0 < m)
    (p : ℝ) (hp : 0 < p) (z : Space m) :
    volume (prism m (scaledCube m (p ^ ((1 : ℝ) / (m : ℝ))) z) 0 p⁻¹) = 1 := by
  let c := p ^ ((1 : ℝ) / (m : ℝ))
  have hc : 0 ≤ c := (Real.rpow_pos_of_pos hp _).le
  have hcpow : c ^ m = p := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hm)
  rw [volume_prism m _ _ _ (measurableSet_scaledCube m c z).nullMeasurableSet,
    volume_scaledCube]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    hcpow, inv_mul_cancel₀ hp.ne']
  norm_num

theorem alpha_unit_scaledCube_prism_eq_beta (m : ℕ) (hm : 0 < m)
    (p : ℝ) (hp : 0 < p) (z : Space m) :
    alpha (m + 1)
      (prism m (scaledCube m (p ^ ((1 : ℝ) / (m : ℝ))) z) 0 p⁻¹) = beta p := by
  have hc : 0 < p ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hp _
  have hh : 0 < p⁻¹ := inv_pos.mpr hp
  rw [alpha_prism_scaledCube m _ _ hc hh z
    (volume_unit_scaledCube_prism m hm p hp z)]
  rw [prism_cube_overlap_beta m hm p hp]
  rfl

/-- The geometric prism comparison in terms of the base's mismatch with
scaled cubes. A separate scaling theorem turns the first term into the
Fraenkel asymmetry of the normalized base. -/
theorem alpha_unit_prism_le_scaledBase (m : ℕ) (hm : 0 < m)
    (R : Set (Space m)) (hR : NullMeasurableSet R volume)
    (p : ℝ) (hp : 0 < p) (hRvol : volume R = ENNReal.ofReal p) :
    alpha (m + 1) (prism m R 0 p⁻¹) ≤
      p⁻¹ * cubeMismatch m R (p ^ ((1 : ℝ) / (m : ℝ))) + beta p := by
  have hPvol : volume (prism m R 0 p⁻¹) = 1 := by
    rw [volume_prism m R 0 p⁻¹ hR, hRvol]
    simp only [sub_zero]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    norm_num
  have hBvol (z : Space m) :
      volume (prism m (scaledCube m (p ^ ((1 : ℝ) / (m : ℝ))) z) 0 p⁻¹) = 1 :=
    volume_unit_scaledCube_prism m hm p hp z
  have hdist (z : Space m) :
      (volume (prism m R 0 p⁻¹ ∆
        prism m (scaledCube m (p ^ ((1 : ℝ) / (m : ℝ))) z) 0 p⁻¹)).toReal =
      p⁻¹ * (volume (R ∆ scaledCube m (p ^ ((1 : ℝ) / (m : ℝ))) z)).toReal := by
    rw [volume_prism_symmDiff m R _ 0 p⁻¹ hR
      (measurableSet_scaledCube m _ z).nullMeasurableSet]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
  have hbound (z : Space m) :
      alpha (m + 1) (prism m R 0 p⁻¹) ≤
        beta p + p⁻¹ * (volume (R ∆ scaledCube m
          (p ^ ((1 : ℝ) / (m : ℝ))) z)).toReal := by
    have h := alpha_lipschitz (m + 1) hPvol (hBvol z)
    rw [alpha_unit_scaledCube_prism_eq_beta m hm p hp z, hdist z] at h
    linarith [abs_le.mp h]
  have hinf : p * (alpha (m + 1) (prism m R 0 p⁻¹) - beta p) ≤
      cubeMismatch m R (p ^ ((1 : ℝ) / (m : ℝ))) := by
    unfold cubeMismatch
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    have hz := hbound z
    have hmul := mul_le_mul_of_nonneg_left
      (show alpha (m + 1) (prism m R 0 p⁻¹) - beta p ≤
        p⁻¹ * (volume (R ∆ scaledCube m
          (p ^ ((1 : ℝ) / (m : ℝ))) z)).toReal by linarith) hp.le
    convert hmul using 1
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hinf (inv_nonneg.mpr hp.le)
  have hid : p⁻¹ * (p * (alpha (m + 1) (prism m R 0 p⁻¹) - beta p)) =
      alpha (m + 1) (prism m R 0 p⁻¹) - beta p := by field_simp
  rw [hid] at hmul
  linarith

/-- The paper's normalized-base comparison for an actual measurable prism. -/
theorem alpha_unit_prism_le_normalizedBase (m : ℕ) (hm : 0 < m)
    (R : Set (Space m)) (hR : NullMeasurableSet R volume)
    (p : ℝ) (hp : 0 < p) (hRvol : volume R = ENNReal.ofReal p) :
    alpha (m + 1) (prism m R 0 p⁻¹) ≤
      alpha m (dilateSet (p ^ ((1 : ℝ) / (m : ℝ)))⁻¹ R) + beta p := by
  let c := p ^ ((1 : ℝ) / (m : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have hcpow : c ^ m = p := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hm)
  have hscale := cubeMismatch_dilateSet (n := m) (inv_pos.mpr hc) R c
  rw [inv_mul_cancel₀ hc.ne', cubeMismatch_one, inv_pow, hcpow] at hscale
  have hgeom := alpha_unit_prism_le_scaledBase m hm R hR p hp hRvol
  change alpha (m + 1) (prism m R 0 p⁻¹) ≤
    p⁻¹ * cubeMismatch m R c + beta p at hgeom
  rw [hscale]
  exact hgeom

theorem volume_normalized_prismBase (m : ℕ) (hm : 0 < m)
    (R : Set (Space m)) (p : ℝ) (hp : 0 < p)
    (hRvol : volume R = ENNReal.ofReal p) :
    volume (dilateSet (p ^ ((1 : ℝ) / (m : ℝ)))⁻¹ R) = 1 := by
  let c := p ^ ((1 : ℝ) / (m : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have hcpow : c ^ m = p := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hm)
  rw [volume_dilateSet (inv_pos.mpr hc) R, hRvol]
  rw [inv_pow, hcpow]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  norm_num

end CubeWulff
