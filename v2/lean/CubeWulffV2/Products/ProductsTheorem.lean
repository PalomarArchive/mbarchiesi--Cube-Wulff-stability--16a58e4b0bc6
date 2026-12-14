module

public import CubeWulffV2.Products.BoundedCase
public import CubeWulffV2.Products.Truncation
public import CubeWulffV2.Products.Sharpness
public import CubeWulffV2.Products.OneDim

@[expose] public section

/-! Theorem 3: quantitative stability for Wulff shapes that are Cartesian
products of convex sets of dimension `d`, from the quantitative Wulff inequality
in dimension `d`. -/

namespace CubeWulffV2

open MeasureTheory Set Filter
open scoped ENNReal Pointwise symmDiff Topology

variable {d m : ℕ}

/-- Theorem 3, inequality (45), with the constant `c_d` of (58): for
`K = K_1 × ⋯ × K_m` and every set `E ⊂ ℝ^N`, `N = d m`, of finite perimeter with
`|E| = 1`, `δ_K(E) ≥ c_d A_K(E)² / N²`. The only premise is the quantitative
Wulff inequality in dimension `d` with the constant `C_0(d)` of (51). -/
theorem products_stability (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hW : QuantitativeWulff d (fmpConstant d)) {K : Fin m → Set (Block d)}
    (hK : ∀ i, IsWulffShape (K i)) (hKvol : ∀ i, volume (K i) = 1)
    {E : Set (ProdSpace d m)} (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) :
    productConstant d / ((d : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
      (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1 := by
  have hKp : IsWulffShape (Set.pi univ K) := isWulffShape_pi hK
  have hKpvol : volume (Set.pi univ K) = 1 := volume_pi_univ_eq_one hKvol
  obtain ⟨F, hF, hdist, hper⟩ := exists_bounded_unit_approx hd hm hKp hE hvol hP
  have hα : Tendsto (fun k => anisoAsymmetry (Set.pi univ K) (F k)) atTop
      (𝓝 (anisoAsymmetry (Set.pi univ K) E)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using squeeze_zero (fun k => abs_nonneg _)
      (fun k => abs_anisoAsymmetry_sub_le (by rw [hKpvol]; simp)
        (by rw [(hF k).2.2.1]; simp) (by rw [hvol]; simp)) hdist
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (d : ℝ) * m := mul_pos hd' hm'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlim := (hα.pow 2).const_mul (productConstant d / ((d : ℝ) * m) ^ 2)
  refine le_of_tendsto hlim ?_
  filter_upwards [hper (ε * ((d : ℝ) * m)) (mul_pos hε hN)] with k hk
  calc productConstant d / ((d : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) (F k) ^ 2
      ≤ (anisoPerimeter (Set.pi univ K) (F k)).toReal / ((d : ℝ) * m) - 1 :=
        products_stability_of_bounded hd hm hW hK hKvol (hF k).1 (hF k).2.1 (hF k).2.2.1
          (hF k).2.2.2
    _ ≤ ((anisoPerimeter (Set.pi univ K) E).toReal + ε * ((d : ℝ) * m)) / ((d : ℝ) * m) - 1 := by
        gcongr
    _ = (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1 + ε := by
        field_simp
        ring

/-- Theorem 3 for `d = 1`, where no external premise is needed. -/
theorem products_stability_one (hm : 1 ≤ m) {K : Fin m → Set (Block 1)}
    (hK : ∀ i, IsWulffShape (K i)) (hKvol : ∀ i, volume (K i) = 1)
    {E : Set (ProdSpace 1 m)} (hE : NullMeasurableSet E volume) (hvol : volume E = 1)
    (hP : anisoPerimeter (Set.pi univ K) E ≠ ∞) :
    productConstant 1 / ((1 : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
      (anisoPerimeter (Set.pi univ K) E).toReal / ((1 : ℝ) * m) - 1 := by
  simpa using products_stability le_rfl hm quantitativeWulff_one hK hKvol hE hvol hP

/-- Theorem 3: for every `d ≥ 1` there is a constant `c > 0` (namely `c_d`) such
that (45) holds for every `m ≥ 1` and every product `K = K_1 × ⋯ × K_m`; and for
`m` even no constant larger than `1 / (2 N²)` can replace `c_d / N²`. The premise
is the quantitative Wulff inequality in dimension `d`. -/
theorem theoremThree (hd : 1 ≤ d) (hW : QuantitativeWulff d (fmpConstant d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ), 1 ≤ m → ∀ K : Fin m → Set (Block d),
      (∀ i, IsWulffShape (K i)) → (∀ i, volume (K i) = 1) →
      (∀ E : Set (ProdSpace d m), NullMeasurableSet E volume → volume E = 1 →
        anisoPerimeter (Set.pi univ K) E ≠ ∞ →
        c / ((d : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
          (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1) ∧
      (Even m → ∀ c' : ℝ,
        (∀ E : Set (ProdSpace d m), MeasurableSet E → volume E = 1 →
          anisoPerimeter (Set.pi univ K) E ≠ ∞ →
          c' * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
            (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1) →
        c' ≤ 1 / (2 * ((d : ℝ) * m) ^ 2)) :=
  ⟨productConstant d, productConstant_pos hd, fun m hm K hK hKvol =>
    ⟨fun _ hE hvol hP => products_stability hd hm hW hK hKvol hE hvol hP,
      fun hev c' hc' => products_sharpness hd (by omega) hev hK hKvol c' hc'⟩⟩

/-- Theorem 3 for `d = 1`, with no external premise. -/
theorem theoremThree_one :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ), 1 ≤ m → ∀ K : Fin m → Set (Block 1),
      (∀ i, IsWulffShape (K i)) → (∀ i, volume (K i) = 1) →
      (∀ E : Set (ProdSpace 1 m), NullMeasurableSet E volume → volume E = 1 →
        anisoPerimeter (Set.pi univ K) E ≠ ∞ →
        c / (((1 : ℕ) : ℝ) * m) ^ 2 * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
          (anisoPerimeter (Set.pi univ K) E).toReal / (((1 : ℕ) : ℝ) * m) - 1) ∧
      (Even m → ∀ c' : ℝ,
        (∀ E : Set (ProdSpace 1 m), MeasurableSet E → volume E = 1 →
          anisoPerimeter (Set.pi univ K) E ≠ ∞ →
          c' * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
            (anisoPerimeter (Set.pi univ K) E).toReal / (((1 : ℕ) : ℝ) * m) - 1) →
        c' ≤ 1 / (2 * (((1 : ℕ) : ℝ) * m) ^ 2)) :=
  theoremThree le_rfl quantitativeWulff_one

end CubeWulffV2
