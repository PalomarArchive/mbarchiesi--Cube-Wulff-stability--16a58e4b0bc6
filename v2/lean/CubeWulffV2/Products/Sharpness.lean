module

public import CubeWulffV2.Products.BlockSplit
public import CubeWulffV2.Products.Fubini
public import CubeWulffV2.Products.SliceUpper
public import CubeWulffV2.Products.Scaling
public import CubeWulffV2.Products.WulffShapePerimeter
public import CubeWulffV2.Sharpness

@[expose] public section

/-! Step 3 of the proof of Theorem 3: for `m` even the order `N⁻²` is optimal. -/

namespace CubeWulffV2

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology
open Filter

variable {d m : ℕ}

namespace ProductsSharpness

/-- The sign `+1` on the first `k` indices of `Fin (k + k)`, `-1` on the last `k`. -/
noncomputable def sgn (k : ℕ) (i : Fin (k + k)) : ℝ := if (i : ℕ) < k then 1 else -1

theorem prod_sgn {β : Type*} [CommMonoid β] (k : ℕ) (g : ℝ → β) :
    ∏ i : Fin (k + k), g (sgn k i) = g 1 ^ k * g (-1) ^ k := by
  rw [Fin.prod_univ_add]
  simp [sgn]

theorem sum_sgn {β : Type*} [AddCommMonoid β] (k : ℕ) (g : ℝ → β) :
    ∑ i : Fin (k + k), g (sgn k i) = k • g 1 + k • g (-1) := by
  rw [Fin.sum_univ_add]
  simp [sgn]

open Classical in
/-- The section of a product set through `x` parallel to the `i`-th block. -/
theorem blockSection_pi (A : Fin m → Set (Block d)) (i : Fin m) (x : ProdSpace d m) :
    blockSection (Set.pi univ A) i x = if ∀ j, j ≠ i → x j ∈ A j then A i else ∅ := by
  ext ζ
  simp only [blockSection, mem_ofPred_eq, mem_univ_pi]
  split_ifs with hx
  · constructor
    · intro h; simpa using h i
    · intro h j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h
      · simpa [Function.update_of_ne hj] using hx j hj
  · simp only [mem_empty_iff_false, iff_false]
    intro h
    push Not at hx
    obtain ⟨j, hj, hjA⟩ := hx
    exact hjA (by simpa [Function.update_of_ne hj] using h j)

/-- The sliced perimeter of a product set. -/
theorem slicedPerimeter_pi (L : Set (Block d)) (A : Fin m → Set (Block d)) (i : Fin m)
    (hA : MeasurableSet (Set.pi univ A)) (h0 : volume (A i) ≠ 0) (htop : volume (A i) ≠ ∞)
    (hP : anisoPerimeter L (A i) ≠ ∞) :
    slicedPerimeter L i (Set.pi univ A) =
      anisoPerimeter L (A i) / volume (A i) * volume (Set.pi univ A) := by
  set c := anisoPerimeter L (A i) / volume (A i) with hc
  have hpt : ∀ x : ProdSpace d m, anisoPerimeter L (blockSection (Set.pi univ A) i x) =
      c * volume (blockSection (Set.pi univ A) i x) := by
    intro x
    rw [blockSection_pi]
    split_ifs
    · rw [hc, ENNReal.div_mul_cancel h0 htop]
    · rw [anisoPerimeter_of_volume_eq_zero measure_empty, measure_empty, mul_zero]
  have hcne : c ≠ ∞ := ENNReal.div_ne_top hP h0
  unfold slicedPerimeter
  simp_rw [hpt]
  rw [volume_eq_lmarginal_blockSection hA i 0]
  unfold lmarginal
  exact lintegral_const_mul' _ _ hcne

end ProductsSharpness

theorem products_sharpness (hd : 1 ≤ d) (hm0 : 0 < m) (hm : Even m)
    {K : Fin m → Set (Block d)} (hK : ∀ i, IsWulffShape (K i)) (hKvol : ∀ i, volume (K i) = 1)
    (c : ℝ)
    (hc : ∀ E : Set (ProdSpace d m), MeasurableSet E → volume E = 1 →
      anisoPerimeter (Set.pi univ K) E ≠ ∞ →
      c * anisoAsymmetry (Set.pi univ K) E ^ 2 ≤
        (anisoPerimeter (Set.pi univ K) E).toReal / ((d : ℝ) * m) - 1) :
    c ≤ 1 / (2 * ((d : ℝ) * m) ^ 2) := by
  obtain ⟨k, rfl⟩ := hm
  have hk : 0 < k := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := (d : ℝ) * k with ha
  have hapos : 0 < a := by positivity
  have hN : ((d : ℝ) * ((k + k : ℕ) : ℝ)) = 2 * a := by rw [ha]; push_cast; ring
  rw [hN] at hc ⊢
  have key : ∀ t : ℝ, 0 < t → 0 ≤ c →
      c * (2 * (1 - Real.exp (-a * t))) ^ 2 ≤ Real.cosh t - 1 := by
    intro t ht hc0
    set s : Fin (k + k) → ℝ := fun i => Real.exp (ProductsSharpness.sgn k i * t) with hs
    have hspos : ∀ i, 0 < s i := fun i => Real.exp_pos _
    set A : Fin (k + k) → Set (Block d) := fun i => s i • K i with hA
    have hAopen : ∀ i, IsOpen (A i) := fun i => (hK i).isOpen.smul₀ (hspos i).ne'
    have hAvol : ∀ i, volume (A i) = ENNReal.ofReal (s i ^ d) := by
      intro i
      simp only [hA]
      rw [Measure.addHaar_smul_of_nonneg volume (hspos i).le, Module.finrank_fin_fun, hKvol,
        mul_one]
    set R : Set (ProdSpace d (k + k)) := Set.pi univ A with hR
    have hRmeas : MeasurableSet R :=
      (isOpen_set_pi finite_univ fun i _ => hAopen i).measurableSet
    have hRvol : volume R = 1 := by
      rw [hR, volume_pi_pi]
      simp_rw [hAvol]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (hspos i).le d)]
      have h := ProductsSharpness.prod_sgn k (fun σ => Real.exp (σ * t) ^ d)
      beta_reduce at h
      have : ∏ i, s i ^ d = 1 := by
        simp only [hs]
        rw [h, ← pow_mul, ← pow_mul, ← mul_pow, ← Real.exp_add]
        simp
      rw [this, ENNReal.ofReal_one]
    -- the perimeter of `R`
    have hsec : ∀ i, slicedPerimeter (K i) i R ≤ ENNReal.ofReal (d / s i) := by
      intro i
      have hPA : anisoPerimeter (K i) (A i) ≤
          ENNReal.ofReal (s i ^ (d - 1)) * ENNReal.ofReal d := by
        simp only [hA]
        rw [anisoPerimeter_smul _ _ (hspos i), Module.finrank_fin_fun]
        have := anisoPerimeter_self_le hd (hK i)
        rw [hKvol, mul_one] at this
        exact mul_le_mul_right this _
      have hPne : anisoPerimeter (K i) (A i) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hPA
      have h0 : volume (A i) ≠ 0 := by
        rw [hAvol]; exact (ENNReal.ofReal_pos.2 (pow_pos (hspos i) d)).ne'
      rw [hR, ProductsSharpness.slicedPerimeter_pi _ _ i (hR ▸ hRmeas) h0
        (by rw [hAvol]; exact ENNReal.ofReal_ne_top) hPne, ← hR, hRvol, mul_one]
      refine ENNReal.div_le_of_le_mul (hPA.trans (le_of_eq ?_))
      rw [hAvol, ← ENNReal.ofReal_mul (pow_nonneg (hspos i).le _),
        ← ENNReal.ofReal_mul (div_nonneg (by positivity) (hspos i).le)]
      congr 1
      have hsi := (hspos i).ne'
      obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [he, Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp
    have hP : anisoPerimeter (Set.pi univ K) R ≤ ENNReal.ofReal (2 * a * Real.cosh t) := by
      rw [anisoPerimeter_pi_eq_sum_blockPerimeter (fun i => (hK i).zero_mem_closure) R]
      calc ∑ i, blockPerimeter (K i) i R ≤ ∑ i, ENNReal.ofReal (d / s i) :=
            Finset.sum_le_sum fun i _ =>
              (blockPerimeter_le_slicedPerimeter _ i hRmeas).trans (hsec i)
        _ = ENNReal.ofReal (∑ i, d / s i) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (by positivity) (hspos i).le).symm
        _ = ENNReal.ofReal (2 * a * Real.cosh t) := by
            congr 1
            have h := ProductsSharpness.sum_sgn k (fun σ => (d : ℝ) / Real.exp (σ * t))
            beta_reduce at h
            simp only [hs]
            rw [h, Real.cosh_eq, ha]
            simp only [nsmul_eq_mul, one_mul, neg_one_mul, Real.exp_neg]
            field_simp
            ring
    have hPne : anisoPerimeter (Set.pi univ K) R ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
    have hPreal : (anisoPerimeter (Set.pi univ K) R).toReal ≤ 2 * a * Real.cosh t :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hP
    -- the asymmetry of `R`
    have hAsym : 2 * (1 - Real.exp (-a * t)) ≤ anisoAsymmetry (Set.pi univ K) R := by
      refine le_ciInf fun z => ?_
      set T := z +ᵥ Set.pi univ K with hT
      have hTvol : volume T = 1 := by rw [hT, measure_vadd, volume_pi_univ_eq_one hKvol]
      have hTmeas : MeasurableSet T := (isWulffShape_pi hK).measurableSet.const_vadd z
      have hint : volume (R ∩ T) ≤ ENNReal.ofReal (Real.exp (-a * t)) := by
        rw [hT, vadd_pi_univ, hR, ← Set.pi_inter_distrib, volume_pi_pi]
        calc ∏ i, volume (A i ∩ (z i +ᵥ K i)) ≤ ∏ i, min 1 (ENNReal.ofReal (s i ^ d)) := by
              refine Finset.prod_le_prod fun i _ => le_min ?_ ?_
              · exact (measure_mono inter_subset_right).trans (by rw [measure_vadd, hKvol])
              · exact (measure_mono inter_subset_left).trans (hAvol i).le
          _ = (min 1 (ENNReal.ofReal (Real.exp (1 * t) ^ d))) ^ k *
                (min 1 (ENNReal.ofReal (Real.exp (-1 * t) ^ d))) ^ k := by
              have h := ProductsSharpness.prod_sgn k
                (fun σ => min (1 : ℝ≥0∞) (ENNReal.ofReal (Real.exp (σ * t) ^ d)))
              beta_reduce at h
              exact h
          _ ≤ 1 ^ k * (ENNReal.ofReal (Real.exp (-1 * t) ^ d)) ^ k := by
              gcongr
              · exact min_le_left _ _
              · exact min_le_right _ _
          _ = ENNReal.ofReal (Real.exp (-a * t)) := by
              rw [one_pow, one_mul, ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
                ← Real.exp_nat_mul]
              congr 2
              rw [ha]; push_cast; ring
      have hRT : (volume (R ∆ T)).toReal = 2 - 2 * (volume (R ∩ T)).toReal := by
        rw [measure_symmDiff_eq hRmeas.nullMeasurableSet hTmeas.nullMeasurableSet]
        have h1 := measure_sdiff_add_inter (μ := volume) R hTmeas
        have h2 := measure_sdiff_add_inter (μ := volume) T hRmeas
        rw [inter_comm] at h2
        rw [hRvol] at h1
        rw [hTvol] at h2
        have hne1 : volume (R \ T) ≠ ∞ :=
          ne_top_of_le_ne_top (by rw [hRvol]; exact ENNReal.one_ne_top) (measure_mono sdiff_subset)
        have hne2 : volume (T \ R) ≠ ∞ :=
          ne_top_of_le_ne_top (by rw [hTvol]; exact ENNReal.one_ne_top) (measure_mono sdiff_subset)
        have hne3 : volume (R ∩ T) ≠ ∞ :=
          ne_top_of_le_ne_top (by rw [hRvol]; exact ENNReal.one_ne_top)
            (measure_mono inter_subset_left)
        rw [ENNReal.toReal_add hne1 hne2]
        have e1 := congrArg ENNReal.toReal h1
        have e2 := congrArg ENNReal.toReal h2
        rw [ENNReal.toReal_add hne1 hne3, ENNReal.toReal_one] at e1
        rw [ENNReal.toReal_add hne2 hne3, ENNReal.toReal_one] at e2
        linarith
      rw [hRT]
      have := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hint
      linarith
    have hcR := hc R hRmeas hRvol hPne
    have hexp : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : 0 ≤ 2 * (1 - Real.exp (-a * t)) := by linarith
    have hdef : (anisoPerimeter (Set.pi univ K) R).toReal / (2 * a) - 1 ≤ Real.cosh t - 1 := by
      have : (anisoPerimeter (Set.pi univ K) R).toReal / (2 * a) ≤ Real.cosh t := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    calc c * (2 * (1 - Real.exp (-a * t))) ^ 2
        ≤ c * anisoAsymmetry (Set.pi univ K) R ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 hAsym 2) hc0
      _ ≤ _ := hcR
      _ ≤ _ := hdef
  rcases lt_or_ge c 0 with hc0 | hc0
  · have : 0 < 1 / (2 * (2 * a) ^ 2) := by positivity
    linarith
  have hlim1 : Tendsto (fun t => c * (2 * (1 - Real.exp (-a * t)) / t) ^ 2) (𝓝[>] 0)
      (𝓝 (c * (2 * a) ^ 2)) := by
    have h := ((exp_slope_right (-a)).const_mul (-2)).pow 2 |>.const_mul c
    convert h using 2
    · ring
    · ring
  have hlim2 := cosh_scaled_tendsto 1
  have hle : c * (2 * a) ^ 2 ≤ 1 ^ 2 / 2 := le_of_tendsto_of_tendsto hlim1 hlim2 (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := key t ht hc0
    rw [one_mul]
    calc c * (2 * (1 - Real.exp (-a * t)) / t) ^ 2
        = c * (2 * (1 - Real.exp (-a * t))) ^ 2 / t ^ 2 := by ring
      _ ≤ (Real.cosh t - 1) / t ^ 2 := div_le_div_of_nonneg_right this (sq_nonneg t))
  rw [le_div_iff₀ (by positivity)]
  have : c * (2 * (2 * a) ^ 2) = 2 * (c * (2 * a) ^ 2) := by ring
  linarith

end CubeWulffV2
