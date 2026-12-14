module

public import CubeWulff.GridOneDimensional
public import CubeWulff.GridStack

@[expose] public section

/-! Geometric realization of the high-layer anchor as an interval prism. -/

namespace CubeWulff.RectangularGrid

open MeasureTheory Set
open scoped symmDiff

variable {n : ℕ} (G : RectangularGrid (n + 1))

theorem sum_layerWidth_Icc (lo hi : G.LayerIndex) (hle : lo ≤ hi) :
    (∑ j ∈ Finset.Icc lo hi, G.layerWidth j) =
      G.cut (Fin.last n) hi.succ - G.cut (Fin.last n) lo.castSucc := by
  let f : ℕ → ℝ := fun j => G.cut (Fin.last n)
    ⟨min j (G.count (Fin.last n)), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hs : (∑ j ∈ Finset.Icc lo hi, G.layerWidth j) =
      ∑ k ∈ Finset.Icc lo.val hi.val, (f (k + 1) - f k) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hbound : k < G.count (Fin.last n) := lt_of_le_of_lt hk'.2 hi.isLt
      refine ⟨⟨k, hbound⟩, ?_, rfl⟩
      exact Finset.mem_Icc.mpr hk'
    · intro j hj
      have hbound : j.val + 1 ≤ G.count (Fin.last n) := Nat.succ_le_of_lt j.isLt
      simp only [layerWidth, f,
        Nat.min_eq_left (Nat.le_of_lt j.isLt), Nat.min_eq_left hbound]
      congr 1
  rw [hs, Finset.sum_Icc_sub hle f]
  simp only [f, Nat.min_eq_left (Nat.le_of_lt lo.isLt),
    Nat.min_eq_left (Nat.succ_le_of_lt hi.isLt)]
  congr 1

theorem cell_join_subset_prism (b : G.BaseIndex) (j lo hi : G.LayerIndex)
    (hlo : lo ≤ j) (hhi : j ≤ hi) :
    G.cell (G.join b j) ⊆ prism n ((G.baseGrid).cell b)
      (G.cut (Fin.last n) lo.castSucc) (G.cut (Fin.last n) hi.succ) := by
  intro x hx
  have hlast := hx (Fin.last n) (Set.mem_univ _)
  have hlow : lo.castSucc ≤ j.castSucc := by
    change lo.val ≤ j.val
    exact hlo
  have hupp : j.succ ≤ hi.succ := by
    change j.val + 1 ≤ hi.val + 1
    exact Nat.add_le_add_right hhi 1
  constructor
  · constructor
    · exact lt_of_le_of_lt ((G.increasing (Fin.last n)).monotone hlow)
        (by simpa [lower, join] using hlast.1)
    · exact lt_of_lt_of_le (by simpa [upper, join] using hlast.2)
        ((G.increasing (Fin.last n)).monotone hupp)
  · intro i _
    have hi := hx i.castSucc (Set.mem_univ _)
    simpa [baseGrid, cell, lower, upper, join] using hi

theorem realize_mask_subset_prism (B : Finset G.BaseIndex) (lo hi : G.LayerIndex) :
    G.realize (G.maskLayers B (Finset.Icc lo hi)) ⊆
      prism n ((G.baseGrid).realize B)
        (G.cut (Fin.last n) lo.castSucc) (G.cut (Fin.last n) hi.succ) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := G.mem_realize.mp hx
  let b : G.BaseIndex := Fin.init a
  let j : G.LayerIndex := a (Fin.last n)
  have hjoin : G.join b j = a := Fin.snoc_init_self a
  have hb : b ∈ B ∧ j ∈ Finset.Icc lo hi := by
    have ha' : G.join b j ∈ G.maskLayers B (Finset.Icc lo hi) := hjoin ▸ ha
    exact (G.mem_maskLayers_join B _ b j).mp ha'
  have hcell : x ∈ G.cell (G.join b j) := hjoin ▸ hxa
  have hprism := G.cell_join_subset_prism b j lo hi
    (Finset.mem_Icc.mp hb.2).1 (Finset.mem_Icc.mp hb.2).2 hcell
  exact ⟨hprism.1, (G.baseGrid).mem_realize.mpr ⟨b, hb.1, hprism.2⟩⟩

theorem realize_mask_ae_eq_prism (B : Finset G.BaseIndex)
    (lo hi : G.LayerIndex) (hle : lo ≤ hi) :
    G.realize (G.maskLayers B (Finset.Icc lo hi)) =ᵐ[volume]
      prism n ((G.baseGrid).realize B)
        (G.cut (Fin.last n) lo.castSucc) (G.cut (Fin.last n) hi.succ) := by
  let a := G.cut (Fin.last n) lo.castSucc
  let b := G.cut (Fin.last n) hi.succ
  let R := (G.baseGrid).realize B
  have hab : a ≤ b := by
    have hcut : lo.castSucc < hi.succ := by
      change lo.val < hi.val + 1
      exact Nat.lt_succ_of_le hle
    exact ((G.increasing (Fin.last n)) hcut).le
  have hmask := G.volume_maskLayers_real B (Finset.Icc lo hi)
  rw [G.sum_layerWidth_Icc lo hi hle] at hmask
  have hprism := volume_prism_real ((G.baseGrid).measurableSet_realize B).nullMeasurableSet hab
  have hmeasure : volume (G.realize (G.maskLayers B (Finset.Icc lo hi))) =
      volume (prism n R a b) := by
    calc
      volume (G.realize (G.maskLayers B (Finset.Icc lo hi))) =
          ENNReal.ofReal (volume (G.realize (G.maskLayers B (Finset.Icc lo hi)))).toReal :=
        (ENNReal.ofReal_toReal (G.volume_realize_ne_top _)).symm
      _ = ENNReal.ofReal (volume (prism n R a b)).toReal := by
        rw [hmask, hprism]
      _ = volume (prism n R a b) := ENNReal.ofReal_toReal
        (volume_prism_ne_top ((G.baseGrid).measurableSet_realize B).nullMeasurableSet
          ((G.baseGrid).volume_realize_ne_top B) a b)
  exact ae_eq_of_subset_of_measure_ge (G.realize_mask_subset_prism B lo hi)
    hmeasure.ge (G.measurableSet_realize _).nullMeasurableSet
    (volume_prism_ne_top ((G.baseGrid).measurableSet_realize B).nullMeasurableSet
      ((G.baseGrid).volume_realize_ne_top B) a b)

theorem alpha_le_resized_mask (A : Finset G.Index) (B : Finset G.BaseIndex)
    (lo hi : G.LayerIndex) (hle : lo ≤ hi)
    (hvol : volume (G.realize A) = 1)
    (hM : 0 < (volume ((G.baseGrid).realize B)).toReal) :
    let M := (volume ((G.baseGrid).realize B)).toReal
    alpha (n + 1) (G.realize A) ≤
      alpha (n + 1) (prism n ((G.baseGrid).realize B) 0 M⁻¹) +
      (volume (G.realize A ∆
        G.realize (G.maskLayers B (Finset.Icc lo hi)))).toReal +
      |(volume (G.realize (G.maskLayers B (Finset.Icc lo hi)))).toReal - 1| := by
  dsimp only
  let R := (G.baseGrid).realize B
  let a := G.cut (Fin.last n) lo.castSucc
  let b := G.cut (Fin.last n) hi.succ
  let M := (volume R).toReal
  let P := prism n R a b
  let Q := prism n R a (a + M⁻¹)
  let C := G.realize (G.maskLayers B (Finset.Icc lo hi))
  have hR : MeasurableSet R := (G.baseGrid).measurableSet_realize B
  have hRfin : volume R ≠ ⊤ := (G.baseGrid).volume_realize_ne_top B
  have hMpos : 0 < M := hM
  have hMne : M ≠ 0 := ne_of_gt hMpos
  have hab : a ≤ b := by
    have hh : lo.castSucc < hi.succ := by
      change lo.val < hi.val + 1
      exact Nat.lt_succ_of_le hle
    exact ((G.increasing (Fin.last n)) hh).le
  have haQ : a ≤ a + M⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hMpos.le)
  have hCae : C =ᵐ[volume] P := G.realize_mask_ae_eq_prism B lo hi hle
  have hPfin : volume P ≠ ⊤ := volume_prism_ne_top hR.nullMeasurableSet hRfin a b
  have hQvol : volume Q = 1 := by
    have hv : volume R = ENNReal.ofReal M := by
      exact (ENNReal.ofReal_toReal hRfin).symm
    change volume (prism n R a (a + M⁻¹)) = 1
    rw [volume_prism n R a (a + M⁻¹) hR.nullMeasurableSet,
      add_sub_cancel_left, hv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hMpos.le),
      inv_mul_cancel₀ hMne]
    norm_num
  have hEP : (volume (G.realize A ∆ P)).toReal =
      (volume (G.realize A ∆ C)).toReal :=
    congrArg ENNReal.toReal (measure_congr
      (Filter.EventuallyEqSet.symmDiff (s := G.realize A) (t := G.realize A)
        Filter.EventuallyEq.rfl hCae.symm))
  have hCvol : (volume C).toReal = (volume P).toReal :=
    congrArg ENNReal.toReal (measure_congr hCae)
  have hresize := volume_prism_resize hR hRfin hab haQ
  change (volume (P ∆ Q)).toReal = |b - (a + M⁻¹)| * M at hresize
  have hPvol : (volume P).toReal = (b - a) * M :=
    volume_prism_real hR.nullMeasurableSet hab
  have hcost : (volume (P ∆ Q)).toReal = |(volume C).toReal - 1| := by
    rw [hresize, hCvol, hPvol]
    have hmul : (b - (a + M⁻¹)) * M = (b - a) * M - 1 := by
      field_simp
      try ring
    rw [← hmul, abs_mul, abs_of_pos hMpos]
  have htri := measureReal_symmDiff_le (μ := volume)
    (s := G.realize A) (t := P) Q (by rw [hvol]; norm_num) hPfin
  simp only [Measure.real] at htri
  rw [hEP, hcost] at htri
  have halpha := alpha_lipschitz (n + 1) hvol hQvol
  have hQalpha : alpha (n + 1) Q = alpha (n + 1) (prism n R 0 M⁻¹) := by
    exact alpha_prism_shift R a M⁻¹
  have hbound := (abs_le.mp halpha).2
  rw [hQalpha] at hbound
  dsimp [P, Q, C, R, M] at *
  linarith

/-- The actual small-vertical-surplus anchor construction. Its only inputs are
the unit-volume grid and a maximal positive section. -/
theorem alpha_le_anchorPrism_add (A : Finset G.Index)
    (hvol : volume (G.realize A) = 1) (jstar : G.LayerIndex)
    (hM : 0 < G.sectionMass A jstar)
    (hmax : ∀ j, G.sectionMass A j ≤ G.sectionMass A jstar)
    (hσ : GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
      G.sectionMass A jstar ≤ G.sectionMass A jstar / 8) :
    alpha (n + 1) (G.realize A) ≤ alpha (n + 1) (G.sectionPrism A jstar) +
      16 * ((GridFibers.verticalPerimeter G.baseMass (G.fiber A) -
        G.sectionMass A jstar) +
        ∑ j : G.LayerIndex, G.layerWidth j * G.sectionMass A j *
          (G.sectionMass A jstar - G.sectionMass A j)) /
        G.sectionMass A jstar := by
  let M := G.sectionMass A jstar
  let J := G.highLayers A M
  let B := G.layerOccupancy A jstar
  have hJ : J.Nonempty := ⟨jstar, G.anchor_mem_highLayers A jstar hM⟩
  have hconv : ∀ i j t : G.LayerIndex,
      i ∈ J → j ∈ J → i ≤ t → t ≤ j → t ∈ J := by
    intro i j t hi hj hit htj
    exact G.highLayers_order_convex A M hi hj hit htj
  have hJeq := finset_eq_Icc_of_order_convex J hJ hconv
  let lo := J.min' hJ
  let hi := J.max' hJ
  have hle : lo ≤ hi := by
    have hmem : lo ∈ J := Finset.min'_mem J hJ
    rw [hJeq] at hmem
    exact (Finset.mem_Icc.mp hmem).2
  have hbase : (volume ((G.baseGrid).realize B)).toReal = M :=
    (G.sectionMass_eq_baseVolume A jstar).symm
  have hgeom := G.alpha_le_resized_mask A B lo hi hle hvol (by rwa [hbase])
  have hJblock : J = Finset.Icc lo hi := hJeq
  have hgeom' : alpha (n + 1) (G.realize A) ≤
      alpha (n + 1) (G.sectionPrism A jstar) +
        (volume (G.realize A ∆ G.realize (G.maskLayers B J))).toReal +
        |(volume (G.realize (G.maskLayers B J))).toReal - 1| := by
    dsimp only at hgeom
    rw [hbase, ← hJblock] at hgeom
    exact hgeom
  have hmask := G.anchorMask_distance_with_volume_correction A jstar hvol hM hmax hσ
  dsimp only at hmask
  dsimp only [M, J, B] at hgeom' hmask ⊢
  linarith

end CubeWulff.RectangularGrid
