module

public import CubeWulffV2.GridDistributionalPerimeter
public import CubeWulffV2.BVTranslation

@[expose] public section

namespace CubeWulffV2.RectangularGrid

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ} (G : RectangularGrid n)

private def coordinateShift (i : Fin n) (h : ℝ) : Space n :=
  h • (Pi.single i (1 : ℝ) : Space n)

private theorem sub_shift_same (i : Fin n) (h : ℝ) (x : Space n) :
    (x - coordinateShift i h) i = x i - h := by
  simp [coordinateShift]

private theorem sub_shift_other (i j : Fin n) (h : ℝ) (x : Space n) (hj : j ≠ i) :
    (x - coordinateShift i h) j = x j := by
  simp [coordinateShift, Pi.single_eq_of_ne hj]

private theorem index_le_of_point_lt {a b : G.Index} {x y : Space n} {i : Fin n}
    (hx : x ∈ G.cell a) (hy : y ∈ G.cell b) (hxy : x i ≤ y i) :
    (a i).val ≤ (b i).val := by
  by_contra! h
  have hcut : G.upper b i ≤ G.lower a i :=
    (G.increasing i).monotone (show (b i).succ ≤ (a i).castSucc by exact h)
  exact (not_lt_of_ge hcut) ((hy i (mem_univ i)).2.trans_le'
    ((hx i (mem_univ i)).1.le.trans hxy))

/-- A displacement shorter than every mesh width crosses at most one cut. -/
private theorem next_of_short_shift {i : Fin n} {a b : G.Index} {x : Space n} {h : ℝ}
    (hh : 0 < h) (hsmall : ∀ k : Fin (G.count i), h < G.cut i k.succ - G.cut i k.castSucc)
    (hx : x - coordinateShift i h ∈ G.cell a) (hy : x ∈ G.cell b)
    (hab : a i ≠ b i) : G.Next a b i := by
  have hle := G.index_le_of_point_lt (i := i) hx hy (by rw [sub_shift_same]; linarith)
  have hne : (a i).val ≠ (b i).val := fun he => hab (Fin.ext he)
  have hab' : (a i).val + 1 ≤ (b i).val := by omega
  refine ⟨?_, ?_⟩
  · by_contra! hn
    let k : Fin (G.count i) := ⟨(a i).val + 1, by have := (b i).isLt; omega⟩
    have hk : (a i).succ = k.castSucc := Fin.ext rfl
    have hkb : k.succ ≤ (b i).castSucc := by
      change (a i).val + 1 + 1 ≤ (b i).val
      omega
    have hcut := (G.increasing i).monotone hkb
    have hl := (hx i (mem_univ i)).2
    rw [sub_shift_same, upper, hk] at hl
    have hr := (hy i (mem_univ i)).1
    rw [lower] at hr
    linarith [hsmall k]
  · intro j hj
    have h1 := G.index_le_of_point_lt (i := j) hx hy (by rw [sub_shift_other _ _ _ _ hj])
    have h2 := G.index_le_of_point_lt (i := j) hy hx (by rw [sub_shift_other _ _ _ _ hj])
    exact Fin.ext (le_antisymm h1 h2)

private def faceSlab (a : G.Index) (i : Fin n) (z h : ℝ) : Set (Space n) :=
  Set.pi Set.univ (fun j => if j = i then Set.Ioo z (z + h)
    else Set.Ioo (G.lower a j) (G.upper a j))

private theorem measurableSet_faceSlab (a : G.Index) (i : Fin n) (z h : ℝ) :
    MeasurableSet (G.faceSlab a i z h) := by
  apply MeasurableSet.pi Set.countable_univ
  intro j _
  split_ifs <;> exact measurableSet_Ioo

private theorem volume_faceSlab (a : G.Index) (i : Fin n) (z h : ℝ) (hh : 0 ≤ h) :
    volume (G.faceSlab a i z h) = ENNReal.ofReal (h * G.faceArea a i) := by
  rw [faceSlab, volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    faceArea, ENNReal.ofReal_mul hh, ENNReal.ofReal_prod_of_nonneg]
  · simp only [ite_true, Real.volume_Ioo, add_sub_cancel_left]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), Real.volume_Ioo, width]
  · exact fun j _ => (G.width_pos a j).le

private theorem lowerSlab_subset_cell (a : G.Index) (i : Fin n) (h : ℝ)
    (hsmall : h < G.width a i) : G.faceSlab a i (G.lower a i) h ⊆ G.cell a := by
  intro x hx
  have hxi : x i ∈ Set.Ioo (G.lower a i) (G.lower a i + h) := by
    simpa [faceSlab] using hx i (mem_univ i)
  intro j _
  by_cases hj : j = i
  · subst j
    exact ⟨hxi.1, hxi.2.trans (lt_sub_iff_add_lt'.mp hsmall)⟩
  · simpa [faceSlab, hj] using hx j (mem_univ j)

private theorem upperSlab_subset_cell (a : G.Index) (i : Fin n) (h : ℝ)
    (hsmall : h < G.width a i) :
    G.faceSlab a i (G.upper a i) h ⊆ translateSet (G.cell a) (coordinateShift i h) := by
  intro x hx
  have hxi : x i ∈ Set.Ioo (G.upper a i) (G.upper a i + h) := by
    simpa [faceSlab] using hx i (mem_univ i)
  change x - coordinateShift i h ∈ G.cell a
  intro j _
  by_cases hj : j = i
  · subst j
    rw [sub_shift_same]
    change h < G.upper a i - G.lower a i at hsmall
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · rw [sub_shift_other _ _ _ _ hj]
    simpa [faceSlab, hj] using hx j (mem_univ j)

private theorem lowerSlab_subset_difference (A : Finset G.Index) {a : G.Index}
    (ha : a ∈ A) {i : Fin n} {h : ℝ} (hh : 0 < h)
    (hsmall : ∀ k : Fin (G.count i), h < G.cut i k.succ - G.cut i k.castSucc)
    (hexp : ¬ ∃ b ∈ A, G.Next b a i) :
    G.faceSlab a i (G.lower a i) h ⊆ G.realize A \ translateSet (G.realize A) (coordinateShift i h) := by
  intro x hx
  have hxi : x i ∈ Set.Ioo (G.lower a i) (G.lower a i + h) := by
    simpa [faceSlab] using hx i (mem_univ i)
  have hxa := G.lowerSlab_subset_cell a i h (hsmall (a i)) hx
  refine ⟨G.mem_realize.mpr ⟨a, ha, hxa⟩, ?_⟩
  intro hshift
  change x - coordinateShift i h ∈ G.realize A at hshift
  obtain ⟨b, hb, hxb⟩ := G.mem_realize.mp hshift
  have hne : b i ≠ a i := by
    intro he
    have hcut : G.lower b i = G.lower a i := by simp [lower, he]
    have hb' := (hxb i (mem_univ i)).1
    rw [sub_shift_same, hcut] at hb'
    linarith [hxi.2]
  exact hexp ⟨b, hb, G.next_of_short_shift hh hsmall hxb hxa hne⟩

private theorem upperSlab_subset_difference (A : Finset G.Index) {a : G.Index}
    (ha : a ∈ A) {i : Fin n} {h : ℝ} (hh : 0 < h)
    (hsmall : ∀ k : Fin (G.count i), h < G.cut i k.succ - G.cut i k.castSucc)
    (hexp : ¬ ∃ b ∈ A, G.Next a b i) :
    G.faceSlab a i (G.upper a i) h ⊆ translateSet (G.realize A) (coordinateShift i h) \ G.realize A := by
  intro x hx
  have hxi : x i ∈ Set.Ioo (G.upper a i) (G.upper a i + h) := by
    simpa [faceSlab] using hx i (mem_univ i)
  have hxa : x - coordinateShift i h ∈ G.cell a :=
    G.upperSlab_subset_cell a i h (hsmall (a i)) hx
  refine ⟨G.mem_realize.mpr ⟨a, ha, hxa⟩, ?_⟩
  intro he
  obtain ⟨b, hb, hxb⟩ := G.mem_realize.mp he
  have hne : a i ≠ b i := by
    intro he
    have hcut : G.upper a i = G.upper b i := by simp [upper, he]
    exact (not_lt_of_ge (hcut ▸ hxi.1.le)) (hxb i (mem_univ i)).2
  exact hexp ⟨b, hb, G.next_of_short_shift hh hsmall hxa hxb hne⟩


private theorem exists_short_shift (i : Fin n) :
    ∃ h : ℝ, 0 < h ∧ ∀ k : Fin (G.count i), h < G.cut i k.succ - G.cut i k.castSucc := by
  classical
  let w (k : Fin (G.count i)) := G.cut i k.succ - G.cut i k.castSucc
  have hw (k : Fin (G.count i)) : 0 < w k :=
    sub_pos.mpr (G.increasing i Fin.castSucc_lt_succ)
  have hs (S : Finset (Fin (G.count i))) : ∃ h : ℝ, 0 < h ∧ ∀ k ∈ S, h < w k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert k S _ ih =>
      obtain ⟨h, hh, hS⟩ := ih
      refine ⟨min h (w k / 2), lt_min hh (by linarith [hw k]), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right _ _).trans_lt (by linarith [hw j])
      · exact (min_le_left _ _).trans_lt (hS j hj)
  obtain ⟨h, hh, H⟩ := hs Finset.univ
  exact ⟨h, hh, fun k => H k (Finset.mem_univ k)⟩

open scoped Classical in
private theorem directional_exposed_le (A : Finset G.Index) (i : Fin n) :
    (∑ a ∈ A, G.faceArea a i *
      ((if ∃ b ∈ A, G.Next a b i then 0 else 1) +
       (if ∃ b ∈ A, G.Next b a i then 0 else 1))) ≤
      (directionalVariation (G.realize A) i).toReal := by
  classical
  obtain ⟨h, hh, hsmall⟩ := G.exists_short_shift i
  let E := G.realize A
  let F := translateSet E (coordinateShift i h)
  let L := A.filter (fun a => ¬∃ b ∈ A, G.Next b a i)
  let R := A.filter (fun a => ¬∃ b ∈ A, G.Next a b i)
  let left (a : G.Index) := G.faceSlab a i (G.lower a i) h
  let right (a : G.Index) := G.faceSlab a i (G.upper a i) h
  let U := ⋃ a ∈ L, left a
  let V := ⋃ a ∈ R, right a
  have hU : U ⊆ E \ F := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    have hmem := Finset.mem_filter.mp ha
    exact G.lowerSlab_subset_difference A hmem.1 hh hsmall hmem.2 hxa
  have hV : V ⊆ F \ E := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    have hmem := Finset.mem_filter.mp ha
    exact G.upperSlab_subset_difference A hmem.1 hh hsmall hmem.2 hxa
  have hd : Disjoint U V :=
    Set.disjoint_left.mpr fun _ hx hy => (hU hx).2 (hV hy).1
  have hsub : U ∪ V ⊆ E ∆ F := by
    rintro x (hx | hx)
    · exact Or.inl (hU hx)
    · exact Or.inr (hV hx)
  have hlmeas (a : G.Index) : MeasurableSet (left a) :=
    G.measurableSet_faceSlab a i (G.lower a i) h
  have hrmeas (a : G.Index) : MeasurableSet (right a) :=
    G.measurableSet_faceSlab a i (G.upper a i) h
  have hvolU : volume U = ENNReal.ofReal (h * ∑ a ∈ L, G.faceArea a i) := by
    rw [measure_biUnion_finset (fun a _ b _ hab =>
      (G.cells_disjoint hab).mono (G.lowerSlab_subset_cell a i h (hsmall (a i)))
        (G.lowerSlab_subset_cell b i h (hsmall (b i)))) (fun a _ => hlmeas a),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ =>
        mul_nonneg hh.le (G.faceArea_nonneg a i))]
    exact Finset.sum_congr rfl (fun a _ => G.volume_faceSlab a i (G.lower a i) h hh.le)
  have hvolV : volume V = ENNReal.ofReal (h * ∑ a ∈ R, G.faceArea a i) := by
    rw [measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_left.mpr
      (fun _ ha hb => Set.disjoint_left.mp (G.cells_disjoint hab)
        (G.upperSlab_subset_cell a i h (hsmall (a i)) ha)
        (G.upperSlab_subset_cell b i h (hsmall (b i)) hb))) (fun a _ => hrmeas a),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ =>
        mul_nonneg hh.le (G.faceArea_nonneg a i))]
    exact Finset.sum_congr rfl (fun a _ => G.volume_faceSlab a i (G.upper a i) h hh.le)
  have hvol : volume (U ∪ V) =
      ENNReal.ofReal (h * ((∑ a ∈ L, G.faceArea a i) + (∑ a ∈ R, G.faceArea a i))) := by
    rw [measure_union hd (Finset.measurableSet_biUnion _ (fun a _ => hrmeas a)),
      hvolU, hvolV, mul_add, ENNReal.ofReal_add]
    · exact mul_nonneg hh.le (Finset.sum_nonneg (fun a _ => G.faceArea_nonneg a i))
    · exact mul_nonneg hh.le (Finset.sum_nonneg (fun a _ => G.faceArea_nonneg a i))
  have hfinite : volume (E ∆ F) ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono (show E ∆ F ⊆ E ∪ F from fun _ hx =>
      hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))).trans_lt
    apply (measure_union_le E F).trans_lt
    rw [volume_translateSet]
    exact ENNReal.add_lt_top.mpr ⟨(G.volume_realize_ne_top A).lt_top,
      (G.volume_realize_ne_top A).lt_top⟩
  have hlow := measure_mono (μ := volume) hsub
  rw [hvol, ENNReal.ofReal_le_iff_le_toReal hfinite] at hlow
  have hvar := G.hasFinitePerimeter_realize A
  have hupper := symmDiff_translate_coordinate_le hvar.1 (G.volume_realize_ne_top A).lt_top
    i h hh.le (hvar.directionalVariation_lt_top i)
  change (volume (E ∆ F)).toReal ≤ _ at hupper
  have hsum := le_of_mul_le_mul_left (hlow.trans hupper) hh
  have hfaces : (∑ a ∈ A, G.faceArea a i *
      ((if ∃ b ∈ A, G.Next a b i then 0 else 1) +
       (if ∃ b ∈ A, G.Next b a i then 0 else 1))) =
      (∑ a ∈ L, G.faceArea a i) + (∑ a ∈ R, G.faceArea a i) := by
    dsimp only [L, R]
    rw [add_comm, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rwa [hfaces]

/-- The variation in a single direction is the area of the exposed faces in that direction. -/
theorem directionalVariation_realize_eq_exposedArea (A : Finset G.Index) (i : Fin n) :
    (directionalVariation (G.realize A) i).toReal = ∑ a ∈ A, G.exposedArea A i a := by
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (G.directionalVariation_realize_le_exposedArea A i)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun a _ => G.exposedArea_nonneg A i a))] at hu
  exact le_antisymm hu (G.directional_exposed_le A i)

/-- The distributional anisotropic perimeter equals half the total area of all
exposed faces of the occupied cells. -/
theorem perimeterENN_realize_eq_facePerimeter (A : Finset G.Index) :
    perimeterENN (G.realize A) = ENNReal.ofReal (G.facePerimeter A) := by
  classical
  apply le_antisymm (G.perimeterENN_realize_le_facePerimeter A)
  unfold facePerimeter perimeterENN
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  apply ENNReal.div_le_div_right _ 2
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_le_iff_le_toReal ((G.hasFinitePerimeter_realize A).directionalVariation_lt_top i).ne]
    exact G.directional_exposed_le A i
  · intro i _
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (G.faceArea_nonneg a i) (by split_ifs <;> norm_num)

theorem perimeter_realize_eq_facePerimeter (A : Finset G.Index) :
    perimeter (G.realize A) = G.facePerimeter A := by
  rw [perimeter, G.perimeterENN_realize_eq_facePerimeter,
    ENNReal.toReal_ofReal (G.facePerimeter_nonneg A)]

end CubeWulffV2.RectangularGrid
