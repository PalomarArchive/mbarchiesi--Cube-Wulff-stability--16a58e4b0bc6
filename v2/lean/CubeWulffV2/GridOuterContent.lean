module

public import CubeWulffV2.GridExpansionPolynomial
public import CubeWulffV2.ConcentrationGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! An upper bound on the outer volume of a finite rectangular grid region.
Thin slabs over internal faces can be removed from the expanded cells without
changing their cover of the expanded region. -/

namespace CubeWulffV2.RectangularGrid

open MeasureTheory Set Finset
open scoped Pointwise ENNReal

variable {n : ℕ} (G : RectangularGrid n)

private def expandedCell (a : G.Index) (r : ℝ) : Set (Space n) :=
  Set.pi Set.univ (fun i => Ioo (G.lower a i - r / 2) (G.upper a i + r / 2))

private def faceInterval (a : G.Index) (r : ℝ) (f : Fin n × Bool) : Set ℝ :=
  if f.2 then Ioo (G.upper a f.1) (G.upper a f.1 + r / 2)
  else Ioo (G.lower a f.1 - r / 2) (G.lower a f.1)

private def internalSlab (a : G.Index) (r : ℝ) (f : Fin n × Bool) : Set (Space n) :=
  Set.pi Set.univ (fun i => if i = f.1 then G.faceInterval a r f
    else Ioo (G.lower a i) (G.upper a i))

private def HasNeighbor (A : Finset G.Index) (a : G.Index) (f : Fin n × Bool) : Prop :=
  if f.2 then ∃ b ∈ A, G.Next a b f.1 else ∃ b ∈ A, G.Next b a f.1

private theorem core_subset_expanded (a : G.Index) {r : ℝ} (hr : 0 < r) :
    G.cell a ⊆ G.expandedCell a r := by
  intro x hx i hi
  have hxi := hx i hi
  change _ < x i ∧ x i < _ at hxi ⊢
  constructor <;> linarith [hxi.1, hxi.2]

private theorem expansion_subset_expanded (A : Finset G.Index) (r : ℝ) :
    cubeExpansion n (G.realize A) r ⊆ ⋃ a ∈ A, G.expandedCell a r := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  obtain ⟨a, ha, hya⟩ := G.mem_realize.mp hy
  refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
  intro i hi
  have hyi := hya i hi
  have hzi := hz i hi
  change G.lower a i < y i ∧ y i < G.upper a i at hyi
  change 0 - r / 2 < z i ∧ z i < 0 + r / 2 at hzi
  change G.lower a i - r / 2 < y i + z i ∧ y i + z i < G.upper a i + r / 2
  exact ⟨by linarith [hyi.1, hzi.1], by linarith [hyi.2, hzi.2]⟩

private theorem slab_mem_side {a : G.Index} {r : ℝ} {f : Fin n × Bool} {x : Space n}
    (hx : x ∈ G.internalSlab a r f) :
    x f.1 ∈ G.faceInterval a r f := by
  simpa only [internalSlab, eq_self, ite_true] using hx f.1 (Set.mem_univ _)

private theorem slab_mem_core_coordinate {a : G.Index} {r : ℝ} {f : Fin n × Bool} {x : Space n}
    (hx : x ∈ G.internalSlab a r f) {i : Fin n} (hi : i ≠ f.1) :
    x i ∈ Ioo (G.lower a i) (G.upper a i) := by
  simpa only [internalSlab, ite_eq_right hi] using hx i (Set.mem_univ _)

private theorem faceInterval_disjoint_core (a : G.Index) (r : ℝ) (f : Fin n × Bool) :
    Disjoint (G.faceInterval a r f) (Ioo (G.lower a f.1) (G.upper a f.1)) := by
  rcases f with ⟨i, _ | _⟩ <;> simp only [faceInterval, Bool.false_eq_true, ite_false, ite_true]
  · exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_gt hx.2) hy.1
  · exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_gt hx.1) hy.2

private theorem slab_disjoint_core (a : G.Index) (r : ℝ) (f : Fin n × Bool) :
    Disjoint (G.internalSlab a r f) (G.cell a) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (G.faceInterval_disjoint_core a r f)
      (G.slab_mem_side hx) (hy f.1 (Set.mem_univ _))

private theorem slabs_disjoint (a : G.Index) (r : ℝ) {f g : Fin n × Bool} (hfg : f ≠ g) :
    Disjoint (G.internalSlab a r f) (G.internalSlab a r g) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases hi : f.1 = g.1
  · obtain ⟨i, b⟩ := f
    obtain ⟨j, c⟩ := g
    change i = j at hi
    subst j
    have h₁ := G.slab_mem_side hx
    have h₂ := G.slab_mem_side hy
    cases b <;> cases c
    · exact hfg rfl
    · simp only [faceInterval, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
      linarith [h₁.2, h₂.1, G.lower_lt_upper a i]
    · simp only [faceInterval, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
      linarith [h₁.1, h₂.2, G.lower_lt_upper a i]
    · exact hfg rfl
  · exact Set.disjoint_left.mp (G.faceInterval_disjoint_core a r f)
      (G.slab_mem_side hx) (G.slab_mem_core_coordinate hy hi)

private theorem slab_subset_expanded (a : G.Index) {r : ℝ} (hr : 0 < r) (f : Fin n × Bool) :
    G.internalSlab a r f ⊆ G.expandedCell a r := by
  intro x hx i _
  change G.lower a i - r / 2 < x i ∧ x i < G.upper a i + r / 2
  by_cases hi : i = f.1
  · subst i
    have h := G.slab_mem_side hx
    have hw := G.lower_lt_upper a f.1
    unfold faceInterval at h
    split_ifs at h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · have h := G.slab_mem_core_coordinate hx hi
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem slab_subset_realize (A : Finset G.Index) {a : G.Index} {r : ℝ}
    (hmesh : ∀ b : G.Index, ∀ i, r / 2 < G.width b i)
    {f : Fin n × Bool} (hf : G.HasNeighbor A a f) :
    G.internalSlab a r f ⊆ G.realize A := by
  rcases f with ⟨i, _ | _⟩
  · obtain ⟨b, hb, hab⟩ : ∃ b ∈ A, G.Next b a i := hf
    have hcut : G.upper b i = G.lower a i := congrArg (G.cut i) (Fin.ext hab.1)
    intro x hx
    refine G.mem_realize.mpr ⟨b, hb, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst j
      have h := G.slab_mem_side hx
      change x i ∈ Ioo (G.lower a i - r / 2) (G.lower a i) at h
      have hm := hmesh b i
      change r / 2 < G.upper b i - G.lower b i at hm
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simpa [lower, upper, hab.2 j hj] using G.slab_mem_core_coordinate hx hj
  · obtain ⟨b, hb, hab⟩ : ∃ b ∈ A, G.Next a b i := hf
    have hcut : G.upper a i = G.lower b i := congrArg (G.cut i) (Fin.ext hab.1)
    intro x hx
    refine G.mem_realize.mpr ⟨b, hb, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst j
      have h := G.slab_mem_side hx
      change x i ∈ Ioo (G.upper a i) (G.upper a i + r / 2) at h
      have hm := hmesh b i
      change r / 2 < G.upper b i - G.lower b i at hm
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simpa [lower, upper, hab.2 j hj] using G.slab_mem_core_coordinate hx hj

private theorem measurableSet_slab (a : G.Index) (r : ℝ) (f : Fin n × Bool) :
    MeasurableSet (G.internalSlab a r f) := by
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  unfold faceInterval
  split_ifs <;> exact measurableSet_Ioo

private theorem volume_slab (a : G.Index) {r : ℝ} (hr : 0 < r) (f : Fin n × Bool) :
    volume (G.internalSlab a r f) = ENNReal.ofReal (r / 2 * G.faceArea a f.1) := by
  classical
  unfold internalSlab
  rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f.1),
    faceArea, ENNReal.ofReal_mul (by positivity : 0 ≤ r / 2), ENNReal.ofReal_prod_of_nonneg]
  · simp only [eq_self, ite_true]
    have h : volume (G.faceInterval a r f) = ENNReal.ofReal (r / 2) := by
      unfold faceInterval
      split_ifs <;> rw [Real.volume_Ioo] <;> congr 1 <;> ring
    rw [h]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), Real.volume_Ioo, width]
  · exact fun j _ => (G.width_pos a j).le

private theorem volume_expandedCell (a : G.Index) {r : ℝ} (hr : 0 < r) :
    volume (G.expandedCell a r) = ENNReal.ofReal (∏ i, (G.width a i + r)) := by
  rw [expandedCell, Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    funext i
    congr 1
    unfold width
    ring
  · exact fun i _ => (add_pos (G.width_pos a i) hr).le

private noncomputable def occupiedFaces (A : Finset G.Index) (a : G.Index) :
    Finset (Fin n × Bool) := by
  classical
  exact Finset.univ.filter (G.HasNeighbor A a)

private def overlapSlabs (A : Finset G.Index) (a : G.Index) (r : ℝ) : Set (Space n) :=
  ⋃ f ∈ G.occupiedFaces A a, G.internalSlab a r f

private def trimmedCell (A : Finset G.Index) (a : G.Index) (r : ℝ) : Set (Space n) :=
  G.expandedCell a r \ G.overlapSlabs A a r

private theorem core_subset_trimmed (A : Finset G.Index) (a : G.Index) {r : ℝ} (hr : 0 < r) :
    G.cell a ⊆ G.trimmedCell A a r := by
  intro x hx
  refine ⟨G.core_subset_expanded a hr hx, ?_⟩
  intro hov
  obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hov
  exact Set.disjoint_left.mp (G.slab_disjoint_core a r f) hf hx

private theorem expansion_subset_trimmed (A : Finset G.Index) {r : ℝ} (hr : 0 < r)
    (hmesh : ∀ a : G.Index, ∀ i, r / 2 < G.width a i) :
    cubeExpansion n (G.realize A) r ⊆ ⋃ a ∈ A, G.trimmedCell A a r := by
  classical
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (G.expansion_subset_expanded A r hx)
  by_cases hxslab : x ∈ G.overlapSlabs A a r
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hxslab
    have hneighbor : G.HasNeighbor A a f := (Finset.mem_filter.mp hf).2
    obtain ⟨b, hb, hxb⟩ := G.mem_realize.mp (G.slab_subset_realize A hmesh hneighbor hxf)
    exact Set.mem_iUnion₂.mpr ⟨b, hb, G.core_subset_trimmed A b hr hxb⟩
  · exact Set.mem_iUnion₂.mpr ⟨a, ha, ⟨hxa, hxslab⟩⟩

private theorem volume_overlapSlabs (A : Finset G.Index) (a : G.Index) {r : ℝ}
    (hr : 0 < r) :
    volume (G.overlapSlabs A a r) =
      ENNReal.ofReal (r / 2 * ∑ f ∈ G.occupiedFaces A a, G.faceArea a f.1) := by
  rw [overlapSlabs, measure_biUnion_finset
    (fun f _ g _ hfg => G.slabs_disjoint a r hfg) (fun f _ => G.measurableSet_slab a r f),
    mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun f _ => G.volume_slab a hr f)
  · intro f _
    exact mul_nonneg (by positivity) (G.faceArea_nonneg a f.1)

private theorem volume_trimmedCell (A : Finset G.Index) (a : G.Index) {r : ℝ}
    (hr : 0 < r) :
    volume (G.trimmedCell A a r) =
      ENNReal.ofReal ((∏ i, (G.width a i + r)) -
        r / 2 * ∑ f ∈ G.occupiedFaces A a, G.faceArea a f.1) := by
  have hs : G.overlapSlabs A a r ⊆ G.expandedCell a r := by
    intro x hx
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hx
    exact G.slab_subset_expanded a hr f hf
  have hm : MeasurableSet (G.overlapSlabs A a r) :=
    Finset.measurableSet_biUnion _ (fun f _ => G.measurableSet_slab a r f)
  have hfin : volume (G.overlapSlabs A a r) ≠ ⊤ := by
    rw [G.volume_overlapSlabs A a hr]
    exact ENNReal.ofReal_ne_top
  have hnonneg : 0 ≤ r / 2 * ∑ f ∈ G.occupiedFaces A a, G.faceArea a f.1 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun f _ => G.faceArea_nonneg a f.1))
  rw [trimmedCell, measure_sdiff hs hm.nullMeasurableSet hfin, G.volume_expandedCell a hr,
    G.volume_overlapSlabs A a hr, ENNReal.ofReal_sub _ hnonneg]

open scoped Classical in
private theorem occupiedFaces_sum (A : Finset G.Index) (a : G.Index) :
    (∑ f ∈ G.occupiedFaces A a, G.faceArea a f.1) =
      ∑ i : Fin n, G.faceArea a i *
        ((if ∃ b ∈ A, G.Next a b i then (1 : ℝ) else 0) +
          (if ∃ b ∈ A, G.Next b a i then 1 else 0)) := by
  classical
  rw [occupiedFaces, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, HasNeighbor, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

open scoped Classical in
/-- For radii smaller than twice the cell widths, summing expanded cell
volumes and subtracting the slabs along occupied shared faces bounds the
volume of the actual Minkowski sum. -/
theorem volume_cubeExpansion_realize_le (A : Finset G.Index) {r : ℝ} (hr : 0 < r)
    (hmesh : ∀ a : G.Index, ∀ i, r / 2 < G.width a i) :
    volume (cubeExpansion n (G.realize A) r) ≤ ENNReal.ofReal (G.expansionVolumeUpper A r) := by
  have hnonneg (a : G.Index) :
      0 ≤ (∏ i : Fin n, (G.width a i + r)) -
        r / 2 * ∑ f ∈ G.occupiedFaces A a, G.faceArea a f.1 := by
    apply sub_nonneg.mpr
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg
      (fun i _ => (add_pos (G.width_pos a i) hr).le))).mp
    rw [← G.volume_overlapSlabs A a hr, ← G.volume_expandedCell a hr]
    apply measure_mono
    intro x hx
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hx
    exact G.slab_subset_expanded a hr f hf
  refine (measure_mono (G.expansion_subset_trimmed A hr hmesh)).trans
    ((measure_biUnion_finset_le A _).trans ?_)
  simp_rw [G.volume_trimmedCell A _ hr]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnonneg a), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp_rw [G.occupiedFaces_sum A]
  exact le_rfl

end CubeWulffV2.RectangularGrid
