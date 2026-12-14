module

public import CubeWulff.BoxUnionGridGeometry
public import CubeWulff.FiniteCubeUnion
public import CubeWulff.GridDistributionalPerimeter
public import CubeWulff.PerimeterCalculus
public import CubeWulff.PrismGeometry

@[expose] public section

/-! Finite unions of open boxes admit a common finite rectangular grid. -/

namespace CubeWulff

open Set MeasureTheory

/-- The bounded, open, axis-parallel box with the given lower and upper endpoints. -/
def openBox {n : ℕ} (l u : Space n) : Set (Space n) :=
  Set.pi Set.univ fun i => Set.Ioo (l i) (u i)

/-- A finite union of bounded open axis-parallel boxes. -/
def IsFiniteBoxUnion {n : ℕ} (E : Set (Space n)) : Prop :=
  ∃ (N : ℕ) (l u : Fin N → Space n), E = ⋃ j, openBox (l j) (u j)

theorem IsFiniteBoxUnion.measurableSet {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) : MeasurableSet E := by
  obtain ⟨N, l, u, rfl⟩ := hE
  exact MeasurableSet.iUnion fun j =>
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

theorem IsFiniteCubeUnion.isFiniteBoxUnion {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteCubeUnion E) : IsFiniteBoxUnion E := by
  obtain ⟨r, _, S, rfl⟩ := hE
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  refine ⟨S.card, fun j i => (e j : Space n) i - r / 2,
    fun j i => (e j : Space n) i + r / 2, ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop, openBox, scaledCube]
  constructor
  · rintro ⟨z, hz, hx⟩
    exact ⟨e.symm ⟨z, hz⟩, by simpa using hx⟩
  · rintro ⟨j, hj⟩
    exact ⟨e j, (e j).property, hj⟩

theorem dilateSet_openBox {n : ℕ} {c : ℝ} (hc : 0 < c) (l u : Space n) :
    dilateSet c (openBox l u) = openBox (fun i => c * l i) (fun i => c * u i) := by
  ext x
  simp only [dilateSet, Set.mem_preimage, openBox, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Ioo]
  apply forall_congr'
  intro i
  simp only [lt_div_iff₀ hc, div_lt_iff₀ hc, mul_comm c]

theorem IsFiniteBoxUnion.dilateSet {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) {c : ℝ} (hc : 0 < c) :
    IsFiniteBoxUnion (CubeWulff.dilateSet c E) := by
  obtain ⟨N, l, u, rfl⟩ := hE
  refine ⟨N, fun j i => c * l j i, fun j i => c * u j i, ?_⟩
  change (fun x : Space n => fun i => x i / c) ⁻¹' (⋃ j, openBox (l j) (u j)) = _
  rw [Set.preimage_iUnion]
  exact iUnion_congr (fun j => dilateSet_openBox hc (l j) (u j))

theorem IsFiniteBoxUnion.prism {m : ℕ} {R : Set (Space m)}
    (hR : IsFiniteBoxUnion R) (a b : ℝ) : IsFiniteBoxUnion (CubeWulff.prism m R a b) := by
  obtain ⟨N, l, u, rfl⟩ := hR
  refine ⟨N, fun j => Fin.snoc (l j) a, fun j => Fin.snoc (u j) b, ?_⟩
  ext x
  simp only [CubeWulff.prism, mem_ofPred_eq, mem_iUnion, openBox,
    Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo, Fin.forall_iff_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
  tauto

namespace RectangularGrid

theorem isFiniteBoxUnion_realize {n : ℕ} (G : RectangularGrid n) (A : Finset G.Index) :
    IsFiniteBoxUnion (G.realize A) := by
  let e : Fin A.card ≃ A := (Finset.equivFin A).symm
  refine ⟨A.card, fun j => G.lower (e j), fun j => G.upper (e j), ?_⟩
  ext x
  rw [G.mem_realize]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha, hx⟩
    refine ⟨e.symm ⟨a, ha⟩, ?_⟩
    change x ∈ G.cell (e (e.symm ⟨a, ha⟩)).val
    rw [e.apply_symm_apply]
    exact hx
  · rintro ⟨j, hj⟩
    exact ⟨e j, (e j).property, hj⟩

/-- Keeping the cells inside a box with endpoints on grid cuts recovers its open interior a.e. -/
theorem realize_boxCells_ae_openBox {n : ℕ} (G : RectangularGrid n) (l u : Space n)
    (hl : ∀ i, l i ∈ range (G.cut i)) (hu : ∀ i, u i ∈ range (G.cut i)) :
    G.realize (G.boxCells l u) =ᵐ[volume] openBox l u :=
  (G.realize_boxCells_ae l u hl hu).trans Measure.univ_pi_Ioo_ae_eq_Icc.symm

/-- Sort all box endpoints in each coordinate into one common grid. The extra cut at zero
also supplies a grid when the family of boxes is empty. -/
theorem exists_openBox_grid {n N : ℕ} (l u : Fin N → Space n) :
    ∃ G : RectangularGrid n, ∀ j,
      G.realize (G.boxCells (l j) (u j)) =ᵐ[volume] openBox (l j) (u j) := by
  classical
  let S (i : Fin n) := insert 0 (Finset.univ.image (fun j => l j i) ∪
    Finset.univ.image (fun j => u j i))
  choose C hC using fun i => exists_axisCuts (S i) ⟨0, by simp [S]⟩
  let G : RectangularGrid n := ⟨fun i => (C i).count, fun i => (C i).cut,
    fun i => (C i).increasing⟩
  exact ⟨G, fun j => G.realize_boxCells_ae_openBox (l j) (u j)
    (fun i => hC i _ (by simp [S])) (fun i => hC i _ (by simp [S]))⟩

end RectangularGrid

/-- A finite union of boxes agrees a.e. with the union of the occupied cells of a common grid. -/
theorem IsFiniteBoxUnion.exists_grid_realization {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) :
    ∃ (G : RectangularGrid n) (A : Finset G.Index), G.realize A =ᵐ[volume] E := by
  classical
  obtain ⟨N, l, u, rfl⟩ := hE
  obtain ⟨G, hG⟩ := RectangularGrid.exists_openBox_grid l u
  let B j := G.boxCells (l j) (u j)
  let A := Finset.univ.biUnion B
  have hfull : G.realize A = ⋃ j, G.realize (B j) := by
    ext x
    simp only [G.mem_realize, A, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_iUnion]
    grind
  exact ⟨G, A, hfull ▸ Filter.EventuallyEqSet.countable_iUnion hG⟩

theorem IsFiniteBoxUnion.volume_ne_top {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) : volume E ≠ ⊤ := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  exact measure_congr hA ▸ G.volume_realize_ne_top A

theorem IsFiniteBoxUnion.hasFinitePerimeter {n : ℕ} {E : Set (Space n)}
    (hE : IsFiniteBoxUnion E) : HasFinitePerimeter E := by
  obtain ⟨G, A, hA⟩ := hE.exists_grid_realization
  exact (hasFinitePerimeter_congr_ae hA).mp (G.hasFinitePerimeter_realize A)

end CubeWulff
