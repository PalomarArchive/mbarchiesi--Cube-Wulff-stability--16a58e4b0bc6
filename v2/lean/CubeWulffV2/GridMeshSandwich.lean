module

public import CubeWulffV2.GridDensityGeometry

@[expose] public section

/-! Uniform compact/open mesh sandwich with a mesh threshold independent of
the box size. -/

namespace CubeWulffV2.RectangularGrid

open Set

theorem compact_open_uniform_mesh_sandwich {n : ℕ}
    (K U : Set (Space n)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ (h : ℝ) (hh : 0 < h), h < δ → ∀ m : ℕ,
        R + 1 ≤ (m : ℝ) * h / 2 →
        ∃ B : Finset (uniform n m h hh
          (fun _ => -((m : ℝ) * h / 2))).Index,
          K ⊆ uniformHalfRealize hh (fun _ => -((m : ℝ) * h / 2)) B ∧
          uniformHalfRealize hh (fun _ => -((m : ℝ) * h / 2)) B ⊆ U := by
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨R₀, hball⟩ := hK.isBounded.subset_ball (0 : Space n)
  let R := max 1 (R₀ + 1)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨δ, R, hδ, hR, ?_⟩
  intro h hh hhδ m hm
  let origin : Space n := fun _ => -((m : ℝ) * h / 2)
  have hbox : K ⊆ Set.pi Set.univ (fun i : Fin n =>
      Set.Ico (origin i) (origin i + h * (m : ℝ))) := by
    intro x hx i _
    have hnorm : ‖x‖ < R₀ := by simpa using hball hx
    have hcoord : |x i| < R₀ := lt_of_le_of_lt (norm_le_pi_norm x i) hnorm
    have hbig : R₀ < (m : ℝ) * h / 2 := by
      have hR₀ : R₀ + 1 ≤ R := le_max_right _ _
      linarith
    change origin i ≤ x i ∧ x i < origin i + h * (m : ℝ)
    dsimp [origin]
    rw [abs_lt] at hcoord
    constructor <;> nlinarith
  rcases uniform_core_cells_sandwich hh origin K U hδ (le_of_lt hhδ) hbuffer hbox with
    ⟨hfirst, hsecond⟩
  exact ⟨uniformCoreCells hh origin K, hfirst, hsecond⟩

end CubeWulffV2.RectangularGrid
