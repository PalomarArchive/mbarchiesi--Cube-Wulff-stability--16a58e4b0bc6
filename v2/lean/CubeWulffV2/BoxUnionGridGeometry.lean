module

public import CubeWulffV2.RectangularGrid
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Union

@[expose] public section

/-! Aligning box faces with sorted coordinate cuts in a rectangular grid. -/

namespace CubeWulffV2

open Set MeasureTheory

namespace RectangularGrid

private theorem exists_cell_interval {N : ℕ} (c : Fin (N + 1) → ℝ)
    (hc : StrictMono c) (l u : Fin (N + 1)) {x : ℝ} (hx : x ∈ Ico (c l) (c u)) :
    ∃ j : Fin N, c l ≤ c j.castSucc ∧ c j.succ ≤ c u ∧ x ∈ Ico (c j.castSucc) (c j.succ) := by
  let f (k : ℕ) := c ⟨min k N, by omega⟩
  have hext : x ∈ Ico (f 0) (f N) :=
    ⟨(hc.monotone (show (⟨min 0 N, by omega⟩ : Fin (N + 1)) ≤ l by simp)).trans hx.1,
     hx.2.trans_le (hc.monotone (show u ≤ (⟨min N N, by omega⟩ : Fin (N + 1)) by
       change u.val ≤ min N N; simp; omega))⟩
  obtain ⟨k, hmem⟩ := mem_iUnion.mp (Ico_subset_biUnion_Ico N f hext)
  obtain ⟨hk, hkx⟩ := mem_iUnion.mp hmem
  have hkn := Finset.mem_range.mp hk
  let j : Fin N := ⟨k, hkn⟩
  have hj : x ∈ Ico (c j.castSucc) (c j.succ) := by
    simpa [f,j,Nat.min_eq_left hkn.le,Nat.min_eq_left hkn] using hkx
  refine ⟨j, hc.monotone ?_, hc.monotone ?_, hj⟩
  · by_contra! hb
    have hle : j.succ ≤ l := by change j.val + 1 ≤ l.val; exact hb
    exact (not_lt_of_ge ((hc.monotone hle).trans hx.1)) hj.2
  · by_contra! hb
    have hle : u ≤ j.castSucc := by change u.val ≤ j.val; exact Nat.le_of_lt_succ hb
    exact (not_lt_of_ge ((hc.monotone hle).trans hj.1)) hx.2

noncomputable def boxCells {m : ℕ} (G : RectangularGrid m) (l u : Space m) : Finset G.Index := by
  classical
  exact Finset.univ.filter (fun a => l ≤ G.lower a ∧ G.upper a ≤ u)

/-- Keeping the cells inside a box whose faces are grid cuts recovers the closed box a.e. -/
theorem realize_boxCells_ae {m : ℕ} (G : RectangularGrid m) (l u : Space m)
    (hl : ∀ i, l i ∈ range (G.cut i)) (hu : ∀ i, u i ∈ range (G.cut i)) :
    G.realize (G.boxCells l u) =ᵐ[volume] Icc l u := by
  classical
  let C (a : G.Index) := Set.pi univ fun i => Ico (G.lower a i) (G.upper a i)
  have hC (a : G.Index) : G.cell a =ᵐ[volume] C a :=
    Measure.pi_Ioo_ae_eq_pi_Icc.trans Measure.pi_Ico_ae_eq_pi_Icc.symm
  have hcover : (⋃ a ∈ G.boxCells l u, C a) = Set.pi univ (fun i => Ico (l i) (u i)) := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hx⟩ i _
      have hab : l ≤ G.lower a ∧ G.upper a ≤ u := by simpa [boxCells] using ha
      exact ⟨(hab.1 i).trans (hx i (mem_univ _)).1,
        (hx i (mem_univ _)).2.trans_le (hab.2 i)⟩
    · intro hx
      have aux (i : Fin m) : ∃ j : Fin (G.count i), l i ≤ G.cut i j.castSucc ∧
          G.cut i j.succ ≤ u i ∧ x i ∈ Ico (G.cut i j.castSucc) (G.cut i j.succ) := by
        obtain ⟨li, hli⟩ := hl i
        obtain ⟨ui, hui⟩ := hu i
        rw [← hli, ← hui]
        apply exists_cell_interval _ (G.increasing i)
        simpa [hli,hui] using hx i (mem_univ _)
      choose a ha using aux
      exact ⟨a, by
        simp only [boxCells, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun i => (ha i).1, fun i => (ha i).2.1⟩,
        fun i _ => (ha i).2.2⟩
  apply (ae_eq_set_biUnion (G.boxCells l u).countable_toSet (fun a _ => hC a)).trans
  change (⋃ a ∈ G.boxCells l u, C a) =ᵐ[volume] Icc l u
  rw [hcover]
  exact Measure.univ_pi_Ico_ae_eq_Icc

end RectangularGrid

structure RectangularGrid.AxisCuts where
  count : ℕ
  cut : Fin (count+1) → ℝ
  increasing : StrictMono cut

theorem RectangularGrid.exists_axisCuts (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ C : RectangularGrid.AxisCuts, ∀ x ∈ S, x ∈ range C.cut := by
  classical
  have hcard := Finset.card_pos.mpr hS
  have h : S.card = S.card - 1 + 1 := by omega
  let C : RectangularGrid.AxisCuts := ⟨_, S.orderEmbOfFin h, (S.orderEmbOfFin h).strictMono⟩
  refine ⟨C, ?_⟩
  intro x hx
  change x ∈ range (S.orderEmbOfFin h)
  rwa [Finset.range_orderEmbOfFin]

end CubeWulffV2
