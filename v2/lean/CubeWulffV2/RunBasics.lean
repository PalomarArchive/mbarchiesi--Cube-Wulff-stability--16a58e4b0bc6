module

public import CubeWulffV2.EntropyGrid

@[expose] public section

/-! Elementary properties of runs. -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

theorem stepWidth_pos (i : Fin n) (m : Fin (G.count i)) : 0 < G.stepWidth i m := by
  exact sub_pos.mpr (G.increasing i Fin.castSucc_lt_succ)

theorem width_eq_stepWidth (a : G.Index) (i : Fin n) : G.width a i = G.stepWidth i (a i) := by
  rfl

theorem mem_run_iff {A : Finset G.Index} {c : G.Index} {i : Fin n} {m : Fin (G.count i)} :
    m ∈ G.run A c i ↔ G.InRun A c i m := by
  classical
  unfold run
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_run_self {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    c i ∈ G.run A c i := by
  rw [mem_run_iff]
  intro t h1 h2
  rw [min_self] at h1
  rw [max_self] at h2
  rw [le_antisymm h2 h1, Function.update_eq_self]
  exact hc

/-- A nonempty run goes through an occupied cell. -/
theorem mem_of_mem_run {A : Finset G.Index} {c : G.Index} {i : Fin n} {m : Fin (G.count i)}
    (hm : m ∈ G.run A c i) : c ∈ A := by
  have := (mem_run_iff G).1 hm (c i) (min_le_left _ _) (le_max_left _ _)
  rwa [Function.update_eq_self] at this

theorem update_mem_of_mem_run {A : Finset G.Index} {c : G.Index} {i : Fin n}
    {m : Fin (G.count i)} (hm : m ∈ G.run A c i) : Function.update c i m ∈ A := by
  exact (mem_run_iff G).1 hm m (min_le_right _ _) (le_max_right _ _)

/-- Runs are intervals of positions. -/
theorem mem_run_of_between {A : Finset G.Index} {c : G.Index} {i : Fin n}
    {m₁ m₂ t : Fin (G.count i)} (h₁ : m₁ ∈ G.run A c i) (h₂ : m₂ ∈ G.run A c i)
    (ht₁ : m₁ ≤ t) (ht₂ : t ≤ m₂) : t ∈ G.run A c i := by
  rw [mem_run_iff] at h₁ h₂ ⊢
  intro s hs1 hs2
  rcases le_total (c i) t with h | h
  · rw [min_eq_left h] at hs1
    rw [max_eq_right h] at hs2
    exact h₂ s (le_trans (min_le_left _ _) hs1) (le_trans hs2 (le_trans ht₂ (le_max_right _ _)))
  · rw [min_eq_right h] at hs1
    rw [max_eq_left h] at hs2
    exact h₁ s (le_trans (min_le_right _ _) (le_trans ht₁ hs1)) (le_trans hs2 (le_max_left _ _))

/-- Interval covering: `[x, z] ⊆ [x, y] ∪ [y, z]` for positions on a line,
with intervals written via `min`/`max`. -/
theorem interval_cover {k : ℕ} (x y z t : Fin k) (h1 : min x z ≤ t) (h2 : t ≤ max x z) :
    (min x y ≤ t ∧ t ≤ max x y) ∨ (min y z ≤ t ∧ t ≤ max y z) := by
  simp only [Fin.le_def, Fin.val_min, Fin.val_max] at *
  omega

/-- All cells of a run have the same run. -/
theorem run_update {A : Finset G.Index} {c : G.Index} {i : Fin n} {m : Fin (G.count i)}
    (hm : m ∈ G.run A c i) : G.run A (Function.update c i m) i = G.run A c i := by
  rw [mem_run_iff] at hm
  ext m'
  rw [mem_run_iff, mem_run_iff]
  unfold InRun
  simp only [Function.update_idem, Function.update_self]
  constructor
  · intro h t h1 h2
    rcases interval_cover (c i) m m' t h1 h2 with ht | ht
    · exact hm t ht.1 ht.2
    · exact h t ht.1 ht.2
  · intro h t h1 h2
    rcases interval_cover m (c i) m' t h1 h2 with ht | ht
    · rw [min_comm] at ht
      rw [max_comm] at ht
      exact hm t ht.1 ht.2
    · exact h t ht.1 ht.2

theorem runLength_update {A : Finset G.Index} {c : G.Index} {i : Fin n} {m : Fin (G.count i)}
    (hm : m ∈ G.run A c i) : G.runLength A (Function.update c i m) i = G.runLength A c i := by
  unfold runLength
  rw [G.run_update hm]

/-- Membership in a run is symmetric along a line. -/
theorem mem_run_update_comm {A : Finset G.Index} (c : G.Index) (i : Fin n)
    (m t : Fin (G.count i)) :
    t ∈ G.run A (Function.update c i m) i ↔ m ∈ G.run A (Function.update c i t) i := by
  rw [mem_run_iff, mem_run_iff]
  unfold InRun
  simp only [Function.update_idem, Function.update_self]
  rw [min_comm, max_comm]

theorem runLength_pos {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    0 < G.runLength A c i := by
  exact Finset.sum_pos (fun m _ => G.stepWidth_pos i m) ⟨c i, G.mem_run_self hc i⟩

theorem runLength_nonneg (A : Finset G.Index) (c : G.Index) (i : Fin n) :
    0 ≤ G.runLength A c i := by
  exact Finset.sum_nonneg (fun m _ => (G.stepWidth_pos i m).le)

theorem stepWidth_le_runLength {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    G.stepWidth i (c i) ≤ G.runLength A c i := by
  exact Finset.single_le_sum (f := fun m => G.stepWidth i m)
    (fun m _ => (G.stepWidth_pos i m).le) (G.mem_run_self hc i)

open Classical in
/-- Along a line in direction `i`, the normalized widths of the cells whose run
contains the position `t` add up to one when the cell at position `t` is
occupied, and to zero otherwise. -/
theorem sum_stepWidth_div_runLength (A : Finset G.Index) (c : G.Index) (i : Fin n)
    (t : Fin (G.count i)) :
    ∑ m ∈ Finset.univ.filter (fun m => t ∈ G.run A (Function.update c i m) i),
        G.stepWidth i m / G.runLength A (Function.update c i m) i =
      if Function.update c i t ∈ A then 1 else 0 := by
  split_ifs with h
  · set ct := Function.update c i t with hct
    have hfilter : Finset.univ.filter (fun m => t ∈ G.run A (Function.update c i m) i)
        = G.run A ct i := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact G.mem_run_update_comm c i m t
    rw [hfilter]
    have hterm : ∀ m ∈ G.run A ct i, G.stepWidth i m / G.runLength A (Function.update c i m) i
        = G.stepWidth i m / G.runLength A ct i := by
      intro m hm
      have : Function.update c i m = Function.update ct i m := by
        rw [hct, Function.update_idem]
      rw [this, G.runLength_update hm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self (G.runLength_pos h i).ne'
  · apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_filter] at hm
    have := G.update_mem_of_mem_run hm.2
    rw [Function.update_idem] at this
    exact absurd this h

/-- The mass of a cell factors as the width in direction `i` times the area of
the face orthogonal to `i`. -/
theorem cellMass_eq_stepWidth_mul_faceArea (c : G.Index) (i : Fin n) :
    G.cellMass c = G.stepWidth i (c i) * G.faceArea c i := by
  unfold cellMass faceArea
  rw [← width_eq_stepWidth]
  exact (Finset.mul_prod_erase Finset.univ (fun j => G.width c j) (Finset.mem_univ i)).symm

theorem faceArea_update (c : G.Index) (i : Fin n) (m : Fin (G.count i)) :
    G.faceArea (Function.update c i m) i = G.faceArea c i := by
  unfold faceArea
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [width, upper, lower, Function.update_of_ne hji]

theorem cellMass_pos (c : G.Index) : 0 < G.cellMass c := by
  exact Finset.prod_pos (fun i _ => G.width_pos c i)

theorem runArea_pos {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) (i : Fin n) :
    0 < G.runArea A i := by
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hA
  exact Finset.sum_pos (fun c hc => div_pos (G.cellMass_pos c) (G.runLength_pos hc i)) hne

theorem marginal_pos {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (B : Finset (Fin n)) :
    0 < G.marginal A B c := by
  classical
  unfold marginal
  apply Finset.sum_pos'
  · intro c' _
    exact Finset.prod_nonneg (fun k _ => (G.width_pos c' k).le)
  · exact ⟨c, Finset.mem_filter.2 ⟨hc, fun k _ => rfl⟩,
      Finset.prod_pos (fun k _ => G.width_pos c k)⟩

theorem marginal_empty (A : Finset G.Index) (c : G.Index) :
    G.marginal A ∅ c = ∑ c' ∈ A, G.cellMass c' := by
  classical
  unfold marginal cellMass
  simp

theorem marginal_univ {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) :
    G.marginal A Finset.univ c = 1 := by
  classical
  unfold marginal
  have hfilter : A.filter (fun c' => ∀ k ∈ (Finset.univ : Finset (Fin n)), c' k = c k) = {c} := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_implies, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      exact funext h
    · rintro rfl
      exact ⟨hc, fun _ => rfl⟩
  rw [hfilter, Finset.sum_singleton, Finset.compl_univ, Finset.prod_empty]

theorem excess_nonneg (A : Finset G.Index) : 0 ≤ G.excess A := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun c _ => mul_nonneg (G.cellMass_nonneg c) (le_max_right _ _)))

end RectangularGrid

end CubeWulffV2
