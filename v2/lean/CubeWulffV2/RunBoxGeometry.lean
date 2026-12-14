module

public import CubeWulffV2.RunBasics
public import CubeWulffV2.Asymmetry
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! The geometric step of Lemma 3: the unit cube centred at the centre of the box
`B_C` built on one run per direction. -/

namespace CubeWulffV2

open MeasureTheory

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

theorem sum_Icc_succ_sub_castSucc {k : ℕ} (f : Fin (k + 1) → ℝ)
    (a b : Fin k) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, (f m.succ - f m.castSucc) = f b.succ - f a.castSucc := by
  have hab' : (a : ℕ) ≤ b := Fin.le_iff_val_le_val.mp hab
  have h1 : insert a.castSucc (Finset.Icc a.succ b.succ) = Finset.Icc a.castSucc b.succ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc, Fin.ext_iff, Fin.le_iff_val_le_val,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have h1_not_mem : a.castSucc ∉ Finset.Icc a.succ b.succ := by
    simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    omega
  have h2 : insert b.succ (Finset.Icc a.castSucc b.castSucc) = Finset.Icc a.castSucc b.succ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc, Fin.ext_iff, Fin.le_iff_val_le_val,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have h2_not_mem : b.succ ∉ Finset.Icc a.castSucc b.castSucc := by
    simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    omega
  have hsum_succ : ∑ m ∈ Finset.Icc a b, f m.succ = ∑ x ∈ Finset.Icc a.succ b.succ, f x := by
    rw [← Fin.map_succEmb_Icc, Finset.sum_map]
    rfl
  have hsum_cast : ∑ m ∈ Finset.Icc a b, f m.castSucc =
      ∑ x ∈ Finset.Icc a.castSucc b.castSucc, f x := by
    rw [← Fin.map_castSuccEmb_Icc, Finset.sum_map]
    rfl
  have heq1 : ∑ x ∈ Finset.Icc a.castSucc b.succ, f x =
      f a.castSucc + ∑ x ∈ Finset.Icc a.succ b.succ, f x := by
    rw [← h1, Finset.sum_insert h1_not_mem]
  have heq2 : ∑ x ∈ Finset.Icc a.castSucc b.succ, f x =
      f b.succ + ∑ x ∈ Finset.Icc a.castSucc b.castSucc, f x := by
    rw [← h2, Finset.sum_insert h2_not_mem]
  rw [Finset.sum_sub_distrib, hsum_succ, hsum_cast]
  linarith

theorem run_eq_Icc (A : Finset G.Index) (c : G.Index) (i : Fin n)
    (hne : (G.run A c i).Nonempty) :
    G.run A c i = Finset.Icc ((G.run A c i).min' hne) ((G.run A c i).max' hne) := by
  ext m
  simp only [Finset.mem_Icc]
  constructor
  · intro hm
    exact ⟨Finset.min'_le _ m hm, Finset.le_max' _ m hm⟩
  · rintro ⟨hm1, hm2⟩
    exact G.mem_run_of_between (Finset.min'_mem _ hne) (Finset.max'_mem _ hne) hm1 hm2

theorem runLength_eq_cut_sub (A : Finset G.Index) (c : G.Index) (i : Fin n)
    (hne : (G.run A c i).Nonempty) :
    G.cut i ((G.run A c i).max' hne).succ - G.cut i ((G.run A c i).min' hne).castSucc =
      G.runLength A c i := by
  conv_rhs => rw [runLength, G.run_eq_Icc A c i hne]
  exact (sum_Icc_succ_sub_castSucc (G.cut i) _ _
    (Finset.min'_le _ _ (Finset.max'_mem _ hne))).symm

theorem volume_Ioo_sdiff_centered_le (lo hi : ℝ) :
    volume (Set.Ioo lo hi \ Set.Ioo ((lo + hi) / 2 - 1 / 2) ((lo + hi) / 2 + 1 / 2)) ≤
      ENNReal.ofReal (max (hi - lo - 1) 0) := by
  let z := (lo + hi) / 2
  have hsub : Set.Ioo lo hi \ Set.Ioo (z - 1 / 2) (z + 1 / 2) ⊆
      Set.Ioc lo (z - 1 / 2) ∪ Set.Ico (z + 1 / 2) hi := by
    intro x hx
    rcases hx with ⟨⟨hxlo, hxhi⟩, hxn⟩
    rcases le_or_gt x (z - 1 / 2) with hle | hgt
    · exact Or.inl ⟨hxlo, hle⟩
    · refine Or.inr ⟨?_, hxhi⟩
      by_contra hlt
      exact hxn ⟨hgt, lt_of_not_ge hlt⟩
  have h1 : z - 1 / 2 - lo = (hi - lo - 1) / 2 := by dsimp [z]; ring
  have h2 : hi - (z + 1 / 2) = (hi - lo - 1) / 2 := by dsimp [z]; ring
  calc
    volume (Set.Ioo lo hi \ Set.Ioo (z - 1 / 2) (z + 1 / 2)) ≤
        volume (Set.Ioc lo (z - 1 / 2) ∪ Set.Ico (z + 1 / 2) hi) :=
      measure_mono hsub
    _ ≤ volume (Set.Ioc lo (z - 1 / 2)) + volume (Set.Ico (z + 1 / 2) hi) :=
      measure_union_le _ _
    _ = ENNReal.ofReal ((hi - lo - 1) / 2) + ENNReal.ofReal ((hi - lo - 1) / 2) := by
      rw [Real.volume_Ioc, Real.volume_Ico, h1, h2]
    _ = ENNReal.ofReal (max (hi - lo - 1) 0) := by
      rcases le_or_gt (hi - lo - 1) 0 with hle | hgt
      · have hle2 : (hi - lo - 1) / 2 ≤ 0 := by linarith
        rw [ENNReal.ofReal_of_nonpos hle2, max_eq_right hle, ENNReal.ofReal_zero, add_zero]
      · have hge2 : 0 ≤ (hi - lo - 1) / 2 := by linarith
        rw [← ENNReal.ofReal_add hge2 hge2, add_halves, max_eq_left hgt.le]

theorem boxMass_nonneg (A : Finset G.Index) (C : Fin n → G.Index) :
    0 ≤ G.boxMass A C := by
  unfold boxMass
  exact Finset.sum_nonneg (fun c _ => G.cellMass_nonneg c)

theorem boxCut_nonneg (A : Finset G.Index) (C : Fin n → G.Index) :
    0 ≤ G.boxCut A C := by
  unfold boxCut
  refine Finset.sum_nonneg (fun i _ => mul_nonneg (le_max_right _ _) ?_)
  exact Finset.prod_nonneg (fun j _ => G.runLength_nonneg A (C j) j)

/-- For the unit cube `Q_C` with the same centre as the box `B_C`,
`|E ∩ Q_C| ≥ |E ∩ B_C| - |B_C \ Q_C|` and `|B_C \ Q_C| ≤ ∑ (|C_i| - 1)_+ ∏_{j ≠ i} |C_j|`. -/
theorem exists_translatedCube_inter_ge (A : Finset G.Index) (C : Fin n → G.Index)
    (hC : ∀ i, C i ∈ A) :
    ∃ z : Space n,
      G.boxMass A C - G.boxCut A C ≤ (volume (G.realize A ∩ translatedCube n z)).toReal := by
  classical
  have hne : ∀ i, (G.run A (C i) i).Nonempty :=
    fun i => ⟨C i i, G.mem_run_self (hC i) i⟩
  let lo : Fin n → ℝ := fun i => G.cut i ((G.run A (C i) i).min' (hne i)).castSucc
  let hi : Fin n → ℝ := fun i => G.cut i ((G.run A (C i) i).max' (hne i)).succ
  let z : Space n := fun i => (lo i + hi i) / 2
  refine ⟨z, ?_⟩
  let B : Set (Space n) := Set.pi Set.univ (fun i => Set.Ioo (lo i) (hi i))
  let Q : Set (Space n) := translatedCube n z
  let A' : Finset G.Index := A.filter (fun c => ∀ i, c i ∈ G.run A (C i) i)
  have hmass_eq : ENNReal.ofReal (G.boxMass A C) = volume (G.realize A') := by
    rw [G.volume_realize A', boxMass]
  have hrealize_sub : G.realize A' ⊆ G.realize A ∩ B := by
    intro x hx
    rw [G.mem_realize] at hx
    rcases hx with ⟨c, hcA', hxc⟩
    rw [Finset.mem_filter] at hcA'
    refine ⟨G.mem_realize.mpr ⟨c, hcA'.1, hxc⟩, ?_⟩
    intro i _
    have hxi := hxc i (Set.mem_univ i)
    have hmin : (G.run A (C i) i).min' (hne i) ≤ c i :=
      Finset.min'_le _ _ (hcA'.2 i)
    have hmax : c i ≤ (G.run A (C i) i).max' (hne i) :=
      Finset.le_max' _ _ (hcA'.2 i)
    have hlo : lo i ≤ G.lower c i :=
      (G.increasing i).monotone (Fin.castSucc_le_castSucc_iff.mpr hmin)
    have hhi : G.upper c i ≤ hi i :=
      (G.increasing i).monotone (Fin.succ_le_succ_iff.mpr hmax)
    exact ⟨lt_of_le_of_lt hlo hxi.1, lt_of_lt_of_le hxi.2 hhi⟩
  have hinter_sub : G.realize A ∩ B ⊆ (G.realize A ∩ Q) ∪ (B \ Q) := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact Or.inl ⟨hx.1, hxQ⟩
    · exact Or.inr ⟨hx.2, hxQ⟩
  let P : Fin n → Set (Space n) := fun i =>
    Set.pi Set.univ (Function.update (fun j => Set.Ioo (lo j) (hi j)) i
      (Set.Ioo (lo i) (hi i) \ Set.Ioo (z i - 1 / 2) (z i + 1 / 2)))
  have hsdiff_sub : B \ Q ⊆ ⋃ i : Fin n, P i := by
    intro x hx
    rcases hx with ⟨hxB, hxQ⟩
    have hnot : ¬ ∀ i, x i ∈ Set.Ioo (z i - 1 / 2) (z i + 1 / 2) := by
      intro hall
      apply hxQ
      rw [show Q = translatedCube n z from rfl, translatedCube_eq_pi]
      intro i _
      exact hall i
    rcases not_forall.mp hnot with ⟨i, hxi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    intro j _
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact ⟨hxB j (Set.mem_univ j), hxi⟩
    · rw [Function.update_of_ne hji]
      exact hxB j (Set.mem_univ j)
  have hlen : ∀ j, hi j - lo j = G.runLength A (C j) j :=
    fun j => G.runLength_eq_cut_sub A (C j) j (hne j)
  have hP_vol : ∀ i : Fin n, volume (P i) ≤
      ENNReal.ofReal (max (G.runLength A (C i) i - 1) 0 *
        ∏ j ∈ Finset.univ.erase i, G.runLength A (C j) j) := by
    intro i
    have hprod_erase : ∏ j ∈ Finset.univ.erase i,
        volume (Function.update (fun j => Set.Ioo (lo j) (hi j)) i
          (Set.Ioo (lo i) (hi i) \ Set.Ioo (z i - 1 / 2) (z i + 1 / 2)) j) =
        ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, G.runLength A (C j) j) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => G.runLength_nonneg A (C j) j)]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Real.volume_Ioo, hlen j]
    have hslice : volume (Set.Ioo (lo i) (hi i) \ Set.Ioo (z i - 1 / 2) (z i + 1 / 2)) ≤
        ENNReal.ofReal (max (G.runLength A (C i) i - 1) 0) := by
      simpa only [z, hlen i] using volume_Ioo_sdiff_centered_le (lo i) (hi i)
    rw [show P i = _ from rfl, volume_pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, hprod_erase,
      ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul_left hslice _
  have hcut_vol : volume (B \ Q) ≤ ENNReal.ofReal (G.boxCut A C) := by
    calc
      volume (B \ Q) ≤ volume (⋃ i : Fin n, P i) := measure_mono hsdiff_sub
      _ ≤ ∑ i : Fin n, volume (P i) := measure_iUnion_fintype_le volume P
      _ ≤ ∑ i : Fin n, ENNReal.ofReal (max (G.runLength A (C i) i - 1) 0 *
            ∏ j ∈ Finset.univ.erase i, G.runLength A (C j) j) :=
          Finset.sum_le_sum (fun i _ => hP_vol i)
      _ = ENNReal.ofReal (G.boxCut A C) := by
          rw [boxCut, ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact mul_nonneg (le_max_right _ _)
            (Finset.prod_nonneg (fun j _ => G.runLength_nonneg A (C j) j))
  have hvol_ineq : ENNReal.ofReal (G.boxMass A C) ≤
      volume (G.realize A ∩ Q) + ENNReal.ofReal (G.boxCut A C) := by
    calc
      ENNReal.ofReal (G.boxMass A C) = volume (G.realize A') := hmass_eq
      _ ≤ volume (G.realize A ∩ B) := measure_mono hrealize_sub
      _ ≤ volume ((G.realize A ∩ Q) ∪ (B \ Q)) := measure_mono hinter_sub
      _ ≤ volume (G.realize A ∩ Q) + volume (B \ Q) := measure_union_le _ _
      _ ≤ volume (G.realize A ∩ Q) + ENNReal.ofReal (G.boxCut A C) :=
          add_le_add_right hcut_vol _
  have hEQ_fin : volume (G.realize A ∩ Q) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left (G.volume_realize_ne_top A)
  have hrhs_fin : volume (G.realize A ∩ Q) + ENNReal.ofReal (G.boxCut A C) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hEQ_fin, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hvol_ineq
  rw [ENNReal.toReal_ofReal (G.boxMass_nonneg A C),
    ENNReal.toReal_add hEQ_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.boxCut_nonneg A C)] at hreal
  linarith

end RectangularGrid

end CubeWulffV2
