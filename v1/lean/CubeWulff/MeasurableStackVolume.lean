module

public import CubeWulff.BoxStackGridGeometry
public import CubeWulff.PrismComparison

@[expose] public section

/-! Volumes and symmetric differences of stacks with Lebesgue measurable sections. -/

namespace CubeWulff

open MeasureTheory Set
open scoped symmDiff

private theorem nullMeasurableSet_prism {m : ℕ} {R : Set (Space m)}
    (hR : NullMeasurableSet R volume) (a b : ℝ) : NullMeasurableSet (prism m R a b) volume := by
  obtain ⟨T, hT, heq⟩ := hR
  exact ⟨prism m T a b, measurableSet_prism hT a b,
    prism_congr_ae ⟨T, hT, heq⟩ hT.nullMeasurableSet heq a b⟩

private theorem layer_index_unique {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    {i j : Fin N} {y : ℝ} (hi : y ∈ Ioo (a i.castSucc) (a i.succ))
    (hj : y ∈ Ioo (a j.castSucc) (a j.succ)) : i = j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · have hcut := ha.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact False.elim ((hi.2.trans_le hcut).not_ge hj.1.le)
  · exact heq
  · have hcut := ha.monotone (Fin.succ_le_castSucc_iff.mpr hji)
    exact False.elim ((hj.2.trans_le hcut).not_ge hi.1.le)

/-- Volume of a finite stack with prescribed cuts and Lebesgue measurable sections. -/
theorem volume_boxStack {m N : ℕ} (R : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, NullMeasurableSet (R j) volume) :
    volume (boxStack R a) = ∑ j, ENNReal.ofReal (a j.succ - a j.castSucc) * volume (R j) := by
  unfold boxStack
  rw [measure_iUnion₀, tsum_fintype]
  · simp_rw [volume_prism _ _ _ _ (hR _)]
  · intro i j hij
    apply Disjoint.aedisjoint
    exact Set.disjoint_left.mpr fun _ hi hj => hij (layer_index_unique ha hi.1 hj.1)
  · exact fun j => nullMeasurableSet_prism (hR j) _ _

/-- With the same cuts on both stacks, the symmetric-difference volume is the
sum of the symmetric-difference volumes in the individual layers. -/
theorem volume_boxStack_symmDiff {m N : ℕ} (R S : Fin N → Set (Space m)) (a : Fin (N + 1) → ℝ)
    (ha : StrictMono a) (hR : ∀ j, NullMeasurableSet (R j) volume)
    (hS : ∀ j, NullMeasurableSet (S j) volume) :
    volume (boxStack R a ∆ boxStack S a) =
      ∑ j, ENNReal.ofReal (a j.succ - a j.castSucc) * volume (R j ∆ S j) := by
  have hstack : boxStack R a ∆ boxStack S a = boxStack (fun j => R j ∆ S j) a := by
    ext x
    by_cases hx : ∃ j : Fin N, x (Fin.last m) ∈ Ioo (a j.castSucc) (a j.succ)
    · obtain ⟨j, hj⟩ := hx
      have hmem (T : Fin N → Set (Space m)) :
          x ∈ boxStack T a ↔ (fun i => x i.castSucc) ∈ T j := by
        constructor
        · intro h
          obtain ⟨k, hk⟩ := mem_iUnion.mp h
          obtain rfl := layer_index_unique ha hk.1 hj
          exact hk.2
        · exact fun h => mem_iUnion.mpr ⟨j, hj, h⟩
      simp only [Set.mem_symmDiff, hmem]
    · have hnone (T : Fin N → Set (Space m)) : x ∉ boxStack T a := by
        intro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact hx ⟨j, hj.1⟩
      simp only [Set.mem_symmDiff, hnone, not_false_eq_true, false_and, or_self]
  rw [hstack, volume_boxStack _ a ha (fun j => (hR j).symmDiff (hS j))]

end CubeWulff
