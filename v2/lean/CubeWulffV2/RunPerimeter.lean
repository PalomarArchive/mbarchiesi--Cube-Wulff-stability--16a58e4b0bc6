module

public import CubeWulffV2.RunBasics

@[expose] public section

/-! Equation (15) on a rectangular grid: in every direction the exposed faces are
the run starts and the run ends, and each family has total area `M_i`. -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

theorem not_exists_next_left_iff {A : Finset G.Index} {a : G.Index} (ha : a ∈ A) (i : Fin n) :
    (¬ ∃ b ∈ A, G.Next b a i) ↔ ∀ m ∈ G.run A a i, a i ≤ m := by
  constructor
  · intro h m hm
    by_contra hlt
    have hm_lt : m.val < (a i).val := lt_of_not_ge hlt
    let p : Fin (G.count i) := ⟨(a i).val - 1, by omega⟩
    have hmp : m ≤ p := by show m.val ≤ p.val; dsimp [p]; omega
    have hpa : p ≤ a i := by show p.val ≤ (a i).val; dsimp [p]; omega
    have hp_run : p ∈ G.run A a i :=
      G.mem_run_of_between hm (G.mem_run_self ha i) hmp hpa
    refine h ⟨Function.update a i p, G.update_mem_of_mem_run hp_run, ?_, ?_⟩
    · rw [Function.update_self]
      dsimp [p]
      omega
    · intro j hj
      exact Function.update_of_ne hj p a
  · rintro hmin ⟨b, hb, hval, hne⟩
    have hb_eq : Function.update a i (b i) = b :=
      Function.update_eq_iff.mpr ⟨rfl, fun j hj => (hne j hj).symm⟩
    have hb_run : b i ∈ G.run A a i := by
      rw [G.mem_run_iff]
      intro t ht₁ ht₂
      have hba : b i ≤ a i := by show (b i).val ≤ (a i).val; omega
      rw [min_eq_right hba] at ht₁
      rw [max_eq_left hba] at ht₂
      have ht_cases : t.val = (b i).val ∨ t.val = (a i).val := by
        have h₁ : (b i).val ≤ t.val := ht₁
        have h₂ : t.val ≤ (a i).val := ht₂
        omega
      rcases ht_cases with ht | ht
      · rw [Fin.ext ht, hb_eq]
        exact hb
      · rw [Fin.ext ht, Function.update_eq_self]
        exact ha
    have hab : (a i).val ≤ (b i).val := hmin (b i) hb_run
    omega

theorem not_exists_next_right_iff {A : Finset G.Index} {a : G.Index} (ha : a ∈ A) (i : Fin n) :
    (¬ ∃ b ∈ A, G.Next a b i) ↔ ∀ m ∈ G.run A a i, m ≤ a i := by
  constructor
  · intro h m hm
    by_contra hlt
    have ha_lt : (a i).val < m.val := lt_of_not_ge hlt
    let p : Fin (G.count i) := ⟨(a i).val + 1, by omega⟩
    have hap : a i ≤ p := by show (a i).val ≤ p.val; dsimp [p]; omega
    have hpm : p ≤ m := by show p.val ≤ m.val; dsimp [p]; omega
    have hp_run : p ∈ G.run A a i :=
      G.mem_run_of_between (G.mem_run_self ha i) hm hap hpm
    refine h ⟨Function.update a i p, G.update_mem_of_mem_run hp_run, ?_, ?_⟩
    · rw [Function.update_self]
    · intro j hj
      exact (Function.update_of_ne hj p a).symm
  · rintro hmax ⟨b, hb, hval, hne⟩
    have hb_eq : Function.update a i (b i) = b :=
      Function.update_eq_iff.mpr ⟨rfl, hne⟩
    have hb_run : b i ∈ G.run A a i := by
      rw [G.mem_run_iff]
      intro t ht₁ ht₂
      have hab : a i ≤ b i := by show (a i).val ≤ (b i).val; omega
      rw [min_eq_left hab] at ht₁
      rw [max_eq_right hab] at ht₂
      have ht_cases : t.val = (a i).val ∨ t.val = (b i).val := by
        have h₁ : (a i).val ≤ t.val := ht₁
        have h₂ : t.val ≤ (b i).val := ht₂
        omega
      rcases ht_cases with ht | ht
      · rw [Fin.ext ht, Function.update_eq_self]
        exact ha
      · rw [Fin.ext ht, hb_eq]
        exact hb
    have hba : (b i).val ≤ (a i).val := hmax (b i) hb_run
    omega

open Classical in
/-- Starting cell of the run of `A` through `c` in direction `i` (or `c` if empty). -/
noncomputable def runStartCell (A : Finset G.Index) (c : G.Index) (i : Fin n) : G.Index :=
  if h : (G.run A c i).Nonempty then Function.update c i ((G.run A c i).min' h) else c

open Classical in
/-- Ending cell of the run of `A` through `c` in direction `i` (or `c` if empty). -/
noncomputable def runEndCell (A : Finset G.Index) (c : G.Index) (i : Fin n) : G.Index :=
  if h : (G.run A c i).Nonempty then Function.update c i ((G.run A c i).max' h) else c

theorem runStartCell_mem_and_start {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    G.runStartCell A c i ∈ A ∧ ¬ ∃ b ∈ A, G.Next b (G.runStartCell A c i) i := by
  have hne : (G.run A c i).Nonempty := ⟨c i, G.mem_run_self hc i⟩
  let m₀ := (G.run A c i).min' hne
  have hm₀ : m₀ ∈ G.run A c i := Finset.min'_mem _ hne
  have hs : G.runStartCell A c i = Function.update c i m₀ := dite_eq_left hne
  have hs_mem : G.runStartCell A c i ∈ A := hs ▸ G.update_mem_of_mem_run hm₀
  refine ⟨hs_mem, (G.not_exists_next_left_iff hs_mem i).mpr ?_⟩
  intro m hm
  rw [hs, G.run_update hm₀] at hm
  rw [hs, Function.update_self]
  exact Finset.min'_le _ m hm

theorem runEndCell_mem_and_end {A : Finset G.Index} {c : G.Index} (hc : c ∈ A) (i : Fin n) :
    G.runEndCell A c i ∈ A ∧ ¬ ∃ b ∈ A, G.Next (G.runEndCell A c i) b i := by
  have hne : (G.run A c i).Nonempty := ⟨c i, G.mem_run_self hc i⟩
  let m₀ := (G.run A c i).max' hne
  have hm₀ : m₀ ∈ G.run A c i := Finset.max'_mem _ hne
  have he : G.runEndCell A c i = Function.update c i m₀ := dite_eq_left hne
  have he_mem : G.runEndCell A c i ∈ A := he ▸ G.update_mem_of_mem_run hm₀
  refine ⟨he_mem, (G.not_exists_next_right_iff he_mem i).mpr ?_⟩
  intro m hm
  rw [he, G.run_update hm₀] at hm
  rw [he, Function.update_self]
  exact Finset.le_max' _ m hm

open Classical in
theorem filter_runStartCell_eq_image {A : Finset G.Index} {a : G.Index} (ha : a ∈ A)
    (i : Fin n) (hstart : ¬ ∃ b ∈ A, G.Next b a i) :
    A.filter (fun c => G.runStartCell A c i = a) = (G.run A a i).image (Function.update a i) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hc, hca⟩
    have hne : (G.run A c i).Nonempty := ⟨c i, G.mem_run_self hc i⟩
    let m₀ := (G.run A c i).min' hne
    have hm₀ : m₀ ∈ G.run A c i := Finset.min'_mem _ hne
    have hs : Function.update c i m₀ = a := by
      rwa [runStartCell, dite_eq_left hne] at hca
    refine ⟨c i, ?_, ?_⟩
    · rw [← hs, G.run_update hm₀]
      exact G.mem_run_self hc i
    · rw [← hs, Function.update_idem, Function.update_eq_self]
  · rintro ⟨m, hm, rfl⟩
    have hc : Function.update a i m ∈ A := G.update_mem_of_mem_run hm
    refine ⟨hc, ?_⟩
    have hne : (G.run A (Function.update a i m) i).Nonempty :=
      ⟨Function.update a i m i, G.mem_run_self hc i⟩
    rw [runStartCell, dite_eq_left hne, Function.update_idem]
    have hmin_eq : (G.run A (Function.update a i m) i).min' hne = a i := by
      rw [Finset.min'_eq_iff, G.run_update hm]
      exact ⟨G.mem_run_self ha i, (G.not_exists_next_left_iff ha i).mp hstart⟩
    rw [hmin_eq, Function.update_eq_self]

open Classical in
theorem filter_runEndCell_eq_image {A : Finset G.Index} {a : G.Index} (ha : a ∈ A)
    (i : Fin n) (hend : ¬ ∃ b ∈ A, G.Next a b i) :
    A.filter (fun c => G.runEndCell A c i = a) = (G.run A a i).image (Function.update a i) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hc, hca⟩
    have hne : (G.run A c i).Nonempty := ⟨c i, G.mem_run_self hc i⟩
    let m₀ := (G.run A c i).max' hne
    have hm₀ : m₀ ∈ G.run A c i := Finset.max'_mem _ hne
    have he : Function.update c i m₀ = a := by
      rwa [runEndCell, dite_eq_left hne] at hca
    refine ⟨c i, ?_, ?_⟩
    · rw [← he, G.run_update hm₀]
      exact G.mem_run_self hc i
    · rw [← he, Function.update_idem, Function.update_eq_self]
  · rintro ⟨m, hm, rfl⟩
    have hc : Function.update a i m ∈ A := G.update_mem_of_mem_run hm
    refine ⟨hc, ?_⟩
    have hne : (G.run A (Function.update a i m) i).Nonempty :=
      ⟨Function.update a i m i, G.mem_run_self hc i⟩
    rw [runEndCell, dite_eq_left hne, Function.update_idem]
    have hmax_eq : (G.run A (Function.update a i m) i).max' hne = a i := by
      rw [Finset.max'_eq_iff, G.run_update hm]
      exact ⟨G.mem_run_self ha i, (G.not_exists_next_right_iff ha i).mp hend⟩
    rw [hmax_eq, Function.update_eq_self]

open Classical in
theorem sum_image_run_cellMass_div_runLength {A : Finset G.Index} {a : G.Index}
    (ha : a ∈ A) (i : Fin n) :
    ∑ c ∈ (G.run A a i).image (Function.update a i), G.cellMass c / G.runLength A c i =
      G.faceArea a i := by
  rw [Finset.sum_image (fun m₁ _ m₂ _ h => Function.update_injective a i h)]
  have hcongr : ∀ m ∈ G.run A a i,
      G.cellMass (Function.update a i m) / G.runLength A (Function.update a i m) i =
        G.stepWidth i m * (G.faceArea a i / G.runLength A a i) := by
    intro m hm
    rw [G.cellMass_eq_stepWidth_mul_faceArea, Function.update_self, G.faceArea_update,
      G.runLength_update hm, mul_div_assoc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
  change G.runLength A a i * (G.faceArea a i / G.runLength A a i) = G.faceArea a i
  exact mul_div_cancel₀ (G.faceArea a i) (G.runLength_pos ha i).ne'

open Classical in
/-- The faces at the run starts in direction `i` have total area `M_i`. -/
theorem sum_faceArea_runStart (A : Finset G.Index) (i : Fin n) :
    ∑ a ∈ A, G.faceArea a i * (if ∃ b ∈ A, G.Next b a i then 0 else 1) = G.runArea A i := by
  let S := A.filter (fun a => ¬ ∃ b ∈ A, G.Next b a i)
  have hmaps : ∀ c ∈ A, G.runStartCell A c i ∈ S := fun c hc =>
    Finset.mem_filter.mpr (G.runStartCell_mem_and_start hc i)
  symm
  rw [runArea, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ a ∈ S,
      (∑ c ∈ A with G.runStartCell A c i = a, G.cellMass c / G.runLength A c i) =
        G.faceArea a i := by
    intro a haS
    obtain ⟨ha, hstart⟩ := Finset.mem_filter.mp haS
    rw [G.filter_runStartCell_eq_image ha i hstart, G.sum_image_run_cellMass_div_runLength ha i]
  rw [Finset.sum_congr rfl hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

open Classical in
/-- The faces at the run ends in direction `i` have total area `M_i`. -/
theorem sum_faceArea_runEnd (A : Finset G.Index) (i : Fin n) :
    ∑ a ∈ A, G.faceArea a i * (if ∃ b ∈ A, G.Next a b i then 0 else 1) = G.runArea A i := by
  let E := A.filter (fun a => ¬ ∃ b ∈ A, G.Next a b i)
  have hmaps : ∀ c ∈ A, G.runEndCell A c i ∈ E := fun c hc =>
    Finset.mem_filter.mpr (G.runEndCell_mem_and_end hc i)
  symm
  rw [runArea, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ a ∈ E,
      (∑ c ∈ A with G.runEndCell A c i = a, G.cellMass c / G.runLength A c i) =
        G.faceArea a i := by
    intro a haE
    obtain ⟨ha, hend⟩ := Finset.mem_filter.mp haE
    rw [G.filter_runEndCell_eq_image ha i hend, G.sum_image_run_cellMass_div_runLength ha i]
  rw [Finset.sum_congr rfl hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

/-- Equation (15): half the total exposed area is `∑ M_i`. -/
theorem facePerimeter_eq_sum_runArea (A : Finset G.Index) :
    G.facePerimeter A = ∑ i, G.runArea A i := by
  classical
  unfold facePerimeter
  rw [Finset.sum_comm]
  have hsum : ∀ i : Fin n,
      (∑ a ∈ A, G.faceArea a i *
        ((if ∃ b ∈ A, G.Next a b i then 0 else 1) +
         (if ∃ b ∈ A, G.Next b a i then 0 else 1))) =
      G.runArea A i + G.runArea A i := by
    intro i
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · convert G.sum_faceArea_runEnd A i
    · convert G.sum_faceArea_runStart A i
  rw [Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_add_distrib]
  ring

end RectangularGrid

end CubeWulffV2
