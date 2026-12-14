module

public import CubeWulffV2.RunBasics

@[expose] public section

/-! Lemma 1 on a rectangular grid: the relations (23) among `H`, `S`, `T` and the deficit. -/

namespace CubeWulffV2

namespace RectangularGrid

variable {n : ℕ} (G : RectangularGrid n)

private theorem marginal_nonneg (A : Finset G.Index) (B : Finset (Fin n)) (c : G.Index) :
    0 ≤ G.marginal A B c := by
  unfold marginal
  exact Finset.sum_nonneg fun c' _ => Finset.prod_nonneg fun k _ => (G.width_pos c' k).le

private theorem marginal_congr (A : Finset G.Index) (B : Finset (Fin n)) {c₁ c₂ : G.Index}
    (h : ∀ k ∈ B, c₁ k = c₂ k) : G.marginal A B c₁ = G.marginal A B c₂ := by
  unfold marginal
  congr 1
  exact Finset.filter_congr fun c' _ =>
    ⟨fun h' k hk => (h' k hk).trans (h k hk), fun h' k hk => (h' k hk).trans (h k hk).symm⟩

private theorem marginal_update_of_notMem (A : Finset G.Index) {B : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ B) (c : G.Index) (m : Fin (G.count j)) :
    G.marginal A B (Function.update c j m) = G.marginal A B c := by
  refine G.marginal_congr A B fun k hk => ?_
  have hkj : k ≠ j := by rintro rfl; exact hj hk
  exact Function.update_of_ne hkj m c

private theorem sum_stepWidth_mul_marginal_insert (A : Finset G.Index) {B : Finset (Fin n)}
    {j : Fin n} (hj : j ∉ B) (c : G.Index) :
    ∑ t : Fin (G.count j), G.stepWidth j t * G.marginal A (insert j B) (Function.update c j t) =
      G.marginal A B c := by
  classical
  have hcompl : (insert j B)ᶜ = Bᶜ.erase j := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
  have hstep (t : Fin (G.count j)) :
      G.stepWidth j t * G.marginal A (insert j B) (Function.update c j t) =
        ∑ c' ∈ (A.filter fun c' => ∀ k ∈ B, c' k = c k).filter (fun c' => c' j = t),
          ∏ k ∈ Bᶜ, G.width c' k := by
    unfold marginal
    rw [Finset.mul_sum]
    have hfilt : A.filter (fun c' => ∀ k ∈ insert j B, c' k = Function.update c j t k) =
        (A.filter fun c' => ∀ k ∈ B, c' k = c k).filter (fun c' => c' j = t) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun c' _ => ?_
      rw [Finset.forall_mem_insert, Function.update_self, and_comm]
      refine and_congr_left fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
      · have hkj : k ≠ j := by rintro rfl; exact hj hk
        exact (h k hk).trans (Function.update_of_ne hkj t c)
      · have hkj : k ≠ j := by rintro rfl; exact hj hk
        exact (h k hk).trans (Function.update_of_ne hkj t c).symm
    rw [hfilt]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have hcj : c' j = t := (Finset.mem_filter.mp hc').2
    rw [← hcj, ← G.width_eq_stepWidth c' j, hcompl,
      Finset.mul_prod_erase Bᶜ (G.width c') (Finset.mem_compl.mpr hj)]
  simp_rw [hstep]
  rw [Finset.sum_fiberwise]
  unfold marginal
  congr 1

private theorem sum_cellMass_mul_log_le_zero {A : Finset G.Index}
    (hA : ∑ c ∈ A, G.cellMass c = 1) {r : G.Index → ℝ}
    (hr_pos : ∀ c ∈ A, 0 < r c) (hr_sum : ∑ c ∈ A, G.cellMass c * r c ≤ 1) :
    ∑ c ∈ A, G.cellMass c * Real.log (r c) ≤ 0 := by
  calc
    ∑ c ∈ A, G.cellMass c * Real.log (r c)
      ≤ ∑ c ∈ A, G.cellMass c * (r c - 1) := by
        refine Finset.sum_le_sum fun c hc => ?_
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hr_pos c hc))
          (G.cellMass_nonneg c)
    _ = (∑ c ∈ A, G.cellMass c * r c) - ∑ c ∈ A, G.cellMass c := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    _ ≤ 0 := by linarith

private theorem entropyH_le_entropyS {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    G.entropyH A ≤ G.entropyS A := by
  unfold entropyH entropyS
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hM : 0 < G.runArea A i := G.runArea_pos hA i
  have hle : ∑ c ∈ A, G.cellMass c * Real.log (1 / (G.runLength A c i * G.runArea A i)) ≤ 0 := by
    refine G.sum_cellMass_mul_log_le_zero hA ?_ ?_
    · intro c hc
      exact div_pos one_pos (mul_pos (G.runLength_pos hc i) hM)
    · have hsum : ∑ c ∈ A, G.cellMass c * (1 / (G.runLength A c i * G.runArea A i)) = 1 := by
        calc
          ∑ c ∈ A, G.cellMass c * (1 / (G.runLength A c i * G.runArea A i))
            = ∑ c ∈ A, (G.cellMass c / G.runLength A c i) / G.runArea A i := by
              refine Finset.sum_congr rfl fun c _ => ?_
              ring
          _ = (∑ c ∈ A, G.cellMass c / G.runLength A c i) / G.runArea A i :=
              (Finset.sum_div A _ _).symm
          _ = 1 := div_self hM.ne'
      exact hsum.le
  have heq : ∑ c ∈ A, G.cellMass c * Real.log (1 / (G.runLength A c i * G.runArea A i)) =
      -(∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c i)) - Real.log (G.runArea A i) := by
    calc
      ∑ c ∈ A, G.cellMass c * Real.log (1 / (G.runLength A c i * G.runArea A i))
        = ∑ c ∈ A, (-G.cellMass c * Real.log (G.runLength A c i) -
            G.cellMass c * Real.log (G.runArea A i)) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hL : G.runLength A c i ≠ 0 := (G.runLength_pos hc i).ne'
          rw [one_div, Real.log_inv, Real.log_mul hL hM.ne']
          ring
      _ = -(∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c i)) -
            (∑ c ∈ A, G.cellMass c) * Real.log (G.runArea A i) := by
          simp_rw [Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      _ = -(∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c i)) - Real.log (G.runArea A i) := by
          rw [hA, one_mul]
  linarith

private theorem entropyS_le_gridDeficit {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    G.entropyS A ≤ G.gridDeficit A := by
  unfold entropyS gridDeficit
  calc
    ∑ i : Fin n, Real.log (G.runArea A i)
      ≤ ∑ i : Fin n, (G.runArea A i - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Real.log_le_sub_one_of_pos (G.runArea_pos hA i)
    _ = ∑ i : Fin n, G.runArea A i - n := by
        simp [Finset.sum_sub_distrib]

private theorem entropyT_nonneg {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    0 ≤ G.entropyT A := by
  have ⟨c₀, _⟩ : A.Nonempty := Finset.nonempty_of_ne_empty (by rintro rfl; simp at hA)
  let q : (i : Fin n) → Fin (G.count i) → ℝ :=
    fun i m => G.marginal A {i} (Function.update c₀ i m)
  have hq_eq (c : G.Index) (i : Fin n) : G.marginal A {i} c = q i (c i) := by
    refine G.marginal_congr A {i} fun k hk => ?_
    rw [Finset.mem_singleton.mp hk, Function.update_self]
  have hq_sum (i : Fin n) : ∑ m : Fin (G.count i), G.stepWidth i m * q i m = 1 := by
    have h1 := G.sum_stepWidth_mul_marginal_insert A (Finset.notMem_empty i) c₀
    rw [Finset.insert_empty] at h1
    rw [h1, G.marginal_empty, hA]
  have hle : ∑ c ∈ A, G.cellMass c * Real.log (∏ i : Fin n, G.marginal A {i} c) ≤ 0 := by
    refine G.sum_cellMass_mul_log_le_zero hA ?_ ?_
    · intro c hc
      exact Finset.prod_pos fun i _ => G.marginal_pos hc {i}
    · calc
        ∑ c ∈ A, G.cellMass c * ∏ i : Fin n, G.marginal A {i} c
          ≤ ∑ c : G.Index, G.cellMass c * ∏ i : Fin n, G.marginal A {i} c := by
            refine Finset.sum_le_univ_sum_of_nonneg fun c => ?_
            exact mul_nonneg (G.cellMass_nonneg c)
              (Finset.prod_nonneg fun i _ => G.marginal_nonneg A {i} c)
        _ = ∑ c : G.Index, ∏ i : Fin n, (G.stepWidth i (c i) * q i (c i)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            unfold cellMass
            simp_rw [G.width_eq_stepWidth, hq_eq, Finset.prod_mul_distrib]
        _ = ∏ i : Fin n, ∑ m : Fin (G.count i), G.stepWidth i m * q i m :=
            (Fintype.prod_sum fun i m => G.stepWidth i m * q i m).symm
        _ = 1 := by simp_rw [hq_sum, Finset.prod_const_one]
  have heq : ∑ c ∈ A, G.cellMass c * Real.log (∏ i : Fin n, G.marginal A {i} c) =
      -G.entropyT A := by
    unfold entropyT
    rw [neg_neg]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Real.log_prod fun i _ => (G.marginal_pos hc {i}).ne']
  linarith

private noncomputable def dirEntropyH (A : Finset G.Index) (i : Fin n) : ℝ :=
  -∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c i)

private noncomputable def marginalLogSum (A : Finset G.Index) (B : Finset (Fin n)) : ℝ :=
  ∑ c ∈ A, G.cellMass c * Real.log (G.marginal A B c)

private theorem marginalLogSum_empty {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1) :
    G.marginalLogSum A ∅ = 0 := by
  unfold marginalLogSum
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [G.marginal_empty, hA, Real.log_one, mul_zero]

private theorem marginalLogSum_univ (A : Finset G.Index) :
    G.marginalLogSum A Finset.univ = 0 := by
  unfold marginalLogSum
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [G.marginal_univ hc, Real.log_one, mul_zero]

private theorem marginal_log_step {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1)
    {B : Finset (Fin n)} {j : Fin n} (hj : j ∉ B) :
    -G.dirEntropyH A j ≤ G.marginalLogSum A B - G.marginalLogSum A (insert j B) := by
  let r : G.Index → ℝ := fun c =>
    G.marginal A (insert j B) c * G.runLength A c j / G.marginal A B c
  have hr_sum : ∑ c ∈ A, G.cellMass c * r c ≤ 1 := by
    let S : Finset (Σ _ : G.Index, Fin (G.count j)) := A.sigma fun c => G.run A c j
    let φ : (Σ _ : G.Index, Fin (G.count j)) → (Σ _ : G.Index, Fin (G.count j)) :=
      fun p => ⟨Function.update p.1 j p.2, p.1 j⟩
    have hφ_mem : ∀ p ∈ S, φ p ∈ S := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hc, hm⟩
      refine Finset.mem_sigma.mpr ⟨G.update_mem_of_mem_run hm, ?_⟩
      rw [G.run_update hm]
      exact G.mem_run_self hc j
    have hφ_inv : ∀ p ∈ S, φ (φ p) = p := by
      rintro ⟨c, m⟩ _
      simp only [φ, Function.update_idem, Function.update_eq_self, Function.update_self]
    calc
      ∑ c ∈ A, G.cellMass c * r c
        = ∑ c ∈ A, ∑ m ∈ G.run A c j,
            G.cellMass c * G.stepWidth j m * G.marginal A (insert j B) c / G.marginal A B c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [r]
          rw [runLength, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = ∑ p ∈ S,
            G.cellMass p.1 * G.stepWidth j p.2 *
              G.marginal A (insert j B) p.1 / G.marginal A B p.1 :=
          Finset.sum_sigma' A (fun c => G.run A c j) _
      _ = ∑ q ∈ S,
            G.cellMass q.1 * G.stepWidth j q.2 *
              G.marginal A (insert j B) (Function.update q.1 j q.2) / G.marginal A B q.1 := by
          refine Finset.sum_nbij' φ φ hφ_mem hφ_mem hφ_inv hφ_inv ?_
          rintro ⟨c, m⟩ _
          dsimp only [φ]
          have hmass : G.cellMass c * G.stepWidth j m =
              G.cellMass (Function.update c j m) * G.stepWidth j (c j) := by
            rw [G.cellMass_eq_stepWidth_mul_faceArea c j,
              G.cellMass_eq_stepWidth_mul_faceArea (Function.update c j m) j,
              Function.update_self, G.faceArea_update]
            ring
          have hupd : Function.update (Function.update c j m) j (c j) = c := by
            rw [Function.update_idem, Function.update_eq_self]
          rw [hmass, hupd, G.marginal_update_of_notMem A hj c m]
      _ = ∑ c' ∈ A, ∑ t ∈ G.run A c' j,
            G.cellMass c' * G.stepWidth j t *
              G.marginal A (insert j B) (Function.update c' j t) / G.marginal A B c' :=
          (Finset.sum_sigma' A (fun c' => G.run A c' j)
            (fun c' t => G.cellMass c' * G.stepWidth j t *
              G.marginal A (insert j B) (Function.update c' j t) / G.marginal A B c')).symm
      _ = ∑ c' ∈ A, (G.cellMass c' / G.marginal A B c') *
            ∑ t ∈ G.run A c' j,
              G.stepWidth j t * G.marginal A (insert j B) (Function.update c' j t) := by
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ ≤ ∑ c' ∈ A, (G.cellMass c' / G.marginal A B c') *
            ∑ t : Fin (G.count j),
              G.stepWidth j t * G.marginal A (insert j B) (Function.update c' j t) := by
          refine Finset.sum_le_sum fun c' hc' => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (G.cellMass_nonneg c') (G.marginal_pos hc' B).le)
          exact Finset.sum_le_univ_sum_of_nonneg fun t =>
            mul_nonneg (G.stepWidth_pos j t).le
              (G.marginal_nonneg A (insert j B) (Function.update c' j t))
      _ = ∑ c' ∈ A, G.cellMass c' := by
          refine Finset.sum_congr rfl fun c' hc' => ?_
          rw [G.sum_stepWidth_mul_marginal_insert A hj c',
            div_mul_cancel₀ _ (G.marginal_pos hc' B).ne']
      _ = 1 := hA
  have hle : ∑ c ∈ A, G.cellMass c * Real.log (r c) ≤ 0 := by
    refine G.sum_cellMass_mul_log_le_zero hA ?_ hr_sum
    intro c hc
    exact div_pos (mul_pos (G.marginal_pos hc (insert j B)) (G.runLength_pos hc j))
      (G.marginal_pos hc B)
  have heq : ∑ c ∈ A, G.cellMass c * Real.log (r c) =
      G.marginalLogSum A (insert j B) - G.dirEntropyH A j - G.marginalLogSum A B := by
    unfold marginalLogSum dirEntropyH
    calc
      ∑ c ∈ A, G.cellMass c * Real.log (r c)
        = ∑ c ∈ A, (G.cellMass c * Real.log (G.marginal A (insert j B) c) +
            G.cellMass c * Real.log (G.runLength A c j) -
            G.cellMass c * Real.log (G.marginal A B c)) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hp1 : G.marginal A (insert j B) c ≠ 0 := (G.marginal_pos hc (insert j B)).ne'
          have hL : G.runLength A c j ≠ 0 := (G.runLength_pos hc j).ne'
          have hp2 : G.marginal A B c ≠ 0 := (G.marginal_pos hc B).ne'
          dsimp only [r]
          rw [Real.log_div (mul_ne_zero hp1 hL) hp2, Real.log_mul hp1 hL]
          ring
      _ = (∑ c ∈ A, G.cellMass c * Real.log (G.marginal A (insert j B) c)) -
            (-(∑ c ∈ A, G.cellMass c * Real.log (G.runLength A c j))) -
            (∑ c ∈ A, G.cellMass c * Real.log (G.marginal A B c)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_neg_eq_add]
  linarith

private theorem marginal_log_telescope {A : Finset G.Index} (hA : ∑ c ∈ A, G.cellMass c = 1)
    (B J : Finset (Fin n)) (hdisj : Disjoint B J) :
    -(∑ j ∈ J, G.dirEntropyH A j) ≤ G.marginalLogSum A B - G.marginalLogSum A (B ∪ J) := by
  induction J using Finset.induction_on with
  | empty =>
    simp
  | insert j J hjJ ih =>
    rcases Finset.disjoint_insert_right.mp hdisj with ⟨hjB, hdisj'⟩
    have hjBU : j ∉ B ∪ J := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hjB, hjJ⟩
    have hstep := G.marginal_log_step hA hjBU
    have hih := ih hdisj'
    rw [Finset.sum_insert hjJ, Finset.union_insert]
    linarith

/-- Lemma 1, equation (23): `0 ≤ H ≤ S ≤ D` and `0 ≤ T ≤ (n - 1) H`. -/
theorem entropy_budget (A : Finset G.Index) (hA : ∑ c ∈ A, G.cellMass c = 1) :
    0 ≤ G.entropyH A ∧ G.entropyH A ≤ G.entropyS A ∧ G.entropyS A ≤ G.gridDeficit A ∧
      0 ≤ G.entropyT A ∧ G.entropyT A ≤ ((n : ℝ) - 1) * G.entropyH A := by
  have hH_sum : G.entropyH A = ∑ i : Fin n, G.dirEntropyH A i := by
    unfold entropyH dirEntropyH
    rw [Finset.sum_neg_distrib]
  have hT_sum : G.entropyT A = ∑ i : Fin n, -G.marginalLogSum A {i} := by
    unfold entropyT marginalLogSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  have h_lower (i : Fin n) : -G.dirEntropyH A i ≤ -G.marginalLogSum A {i} := by
    have h := G.marginal_log_step hA (Finset.notMem_empty i)
    rw [G.marginalLogSum_empty hA, zero_sub, Finset.insert_empty] at h
    exact h
  have h_upper (i : Fin n) :
      -G.marginalLogSum A {i} ≤ G.entropyH A - G.dirEntropyH A i := by
    have hdisj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ)
    have htel := G.marginal_log_telescope hA {i} (Finset.univ.erase i) hdisj
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ i),
      G.marginalLogSum_univ A, sub_zero] at htel
    have herase : G.dirEntropyH A i + ∑ j ∈ Finset.univ.erase i, G.dirEntropyH A j =
        G.entropyH A := by
      rw [Finset.add_sum_erase Finset.univ (G.dirEntropyH A) (Finset.mem_univ i), hH_sum]
    linarith
  have hH_nonneg : 0 ≤ G.entropyH A := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [entropyH]
    · let i : Fin n := ⟨0, hn⟩
      linarith [h_lower i, h_upper i]
  have hT_le : G.entropyT A ≤ ((n : ℝ) - 1) * G.entropyH A := by
    rw [hT_sum]
    calc
      ∑ i : Fin n, -G.marginalLogSum A {i}
        ≤ ∑ i : Fin n, (G.entropyH A - G.dirEntropyH A i) :=
          Finset.sum_le_sum fun i _ => h_upper i
      _ = (n : ℝ) * G.entropyH A - G.entropyH A := by
          rw [Finset.sum_sub_distrib, ← hH_sum]
          simp
      _ = ((n : ℝ) - 1) * G.entropyH A := by ring
  exact ⟨hH_nonneg, G.entropyH_le_entropyS hA, G.entropyS_le_gridDeficit hA,
    G.entropyT_nonneg hA, hT_le⟩

end RectangularGrid

end CubeWulffV2
