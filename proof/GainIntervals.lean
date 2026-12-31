import GainCenter

/-! Orthogonality on a reversed sequence of deterministic time intervals.
The sums in IntervalL2 concern the actual log increments on Q, so the
zero-valued extension of the logarithm is removed at each endpoint. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified Unified.Couple
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}

def node (J i : ℕ) := (start J i).toNNReal

theorem node_le (J i : ℕ) : node J i ≤ 2 := by
  have h := scale_anti (Nat.zero_le i)
  rw [scale_eq 0] at h
  norm_num at h
  unfold node
  rw [Real.toNNReal_le_iff_le_coe]
  norm_num
  unfold start
  linarith [scale_pos J]

theorem node_anti (J : ℕ) : Antitone (node J) := by
  intro i j h
  apply Real.toNNReal_mono
  unfold start
  linarith [scale_anti h]

def stepLog (J : ℕ) (K : ℝ) (X Y : Paths.Process Ω) (d : ℝ) (i : ℕ) :=
  inc K X Y d (node J i) (node J (i-1))

def expected (P : Measure Ω) (F : Filtration ℝ≥0 m) (J : ℕ) (K : ℝ)
    (X Y : Paths.Process Ω) (d : ℝ) (ω : Ω) (i : ℕ) :=
  (massLaw P X Y d)[stepLog J K X Y d i | F (node J i)] ω

def fluct (P : Measure Ω) (F : Filtration ℝ≥0 m) (J : ℕ) (K : ℝ)
    (X Y : Paths.Process Ω) (d : ℝ) (i : ℕ) :=
  center (massLaw P X Y d) (F (node J i)) (stepLog J K X Y d i)

theorem orthogonal_interval {Q : Measure Ω} {z : ℕ → Ω → ℝ} {C : ℝ}
    (hz : ∀ i, MemLp (z i) 2 Q) (hu : ∀ i, (∫ ω, z i ω ^ 2 ∂Q) ≤ C)
    (ho : ∀ i j, j < i → (∫ ω, z i ω * z j ω ∂Q) = 0) (J : ℕ) :
    IntervalL2 Q z J C := by
  have h (S : Finset ℕ) :
      MemLp (fun ω => ∑ i ∈ S, z i ω) 2 Q ∧
      (∫ ω, (∑ i ∈ S, z i ω)^2 ∂Q) ≤ C * S.card := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert i S hlt ih =>
      have hi : i ∉ S := fun hi => lt_irrefl _ (hlt i hi)
      let w := fun ω => ∑ j ∈ S, z j ω
      have hm : MemLp w 2 Q := ih.1
      have hq (j) (_ : j ∈ S) : Integrable (fun ω => z i ω * z j ω) Q :=
        (hz i).integrable_mul (hz j)
      have he : (∫ ω, z i ω * w ω ∂Q) = 0 := by
        simp only [w,Finset.mul_sum]
        rw [integral_finsetSum _ hq]
        exact sum_eq_zero fun j hj => ho _ _ (hlt j hj)
      simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      refine ⟨(hz i).add hm,?_⟩
      have hx : Integrable (fun ω => 2 * (z i ω * w ω)) Q :=
        ((hz i).integrable_mul hm).const_mul _
      have hl : Integrable (fun ω => z i ω ^ 2 + 2 * (z i ω * w ω)) Q :=
        (hz i).integrable_sq.add hx
      have eq (ω) : (z i ω + w ω)^2 = z i ω ^ 2 + 2 * (z i ω * w ω) + w ω ^ 2 := by ring
      change (∫ ω, (z i ω + w ω)^2 ∂Q) ≤ _
      simp_rw [eq]
      rw [integral_add hl hm.integrable_sq,integral_add (hz i).integrable_sq hx,
        integral_const_mul,he,mul_zero,add_zero]
      have hw : (∫ ω, w ω^2 ∂Q) ≤ C * S.card := ih.2
      linarith [hu i]
  intro a b hab _
  refine ⟨(h (Ioc a b)).1.integrable_sq,?_⟩
  simpa only [Nat.card_Ioc,Nat.cast_sub hab.le] using (h (Ioc a b)).2

theorem Likelihood.expected_nn (h : Likelihood P F X Y d) (hk : 1 ≤ K) (J : ℕ) :
    ∀ᵐ ω ∂massLaw P X Y d, ∀ i, 0 ≤ expected P F J K X Y d ω i :=
  ae_all_iff.mpr fun i => h.inc_center_nonneg (node_anti J (Nat.sub_le i 1)) (node_le J _) hk

theorem Likelihood.fluctuation (h : Likelihood P F X Y d) (hk : 1 ≤ K) (J : ℕ) :
    IntervalL2 (massLaw P X Y d) (fluct P F J K X Y d) J (K^2 + 4) := by
  have := h.prob
  have hi (i) := h.inc_second (node_anti J (Nat.sub_le i 1)) (node_le J _) hk
  have hz (i) := center_mem (F (node J i)) (hi i).1
  refine orthogonal_interval hz (fun i => (center_le (F.le _) (hi i).1).trans (hi i).2) ?_ J
  intro i j hji
  refine center_orthogonal (F.le (node J j)) (hi j).1 (hz i) ?_
  exact (((h.inc_meas (node_anti J (Nat.sub_le i 1)) K).stronglyMeasurable.mono
      (F.mono (node_anti J (show j ≤ i-1 by omega)))).sub
    (stronglyMeasurable_condExp.mono (F.mono (node_anti J hji.le))))

theorem Likelihood.stepLog_eq (h : Likelihood P F X Y d) (K : ℝ) (J i : ℕ) :
    ∀ᵐ ω ∂massLaw P X Y d, stepLog J K X Y d i ω = gain J K (size X Y ω) i := by
  filter_upwards [h.nonzero (node_le J i)] with ω hw
  unfold stepLog inc clippedLog
  rw [ite_eq_right hw]
  rw [ratioTwo,ratioTwo,min_eq_left (node_le J (i-1)),min_eq_left (node_le J i),
    Local16.ratio,Local16.ratio,div_div_div_cancel_right₀ h.pos.ne']
  rfl

theorem Likelihood.intervals (h : Likelihood P F X Y d) (hk : 1 ≤ K) (J : ℕ) :
    IntervalL2 (massLaw P X Y d)
      (fun i ω => gain J K (size X Y ω) i - expected P F J K X Y d ω i) J (K^2 + 4) := by
  intro a b hab hb
  obtain ⟨hi,hu⟩ := h.fluctuation hk J a b hab hb
  have he : (fun ω => (∑ i ∈ Ioc a b, fluct P F J K X Y d i ω)^2) =ᵐ[massLaw P X Y d]
      (fun ω => (∑ i ∈ Ioc a b, (gain J K (size X Y ω) i - expected P F J K X Y d ω i))^2) := by
    filter_upwards [ae_all_iff.mpr (h.stepLog_eq K J)] with ω hw
    congr 1
    exact sum_congr rfl fun i _ => by simp only [fluct,center,Pi.sub_apply,expected,hw]
  exact ⟨hi.congr he,(integral_congr_ae he.symm).le.trans hu⟩

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.expected_nn
#print axioms SHEUnified.DC30.Likelihood.expected_nn
#check SHEUnified.DC30.Likelihood.intervals
#print axioms SHEUnified.DC30.Likelihood.intervals
