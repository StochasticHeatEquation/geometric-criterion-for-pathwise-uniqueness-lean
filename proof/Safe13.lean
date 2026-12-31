import Null13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
open Unified.Stable Unified.Local16
variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    {b : Unified.Stable.Index} {N : Unified.Stable.MarkedPRM b μ F}

theorem zero_atoms (S : Unified.Stable.LocalSolution N γ ν X u) :
    ∀ᵐ o ∂μ, ∀ p : Mark, N.N o {p} ≠ 0 → 0 < p.1 →
      prior X o p.1 = 0 → u p.1 o p.2.1 = 0 := by
  obtain ⟨H,hm,he⟩ := pred_prior S.paths
  have ev := count_null N (err_pred S.paths.predictable hm)
    (err_zero S.paths hm he)
  filter_upwards [ev,he] with o ho heo
  intro p hp ht hz
  by_contra hn
  exact ho p hp ⟨by rw [heo _ ht,hz,neg_zero,Real.exp_zero],hn⟩

theorem stable_no_revive (S : Unified.Stable.LocalSolution N γ ν X u) :
    ∀ᵐ o ∂μ, ∀ t : ℝ, 0 < t → LeftMeasure X o t = 0 →
      (X t.toNNReal o : Measure ℝ) = 0 := by
  have hpos : 0 < b.val := zero_lt_one.trans b.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) S.admissible.1
  filter_upwards [zero_atoms S,mass_jumps (Unified.Couple.jump_power.mp S).2.2] with o ho hj
  intro t ht hz
  have et := Real.toNNReal_pos.mpr ht
  have e : prior X o t.toNNReal = 0 := (null_measure_iff _).mpr hz
  have jump : massJump X o t.toNNReal = 0 := by
    by_cases h : ∀ p : Mark, p.1 = t.toNNReal → N.N o {p} = 0
    · exact hj.2 t.toNNReal et h
    push Not at h
    obtain ⟨p,hp,hN⟩ := h
    have ht' := hp.symm ▸ et
    rw [← hp] at e ⊢
    rw [hj.1 p hN ht',Unified.Couple.powerCoeff,ho p hN ht' e]
    simp [Real.zero_rpow hg.ne']
  exact (null_measure_iff _).mp ((sub_eq_zero.mp jump).trans e)
