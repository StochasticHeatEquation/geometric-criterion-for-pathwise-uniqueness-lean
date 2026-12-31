import DotL11VTime
import DotL11PhysicalDct

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem onTime_meas {p : Shape} (hm : Measurable (Function.uncurry p)) (T t : ℝ≥0)
    (δ : ℝ) : Measurable (Mild.onTime t (reverseTest T δ p)) := by
  let b := (T:ℝ)+δ
  have me : Measurable (fun z : ℝ≥0 × ℝ => (b-z.1,z.2)) := by fun_prop
  have he : Mild.onTime t (reverseTest T δ p) = (Prod.fst ⁻¹' Ioc 0 t).indicator
      (fun z : ℝ≥0 × ℝ => p (b-z.1) z.2) := by
    ext z
    by_cases hz : z.1 ∈ Ioc 0 t <;> simp [Mild.onTime,hz,reverseTest,b]
  rw [he]
  exact (hm.comp me).indicator (measurable_fst measurableSet_Ioc)

theorem onTime_bound {p : Shape}
    (hb : ∀ v ∈ Icc δ ((T:ℝ)+δ), ∀ y, ‖p v y‖ ≤ C)
    (ht : t ≤ T) (z : ℝ≥0 × ℝ) : ‖Mild.onTime t (reverseTest T δ p) z‖ ≤ C := by
  by_cases hz : z.1 ∈ Ioc 0 t
  · rw [Mild.onTime,indicator_of_mem hz]
    exact hb _ (time_member (hz.2.trans ht)) _
  rw [Mild.onTime,indicator_of_notMem hz,norm_zero]
  exact (norm_nonneg _).trans (hb _ (time_member (t:=0) bot_le) 0)

theorem onTime_V (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (ht : t ≤ T) : Mild.Good (Mild.onTime t (reverseTest T δ (V K e R))) := by
  have hm : Measurable (Function.uncurry (V K e R)) := by
    change Measurable (fun z : ℝ × ℝ => V K e R z.1 z.2)
    unfold V square
    fun_prop
  exact ⟨onTime_meas hm T t δ, K*δ^(-e),onTime_bound
    (fun _ hv => V_envelope hk he hd hv.1 R) ht⟩

omit [IsProbabilityMeasure P] in
theorem operator_limit (h : Profiles K e R δ T f q C)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (op : Mild.Operator P X T G)
    (ht : t ≤ T) :
    TendstoInMeasure P (fun j => G (Mild.onTime t (reverseTest T δ (f j)))) atTop
      (G (Mild.onTime t (reverseTest T δ (V K e R)))) := by
  refine op.limit (fun j => onTime_meas (h.meas j) T t δ)
    (fun j => onTime_bound (h.bound j) ht) (onTime_V hk he hd ht) ?_
  intro z
  by_cases hz : z.1 ∈ Ioc 0 t
  · simp only [Mild.onTime,indicator_of_mem hz]
    exact h.limit _ (time_member (hz.2.trans ht)) _
  simp only [Mild.onTime,indicator_of_notMem hz]
  exact tendsto_const_nhds

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
