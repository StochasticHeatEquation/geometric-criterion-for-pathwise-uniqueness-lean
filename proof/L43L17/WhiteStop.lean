import L43L17.Stopped
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open FarPair
variable [F.IsComplete P] [F.IsRightContinuous]

theorem white (e : Label P F q H a K C c h) (W : WhiteNoise P F)
    (same : ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g)
      (hL : LocallySquareIntegrable P g),
      (∀ t z y, t ∉ Ioc e.t v → g t z y = 0) ∧
      (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
        z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z +
        (localIntegral W hg hL r z - localIntegral W hg hL e.t z)) :
    OnWalsh e W := by
  intro v hv
  obtain ⟨g,hg,hL,hg₀,sup,eq⟩ := same v hv
  refine ⟨g,hg,hg₀,(hL v).mono (fun _ he => lt_top_iff_ne_top.mpr he),sup,fun n _ => ?_⟩
  let u := FarPair.τ g v n
  refine ⟨stoppedProcess (localIntegral W hg hL) u,
    ae_of_all _ (continuous_stopped_path u (localIntegral_spec W hg hL).1.1),
    stopped_localIntegral_ae W hg hL (hitTime hg v n) (hit_mem hg v n),?_⟩
  filter_upwards [eq] with z hz r hr hle
  have h₁ : (r : WithTop ℝ≥0) ≤ u z := WithTop.coe_le_coe.mpr hle
  have h₂ : (e.t : WithTop ℝ≥0) ≤ u z := WithTop.coe_le_coe.mpr (hr.1.trans hle)
  rw [stoppedProcess_eq_of_le h₁,stoppedProcess_eq_of_le h₂]
  exact hz r hr

end DS5.RealRows.Same43
