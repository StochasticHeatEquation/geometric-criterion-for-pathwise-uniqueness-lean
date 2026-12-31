import CoarseExact.JointValue

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X : Paths.Process Ω}

theorem right_min_state {x : ℝ≥0 → State} (hx : IsRightContinuous x) (t : ℝ≥0) :
    IsRightContinuous (fun u => x (min u t)) := by
  intro q
  change Tendsto (fun u => x (min u t)) (𝓝[>] q) (𝓝 (x (min q t)))
  by_cases hq : q < t
  · rw [min_eq_left hq.le]
    have h : ∀ᶠ u in 𝓝[>] q, u < t :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hq)
    exact (hx q).tendsto.congr' (h.mono (fun u hu => by
      change x u = x (min u t)
      rw [min_eq_left hu.le]))
  · have hq' : t ≤ q := le_of_not_gt hq
    rw [min_eq_right hq']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change x t = x (min u t)
    rw [min_eq_right (hq'.trans (show q < u from hu).le)]

theorem capped_state_version (ha : Adapted F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (t : ℝ≥0) :
    ∃ Y : ℝ≥0 → Ω → State,
      @Measurable (ℝ≥0 × Ω) State ((inferInstance : MeasurableSpace ℝ≥0).prod (F t))
        inferInstance (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ v, Y v ω = X (min v t) ω := by
  classical
  let G := {ω | IsCadlag (fun u => X u ω)}
  have mg : MeasurableSet[F t] G := (Filtration.IsComplete.measurableSet_of_null
    (μ:=P) (show P Gᶜ = 0 from mem_ae_iff.mp hc) t).of_compl
  let Y (q : ℝ≥0) : Ω → State := G.indicator (fun ω => X (min q t) ω)
  have hm (q : ℝ≥0) : Measurable[F t] (Y q) :=
    ((ha (min q t)).mono (F.mono (min_le_right ..)) le_rfl).indicator mg
  have hright (ω : Ω) : IsRightContinuous (fun q => Y q ω) := by
    by_cases hw : ω ∈ G
    · simp only [Y,indicator_of_mem hw]
      exact right_min_state (show IsCadlag (fun u => X u ω) from hw).isRightContinuous t
    simp only [Y,indicator_of_notMem hw]
    exact continuous_const.isCadlag.isRightContinuous
  have hY : @Measurable (ℝ≥0 × Ω) State ((inferInstance : MeasurableSpace ℝ≥0).prod (F t))
        inferInstance (Function.uncurry Y) :=
    @joint_right_state Ω (F t) Y hm hright
  exact ⟨Y,hY,hc.mono fun ω hw v => indicator_of_mem (show ω ∈ G from hw) _⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.capped_state_version
