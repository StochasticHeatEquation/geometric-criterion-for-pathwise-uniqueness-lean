import K3WhiteReverse
open ProbabilityTheory
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable



open Unified White Zoom Theory05.Walsh Theory05.Levy Unified.Local19
theorem white_tail {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
      (W : WhiteNoise P F) (r δ : ℝ≥0) (_ : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2))
      {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f)) (_ : ∀ x, 0 ≤ f x)
      {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (_ : Gaussian.Solution W γ μ X u) (E : Set Ω),
      MeasurableSet[F r] E → (∀ᵐ w ∂P.restrict E, heatMoment (X r w) 128 ≤ M) →
      let Q := law P (commonW W sf r δ)
      (∫⁻ w in E, ENNReal.ofReal (zoomY δ k (X (r+δ) w)) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E ∧
      Q ({w | R < zoomY δ k (X (r+δ) w)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by
  obtain ⟨R,rp,H⟩ := backward_tail hk hm ht
  refine ⟨R,rp,?_⟩
  intro Ω m P _ F _ _ W r δ hd f sf nf γ μ X u sol E me start Q
  obtain ⟨_,_,_,pr,hq,hp,comp,Z,hv⟩ := Classical.choose_spec (White.restart W f.continuous sf r δ)
  letI : IsProbabilityMeasure Q := pr
  letI : (White.later F r).IsComplete Q := comp
  let T := (128-127*(δ:ℝ)).toNNReal
  have et : (T:ℝ) = 128-127*(δ:ℝ) := Real.coe_toNNReal _ (by linarith [hd.2])
  have lt : δ < T := NNReal.coe_lt_coe.mp (by rw [et]; linarith [hd.2])
  obtain ⟨J,σ,z,rc,ls,mj,dom⟩ := reversed_white sol r T δ lt sf nf Z hq hv
  have me₀ : MeasurableSet[(White.later F r) 0] E := by
    rwa [White.later,Unified.Shift.const,add_zero]
  have mx (s) : Measurable (X s) := (sol.paths.adapted s).mono (F.le _) le_rfl
  refine H Ω Q (White.later F r) E δ hd (fun s => X (r+s)) J σ me₀ (mx _) (mx _) ?_ z rc ls mj ?_
  · rw [add_zero]
    exact (Measure.AbsolutelyContinuous.restrict hq E).ae_le start
  intro s hs
  have hh := dom s hs
  rw [et] at hh
  rw [add_zero]
  exact hh
#print axioms white_tail
end SHEUnified.K3.Physical