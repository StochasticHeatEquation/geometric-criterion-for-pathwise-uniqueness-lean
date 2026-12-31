import Unified.DotTakeover.GroupClockFixed

/- Explicit conversions to the open slab and the literal Hilbert equation. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv InnerProductSpace
noncomputable section
namespace Unified.Local20.SignedCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {σ : Ω → SignedMeasure ℝ} {b X H : Ω → Field} {a B N : ℝ}
    {M : ℝ≥0 → Ω → Conv.Space} {J L : ℝ≥0 → Ω → Hilbert}

theorem slab_open : slab = (volume.restrict (Ioo (0:ℝ) 1)).prod volume := by
  unfold slab slabTime
  rw [restrict_Ioo_eq_restrict_Icc]

omit m in
theorem driver_ae (H : Ω → Field) (s : ℝ≥0) (w : Ω) (z : ℝ) :
    driver H s w z =ᵐ[slab] fun p => weight p *
      (H w (s,z) * (if (s:ℝ) < p.1 then heatKernel (p.1-s) (p.2-z) else 0)) := by
  rw [← restrict_driver]
  filter_upwards [restrictHeat_ae (rawDriver H s w z),physical_ae (rawDriver H s w z),
    slabDriver_ae H s w z] with p hp hq hu
  exact hp.trans (congrArg (weight p * ·) (hq.symm.trans hu))

theorem Result.equation (h : Result P σ J L X) :
    ∀ᵐ w ∂P, ∃ hv : MemLp (X w) 2 slab,
      hv.toLp (X w) = physical (initial σ w) + J 1 w := by
  filter_upwards [h.mild,h.member] with w hw hv
  exact ⟨hv,Lp.ext (hv.coeFn_toLp.trans hw.symm)⟩

variable [IsProbabilityMeasure P]

theorem Result.peak_eq (h : Result P σ J L X) :
    Tail.maximum 0 1 J =ᵐ[P] fun w => ⨆ t ≤ (1:ℝ≥0), ‖J t w‖ₑ := by
  apply Tail.maximum_eq
  filter_upwards [h.zero] with w hw s hs
  rwa [le_bot_iff.mp hs]

theorem Result.integrable_sup (h : Result P σ J L X) :
    Integrable (fun w => (⨆ t ≤ (1:ℝ≥0), ‖J t w‖ₑ).toReal) P ∧
    (∫⁻ w, (⨆ t ≤ (1:ℝ≥0), ‖J t w‖ₑ) ∂P) < ∞ := by
  refine ⟨h.integrable_max.congr (h.peak_eq.mono fun _ hw => congrArg ENNReal.toReal hw),?_⟩
  exact (lintegral_congr_ae h.peak_eq).symm.trans_lt h.maximal

end Unified.Local20.SignedCut
#print axioms Unified.Local20.SignedCut.slab_open
#print axioms Unified.Local20.SignedCut.driver_ae
#print axioms Unified.Local20.SignedCut.Result.equation
#print axioms Unified.Local20.SignedCut.Result.integrable_sup
