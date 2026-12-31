import Actual.Terminal
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {γ a x : ℝ} {T s : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem earlier_clock {H : ℝ≥0 → Ω → ℝ → ℝ}
    (he : (∫⁻ ω, Tail.clock a 0 T H ω ∂P) ≠ ∞) (hs : s < T) :
    (∫⁻ ω, Tail.clock a 0 s H ω ∂P) ≠ ∞ :=
  ne_top_of_le_ne_top he (lintegral_mono fun _ => lintegral_mono_set
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs.le)))

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Trace.mean (h : Trace P F μ X T x M) (hs : s < T)
    (hm : (∫ ω, M s ω ∂P) = 0) : (∫ ω, back X T x s ω ∂P) = HeatStart.evolve μ T x := by
  rw [integral_congr_ae (h.heat _ hs),integral_add (integrable_const _) (h.integrable hs.le),hm]
  simp

theorem gaussian_before (h : Gaussian.WeakSolution W γ μ X u) (hs : s < T) (x : ℝ) :
    (∫ ω, back X T x s ω ∂P) = HeatStart.evolve μ T x := by
  have ht : 0 < T := bot_le.trans_lt hs
  obtain ⟨M,j,hp,hi,he⟩ := gaussian_trace h ht x
  have hc := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht x
  exact j.mean hs (white_mean hp hi (earlier_clock hc hs) (he.mono fun _ hw => hw s))

theorem stable_before (h : Stable.LocalWeakSolution D γ μ X u) (hs : s < T) (x : ℝ) :
    (∫ ω, back X T x s ω ∂P) = HeatStart.evolve μ T x := by
  have ht : 0 < T := bot_le.trans_lt hs
  obtain ⟨M,j,hi⟩ := stable_trace h ht x
  have hc := terminal_clock h.paths α.property.1 α.property.2.le h.admissible.1 h.admissible.2
    (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) ht x
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have hi' := stop_jump hi s
  have he : (fun z : Ω × Stable.Point => if z.2.1 ≤ s
      then Stable.timeMarkField γ u (terminal T x) z else 0) =
      Stable.markedSlice (fun ω r y => probe u γ T x T r ω y) 0 s univ := by
    ext z
    by_cases hz : z.2.1 ≤ s
    · by_cases hz' : 0 < z.2.1 <;>
        simp [Stable.timeMarkField,terminal,onTime,Stable.markedSlice,probe,Gaussian.integrand,hz,hz',hz.trans hs.le]
    · simp [Stable.markedSlice,hz]
  rw [he] at hi'
  have hm := jump_mean hp (earlier_clock hc hs) hi' j.adapted.measurable
  exact j.mean hs (by simpa only [min_self] using hm)

end SHEClosed.Actual
