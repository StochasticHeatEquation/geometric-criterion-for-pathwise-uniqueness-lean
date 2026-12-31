import Actual.ObservationTest
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

variable {X : Paths.Process Ω} {H : ℝ≥0 → Test → Ω → ℝ}

/-- The stochastic integral at a deterministic slice, read with an
arbitrary strictly larger terminal window. -/
theorem block_value (hs : Tests P H) (f : ℝ →ᵇ ℝ) {r : ℝ≥0} (ht : t ≤ r) :
    H r (block 0 t f) =ᵐ[P] H t (flat f) := by
  filter_upwards [(hs.blocks f r).increment (show 0 ≤ t from bot_le) 1,
    hs.zero f] with ω hw h0
  simpa only [one_mul,min_eq_right ht,min_eq_right (show 0 ≤ r from bot_le),h0,sub_zero] using hw

theorem recovered_test (h : Recovered P F a μ v H) (hx : Paths.WeakData P F a μ X v)
    (hr : represents P read (path v) v) (t : ℝ≥0) (i : ℕ) :
    ∀ᵐ ω ∂P, readings (X t ω) i =
      readings μ i + slope t (generator i) (path v ω) + H t (flat (probe i)) ω := by
  obtain ⟨_,_,Y,hY,hm,hy,hu⟩ := h
  have he := hu X hx.cadlag hx.leftDensity
  cases i with
  | zero =>
    filter_upwards [he,hm] with ω he' hm'
    rw [← he' t,read_mass,read_mass,hm' t]
    simp [probe,generator,slope,pairing,total]
  | succ j =>
    let f := family (Nat.unpair j)
    obtain ⟨_,hw⟩ := hy f ⟨smooth_family _,f.hasCompactSupport⟩
    filter_upwards [he,hw,weak_current_pair hY t,slope_eq hr t (generator (j+1))]
      with ω he' hw' hp hs
    have hd : (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift Y f ω s) =
        ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, (v s.toNNReal ω x:ℝ) * generator (j+1) x := by
      apply integral_congr_ae
      filter_upwards [hp] with s hs'
      rw [Gaussian.drift,hs']
      exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [← he' t,hs,← hd]
    exact (hw' t).2.2.2

/-- The strip reading remains continuous after appending arbitrary past
test values. This permits iteration of the proved one-test transport. -/
theorem extra_coords : Coords (fun p : Space × ArrayR => read p.1) := by
  refine ⟨⟨fun p => coords.integrable p.1,fun p t ht =>
    (coords.continuous p.1 t ht).comp (continuous_fst.tendsto p)⟩,
    fun p => coords.borel p.1,fun p => coords.finite p.1,fun p t =>
    (coords.square p.1 t).comp (continuous_fst.tendsto p)⟩

end SHEClosed.Actual.Slice
