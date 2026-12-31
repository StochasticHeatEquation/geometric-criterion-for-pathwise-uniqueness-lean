/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Centered.lean. -/
import Unified.Local17.PinJointReduced
open MeasureTheory Filter Set Unified G17Closed.Conditional
open scoped ENNReal NNReal
namespace G17Closed.Joint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}


omit [IsProbabilityMeasure P] in
theorem continuous_slice (path : Paths.PathData P F α μ X u)
    (s : ℝ) (hs : 0 < s) :
    ∃ w : Ω → ℝ → ℝ≥0, Measurable (fun p : Ω × ℝ => w p.1 p.2) ∧
      (∀ ω, Continuous (w ω)) ∧
      ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (w ω) := by
  classical
  obtain ⟨v,hv,he⟩ := path.fixed s.toNNReal (Real.toNNReal_pos.mpr hs)
  obtain ⟨A,hA,hmeas,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let w := fun ω y => if ω ∈ A then (0 : ℝ≥0) else v ω y
  have hc : ∀ ω, Continuous (w ω) := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [w,h,ite_true]
      exact continuous_const
    · simp only [w,h,ite_false]
      exact (show Continuous (v ω) ∧ _ from by_contra fun hn => h (hA hn)).1
  refine ⟨w,?_,hc,?_⟩
  · exact (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => w ω y)
      hc (fun y => Measurable.ite hmeas measurable_const (hv y))).comp measurable_swap
  · have hn : ∀ᵐ ω ∂P, ω ∉ A := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
    filter_upwards [he,hn] with ω h h' using by simpa only [w,h',ite_false] using h.2

theorem predictable_moments_of_centered (path : Paths.PathData P F α μ X u)
    {t C q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hq : (α < 2 ∧ q = α * γ) ∨ (α = 2 ∧ 2 ≤ q))
    (centered : ∀ s ∈ Ioc 0 t, ∀ w : Ω → ℝ → ℝ≥0,
      Measurable (fun p : Ω × ℝ => w p.1 p.2) → (∀ ω, Continuous (w ω)) →
      (∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (w ω)) →
      ∀ y, eLpNorm (fun ω => (w ω y : ℝ) - HeatStart.evolve μ s y) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (C * (s ^ scaling α γ +
          s ^ (scaling α γ * (1 - γ)) * HeatStart.evolve μ s y ^ γ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (α < 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ (α * γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(α * γ) / 2)))) ∧
      (α = 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(1/2 : ℝ))))) := by
  classical
  let U := fun s : ℝ => if h : 0 < s then (continuous_slice path s h).choose else 0
  have hU (s) (hs : s ∈ Ioc 0 t) :
      Measurable (fun p : Ω × ℝ => U s p.1 p.2) ∧ (∀ ω, Continuous (U s ω)) ∧
      ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (U s ω) := by
    simpa only [U, dite_eq_left hs.1] using (continuous_slice path s hs.1).choose_spec
  exact predictable_moments_of_slices path ht ha ha' hg hg' hc hq (U := U)
    ⟨fun s hs => (hU s hs).1, fun s hs => (hU s hs).2.2,
      fun s hs => centered s hs _ (hU s hs).1 (hU s hs).2.1 (hU s hs).2.2⟩

/- Transfer a centered norm bound proved using any other a.s. continuous
version. Neither time measurability nor joint spatial measurability is needed. -/
omit [IsProbabilityMeasure P] in
theorem centered_norm_unique {v w : Ω → ℝ → ℝ≥0}
    (hv : ∀ᵐ ω ∂P, Continuous (v ω)) (hw : ∀ᵐ ω ∂P, Continuous (w ω))
    (he : ∀ᵐ ω ∂P, Paths.densityMeasure (v ω) = Paths.densityMeasure (w ω))
    (q : ℝ≥0∞) (y a : ℝ) :
    eLpNorm (fun ω => (v ω y : ℝ) - a) q P = eLpNorm (fun ω => (w ω y : ℝ) - a) q P := by
  apply eLpNorm_congr_ae
  filter_upwards [hv, hw, he] with ω h h' e
  simp only [Paths.density_unique h h' e]

end G17Closed.Joint
