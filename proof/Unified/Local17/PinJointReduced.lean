/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Reduced.lean. -/
import Unified.Local17.PinJointMoments
import Unified.Local17.PinSHEClosedConditionalJumps

open MeasureTheory Filter Set Unified G17Closed.Conditional
open scoped ENNReal NNReal
namespace G17Closed.Joint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem left_iff_current (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    Paths.RepresentsLeft P X u ↔ ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1) := by
  unfold Paths.RepresentsLeft
  constructor <;> intro h <;> filter_upwards [h, jump_null P X hm hc] with p hp hj
  · rwa [hj] at hp
  · rwa [hj]

omit [IsProbabilityMeasure P] in
/-- An auxiliary version for the analytic transfer. The constant filtration
only packages section measurability. No noise is transferred to it. -/
theorem version_data (path : Paths.PathData P F α μ X u)
    (Y : Paths.Process Ω) (hm : ∀ t, Measurable (Y t))
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) :
    Paths.PathData P (Filtration.const ℝ≥0 m le_rfl) α μ Y u := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [path.initial, he] with ω h h' using (h' 0).trans h
  · filter_upwards [path.cadlag, he] with ω h h' using by simpa only [h'] using h
  · intro hα
    filter_upwards [path.gaussian hα, he] with ω h h' using by simpa only [h'] using h
  · have hp : F.predictable ≤ (Filtration.const ℝ≥0 m le_rfl).predictable := by
      apply measurableSpace_le_predictable_of_measurableSet
      · exact fun A hA => measurableSet_predictable_singleton_bot_prod (F.le _ _ hA)
      · exact fun i A hA => measurableSet_predictable_Ioi_prod (F.le _ _ hA)
    exact Measurable.mono path.predictable (MeasurableSpace.prod_mono hp le_rfl) le_rfl
  · unfold Paths.RepresentsLeft
    filter_upwards [path.leftDensity, Measure.quasiMeasurePreserving_fst.ae he] with p h h'
    simpa only [h'] using h
  · intro t ht
    obtain ⟨v,hv,hd⟩ := path.fixed t ht
    refine ⟨v,hv,?_⟩
    filter_upwards [hd,he] with ω h h' using by simpa only [h'] using h

theorem predictable_moments_of_slices (path : Paths.PathData P F α μ X u)
    {t C q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hq : (α < 2 ∧ q = α * γ) ∨ (α = 2 ∧ 2 ≤ q))
    {U : ℝ → Ω → ℝ → ℝ≥0} (terminal : Slices P μ X t (scaling α γ) γ C q U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (α < 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ (α * γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(α * γ) / 2)))) ∧
      (α = 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(1/2 : ℝ))))) := by
  obtain ⟨Y,hm,hy,he⟩ := cadlag_version P X (fun _ => path.adapted.measurable) path.cadlag
  obtain ⟨f,sep⟩ := separating_tests
  have hslice : Slices P μ Y t (scaling α γ) γ C q U := by
    refine ⟨terminal.measurable, ?_, terminal.centered⟩
    intro s hs
    filter_upwards [he, terminal.density s hs] with ω h h' using by simpa only [h] using h'
  exact predictable_moments (version_data path Y hm he) ht ha ha' hg hg' hc hq
    hslice f sep (measurable_jumps Y hm hy)

end G17Closed.Joint
