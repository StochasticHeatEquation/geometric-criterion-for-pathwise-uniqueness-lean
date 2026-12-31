import Unified.CoupleWhitePaths
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

/-! Recover order of measure-valued paths from order of their left densities.
A gap at any time, tested against a bounded continuous nonnegative function,
persists in the left limits on an interval of positive time measure. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Couple

theorem measure_le_of_tests {μ ν : FiniteMeasure ℝ}
    (h : ∀ f : ℝ →ᵇ ℝ≥0, (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure ℝ)) ≤
      ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure ℝ)) :
    (μ : Measure ℝ) ≤ (ν : Measure ℝ) := by
  refine Measure.le_iff.mpr fun S hs => ?_
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure ℝ) S)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => le_trans ?_ (measure_mono hK)
  exact le_of_tendsto_of_tendsto'
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hc (μ : Measure ℝ))
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hc (ν : Measure ℝ))
    (fun n => h (hc.apprSeq n))

theorem order_of_left {X Y : ℝ≥0 → FiniteMeasure ℝ} (hx : IsCadlag X) (hy : IsCadlag Y)
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (X.leftLim s.toNNReal : Measure ℝ) ≤ (Y.leftLim s.toNNReal : Measure ℝ)) :
    ∀ t, (X t : Measure ℝ) ≤ (Y t : Measure ℝ) := by
  intro t
  apply measure_le_of_tests
  intro f
  let φ := fun μ : FiniteMeasure ℝ => ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure ℝ)
  have hc : Continuous φ := FiniteMeasure.continuous_lintegral_boundedContinuousFunction f
  change φ (X t) ≤ φ (Y t)
  by_contra! hlt
  obtain ⟨a, hya, hax⟩ := exists_between hlt
  obtain ⟨b, hab, hbx⟩ := exists_between hax
  have hg : ∀ᶠ r in 𝓝[>] t, b < φ (X r) ∧ φ (Y r) < a :=
    (((hc.tendsto _).comp (hx.isRightContinuous t)).eventually (lt_mem_nhds hbx)).and
      (((hc.tendsto _).comp (hy.isRightContinuous t)).eventually (gt_mem_nhds hya))
  obtain ⟨d, htd, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  have htd' : (t : ℝ) < d := htd
  obtain ⟨s, hs, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr htd')).ne'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hr => lt_of_le_of_lt t.2 hr.1) h)
  have hs' : s.toNNReal ∈ Ioo t d := by
    change (t : ℝ) < (s.toNNReal : ℝ) ∧ (s.toNNReal : ℝ) < (d : ℝ)
    rwa [Real.coe_toNNReal s (t.2.trans hs.1.le)]
  have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hs'.1⟩
  have hp : ∀ᶠ r in 𝓝[<] s.toNNReal, b < φ (X r) ∧ φ (Y r) < a :=
    mem_of_superset (Ioo_mem_nhdsLT_of_mem ⟨hs'.1, hs'.2.le⟩) hd
  have h₁ : b ≤ φ (X.leftLim s.toNNReal) :=
    ge_of_tendsto ((hc.tendsto _).comp (hx.tendsto_nhdsLT_leftLim _)) (hp.mono fun _ hr => hr.1.le)
  have h₂ : φ (Y.leftLim s.toNNReal) ≤ a :=
    le_of_tendsto ((hc.tendsto _).comp (hy.tendsto_nhdsLT_leftLim _)) (hp.mono fun _ hr => hr.2.le)
  have h₃ : φ (X.leftLim s.toNNReal) ≤ φ (Y.leftLim s.toNNReal) := lintegral_mono' he le_rfl
  exact hab.not_ge (h₁.trans (h₃.trans h₂))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : ℝ} {ξ η : Ω → FiniteMeasure ℝ}
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem order_of_density (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ∀ᵐ y ∂volume, u s.toNNReal ω y ≤ v s.toNNReal ω y) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) := by
  filter_upwards [hx,hy,Measure.ae_ae_of_ae_prod hu,Measure.ae_ae_of_ae_prod hv,h]
    with ω hX hY huω hvω hω
  apply order_of_left hX hY
  filter_upwards [huω,hvω,hω] with s h₁ h₂ hs
  rw [h₁,h₂]
  exact withDensity_mono (hs.mono fun _ hy => ENNReal.coe_le_coe.mpr hy)

theorem paths_order (hx : Paths.PathData P F a μ X u) (hy : Paths.PathData P F a ν Y v)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ∀ᵐ y ∂volume, u s.toNNReal ω y ≤ v s.toNNReal ω y) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) :=
  order_of_density hx.cadlag hy.cadlag hx.leftDensity hy.leftDensity h

theorem random_paths_order (hx : Shift.RandomPaths P F a ξ X u) (hy : Shift.RandomPaths P F a η Y v)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ∀ᵐ y ∂volume, u s.toNNReal ω y ≤ v s.toNNReal ω y) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) :=
  order_of_density hx.cadlag hy.cadlag hx.leftDensity hy.leftDensity h

end Unified.Couple
