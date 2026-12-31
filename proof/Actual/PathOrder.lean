import Actual.MeasureOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

/-- A failure of domination persists in a closed neighborhood disjoint
from the ordered pairs. A left limit taken inside a sufficiently short
right interval would be in that neighborhood. -/
theorem dominated_path {X Y : ℝ≥0 → FiniteMeasure ℝ}
    (hx : IsCadlag X) (hy : IsCadlag Y)
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      (X.leftLim s.toNNReal).toMeasure ≤ (Y.leftLim s.toNNReal).toMeasure)
    (t : ℝ≥0) : (X t).toMeasure ≤ (Y t).toMeasure := by
  apply measure_order_test
  intro f hf
  let φ := fun η : FiniteMeasure ℝ => ∫ x, f x ∂η
  have hcφ : Continuous φ := FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  change φ (X t) ≤ φ (Y t)
  by_contra hh
  obtain ⟨U,hu,hc,he⟩ := exists_mem_nhds_isClosed_subset
    ((isClosed_le (continuous_fst (X:=ℝ) (Y:=ℝ)) continuous_snd).isOpen_compl.mem_nhds (x:=(φ (X t),φ (Y t))) hh)
  have hg : ∀ᶠ r in 𝓝[>] t, (φ (X r),φ (Y r)) ∈ U :=
    (((hcφ.tendsto _).comp (hx.isRightContinuous t)).prodMk_nhds ((hcφ.tendsto _).comp (hy.isRightContinuous t))) hu
  obtain ⟨d,htd,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  have hlt : (t:ℝ) < d := htd
  obtain ⟨s,hs,h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlt)).ne'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hr => lt_of_le_of_lt t.2 hr.1) h)
  have hs' : s.toNNReal ∈ Ioo t d := by
    change (t : ℝ) < (s.toNNReal : ℝ) ∧ (s.toNNReal : ℝ) < (d : ℝ)
    rwa [Real.coe_toNNReal s (t.2.trans hs.1.le)]
  have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hs'.1⟩
  exact he (hc.mem_of_tendsto
    (((hcφ.tendsto _).comp (hx.tendsto_nhdsLT_leftLim s.toNNReal)).prodMk_nhds
      ((hcφ.tendsto _).comp (hy.tendsto_nhdsLT_leftLim s.toNNReal)))
    (mem_of_superset (Ioo_mem_nhdsLT_of_mem ⟨hs'.1,hs'.2.le⟩) hd)) (integral_mono_measure h' (ae_of_all _ hf) (f.integrable _))

def OrderedPaths (M : I → FiniteMeasure ℝ) (X : I → Paths.Process Ω) (ω : Ω) :=
  ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
    ∀ t : ℝ≥0, (X i t ω).toMeasure ≤ (X j t ω).toMeasure

theorem simultaneously (M : I → FiniteMeasure ℝ) (Z : I → Ω → Space)
    {X : I → Paths.Process Ω}
    (hx : ∀ i, Paths.WeakData P F a (M i) (X i) (display (Z i)))
    (ho : ∀ᵐ ω ∂P, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure → Dominated (Z i ω) (Z j ω)) :
    ∀ᵐ ω ∂P, OrderedPaths M X ω := by
  filter_upwards [ho,ae_all_iff.mpr fun i => (hx i).cadlag,
    ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (hx i).leftDensity] with ω hω hc hl
  intro i j h
  apply dominated_path (hc i) (hc j)
  filter_upwards [hl i,hl j,dominated_display (X:=Z i) (Y:=Z j) (hω i j h)] with s hi hj hs
  exact hi.trans_le ((withDensity_mono (hs.mono fun x hx => ENNReal.coe_le_coe.mpr hx)).trans_eq hj.symm)

end SHEClosed.Actual.Tight.Series
