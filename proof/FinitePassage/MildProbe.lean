import Actual.JointInput
import Actual.SliceIdentity

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

/- The superposition argument uses the same pulse projection for mass and
smooth tests. No limiting measure path is used to recover the constant test. -/
section
variable {ν₀ : Measure ℝ} {ν₁ ν₂ : Measure Point} [SFinite ν₀] [SFinite ν₁] [SFinite ν₂]
    (I : Pulse ν₀) (N : Pulse ν₁) (B : Pulse ν₂) {T : ℝ} {u : ℝ → ℝ → ℝ}

theorem finite_probe_projection {f g : ℝ →ᵇ ℝ} (hf : Probe f g)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t =ᵐ[volume] superpose I N B t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ x, u t x * f x) = accumulated I f t +
        1/2 * (∫ r in Ioc 0 t, ∫ x, u r x * g x) +
        (accumulated N f t - accumulated B f t) := by
  filter_upwards [combine_projection I N B f he,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hm := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ht'.2) (combine_projection I N B g he))
  change (∫ r in Ioc 0 t, ∫ x, u r x * g x) =
    ∫ r in Ioc 0 t, combine I N B g r at hm
  change (∫ x, u t x * f x) = combine I N B f t at ht
  rw [ht,hm]
  unfold combine
  rw [probe_step I hf,probe_step N hf,probe_step B hf]
  have hI := response_int I g t
  have hN := response_int N g t
  have hB := response_int B g t
  have hs := integral_sub (Integrable.add hI hN) hB
  simp only [Pi.add_apply] at hs
  rw [hs,MeasureTheory.integral_add hI hN]
  ring
end

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {μ : FiniteMeasure ℝ} {k : ℕ} {N : Ω → Measure Point} {ν : Measure Point}
    {a γ : ℝ} {b : Scheme a} {u : Paths.Field Ω}

theorem mild_probe (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u)
    (hN : ∀ᵐ ω ∂P, Boxes k (N ω)) (hν : Boxes k ν)
    (he : StageMild P μ k N ν b γ u)
    (f g : ℝ →ᵇ ℝ) (hf : Probe f g) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * g y) +
        finiteTrace N ν (marked b γ k u) f ω t := by
  obtain ⟨hν',hi⟩ := finite_on_boxes b hg hg' hu hN hν 1
  filter_upwards [hi,he] with ω hw he'
  obtain ⟨hN',hi'⟩ := hw
  have hm : Measurable (marked b γ k u ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hu).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  have eq (r : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc 0 ((r:ℝ≥0):ℝ)),
      (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * g y) +
        finiteTrace N ν (marked b γ k u) f ω t := by
    let t₀ := (r:ℝ≥0)
    have hmild : ∀ᵐ t ∂volume.restrict (Ioc 0 (t₀:ℝ)),
        (fun x => (u t.toNNReal ω x : ℝ)) =ᵐ[volume]
          superpose (initial μ hk) (source hm (hi' t₀).1) (source hm (hi' t₀).2) t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he',
        ae_restrict_mem measurableSet_Ioc] with t ht ht'
      filter_upwards [ht] with x hx
      rw [superpose,initial_heat _ _ ht'.1,source_heat _ _ ht'.2,source_heat _ _ ht'.2,hx]
    filter_upwards [finite_probe_projection _ _ _ hf hmild,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [initial_mass _ _ ht'.1,source_mass _ _ ht',source_mass _ _ ht'] at ht
    exact ht
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun r => (ae_restrict_iff' measurableSet_Ioc).mp (eq r))] with t ht ht'
  obtain ⟨r,hr⟩ := exists_nat_gt t
  exact ht r ⟨ht',by simpa using hr.le⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.finite_probe_projection
#print axioms SHEClosed.Actual.Passage.finite_probe_projection
#check @SHEClosed.Actual.Passage.mild_probe
#print axioms SHEClosed.Actual.Passage.mild_probe
