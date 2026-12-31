import Actual.Assembly
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {μ : FiniteMeasure ℝ} {k : ℕ} {N : Ω → Measure Point} {ν : Measure Point}
    {a γ : ℝ} {b : Scheme a} {u : Paths.Field Ω}

/-- The finite mild equation in ordinary integrals, with Lebesgue almost
everywhere equality on positive space-time. The coefficient at Poisson
points is always evaluated on the predictable field itself. -/
def StageMild (P : Measure Ω) (μ : FiniteMeasure ℝ) (k : ℕ)
    (N : Ω → Measure Point) (ν : Measure Point) (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂volume,
    (u t.toNNReal ω x : ℝ) = HeatStart.evolve μ (t+1/(k:ℝ)) x +
      shot (N ω) (marked b γ k u ω) t x - shot ν (marked b γ k u ω) t x

theorem stage_eq (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u)
    (hN : ∀ᵐ ω ∂P, Boxes k (N ω)) (hν : Boxes k ν)
    (he : StageMild P μ k N ν b γ u) : StageEq P μ k N ν b γ u := by
  intro f hf
  obtain ⟨hν',hi⟩ := finite_on_boxes b hg hg' hu hN hν 1
  filter_upwards [hi,he] with ω hw he'
  obtain ⟨hN',hi'⟩ := hw
  have hm : Measurable (marked b γ k u ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hu).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  have eq (r : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc 0 ((r:ℝ≥0):ℝ)),
      (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
        finiteTrace N ν (marked b γ k u) f.toBoundedContinuousFunction ω t := by
    let t₀ := (r:ℝ≥0)
    have hmild : ∀ᵐ t ∂volume.restrict (Ioc 0 (t₀:ℝ)),
        (fun x => (u t.toNNReal ω x : ℝ)) =ᵐ[volume]
          superpose (initial μ hk) (source hm (hi' t₀).1) (source hm (hi' t₀).2) t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he',
        ae_restrict_mem measurableSet_Ioc] with t ht ht'
      filter_upwards [ht] with x hx
      rw [superpose,initial_heat _ _ ht'.1,source_heat _ _ ht'.2,source_heat _ _ ht'.2,hx]
    filter_upwards [combine_step _ _ _ hf hmild,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [initial_mass _ _ ht'.1,source_mass _ _ ht',source_mass _ _ ht'] at ht
    exact ht
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun r => (ae_restrict_iff' measurableSet_Ioc).mp (eq r))] with t ht ht'
  obtain ⟨r,hr⟩ := exists_nat_gt t
  exact ht r ⟨ht',by simpa using hr.le⟩

end SHEClosed.Actual.Limit
