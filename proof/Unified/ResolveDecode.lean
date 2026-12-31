import Unified.ResolveDecodeRead
import Unified.ResolveOccupBase

/-! Recover a deterministic-time conditional Laplace transform from all
positive integer resolvents. No conditional distribution of the path or
completion hypothesis on the sample space is needed. -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace Unified.Resolve

theorem decode_spec {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {a : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {t : ℝ≥0} (ht : 0 < t)
    (h : Shift.RandomPaths P F a ξ X u) (hξ : Measurable ξ)
    (f : Probe) (R : ℕ → State → ℝ) (hm : ∀ n, Measurable (R n))
    (hb : ∀ n μ, R n μ ∈ Icc (0:ℝ) 1)
    (he : ∀ (n : ℕ) (A : Set State), MeasurableSet A →
      (∫ s in Ioi (0:ℝ), exp (-((n:ℝ)+1)*s) * (∫ ω in ξ ⁻¹' A, f.test (X s.toNNReal ω) ∂P)) =
        ∫ ω in ξ ⁻¹' A, R n (ξ ω) ∂P) :
    (∀ᵐ ω ∂P, decode t (fun n => R n (ξ ω)) ∈ Icc (0:ℝ) 1) ∧
      ∀ A : Set State, MeasurableSet A →
        (∫ ω in ξ ⁻¹' A, f.test (X t ω) ∂P) =
          ∫ ω in ξ ⁻¹' A, decode t (fun n => R n (ξ ω)) ∂P := by
  let Y := fun z => f.test (Occup.read P X z)
  have hy : Measurable Y := f.measurable.comp (Occup.meas_read h)
  have hu : ∀ᵐ ω ∂P, ∀ s : ℝ, Y (s,ω) = f.test (X s.toNNReal ω) := by
    filter_upwards [(Occup.version_spec h).2] with ω hω
    intro s
    exact congrArg f.test (hω _).symm
  have hc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => Y (s,ω)) (Ici (t:ℝ)) (t:ℝ) := by
    have hv : Continuous f.test := continuous_exp.comp
      (FiniteMeasure.continuous_integral_of_continuous_of_norm_le
        ‖f.f‖ f.f.continuous f.f.norm_coe_le_norm).neg
    have hd : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[≥] (t:ℝ)) (𝓝[≥] (t:ℝ).toNNReal) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
        mem_of_superset self_mem_nhdsWithin (fun _ hs => Real.toNNReal_mono hs)⟩
    filter_upwards [hu,h.cadlag] with ω hω hw
    simp_rw [hω]
    exact (hv.tendsto _).comp
      ((continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous _)).tendsto.comp hd)
  have hY (A : Set State) (s : ℝ) :
      (∫ ω in ξ ⁻¹' A, Y (s,ω) ∂P) = ∫ ω in ξ ⁻¹' A, f.test (X s.toNNReal ω) ∂P :=
    integral_congr_ae (ae_restrict_of_ae (hu.mono fun _ hw => hw s))
  obtain ⟨h₁,h₂⟩ := Decode.decode_model (t:=(t:ℝ)) ht hξ hy
    (fun _ => ⟨f.positive _,f.bound _⟩) hc R hm hb
    (fun n A hA => by simp_rw [hY A]; exact he n A hA)
  refine ⟨h₁,fun A hA => ?_⟩
  simpa only [hY A,Real.toNNReal_coe] using h₂ A hA

universe v in
theorem time_decode (t : ℝ≥0) (ht : 0 < t) :
    ∃ d : (ℕ → ℝ) → ℝ, Measurable d ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} {a : ℝ} {ξ : Ω → State} {X : Paths.Process Ω} {u : Paths.Field Ω},
        Shift.RandomPaths P F a ξ X u → Measurable ξ → ∀ (f : Probe) (R : ℕ → State → ℝ),
        (∀ n, Measurable (R n)) → (∀ n μ, R n μ ∈ Icc (0:ℝ) 1) →
        (∀ (n : ℕ) (A : Set State), MeasurableSet A →
          (∫ s in Ioi (0:ℝ), exp (-((n:ℝ)+1)*s) * (∫ ω in ξ ⁻¹' A, f.test (X s.toNNReal ω) ∂P)) =
            ∫ ω in ξ ⁻¹' A, R n (ξ ω) ∂P) →
        (∀ᵐ ω ∂P, d (fun n => R n (ξ ω)) ∈ Icc (0:ℝ) 1) ∧
          ∀ A : Set State, MeasurableSet A →
            (∫ ω in ξ ⁻¹' A, f.test (X t ω) ∂P) =
              ∫ ω in ξ ⁻¹' A, d (fun n => R n (ξ ω)) ∂P :=
  by
    refine ⟨decode t,measurable_decode t,?_⟩
    intro Ω m P i F a ξ X u h hx f R hm hb he
    exact decode_spec ht h hx f R hm hb he

end Unified.Resolve
