import Actual.Past
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Metric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable {E : Type*} {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : Ω → E} {idx : Record} {A : Ω → ArrayR}

/-- Pull the path coordinate back to the predictable representative before
taking a stochastic integral. Equality of representatives is never evaluated
at a noise atom. -/
theorem compare [TopologicalSpace E] (b : Scheme a) (γ : ℝ) (g : Test)
    (hr : Coords read) (hx : represents P read X v) (hv : Paths.PredictableField F.predictable v)
    (N K m : ℕ) (A : Ω → ArrayR) (idx : Record) :
    ∀ᵐ ω ∂P,
      proxy idx b γ g read N K m (X ω,A ω) = proxy idx b γ g (slices v) N K m (ω,A ω) ∧
      stencil b γ g read N K m (X ω) = stencil b γ g (slices v) N K m ω ∧
      (∀ k, part b γ g read k (X ω) =ᵐ[Clock.spaceTime N] part b γ g (slices v) k ω) ∧
      target b γ g read (X ω) =ᵐ[Clock.spaceTime N] target b γ g (slices v) ω := by
  filter_upwards [represent_box hr hx hv N] with ω hw
  have he (k) : part b γ g read k (X ω) =ᵐ[Clock.spaceTime N] part b γ g (slices v) k ω := by
    filter_upwards [hw] with z hz
    simp only [part,slices,hz]
  have hc (c) (h : c ∈ grid N K m) :
      coeff m c (part b γ g read K (X ω)) = coeff m c (part b γ g (slices v) K ω) := by
    have hm : volume.restrict (past m c) ≤ Clock.spaceTime N := by
      rw [on_strip];exact Measure.restrict_mono (supports h) le_rfl
    rw [coeff,coeff,setAverage_eq,setAverage_eq,integral_congr_ae (ae_mono hm (he K))]
  refine ⟨Finset.sum_congr rfl fun c h => congrArg (· * A ω (idx m c)) (hc c h),?_,he,?_⟩
  · funext z
    unfold stencil simple
    exact Finset.sum_congr rfl fun c h =>
      congrArg (fun y => (tile m c).indicator (fun _ => y) z) (hc c h)
  · filter_upwards [hw] with z hz
    simp only [target,slices,hz]

theorem change_paths [TopologicalSpace E] (b : Scheme a) (γ : ℝ) (g : Test)
    (hr : Coords read) (hx : represents P read X v) (hv : Paths.PredictableField F.predictable v)
    {N : ℕ} {Y : Ω → ℝ} {ε : ℝ} {η d : ℝ≥0∞}
    {f : E → Plane → ℝ} {f' : Ω → Plane → ℝ}
    (h : (∃ k, f = part b γ g read k ∧ f' = part b γ g (slices v) k) ∨
      (f = target b γ g read ∧ f' = target b γ g (slices v)))
    (hi : Accurate P idx b γ g (slices v) N id A Y f' ε η d) :
    Accurate P idx b γ g read N X A Y f ε η d := by
  intro K m he
  have hc := compare b γ g hr hx hv N K m A idx
  refine le_trans (measure_mono_ae ?_) (hi K m (le_trans (measure_mono_ae ?_) he))
  · filter_upwards [hc] with ω hw
    simp only [hw.1,id_eq,imp_self]
  · filter_upwards [hc] with ω hw
    have hf : f (X ω) =ᵐ[Clock.spaceTime N] f' ω := by
      rcases h with ⟨k,rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hw.2.2.1 k
      · exact hw.2.2.2
    simp only [hw.2.1,id_eq]
    exact fun h' => h'.trans_eq (eLpNorm_congr_ae (hf.symm.sub EventuallyEq.rfl))

theorem represented_local [TopologicalSpace E] (hr : Coords read) (hx : represents P read X v)
    (hv : Paths.PredictableField F.predictable v) : LocalField P v := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => represent_box hr hx hv n)] with ω hw T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hμ : Clock.spaceTime T ≤ Clock.spaceTime n :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn))
      le_rfl) le_rfl
  have he : (fun z => (SHEClosed.Weighted.field v ω z : ℝ≥0∞)) =ᵐ[Clock.spaceTime T]
      (fun z => ‖realRead read (X ω) z‖ₑ) := by
    filter_upwards [ae_mono hμ (hw n)] with z hz
    simp [SHEClosed.Weighted.field,realRead,hz,Real.eNorm_eq_ofReal_abs]
  refine ⟨?_,?_⟩
  · rw [lintegral_congr_ae he]
    exact (hr.integrable (X ω) _ T.val_nonneg).hasFiniteIntegral
  · exact lt_of_eq_of_lt (lintegral_congr_ae (he.pow_const 2)) (hr.finite _ _)
end SHEClosed.Actual.Limit
