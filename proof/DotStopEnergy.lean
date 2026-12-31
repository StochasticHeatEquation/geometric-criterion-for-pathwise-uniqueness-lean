import Unified.Laplace30.MartingaleIto

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- The original predictable field supplies both powers simultaneously. -/
def costField (a : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω x => a t ω x + (a t ω x)^2

def cut (a : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  ClockRoot.hit T 1 (costField a) (n : ℝ≥0∞)

omit [F.IsRightContinuous] in
theorem cost_pred (h : Paths.PredictableField F.predictable a) :
    Paths.PredictableField F.predictable (costField a) :=
  h.add (h.pow_const 2)

omit [F.IsRightContinuous] in
theorem cut_meas (h : Paths.PredictableField F.predictable a) (T : ℝ≥0) (n : ℕ) :
    Measurable (cut a T n) :=
  ClockRoot.hit_meas (cost_pred h)

theorem cut_stop (h : Paths.PredictableField F.predictable a) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0)) :=
  ClockRoot.hit_stop (cost_pred h)

omit m in
theorem cut_le (a : Paths.Field Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    cut a T n ω ≤ T :=
  ClockRoot.hit_le ω

theorem exhausted (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, cut a T n ω = T := by
  filter_upwards [(regularized_bounds sol (le_refl μ.mass)).1.energy.paths] with ω hw
  have h₁ : Integrable (ClockRoot.realField a ω)
      ((volume : Measure (ℝ × ℝ)).restrict (ClockRoot.strip T)) := (hw T).2.2
  have hi := h₁.add (hw T).2.1.integrable_sq
  have hf : ClockRoot.accrued 1 (costField a) ω T ≠ ⊤ := by
    have hb := (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral).ne
    rw [ClockRoot.accrued,ClockRoot.strip_eq]
    convert hb using 1
    apply lintegral_congr
    intro z
    change (ClockRoot.read (costField a) ω z) ^ (1:ℝ) =
      ‖ClockRoot.realField a ω z + ClockRoot.realField a ω z ^ 2‖ₑ
    rw [ENNReal.rpow_one,← ofReal_norm,Real.norm_eq_abs]
    change ((costField a z.1.toNNReal ω z.2 : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal |(a z.1.toNNReal ω z.2 : ℝ) + (a z.1.toNNReal ω z.2 : ℝ)^2|
    simp only [← NNReal.coe_pow,← NNReal.coe_add,abs_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal,costField]
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  exact RootAux.first_top (ClockRoot.accrued_mono _ _ ω) (hk.trans_le (Nat.cast_le.mpr hn))

/-- Spatial first plus second moment up to the actual bounded stopping time. -/
def costSlice (a : Paths.Field Ω) (ω : Ω) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ((costField a t.toNNReal ω y : ℝ≥0) : ℝ≥0∞)

omit [F.IsRightContinuous] in
theorem slice_meas (h : Paths.PredictableField F.predictable a) (ω : Ω) :
    Measurable (costSlice a ω) := by
  have hv : Measurable (fun z : ℝ × ℝ => ClockRoot.read (costField a) ω z) :=
    (ClockRoot.read_meas (cost_pred h)).comp (measurable_prodMk_left (x:=ω))
  exact hv.lintegral_prod_right'

omit [F.IsRightContinuous] in
theorem cut_bound (h : Paths.PredictableField F.predictable a)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (∫⁻ t in Ioc (0:ℝ) (cut a T n ω : ℝ), costSlice a ω t) ≤ (n:ℝ≥0∞) := by
  have hb := ClockRoot.cap_B (T:=T) (a:=1) (v:=costField a) (m:=(n:ℝ≥0∞)) ω
  have hv : Measurable (fun z : ℝ × ℝ => ClockRoot.read (costField a) ω z) :=
    (ClockRoot.read_meas (cost_pred h)).comp (measurable_prodMk_left (x:=ω))
  change (∫⁻ z, ClockRoot.read (costField a) ω z ^ (1:ℝ)
    ∂Clock.spaceTime (cut a T n ω)) ≤ (n:ℝ≥0∞) at hb
  simp only [ENNReal.rpow_one] at hb
  rw [Clock.spaceTime,lintegral_prod _ hv.aemeasurable] at hb
  exact hb

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
