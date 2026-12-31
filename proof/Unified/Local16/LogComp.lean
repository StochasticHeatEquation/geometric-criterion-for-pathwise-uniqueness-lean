import Unified.Local16.BiasLift
import Unified.Local16.LogWeighted
import Unified.Local16.LogJump
import Unified.Local16.RegularRoot

/-! Compensate the actual squared jumps of log D on the given filtration.
The equality is in nonnegative integrals, including unbounded clock. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {W : ℝ≥0 × Ω → ℝ}

def testedJumps (D : MarkedPRM a P F) (Z : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 × Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) :=
  let L := fun s => Real.log (Z s ω)
  ∫⁻ p in before T, ENNReal.ofReal (W (p.1,ω)) *
    ENNReal.ofReal ((L p.1 - Function.leftLim L p.1)^2) ∂D.N ω

theorem log_square_compensation [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hw : Measurable[F.predictable] W) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    AEMeasurable (testedJumps D Z W T) Q ∧
    (∫⁻ ω, testedJumps D Z W T ω ∂Q) =
      ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q := by
  intro R Z Q
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let b := jumpFactor A ξ γ X Y u v
  have hb : MarkedPredictable F b := jumpFactor_pred ha hx hy
  have hw' : MarkedPredictable F (fun z => W (z.2.1,z.1)) := hw.comp measurable_fst
  let f := fun z : (ℝ≥0 × Ω) × ℝ × ℝ =>
    ENNReal.ofReal (W z.1) * ENNReal.ofReal ((Real.log (b (z.1.2,z.1.1,z.2)))^2)
  have hf : Measurable[F.predictable.prod inferInstance] f :=
    (hw.comp measurable_fst).ennreal_ofReal.mul ((Measurable.log hb).pow_const 2).ennreal_ofReal
  have h := bias_lift D hac hb T (fun _ => mass_compensator ha hA hξ hγ hx hy hu ho hd he T) hf
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hj : testedJumps D Z W T =ᵐ[Q]
      fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω := by
    filter_upwards [log_mass_jumps hA hξ hγ hx hy hu ho hd he T,
      (unit_singletons D).filter_mono hac.ae_le,hz.filter_mono hac.ae_le] with ω hlog hp h₀
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (before_meas T),ae_restrict_of_ae hp,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₀)] with p ht h₁ h₂
    have heq := hlog.2.1 p (h₁.trans_ne one_ne_zero) (pos_of_ne_zero h₂) ht
    exact congrArg (fun x : ℝ => ENNReal.ofReal (W (p.1,ω)) * ENNReal.ofReal (x^2)) heq
  refine ⟨h.1.congr hj.symm,(lintegral_congr_ae hj).trans (h.2.trans ?_)⟩
  have hm : Measurable (fun z => ENNReal.ofReal (b z) * f (rearrange z)) :=
    hb.measurable.ennreal_ofReal.mul (hf.comp (pred_rearrange (F := F)))
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have hr : Measurable (fun p : Point => R ω p.1 p.2.1 * p.2.2) := by
    have h' := (hb.measurable.comp (measurable_prodMk_left (x := ω))).sub
      (measurable_const (a := (1:ℝ)))
    convert h' using 1
    funext p
    simp only [Pi.sub_apply,Function.comp_apply,jumpFactor,add_sub_cancel_left,R,b,mul_comm]
  refine Eq.trans ?_ (weighted_log_square a W ω T (H := R) (relative_nonneg ω) hr
    (hw'.measurable.comp measurable_prodMk_left))
  refine lintegral_congr fun p => ?_
  simp only [f,rearrange,b,jumpFactor,logSquare,R,mul_comm p.2.2]
  rw [mul_left_comm,mul_comm (ENNReal.ofReal (1 + _)),
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm (_ ^ 2 : ℝ)]

end Unified.Local16
