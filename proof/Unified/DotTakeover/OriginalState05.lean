import Unified.DotTakeover.OriginalScalar05
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A single increment measure for all tests. The smooth approximants below
also recover atoms at the endpoints of rational closed rays. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Original05
open Gaussian Stable ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {v u : Paths.Field Ω} {γ a : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
  {L : Driver P F a} {c : Scheme a} {f : ℝ → ℝ}

private def ray (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  Clock.test n x * (1 - Real.smoothTransition ((n:ℝ) * (x - q)))

private theorem ray_test (q : ℚ) (n : ℕ) : IsTest (ray q n) := by
  refine ⟨(Clock.test_smooth n).1.mul ?_,(Clock.test_smooth n).2.mul_right
    (f' := fun x => 1 - Real.smoothTransition ((n:ℝ) * (x - q)))⟩
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem ray_limit (q : ℚ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ x, ray q n x ∂ν) atTop (𝓝 (ν.real (Iic (q:ℝ)))) := by
  have e : (∫ x, (Iic (q:ℝ)).indicator (fun _ => (1:ℝ)) x ∂ν) = ν.real (Iic (q:ℝ)) := by
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
  rw [← e]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (ray_test q n).1.continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have h0 := Real.smoothTransition.nonneg ((n:ℝ) * (x - q))
    have h1 := Real.smoothTransition.le_one ((n:ℝ) * (x - q))
    rw [ray,Real.norm_of_nonneg (mul_nonneg (Clock.test_nonneg _ _) (sub_nonneg.mpr h1))]
    exact (mul_le_of_le_one_right (Clock.test_nonneg _ _) (sub_le_self _ h0)).trans Clock.bump.le_one
  · apply tendsto_const_nhds.congr'
    by_cases hx : x ≤ (q:ℝ)
    · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |x|)]
        with n hn
      rw [indicator_of_mem (show x ∈ Iic (q:ℝ) from hx),ray,Clock.test_core hn,
        Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hx))]
      ring
    · have hp : 0 < x - (q:ℝ) := sub_pos.mpr (lt_of_not_ge hx)
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (1 / (x - (q:ℝ))))] with n hn
      rw [indicator_of_notMem (show x ∉ Iic (q:ℝ) from hx),ray,
        Real.smoothTransition.one_of_one_le ((div_le_iff₀ hp).mp hn),sub_self,mul_zero]

private theorem ray_ext {ν η : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h : ∀ q n, (∫ x, ray q n x ∂ν) = ∫ x, ray q n x ∂η) : ν = η := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n => Iic (n : ℝ))
    Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_ (fun _ => by finiteness) ?_
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  · intro n
    exact mem_iUnion.mpr ⟨(n:ℚ), by simp⟩
  · intro s hs
    obtain ⟨q,hq⟩ := mem_iUnion.mp hs
    rw [mem_singleton_iff.mp hq]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    exact tendsto_nhds_unique (ray_limit q ν)
      ((ray_limit q η).congr (fun n => (h q n).symm))

/-- The same nonnegative finite measure represents the marks at a time for
every test, even if the predictable field has no pointwise time regularity. -/
theorem fibre_measure (D : MarkedPRM α P F) (γ : ℝ) (v : Paths.Field Ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ Δ : FiniteMeasure ℝ, ∀ f : ℝ → ℝ,
      (∫ p in fibre t, markField γ v f ω p ∂D.N ω) = pair Δ f := by
  filter_upwards [time_cases D] with ω hw t ht
  rcases hw t ht with h|⟨p,_,_,h⟩
  · refine ⟨0,fun f => ?_⟩
    rw [h]
    simp [pair]
  · let b := (v p.1 ω p.2.1 : ℝ)^γ * max p.2.2 0
    have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (le_max_right _ _)
    let Δ : FiniteMeasure ℝ := ⟨ENNReal.ofReal b • Measure.dirac p.2.1,
      ⟨by simp⟩⟩
    refine ⟨Δ,fun f => ?_⟩
    change _ = ∫ x, f x ∂(ENNReal.ofReal b • Measure.dirac p.2.1)
    rw [h,integral_dirac,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hb,
      smul_eq_mul,markField]
    unfold b
    ring

def Positive (P : Measure Ω) (X : Paths.Process Ω) : Prop :=
  ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧ ∀ t : ℝ≥0, 0 < t →
    ∃ Δ : FiniteMeasure ℝ, Δ.toMeasure + (Function.leftLim (fun s => X s ω) t).toMeasure =
      (X t ω).toMeasure

theorem marked_positive (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hv : Paths.PredictableField F.predictable v)
    (eq : ∀ f, IsTest f → Stable.WeakIdentity D γ μ X v f) : Positive P X := by
  filter_upwards [hc,fibre_measure D γ v,ae_all_iff.mpr fun q => ae_all_iff.mpr fun n =>
    fibre_pair hc hv (ray_test q n) (eq _ (ray_test q n))] with ω hy hm hq
  refine ⟨hy,fun t ht => ?_⟩
  obtain ⟨Δ,he⟩ := hm t ht
  refine ⟨Δ,ray_ext fun q n => ?_⟩
  have hi (ν : FiniteMeasure ℝ) : Integrable (ray q n) ν.toMeasure :=
    (ray_test q n).1.continuous.integrable_of_hasCompactSupport (ray_test q n).2
  rw [integral_add_measure (hi Δ) (hi _)]
  have h := (hq q n t ht).trans (he (ray q n))
  exact (sub_eq_iff_eq_add.mp h).symm

theorem equation_positive [F.IsComplete P] [F.IsRightContinuous]
    (q : L.Equation c γ μ X u) : Positive P X := by
  cases L with
  | white W =>
    change WhiteEquation W c γ μ X u at q
    filter_upwards [q.choose.cadlag,q.choose.gaussian rfl] with ω hy hw
    refine ⟨hy,fun t ht => ⟨0,?_⟩⟩
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [leftLim_eq_of_tendsto ((hw.tendsto t).mono_left nhdsWithin_le_nhds)]
    simp
  | marked D =>
    change MarkedEquation D c γ μ X u at q
    exact marked_positive q.choose.cadlag (amplitude_pred c γ q.choose.predictable)
      (fun f hf => local_to_weak (q.choose_spec f hf))

end Unified.Local16.Original05
