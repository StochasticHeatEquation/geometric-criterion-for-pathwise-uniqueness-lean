import Unified.Local16.RegBoundsHeat
import Unified.FlowMeasurable
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {s : ℝ≥0}

open Unified.Local16 Unified.Local18.Reuse17.Physical

/-- Integrate a strictly positive lag before removing it. This proof
needs neither the constant-test stochastic integral nor its integrability. -/
theorem read_mass {Q : Measure Ω} [IsFiniteMeasure Q] (ad : Adapted F X)
    (t : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (∫⁻ ω, ENNReal.ofReal (mass X t ω) ∂Q) =
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (evolve (X t ω) r x) ∂Q := by
  have h : Measurable (fun z : Ω × ℝ => evolve (X t z.1) r z.2) :=
    Absorption.joint_heat.comp (((ad.measurable (i:=t)).comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  rw [← lintegral_lintegral_swap
    (f := fun ω x => ENNReal.ofReal (evolve (X t ω) r x)) h.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro ω
  rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable (X t ω) hr)
    (ae_of_all _ (HeatStart.nonneg _ _)),HeatStart.mass _ hr,measureReal_def,
    ← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rfl

theorem projection_mass_event (q : heatProjection P F X) (ad : Adapted F X)
    (hst : s ≤ T) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫⁻ ω in A, ENNReal.ofReal (mass X s ω) ∂P) =
      ∫⁻ ω in A, ENNReal.ofReal (mass X T ω) ∂P := by
  rcases hst.eq_or_lt with rfl|hlt
  · rfl
  have hd := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  rw [read_mass ad s (add_pos hd zero_lt_one),read_mass ad T zero_lt_one]
  apply lintegral_congr
  intro x
  have h := q s ((T:ℝ)-s) 1 x s.val_nonneg hd zero_lt_one
  rw [add_sub_cancel,Real.toNNReal_coe,Real.toNNReal_coe] at h
  obtain ⟨hi,he⟩ := h
  have hj := integrable_condExp.congr he
  rw [← ofReal_integral_eq_lintegral_ofReal hj.integrableOn
        (ae_of_all _ fun _ => HeatStart.nonneg _ _ _),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (ae_of_all _ fun _ => HeatStart.nonneg _ _ _),
    ← integral_congr_ae (ae_restrict_of_ae he),setIntegral_condExp (F.le s) hi ha]

theorem mixed_mass_martingale (data : Paths.WeakData P F a μ X u)
    (q : heatProjection P F X) : Martingale (mass X) F P := by
  have had := mass_adapted data.adapted
  have pos (t : ℝ≥0) (ω) : 0 ≤ mass X t ω := NNReal.coe_nonneg _
  have hi (t) : Integrable (mass X t) P := by
    have e := projection_mass_event q data.adapted (show (0:ℝ≥0) ≤ t from bot_le)
      (A:=univ) MeasurableSet.univ
    rw [setLIntegral_univ,setLIntegral_univ] at e
    refine ⟨((had t).measurable.mono (F.le _) le_rfl).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (pos t))).mpr ?_⟩
    rw [← e]
    refine lt_of_eq_of_lt (lintegral_congr_ae
      (g:=fun _ => ENNReal.ofReal (μ.mass:ℝ)) ?_) (by simp)
    filter_upwards [data.initial] with ω hw
    simp only [mass,hw]
  refine ⟨had,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  have e := projection_mass_event q data.adapted hst hA
  rw [← ofReal_integral_eq_lintegral_ofReal (hi s).integrableOn (ae_of_all _ (pos s)),
      ← ofReal_integral_eq_lintegral_ofReal (hi t).integrableOn (ae_of_all _ (pos t))] at e
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (pos s))
    (integral_nonneg (pos t))).mp e

end RegularizedBounds
