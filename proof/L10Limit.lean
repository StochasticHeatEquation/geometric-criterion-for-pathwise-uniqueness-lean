import L10Cut

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

theorem variance_small (δ : Stable.Index) :
    Tendsto (fun ε => (Theory10.second δ ε).toReal) (𝓝[>] 0) (𝓝 0) := by
  let μ := (marks δ).restrict (Ioc (0:ℝ) 1)
  let w := fun z : ℝ => z^2
  let f := fun ε : ℝ => (Ioc 0 ε).indicator w
  have hi : Integrable w μ :=
    (small_square δ (by norm_num : (0:ℝ)<2)).mono_set
      (fun _ h => ⟨h.1,h.2.trans_lt (by norm_num)⟩)
  have ht : Tendsto (fun ε => ∫ z, f ε z ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence w
      (Eventually.of_forall fun ε => (hi.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ae_of_all _ fun z => ?_) hi ?_
    · by_cases h : z ∈ Ioc 0 ε
      · simp [f,w,h,Real.norm_of_nonneg (sq_nonneg _)]
      simp [f,w,h,sq_nonneg]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < z from hz.1))] with ε hε
    exact (indicator_of_notMem (show z ∉ Ioc 0 ε from fun h => (not_le.mpr hε) h.2) w).symm
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε hε
  have hsub : Ioc (0:ℝ) ε ⊆ Ioc (0:ℝ) 1 := fun z h => ⟨h.1,h.2.trans hε.le⟩
  have hi' : IntegrableOn w (Ioc 0 ε) (marks δ) := IntegrableOn.mono_set hi hsub
  unfold f μ
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub,Theory10.second,sq_lintegral (f:=fun z => z) hi',
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

def smallRate (δ : Stable.Index) (η ε : ℝ) :=
  Real.sqrt LinearInputs16.coeff * Real.sqrt (Theory10.second δ ε).toReal * |(1:ℝ)| *
      η ^ (-(1/4):ℝ) + 2 * |(0:ℝ)| / η

theorem rate_eq (D : MarkedPRM δ P F) (k : ℕ) (he : 0 < ε) (S : ℝ≥0) (η : ℝ) :
    lipRate (capOp D k he S) 0 η = smallRate δ η ε := rfl

theorem rate_small (δ : Stable.Index) (η : ℝ) :
    Tendsto (smallRate δ η) (𝓝[>] 0) (𝓝 0) := by
  have hs := (variance_small δ).sqrt
  unfold smallRate
  simpa only [Real.sqrt_zero,mul_zero,zero_mul,abs_zero,zero_div,add_zero]
    using (((hs.const_mul (Real.sqrt LinearInputs16.coeff)).mul_const |(1:ℝ)|).mul_const
      (η ^ (-(1/4):ℝ)))

theorem choose_large (B : Integral P F S) (d K η₀ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η₀ ≤ η ∧ lipRate B d η * K < 1 := by
  have ht : Tendsto (fun η => lipRate B d η * K) atTop (𝓝 0) := by
    have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul
      (Real.sqrt LinearInputs16.coeff * Real.sqrt (B.a:ℝ) * |(1:ℝ)|)).add
      ((tendsto_const_nhds (x:=2 * |d|)).div_atTop tendsto_id)
    simpa only [lipRate,Function.comp_def,id_eq,mul_zero,zero_add,zero_mul] using he.mul_const K
  exact ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop η₀).and
    (ht.eventually (gt_mem_nhds zero_lt_one)))).exists

end SHEUnified.TriHeat.JumpBand
end
