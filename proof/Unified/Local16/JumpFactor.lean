import Unified.Local16.MassProject
import Unified.Local16.Census

/-! The unbounded relative tilt for the shifted SPDE. Its factor is identified
on the support of the positive left likelihood under the original measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def jumpFactor (A : Set ℝ) (ξ γ : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (z : Ω × Point) :=
  1 + z.2.2.2 * relative A ξ γ X Y u v z.1 z.2.1 z.2.2.1

theorem jumpFactor_pred (ha : MeasurableSet A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) :
    MarkedPredictable F (jumpFactor A ξ γ X Y u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := (relative_pred ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact measurable_const.add (measurable_snd.snd.mul h)

omit m in
theorem leftWeight_ratio {ω : Ω} (hc : IsCadlag (massDifference X Y ω))
    (d : ℝ) (p : Point) (ht : 0 < p.1) :
    leftWeight (ratio X Y d) (ω,p) = max (Function.leftLim (massDifference X Y ω) p.1 / d) 0 := by
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hk : IsCadlag (fun t => ratio X Y d t ω) :=
    hc.continuous_comp (continuous_id.div_const d)
  rw [leftWeight,upperLeft_eq hk ht,leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
    ((hc.tendsto_nhdsLT_leftLim p.1).div_const d)]
  rcases le_total 0 (Function.leftLim (massDifference X Y ω) p.1 / d) with h | h
  · rw [ENNReal.toReal_ofReal h,max_eq_left h]
  · rw [ENNReal.ofReal_eq_zero.mpr h,ENNReal.toReal_zero,max_eq_right h]

variable [F.IsComplete P]

theorem factor_atoms (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 0 < leftWeight (ratio X Y d) (ω,p) →
      ratio X Y d p.1 ω = leftWeight (ratio X Y d) (ω,p) * jumpFactor A ξ γ X Y u v (ω,p) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [relative_jumps hξ hγ hx hy ho d,ratio_paths hx hy 1,unit_singletons D,hz]
    with ω hj hc hu h
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  filter_upwards [hu,measure_eq_zero_iff_ae_notMem.mp h] with p hp h₀
  have ht : 0 < p.1 := pos_of_ne_zero h₀
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [leftWeight_ratio hk d p ht]
  intro hpos
  have hp' := (lt_max_iff.mp hpos).resolve_right (lt_irrefl _)
  have hm := (div_pos_iff_of_pos_right hd).mp hp'
  rw [max_eq_left hp'.le,hj p (hp.trans_ne one_ne_zero) ht hm,
    leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)]
  rfl

theorem factor_support [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂law P (ratio X Y d) T, ∀ᵐ p ∂(D.N ω).restrict (Laplace.before T),
      0 < leftWeight (ratio X Y d) (ω,p) := by
  have hac : law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hv := lower_root hξ hγ hx hy ho hu
  filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
    (ratio_paths hx hy 1).filter_mono hac.ae_le,hz.filter_mono hac.ae_le] with ω hw hc h
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  filter_upwards [ae_restrict_mem (Laplace.before_meas T),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h)] with p hp ht
  rw [leftWeight_ratio hk d p (pos_of_ne_zero ht)]
  exact lt_of_lt_of_le (div_pos (hb.trans_le (hl p.1 hp).2) hd) (le_max_left ..)

end Unified.Local16
