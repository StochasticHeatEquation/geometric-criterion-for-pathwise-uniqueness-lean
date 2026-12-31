import Unified.Local16.Atom
import Unified.Local16.UniformClockRootScheme

/-! Read the original scalar jump at every positive time from one fixed
smooth compact test. Only the drift at the time in question is integrated. -/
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

private theorem drift_left {g : ℝ → ℝ} {t : ℝ≥0}
    (hi : IntegrableOn g (Ioc (0:ℝ) t) volume) :
    Tendsto (fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, g s) (𝓝[<] t)
      (𝓝 (∫ s in Ioc (0:ℝ) t, g s)) := by
  have h := (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  have hc := intervalIntegral.continuousOn_primitive h (t : ℝ)
    (right_mem_Icc.mpr (NNReal.coe_nonneg t))
  apply hc.tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto t).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr (show r < t from hr).le⟩

theorem pair_left {Y : Clock.Trajectory} (hy : IsCadlag Y) (hf : IsTest f)
    {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun s => pair (Y s) f) t = pair (Function.leftLim Y t) f := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact leftLim_eq_of_tendsto (FiniteMeasure.tendsto_integral_of_continuous_of_norm_le
    B hf.1.continuous hB (hy.tendsto_nhdsLT_leftLim t))

theorem fibre_pair (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hv : Paths.PredictableField F.predictable v) (hf : IsTest f)
    (eq : Stable.WeakIdentity D γ μ X v f) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      pair (X t ω) f - pair (Function.leftLim (fun s => X s ω) t) f =
        ∫ p in fibre t, markField γ v f ω p ∂D.N ω := by
  obtain ⟨_,I,hi,he⟩ := eq
  have hp := markField_predictable hv γ hf.1.continuous.measurable
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  filter_upwards [hc,he,ae_all_iff.mpr fun n : ℕ =>
    integral_fibre_limit hp hi (n : ℝ≥0)] with ω hy hw hj t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hx := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le B
    hf.1.continuous hB (hy.tendsto_nhdsLT_leftLim t)
  let A := fun r : ℝ≥0 => pair μ f + (1/2:ℝ) * (∫ s in Ioc (0:ℝ) r, drift X f ω s)
  have ha : Tendsto A (𝓝[<] t) (𝓝 (A t)) :=
    tendsto_const_nhds.add ((drift_left (hw t).2.2.1).const_mul _)
  have hlim : Tendsto (fun r => I t ω - I r ω) (𝓝[<] t)
      (𝓝 (pair (X t ω) f - pair (Function.leftLim (fun s => X s ω) t) f)) := by
    have hh : Tendsto (fun r => pair (X t ω) f - pair (X r ω) f - (A t - A r)) (𝓝[<] t)
        (𝓝 (pair (X t ω) f - pair (Function.leftLim (fun s => X s ω) t) f - (A t - A t))) :=
      (tendsto_const_nhds.sub hx).sub (tendsto_const_nhds.sub ha)
    rw [sub_self,sub_zero] at hh
    refine hh.congr' (.of_forall fun r => ?_)
    rw [show pair (X t ω) f = A t + I t ω from (hw t).2.2.2,
      show pair (X r ω) f = A r + I r ω from (hw r).2.2.2]
    ring
  exact tendsto_nhds_unique hlim (hj n t ht hn.le)

theorem local_to_weak [F.IsComplete P] (eq : Stable.LocalIdentity D γ μ X v f) :
    Stable.WeakIdentity D γ μ X v f := by
  obtain ⟨hm,I,hi,he⟩ := eq
  exact ⟨hm,I,hi.isIntegral,he⟩

def Scalar (P : Measure Ω) (X : Paths.Process Ω) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
    0 ≤ pair (X t ω) f - Function.leftLim (fun s => pair (X s ω) f) t ∧
    pair (Function.leftLim (fun s => X s ω) t) f ≤ pair (X t ω) f

theorem scalar_marked (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hv : Paths.PredictableField F.predictable v) (hf : IsTest f)
    (hs : ∀ y, 0 ≤ f y) (eq : Stable.WeakIdentity D γ μ X v f) : Scalar P X f := by
  filter_upwards [hc,fibre_pair hc hv hf eq] with ω hy hj t ht
  rw [pair_left hy hf ht,sub_nonneg,and_self,← sub_nonneg,hj t ht]
  exact integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (hs _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right _ _)

theorem equation_scalar [F.IsComplete P] [F.IsRightContinuous] (q : L.Equation c γ μ X u)
    (hf : IsTest f) (hs : ∀ y, 0 ≤ f y) : Scalar P X f := by
  cases L with
  | white W =>
    change WhiteEquation W c γ μ X u at q
    filter_upwards [q.choose.cadlag,q.choose.gaussian rfl] with ω hy hw t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [pair_left hy hf ht,leftLim_eq_of_tendsto ((hw.tendsto t).mono_left nhdsWithin_le_nhds)]
    exact ⟨sub_nonneg.mpr le_rfl,le_rfl⟩
  | marked D =>
    change MarkedEquation D c γ μ X u at q
    exact scalar_marked q.choose.cadlag (amplitude_pred c γ q.choose.predictable) hf hs
      (local_to_weak (q.choose_spec f hf))

end Unified.Local16.Original05
