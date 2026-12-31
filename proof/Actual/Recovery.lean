import Actual.Reconstruct
import Actual.Estimates

open MeasureTheory Set Unified Unified.Mild Unified.Gaussian SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {a γ : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}

/-- Replace the integrated density drift by the recovered current measure,
on a single event for every time for a given spatial test. -/
theorem equation (hX : Paths.WeakData P F a μ X v) (hl : LocalField P v)
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y μ v H ω f t)
    (f : ℝ → ℝ) (hf : IsTest f) :
    Integrable f (μ : Measure ℝ) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Integrable f (X t ω : Measure ℝ) ∧
      Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
      IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
      pair (X t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
        + H t (fun z => f z.2) ω := by
  let φ : C_c(ℝ,ℝ) := ⟨⟨f,hf.1.continuous⟩,hf.2⟩
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  obtain ⟨D,hD⟩ := hf.2.deriv.deriv.exists_bound_of_continuous hd
  refine ⟨hf.1.continuous.integrable_of_hasCompactSupport hf.2,?_⟩
  filter_upwards [height_int hX.predictable hl,hy φ hf.1,
    ae_all_iff.mpr fun n : ℕ => weak_current_pair hX n] with ω hi he hp t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hsub : Ioc (0:ℝ) (t:ℝ) ⊆ Ioc 0 (↑(n:ℝ≥0):ℝ) :=
    Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn.le)
  have heq : drift X f ω =ᵐ[volume.restrict (Ioc 0 (t:ℝ))]
      fun s => ∫ y, (v s.toNNReal ω y : ℝ) * deriv (deriv f) y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hp n)] with s hs
    rw [drift,hs]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  obtain ⟨hi',he'⟩ := flow_integral hd.measurable hD hi t
  refine ⟨hf.1.continuous.integrable_of_hasCompactSupport hf.2,
    hd.integrable_of_hasCompactSupport hf.2.deriv.deriv,hi'.congr heq.symm,?_⟩
  rw [integral_congr_ae heq,← he']
  exact he t

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- Both coefficients are interpreted in the original Walsh integral.
The exponent 1 acts on the already evaluated b(y,v). -/
theorem gaussian_recovery {b : Scheme 2} (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (h : Multiplier W 1 (amplitude b γ v)) (he : Averaged P μ v h.noise) :
    ∃ X : Paths.Process Ω, Paths.WeakData P F 2 μ X v ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ h.noise ω t) ∧
      ∀ f, ∀ hf : IsTest f, WeakIdentity W 1 μ X (amplitude b γ v) (amplitude_pred b γ hv) f hf := by
  have hr : Realized P F 2 (amplitude b γ v) h.noise := Or.inl ⟨rfl,W,h,rfl⟩
  obtain ⟨X,hX,hm,hy,_⟩ := reconstruct hv hl hr (realized_tests hg hg' hv hl hr) he
  refine ⟨X,hX,hm,fun f hf => ?_⟩
  obtain ⟨hμ,hw⟩ := equation hX hl hy f hf
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hgood : Good (fun z => f z.2) :=
    ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB z.2⟩
  refine ⟨hμ,h.testLocal hgood,?_⟩
  simp only [Multiplier.noise,dite_eq_left hgood] at hw
  exact hw

theorem stable_recovery {b : Scheme α.val} (hg : 1/α.val ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (hi : ∀ g, Good g → Stable.Compensated D (Stable.timeMarkField 1 (amplitude b γ v) g)
      (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω)
    (he : Averaged P μ v H) :
    ∃ X : Paths.Process Ω, Paths.WeakData P F α.val μ X v ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ H ω t) ∧
      ∀ f, IsTest f → Stable.LocalIdentity D 1 μ X (amplitude b γ v) f := by
  have hr : Realized P F α.val (amplitude b γ v) H := Or.inr ⟨α,D,rfl,hi⟩
  obtain ⟨X,hX,hm,hy,_⟩ := reconstruct hv hl hr (realized_tests hg hg' hv hl hr) he
  refine ⟨X,hX,hm,fun f hf => ?_⟩
  obtain ⟨hμ,hw⟩ := equation hX hl hy f hf
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hgood : Good (fun z => f z.2) :=
    ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB z.2⟩
  exact ⟨hμ,fun t => H t (fun z => f z.2),(hi _ hgood).1,hw⟩

theorem power_identity (hv : Paths.PredictableField F.predictable v) (f : ℝ → ℝ) (hf : IsTest f)
    (h : WeakIdentity W 1 μ X (amplitude (.power (α:=2)) γ v) (amplitude_pred _ _ hv) f hf) :
    WeakIdentity W γ μ X v hv f hf := by
  have he : integrand 1 (amplitude (.power (α:=2)) γ v) (fun z => f z.2) =
      integrand γ v (fun z => f z.2) := by
    ext t ω y
    simp only [integrand,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  unfold WeakIdentity at *
  dsimp only at *
  simp only [he] at h
  exact h

theorem gaussian_power {h : Multiplier W 1 (amplitude (.power (α:=2)) γ v)}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (he : Averaged P μ v h.noise) :
    ∃ X : Paths.Process Ω, WeakSolution W γ μ X v ∧
      ∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ h.noise ω t := by
  obtain ⟨X,hX,hm,hw⟩ := gaussian_recovery hg hg' hv hl h he
  exact ⟨X,⟨⟨hg,hg'⟩,hX,fun f hf => power_identity hv f hf (hw f hf)⟩,hm⟩

theorem stable_power_solution (hg : 1/α.val ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (hi : ∀ g, Good g → Stable.Compensated D
      (Stable.timeMarkField 1 (amplitude (.power (α:=α.val)) γ v) g)
      (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω)
    (he : Averaged P μ v H) :
    ∃ X : Paths.Process Ω, Stable.LocalWeakSolution D γ μ X v ∧
      ∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ H ω t := by
  obtain ⟨X,hX,hm,hw⟩ := stable_recovery hg hg' hv hl hi he
  refine ⟨X,⟨⟨hg,hg'⟩,hX,fun f hf => ?_⟩,hm⟩
  have h := hw f hf
  have eq : (fun z : Ω × Stable.Point => Stable.markField 1
      (amplitude (.power (α:=α.val)) γ v) f z.1 z.2) =
      (fun z => Stable.markField γ v f z.1 z.2) := by
    ext z
    simp only [Stable.markField,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  unfold Stable.LocalIdentity at h
  rw [eq] at h
  exact h

end SHEClosed.Actual
