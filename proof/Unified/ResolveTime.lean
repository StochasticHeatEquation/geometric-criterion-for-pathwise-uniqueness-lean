import Unified.ResolveTimeScalar
import Unified.ResolveIdentify
import Unified.RenewDensity

/-! From truncated resolvent comparisons to equality of one-time laws on
arbitrary filtered probability spaces. The right limits use only the weak
measure topology, without density regularity at the observation time. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Unified.Shift Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

def marginal (P : Measure Ω) (X : Paths.Process Ω) (f : ℝ →ᵇ ℝ) (s : ℝ) :=
  ∫ μ, Real.exp (-pair μ f) ∂P.map (X s.toNNReal)

private lemma exp_bound {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (μ : FiniteMeasure ℝ) :
    ‖Real.exp (-pair μ f)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))

variable (h : RandomPaths P F α ξ X u)
include h

omit [IsProbabilityMeasure P] in
theorem marginal_eq {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    marginal P X f s = ∫ ω, Real.exp (-pair (X s.toNNReal ω) f) ∂P :=
  integral_map ((h.adapted _).mono (F.le _) le_rfl).aemeasurable
    (measurable_laplace f hf).aestronglyMeasurable

theorem marginal_bound {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    |marginal P X f s| ≤ 1 := by
  rw [marginal_eq h hf,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => exp_bound hf _)).trans_eq
    (by simp)

theorem marginal_measurable {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) :
    Measurable (marginal P X f) := by
  obtain ⟨Y,hm,he⟩ := path_version (fun s => (h.adapted s).mono (F.le _) le_rfl) h.cadlag
  have hv : Measurable (fun p : ℝ × Ω => Real.exp (-pair (Y p.1.toNNReal p.2) f)) :=
    (measurable_laplace f hf).comp
      (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have ha : marginal P X f = fun s : ℝ => ∫ ω, Real.exp (-pair (Y s.toNNReal ω) f) ∂P := by
    funext s
    rw [marginal_eq h hf]
    apply integral_congr_ae
    filter_upwards [he] with ω hw
    rw [hw]
  rw [ha]
  exact (hv.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

theorem marginal_right {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    ContinuousWithinAt (marginal P X f) (Ici s) s := by
  have hc : Continuous (fun μ : FiniteMeasure ℝ => Real.exp (-pair μ f)) :=
    Real.continuous_exp.comp (FiniteMeasure.continuous_integral_of_continuous_of_norm_le
      ‖f‖ f.continuous f.norm_coe_le_norm).neg
  have ht : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[≥] s) (𝓝[≥] s.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ ht => Real.toNNReal_mono ht)⟩
  rw [ContinuousWithinAt]
  simp_rw [show marginal P X f = _ from funext (marginal_eq h hf)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t =>
      ((measurable_laplace f hf).comp ((h.adapted t.toNNReal).mono
        (F.le _) le_rfl)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => exp_bound hf _) (integrable_const _) ?_
  filter_upwards [h.cadlag] with ω hw
  exact (hc.tendsto _).comp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous _)).tendsto.comp ht)

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} {β : ℝ} {η : Ω' → FiniteMeasure ℝ}
    {Y : Paths.Process Ω'} {v : Paths.Field Ω'}

/-- Only the countable compactly supported tests and the positive integer
rates are required. The processes need not live on the same probability space. -/
theorem marginal_ext_countable (k : RandomPaths Q G β η Y v)
    (hc : ∀ l : List ProbeIndex, ∀ T : ℝ, 0 < T → ∀ n : ℕ,
      |∫ s in Ioc (0:ℝ) T, Real.exp (-((n:ℝ)+1)*s) *
        (marginal P X (determiningTest l) s - marginal Q Y (determiningTest l) s)| ≤
          Real.exp (-((n:ℝ)+1)*T) / ((n:ℝ)+1))
    (t : ℝ≥0) (ht : 0 < t) : P.map (X t) = Q.map (Y t) := by
  apply laplace_ext_countable
  intro l
  have hp := determiningTest_nonneg l
  have hh := time_ext (marginal_measurable h hp).aemeasurable
    (marginal_measurable k hp).aemeasurable
    (fun s _ => marginal_bound h hp s) (fun s _ => marginal_bound k hp s)
    (fun s _ => marginal_right h hp s) (fun s _ => marginal_right k hp s)
    (hc l) t (NNReal.coe_pos.mpr ht)
  simpa only [marginal,Real.toNNReal_coe] using hh

theorem marginal_ext (k : RandomPaths Q G β η Y v)
    (hc : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → Integrable f →
      ∀ T : ℝ, 0 < T → ∀ n : ℕ, |∫ s in Ioc (0:ℝ) T,
        Real.exp (-((n:ℝ)+1)*s) * (marginal P X f s - marginal Q Y f s)| ≤
          Real.exp (-((n:ℝ)+1)*T) / ((n:ℝ)+1))
    (t : ℝ≥0) (ht : 0 < t) : P.map (X t) = Q.map (Y t) :=
  marginal_ext_countable h k
    (fun l => hc _ (determiningTest_nonneg l) (determiningTest_integrable l)) t ht

theorem marginal_ext_real (k : RandomPaths Q G β η Y v)
    (hc : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → Integrable f →
      ∀ T : ℝ, 0 < T → ∀ r : ℝ, 0 < r → |∫ s in Ioc (0:ℝ) T,
        Real.exp (-r*s) * (marginal P X f s - marginal Q Y f s)| ≤
          Real.exp (-r*T) / r)
    (t : ℝ≥0) (ht : 0 < t) : P.map (X t) = Q.map (Y t) :=
  marginal_ext h k (fun f hp hi T hT n => hc f hp hi T hT _ (by positivity)) t ht

end Unified.Resolve
