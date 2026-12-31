import Unified.ConvKernel
import Unified.MildIdentities
import Unified.TailWhite
import Unified.TailJump

/-! Space-time L²-valued integrands on the original driving noises.
The underlying scalar integrator uses standard white noise. Tail.Walsh
already multiplies each scalar coordinate by √2. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {γ a : ℝ} {T : ℝ≥0} {ω : Ω}

def integrand (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) : Space :=
  (u s ω y : ℝ)^γ • atom T s y

private theorem pred_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hu : Paths.PredictableField F.predictable u) (γ : ℝ) (f : ℝ≥0 × ℝ → E) (hf : Measurable f) :
    Tail.Pred F (fun s ω y ↦ (u s ω y : ℝ)^γ • f (s,y)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hu' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ u p.1.1 p.1.2 p.2) := hu
  exact ((NNReal.continuous_coe.measurable.comp hu').pow_const γ).smul
    (hf.comp (ht.prodMk measurable_snd))

theorem integrand_pred (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0) (γ : ℝ) :
    Tail.Pred F (integrand T γ u) :=
  pred_smul hu γ _ (measurable_atom T)

private theorem pow_le (v : ℝ≥0) (γ : ℝ) :
    ENNReal.ofReal ((v:ℝ)^γ) ≤ (v:ℝ≥0∞)^γ := by
  rcases lt_or_ge γ 0 with hg|hg
  · by_cases hv : v = 0
    · simp [hv,Real.zero_rpow hg.ne]
    · rw [← ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)),
        ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_rpow_of_nonneg (x := (v:ℝ)) v.val_nonneg hg,ENNReal.ofReal_coe_nnreal]

theorem integrand_clock (hu : Paths.PredictableField F.predictable u) (ha : 0 < a)
    (hf : (∫⁻ p, Clock.power u (a*γ) ω p ∂Clock.spaceTime T) ≠ ∞) :
    Tail.clock a 0 T (integrand T γ u) ω ≠ ∞ := by
  obtain ⟨C,hC⟩ := atom_bdd T
  have hk := (ENNReal.rpow_lt_top_of_nonneg ha.le (ENNReal.ofReal_ne_top (r := C))).ne
  have hh := ENNReal.mul_ne_top hk hf
  rw [Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable,
    ← lintegral_const_mul' _ _ hk] at hh
  refine ne_top_of_le_ne_top hh (lintegral_mono fun s ↦ ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro y
  simp only [integrand,Clock.power,← ofReal_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),ENNReal.ofReal_mul
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _),ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  rw [mul_comm a γ, ENNReal.rpow_mul, mul_comm]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hC _ _)) ha.le)
    (ENNReal.rpow_le_rpow (pow_le _ _) ha.le)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {W : SheTheorem.WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {ι : Type*} [Countable ι]

theorem gaussian_clock (h : Gaussian.Solution W γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (by norm_num) (hw T).ne

theorem stable_clock (h : Stable.LocalSolution D γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock α.val 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (zero_lt_one.trans α.property.1) (hw T).ne

theorem gaussian_exists (h : Gaussian.Solution W γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W b (integrand_pred h.paths.predictable T γ) (gaussian_clock h T) M :=
  Tail.walsh_exists b W _ _

theorem stable_exists (h : Stable.LocalSolution D γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Jump b D (integrand T γ u) 0 T univ M :=
  Tail.jump_exists b D (integrand_pred h.paths.predictable T γ) MeasurableSet.univ (stable_clock h T)

end Unified.Conv
#print axioms Unified.Conv.gaussian_exists
#print axioms Unified.Conv.stable_exists
