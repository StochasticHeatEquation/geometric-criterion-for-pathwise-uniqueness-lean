import Unified.Theory05.ProductTilt

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

namespace Tilt
open Unified
variable {K : Field Ω} {δ : ℝ≥0}

def Ends (K : Field Ω) (δ : ℝ≥0) := ∀ s, δ < s → ∀ ω y, K s ω y = 0

omit m in
theorem ends (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (δ : ℝ≥0) :
    Ends (kernel A u γ N δ) δ := by
  intro s hs ω y
  simp [kernel,timeWindow,hs.not_ge]

omit m in
theorem kernel_finite {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    (u : Paths.Field Ω) {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ t : ℝ≥0) (ω : Ω) :
    pathEnergy (kernel A u γ N δ) t ω ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := volume.restrict (Ioc (0:ℝ) t))
    (rate_bound A u hg N δ ω))
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (finite_rate ha hs γ N δ) measure_Ioc_lt_top.ne

omit m in
theorem Ends.cap_energy (he : Ends K δ) (t : ℝ≥0) (ω : Ω) :
    energy K t ω = energy K (min t δ) ω := by
  unfold energy pathEnergy
  congr 1
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases h : s ≤ (δ : ℝ)
  · simp [indicator,le_min_iff,h]
  have hs : δ < s.toNNReal := lt_of_not_ge (mt Real.toNNReal_le_iff_le_coe.mp h)
  simp [indicator,spatialEnergy,he _ hs]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  (p : PredictableField F K) (l : LocallySquareIntegrable P K)

theorem cap_integral (he : Ends K δ) (t : ℝ≥0) :
    localIntegral W p l t =ᵐ[P] localIntegral W p l (min t δ) := by
  have hx := (localIntegral_spec W p l).1.2
  have heq (n : ℕ) : integralUpTo W (p.stopField (p.isStoppingTime_energyStop n))
      (p.memLp_energyStop n) t =
      integralUpTo W (p.stopField (p.isStoppingTime_energyStop n))
        (p.memLp_energyStop n) (min t δ) := by
    unfold integralUpTo
    congr 1
    funext s ω y
    by_cases h : s ≤ δ
    · simp [timeWindow,le_min_iff,h]
    simp only [timeWindow,stopField,he _ (lt_of_not_ge h)]
    split_ifs <;> rfl
  filter_upwards [(l.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr (fun n => hx n t),ae_all_iff.mpr (fun n => hx n (min t δ))] with ω hw ht hu
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have hle : (min t δ : ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr (min_le_left ..)
  exact (stoppedProcess_eq_of_le hn.le).symm.trans
    ((ht n).trans ((congrArg (fun f : Lp ℝ 2 P => f ω) (heq n)).trans
      ((hu n).symm.trans (stoppedProcess_eq_of_le (hle.trans hn.le)))))

theorem cap_likelihood (he : Ends K δ) (t : ℝ≥0) :
    likelihood W p l t =ᵐ[P] cap (likelihood W p l) δ t := by
  filter_upwards [cap_integral W p l he t] with ω hw
  unfold cap likelihood
  rw [hw,he.cap_energy t]

#print axioms cap_likelihood
end Tilt
end Theory05.Walsh
