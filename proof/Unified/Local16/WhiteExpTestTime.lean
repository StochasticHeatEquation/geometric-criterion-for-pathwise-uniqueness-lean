import Unified.Theory05.ShiftControl
import Unified.Local16.TimeDynamic
import Unified.MildGaussianBase
import Unified.ConvObservation

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Theory05.Walsh
open Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ N B D b K L : ℝ} {δ : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {u : Paths.Field Ω} {A f : ℝ → ℝ} {φ ψ : Mild.Family}

/-- The low-height drift on the time slab, including the coefficient of the SPDE. -/
def whiteAdded (A : ℝ → ℝ) (u : Paths.Field Ω) (N : ℝ) (δ : ℝ≥0)
    (φ : Mild.Family) (w : Ω) (z : ℝ × ℝ) :=
  φ z.1 z.2 * (if (u z.1.toNNReal w z.2 : ℝ) ≤ N then
    A z.2 * (u z.1.toNNReal w z.2 : ℝ) / (δ:ℝ) else 0)

omit m in
theorem whiteAdded_eq (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (δ : ℝ≥0)
    (φ : Mild.Family) (w : Ω) :
    whiteAdded A u N δ φ w =ᵐ[slab δ] fun z =>
      Real.sqrt 2 * (readAt (Gaussian.integrand γ u (onTime δ φ)) w z *
        readAt (kernel A u γ N δ) w z) := by
  have hm : ∀ᵐ z ∂slab δ, z.1 ∈ Ioc (0:ℝ) (δ:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with z hz
  have ht : z.1.toNNReal ∈ Ioc 0 δ :=
    ⟨Real.toNNReal_pos.mpr hz.1,Real.toNNReal_le_iff_le_coe.mpr hz.2⟩
  simp only [whiteAdded,readAt,Gaussian.integrand,onTime,indicator_of_mem ht,
    Real.coe_toNNReal _ hz.1.le]
  rw [← Theory05.Walsh.drift A u γ N δ _ ht]
  ring

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {W : WhiteNoise P F}
variable [IsProbabilityMeasure Q] [F.IsComplete Q] {V : WhiteNoise Q F}

/-- The original operator and the shifted local integral use exactly the same onTime test. -/
theorem white_time_test (sol : Gaussian.Solution W γ μ X u) (reg : ContinuousEnergy F P)
    (hQ : Q ≪ P) (hv : V.value = Noise.value W (kernel A u γ N δ))
    (ha : Continuous A) (hs : HasCompactSupport A) (h : WeakTime.Smooth δ φ ψ B) :
    let H := Gaussian.integrand γ u (onTime δ φ)
    ∃ (ph : PredictableField F H) (lh : LocallySquareIntegrable Q H),
      ∀ᵐ w ∂Q, IntegrableOn (Mild.rate (fun t => X t w) φ ψ) (Ioc (0:ℝ) δ) volume ∧
        Integrable (whiteAdded A u N δ φ w) (slab δ) ∧
        pair (X δ w) (φ δ) = pair μ (φ 0) +
          (∫ s in Ioc (0:ℝ) δ, Mild.rate (fun t => X t w) φ ψ s) +
          (∫ z, whiteAdded A u N δ φ w z ∂slab δ) +
          Real.sqrt 2 * localIntegral V ph lh δ w := by
  intro H
  obtain ⟨J,op,hJ⟩ := sol.operator δ
  obtain ⟨ph,lh,he⟩ := hJ _ h.good
  have pk := kernel_pred ha.measurable sol.paths.predictable γ N δ
  have lk := kernel_local P ha hs u sol.admissible.2.le N δ
  have hshift := (local_shift W V reg hQ hv pk lk ph lh).2.2
  let lq : LocallySquareIntegrable Q H := fun t => (lh t).filter_mono hQ.ae_le
  refine ⟨ph,lq,?_⟩
  filter_upwards [(h.dynamic op sol.paths.cadlag sol.paths.initial).filter_mono hQ.ae_le,
    he.filter_mono hQ.ae_le,hshift] with w hw he' ht
  obtain ⟨hi,hs'⟩ := ht.2 δ
  have heq := whiteAdded_eq A u γ N δ φ w
  refine ⟨hw.1,(hi.const_mul _).congr heq.symm,?_⟩
  rw [hw.2,he',hs',integral_congr_ae heq,integral_const_mul,cov]
  ring

end Unified.Local16
