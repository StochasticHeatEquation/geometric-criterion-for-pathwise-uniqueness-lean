import Unified.Theory09.VectorComp
import Unified.Theory09.ClockAdapted

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}
variable {b : ι → ℝ → ℝ}
open Laplace

variable [F.IsComplete P] [F.IsRightContinuous]

theorem band_adapted (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (hf : Gaussian.IsTest f) (n : ℕ) :
    Adapted F (bandProjection D μ X θ γ u f n) := by
  obtain ⟨I,_,ha,_,_,he⟩ := S.test_version hf
  let Y := fun t ω => Gaussian.pair (X t ω) f - I t ω
  have hY : StronglyAdapted F Y :=
    fun t => (((pair_meas hf).comp (S.paths.adapted t)).sub (ha t)).stronglyMeasurable
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [he] with ω hw
    have hi (t : ℝ) : IntegrableOn (Gaussian.drift X f ω) (Ioc 0 t) :=
      (hw t.toNNReal).1.mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal _))
    have eq (t : ℝ≥0) : Y t ω = Gaussian.pair μ f +
        (1/2:ℝ) * clockPrimitive (Gaussian.drift X f ω) t := by
      dsimp only [Y]
      rw [(hw t).2,add_sub_cancel_right]
      rfl
    simp_rw [eq]
    exact continuous_const.add (continuous_const.mul (clockPrimitive_cont hi))
  have hstop := stopped_adapted_ae (P := P) hY hc hθ
  intro t
  have hbase : StronglyMeasurable[F t] (projectionBase μ X θ f t) := by
    refine adapted_limit (P := P) (fun _ => hstop t) ?_
    filter_upwards [he] with ω hw
    have eq : Y (min (θ ω) t) ω = projectionBase μ X θ f t ω := by
      dsimp only [Y]
      rw [(hw _).2,add_sub_cancel_right]
      rfl
    rw [eq]
    exact tendsto_const_nhds
  exact hbase.measurable.add (D.value_adapted (bandTest_simple S hθ hf n) t)

theorem bandError_pred (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (h : BoundedDerivatives φ B) (n : ℕ) :
    ∃ v : Ω × Point → ℝ, MarkedPredictable F v ∧
      ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 →
        bandError D μ X θ γ u b φ n ω p = v (ω,p) := by
  have hp (i : ι) := predict_left_exp (P := P) (Z := bandRead D μ X θ γ u (b i) n)
    (band_adapted S hθ (hb i) n) ((bandRead_left S hθ (hb i) n).mono fun _ hw t _ => hw t)
  choose H hm _ he using hp
  let L := fun z : Ω × Point => fun i => -Real.log (H i (z.2.1,z.1))
  refine ⟨fun z => vectorError φ (L z) (markBand a θ γ u b n z),?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => L (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (hm i).log.neg.comp measurable_fst
    have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
        markBand a θ γ u b n (p.1.2,p.1.1,p.2)) :=
      Measurable.of_eval fun i => (bandTest_simple S hθ (hb i) n).pred
    exact vectorError_meas (vectorError_cont h) hy hz
  · filter_upwards [ae_all_iff.mpr he] with ω hw p hpos
    have eq : L (ω,p) = pastBand D μ X θ γ u b n ω p := by
      funext i
      simp only [L,pastBand,hw i _ hpos,Real.log_exp,neg_neg]
    simp only [bandError,eq]

end Unified.Theory09
