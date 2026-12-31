import Unified.Laplace30.Line34Differentiate

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 80000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

open Metric

theorem initial_meas (ν : FiniteMeasure ℝ) (h : 0 < T) :
    Measurable (initialHeat ν T) := by
  have hh := free_rows (show 0 < (T:ℝ) by exact_mod_cast h)
    (measurable_const (a := (0:ℝ))) measurable_id measurable_const
    (show MemLp (fun _ : ℝ => (1:ℝ)) 2 ν.toMeasure from memLp_const 1)
  simp only [mul_one,id_eq] at hh
  exact hh.1.stronglyMeasurable.integral_prod_left'.measurable

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem output_approx (ht : 0 < T) (ν : FiniteMeasure ℝ)
    (h : PredictableField F f) (i : MemLp (frame T f) 2 (planeNoise P)) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∃ (x : Lp ℝ 2 P) (u : ℕ → Lp ℝ 2 P),
      (⇑x =ᵐ[P] fun ω => row (frame T f) p ω - initialHeat ν T p) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ n, ⇑(u n) =ᵐ[P] fun ω =>
        ⨍ q in closedBall p (Past.radius n), row (frame T f) q ω - initialHeat ν T q := by
  have hm : Measurable (fun z : (ℝ × ℝ) × Ω => row (frame T f) z.1 z.2) :=
    (window_pred T h).measurable_zeroExtend.comp (Scatter Ω).measurable
  have hs : Measurable (fun z : (ℝ × ℝ) × Ω => initialHeat ν T z.1) :=
    (initial_meas ν ht).comp measurable_fst
  have hi : MemLp (fun z : (ℝ × ℝ) × Ω => initialHeat ν T z.1) 2 (volume.prod P) :=
    (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr
      ((initialHeat_L2 ν.toMeasure (show 0 < (T:ℝ) by exact_mod_cast ht)).comp_fst P)
  exact section_approx P (fun z => row (frame T f) z.1 z.2 - initialHeat ν T z.1) (hm.sub hs)
    ((i.comp_measurePreserving (scatter_preserves P)).sub hi).integrable_sq

omit m in
theorem output_ball {ω : Ω} {V : Conv.Space} {p : ℝ × ℝ} {n : ℕ}
    (hb : closedBall p (Past.radius n) ⊆ slab T)
    (hv : ∀ᵐ q ∂Clock.spaceTime T, slice f ω q = sourceHeat Ω ν ω q + V q) :
    (⨍ q in closedBall p (Past.radius n), row (frame T f) q ω - initialHeat ν T q) =
      ⟪ball34 p n,V⟫ := by
  rw [ball34_inner,setAverage_eq,setAverage_eq]
  apply congrArg (fun t : ℝ => (volume.real (closedBall p (Past.radius n)))⁻¹ • t)
  apply integral_congr_ae
  rw [ClockRoot.strip_eq] at hv
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    hv.filter_mono (ae_mono (Measure.restrict_mono_set _ hb))] with q hq he
  rw [Theory12.row,frame_value,ite_eq_left (show q.1 ∈ Ioo (0:ℝ) T from (hb hq).1),
    initialHeat_eq ν (hb hq)]
  change slice f ω q - sourceHeat Ω ν ω q = V q
  rw [he,add_sub_cancel_left]

end Unified.Laplace30.DualOrder.Line34
end
