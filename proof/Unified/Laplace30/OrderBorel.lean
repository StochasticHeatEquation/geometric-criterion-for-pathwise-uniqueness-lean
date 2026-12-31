import Unified.Laplace30.OrderSpace
import Unified.Local16.StrongState
import Unified.DotTakeover.Group12.Order
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Second extension, now on the weak finite-measure space.
Use its existing Polish proof and its actual measurable space. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open SHEUnified.Group12
attribute [local instance] Theory15.stateBorel Local16.Strong.Stamp.state_polish

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Apply the general order theorem without importing the aggregate project entry. -/
def downTest (f : State → ℝ) :=
  Order.downTest (fun y x : State => y.toMeasure ≤ x.toMeasure) f

private theorem weak_separating :
    Order.Separates (fun y x : State => y.toMeasure ≤ x.toMeasure) := by
  intro x y h
  have miss : ¬ ∀ g : ℝ →ᵇ ℝ, (∀ t, 0 ≤ g t) →
      (∫ t, g t ∂y.toMeasure) ≤ ∫ t, g t ∂x.toMeasure :=
    fun all => h (SHEClosed.Actual.Tight.Series.measure_order_test all)
  push Not at miss
  obtain ⟨g,pg,gap⟩ := miss
  exact ⟨obs g, FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g,
    fun _ _ le => integral_mono_measure le (ae_of_all _ pg) (g.integrable _),gap⟩

def weightedLower (P : Measure Ω) (Y : Ω → State) (W : Ω → ℝ) : Measure State :=
  (P.withDensity (fun ω => ENNReal.ofReal (W ω))).map Y

omit [IsProbabilityMeasure P] in
theorem weightedLower_integral {Y : Ω → State} {W : Ω → ℝ}
    (hY : Measurable Y) (hw : Measurable W) (hn : 0 ≤ᵐ[P] W)
    {g : State → ℝ} (hg : Measurable g) :
    (∫ η, g η ∂weightedLower P Y W) = ∫ ω, W ω * g (Y ω) ∂P := by
  unfold weightedLower
  rw [integral_map hY.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with ω h
  rw [ENNReal.toReal_ofReal h,smul_eq_mul]

/-- Extension in the decreasing observation of the original lower state. -/
theorem laplace_order_borel {Y : Ω → State} {W : Ω → ℝ} {C : ℝ}
    (hY : Measurable Y) (hw : Measurable W) (hn : 0 ≤ᵐ[P] W)
    (hi : Integrable W P) (hc : 0 ≤ C)
    (h : ∀ g : State → ℝ, Continuous g → (∀ η, 0 ≤ g η) → (∃ B, ∀ η, g η ≤ B) →
      downTest g → (∫ ω, W ω * g (Y ω) ∂P) ≤ C * ∫ ω, g (Y ω) ∂P)
    (g : State → ℝ) (mg : Measurable g) (ng : ∀ η, 0 ≤ g η)
    (bg : ∃ B, ∀ η, g η ≤ B) (dg : downTest g) :
    (∫ ω, W ω * g (Y ω) ∂P) ≤ C * ∫ ω, g (Y ω) ∂P := by
  let L := weightedLower P Y W
  let R := C.toNNReal • P.map Y
  let : IsFiniteMeasure L := by
    let := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    unfold L weightedLower
    infer_instance
  let : IsFiniteMeasure R := by unfold R; infer_instance
  have er (f : State → ℝ) (mf : Measurable f) :
      (∫ η, f η ∂R) = C * ∫ ω, f (Y ω) ∂P := by
    unfold R
    rw [integral_smul_nnreal_measure,NNReal.smul_def,Real.coe_toNNReal C hc,smul_eq_mul,
      integral_map hY.aemeasurable mf.aestronglyMeasurable]
  have test : ∀ f : State → ℝ, Continuous f → (∀ η, 0 ≤ f η) → (∃ B, ∀ η, f η ≤ B) →
      downTest f → (∫ η, f η ∂L) ≤ ∫ η, f η ∂R := by
    intro f cf nf bf df
    rw [er f cf.measurable]
    exact (weightedLower_integral hY hw hn cf.measurable).trans_le (h f cf nf bf df)
  rw [← weightedLower_integral hY hw hn mg,← er g mg]
  exact Order.decreasing_borel (L := L) (R := R) weak_separating test g mg ng bg dg


variable {X Y Z : Paths.Process Ω} {T : ℝ≥0} {μ ν : State}

/-- Signature of the real-valued half of L22's continuum_of_cells, with
the two observations expanded. -/
def ContinuousCorrelation (P : Measure Ω) (T : ℝ≥0) (ν : State)
    (X Y : Paths.Process Ω) : Prop :=
  ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
  ∀ ψ : State →ᵇ ℝ, (∀ η, 0 ≤ ψ η) → downTest ψ →
  (∫ ω, (obs g (X T ω) - obs g (Y T ω)) * ψ (Y T ω) ∂P) ≤
    heatValue T ν g * ∫ ω, ψ (Y T ω) ∂P

def BorelCorrelation (P : Measure Ω) (T : ℝ≥0) (ν : State)
    (X Y : Paths.Process Ω) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∃ C, ∀ x, g x ≤ C) →
  ∀ ψ : State → ℝ, Measurable ψ → (∀ η, 0 ≤ ψ η) → (∃ C, ∀ η, ψ η ≤ C) →
    downTest ψ →
    Integrable (fun ω => obs g (Local16.gapState X Y T ω) * ψ (Y T ω)) P ∧
    (∫ ω, obs g (Local16.gapState X Y T ω) * ψ (Y T ω) ∂P) ≤
      heatValue T ν g * ∫ ω, ψ (Y T ω) ∂P

theorem all_borel {F : Filtration ℝ≥0 m} [F.IsComplete P] (ht : 0 < T)
    (ha : Adapted F X) (hb : Adapted F Y)
    (hx : Local18.HeatLaw P (μ+ν) X) (hy : Local18.HeatLaw P μ Y)
    (hz : Local18.HeatLaw P ν Z)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    (h : ContinuousCorrelation P T ν X Y) : BorelCorrelation P T ν X Y := by
  have hY := heat_reads hy ht
  have hZ := heat_reads hz ht
  have hG := gap_reads ha hb ho (heat_reads hx ht) hY
  have mean {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
      (∫ ω, obs f (Z T ω) ∂P) = heatValue T ν f :=
    (Local18.borel_mean hz ht hf.measurable hf.nonneg hf.bound).2
  rintro g mg ng ⟨C,cg⟩ ψ mψ nψ bψ dψ
  have hg : Test g C := ⟨mg,ng,cg⟩
  have w : Weight (fun ω => ψ (Y T ω)) :=
    ⟨mψ.comp hY.meas,fun _ => nψ _,bψ.imp fun _ hc ω => hc (Y T ω)⟩
  refine ⟨w.mul (hG.int hg),?_⟩
  have nn : 0 ≤ heatValue T ν g := (mean hg) ▸ integral_nonneg (fun ω => hg.obs_nn (Z T ω))
  refine laplace_order_borel hY.meas (hg.obs_meas.comp hG.meas)
    (ae_of_all _ fun _ => hg.obs_nn _) (hG.int hg) nn ?_ ψ mψ nψ bψ dψ
  rintro f cf nf ⟨L,bf⟩ df
  let φ : State →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf L
    (fun η => (Real.norm_of_nonneg (nf η)).le.trans (bf η))
  have wf : Weight (fun ω => f (Y T ω)) :=
    ⟨cf.measurable.comp hY.meas,fun _ => nf _,L,fun _ => bf _⟩
  rw [← mean hg]
  refine spatial_borel hG hZ wf ?_ hg
  intro q hq
  rw [mean (Test.bcf q hq)]
  refine le_trans (le_of_eq ?_) (h q hq φ nf df)
  apply integral_congr_ae
  filter_upwards [gap_obs ho T (Test.bcf q hq)] with ω he
  exact congrArg (fun a : ℝ => a * f (Y T ω)) he

end Unified.Laplace30.DualOrder
