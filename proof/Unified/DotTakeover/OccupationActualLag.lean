import Unified.DotTakeover.OccupationLag
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem white_lag (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {K : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : WhitePath W b.scheme γ μ X ux) (solY : WhitePath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (r d : ℝ≥0) (hd : 0 < d) (hT : r+d ≤ T)
    {η C C1 D a e q : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hq : 0 < q) (hD : (d:ℝ) ≤ D) (x : ℝ)
    {H G : Set Ω} (hH : MeasurableSet[F r] H) (hG : MeasurableSet[F (r+d)] G)
    (hwin : ∀ᵐ w ∂P, w∈G → obs (Y (r+d) w) (Metric.ball x (4*q)) ≤ C1*η)
    (hShort : ShortLaplace K d η (Metric.ball x q) a C e) :
    let Q := Bias.law P (ratio X Y m0) T
    (∫ w in H∩G, (piMass X Y (r+d) (Metric.ball x q) w).toReal ∂Q) ≤
      Real.exp (C1+1)*(η*C*(d:ℝ)^(-a)*(∫ w in H, (piMass X Y r (Metric.ball x (2*q)) w).toReal ∂Q)+
      η*e*m0⁻¹ + (2*Real.exp (-(q^2)/(4*D)))*Q.real H) +
      Q.real {w | η < obs (gapState X Y (r+d) w) univ} := by
  intro Q
  have hx := solX.data.adapted
  have hy := solY.data.adapted
  have hsubset : Metric.ball x q ⊆ Metric.ball x (4*q) := Metric.ball_subset_ball (by linarith)
  have hCut := split_cut_small hm0 hx hy ho mart (T:=T) (show r≤r+d from le_self_add)
    hT hη hC1 measurableSet_ball measurableSet_ball hsubset hH hG hwin
  have hX := EarlyWindow.white_conditional_terminal b hγ solX K huQ (laplace η (Metric.ball x q))
    (laplace_meas _ measurableSet_ball) (laplace_bounds hη _) r d
  have hY := EarlyWindow.white_conditional_terminal b hγ solY K huQ (laplace η (Metric.ball x q))
    (laplace_meas _ measurableSet_ball) (laplace_bounds hη _) r d
  have hR := integrated_restart_bound hm0 hx hy ho mart K r d hT hη hC he x hH hX hY
    (white_split_laplace b hγ huQ hd hη x hq hD hC he hShort)
  have h1 := mul_le_mul_of_nonneg_left hR (Real.exp_nonneg (C1+1))
  exact hCut.trans (by nlinarith only [h1])

theorem marked_lag (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {K : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : Stable.MarkedPRM δ P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : MarkedPath W b.scheme γ μ X ux) (solY : MarkedPath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (r d : ℝ≥0) (hd : 0 < d) (hT : r+d ≤ T)
    {η C C1 D a e q : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hq : 0 < q) (hD : (d:ℝ) ≤ D) (x : ℝ)
    {H G : Set Ω} (hH : MeasurableSet[F r] H) (hG : MeasurableSet[F (r+d)] G)
    (hwin : ∀ᵐ w ∂P, w∈G → obs (Y (r+d) w) (Metric.ball x (4*q)) ≤ C1*η)
    (hShort : ShortLaplace K d η (Metric.ball x q) a C e) :
    let Q := Bias.law P (ratio X Y m0) T
    (∫ w in H∩G, (piMass X Y (r+d) (Metric.ball x q) w).toReal ∂Q) ≤
      Real.exp (C1+1)*(η*C*(d:ℝ)^(-a)*(∫ w in H, (piMass X Y r (Metric.ball x (2*q)) w).toReal ∂Q)+
      η*e*m0⁻¹ + (2*Real.exp (-(q^2)/(4*D)))*Q.real H) +
      Q.real {w | η < obs (gapState X Y (r+d) w) univ} := by
  intro Q
  have hx := solX.data.adapted
  have hy := solY.data.adapted
  have hsubset : Metric.ball x q ⊆ Metric.ball x (4*q) := Metric.ball_subset_ball (by linarith)
  have hCut := split_cut_small hm0 hx hy ho mart (T:=T) (show r≤r+d from le_self_add)
    hT hη hC1 measurableSet_ball measurableSet_ball hsubset hH hG hwin
  have hX := EarlyWindow.marked_conditional_terminal δ b hγ solX K huQ (laplace η (Metric.ball x q))
    (laplace_meas _ measurableSet_ball) (laplace_bounds hη _) r d
  have hY := EarlyWindow.marked_conditional_terminal δ b hγ solY K huQ (laplace η (Metric.ball x q))
    (laplace_meas _ measurableSet_ball) (laplace_bounds hη _) r d
  have hR := integrated_restart_bound hm0 hx hy ho mart K r d hT hη hC he x hH hX hY
    (marked_split_laplace δ b hγ huQ hd hη x hq hD hC he hShort)
  have h1 := mul_le_mul_of_nonneg_left hR (Real.exp_nonneg (C1+1))
  exact hCut.trans (by nlinarith only [h1])

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.white_lag

#print axioms Unified.DotTakeover.Occupation.marked_lag

