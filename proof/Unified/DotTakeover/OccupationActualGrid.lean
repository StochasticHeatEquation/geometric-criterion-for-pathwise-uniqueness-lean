import Unified.DotTakeover.OccupationGrid
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def sampleTime (v0 Δ : ℝ≥0) (j : ℕ) : ℝ≥0 := v0+(j:ℝ≥0)*Δ

theorem sampleTime_mono (v0 Δ : ℝ≥0) : Monotone (sampleTime v0 Δ) := by
  intro j l hj
  unfold sampleTime
  gcongr <;> exact_mod_cast hj

theorem sampleTime_lag (v0 Δ : ℝ≥0) {j l : ℕ} (h : j≤l) :
    sampleTime v0 Δ l = sampleTime v0 Δ j+((l-j:ℕ):ℝ≥0)*Δ := by
  unfold sampleTime
  have h' : (l:ℝ≥0) = (j:ℝ≥0)+((l-j:ℕ):ℝ≥0) := by exact_mod_cast (Nat.add_sub_of_le h).symm
  rw [h']
  ring

theorem white_occupation_grid (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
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
    (v0 Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J) (hT : sampleTime v0 Δ J ≤ T)
    {a η C C1 D e q ζ : ℝ} (ha : 1 ≤ a) (hη : 0 < η)
    (hΔ : (Δ:ℝ)=η^(1/a)) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hq : 0 < q) (hD : (J:ℝ)*(Δ:ℝ) ≤ D) (hζ : 0 ≤ ζ) (x : ℝ)
    (G H : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hH : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (H j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (4*q)) ≤ C1*η)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) η (Metric.ball x q) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | η < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x q) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (2*q)) w).toReal
    (∫ w, postHitReal J (fun i => G i∩H i) G S w ∂Q) ≤
      (1+Real.exp (C1+1)*C*(1+Real.log J))*(∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q)+
      J*(Real.exp (C1+1)*(2*Real.exp (-(q^2)/(4*D))))+(J:ℝ)^2*(Real.exp (C1+1)*η*e*m0⁻¹+ζ) := by
  intro Q S V
  have hC' : 0 ≤ Real.exp (C1+1)*C := mul_nonneg (Real.exp_nonneg _) hC
  have hR : 0 ≤ Real.exp (C1+1)*(2*Real.exp (-(q^2)/(4*D))) := by positivity
  have hE : 0 ≤ Real.exp (C1+1)*η*e*m0⁻¹+ζ := by positivity
  apply grid_bound solX.data.adapted solY.data.adapted ho J hJ _ (sampleTime_mono v0 Δ)
    G H hG hH measurableSet_ball measurableSet_ball (Metric.ball_subset_ball (by linarith)) ha hη hΔ hC' hR hE
  intro j l hj hl
  let d := ((l-j:ℕ):ℝ≥0)*Δ
  have hpos : 0 < Δ := NNReal.coe_pos.mp (hΔ.symm ▸ Real.rpow_pos_of_pos hη _)
  have hd : 0 < d := mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hj) hpos
  have hv : sampleTime v0 Δ l = sampleTime v0 Δ j+d := sampleTime_lag v0 Δ hj.le
  have ht : sampleTime v0 Δ j+d ≤ T := by rw [← hv]; exact (sampleTime_mono v0 Δ hl.le).trans hT
  have hdD : (d:ℝ) ≤ D := by
    change (↑(l-j):ℝ)*(Δ:ℝ) ≤ D
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le l j).trans hl.le) Δ.coe_nonneg).trans hD
  have hHcut := firstSlice_meas (sampleTime_mono v0 Δ) (fun i => (hG i).inter (hH i)) j
  have hL := white_lag b hγ huQ solX solY hm0 ho mart (sampleTime v0 Δ j) d hd ht
    hη hC hC1 he hq hdD x hHcut (hv ▸ hG l) (hv ▸ hwin l hl)
    (hShort (l-j) (Nat.sub_pos_of_lt hj) ((Nat.sub_le l j).trans hl.le))
  rw [← hv] at hL
  have hLarge' := hLarge l hl
  rw [show (d:ℝ)=((l-j:ℕ):ℝ)*(Δ:ℝ) from rfl] at hL
  nlinarith only [hL,hLarge']

theorem marked_occupation_grid (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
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
    (v0 Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J) (hT : sampleTime v0 Δ J ≤ T)
    {a η C C1 D e q ζ : ℝ} (ha : 1 ≤ a) (hη : 0 < η)
    (hΔ : (Δ:ℝ)=η^(1/a)) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hq : 0 < q) (hD : (J:ℝ)*(Δ:ℝ) ≤ D) (hζ : 0 ≤ ζ) (x : ℝ)
    (G H : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hH : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (H j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (4*q)) ≤ C1*η)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) η (Metric.ball x q) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | η < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x q) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (2*q)) w).toReal
    (∫ w, postHitReal J (fun i => G i∩H i) G S w ∂Q) ≤
      (1+Real.exp (C1+1)*C*(1+Real.log J))*(∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q)+
      J*(Real.exp (C1+1)*(2*Real.exp (-(q^2)/(4*D))))+(J:ℝ)^2*(Real.exp (C1+1)*η*e*m0⁻¹+ζ) := by
  intro Q S V
  have hC' : 0 ≤ Real.exp (C1+1)*C := mul_nonneg (Real.exp_nonneg _) hC
  have hR : 0 ≤ Real.exp (C1+1)*(2*Real.exp (-(q^2)/(4*D))) := by positivity
  have hE : 0 ≤ Real.exp (C1+1)*η*e*m0⁻¹+ζ := by positivity
  apply grid_bound solX.data.adapted solY.data.adapted ho J hJ _ (sampleTime_mono v0 Δ)
    G H hG hH measurableSet_ball measurableSet_ball (Metric.ball_subset_ball (by linarith)) ha hη hΔ hC' hR hE
  intro j l hj hl
  let d := ((l-j:ℕ):ℝ≥0)*Δ
  have hpos : 0 < Δ := NNReal.coe_pos.mp (hΔ.symm ▸ Real.rpow_pos_of_pos hη _)
  have hd : 0 < d := mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hj) hpos
  have hv : sampleTime v0 Δ l = sampleTime v0 Δ j+d := sampleTime_lag v0 Δ hj.le
  have ht : sampleTime v0 Δ j+d ≤ T := by rw [← hv]; exact (sampleTime_mono v0 Δ hl.le).trans hT
  have hdD : (d:ℝ) ≤ D := by
    change (↑(l-j):ℝ)*(Δ:ℝ) ≤ D
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le l j).trans hl.le) Δ.coe_nonneg).trans hD
  have hHcut := firstSlice_meas (sampleTime_mono v0 Δ) (fun i => (hG i).inter (hH i)) j
  have hL := marked_lag δ b hγ huQ solX solY hm0 ho mart (sampleTime v0 Δ j) d hd ht
    hη hC hC1 he hq hdD x hHcut (hv ▸ hG l) (hv ▸ hwin l hl)
    (hShort (l-j) (Nat.sub_pos_of_lt hj) ((Nat.sub_le l j).trans hl.le))
  rw [← hv] at hL
  have hLarge' := hLarge l hl
  rw [show (d:ℝ)=((l-j:ℕ):ℝ)*(Δ:ℝ) from rfl] at hL
  nlinarith only [hL,hLarge']

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.white_occupation_grid

#print axioms Unified.DotTakeover.Occupation.marked_occupation_grid

