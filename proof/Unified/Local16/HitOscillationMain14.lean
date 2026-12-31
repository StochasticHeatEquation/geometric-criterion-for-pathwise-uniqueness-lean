import Unified.Local16.HitOscillationWeight14
import Unified.Local16.HitOscillationSplit14
import Unified.Local16.HitOscillationAbsorb14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω} {r T U : ℝ≥0}
    {d η τ massExp C0 C1 A0 q R x : ℝ}

theorem hit_oscillation_bound
    (hx : Adapted F X) (hy : Adapted F Y)
    (hX : RegularizedBounds.Heat P F μ X u) (hY : RegularizedBounds.Heat P F ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (hQ : IsProbabilityMeasure (Bias.law P (ratio X Y d) U))
    (hpos : ∀ᵐ ω ∂Bias.law P (ratio X Y d) U, ∀ t ∈ Icc r T, 0 < ratio X Y d t ω)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvr : ∀ i, r ≤ v i) (hvt : ∀ i, v i < T) (hT : T ≤ U)
    (hq : 0 < q) (hR : 8 ≤ R) (hshort : ∀ i, (T:ℝ)-v i ≤ 2*q)
    (hτ : 0 < τ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hA : 4*(C0+2*C1) ≤ A0)
    (hThreshold : ∀ i ω, ω ∈ first H i →
      ENNReal.ofReal (A0*η*τ^(-massExp)) ≤
        normalized X Y (v i) (testOne (Metric.ball x (R*Real.sqrt q/2))) ω)
    {misc lowErr badErr : ℝ≥0∞} (hmisc : misc ≠ ∞)
    (hLow : let Q := Bias.law P (ratio X Y d) U
      let B := Metric.ball x (3*R*Real.sqrt q/4)
      (∫⁻ ω in hit H ∩ low X T B (η^2), normalized X Y T (testOne B) ω ∂Q) ≤
        ENNReal.ofReal (C0*η^2*τ^(-massExp))*Q (hit H)+lowErr)
    (hBad : Bias.law P (ratio X Y d) U {ω | ∃ t ≤ U, η < massDifference X Y ω t} ≤ badErr)
    (hTail : ∀ i A, MeasurableSet[F (v i)] A → A ⊆ first H i ∩ goodMass X Y (v i) η →
      P (A ∩ (low X T (Metric.ball x (3*R*Real.sqrt q/4)) (η^2))ᶜ) ≤
        (ENNReal.ofReal (C1*η*τ^(-massExp))+misc)*P A) :
    let Q := Bias.law P (ratio X Y d) U
    let W := fun i => normalized X Y (v i) (testOne (Metric.ball x (R*Real.sqrt q/2)))
    (∫⁻ ω, hitWeight H W ω ∂Q) ≤
      4*(∫⁻ ω in oscLog (ratio X Y d) r T,
          normalized X Y T (testOne (Metric.ball x (3*R*Real.sqrt q/4))) ω ∂Q) +
      8*misc + 4*lowErr + 4*badErr := by
  let Q := Bias.law P (ratio X Y d) U
  let B0 := Metric.ball x (R*Real.sqrt q/2)
  let B1 := Metric.ball x (3*R*Real.sqrt q/4)
  let W := fun i => normalized X Y (v i) (testOne B0)
  let V := normalized X Y T (testOne B1)
  let O := oscGrid (ratio X Y d) v T
  let K := ENNReal.ofReal (A0*η*τ^(-massExp))
  let L := ENNReal.ofReal (C0*η^2*τ^(-massExp))
  let J := ENNReal.ofReal (C1*η*τ^(-massExp))
  let Wexp := ∫⁻ ω, hitWeight H W ω ∂Q
  let Oexp := ∫⁻ ω in O, V ω ∂Q
  haveI : IsProbabilityMeasure Q := hQ
  have hf (i : Fin n) : MeasurableSet (first H i) := F.le _ _ (first_meas hv hH i)
  have hb0 : MeasurableSet B0 := Metric.isOpen_ball.measurableSet
  have hb1 : MeasurableSet B1 := Metric.isOpen_ball.measurableSet
  have hmW (i : Fin n) : Measurable (W i) :=
    (norm_meas hx hy ho (s:=v i) (measurable_const.indicator hb0)).mono (F.le _) le_rfl
  have hWone : ∀ ω, hitWeight H W ω ≤ 1 :=
    hitWeight_le_one W (fun i ω => norm_one_le X Y (v i) B0 hb0 ω)
  have hWfin : Wexp ≠ ∞ := ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞) ≠ ∞)
    ((lintegral_mono hWone).trans_eq (by simp))
  have hQone : Q (hit H) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hK : K*Q (hit H) ≤ Wexp := hitWeight_threshold hf W hmW hThreshold
  have hp : J+misc ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hmisc⟩
  have hhalf : (1/2:ℝ≥0∞)*Wexp ≤ ∫⁻ ω in hit H, V ω ∂Q :=
    hit_retention_aggregate hx hy hX hY ho hd hm hv hH hvt hT hq hR hshort x
  have hSplit : (∫⁻ ω in hit H, V ω ∂Q) ≤
      Oexp+L*Q (hit H)+lowErr+badErr+(2*(J+misc))*Q (hit H) :=
    hit_terminal_split hx hy ho hd hm hv hH (fun i => (hvt i).le) hT hb1 hp
      hLow hBad hTail
  have hLead : L+2*J ≤ (1/4:ℝ≥0∞)*K :=
    leading_coeff_le hA hC0 hC1 hη0 hη1 (Real.rpow_nonneg hτ.le _)
  have hfinal := absorb_hit_cost hWfin hQone hK hLead (hhalf.trans hSplit)
  have hsub : O ≤ᵐ[Q] oscLog (ratio X Y d) r T :=
    oscGrid_subset Q (fun i => ⟨hvr i,(hvt i).le⟩) hpos
  have hO : Oexp ≤ ∫⁻ ω in oscLog (ratio X Y d) r T, V ω ∂Q :=
    lintegral_mono' (Measure.restrict_mono_ae hsub) le_rfl
  change Wexp ≤ _
  exact hfinal.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_right hO _) le_rfl) le_rfl) le_rfl)

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.hit_oscillation_bound
