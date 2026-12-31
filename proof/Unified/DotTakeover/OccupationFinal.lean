import Unified.DotTakeover.OccupationActualGrid
import Unified.DotTakeover.OccupationRate
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def tailConstant {a b M : ℝ} (ha : 1≤a) (hb : 0≤b) (hM : 0<M) : ℝ :=
  Classical.choose (occupation_tail_rate ha hb hM)

theorem tailConstant_bound {a b M : ℝ} (ha : 1≤a) (hb : 0≤b) (hM : 0<M) :
    0 ≤ tailConstant ha hb hM ∧ ∀ {u : ℝ}, 0<u → u≤1 → ∀ {J : ℕ} {Δ q R0 : ℝ},
      Δ=(u^b)^(1/a) → (J:ℝ)*Δ ≤ tau u → q=R0*Real.sqrt u/4 → 8≤R0 →
      (J:ℝ)*(2*Real.exp (-(q^2)/(4*tau u))) ≤ tailConstant ha hb hM*u^M :=
  Classical.choose_spec (occupation_tail_rate ha hb hM)

theorem occupation_grid_rate {a b M : ℝ} (ha : 1≤a) (hb : 0≤b) (hM : 0<M)
    {u : ℝ} (hu : 0<u) (hu' : u≤1) {J : ℕ} (hJ : 0<J)
    {Δ q R0 : ℝ} (hΔ : Δ=(u^b)^(1/a)) (hJD : (J:ℝ)*Δ ≤ tau u)
    (hq : q=R0*Real.sqrt u/4) (hR : 8≤R0)
    {C C1 A W err : ℝ} (hW : 0≤W)
    (hgrid : A ≤ (1+Real.exp (C1+1)*C*(1+Real.log J))*W+
      J*(Real.exp (C1+1)*(2*Real.exp (-(q^2)/(4*tau u))))+err) :
    A ≤ (1+Real.exp (C1+1)*C)*(1+Real.log J)*W+
      Real.exp (C1+1)*tailConstant ha hb hM*u^M+err := by
  have htail := (tailConstant_bound ha hb hM).2 hu hu' hΔ hJD hq hR
  have ht := mul_le_mul_of_nonneg_left htail (Real.exp_nonneg (C1+1))
  have hl : 0≤ Real.log (J:ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
  have hw := mul_le_mul_of_nonneg_right hl hW
  nlinarith only [hgrid,ht,hw]

theorem white_occupation_original (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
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
    {a bstar M u C C1 e R0 ζ : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ bstar) (hM : 0 < M)
    (hu : 0 < u) (hu' : u≤1) (hΔ : (Δ:ℝ)=(u^bstar)^(1/a))
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hR0 : 8≤R0) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u) (hζ : 0 ≤ ζ) (x : ℝ)
    (G H : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hH : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (H j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | u^bstar < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/2)) w).toReal
    (∫ w, postHitReal J (fun i => G i∩H i) G S w ∂Q) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*(∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q)+
      Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ) := by
  intro Q S V
  have hη : 0 < u^bstar := Real.rpow_pos_of_pos hu _
  have hq : 0 < R0*Real.sqrt u/4 := by have := Real.sqrt_pos.mpr hu; positivity
  have hwin' : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (4*(R0*Real.sqrt u/4))) ≤ C1*u^bstar := by
    rw [show 4*(R0*Real.sqrt u/4) = R0*Real.sqrt u by ring]; exact hwin
  have h := white_occupation_grid b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hη hΔ hC hC1 he hq hD hζ x G H hG hH hwin' hShort hLarge
  rw [show 2*(R0*Real.sqrt u/4)=R0*Real.sqrt u/2 by ring] at h
  have hW : 0≤ (∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q) := by
    apply integral_nonneg
    intro w
    unfold firstWeightReal
    apply Finset.sum_nonneg
    intro j hj
    exact indicator_nonneg (fun w _ => ENNReal.toReal_nonneg) _
  exact occupation_grid_rate ha hb hM hu hu' hJ hΔ hD rfl hR0 hW h

theorem marked_occupation_original (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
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
    {a bstar M u C C1 e R0 ζ : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ bstar) (hM : 0 < M)
    (hu : 0 < u) (hu' : u≤1) (hΔ : (Δ:ℝ)=(u^bstar)^(1/a))
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hR0 : 8≤R0) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u) (hζ : 0 ≤ ζ) (x : ℝ)
    (G H : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hH : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (H j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | u^bstar < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/2)) w).toReal
    (∫ w, postHitReal J (fun i => G i∩H i) G S w ∂Q) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*(∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q)+
      Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ) := by
  intro Q S V
  have hη : 0 < u^bstar := Real.rpow_pos_of_pos hu _
  have hq : 0 < R0*Real.sqrt u/4 := by have := Real.sqrt_pos.mpr hu; positivity
  have hwin' : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (4*(R0*Real.sqrt u/4))) ≤ C1*u^bstar := by
    rw [show 4*(R0*Real.sqrt u/4) = R0*Real.sqrt u by ring]; exact hwin
  have h := marked_occupation_grid δ b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hη hΔ hC hC1 he hq hD hζ x G H hG hH hwin' hShort hLarge
  rw [show 2*(R0*Real.sqrt u/4)=R0*Real.sqrt u/2 by ring] at h
  have hW : 0≤ (∫ w, firstWeightReal J (fun i => G i∩H i) V w ∂Q) := by
    apply integral_nonneg
    intro w
    unfold firstWeightReal
    apply Finset.sum_nonneg
    intro j hj
    exact indicator_nonneg (fun w _ => ENNReal.toReal_nonneg) _
  exact occupation_grid_rate ha hb hM hu hu' hJ hΔ hD rfl hR0 hW h

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.white_occupation_original

#print axioms Unified.DotTakeover.Occupation.marked_occupation_original

