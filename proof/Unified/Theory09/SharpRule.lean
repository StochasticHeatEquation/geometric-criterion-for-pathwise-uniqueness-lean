import Unified.Theory09.BothSlots

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def shapeDiagonal (u : Paths.Field Ω) (d x : ℝ) (w : ℝ → ℝ) (p : Ω × ℝ) :=
  let z := weightedMass u w p
  z^2 * ∫ r, normalized d x z w (leftField u p) r ^ 2

variable [F.IsRightContinuous] [F.IsComplete P]

theorem restore_shape (H : Paths.PathData P F 2 μ X u) (ha : 0 < a) (hn : 0 < n)
    (T t : ℝ≥0) (hh : a ≤ h) (j k x d : ℝ) :
    let w := weight h k x
    diagonalMass u d x w =ᵐ[stopped P (shapeStop X u a j n T t)] shapeDiagonal u d x w := by
  intro w
  filter_upwards [(shape_coefficients H ha hh j k x hn T t).1] with p hp
  unfold diagonalMass shapeDiagonal
  rw [unnormalize hp.ne',← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_pow _ _ _)

/-- The diagonal from the distributional heat derivative and the
white-noise diagonal have different clocks and different signs. -/
theorem sharp_heat_rule (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc' : 0 < c) (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u a (2*γ) n T t
    let ν := stopped P σ
    let d := Real.sqrt (c/h)
    let w := weight h k x
    let R := regularHeat X h k x d l
    let D := diagonalMass u d x w
    let A := fun p : (Ω × ℝ) × ℝ => (w p.2)^2 * rate u (2*γ) p
    let G := sharpHeat h k x c l
    Integrable (finalPair X σ t G) P ∧ Integrable R ν ∧ Integrable D ν ∧
    Integrable A (ν.prod volume) ∧
    (∫ ω, finalPair X σ t G ω ∂P) - squarePair G μ =
      (∫ p, R p ∂ν) + (-2*l*(c/h)) * (∫ p, D p ∂ν) +
        2 * ∫ p, A p ∂ν.prod volume := by
  intro σ ν d w R D A G
  obtain ⟨hR,hD,hL⟩ := heat_identified S.paths (2*γ) ha n T t hh k x hc' hl hc hk hn hi hs
  obtain ⟨hY,_,_,hE⟩ := sharp_products S ha n T t hh k x c hl hc hk hn hi
  refine ⟨hY,hR,hD,?_,sub_eq_iff_eq_add.mp (tendsto_nhds_unique hE hL)⟩
  obtain ⟨_,_,B,hB,hb⟩ := weight_jet (ha.trans_le hh) k x
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => (w p.2)^2) :=
    ((weight_measurable (ha.trans_le hh) k x).comp measurable_snd).pow_const _
  refine Integrable.congr ((shape_clock S.paths ha (2*γ) n T t).mul_bdd (c := B^2)
    hm.aestronglyMeasurable ?_) (.of_forall fun _ => mul_comm ..)
  filter_upwards with p
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb p.2).1 _

theorem sharp_shape_rule (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (hm : 0 < n) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc' : 0 < c) (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u a (2*γ) n T t
    let ν := stopped P σ
    let d := Real.sqrt (c/h)
    let w := weight h k x
    let R := regularHeat X h k x d l
    let D := shapeDiagonal u d x w
    let A := fun p : (Ω × ℝ) × ℝ => (w p.2)^2 * rate u (2*γ) p
    let G := sharpHeat h k x c l
    Integrable (finalPair X σ t G) P ∧ Integrable R ν ∧ Integrable D ν ∧
    Integrable A (ν.prod volume) ∧
    (∫ ω, finalPair X σ t G ω ∂P) - squarePair G μ =
      (∫ p, R p ∂ν) + (-2*l*(c/h)) * (∫ p, D p ∂ν) +
        2 * ∫ p, A p ∂ν.prod volume := by
  intro σ ν d w R D A G
  have he := restore_shape S.paths ha hm T t hh (2*γ) k x d
  obtain ⟨hY,hR,hD,hA,hE⟩ := sharp_heat_rule S ha n T t hh k x hc' hl hc hk hn hi hs
  refine ⟨hY,hR,hD.congr he,hA,?_⟩
  erw [← integral_congr_ae he]
  exact hE

end Unified.Theory09
