import Unified.Theory09.SlotPass

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def regularHeat (X : Paths.Process Ω) (h k x d l : ℝ) (p : Ω × ℝ) :=
  (1/2:ℝ) * (regularSlot X (weight h k x) d l p + regularSlot X (weight h k x) (-d) l p)

theorem cusp_transpose (h k x c l : ℝ) (φ : ℝ → ℝ) (η : ℝ) :
    transposeK (cuspHeat h k x c l φ η) =
    gapPair (weights (weight h k x)) (-Real.sqrt (c/h)) (smoothCusp l (dilate φ η)) := by
  funext y z
  simp only [transposeK,cuspHeat,weightedKernel,gapPair,weights,neg_mul,← mul_neg,
    neg_sub,mul_comm (weight h k x z)]

omit m in
theorem slots_sum (X : Paths.Process Ω) (u : Paths.Field Ω) (hh : 0 < h)
    (k x : ℝ) (hc : 0 < c) (l : ℝ) (p : Ω × ℝ) :
    let d := Real.sqrt (c/h)
    slotRate X u h k x d d l p + slotRate X u h k x (-d) d l p =
      regularHeat X h k x d l p +
        (-2*l*(c/h)) * diagonalMass u d x (weight h k x) p := by
  intro d
  have he : d^2 = c/h := Real.sq_sqrt (by positivity)
  unfold slotRate regularHeat
  rw [neg_sq,he]
  ring

variable [F.IsRightContinuous] [F.IsComplete P]

theorem both_heat_slots (H : Paths.PathData P F 2 μ X u) (j : ℝ)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc' : 0 < c) (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let ν := stopped P (shapeStop X u a j n T t)
    let d := Real.sqrt (c/h)
    let K := cuspHeat h k x c l φ
    passes ν (fun η => preHeat X (K η)) (slotRate X u h k x d d l) ∧
    passes ν (fun η => preHeat X (transposeK (K η))) (slotRate X u h k x (-d) d l) := by
  intro ν d K
  have hp := ha.trans_le hh
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hc' hp)
  refine ⟨signed_slot_pass H ha j n T t hp k x hd (.inl rfl) hl hc hk hn hi hs,?_⟩
  simp only [K,cusp_transpose]
  exact signed_slot_pass H ha j n T t hp k x hd (.inr rfl) hl hc hk hn hi hs

/-- Independent identification of the two heat terms before using any
Gaussian equation or endpoint identity. -/
theorem heat_identified (H : Paths.PathData P F 2 μ X u) (j : ℝ)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc' : 0 < c) (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u a j n T t
    let ν := stopped P σ
    let d := Real.sqrt (c/h)
    let R := regularHeat X h k x d l
    let D := diagonalMass u d x (weight h k x)
    Integrable R ν ∧ Integrable D ν ∧
    Tendsto (fun η => heatMean P X σ (cuspHeat h k x c l φ η)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ p, R p ∂ν) + (-2*l*(c/h)) * ∫ p, D p ∂ν)) := by
  intro σ ν d R D
  have hp := ha.trans_le hh
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hc' hp)
  obtain ⟨h₁,h₂⟩ := both_heat_slots H j ha n T t hh k x hc' hl hc hk hn hi hs
  have hD : Integrable D ν :=
    (bump_passes H ha j n T t hp k x hd (.inl rfl) hc hk hn hi).1.2.1
  have he (p : Ω × ℝ) : slotRate X u h k x d d l p + slotRate X u h k x (-d) d l p =
      R p + (-2*l*(c/h))*D p := slots_sum X u hp k x hc' l p
  have hR : Integrable R ν := by
    refine ((h₁.2.1.add h₂.2.1).sub (hD.const_mul (-2*l*(c/h)))).congr ?_
    filter_upwards with p
    exact sub_eq_iff_eq_add.mpr (he p)
  refine ⟨hR,hD,?_⟩
  have hmean : (∫ p, slotRate X u h k x d d l p ∂ν) +
      (∫ p, slotRate X u h k x (-d) d l p ∂ν) =
      (∫ p, R p ∂ν) + (-2*l*(c/h)) * ∫ p, D p ∂ν := by
    rw [← integral_add h₁.2.1 h₂.2.1,← integral_const_mul,← integral_add hR (hD.const_mul _)]
    exact integral_congr_ae (.of_forall he)
  rw [← hmean]
  exact h₁.2.2.add h₂.2.2

end Unified.Theory09
