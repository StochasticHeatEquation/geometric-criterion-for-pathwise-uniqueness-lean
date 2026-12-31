import Unified.Theory09.SlotParts

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def pairRead (X : Paths.Process Ω) (K : ℝ → ℝ → ℝ) (p : Ω × ℝ) :=
  squarePair K (preState X p)

def passes (Q : Measure (Ω × ℝ)) (R : ℝ → Ω × ℝ → ℝ) (G : Ω × ℝ → ℝ) : Prop :=
  (∀ η, 0 < η → Integrable (R η) Q) ∧ Integrable G Q ∧
    Tendsto (fun η => ∫ p, R η p ∂Q) (𝓝[>] (0:ℝ)) (𝓝 (∫ p, G p ∂Q))

theorem smooth_bounds (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hη : 0 < η) :
    Continuous (smoothCusp l (dilate φ η)) ∧ Continuous (slope l (dilate φ η)) ∧
    (∀ r, |smoothCusp l (dilate φ η) r| ≤ 1) ∧ (∀ r, |slope l (dilate φ η) r| ≤ l) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dilate_data hc hk hn hi hη
  exact ⟨continuous_iff_continuousAt.mpr (fun r => (cusp_deriv l h₁ h₂ r).continuousAt),
    continuous_iff_continuousAt.mpr (fun r => (cusp_second l h₁ h₂ r).continuousAt),
    cusp_unit l h₁ h₂ hl h₃ h₄,slope_bound h₁ h₂ h₃ h₄ hl⟩

variable [F.IsRightContinuous] [F.IsComplete P]

theorem gap_passes (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) {U : ℝ → ℝ → ℝ} (hu : boundedKernel U B)
    {b : ℝ} (hb : b ≠ 0) {G : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable G) (hg : ∀ r, |G r| ≤ C)
    (hr : ∀ η, 0 < η → Continuous (R η) ∧ ∀ r, |R η r| ≤ C)
    (ht : ∀ r, r ≠ 0 → Tendsto (fun η => R η r) (𝓝[>] (0:ℝ)) (𝓝 (G r))) :
    passes (stopped P (shapeStop X u a j n T t)) (fun η => pairRead X (gapPair U b (R η)))
      (pairRead X (gapPair U b G)) := by
  have hd (η) (he : 0 < η) := gap_bounded hu b (hr η he).1.measurable (hr η he).2
  refine ⟨fun η he => (stopped_kernel H ha j n T t (hd η he)).1,
    (stopped_kernel H ha j n T t (gap_bounded hu b hm hg)).1,
    stopped_kernel_limit H ha j n T t hd ?_⟩
  exact fun y z hy => (ht _ (mul_ne_zero hb (sub_ne_zero.mpr hy))).const_mul _

theorem ordinary_passes (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hh : 0 < h) (k x : ℝ) {b : ℝ} (hb : b ≠ 0)
    (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    let U := ordinary (weight h k x) b l
    passes (stopped P (shapeStop X u a j n T t))
      (fun η => pairRead X (gapPair U b (smoothCusp l (dilate φ η))))
      (pairRead X (gapPair U b (cuspValue l))) := by
  obtain ⟨_,_,_,_,hu,_⟩ := jet_bounds hh k x b l
  refine gap_passes H ha j n T t hu hb (C := 1) (by unfold cuspValue; fun_prop)
    ?_ (fun η he => ⟨(smooth_bounds hl hc hk hn hi he).1,
      (smooth_bounds hl hc hk hn hi he).2.2.1⟩) (fun r _ => smooth_limit hc hk hn hi hl r)
  intro r
  rw [cuspValue,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _)

theorem mixed_passes (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hh : 0 < h) (k x : ℝ) {b : ℝ} (hb : b ≠ 0)
    (hl : 0 ≤ l) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let U := mixed (weight h k x) b
    passes (stopped P (shapeStop X u a j n T t))
      (fun η => pairRead X (gapPair U b (slope l (dilate φ η))))
      (pairRead X (gapPair U b (cuspSlope l))) := by
  obtain ⟨_,_,_,_,_,hu⟩ := jet_bounds hh k x b l
  have ht (r : ℝ) (hr : r ≠ 0) : Tendsto (fun η => slope l (dilate φ η) r)
      (𝓝[>] (0:ℝ)) (𝓝 (cuspSlope l r)) := by
    refine ((slope_limit hc hk hn hi hs hl r).div_const r).congr' ?_
    exact .of_forall fun η => mul_div_cancel_left₀ _ hr
  refine gap_passes H ha j n T t hu hb (C := l) (by unfold cuspSlope; fun_prop)
    ?_ (fun η he => ⟨(smooth_bounds hl hc hk hn hi he).2.1,
      (smooth_bounds hl hc hk hn hi he).2.2.2⟩) ht
  intro r
  by_cases hr : r = 0
  · simpa [cuspSlope,hr] using hl
  apply le_of_tendsto (ht r hr).abs
  filter_upwards [self_mem_nhdsWithin] with η he
  exact (smooth_bounds hl hc hk hn hi he).2.2.2 _

end Unified.Theory09
