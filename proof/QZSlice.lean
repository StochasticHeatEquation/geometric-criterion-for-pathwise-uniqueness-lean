import QZZoom
import MissControl

/-! Two extra powers of the same ordinary spectral estimate control the
weighted mass off a compact box. All starting constants precede the choice
of sample space. No spatial support condition enters the statement. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open Theory14 (BoundarySolution boundary_zoom_read)
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ k ρ D p a A C : ℝ} {μ : FM}

def PriceAt (K : Law) (k ρ D p : ℝ) : Prop :=
  ∃ A, 0 ≤ A ∧ unitWeight K k ρ D p A

/-- Time is only bounded below. This form keeps the actual ratio h/T. -/
def RatioWindow (K : Law) (α γ : ℝ) (μ : FM) (ρ a C : ℝ) (W : FM → ℝ) : Prop :=
  ∀ (Ω : Type v) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete Q]
    (X : Paths.Process Ω) (u : Paths.Field Ω),
    BoundarySolution Q F K α γ μ X u →
    ∀ T : ℝ, a ≤ T → ∀ h : ℝ, 0 < h → h ≤ T → ∀ x : ℝ,
      Integrable (atZoom W X (powerIndex α γ) h T x) Q ∧
      (∫ ω, atZoom W X (powerIndex α γ) h T x ω ∂Q) ≤ C * (h/T)^ρ

theorem start_power_uniform (μ : FM) (x : ℝ) {T : ℝ} (hk : 1/2 ≤ k)
    (ha : 0 < a) (ht : a ≤ T) (hd : 0 < D) (hp : 0 ≤ p) :
    powerWeight D p (focus T k x μ) ≤ startBound μ k a D p := by
  have b := startPowerBound μ k x (ha.trans_le ht) hd hp
  have t : T ^ (-k - 1/2) ≤ a ^ (-k - 1/2) :=
    Real.rpow_le_rpow_of_nonpos ha ht (by linarith)
  exact b.trans (Real.rpow_le_rpow (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (ha.le.trans ht) _) measureReal_nonneg)
    (heatKernel_nonneg _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t measureReal_nonneg)
      (heatKernel_nonneg _ _)) hp)

theorem price_to_ratio (hm : μ ≠ 0) (ha : 0 < a) (hk : 1/2 ≤ powerIndex α γ)
    (hd : 0 < D) (hp : p ∈ Icc (0:ℝ) 1) (price : PriceAt K (powerIndex α γ) ρ D p) :
    ∃ C, 0 < C ∧ RatioWindow.{v} K α γ μ ρ a C (powerWeight D p) := by
  let k := powerIndex α γ
  obtain ⟨A,hA,read⟩ := price
  have sb (d l : ℝ) : 0 ≤ startBound μ k a d l :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
      measureReal_nonneg) (heatKernel_nonneg _ _)) _
  let M := A * (startBound μ k a 128 (1/4) + startBound μ k a D p)
  have pm : 0 ≤ M := mul_nonneg hA (add_nonneg (sb _ _) (sb _ _))
  refine ⟨M+1,by positivity,?_⟩
  intro Ω m Q pr F rc cp X u sol T hT h hh le x
  have ht := ha.trans_le hT
  have s := div_pos hh ht
  obtain ⟨hx,z,_⟩ := sol.data hm ht
  refine ⟨weightObservation hx.1.adapted hx.1.initial hx.2.2.2 hd hp hh k T x,?_⟩
  rw [boundary_zoom_read hx z (weightMeas hd p) hh le x]
  have init := add_le_add (Theory05.zoom_start_le μ x hk ha hT (by norm_num : (0:ℝ)<128))
    (start_power_uniform μ x hk ha hT hd hp.1)
  apply (read _ s ((div_le_one ht).mpr le) _).trans
  refine (mul_le_mul_of_nonneg_left init (mul_nonneg hA (Real.rpow_nonneg s.le _))).trans ?_
  calc
    _ = M * (h/T)^ρ := by dsimp only [M,k]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem ratio_to_zoom (hr : 0 < ρ) (ha : 0 < a) (hc : 0 < C)
    (w : RatioWindow.{v} K α γ μ ρ a C (powerWeight D (1/4))) (b : ℝ) :
    Theory05.ZoomWindow.{v} K α γ μ ρ D a b (C/a^ρ) := by
  intro Ω m Q pr F rc cp X u sol T hT h hh le x
  obtain ⟨i,d⟩ := w Ω Q F X u sol T hT.1 h hh le x
  refine ⟨i,d.trans ?_⟩
  have m := Real.rpow_le_rpow (div_pos hh (ha.trans_le hT.1)).le
    (div_le_div_of_nonneg_left hh.le ha hT.1) hr.le
  refine (mul_le_mul_of_nonneg_left m hc.le).trans_eq ?_
  rw [Real.div_rpow hh.le ha.le]
  ring

def MissPrices (K : Law) (k ρ : ℝ) : Prop :=
  PriceAt K k ρ 256 (254/1020) ∧ PriceAt K k ρ 128 (1/2)

theorem miss_ratio (hm : μ ≠ 0) (ha : 0 < a) (hk : 1/2 ≤ powerIndex α γ)
    (pr : MissPrices K (powerIndex α γ) ρ) :
    ∃ C, 0 < C ∧ RatioWindow.{v} K α γ μ ρ a C missWeight := by
  obtain ⟨U,hu,u⟩ := price_to_ratio.{v} hm ha hk (by norm_num) (by norm_num [mem_Icc]) pr.1
  obtain ⟨V,hv,v⟩ := price_to_ratio.{v} hm ha hk (by norm_num) (by norm_num [mem_Icc]) pr.2
  refine ⟨U+V,add_pos hu hv,?_⟩
  intro Ω m Q qp F rc cp X f sol T ht h hh le x
  obtain ⟨iu,bu⟩ := u Ω Q F X f sol T ht h hh le x
  obtain ⟨iv,bv⟩ := v Ω Q F X f sol T ht h hh le x
  have e : atZoom missWeight X (powerIndex α γ) h T x =
      atZoom (powerWeight 256 (254/1020)) X (powerIndex α γ) h T x +
      atZoom (powerWeight 128 (1/2)) X (powerIndex α γ) h T x := by
    funext ω
    simp only [atZoom,missWeight,powerWeight,Pi.add_apply,add_mul]
  rw [e]
  refine ⟨iu.add iv,?_⟩
  simp only [Pi.add_apply,integral_add iu iv,add_mul]
  exact add_le_add bu bv

end Unified.QuantZoom
