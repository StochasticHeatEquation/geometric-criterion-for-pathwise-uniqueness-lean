import GaussianMoment

/-! Physical open slab, random bounded coefficients and the actual
plane variables. A representative may violate the bound on a null set,
so use the clipped coefficient and record equality on the slab. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open Unified.Theory12 (frame frame_value window window_pred planeNoise Scatter scatter_preserves)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {b X : Ω → Field} {B : ℝ}

def unitInput (X : Ω → Field) := window 1 (readField X)
def act (B : ℝ) (b : Ω → Field) (z : ℝ × Ω × ℝ) :=
  Real.sqrt 2 * min B (max (frame 1 (readField b) z) 0)

omit [IsProbabilityMeasure P] in
theorem unit_pred (p : Tail.Pred F (readField X)) : PredictableField F (unitInput X) :=
  window_pred 1 (show PredictableField F (readField X) from p)

omit m in
theorem unit_val (X : Ω → Field) (ω : Ω) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0:ℝ) 1) :
    frame 1 (unitInput X) (p.1,ω,p.2) = X ω p := by
  simp only [frame_value,ite_eq_left hp,unitInput,window,readField,
    Real.coe_toNNReal _ hp.1.le,Prod.mk.eta]

omit [IsProbabilityMeasure P] in
theorem act_meas (B : ℝ) (p : Tail.Pred F (readField b)) : Measurable (act B b) :=
  measurable_const.mul (measurable_const.min
    ((window_pred 1 (show PredictableField F (readField b) from p)).measurable_zeroExtend.max
      measurable_const))

omit m in
theorem act_le (hB : 0 ≤ B) (b : Ω → Field) (z) :
    |act B b z| ≤ Real.sqrt 2 * B := by
  unfold act
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_min hB (le_max_right _ _)))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)

omit [IsProbabilityMeasure P] in
theorem act_ae (h : Coefficient P B b) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂slab, act B b (p.1,ω,p.2) = Real.sqrt 2 * b ω p := by
  filter_upwards [h.bound] with ω hw
  filter_upwards [hw,slab_interior] with p hp ht
  simp only [act,frame_value,ite_eq_left ht,readField,Real.coe_toNNReal _ ht.1.le,
    Prod.mk.eta,max_eq_left hp.1,min_eq_right hp.2]

omit [IsProbabilityMeasure P] in
theorem unit_local (mx : ∀ᵐ ω ∂P, Measurable (X ω))
    (hx : ∀ᵐ ω ∂P, MemLp (X ω) 2 slab) : LocallySquareIntegrable P (unitInput X) := by
  intro t
  filter_upwards [mx,hx] with ω hm hi
  have hf : (∫⁻ p, ‖X ω p ^ 2‖ₑ ∂slab) < ∞ := hi.integrable_sq.hasFiniteIntegral
  rw [slab_eq,lintegral_prod _ (hm.pow_const (2:ℕ)).eNorm.aemeasurable,←
    lintegral_indicator measurableSet_Ioc] at hf
  unfold pathEnergy
  rw [← lintegral_indicator measurableSet_Ioc]
  refine ne_top_of_le_ne_top hf.ne (lintegral_mono fun s => ?_)
  by_cases hs : s ∈ Ioc (0:ℝ) t
  · rw [indicator_of_mem hs]
    by_cases ht : s ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)]
      simp only [spatialEnergy,unitInput,window,Real.coe_toNNReal _ hs.1.le,ite_eq_left ht,
        readField]
      exact le_rfl
    · simp [spatialEnergy,unitInput,window,Real.coe_toNNReal _ hs.1.le,ht]
  · rw [indicator_of_notMem hs]
    exact bot_le

theorem on_slab_positive (h : ∀ᵐ z ∂planeNoise P, 0 ≤ frame 1 (unitInput X) z) :
    Positive P X := by
  have hp := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((scatter_preserves P).quasiMeasurePreserving.ae h))
  filter_upwards [hp] with ω hw
  filter_upwards [ae_mono slab_le hw,slab_interior] with p hx ht
  change 0 ≤ frame 1 (unitInput X) (p.1,ω,p.2) at hx
  rwa [unit_val X ω ht] at hx

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.unit_local
#print axioms Unified.Local20.DC30.unit_local
#check Unified.Local20.DC30.on_slab_positive
#print axioms Unified.Local20.DC30.on_slab_positive
