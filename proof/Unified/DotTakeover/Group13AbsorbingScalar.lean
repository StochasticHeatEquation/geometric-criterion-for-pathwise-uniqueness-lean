import Unified.DotTakeover.Group13AbsorbingDriver
import Unified.DotTakeover.Group13AbsorbingPole
import Unified.Local17.ZoomJumpCost
import Unified.Local17.ZoomWalsh
import Unified.ConvStable
import Unified.ConvWalsh
import Unified.Local20.KernelEnergy

/-! Endpoint convolution and physical zoom for the original driving noises.
The last-time singularity is handled in the clock, never through a uniform
bound on the full kernel. The pathwise prefix result applies strictly earlier. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail SheTheorem Group13.Band
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Group13.Absorbing
open Unified.Local17.Zoom
open Unified.Local17.Zoom.Jump

section Drivers
variable {Ω : Type*} {T : ℝ≥0} {k γ x : ℝ} {a : Index} {S : Set Point}

/-- The image is written first as a preimage under the measurable inverse. -/
def zoomBand (a : Index) (T : ℝ≥0) (x : ℝ) (S : Set Point) : Set Point :=
  (fun p : Point => (T*p.1, x+Real.sqrt T*p.2.1, markUnit a T*p.2.2)) ⁻¹' S

theorem zoomBand_meas (a : Index) (T : ℝ≥0) (x : ℝ) (hS : MeasurableSet S) :
    MeasurableSet (zoomBand a T x S) := hS.preimage
  (show Measurable (fun p : Point => (T*p.1, x+Real.sqrt T*p.2.1,
    markUnit a T*p.2.2)) by fun_prop)

theorem zoomBand_mem (hT : 0 < T) (p : Point) :
    rescale a T x p ∈ zoomBand a T x S ↔ p ∈ S := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm := mark_unit_pos a hT
  simp only [rescale, Prod.map, zoomBand, mem_preimage, mul_div_cancel₀ _ hT.ne',
    mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hm.ne', add_sub_cancel, Prod.mk.eta]

theorem zoomBand_image (a : Index) (hT : 0 < T) (x : ℝ) (S : Set Point) :
    zoomBand a T x S = rescale a T x '' S := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm := mark_unit_pos a hT
  ext p
  constructor
  · intro hp
    refine ⟨(T*p.1, x+Real.sqrt T*p.2.1, markUnit a T*p.2.2), hp, ?_⟩
    simp only [rescale, Prod.map, mul_div_cancel_left₀ _ hT.ne',
      add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hm.ne',
      Prod.mk.eta]
  · rintro ⟨q,hq,rfl⟩
    exact (zoomBand_mem hT q).mpr hq

theorem whiteFactor (hT : 0 < T) (bal : k*(2-2*γ) = (3-2)/2) :
    factor T * poleFactor T k γ = (T:ℝ)^(-k) := by
  have ht := NNReal.coe_pos.mpr hT
  rw [factor,poleFactor,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_add ht,
    ← Real.rpow_add ht]
  congr 1
  linarith

theorem jumpFactor (hT : 0 < T) (bal : k*(a.val-a.val*γ) = (3-a.val)/2) :
    poleFactor T k γ * (markUnit a T)⁻¹ = (T:ℝ)^(-k) := by
  have ht := NNReal.coe_pos.mpr hT
  have ha := zero_lt_one.trans a.property.1
  rw [markUnit,poleFactor,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_add ht,
    ← Real.rpow_neg ht.le,← Real.rpow_add ht]
  congr 1
  apply mul_left_cancel₀ (show 2*a.val ≠ 0 by positivity)
  have he : (2*a.val)*(3/(2*a.val)) = 3 := mul_div_cancel₀ _ (by positivity)
  linarith

theorem whitePole_window (hT : 0 < T) (k γ x : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (z : ℝ) :
    Tail.window 0 1 (pole 1 0 γ (field T k x u)) s w z =
      poleFactor T k γ * Tail.window 0 T (pole T x γ u) (T*s) w (x+Real.sqrt T*z) := by
  have he : T*s ∈ Ioc 0 T ↔ s ∈ Ioc 0 1 := by
    simp [mul_pos_iff_of_pos_left hT, mul_le_iff_le_one_right hT]
  simp only [Tail.window, he, pole_scale hT, mul_ite, mul_zero]

theorem jumpPole_back (hT : 0 < T) (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (x : ℝ) (S : Set Point) (u : Paths.Field Ω) :
    back a T x (markedSlice (fun w s y => pole 1 0 γ (field T k x u) s w y)
      0 1 (zoomBand a T x S)) =
    fun z => (T:ℝ)^(-k) * markedSlice (fun w s y => pole T x γ u s w y) 0 T S z := by
  funext z
  have ht : rescale a T x z.2 ∈ zoomBand a T x S ∩ Prod.fst ⁻¹' Ioc 0 1 ↔
      z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc 0 T := by
    rw [mem_inter_iff, zoomBand_mem hT]
    simp [rescale, Prod.map, div_le_iff₀ hT, lt_div_iff₀ hT]
  by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc 0 T
  · have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
    have hm := mark_unit_pos a hT
    have he : max (z.2.2.2 / markUnit a T) 0 = (markUnit a T)⁻¹ * max z.2.2.2 0 := by
      rw [div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_pos.mpr hm).le, mul_zero]
    simp only [back, markedSlice, indicator_of_mem (ht.mpr hz), indicator_of_mem hz]
    simp only [rescale, Prod.map, pole_scale hT, mul_div_cancel₀ _ hT.ne',
      mul_div_cancel₀ _ hs.ne', add_sub_cancel, he]
    rw [← jumpFactor hT bal]
    ring
  · simp only [back, markedSlice, indicator_of_notMem (mt ht.mp hz),
      indicator_of_notMem hz, mul_zero]

end Drivers

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T U : ℝ≥0} {α γ x k : ℝ} {u : Paths.Field Ω}
    {S : Set Point} {a : Index}

theorem pole_pred (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0)
    (x γ : ℝ) : Pred F (pole T x γ u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      ((T:ℝ)-(p.1.1:ℝ),x-p.2)) :=
    (measurable_const.sub (NNReal.continuous_coe.measurable.comp ht)).prodMk
      (measurable_const.sub measurable_snd)
  exact (Unified.Local20.measurable_heat.comp hp).mul
    ((NNReal.continuous_coe.measurable.comp hv).pow_const γ)

theorem poleCost_meas (hu : Paths.PredictableField F.predictable u) (α : ℝ)
    (T : ℝ≥0) (x γ : ℝ) (ω : Ω) : Measurable (poleCost α T x γ u ω) := by
  have hp : Measurable (fun p : ℝ × ℝ => ((T:ℝ)-p.1,x-p.2)) := by fun_prop
  exact ((Unified.Local20.measurable_heat.comp hp).ennreal_ofReal.pow_const α).mul
    (Clock.measurable_power hu (α*γ) ω)

theorem clock_pole (hu : Paths.PredictableField F.predictable u)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (U T : ℝ≥0) (x : ℝ) :
    clock α 0 U (pole T x γ u) = poleClock α U T x γ u := by
  funext ω
  exact pole_clock_eq hα hγ U T x u ω (poleCost_meas hu α T x γ ω)

theorem clock_short_ae (hu : Paths.PredictableField F.predictable u)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h : U < T) (x : ℝ)
    (hf : ∀ᵐ ω ∂P, (∫⁻ p, Clock.power u (α*γ) ω p ∂Clock.spaceTime U) < ∞) :
    ∀ᵐ ω ∂P, clock α 0 U (pole T x γ u) ω ≠ ∞ := by
  rw [clock_pole hu hα hγ]
  filter_upwards [hf] with ω hw using (poleClock_short hα h x γ u ω hw).ne

theorem clock_zoom_finite (hu : Paths.PredictableField F.predictable u)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hT : 0 < T) (bal : k*(α-α*γ) = (3-α)/2)
    (hf : ∀ᵐ ω ∂P, clock α 0 T (pole T x γ u) ω ≠ ∞) :
    ∀ᵐ ω ∂P, clock α 0 1 (pole 1 0 γ (field T k x u)) ω ≠ ∞ := by
  rw [clock_pole (field_predictable hT k x hu) hα hγ]
  rw [clock_pole hu hα hγ] at hf
  filter_upwards [hf] with ω hw using (poleClock_finite_iff hT hα hγ bal x u ω).mpr hw

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
    {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {M : ℝ≥0 → Ω → ℝ}

def terminalEstimate (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (M : ℝ≥0 → Ω → ℝ) (U : ℝ≥0) (α : ℝ) (C : ℝ≥0∞) (A : Ω → ℝ≥0∞) : Prop :=
  P⁻[fun ω => ‖M U ω‖ₑ | F 0] ≤ᵐ[P] fun ω =>
    C * P⁻[fun w => A w ^ (1/α) | F 0] ω

theorem from_maximum (hu : Paths.PredictableField F.predictable u) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) {C : ℝ≥0∞}
    (hm : P⁻[supPower M U 1 | F 0] ≤ᵐ[P] fun ω =>
      C * P⁻[fun w => clock α 0 U (pole T x γ u) w ^ (1/α) | F 0] ω) :
    terminalEstimate P F M U α C (poleClock α U T x γ u) := by
  rw [clock_pole hu hα hγ] at hm
  exact (condLExp_mono (mΩ := F 0) (ae_of_all P (terminal_le M U))).trans hm

/-- Physical scalar convolution at U with pole at (T,x), including U=T
when the actual clock is finite. Every restriction is kept on the input. -/
theorem gaussianPole (W : WhiteNoise P F) (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hf : ∀ᵐ ω ∂P, clock 2 0 U (pole T x γ u) ω ≠ ∞) :
    ∃ M, Walsh W b (pole_pred hu T x γ) hf M ∧
      terminalEstimate P F M U 2 (gaussianConstant 1) (poleClock 2 U T x γ u) := by
  obtain ⟨M,j⟩ := walsh_exists b W (pole_pred hu T x γ) hf
  exact ⟨M, j, from_maximum hu (by norm_num) hγ (gaussian_moment j le_rfl)⟩

theorem jumpPole (D : MarkedPRM a P F) (hS : MeasurableSet S)
    (hu : Paths.PredictableField F.predictable u) (hγ : 0 ≤ γ)
    (hf : ∀ᵐ ω ∂P, clock a.val 0 U (pole T x γ u) ω ≠ ∞) :
    ∃ M, Jump b D (pole T x γ u) 0 U S M ∧
      terminalEstimate P F M U a.val (poissonConstant a 1) (poleClock a.val U T x γ u) := by
  have hp := pole_pred hu T x γ
  obtain ⟨M,j⟩ := Tail.jump_exists b D hp hS hf
  exact ⟨M,j,from_maximum hu (zero_lt_one.trans a.property.1).le hγ
    (ambient_moment j hp hS le_rfl a.property.1)⟩

theorem restrictedPole (R : Restricted a S P F)
    (hu : Paths.PredictableField F.predictable u) (hγ : 0 ≤ γ)
    (hf : ∀ᵐ ω ∂P, clock a.val 0 U (pole T x γ u) ω ≠ ∞) :
    ∃ M, R.IsJump b (pole T x γ u) 0 U M ∧
      terminalEstimate P F M U a.val (poissonConstant a 1) (poleClock a.val U T x γ u) := by
  have hp := pole_pred hu T x γ
  obtain ⟨M,j⟩ := R.jump_exists b hp hf
  exact ⟨M,j,from_maximum hu (zero_lt_one.trans a.property.1).le hγ
    (restricted_moment j hp hf le_rfl a.property.1)⟩

variable {b}

/-- Once the physical clock is finite, construct the scaled Walsh integral.
The initial filtration is unchanged. The square-root-of-two factor appears
in both scalarizations and cancels in the identity. -/
theorem gaussianPole_zoom (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) (hT : 0 < T) (bal : k*(2-2*γ) = (3-2)/2)
    {hf : ∀ᵐ ω ∂P, clock 2 0 T (pole T x γ u) ω ≠ ∞}
    (j : Walsh W b (pole_pred hu T x γ) hf M) :
    ∃ N, Walsh (noise W hT x) b (pole_pred (field_predictable hT k x hu) 1 0 γ)
      (clock_zoom_finite hu (by norm_num) hγ hT bal hf) N ∧
      (∀ᵐ ω ∂P, N 1 ω = (T:ℝ)^(-k) * M T ω) := by
  have hz := clock_zoom_finite hu (by norm_num) hγ hT bal hf
  obtain ⟨N,jz⟩ := walsh_exists b (noise W hT x)
    (pole_pred (field_predictable hT k x hu) 1 0 γ) hz
  refine ⟨N,jz,?_⟩
  obtain ⟨p,l,hp⟩ := j.scalarize (1:ℝ)
  obtain ⟨q,r,hq⟩ := jz.scalarize (1:ℝ)
  have he := local_zoom (x := x) (c := poleFactor T k γ) W hT
    (by intro s w z; simp only [Real.inner_apply, one_mul, whitePole_window hT]) p l q r 1
  rw [whiteFactor hT bal, mul_one] at he
  filter_upwards [he,hp,hq] with ω hw ho hn
  have h₁ := ho T
  have h₂ := hn 1
  rw [show ⟪(1:ℝ), M T ω⟫ = M T ω by simp only [Real.inner_apply, one_mul]] at h₁
  rw [show ⟪(1:ℝ), N 1 ω⟫ = N 1 ω by simp only [Real.inner_apply, one_mul]] at h₂
  rw [h₁, h₂, hw]
  ring

/-- Stochastic scaling on the same marked noise. The transformed set includes
all three coordinates. No disintegration or new independent noise is needed. -/
theorem jumpPole_zoom (hS : MeasurableSet S)
    (hu : Paths.PredictableField F.predictable u) (hγ : 0 ≤ γ)
    (hT : 0 < T) (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (hf : ∀ᵐ ω ∂P, clock a.val 0 T (pole T x γ u) ω ≠ ∞)
    (j : Jump b D (pole T x γ u) 0 T S M) :
    ∃ N, Jump b (scaledPRM D hT x) (pole 1 0 γ (field T k x u)) 0 1
      (zoomBand a T x S) N ∧ (∀ᵐ ω ∂P, ∀ t, N t ω = (T:ℝ)^(-k) * M (T*t) ω) := by
  have hz := clock_zoom_finite hu (zero_lt_one.trans a.property.1).le hγ hT bal hf
  have p := pole_pred hu T x γ
  have q := pole_pred (field_predictable hT k x hu) 1 0 γ
  have hB := zoomBand_meas a T x hS
  obtain ⟨N,jz⟩ := Tail.jump_exists b (scaledPRM D hT x) q hB hz
  refine ⟨N,jz,?_⟩
  have hi := j.scalarize p hS hf (1:ℝ)
  have hj := jz.scalarize q hB hz (1:ℝ)
  simp only [Real.inner_apply,one_mul] at hi hj
  have ht := integral_change hT (jumpPole_back hT bal x S u) hi
  exact hj.isIntegral.unique ht.isIntegral

end Group13.Absorbing

#check Group13.Absorbing.gaussianPole
#check Group13.Absorbing.jumpPole
#check Group13.Absorbing.restrictedPole
#check Group13.Absorbing.gaussianPole_zoom
#check Group13.Absorbing.jumpPole_zoom
#print axioms Group13.Absorbing.pole_pred
#print axioms Group13.Absorbing.clock_short_ae
#print axioms Group13.Absorbing.clock_zoom_finite
#print axioms Group13.Absorbing.gaussianPole
#print axioms Group13.Absorbing.jumpPole
#print axioms Group13.Absorbing.restrictedPole
#print axioms Group13.Absorbing.gaussianPole_zoom
#print axioms Group13.Absorbing.jumpPole_zoom
