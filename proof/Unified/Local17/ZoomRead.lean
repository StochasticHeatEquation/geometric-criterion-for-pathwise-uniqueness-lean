import Unified.Local17.GaussianPaths
import Unified.Local17.KernelScale

/-! The second zoom identity holds pathwise. The conditional mean follows
from heatProjection, independently of any stochastic integral transform. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

open Physical (FM focus powerIndex heatProjection)
open Filter

theorem focus_center {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (k x : ℝ) (ν : FM) :
    focus s k 0 (focus c k x ν) = focus (c*s) k x ν := by
  let f := fun z : ℝ => (z-x)/Real.sqrt c
  let g := fun z : ℝ => (z-0)/Real.sqrt s
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have e : g ∘ f = fun z => (z-x)/Real.sqrt (c*s) := by
    funext z
    simp only [Function.comp_apply,g,f,sub_zero,Real.sqrt_mul hc.le]
    field_simp
  apply Subtype.ext
  change ENNReal.ofReal (s^(-k-1/2)) •
      (ENNReal.ofReal (c^(-k-1/2)) • (ν : Measure ℝ).map f).map g = _
  rw [Measure.map_smul _ mg.aemeasurable, Measure.map_map mg mf, e, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hs.le hc.le, mul_comm s c]
  rfl

omit m in
theorem second_zoom (hT : 0 < T) (k x : ℝ) (X : Paths.Process Ω) (w : Ω)
    {h : ℝ} (hh : 0 < h) (le : h ≤ T) :
    focus (h/T) k 0 (process T k x X (1-h/T).toNNReal w) =
      focus h k x (X ((T:ℝ)-h).toNNReal w) := by
  have ht := NNReal.coe_pos.mpr hT
  have p : 0 ≤ 1-h/T := sub_nonneg.mpr ((div_le_one ht).mpr le)
  rw [process,focus_center (div_pos hh ht) ht,mul_div_cancel₀ _ ht.ne',← time_coe T p,
    mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']

variable {X : Paths.Process Ω} {k x : ℝ} {μ : FM}

theorem projection (hT : 0 < T) (k x : ℝ) (h : heatProjection P F X) :
    heatProjection P (changed F hT) (process T k x X) := by
  intro a d r z ha hd hr
  have ht := NNReal.coe_pos.mpr hT
  obtain ⟨i,e⟩ := h (T*a) (T*d) (T*r) (x+Real.sqrt T*z)
    (mul_nonneg ht.le ha) (mul_pos ht hd) (mul_pos ht hr)
  rw [← mul_add,time_coe T (add_nonneg ha hd.le)] at i e
  rw [time_coe T ha,← mul_add] at e
  dsimp only
  simp only [process,evolve hT hr,evolve hT (add_pos hd hr)]
  exact ⟨i.const_mul _,(condExp_smul ((T:ℝ)^(-k))
    (fun w => HeatStart.evolve (X (T*(a+d).toNNReal) w) (T*r) (x+Real.sqrt T*z))
    (F (T*a.toNNReal))).trans (e.mono fun w hw => congrArg ((T:ℝ)^(-k) * ·) hw)⟩

theorem process_law (hT : 0 < T) {K : Physical.Law} (h : Physical.scaling K k)
    (law : ∀ t, P.map (X t) = K t μ) (ad : Adapted F X)
    (x : ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    P.map (process T k x X s) = K s (focus T k x μ) := by
  have ht := NNReal.coe_pos.mpr hT
  have e := h T ((T:ℝ)*s) x ht (mul_nonneg ht.le (NNReal.coe_nonneg _))
    (mul_le_of_le_one_right ht.le (by exact_mod_cast hs)) μ
  rw [mul_div_cancel_left₀ _ ht.ne',Real.toNNReal_coe,time_coe T (NNReal.coe_nonneg _),
    Real.toNNReal_coe] at e
  change P.map (focus T k x ∘ X (T*s)) = _
  rw [← Measure.map_map (Physical.focus_meas _ _ _) ad.measurable,law,e]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {u : Paths.Field Ω} {γ : ℝ}

theorem white_read (hT : 0 < T) (x : ℝ) (sol : Gaussian.Solution W γ μ X u) :
    let k := powerIndex 2 γ
    let Y := process T k x X
    let ν := focus T k x μ
    ν ≠ 0 ∧ Paths.PathData P (changed F hT) 2 ν Y (field T k x u) ∧
      heatProjection P (changed F hT) Y ∧
      ∀ s : ℝ≥0, s ≤ 1 → P.map (Y s) = Shift.whiteKernel.{v} sol.admissible s ν := by
  exact ⟨Rescale.focusNonzero (NNReal.coe_pos.mpr hT) _ _ sol.nonzero,
    transformed_paths hT _ _ sol.paths,projection hT _ _ (Physical.white_projection sol),
    fun _ hs => process_law hT (Physical.white_scaling sol.admissible)
      (Shift.white_from_state (Shift.white_start_iff.mp sol).2) sol.paths.adapted x hs⟩

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.focus_center
#print axioms Unified.Local17.Zoom.focus_center
#check Unified.Local17.Zoom.second_zoom
#print axioms Unified.Local17.Zoom.second_zoom
#check Unified.Local17.Zoom.projection
#print axioms Unified.Local17.Zoom.projection
#check Unified.Local17.Zoom.process_law
#print axioms Unified.Local17.Zoom.process_law
#check Unified.Local17.Zoom.white_read
#print axioms Unified.Local17.Zoom.white_read
