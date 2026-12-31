import Unified.Local16.CenterLimit

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem JumpTilt.thin_center (j : JumpTilt c D μ X u l I Z Q)
    (sol : LocalSolution D c.γ μ X u) {V : Ω × Point → ℝ}
    (h : Vector.Pred F V) (hn : ∀ z, 0 ≤ V z) (T : ℝ≥0) (n : ℕ) :
    let Y := c.primitives D l u V n T
    Measurable Y ∧ Integrable Y (Q T) ∧ (∫ ω, Y ω ∂Q T) = 0 := by
  intro Y
  have : IsProbabilityMeasure (Q T) := j.probability T
  let k := Vector.thin a V n
  let b := fun z => 1 + c.field l u z
  let ν := (intensity a).restrict (before T)
  let M := (Q T).prod ν
  let U := fun ω => ∫ p in before T, k (ω,p) ∂D.N ω
  let R := fun ω => ∫ p, b (ω,p) * k (ω,p) ∂ν
  have hk : Vector.Pred F k := Vector.thin_pred a h n
  have hkn (z) : 0 ≤ k z := by
    rcases Vector.thin_cases a V n z with hz|hz <;> simp [k,hz,hn]
  have hbn (z) : 0 ≤ b z := (by norm_num : (0:ℝ) ≤ 1/2).trans (j.small z).2.1
  have hi : Integrable k M := Vector.one_of_dom hk ((Vector.thin_approx a h).finite n)
    (fun z => le_abs_self _) T
  have hm : Measurable (fun z => b z * k z) :=
    (measurable_const.add j.predictable.measurable).mul hk.measurable
  have hr : Integrable (fun z => b z * k z) M := by
    refine (hi.norm.const_mul (3/2:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hbn z)]
    exact mul_le_mul_of_nonneg_right (j.small z).2.2 (norm_nonneg _)
  have hy : Measurable Y := by
    have hp := c.vector_adapt D j.cutoff sol.paths.predictable (fun p => (j.small p).1) hk T
    rw [← (j.canonical sol).2] at hp
    have hh := ((hp hi).1 T).mono (F.le T) le_rfl
    simp only [min_self] at hh
    exact hh
  have hR : Integrable R (Q T) := hr.integral_prod_left
  have he : Y = U - R := rfl
  have hu : Measurable U := by
    rw [show U = Y + R by rw [he,sub_add_cancel]]
    exact hy.add (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hnn (ω) : 0 ≤ U ω := integral_nonneg fun p => hkn (ω,p)
  have hx : Measurable[F.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => ENNReal.ofReal (k (p.1.2,p.1.1,p.2))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.ennreal_ofReal hk
  have hv := c.vector_one D j.cutoff sol.paths.predictable (fun p => (j.small p).1) hk T
  rw [← (j.canonical sol).2] at hv
  have ha : (∫⁻ ω, ‖U ω‖ₑ ∂Q T) = ∫⁻ z, ‖b z * k z‖ₑ ∂M := by
    refine Eq.trans ?_ ((j.compensator T _ hx).trans (lintegral_congr fun z => ?_))
    · apply lintegral_congr_ae
      filter_upwards [hv hi] with ω hω
      rw [Real.eNorm_of_nonneg (hnn ω)]
      exact ofReal_integral_eq_lintegral_ofReal hω.1 (ae_of_all _ fun p => hkn (ω,p))
    · rw [Real.eNorm_of_nonneg (mul_nonneg (hbn z) (hkn z)),ENNReal.ofReal_mul (hbn z)]
      rfl
  have hU : Integrable U (Q T) := ⟨hu.aestronglyMeasurable,ha.trans_lt hr.hasFiniteIntegral⟩
  refine ⟨hy,he.symm ▸ hU.sub hR,?_⟩
  simp only [he,Pi.sub_apply]
  rw [integral_sub hU hR,sub_eq_zero]
  have hb := congrArg ENNReal.toReal ha
  rw [← integral_norm_eq_lintegral_eNorm hU.1,← integral_norm_eq_lintegral_eNorm hr.1] at hb
  simp only [Real.norm_of_nonneg (hnn _),Real.norm_of_nonneg (mul_nonneg (hbn _) (hkn _))] at hb
  exact hb.trans (integral_prod _ hr)

end Unified.Local16.Control
