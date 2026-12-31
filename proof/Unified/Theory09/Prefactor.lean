import Unified.Theory09.PhysicalJump

open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory09

/-- Only the positive half-line matters. -/
def prefactor (B : ℝ → ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun z => z * B z)

theorem prefactor_control {B : ℝ → ℝ} {M : ℝ}
    (hB : ContDiffOn ℝ 2 B (Ioi 0))
    (hb : ∀ z : ℝ, 0 < z → |B z| ≤ M ∧ |z * deriv B z| ≤ M) :
    0 ≤ 2*M ∧ Measurable (prefactor B) ∧
    (∀ z, 0 ≤ z → |prefactor B z| ≤ 2*M*z) ∧
    (∀ z r, 0 ≤ z → 0 ≤ r → |prefactor B (z+r) - prefactor B z| ≤ 2*M*r) := by
  have hm := (abs_nonneg _).trans (hb 1 one_pos).1
  have h₀ : prefactor B 0 = 0 := by simp [prefactor]
  have he (z) (hz : 0 < z) : prefactor B z = z * B z := indicator_of_mem hz _
  have hA (z) (hz : 0 ≤ z) : |prefactor B z| ≤ 2*M*z := by
    rcases hz.eq_or_lt with h|h
    · simp [← h,h₀]
    rw [he _ h,abs_mul,abs_of_pos h,mul_comm z]
    exact mul_le_mul_of_nonneg_right ((hb z h).1.trans (by linarith)) hz
  refine ⟨by positivity,?_,hA,?_⟩
  · apply measurable_of_restrict_of_restrict_compl (s := Ioi (0:ℝ)) measurableSet_Ioi
    · have hr : (Ioi (0:ℝ)).domRestrict (prefactor B) =
          (Ioi (0:ℝ)).domRestrict (fun z => z * B z) := funext fun z => he _ z.property
      rw [hr]
      exact (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_id.mul hB.continuousOn)).measurable
    · have hr : ((Ioi (0:ℝ))ᶜ).domRestrict (prefactor B) = (fun _ => (0:ℝ)) :=
        funext fun z => indicator_of_notMem z.property (fun s => s * B s)
      rw [hr]
      exact measurable_const
  intro z r hz hr
  rcases hz.eq_or_lt with e|h
  · rw [← e,h₀,zero_add,sub_zero]
    exact hA r hr
  have hd (y) (hy : y ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun s => s * B s) (B y + y * deriv B y) y := by
    have hy' := (hB.differentiableOn (by norm_num) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)
    simpa using! (hasDerivAt_id' y).mul hy'.hasDerivAt
  have hp := h.trans_le (le_add_of_nonneg_right hr)
  have hle := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => s * B s) (f' := fun s => B s + s * deriv B s) (C := 2*M)
    (fun y hy => (hd y hy).hasDerivWithinAt) (fun y hy => by
      rw [Real.norm_eq_abs,two_mul]
      exact (abs_add_le _ _).trans (add_le_add (hb y hy).1 (hb y hy).2))
    (show z ∈ Ioi (0:ℝ) from h) (show z+r ∈ Ioi (0:ℝ) from hp)
  rw [he _ hp,he _ h]
  simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg hr] using hle

def cuspKernel (l c h : ℝ) (y z : ℝ) := exp (-l*|√(c/h)*(y-z)|)

theorem cuspJump {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F} {γ a h l M : ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (hh : a ≤ h) (hl : 0 ≤ l)
    (k x c : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Ioi 0))
    (hb : ∀ z : ℝ, 0 < z → |B z| ≤ M ∧ |z * deriv B z| ≤ M) :
    let w := weight h k x
    let j := ι.val*γ
    let σ := shapeStop X u a j n T t
    let ν := ((stopped P σ).prod volume).prod (Stable.marks ι)
    let r := fun p : ((Ω × ℝ) × ℝ) × ℝ => fraction u w p.1 * p.2
    let J := physicalJump u w (prefactor B) (cuspKernel l c h)
    IntegrableOn (fun p => rate u j p.1 * J p ^ 2) {p | r p ≤ 1} ν ∧
    IntegrableOn (fun p => rate u j p.1 * |J p|) {p | 1 < r p} ν ∧
    ∃ I, Stable.Compensated D (pairJump γ u w (prefactor B) (cuspKernel l c h)) I ∧
      Adapted F I ∧ Measurable (Function.uncurry I) ∧ (∀ ω, IsCadlag (fun s => I s ω)) ∧
      Integrable (fun ω => I (endTime σ t ω) ω) P ∧ (∫ ω, I (endTime σ t ω) ω ∂P) = 0 := by
  have hK : Measurable (Function.uncurry (cuspKernel l c h)) := by
    unfold Function.uncurry cuspKernel
    fun_prop
  have hk (y z) : |cuspKernel l c h y z| ≤ 1 := by
    rw [cuspKernel,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _))
  obtain ⟨hm,hA,h₀,hd⟩ := prefactor_control hB hb
  have hi := physicalJump_split S ha hh k x hn T t hm hA h₀ hd hK hk
  exact ⟨hi.1,hi.2,pairJump_centered S ha hh k x n T t hm hA h₀ hd hK hk⟩

end Unified.Theory09
