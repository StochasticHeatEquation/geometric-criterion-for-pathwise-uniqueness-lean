import Group07.Box

open Filter Set MeasureTheory SHEClosed.Conditional
open scoped Topology ENNReal
noncomputable section
namespace Unified.Group07

variable {t : ℝ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)}

/-- There is no countably infinite Hilbert basis in the zero space.
    The zero-horizon assertion works for arbitrary linear operators. -/
theorem zero_box_tail (P : ∀ n, Measure (Ωn n))
    (X : ∀ n, Ωn n → Lp ℝ 2 (box 0))
    (A : ℕ → Lp ℝ 2 (box 0) →L[ℝ] Lp ℝ 2 (box 0)) :
    Tendsto (fun m => ⨆ n, ⨆ _ : 2 ≤ n, ∫⁻ ω, ‖A m (X n ω)‖ₑ ∂P n) atTop (𝓝 0) := by
  have z (x : Lp ℝ 2 (box 0)) : x = 0 := by
    ext1
    simp [Filter.EventuallyEq,box]
  refine (tendsto_const_nhds (x:=(0:ℝ≥0∞)) (f:=(atTop : Filter ℕ))).congr fun m => ?_
  refine le_antisymm bot_le (iSup_le fun n => iSup_le fun _ => ?_)
  simp only [show ∀ ω, A m (X n ω) = 0 from fun _ => z _,eNorm_zero,lintegral_zero,le_refl]

/-- Projection estimates pass to the specified version of the field
    without any common null set over the basis index. -/
theorem real_tail_congr {X Y : ∀ n, Ωn n → Lp ℝ 2 (box t)}
    {v : ∀ n, Ωn n → (ℝ × ℝ) → ℝ}
    (hx : ∀ n, 2 ≤ n → ∀ᵐ ω ∂P n, (X n ω : (ℝ × ℝ) → ℝ) =ᵐ[box t] v n ω)
    (hy : ∀ n, 2 ≤ n → ∀ᵐ ω ∂P n, (Y n ω : (ℝ × ℝ) → ℝ) =ᵐ[box t] v n ω)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t)))
    (lim : Tendsto (fun m => ⨆ n, ⨆ _ : 2 ≤ n, ∫⁻ ω, ‖basisTail e m (X n ω)‖ₑ ∂P n)
      atTop (𝓝 0)) :
    Tendsto (fun m => ⨆ n, ⨆ _ : 2 ≤ n, ∫⁻ ω, ‖basisTail e m (Y n ω)‖ₑ ∂P n)
      atTop (𝓝 0) := by
  refine lim.congr fun m => iSup_congr fun n => iSup_congr fun hn => lintegral_congr_ae ?_
  filter_upwards [hx n hn,hy n hn] with ω h1 h2
  have eq : X n ω = Y n ω := Lp.ext (h1.trans h2.symm)
  rw [eq]

end Unified.Group07

#check Unified.Group07.zero_box_tail
#print axioms Unified.Group07.zero_box_tail
#check Unified.Group07.real_tail_congr
#print axioms Unified.Group07.real_tail_congr
