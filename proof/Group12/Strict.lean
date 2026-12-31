import Group12.Return
import Unified.DotTakeover.StrictZoomPaper09

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal ENat
open Unified.Local17 Unified.Local17.Physical Unified.Theory14.StrictVisits
namespace SHEUnified.Group12.Strict
universe v
variable {K : Law} {α γ b k r M C : ℝ}
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}

lemma atom_law (actual : actualLaw.{v} K α γ) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (_ : G.IsRightContinuous) (_ : G.IsComplete P) (X : Paths.Process Ω) (u : Paths.Field Ω),
      Theory14.BoundarySolution P G K α γ (Cover11.translated 0) X u := by
  rcases actual with ⟨hg,rfl,rfl,h⟩ | ⟨a,hg,rfl,rfl,h⟩
  · obtain ⟨Ω,m,Q,pr,G,rt,co,W,Y,w,sol⟩ := h _ (Cover11.translated_ne 0)
    exact ⟨Ω,m,Q,pr,G,rt,co,Y,w,Or.inl ⟨W,sol.weakSolution,rfl,rfl⟩⟩
  · obtain ⟨Ω,m,Q,pr,G,rt,co,D,Y,w,sol⟩ := h _ (Cover11.translated_ne 0)
    exact ⟨Ω,m,Q,pr,G,rt,co,Y,w,Or.inr ⟨a,D,sol.weakSolution,rfl,rfl⟩⟩

lemma central_hit (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u) :
    0 < P.real (Cover11.hit (terminalBoundary X) (Icc (-1) 1)) := by
  exact ENNReal.toReal_pos (Group09.translated_hit actual hX).ne' (measure_ne_top _ _)

/-- Pass the full-kernel estimates to the accepted strict-radius theorem
for the killed kernel. No new terminal regularity or event bounds are used. -/
theorem strict_actual (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hm : 0 < M) (hc : 0 ≤ C)
    (off : ∀ μ ∉ region M,
      act (full K (powerIndex α γ) b) wide μ ≤ b^(3/2:ℝ) * wide μ)
    (geom : ∀ n : ℕ, ∀ μ, act (full K (powerIndex α γ) (b^n)) wide μ ≤ C * r^n * wide μ) :
    Real.sqrt b < r := by
  let k := powerIndex α γ
  have heat := fun s hs ν => ((actual_states actual).1 ν).heat s hs
  have hz := heat b ⟨hb.1,hb.2.le⟩ 0
  have ini (ν) := ((actual_states actual).2.1 ν).1
  have sc := actual_scaling actual
  have sem := ZoomAccess.scaleFromLaw actual sc
  have out : ∀ μ ∉ box Y Z M,
      act (transition K k b) V μ ≤ b^(3/2:ℝ) * V μ := by
    intro μ hμ
    have a := off μ.val (fun h => hμ ⟨h.2,h.1⟩)
    have mv : Measurable V := measurable_weight my mz (1/4) 8
    rw [← restore_V,full_restored hb.1 hz mv,
      restoreZero_val,restoreZero_val] at a
    exact a
  have growth : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ := by
    intro n μ
    have h := geom n μ.val
    rw [full_read Ratio.wide_m,← wide_powers hb ini heat sem,
      ← restore_V,full_iterate hb.1 hz,restoreZero_val,restoreZero_val] at h
    exact h
  exact Group09.strict_zoom_killed actual hb hr hm hc out growth

lemma strict_exponent (hb : b ∈ Ioo (0:ℝ) 1) (hr : Real.sqrt b < r) :
    Real.log r / Real.log b < (1/2:ℝ) := by
  rw [Real.sqrt_eq_rpow] at hr
  have h := Real.log_lt_log (Real.rpow_pos_of_pos hb.1 _) hr
  rw [Real.log_rpow hb.1] at h
  exact (div_lt_iff_of_neg (Real.log_neg hb.1 hb.2)).mpr h

end SHEUnified.Group12.Strict
end
#check SHEUnified.Group12.Strict.central_hit
#print axioms SHEUnified.Group12.Strict.central_hit
#check SHEUnified.Group12.Strict.strict_actual
#print axioms SHEUnified.Group12.Strict.strict_actual
#check SHEUnified.Group12.Strict.strict_exponent
#print axioms SHEUnified.Group12.Strict.strict_exponent
