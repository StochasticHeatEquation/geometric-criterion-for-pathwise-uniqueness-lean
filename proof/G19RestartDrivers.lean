import G19Restart

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T l r s : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {A : Segment} {μ : Start Ω} {b u : Field Ω}
    {Xm Xp X : ℝ≥0 → Start Ω}

variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {a : Stable.Index} {L : List (ℝ≥0 × Segment)}

theorem same_subregion {D : Stable.MarkedPRM a P F} (h : SameMarks D t T C Θ)
    (hl : t ≤ l) (hr : r ≤ T) : SameMarks D l r C Θ := by
  filter_upwards [h] with w hw hc
  have sub : region l r ⊆ region t T := preimage_mono (Ioc_subset_Ioc hl hr)
  have e := congrArg (fun m : Measure Stable.Point => m.restrict (region l r)) (hw hc)
  simpa only [Measure.restrict_restrict (region_meas l r),inter_eq_left.mpr sub] using e

theorem white_controls {W : WhiteNoise P F} (c : HilbertBasis ι ℝ ℝ)
    (R : Restriction P F t T C Θ) (h : SameWhite W t T C Θ) :
    Controls P F t T C Θ 2 (whiteGraph W Conv.basis) (whiteGraph W c) := by
  have ht (l r) (hl : t ≤ l) (hr : r ≤ T) : SameWhite W l r C Θ :=
    fun x y hx hxy hy => h x y (hl.trans hx) hxy (hy.trans hr)
  have hi (l r) : SameWhite W l r C id := fun _ _ _ _ _ _ => ae_of_all _ fun _ _ => rfl
  exact ⟨fun _ _ _ _ => white_det W Conv.basis,fun _ _ _ _ => white_det W c,
    fun l r hl hr => white_rule Conv.basis (restrict_time R hl hr) (ht l r hl hr),
    fun l r hl hr => white_rule c (restrict_time R hl hr) (ht l r hl hr),
    fun l r hl _ => white_rule Conv.basis (restrict_id P (F.mono hl _ R.event)) (hi l r),
    fun l r hl _ => white_rule c (restrict_id P (F.mono hl _ R.event)) (hi l r),
    fun A _ _ _ _ _ _ hb hu hv e f => white_unique W A.flow hb hu hv e f⟩

theorem mark_controls {D : Stable.MarkedPRM a P F} (c : HilbertBasis ι ℝ ℝ)
    (R : Restriction P F t T C Θ) (h : SameMarks D t T C Θ) :
    Controls P F t T C Θ a.val (markedGraph D Conv.basis) (markedGraph D c) := by
  have hi (l r) : SameMarks D l r C id := ae_of_all _ fun _ _ => rfl
  exact ⟨fun _ _ _ _ => marked_det D Conv.basis,fun _ _ _ _ => marked_det D c,
    fun l r hl hr => marked_rule Conv.basis (restrict_time R hl hr) (same_subregion h hl hr),
    fun l r hl hr => marked_rule c (restrict_time R hl hr) (same_subregion h hl hr),
    fun l r hl _ => marked_rule Conv.basis (restrict_id P (F.mono hl _ R.event)) (hi l r),
    fun l r hl _ => marked_rule c (restrict_id P (F.mono hl _ R.event)) (hi l r),
    fun A _ _ _ _ _ _ hb hu hv e f => marked_unique D A.flow hb hu hv e f⟩

theorem white_restart {W : WhiteNoise P F} {c : HilbertBasis ι ℝ ℝ}
    (d : Inputs P F C Cm Θ t T 2 μm μp bm bp Ym Yp Mm Mp)
    (noise : SameWhite W t T C Θ)
    (hm : Evolves P F (whiteGraph W Conv.basis) (whiteGraph W c) T bm Xm t A L μm)
    (hp : Evolves P F (whiteGraph W Conv.basis) (whiteGraph W c) T bp Xp t A L μp)
    (ym : MassVersion P t T Xm Ym) (yp : MassVersion P t T Xp Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w :=
  restart_success le_rfl d (white_controls c d.R noise) hm hp ym yp

theorem mark_restart {D : Stable.MarkedPRM a P F} {c : HilbertBasis ι ℝ ℝ}
    (d : Inputs P F C Cm Θ t T a.val μm μp bm bp Ym Yp Mm Mp)
    (noise : SameMarks D t T C Θ)
    (hm : Evolves P F (markedGraph D Conv.basis) (markedGraph D c) T bm Xm t A L μm)
    (hp : Evolves P F (markedGraph D Conv.basis) (markedGraph D c) T bp Xp t A L μp)
    (ym : MassVersion P t T Xm Ym) (yp : MassVersion P t T Xp Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w :=
  restart_success a.property.2.le d (mark_controls c d.R noise) hm hp ym yp

end SHEUnified.Group19.Killed.Full
end
