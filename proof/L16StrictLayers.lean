import L16LayerWhite
import L16LayerMarked
import Actual.OrderedExistence

/-! Actual nonzero lower starts for the strict branch. The finite
increment is supplied only after selecting the power solution.
The comparison of heat moments is needed by the downstream estimate. -/
open MeasureTheory SheTheorem Unified
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.BoundaryFive
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800
set_option synthInstance.maxSize 512
variable {α γ : ℝ} {ν δ : FiniteMeasure ℝ}

theorem strict_layer_nonzero (ha : 1 < α ∧ α ≤ 2)
    (hk : γ < 1) (strict : 1 < α*γ)
    (hn : ν ≠ 0) (δ : FiniteMeasure ℝ) :
    LayerAt α γ ν δ := by
  have hg : 1/α ≤ γ :=
    (div_le_iff₀' (zero_lt_one.trans ha.1)).mpr strict.le
  by_cases he : α = 2
  · subst α
    obtain ⟨S,m,P,ip,F,fc,fr,W,X,u,h,_⟩ :=
      gaussian_ordered_power (fun _ : Unit => ν) hg hk
    have low : Gaussian.Solution W γ ν (X ()) (u ()) := (h ()).2.2 hn
    exact white_layer_given low.weakSolution δ
  let a : Stable.Index := ⟨α,ha.1,lt_of_le_of_ne ha.2 he⟩
  obtain ⟨S,m,P,ip,F,fc,fr,D,X,u,h,_⟩ :=
    stable_ordered_power (fun _ : Unit => ν) a hg hk
  have low : Stable.LocalSolution D γ ν (X ()) (u ()) := (h ()).2.2 hn
  exact marked_layer_given low.weakSolution δ

theorem strict_layers_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    StrictLayers α γ := by
  intro strict ν δ hn _ _ _
  exact strict_layer_nonzero ha hg.2 strict hn δ

theorem strict_layer_at (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1 < α*γ) (hn : ν ≠ 0) (hd : δ ≠ 0)
    (sm : Local17.Physical.moment δ 4 < 1)
    (lt : Local17.Physical.moment δ 4 < Local17.Physical.moment ν 4) :
    LayerAt α γ ν δ :=
  strict_layers_actual ha hg strict ν δ hn hd sm lt

end SHEUnified.BoundaryFive
end

#check @SHEUnified.BoundaryFive.strict_layer_nonzero
#print axioms SHEUnified.BoundaryFive.strict_layer_nonzero
#check @SHEUnified.BoundaryFive.strict_layers_actual
#print axioms SHEUnified.BoundaryFive.strict_layers_actual
#check @SHEUnified.BoundaryFive.strict_layer_at
#print axioms SHEUnified.BoundaryFive.strict_layer_at
