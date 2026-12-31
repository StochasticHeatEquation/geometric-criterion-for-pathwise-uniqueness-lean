import CMZoomWhite
import CMZoomMarked

/-! Every regularized path gives its own zoom on every positive grid scale. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open Unified.Local17 Zoom
open Physical (focus powerIndex FM)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {T : ℝ≥0} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω}

theorem power_index_pos (ha : RootAux.Admissible α γ) : 0 < powerIndex α γ :=
  div_pos (by linarith [ha.upper]) (mul_pos (by norm_num)
    (sub_pos.mpr (mul_lt_of_lt_one_right (zero_lt_one.trans ha.lower) ha.sub)))

variable [F.IsRightContinuous] [F.IsComplete P] {L : Driver P F α} {d₀ : Fixed α}

theorem zoom_grid (sol : SchemePath L d₀.scheme γ μ X u)
    {b : ℝ} (hb : 0 < b) (N : ℕ) (x : ℝ) :
    gridSchemes P F X α γ (powerIndex α γ) x b N := by
  intro i _
  let l := (b^(N-i)).toNNReal
  have hl : 0 < l := Real.toNNReal_pos.mpr (pow_pos hb _)
  cases L with
  | white W =>
    exact ⟨hl,.white (noise W hl x),zoomFixed d₀ hl (powerIndex 2 γ) x,
      focus l (powerIndex 2 γ) x μ,field l (powerIndex 2 γ) x u,
      zoom_white_path (W:=W) (b:=d₀) hl x sol⟩
  | @marked a D =>
    exact ⟨hl,.marked (Jump.scaledPRM D hl x),zoomFixed d₀ hl (powerIndex a.val γ) x,
      focus l (powerIndex a.val γ) x μ,field l (powerIndex a.val γ) x u,
      zoom_marked_path (D:=D) (b:=d₀) hl x sol⟩

theorem physical_heat_grid (sol : SchemePath L d₀.scheme γ μ X u)
    (ha : RootAux.Admissible α γ) (hj : α*γ < q) (hqa : q < α)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (s : ℝ≥0) {h : ℝ≥0}
    {N : ℕ} (eq : (h:ℝ)=b^N) (x : ℝ) :
    ∀ i ≤ N,
      let g := fun ω => lossAt x (powerIndex α γ) b q N i (X s ω) (X (s+h) ω)
      Integrable g P ∧ ∀ᵐ ω ∂P,
        P[g | F s] ω ≤ shortPrice α γ q * shortRatio α γ q b ^ i := by
  have hx : Adapted F X := by
    cases L with
    | white W => exact (show WhitePath W _ γ μ X u from sol).data.adapted
    | marked D => exact (show MarkedPath D _ γ μ X u from sol).data.adapted
  exact heat_grid (fun t => (hx t).mono (F.le t) le_rfl) ha hj hqa hb hb' s eq
    (zoom_grid (L:=L) (d₀:=d₀) sol hb N x)

end DotCM.Mix
#check @DotCM.Mix.power_index_pos
#print axioms DotCM.Mix.power_index_pos
#check @DotCM.Mix.zoom_grid
#print axioms DotCM.Mix.zoom_grid
#check @DotCM.Mix.physical_heat_grid
#print axioms DotCM.Mix.physical_heat_grid
