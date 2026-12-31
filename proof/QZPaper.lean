import QZZoom
import Group12.Assembly
import Group12Main.WideBridge

/-! Read the actual Group12 witness. All projections below retain the
input exponent, physical kernel and the universe of the input witness. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex actualLaw)
open _root_.Unified.Theory05 (QuarterWeights ZoomWindow)
open SHEUnified.Group12 (Common WidePrices PaperWitness)
universe v
variable {K : Law} {α γ k ρ b : ℝ} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem quarter_of_prices (w : WidePrices K k ρ) : QuarterWeights K k ρ := by
  intro D hd
  obtain ⟨A,ha,p⟩ := w D hd
  refine ⟨A,ha,?_⟩
  intro s hs hu ν
  exact p (1/4) (by norm_num [mem_Icc]) 8 ⟨by norm_num,le_rfl⟩ s ⟨hs,hu⟩ ν

/-- This route accepts just Common, for example after a proof of local
survival at a single ratio. No independent quarter-width estimate. -/
theorem quarter_of_common (a : actualLaw.{v} K α γ)
    (c : Common K (powerIndex α γ) b ρ H) :
    QuarterWeights K (powerIndex α γ) ρ :=
  quarter_of_prices (SHEUnified.Group12.auxiliary_prices a c
    (SHEUnified.Group12.actual_one_step_family a))

theorem paper_common (w : PaperWitness.{v} α γ K ρ H G) :
    Common K (powerIndex α γ) (1/1024) ρ H := w.2.2.2.1

theorem paper_prices (w : PaperWitness.{v} α γ K ρ H G) :
    WidePrices K (powerIndex α γ) ρ := w.2.2.2.2.2.2.2.2

/-- The first field of PaperWitness is at universe zero. Transfer only
via the witness's own uniqueness clause in the required universe. -/
theorem paper_law (w : PaperWitness.{v} α γ K ρ H G) : actualLaw.{v} K α γ := by
  have unique := w.2.1
  rcases w.1 with ⟨hg,rfl,_,_⟩ | ⟨δ,hg,rfl,_,_⟩
  · have a := Local17.Physical.white_actual_law.{v} hg
    exact (unique _ a) ▸ a
  · have a := Local17.Physical.jump_actual_law.{v} (a := δ) hg
    exact (unique _ a) ▸ a

theorem paper_quarter (w : PaperWitness.{v} α γ K ρ H G) :
    QuarterWeights K (powerIndex α γ) ρ := quarter_of_prices (paper_prices w)

theorem paper_width (w : PaperWitness.{v} α γ K ρ H G) :
    ∃ A : ℝ, CriticalGeometry.unitWeight K (powerIndex α γ) ρ (256*402) (1/4) A := by
  obtain ⟨A,_,p⟩ := paper_quarter w (256*402) (by norm_num)
  exact ⟨A,p⟩

theorem zoom_from_paper (w : PaperWitness.{v} α γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) :
    ∀ a b D : ℝ, 0 < a → a < b → 128 ≤ D →
      ∃ C : ℝ, 0 < C ∧ ZoomWindow.{v} K α γ μ ρ D a b C :=
  Theory05.weak_zoom_weight hm (paper_common w).1.1 (paper_common w).1.2 (paper_quarter w)

theorem windows_from_paper (w : PaperWitness.{v} α γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ZoomWindow.{v} K α γ μ ρ 128 a (b+2) C ∧
      ZoomWindow.{v} K α γ μ ρ (256*402) (a/2) (b+2) C :=
  Theory05.weak_zoom_weight_windows hm (paper_common w).1.1 (paper_common w).1.2
    (paper_quarter w) ha hab

theorem family_from_paper (w : PaperWitness.{v} α γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} (s : Theory14.BoundarySolution P F K α γ μ X u) :
    CriticalGeometry.weightFamily P X (powerIndex α γ) ρ :=
  Theory05.weak_zoom_weight_family hm (paper_common w).1.1 (paper_common w).1.2
    (paper_quarter w) s

theorem white_quarter_of_paper (w : PaperWitness.{v} 2 γ K ρ H G)
    (hg : 1/2 ≤ γ ∧ γ < 1) :
    QuarterWeights (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) ρ := by
  rw [w.2.1 _ (Local17.Physical.white_actual_law.{v} hg)]
  exact paper_quarter w

theorem jump_quarter_of_paper {δ : Stable.Index} (w : PaperWitness.{v} δ.val γ K ρ H G)
    (hg : 1/δ.val ≤ γ ∧ γ < 1) :
    QuarterWeights (Shift.jumpKernel.{v} (b:=δ) hg) (powerIndex δ.val γ) ρ := by
  rw [w.2.1 _ (Local17.Physical.jump_actual_law.{v} (a:=δ) hg)]
  exact paper_quarter w

theorem every_white (w : PaperWitness.{v} 2 γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) {a b D : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
        (W : WhiteNoise P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
        Gaussian.WeakSolution W γ μ X u →
          CriticalGeometry.weightInput P X (powerIndex 2 γ) ρ D a b C := by
  obtain ⟨C,hC,out⟩ := zoom_from_paper w hm a b D ha hab hd
  refine ⟨C,hC,?_⟩
  intro Ω m P pq F rc cp W X u s
  exact out Ω P F X u (.inl ⟨W,s,rfl,(w.2.1 _
    (Local17.Physical.white_actual_law.{v} s.admissible)).symm⟩)

theorem every_jump {δ : Stable.Index} (w : PaperWitness.{v} δ.val γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) {a b D : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
        (N : Stable.MarkedPRM δ P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
        Stable.LocalWeakSolution N γ μ X u →
          CriticalGeometry.weightInput P X (powerIndex δ.val γ) ρ D a b C := by
  obtain ⟨C,hC,out⟩ := zoom_from_paper w hm a b D ha hab hd
  refine ⟨C,hC,?_⟩
  intro Ω m P pq F rc cp N X u s
  exact out Ω P F X u (.inr ⟨δ,N,s,rfl,(w.2.1 _
    (Local17.Physical.jump_actual_law.{v} (a:=δ) s.admissible)).symm⟩)

end Unified.QuantZoom
