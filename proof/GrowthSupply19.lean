import GrowthShape19
import DS5R16Detection
import DS5R16Canonical

/-! The actual R16 consumers. No new mesh, table or trajectory is
constructed here. Each original remaining row hypothesis is preserved. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17


namespace L22Shape
open SHEUnified.DC30
variable {τ : ℝ}
theorem white_raw_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  intro μ hμ
  exact white_supply hμ ok (white_meshes ok witness hμ (rows μ hμ))

theorem white_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex 2 γ →
      L29Shape.ShapeStatement 2 (2*γ))
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ρ = τ ∧ growthHeightExponent 2 γ + ρ < 1 ∧ UnitGain.{0} 2 γ ∧
    (∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ) := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact ⟨e,hr,Growth19.unit ok witness hr shape,white_raw_supply hg witness rows⟩

theorem white_gain_supply_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ρ = τ ∧ growthHeightExponent 2 γ + ρ < 1 ∧ UnitGain.{0} 2 γ ∧
    (∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ) := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  have hr := (Growth19.same_window ok witness ret).2.mpr hk
  exact white_gain_supply hg witness ret hk (Growth19.specialize family ok witness hr) rows

theorem white_gain_supply_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ρ = τ ∧ growthHeightExponent 2 γ + ρ < 1 ∧ UnitGain.{0} 2 γ ∧
    (∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ) := by
  exact white_gain_supply_family hg witness ret hk (Growth19.family_of_dual dual) rows

theorem white_gain_supply_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (hl : Physical.powerIndex 2 γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ρ = τ ∧ growthHeightExponent 2 γ + ρ < 1 ∧ UnitGain.{0} 2 γ ∧
    (∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ) := by
  exact white_gain_supply hg witness ret hk (fun h => (not_lt.mpr hl h).elim) rows

theorem white_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex 2 γ →
      L29Shape.ShapeStatement 2 (2*γ))
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  exact white_detection hg witness hr (Growth19.unit ok witness hr shape) rows

theorem white_actual_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  exact white_actual hg witness hr (Growth19.specialize family ok witness hr) rows

theorem white_actual_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  exact white_actual_family hg witness hr (Growth19.family_of_dual dual) rows

theorem white_actual_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (hl : Physical.powerIndex 2 γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  exact white_actual hg witness hr (fun h => (not_lt.mpr hl h).elim) rows

theorem white_same_window {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex 2 γ →
      L29Shape.ShapeStatement 2 (2*γ))
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact white_detection hg witness hr (Growth19.unit ok witness hr shape) rows

theorem marked_raw_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  intro μ hμ
  exact marked_supply hμ ok (marked_meshes ok witness hμ (rows μ hμ))

theorem marked_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ) := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact ⟨e,hr,Growth19.unit ok witness hr shape,marked_raw_supply hg witness rows⟩

theorem marked_gain_supply_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ) := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  have hr := (Growth19.same_window ok witness ret).2.mpr hk
  exact marked_gain_supply hg witness ret hk (Growth19.specialize family ok witness hr) rows

theorem marked_gain_supply_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ) := by
  exact marked_gain_supply_family hg witness ret hk (Growth19.family_of_dual dual) rows

theorem marked_gain_supply_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (hl : Physical.powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ) := by
  exact marked_gain_supply hg witness ret hk (fun h => (not_lt.mpr hl h).elim) rows

theorem marked_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  exact marked_detection hg witness hr (Growth19.unit ok witness hr shape) rows

theorem marked_actual_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  exact marked_actual hg witness hr (Growth19.specialize family ok witness hr) rows

theorem marked_actual_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  exact marked_actual_family hg witness hr (Growth19.family_of_dual dual) rows

theorem marked_actual_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (hl : Physical.powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  exact marked_actual hg witness hr (fun h => (not_lt.mpr hl h).elim) rows

theorem marked_same_window {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact marked_detection hg witness hr (Growth19.unit ok witness hr shape) rows

theorem tables_raw_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  intro μ hμ
  exact marked_supply hμ ok (marked_meshes ok witness hμ (finite_of_tables ok (rows μ hμ)))

theorem tables_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ) := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact ⟨e,hr,Growth19.unit ok witness hr shape,tables_raw_supply hg witness rows⟩

theorem tables_gain_supply_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ) := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  have hr := (Growth19.same_window ok witness ret).2.mpr hk
  exact tables_gain_supply hg witness ret hk (Growth19.specialize family ok witness hr) rows

theorem tables_gain_supply_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ) := by
  exact tables_gain_supply_family hg witness ret hk (Growth19.family_of_dual dual) rows

theorem tables_gain_supply_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (hl : Physical.powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ) := by
  exact tables_gain_supply hg witness ret hk (fun h => (not_lt.mpr hl h).elim) rows

theorem tables_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  exact marked_of_tables hg witness hr (Growth19.unit ok witness hr shape) rows

theorem tables_actual_family {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (family : Growth19.ShapeFamily)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  exact tables_actual hg witness hr (Growth19.specialize family ok witness hr) rows

theorem tables_actual_dual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (dual : L29Shape.DualStatement)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  exact tables_actual_family hg witness hr (Growth19.family_of_dual dual) rows

theorem tables_actual_low {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (hl : Physical.powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  exact tables_actual hg witness hr (fun h => (not_lt.mpr hl h).elim) rows

theorem tables_same_window {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < Physical.powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ))
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y := by
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  obtain ⟨e,q⟩ := Growth19.same_window ok witness ret
  have hr := q.mpr hk
  exact marked_of_tables hg witness hr (Growth19.unit ok witness hr shape) rows

end L22Shape
end DS5.RealRows
end
