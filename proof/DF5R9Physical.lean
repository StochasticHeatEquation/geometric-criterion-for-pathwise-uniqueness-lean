import DF5R9Critical

/-! Original time sections, arbitrary starting states for local control, and every jointly measurable error version for integration. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17 Unified.Local19 Unified.JointTransport
open Unified.QuantZoom
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 1900
set_option maxHeartbeats 1700000
universe w z r
variable {K : Physical.Law} {α γ ρ σ k b : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

def ErrorSectionBound {Ω : Type w} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ ε C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 400*h < s → ∀ x : ℝ, ∀ᵐ ω ∂P,
    0 ≤ zoomLoss P F Φ X Y k ρ h (s+2*h) x ω ∧
    max (P[rawError X Y u v s h k x | F (s-400*h).toNNReal] ω) 0 ≤
      ε * (wide (256*402) (startState X k h s x ω) + wide (256*402) (startState Y k h s x ω)) +
        C * zoomLoss P F Φ X Y k ρ h (s+2*h) x ω

theorem local_sections {j : Driver} (loc : UniformLocal.{w} j γ b ρ Φ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      Coupled j P F γ μ ν X Y u v →
        ErrorSectionBound P F Φ X Y u v (SHEClosed.Joint.scaling j.order γ) ρ ε C := by
  obtain ⟨C,hC,bound⟩ := loc.2 ε he
  refine ⟨C,hC,?_⟩
  intro S mS Q p B r c μ ν X Y u v pair h hh hu s hs x
  filter_upwards [loc.1 pair h hh hu s hs x,bound pair h hh hu s hs x] with ω a d
  exact ⟨a,d⟩

theorem white_local_sections (hg : 1/2 ≤ γ ∧ γ < 1) (q : PaperWitness.{z} 2 γ K ρ Φ G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (W : WhiteNoise P F), Gaussian.Solution W γ μ X u → Gaussian.Solution W γ ν Y v →
      ErrorSectionBound P F Φ X Y u v (SHEClosed.Joint.scaling 2 γ) ρ ε C := by
  obtain ⟨C,hC,bound⟩ := local_sections (white_local_paper.{w,z} hg q) he
  refine ⟨C,hC,?_⟩
  intro S mS Q p B r c μ ν X Y u v W hx hy
  exact bound (μ:=μ) (ν:=ν) ⟨W,hx,hy⟩

theorem jump_local_sections (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (D : Stable.MarkedPRM a P F), Stable.LocalSolution D γ μ X u → Stable.LocalSolution D γ ν Y v →
      ErrorSectionBound P F Φ X Y u v (SHEClosed.Joint.scaling a.val γ) ρ ε C := by
  obtain ⟨C,hC,bound⟩ := local_sections (jump_local_paper.{w,z} a hg q) he
  refine ⟨C,hC,?_⟩
  intro S mS Q p B r c μ ν X Y u v D hx hy
  exact bound (μ:=μ) (ν:=ν) ⟨D,hx,hy⟩

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def EveryVersion (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ : ℝ) : Prop :=
  (∃ E, errorInput P F X Y u v k E) ∧ ∀ E, errorInput P F X Y u v k E → Small P E ρ

theorem white_integrated_versions (hg : 1/2 ≤ γ ∧ γ < 1) (q : PaperWitness.{z} 2 γ K ρ Φ G)
    (hm : μ ≠ 0) {W : WhiteNoise P F}
    (hx : Gaussian.WeakSolution W γ μ X u) (hy : Gaussian.WeakSolution W γ μ Y v) :
    EveryVersion P F X Y u v (SHEClosed.Joint.scaling 2 γ) ρ := by
  refine ⟨error_sequence ((gaussian_iff hm).mpr hx).paths ((gaussian_iff hm).mpr hy).paths _,?_⟩
  exact fun _ e => (small_iff_section e).mpr (white_integrated_paper hg q μ hm W hx hy)

theorem jump_integrated_versions (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) (hm : μ ≠ 0) {D : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution D γ μ X u) (hy : Stable.LocalWeakSolution D γ μ Y v) :
    EveryVersion P F X Y u v (SHEClosed.Joint.scaling a.val γ) ρ := by
  refine ⟨error_sequence ((stable_iff hm).mpr hx).paths ((stable_iff hm).mpr hy).paths _,?_⟩
  exact fun _ e => (small_iff_section e).mpr (jump_integrated_paper a hg q μ hm D hx hy)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.local_sections
#print axioms CriticalGeometry.DF5.local_sections
#check @CriticalGeometry.DF5.white_local_sections
#print axioms CriticalGeometry.DF5.white_local_sections
#check @CriticalGeometry.DF5.jump_local_sections
#print axioms CriticalGeometry.DF5.jump_local_sections
#check @CriticalGeometry.DF5.white_integrated_versions
#print axioms CriticalGeometry.DF5.white_integrated_versions
#check @CriticalGeometry.DF5.jump_integrated_versions
#print axioms CriticalGeometry.DF5.jump_integrated_versions
