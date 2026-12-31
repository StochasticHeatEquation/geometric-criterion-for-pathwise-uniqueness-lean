import QZLower
import QZOriginal

/-! One original spectral source suffices for both statements. The numerical
argument needs the stopped tests at a single nonzero start. The weight
argument is uniform over all solutions and nonzero finite starts. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex actualLaw)
open SHEUnified.Group12 (Common WidePrices PaperWitness)
open Theory14 (BoundarySolution)
universe v w
variable {K : Law} {α γ k ρ b D p : ℝ} {μ : FiniteMeasure ℝ}
    {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type w} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem price_at (w : WidePrices K k ρ) (hd : 128 ≤ D) (hp : p ∈ Icc (1/8:ℝ) (3/4)) :
    PriceAt K k ρ D p := by
  obtain ⟨A,ha,pr⟩ := w D hd
  exact ⟨A,ha,fun s hs hi ν => pr p hp 8 ⟨by norm_num,le_rfl⟩ s ⟨hs,hi⟩ ν⟩

theorem spectral_read (s : Common K k b ρ H) (w : WidePrices K k ρ) :
    SpectralRead K k ρ H := by
  obtain ⟨_,me,_,dom,_,boxes,eig,_⟩ := s
  exact ⟨me,dom,boxes,eig,
    price_at w (by norm_num) (by norm_num [mem_Icc]),
    price_at w (by norm_num) (by norm_num [mem_Icc])⟩

theorem paper_hits (s : PaperWitness.{v} α γ K ρ H G) (hm : μ ≠ 0) :
    StartHits.{w} K α γ μ ρ :=
  start_hits hm (Local17.Physical.power_half s.1) (spectral_read (paper_common s) (paper_prices s))

end Unified.QuantZoom
