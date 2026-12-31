import DotL30Weighted

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30 (SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]

open Unified.Laplace30 (all_starts_B106 white_read_family marked_read_family)

theorem white_inputs (N : WhiteNoise Q G)
    (ok : RootAux.Admissible 2 γ) (cor : Correlation (.white N) γ)
    {P : Fixed 2 → Measure WhiteData} {F : Fixed 2 → Reader WhiteData}
    (hf : ∀ b, ∃ (K : Laws WhiteData) (_ : IsMarkovKernel K),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) (P b) K (F b)) :
    Readable.{u} γ P F ∧ Weighted P F := by
  have mf : ∀ b, Measurable (F b) := by
    intro b
    obtain ⟨K,hK,hr⟩ := hf b
    exact hr.measurable
  refine ⟨⟨mf,?_⟩, weighted_of_input cor mf ?_ (whiteRecord N) ?_⟩
  · intro b s
    obtain ⟨K,hK,hr⟩ := hf b
    exact white_read_family N b ok hr s
  · intro b
    obtain ⟨K,hK,hr⟩ := hf b
    exact hr.ordered
  · intro b μ
    obtain ⟨K,hK,hr⟩ := hf b
    obtain ⟨X,x,hx,_⟩ := all_starts_B106 (.white N) (ofFixed b) ok μ
    exact ⟨X,x,hx,Strong.white_original (b:=b) hx hr⟩

theorem marked_inputs {δ : Stable.Index} (N : Stable.MarkedPRM δ Q G)
    (ok : RootAux.Admissible δ.val γ) (cor : Correlation (.marked N) γ)
    {P : Fixed δ.val → Measure MarkedData} {F : Fixed δ.val → Reader MarkedData}
    (hf : ∀ b, ∃ (K : Laws MarkedData) (_ : IsMarkovKernel K),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) (P b) K (F b)) :
    Readable.{u} γ P F ∧ Weighted P F := by
  have mf : ∀ b, Measurable (F b) := by
    intro b
    obtain ⟨K,hK,hr⟩ := hf b
    exact hr.measurable
  refine ⟨⟨mf,?_⟩, weighted_of_input cor mf ?_ (fullArray N .all) ?_⟩
  · intro b s
    obtain ⟨K,hK,hr⟩ := hf b
    exact marked_read_family N b ok hr s
  · intro b
    obtain ⟨K,hK,hr⟩ := hf b
    exact hr.ordered
  · intro b μ
    obtain ⟨K,hK,hr⟩ := hf b
    obtain ⟨X,x,hx,_⟩ := all_starts_B106 (.marked N) (ofFixed b) ok μ
    exact ⟨X,x,hx,Strong.marked_original_map (b:=b) hx hr⟩

end Link30
end DotIntegrals.Localized
end
