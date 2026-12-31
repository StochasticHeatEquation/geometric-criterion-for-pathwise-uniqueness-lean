import DotGridBound
import DotGridStops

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
namespace FixedGrid
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]

/-- One B106 family of terminal prices. Its actual fixed-grid short
price residual controls all physical pairs, even on other spaces. -/
theorem physical_grid (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (bound : UpperInput.{u} α γ) (ito : Stops.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (pair : PairInput.{u} α γ) (D₀ : ClockRoot.Driver Q G α) :
    ∃ d : Data, d.γ = γ ∧ d.H = H ∧ d.C = max C₀ 0 ∧
    ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Fixed α → Measure A) (f : Fixed α → Reader A),
      Readable.{u} γ ρ f ∧ (∀ b, IsProbabilityMeasure (ρ b)) ∧
      ∀ S : Set Query, S.Finite →
        Tendsto (fun b => residual (tuning d) S (ρ b) (f b)) (regularLimit α) (𝓝 0) ∧
        ∀ᶠ b in regularLimit α,
          PriceBound.{u} γ H C₀ (tuning d).R (tuning d).ε (tuning d).slope S
            (residual (tuning d) S (ρ b) (f b)) b := by
  obtain ⟨d,hγ,hH₁,hC₁,make⟩ := with_stops ok hH (le_max_right C₀ 0) bound ito pass
  refine ⟨d,hγ,hH₁,hC₁,?_⟩
  cases D₀ with
  | white N =>
    choose ρ ip K hK f hh using fun b : Fixed 2 => white_flow N b.regular ok
    letI : ∀ b, IsProbabilityMeasure (ρ b) := ip
    have hf : ∀ b, ∃ (M : Laws WhiteData) (_ : IsMarkovKernel M),
        RepresentsFamily (WhiteLaw.{0} b.regular γ) (ρ b) M (f b) :=
      fun b => ⟨K b,hK b,(hh b).1⟩
    obtain ⟨hr,hw⟩ := white_inputs N ok (use_pairs ok pair (.white N)) hf
    have flow : ∀ b, Flow (ρ b) (f b) := fun b => (hh b).2.1
    have heat : ∀ b, MeanHeat (ρ b) (f b) := fun b => (hh b).2.2.1
    have h := (make _ ρ f hr hw).inputs flow heat
    refine ⟨WhiteData,inferInstance,ρ,f,hr,ip,?_⟩
    intro S hs
    refine ⟨residual_limit (tuning d) hs flow h.short,?_⟩
    filter_upwards [finite_target.{u,0} h flow heat (tuning d) hs] with b hb
    intro t ht μ ν hm hν hz hz' Ξ m' P hp L iL jL D
    obtain ⟨W,e⟩ := as_white D rfl
    rw [eq_of_heq e]
    intro Y X y x hy hx
    have iy : Measurable (Y t.v) := ((Unified.Laplace30.scheme_data hy).adapted t.v).mono (L.le _) le_rfl
    have ix : Measurable (X t.v) := ((Unified.Laplace30.scheme_data hx).adapted t.v).mono (L.le _) le_rfl
    have law := (hh b).2.2.2.2 W (μ,μ+ν) hy hx t.v
    have h0 : avg d.H μ ≤ d.C := by
      rw [hH₁,hC₁]
      exact hm.trans (le_max_left _ _)
    exact hb t ht μ ν h0 hν hz hz' _ (iy.prodMk ix) law
  | @marked ι N =>
    choose ρ ip K hK f hh using fun b : Fixed ι.val => marked_flow N b.regular ok
    letI : ∀ b, IsProbabilityMeasure (ρ b) := ip
    have hf : ∀ b, ∃ (M : Laws MarkedData) (_ : IsMarkovKernel M),
        RepresentsFamily (MarkedLaw.{0} (α:=ι) b.regular γ) (ρ b) M (f b) :=
      fun b => ⟨K b,hK b,(hh b).1⟩
    obtain ⟨hr,hw⟩ := marked_inputs N ok (use_pairs ok pair (.marked N)) hf
    have flow : ∀ b, Flow (ρ b) (f b) := fun b => (hh b).2.1
    have heat : ∀ b, MeanHeat (ρ b) (f b) := fun b => (hh b).2.2.1
    have h := (make _ ρ f hr hw).inputs flow heat
    refine ⟨MarkedData,inferInstance,ρ,f,hr,ip,?_⟩
    intro S hs
    refine ⟨residual_limit (tuning d) hs flow h.short,?_⟩
    filter_upwards [finite_target.{u,0} h flow heat (tuning d) hs] with b hb
    intro t ht μ ν hm hν hz hz' Ξ m' P hp L iL jL D
    obtain ⟨W,e⟩ := as_marked D ι rfl
    rw [eq_of_heq e]
    intro Y X y x hy hx
    have iy : Measurable (Y t.v) := ((Unified.Laplace30.scheme_data hy).adapted t.v).mono (L.le _) le_rfl
    have ix : Measurable (X t.v) := ((Unified.Laplace30.scheme_data hx).adapted t.v).mono (L.le _) le_rfl
    have law := (hh b).2.2.2.2 W (μ,μ+ν) hy hx t.v
    have h0 : avg d.H μ ≤ d.C := by
      rw [hH₁,hC₁]
      exact hm.trans (le_max_left _ _)
    exact hb t ht μ ν h0 hν hz hz' _ (iy.prodMk ix) law

end FixedGrid

end Link30
end DotIntegrals.Localized
end
