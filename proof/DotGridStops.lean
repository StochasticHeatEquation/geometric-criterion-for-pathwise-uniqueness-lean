import DotGridPair
import DotGridHalf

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


/-- The branch and its exhaustion threshold may depend on the clock.
No simultaneous statement in an uncountable time interval is needed. -/
def Stops (α γ : ℝ) : Prop :=
  ∀ s : ℝ≥0, 1 ≤ s → s ≤ 2 → ∀ᶠ b in regularLimit α,
    LocalizedIto.{u} (ofFixed b) γ s ∨ RawIto.{u} (ofFixed b) γ s

theorem stops_of_route (h : LowerRoute.{u} α γ) : Stops.{u} α γ := by
  intro s hs hs'
  rcases h with h | h
  · exact Eventually.of_forall fun b => Or.inl (h b s hs hs')
  · exact Eventually.of_forall fun b => Or.inr (h b s hs hs')

theorem mixed_lower (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) (stop : Stops.{u} α γ) :
    ∃ U, 0 < U ∧ LowPrices.{u} α γ H C₀ U := by
  let L := Real.sqrt (24*(2/(α-α*γ)))
  obtain ⟨U,hU,weighted⟩ := reader_lower.{u} ha hg hH hC
  obtain ⟨V,_,raw⟩ := raw_coarse_lower.{u} ha hg hH hC
  refine ⟨max U V,hU.trans_le (le_max_left _ _),?_⟩
  intro E m P F hr t R hR
  filter_upwards [regular_small t.pos (R+L),stop t.v t.hv t.hv'] with b hb hi
  intro μ hm
  unfold budget
  rw [one_mul]
  have nn : 0 ≤ 1+R+Real.exp (R^2/H) := by linarith [Real.exp_pos (R^2/H)]
  rcases hi with hw | hu
  · refine le_trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left U V) nn))) ?_
    exact weighted b t.v t.hv t.hv' E (P b) (F b) (hr.1 b) (hr.2 b t.v)
      hw R t.η (by linarith) t.pos t.le hb.1 hb.2 μ hm
  · have h1 : 1 ≤ (t.v:ℝ) := by exact_mod_cast t.hv
    have h2 : (t.v:ℝ) ≤ 2 := by exact_mod_cast t.hv'
    have h' := raw (ofFixed b) _ h1 h2 _ (hr.2 b t.v) hu μ hm
      R t.η (by linarith) t.pos t.le hb.1 hb.2
    rw [window_price_eq (hr.1 b) t.v t.pos
      (show MeasurableSet (Metric.ball (0:ℝ) R) from ball_borel R)] at h'
    exact (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right U V) nn))).trans h'

def UpperInput (α γ : ℝ) : Prop :=
  ∃ c C, 0 < c ∧ 0 < C ∧ (Half.{u} α γ c C ∨ ProfileTail.{u} α γ c C)

def PairInput (α γ : ℝ) : Prop :=
  AllCorrelation.{u} α γ ∨ SinglePair.{u} α γ

theorem use_pairs (ok : RootAux.Admissible α γ) (hp : PairInput.{u} α γ) :
    AllCorrelation.{u} α γ :=
  by
    rcases hp with h | h
    · exact h
    · exact actual_heat ok h

theorem with_stops (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H) (hC : 0 ≤ C₀)
    (bound : UpperInput.{u} α γ)
    (ito : Stops.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩) :
    ∃ d : Data, d.γ = γ ∧ d.H = H ∧ d.C = C₀ ∧
      ∀ (E : Type) [MeasurableSpace E] (P : Fixed α → Measure E) (F : Fixed α → Reader E),
        Readable.{u} γ P F → Weighted P F → Predecessors d P F := by
  obtain ⟨c,C,hc,hC',hb⟩ := bound
  have bridge : Half.{u} α γ c C := hb.elim id (actual_half ok)
  have ha : 1 < α ∧ α ≤ 2 := ⟨ok.lower,ok.upper⟩
  have hg : 1/α ≤ γ ∧ γ < 1 := ⟨ok.power,ok.sub⟩
  obtain ⟨U,hU,lo⟩ := mixed_lower ha hg ((le_max_left 32 _).trans hH) hC ito
  obtain ⟨K,hK,hs,hconv⟩ := comparisons ha hg pass
  let d : Data := ⟨γ,ok.pos.le,ok.sub,H,C₀,hC,1,hH,U,hU.le,2*C,by positivity,
    coarseRate 1 c (powerIndex α γ) γ,coarseRate_pos 1 hc _ _,
    K,zero_le_one.trans hK,powerIndex α γ + 1/2⟩
  refine ⟨d,rfl,rfl,rfl,?_⟩
  intro E m P F hr hw
  exact ⟨hs E P F hr,hw,hconv E P F hr,lo E P F hr,upper ha hg hc hC' bridge hr⟩


end FixedGrid

end Link30
end DotIntegrals.Localized
end
