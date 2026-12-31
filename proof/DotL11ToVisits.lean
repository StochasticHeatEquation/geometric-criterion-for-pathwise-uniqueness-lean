import DotL30Limit
import Unified.VisitPair.Family

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem
open Unified Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.VisitPair.L11

open DotIntegrals.Localized (Query avg payoff regularLimit smallAt eventually_regular horizon)
open DotIntegrals.Localized.Link30 (PriceBound Comparison LowerRoute Half AllCorrelation)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w
variable {α γ H C R B : ℝ} {ε : ℝ≥0}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def query (v : Slot) : Query :=
  ⟨v.1.val,v.1.property.1,v.1.property.2,v.2.val,v.2.property.1,v.2.property.2⟩

theorem at_zero (h : ℝ) (μ : State) : heat h 0 μ = avg h μ := by
  simp only [heat,HeatStart.evolve,zero_sub,heatKernel_neg,avg]

theorem open_ball (r : ℝ) : ball 0 r = DotIntegrals.Localized.ball r := by
  ext x
  simp only [ball,DotIntegrals.Localized.ball,mem_Ioo,Metric.mem_ball,Real.dist_eq,
    sub_zero,zero_sub,zero_add,abs_lt]

theorem total_mass (ν : State) : total ν = (ν.mass:ℝ) := rfl

theorem unit_price (t : Trial.{w} α γ) (v : Slot) (R : ℝ) (ε : ℝ≥0) :
    localized t.P t.X t.Y v.1.val R ε v.2.val =
      ∫ ω, payoff (query v) R ε (t.Y v.1.val ω,t.X v.1.val ω) ∂t.P := by
  unfold localized
  apply integral_congr_ae
  filter_upwards with ω
  simp only [gap,full,wide,Z,core,diff,mass,open_ball,at_zero,payoff,
    DotIntegrals.Localized.amount,query,avg]

/-- The radius is n+1 to include the n=0 case of the L11 threshold. -/
theorem near_of_regular {p : Trial.{w} α γ → Prop} {A : Strong.Fixed α → Prop}
    (h : ∀ᶠ b in regularLimit α, A b) (huse : ∀ t : Trial.{w} α γ, A t.b → p t) :
    Near p := by
  obtain ⟨n,hn⟩ := eventually_regular.mp h
  refine ⟨1/((n:ℝ)+1),(n:ℝ)+1,by positivity,by positivity,?_⟩
  intro t ht
  have hle : (n:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  exact huse t (hn _ ⟨ht.2.1,(Icc_subset_Icc (neg_le_neg hle) hle).trans ht.2.2⟩)

/-- Conversion of the actual filtered bound. No replacement of the pair by
a product law, and no division by the initial increment mass. -/
theorem of_error (e : Set Query → Strong.Fixed α → ℝ)
    (h : ∀ S : Set Query, S.Finite →
      (∀ b : Strong.Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α, PriceBound.{w} γ H C R ε B S (e S b) b) :
    LocalInput.{w} α γ H C R ε B := by
  intro v d hd
  let S : Set Query := {query v}
  obtain ⟨_,he,hb⟩ := h S (finite_singleton _)
  refine near_of_regular (hb.and (he.eventually (gt_mem_nhds hd))) ?_
  intro t ht hm hz
  have hμ : avg H t.μ ≤ C := (at_zero H t.μ).symm.le.trans hm
  rw [total_mass] at hz
  have hν : 0 < t.ν.mass := NNReal.coe_pos.mp hz
  have hsize : t.ν.mass ≤ 1 := by
    have h' := t.size
    rw [total_mass] at h'
    exact_mod_cast h'
  have hv := ht.1 (query v) (mem_singleton _) t.μ t.ν hμ t.supp hν hsize t.d t.y t.x
  have herr : e S t.b < d := ht.2
  rw [unit_price t v R ε,total_mass]
  exact (sub_le_sub_left herr.le _).trans hv

theorem local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : ∃ c D, 0 < c ∧ 0 < D ∧ Half.{w} α γ c D)
    (ito : LowerRoute.{w} α γ)
    (pass : Comparison.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{w} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B := by
  intro C _
  obtain ⟨R,ε,B,e,hR,hε,hB,h⟩ :=
    DotIntegrals.Localized.Link30.localized (C₀:=C) ok hH br ito pass cor
  exact ⟨R,ε,B,hR,NNReal.coe_pos.mpr hε,hB,of_error e h⟩

theorem visits (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : ∃ c D, 0 < c ∧ 0 < D ∧ Half.{w} α γ c D)
    (ito : LowerRoute.{w} α γ)
    (pass : Comparison.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{w} α γ)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (sh : ShortInput.{w} α γ a L)
    (modi : ∀ C₂ : ℝ, 0 < C₂ → ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E) :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ c C, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U :=
  two_visits ((le_max_left 32 _).trans hH) ha hL sh modi (local_input ok hH br ito pass cor)

end Unified.VisitPair.L11
end
