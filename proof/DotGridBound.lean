import DotGridCost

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
universe u v
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {d : Data} {ρ : Measure E} {f : Reader E} {S : Set Query}

theorem controls {p : Tuning d} (hs : S.Finite) (ot : OrderTests ρ f)
    {t : Query} (ht : t ∈ S) {δ : ℝ} (h : δ ∈ Errors p S ρ f) :
    Controls ρ f (p.grid t) (t.small p.R) (t.shell p.R) (penalty p.ε) p.A
      (δ / ((gridDepth p S:ℝ)+1)) (gridDepth p S) := by
  refine ⟨h.2 t ht,?_,?_,?_⟩
  · intro j _ y
    exact ot.region (elapsed_pos t j) (region_borel p.R j) (region_borel p.R (j+1)).compl
      (width_nn p.hr (j+1)) (successive_sep p.R j)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (step_exp t p.R j)) (by norm_num)) y
  · intro j _ y
    exact ot.total (elapsed_pos t j) y.ord
  · intro y
    exact ot.shell t (remain_pos t (gridDepth p S)) (region_borel p.R (gridDepth p S))
      (width_nn p.hr (gridDepth p S)) (final_sep p.hr (gridDepth p S))
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (last_exp t p.R (gridDepth p S)))
        (by norm_num : (0:ℝ) ≤ 2)) t.pos.le).trans (common_tail p hs ht)) y

theorem cost_bound [IsProbabilityMeasure ρ] {p : Tuning d} (hs : S.Finite)
    (flow : Flow ρ f) (ot : OrderTests ρ f) {t : Query} (ht : t ∈ S)
    (x : Located (region p.R 0)) (u : State)
    (hstart : StartBounds ρ f t.v (t.small p.R) (t.shell p.R) (penalty p.ε) x.p u p.A p.m) :
    p.slope * amount univ x.p - residual p S ρ f ≤
      valAt ρ f t.v (payment (t.full p.R p.ε) (t.small p.R)) x.p := by
  apply sub_le_comm.mp
  refine le_csInf (errors_nonempty p S flow) ?_
  intro δ hd
  have hδ := hd.1
  have ha := zero_lt_one.trans_le p.ha
  have hδ' : 0 ≤ δ / ((gridDepth p S:ℝ)+1) := by positivity
  have he : (gridDepth p S:ℝ)*(δ / ((gridDepth p S:ℝ)+1)) ≤ δ := by
    calc
      _ ≤ ((gridDepth p S:ℝ)+1)*(δ / ((gridDepth p S:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hδ'
      _ = δ := by field_simp
  have h0 : StartBounds ρ f ((p.grid t).rem 0)
      (t.small p.R) (t.shell p.R) (penalty p.ε) x.p u p.A p.m := by
    rw [p.start_time]
    exact hstart
  have h := flow.bound (a:=p.grid t) x ha hδ' p.small (controls (p:=p) hs ot ht hd) h0
  rw [p.start_time] at h
  exact sub_le_comm.mp ((sub_le_sub_left he _).trans h)

variable {I : Type v} {l : Filter I} {P : I → Measure E} [∀ b, IsProbabilityMeasure (P b)]
  {F : I → Reader E}

theorem finite_target (h : Inputs d l P F)
    (flow : ∀ b, Flow (P b) (F b)) (heat : ∀ b, MeanHeat (P b) (F b))
    (p : Tuning d) (hs : S.Finite) :
    ∀ᶠ b in l, ∀ t ∈ S, ∀ μ ν : State,
      avg d.H μ ≤ d.C → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
        (Z : Ω → States), Measurable Z →
        Q.map Z = (P b).map (states (F b) (μ,μ+ν) t.v) →
        p.slope * (ν.mass:ℝ) - residual p S (P b) (F b) ≤
          ∫ ω, payoff t p.R p.ε (Z ω) ∂Q := by
  have hH : 32 ≤ d.H := (le_max_left _ _).trans d.hH
  apply (Filter.eventually_all_finite hs).mpr
  intro t ht
  filter_upwards [h.lower t p.R p.hr] with b low
  intro μ ν hm hc hz hz' Ω m Q hQ Z hZ law
  let x := initial (R:=p.R) μ ν hc
  have mass : amount univ x.p = (ν.mass:ℝ) := initial_mass
  have ok : permitted d.H d.C x.p := by
    unfold permitted
    rw [mass]
    exact ⟨hm,NNReal.coe_pos.mpr hz,by exact_mod_cast hz'⟩
  obtain ⟨u,hu⟩ := (flow b).start (heat b) (h.order b) p.hr hH p.ha p.cost p.penalty
    (h.convex b t p.R p.ε p.hr p.he)
    (fun μ hh => p.lower.trans (low μ hh))
    (fun π hi he => (h.upper b t p.A p.ha π hi he).trans p.upper) x ok
  have hv := cost_bound (p:=p) hs (flow b) (h.order b) ht x u hu
  rw [mass,(flow b).physical_ball t p.hr p.ε x.ord hZ law] at hv
  exact hv

end FixedGrid

end Link30
end DotIntegrals.Localized
end
