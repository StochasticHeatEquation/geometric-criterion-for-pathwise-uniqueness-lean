import DotLocalizedTuning

/-! All quantifiers on regularizations, finite tests, starts and same-driver pairs. -/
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

universe u w
variable {I : Type u} {E : Type} [MeasurableSpace E] {d : Data}

/-- The only analytic inputs still requested from the three direct
predecessors. The order inequality is needed only for indicators. -/
structure Inputs (d : Data) (l : Filter I) (P : I → Measure E) (F : I → Reader E) : Prop where
  short : LocalShort l P F d.K d.a
  order : ∀ n, OrderTests (P n) (F n)
  convex : ∀ n t R ε, 8 ≤ R → 0 < ε → ConvexTest (P n) (F n) t R ε
  lower : ∀ (t : Query) (R : ℝ), 8 ≤ R → ∀ᶠ n in l, ∀ μ, avg d.H μ ≤ d.C →
    Real.exp (-budget d.U d.B d.H R) ≤ lap (P n) (F n) t.v (t.big R) μ
  upper : ∀ n (t : Query) (A : ℝ), 1 ≤ A → ∀ π : ProbabilityMeasure ℝ,
    Integrable (fun y : ℝ => y^2) (π : Measure ℝ) →
    (∫ y, y^2 ∂(π : Measure ℝ)) ≤ 1 →
    lap (P n) (F n) t.v t.unit (A.toNNReal • π.toFiniteMeasure) ≤ highCost d.D d.c d.γ A

variable {l : Filter I} {P : I → Measure E} [∀ n, IsProbabilityMeasure (P n)] {F : I → Reader E}

theorem Inputs.bound (h : Inputs d l P F)
    (flow : ∀ n, Flow (P n) (F n)) (heat : ∀ n, MeanHeat (P n) (F n))
    (p : Tuning d) (S : Set Query) (hs : S.Finite) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in l, ∀ t ∈ S, ∀ x : Located (region p.R 0),
      permitted d.H d.C x.p →
      p.slope * amount univ x.p - δ ≤
        valAt (P n) (F n) t.v (payment (t.full p.R p.ε) (t.small p.R)) x.p := by
  have hA := zero_lt_one.trans_le p.ha
  have hH : 32 ≤ d.H := (le_max_left _ _).trans d.hH
  choose J hJ using eventual_controls p.hr p.he d.hk hA p.N p.hn p.half
    flow h.order h.short
  have hstart : ∀ t ∈ S, ∀ᶠ n in l, ∀ x : Located ((p.grid t).B 0),
      permitted d.H d.C x.p → ∃ u, StartBounds (P n) (F n) ((p.grid t).rem 0)
        (t.small p.R) (t.shell p.R) (penalty p.ε) x.p u p.A p.m := by
    intro t _
    filter_upwards [h.lower t p.R p.hr] with n low
    intro x hx
    rw [p.start_time]
    exact (flow n).start (heat n) (h.order n) p.hr hH p.ha p.cost p.penalty
      (h.convex n t p.R p.ε p.hr p.he)
      (fun μ hh => p.lower.trans (low μ hh))
      (fun π hi he => (h.upper n t p.A p.ha π hi he).trans p.upper) x hx
  have hh := finite_uniform (m:=p.m) hA S hs p.grid (fun t => t.small p.R)
    (fun t => t.shell p.R) (fun _ => penalty p.ε) J (fun _ _ => p.small) flow
    (fun _ => permitted d.H d.C) (fun t _ => hJ t) hstart δ hd
  filter_upwards [hh] with n hn
  intro t ht x hx
  have hx' := hn t ht x hx
  rw [p.start_time] at hx'
  exact hx'

def initial {R : ℝ} (μ ν : State) (hs : ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0) :
    Located (region R 0) where
  p := (μ,μ+ν)
  ord := by
    change μ.toMeasure ≤ μ.toMeasure + ν.toMeasure
    apply Measure.le_iff'.mpr
    intro A
    rw [add_apply]
    exact le_self_add
  outside := by
    change μ.toMeasure.restrict (region R 0)ᶜ = (μ.toMeasure+ν.toMeasure).restrict (region R 0)ᶜ
    rw [region_zero,Measure.restrict_add,Measure.restrict_eq_zero.mpr hs,add_zero]

theorem initial_mass {R : ℝ} {μ ν : State} {hs : ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0} :
    amount univ (initial (R:=R) μ ν hs).p = (ν.mass:ℝ) := by
  change (μ.toMeasure + ν.toMeasure).real univ - μ.toMeasure.real univ = _
  rw [measureReal_add_apply,add_sub_cancel_left]
  rfl

/-- A threshold uniform over both initial measures and every physical
realization of the indicated pair law, for each fixed finite test family. -/
theorem Inputs.target (h : Inputs d l P F)
    (flow : ∀ n, Flow (P n) (F n)) (heat : ∀ n, MeanHeat (P n) (F n))
    (p : Tuning d) (S : Set Query) (hs : S.Finite) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in l, ∀ t ∈ S, ∀ μ ν : State,
      avg d.H μ ≤ d.C → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
      ∀ {Ω : Type w} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
        (Z : Ω → States), Measurable Z →
        Q.map Z = (P n).map (states (F n) (μ,μ+ν) t.v) →
        p.slope * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t p.R p.ε (Z ω) ∂Q := by
  filter_upwards [h.bound flow heat p S hs δ hd] with n hn
  intro t ht μ ν hm hc hz hz' Ω m Q hQ Z hZ law
  let x := initial (R:=p.R) μ ν hc
  have mass : amount univ x.p = (ν.mass:ℝ) := initial_mass
  have ok : permitted d.H d.C x.p := by
    unfold permitted
    rw [mass]
    exact ⟨hm,NNReal.coe_pos.mpr hz,by exact_mod_cast hz'⟩
  have hv := hn t ht x ok
  rw [mass,(flow n).physical_ball t p.hr p.ε x.ord hZ law] at hv
  exact hv

end DotIntegrals.Localized
end
