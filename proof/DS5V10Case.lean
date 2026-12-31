import OB28LocalUnitPass

/-! Source-only adaptation of L22 GrowthV10, OrderedCase and MassLikelihood.
    Use the same physical driver in both SchemePaths. The stopped likelihood
    uses initial data, simultaneous order, cadlag trajectories and true
    mass martingales. No fixed-time density regularity is needed here. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Unified.Local16 Unified.Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.DC30
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 3000000
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

structure SchemeCase (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (α γ k c C : ℝ) (J : ℕ) where
  ξ : ℝ
  A : Set ℝ
  d : ℝ
  π : Measure ℝ
  πprob : IsProbabilityMeasure π
  μ : FiniteMeasure ℝ
  ν : FiniteMeasure ℝ
  X : Paths.Process Ω
  Y : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  hξ : 0 < ξ
  interval : A.OrdConnected
  pos : 0 < d
  between : c * (meshScale J : ℝ)^(k+1/2) ≤ d ∧ d ≤ C * (meshScale J : ℝ)^(k+1/2)
  starts : μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π
  fourth : (∫⁻ y, ENNReal.ofReal (y^4) ∂π) ≤ ENNReal.ofReal (C*(meshScale J : ℝ)^2)
  heat : ∀ s ∈ Set.Icc (meshScale J : ℝ) 1, baseHeat ν (100*s) ≤ ENNReal.ofReal (C*s^k)
  driven : ∃ (Z : ClockRoot.Driver P F α) (hB : α < 2 → Bornology.IsBounded A)
      (hf : α = 2 → A = Set.univ),
    let b : SHEClosed.Conditional.Scheme α := .regularized ξ hξ A interval hB hf
    SchemePath Z b γ μ X u ∧ SchemePath Z b γ ν Y v
  ordered : ∀ᵐ w ∂P, ∀ t ≤ (2:ℝ≥0), (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)

theorem SchemeCase.gap (z : SchemeCase P F α γ k c C J) :
    (z.μ.mass : ℝ) - (z.ν.mass : ℝ) = z.d := by
  have := z.πprob
  have hm := congrArg (fun ν : Measure ℝ => (ν Set.univ).toReal) z.starts
  simp only [Measure.add_apply, Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal z.pos.le, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at hm
  change (z.μ.mass : ℝ) = (z.ν.mass : ℝ) + z.d at hm
  linarith

theorem weakData {D : ClockRoot.Driver P F α} {b : SHEClosed.Conditional.Scheme α}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : SchemePath D b γ μ X u) : Paths.WeakData P F α μ X u := by
  cases D with
  | white W => exact (show WhitePath W b γ μ X u from h).data
  | marked N => exact (show MarkedPath N b γ μ X u from h).data

theorem weakLikelihood {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {d : ℝ} {a : ℝ}
    (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (mx : Martingale (fun t ω => ((X (min t 2) ω).mass : ℝ)) F P)
    (my : Martingale (fun t ω => ((Y (min t 2) ω).mass : ℝ)) F P) :
    Likelihood P F X Y d := by
  refine ⟨hd,?_,?_,?_,?_⟩
  · filter_upwards [hx.initial,hy.initial] with ω ha hb
    simp [ratioTwo,Local16.ratio,Local16.massDifference,ha,hb,he,hd.ne']
  · filter_upwards [ho] with ω h t
    apply div_nonneg _ hd.le
    apply sub_nonneg.mpr
    apply NNReal.coe_le_coe.mpr
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
    exact h _ (min_le_right t 2) Set.univ
  · have eq : ratioTwo X Y d = d⁻¹ •
        (fun t ω => ((X (min t 2) ω).mass : ℝ) - (Y (min t 2) ω).mass) := by
      funext t ω
      simp only [ratioTwo,Local16.ratio,Local16.massDifference,Pi.smul_apply,
        smul_eq_mul,div_eq_inv_mul]
    rw [eq]
    exact (mx.sub my).smul _
  · have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
    filter_upwards [hx.cadlag,hy.cadlag] with ω h k
    have hc : IsCadlag (fun t => Local16.ratio X Y d t ω) :=
      ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
        (continuous_id.div_const d)
    intro t
    by_cases ht : t < 2
    · unfold ratioTwo
      rw [min_eq_left ht.le]
      refine (hc.isRightContinuous t).congr' ?_
      filter_upwards [(gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      rw [min_eq_left hs.le]
    · have ht' := le_of_not_gt ht
      unfold ratioTwo
      rw [min_eq_right ht']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (ht'.trans (show t < s from hs).le)]

theorem SchemeCase.same_driver (z : SchemeCase P F α γ k c C J)
    (hg : 1/α ≤ γ) (hu : γ < 1) :
    ∃ (Z : ClockRoot.Driver P F α) (hB : α < 2 → Bornology.IsBounded z.A)
        (hf : α = 2 → z.A = Set.univ),
      let b : SHEClosed.Conditional.Scheme α := .regularized z.ξ z.hξ z.A z.interval hB hf
      SchemePath Z b γ z.μ z.X z.u ∧ SchemePath Z b γ z.ν z.Y z.v  := z.driven

theorem SchemeCase.likelihood
    (z : SchemeCase P F α γ k c C J) (hγ : 1/α ≤ γ) (hγ' : γ < 1) :
    Likelihood P F z.X z.Y z.d := by
  obtain ⟨Z,hB,hf,hx,hy⟩ := z.same_driver hγ hγ'
  have mx := (regularized_bounds hx le_rfl).1.heat.martingale
  have my := (regularized_bounds hy le_rfl).1.heat.martingale
  exact weakLikelihood (weakData hx) (weakData hy)
    z.pos z.gap z.ordered (stop_two mx) (stop_two my)

#print axioms SchemeCase.gap
#print axioms weakData
#print axioms weakLikelihood
#print axioms SchemeCase.same_driver
#print axioms SchemeCase.likelihood
end DS5.V10
