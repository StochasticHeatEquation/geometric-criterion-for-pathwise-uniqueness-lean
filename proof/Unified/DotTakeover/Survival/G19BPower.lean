import Unified.DotTakeover.Survival.G19BBridge

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

open Unified.Local17.Physical

set_option maxHeartbeats 1200000 in
theorem physical_laplace_slab (h : PhysicalData P F X u p)
    (ht : 0 < t) (hR : 4 ≤ R) (hc : 0 < C) (ne : J.Nonempty) (ord : J.OrdConnected)
    (wd : shortWidth J t)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee (p.a-p.j))
    (cost : clockFactor (p.a-p.j) * nearPrice R p.a p.j ≤ C)
    (bal : (k+1/2)*(p.a-p.j) = (3-p.j)/2) (n : ℕ) :
    LaplaceSlab P F X J R t k (p.a-p.j) p.j C n := by
  intro E me
  have pn : 0 ≤ nearPrice R p.a p.j := by
    have pf := floorHeat_pos
    have pl := nearLength_pos hR
    unfold nearPrice
    positivity
  refine ⟨nearPrice R p.a p.j,pn,cost,?_⟩
  intro i
  let l := Unified.Local18.probe (barrier (p.a-p.j) p.j C n) i
  have hl : 0 < l := by
    have := barrier_pos hc (p.a-p.j) p.j
    unfold l Unified.Local18.probe barrier stepRatio
    positivity
  let q := bandProbe ht (stage_fin ne wd R n) hl k n
  dsimp only
  rw [sub_add_cancel]
  exact ⟨paidClock X u p q (smoothPole t n) l (baseAt t n) t.toNNReal,
    band_both h ht hR hl ne ord wd wide bal n me⟩

theorem physical_laplace {γ : ℝ} (h : PhysicalData P F X u p)
    (hj : p.j = p.a*γ) (hg : γ < 1)
    (hR : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C p.a γ) :
    laplaceData P F X p.a γ R C := by
  have b := Local17.Rescale.scalingBalance (zero_lt_one.trans_le p.ha) hg
  have bal : (powerIndex p.a γ + 1/2) * (p.a - p.j) = (3-p.j)/2 := by
    rw [hj]
    linarith
  obtain ⟨wide,cost⟩ := spec
  intro t ht J ne ord wd n
  rw [← hj]
  exact physical_laplace_slab h ht hR hc ne ord wd
    (by rw [hj]; exact wide) (by rw [hj]; exact cost) bal n

set_option maxHeartbeats 1800000 in
theorem power_laplace [F.IsComplete P] [F.IsRightContinuous] {α γ : ℝ} {K : Local17.Physical.Law}
    (hR : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C α γ)
    (sol : Theory15.BoundaryPower P F μ X u K α γ) :
    laplaceData P F X α γ R C := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨a,N,h,rfl,rfl⟩
  · exact physical_laplace (p := Resolve.white γ h.admissible) (γ := γ) (u := u)
      (physical_power (p := Resolve.white γ h.admissible) (μ := μ)
        (white_evolution (Local17.Zoom.start_of_weak h)))
      rfl h.admissible.2 hR hc spec
  exact physical_laplace (p := Resolve.jump a γ h.admissible) (γ := γ) (u := u)
    (physical_power (p := Resolve.jump a γ h.admissible) (μ := μ)
      (jump_evolution (Local17.Zoom.Jump.start_of_local h)))
    rfl h.admissible.2 hR hc spec

/-- The constants precede the probability space, initial state and solution.
    StepConclusion spells out the three original conditional inequalities. -/
theorem interval_survival_step_all {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    let d := α-α*γ
    let j := α*γ
    ∃ R C : ℝ, 4 ≤ R ∧ 0 < C ∧ 0 < barrierStart d j C ∧
      0 < 6*smallFee d ∧ 6*smallFee d < (2:ℝ)^(-1/d) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Local17.Physical.Law},
        Theory15.BoundaryPower P F μ X u K α γ →
        ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
          ∀ n, StepConclusion P F X J R t (powerIndex α γ) d j C n := by
  obtain ⟨R,C,hr,hc,spec⟩ := choose_constants α γ
  obtain ⟨e,hθ,bθ⟩ := step_parameters (exponent_data ha hg).1 hc (α*γ)
  refine ⟨R,C,hr,hc,e,hθ,bθ,?_⟩
  intro Ω m P pr F ic rc μ X u K sol
  exact (power_step_of_laplace ha hg hr hc sol (power_laplace hr hc spec sol)).2

/-- The middle inequality, directly as an inequality of conditional expectations. -/
theorem interval_survival_second [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {K : Local17.Physical.Law} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hR : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C α γ)
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (ht : 0 < t) (ne : J.Nonempty) (ord : J.OrdConnected) (wd : shortWidth J t) (n : ℕ) :
    let U := stageExit X J R t (powerIndex α γ) (α-α*γ) (α*γ) C n
    let M := amount X J R t
    P[Uᶜ.indicator (M (n+1)) | F (pastTime t n).toNNReal] ≤ᵐ[P]
      fun w => 6*smallFee (α-α*γ)*M n w :=
  ((power_step_of_laplace ha hg hR hc sol (power_laplace hR hc spec sol)).2
    t ht J ne ord wd n).2.1

end SHEUnified.Group19
end

#check @SHEUnified.Group19.physical_laplace_slab
#print axioms SHEUnified.Group19.physical_laplace_slab
#check @SHEUnified.Group19.physical_laplace
#print axioms SHEUnified.Group19.physical_laplace
#check @SHEUnified.Group19.power_laplace
#print axioms SHEUnified.Group19.power_laplace
#check @SHEUnified.Group19.interval_survival_step_all
#print axioms SHEUnified.Group19.interval_survival_step_all
#check @SHEUnified.Group19.interval_survival_second
#print axioms SHEUnified.Group19.interval_survival_second
