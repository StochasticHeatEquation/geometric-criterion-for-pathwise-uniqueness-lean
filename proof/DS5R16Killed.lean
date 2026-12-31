import DS5R16Canonical

/-! A single stopped measure path fixes the forward mass, every
    backward test and the opening reading. The time-zero measure is
    computed by restriction of the full, unnormalised exit measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 2600000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q : ℝ} {J : ℕ}

structure Origin (Ω : Type u) (K q : ℝ) (J : ℕ) where
  t : ℝ≥0
  x : ℝ
  tx : (5:ℝ)/4 ≤ t ∧ (t:ℝ) ≤ 3/2 ∧ |x| ≤ 1
  δ : Ω → State
  tail : ℝ≥0 → Ω → State
  hk : 0 < K
  small : s J ≤ 1/8

variable (p : Origin Ω K q J)

def Origin.ball := window p.t p.x K q J

def Origin.ν (r : ℝ≥0) (ω : Ω) : State :=
  (if r = p.t then p.δ ω else p.tail r ω).restrict (p.ball r)

def Origin.mass (r : ℝ≥0) (ω : Ω) := (p.ν r ω : Measure ℝ).real univ
def Origin.test (v r : ℝ≥0) (ω : Ω) :=
  ∫ y, FarPair.survival Wiener coord p.ball r v y ∂(p.ν r ω : Measure ℝ)

theorem Origin.time : p.t ≤ 2 := by
  change (p.t:ℝ) ≤ ((2:ℝ≥0):ℝ)
  norm_num
  linarith [p.tx.2.1]

theorem Origin.schedule : FarPair.Schedule PathR Wiener coord p.t p.x p.ball :=
  calendar_schedule p.small p.tx.1 p.hk p.x q

theorem Origin.borel {r : ℝ≥0} (hr : r ∈ Icc p.t 2) : MeasurableSet (p.ball r) := by
  obtain ⟨ρ,_,eq⟩ := p.schedule.balls r hr
  rw [eq]
  exact measurableSet_lt (show Measurable (fun y : ℝ => |y-p.x|) by fun_prop) measurable_const

theorem Origin.entry (ω : Ω) :
    (p.ν p.t ω).toMeasure = (p.δ ω).toMeasure.restrict (p.ball p.t) := by
  rw [Origin.ν,if_pos rfl,FiniteMeasure.restrict_measure_eq]

theorem Origin.support {r : ℝ≥0} (hr : r ∈ Icc p.t 2) (ω : Ω) :
    (p.ν r ω).toMeasure (p.ball r)ᶜ = 0 := by
  rw [Origin.ν,FiniteMeasure.restrict_measure_eq,Measure.restrict_apply (p.borel hr).compl]
  simp

theorem Origin.endpoint {v : ℝ≥0} (hv : v ∈ Icc p.t 2) (ω : Ω) :
    p.test v v ω = p.mass v ω := by
  have diag := funext (FarPair.survival_diag Wiener_brownian p.ball v)
  have eq : (p.ball v).indicator (fun _ => (1:ℝ)) =ᵐ[(p.ν v ω).toMeasure]
      fun _ => (1:ℝ) := by
    filter_upwards [show ∀ᵐ y ∂(p.ν v ω).toMeasure, y ∈ p.ball v from ae_iff.mpr (p.support hv ω)]
      with y hy using indicator_of_mem hy _
  rw [Origin.test,diag,integral_congr_ae eq,integral_const,smul_eq_mul,mul_one]
  rfl

theorem Origin.nonneg (r v : ℝ≥0) (ω : Ω) : 0 ≤ p.test v r ω :=
  integral_nonneg (fun _ => measureReal_nonneg)

theorem Origin.bound (r v : ℝ≥0) (ω : Ω) : p.test v r ω ≤ p.mass r ω := by
  calc
    p.test v r ω ≤ ∫ _y, (1:ℝ) ∂(p.ν r ω).toMeasure :=
      integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg))
        (integrable_const _) (ae_of_all _ (fun _ => measureReal_le_one))
    _ = p.mass r ω := by rw [integral_const,smul_eq_mul,mul_one]; rfl

theorem Origin.adapted {v r : ℝ≥0} (hv : v ∈ Icc p.t 2) (hr : r ∈ Icc p.t v)
    (obs : Measurable[F r] (fun ω => (p.ν r ω).toMeasure)) :
    Measurable[F r] (p.test v r) := by
  have hm : Measurable (FarPair.survival Wiener coord p.ball r v) := p.schedule.borel v hv r hr
  convert ((Measure.measurable_lintegral hm.ennreal_ofReal).comp obs).ennreal_toReal using 1
  funext ω
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => measureReal_nonneg))
    hm.aestronglyMeasurable

structure Stopped (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (p : Origin Ω K q J) (H a A : ℝ) where
  w : Ω → ℝ
  wm : Measurable[F (p.t - (s J).toNNReal)] w
  wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (s J)^a
  cut : Set Ω
  mc : MeasurableSet[F p.t] cut
  M : ℝ≥0 → Ω → ℝ
  mart : Martingale (fun u : Icc p.t (2:ℝ≥0) => M u.val) (interval F p.t 2) P
  mn : ∀ u ∈ Icc p.t 2, 0 ≤ᵐ[P] M u
  exitBound : ∀ᵐ z ∂P, M p.t z ≤ A * (s J)^a
  dom : ∀ u ∈ Icc p.t 2, p.mass u ≤ᵐ[P] M u
  adapted : ∀ r ∈ Icc p.t 2, Measurable[F r] (fun ω => (p.ν r ω).toMeasure)
  localTest : ∀ v ∈ Icc p.t 2, LocalOn P F p.t v (p.test v)

variable {p} (z : Stopped P F p H a A)
def Stopped.trial : Trial P F q H a K A (s J) where
  t := p.t
  x := p.x
  tx := p.tx
  J := p.ball
  step := calendar_step p.small p.tx.1
  w := z.w
  wm := z.wm
  wb := z.wb
  cut := z.cut
  mc := z.mc
  M := z.M
  mart := z.mart
  mn := z.mn
  exitBound := z.exitBound
  mass := p.mass
  dom := z.dom
  X := p.test
  xm := fun v hv r hr => p.adapted (F:=F) hv hr (z.adapted r ⟨hr.1,hr.2.trans hv.2⟩)
  xn := fun v _ => ae_of_all _ (fun ω r _ => p.nonneg r v ω)
  loc := z.localTest
  endpoint := fun v hv => ae_of_all _ (p.endpoint hv)
  bound := fun v _ r _ => ae_of_all _ (p.bound r v)

theorem Stopped.actual :
    z.trial.KilledAt PathR ∧ DS5.Cut.StartReading z.trial p.δ coord Wiener J ∧
      (∀ i ∈ Finset.Icc 1 J, ∀ r ∈ stage J i ((2-z.trial.t : ℝ≥0) : ℝ),
        z.trial.J (r+z.trial.t) = {y | |y-z.trial.x| < K * (s i)^(1/q)}) := by
  refine ⟨⟨inferInstance,Wiener,inferInstance,coord,p.ν,p.schedule,?_,?_,?_⟩,?_,
    window_dyadic p.t p.x K q J⟩
  · exact fun r hr => ae_of_all _ (p.support hr)
  · exact fun _ _ => Filter.EventuallyEq.rfl
  · exact fun _ _ _ _ => ae_of_all _ (fun _ => rfl)
  exact initial_restricted (p:=z.trial) (ν:=p.ν) p.small p.hk (fun _ _ => rfl)
    (ae_of_all _ p.entry) (ae_of_all _ fun _ => rfl)

#print axioms Origin.entry
#print axioms Origin.endpoint
#print axioms Stopped.trial
#print axioms Stopped.actual
end DS5.RealRows
