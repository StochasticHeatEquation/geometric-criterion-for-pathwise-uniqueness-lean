import STV8Survival

/-! Only one true backward martingale is used for the mean at a cut.
The supermartingale follows separately from the local tests in Trial. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}
    {δ : Ω → State} {ζ : ℝ≥0 → Ω → State}

open Group06.Disjoint (interval)

omit [IsProbabilityMeasure P] in
theorem centered_increment (e : ExitData p' X θ η δ c) :
    ∀ᵐ w ∂P.restrict p'.cut, initialGap (centeredCut p'.x p'.cut X p'.t θ)
      (centeredCut p'.x p'.cut X p'.t η) w = move p'.x (δ w).toMeasure := by
  filter_upwards [e.difference,ae_restrict_mem (F.le p'.t _ p'.mc)] with w hw hm
  rw [initialGap,centered_initial,centered_initial]
  simp only [exitState,indicator_of_mem hm,hw,move]
  have h : Measurable (fun y : ℝ => y-p'.x) := measurable_id.sub measurable_const
  change Measure.map _ ((X p'.t (η w)).toMeasure + (δ w).toMeasure) - _ = _
  rw [Measure.map_add _ _ h,add_comm,Measure.add_sub_cancel]

theorem backward_conditional
    (hm : Martingale (fun r : Icc p'.t (2:ℝ≥0) => p'.X 2 r.val) (interval F p'.t 2) P) :
    P[elapsedMass p' (2-p'.t) | post F p'.t 0] =ᵐ[P] p'.X 2 p'.t := by
  rw [elapsedMass,tsub_add_cancel_of_le p'.time,cut_clock,zero_add]
  exact (condExp_congr_ae (m:=F p'.t) (p'.endpoint 2 ⟨p'.time,le_rfl⟩).symm).trans
    (hm.condExp_ae_eq (i:=⟨p'.t,le_rfl,p'.time⟩) (j:=⟨2,p'.time,le_rfl⟩)
      (show p'.t ≤ 2 from p'.time))

omit [IsProbabilityMeasure Q] in
theorem brownian_mean_of_edits (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (e : ExitData p' X θ η δ c) (h : DyadicSchedule p')
    (sched : FarPair.Schedule Ξ Q W p'.t p'.x p'.J)
    (init : ∀ᵐ w ∂P.restrict p'.cut,
      (ζ p'.t w).toMeasure = (δ w).toMeasure.restrict (p'.J p'.t))
    (read : ∀ᵐ w ∂P, p'.X 2 p'.t w =
      ∫ y, FarPair.survival Q W p'.J p'.t 2 y ∂(ζ p'.t w).toMeasure)
    (hm : Martingale (fun r : Icc p'.t (2:ℝ≥0) => p'.X 2 r.val) (interval F p'.t 2) P) :
    BrownianMean P (post F p'.t) (centeredCut p'.x p'.cut X p'.t θ)
      (centeredCut p'.x p'.cut X p'.t η) p'.cut (elapsedMass p') W Q J (2-p'.t) K q := by
  apply (ae_restrict_iff' (F.le _ _ p'.mc)).mp
  filter_upwards [ae_restrict_of_ae (backward_conditional hm),ae_restrict_of_ae read,
    init,centered_increment e] with w h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact survival_restricted hJ hj h sched _

omit [IsProbabilityMeasure P] in
theorem elapsed_eq (e : ExitData p' X θ η δ c) :
    ∀ᵐ w ∂P, ∀ v ≤ 2-p'.t, gap (centeredCut p'.x p'.cut X p'.t θ)
      (centeredCut p'.x p'.cut X p'.t η) v w = elapsedFull p' v w := by
  filter_upwards [e.matching] with w hw v hv
  rw [centered_gap]
  exact (hw v hv).symm

theorem elapsed_martingale [F.IsComplete P] (e : ExitData p' X θ η δ c) :
    MartingaleTo P (post F p'.t) (gap (centeredCut p'.x p'.cut X p'.t θ)
      (centeredCut p'.x p'.cut X p'.t η)) (2-p'.t) := by
  have he := elapsed_eq e
  have heq (r : ℝ≥0) (hr : r ≤ 2-p'.t) :
      gap (centeredCut p'.x p'.cut X p'.t θ) (centeredCut p'.x p'.cut X p'.t η) r =ᵐ[P]
        elapsedFull p' r := he.mono fun _ h => h r hr
  have hm := trial_martingale p'
  constructor
  · intro r hr
    refine Measurable.stronglyMeasurable ?_
    intro B hb
    exact complete_event (P:=P) ((hm.adapted r hr).measurable hb)
      ((heq r hr).preimage B)
  · intro r hr
    exact (hm.integrable r hr).congr ((heq r hr).symm)
  · intro r v hrv hv
    exact (condExp_congr_ae (m:=post F p'.t r) (he.mono fun _ h => h v hv)).trans
      ((hm.conditional r v hrv hv).trans (he.mono fun _ h => (h r (hrv.trans hv)).symm))

theorem trial_killed [F.IsComplete P] (e : ExitData p' X θ η δ c)
    (right : RC P (elapsedMass p') (2-p'.t)) :
    KilledTo P (post F p'.t) (centeredCut p'.x p'.cut X p'.t θ)
      (centeredCut p'.x p'.cut X p'.t η) (elapsedMass p') (2-p'.t) := by
  refine ⟨trial_super p',right,fun _ hr => trial_nonneg p' (in_cut p' hr),?_⟩
  intro r hr
  filter_upwards [elapsed_eq e,p'.dom _ (in_cut p' hr)] with w hw hd
  rw [hw r hr]
  exact hd

end DS5.Success.V8
#print axioms DS5.Success.V8.brownian_mean_of_edits
#print axioms DS5.Success.V8.elapsed_martingale
#print axioms DS5.Success.V8.trial_killed
