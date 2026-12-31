import STV8Prefix

/-! The actual L15 trial already contains the local backward survival
tests. Their nonnegativity, endpoints and bounds imply the required
supermartingale. Only one observation at physical time two will need
an equality of expectations. -/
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

variable {a h : ℝ} (p' : Trial P F q H a K C h)

def elapsedMass := fun v : ℝ≥0 => p'.mass (v+p'.t)
def elapsedFull := fun v : ℝ≥0 => p'.M (v+p'.t)

theorem in_cut {v : ℝ≥0} (hv : v ≤ 2-p'.t) : v+p'.t ∈ Icc p'.t 2 :=
  ⟨le_add_self,(add_le_add_left hv _).trans_eq (tsub_add_cancel_of_le p'.time)⟩

omit [IsProbabilityMeasure P] in
theorem cut_clock (v : ℝ≥0) : post F p'.t v = F (v+p'.t) :=
  (Shift.const F p'.t v).trans (by rw [add_comm])

theorem trial_martingale : MartingaleTo P (post F p'.t) (elapsedFull p') (2-p'.t) := by
  constructor
  · intro v hv
    rw [cut_clock]
    exact p'.mart.1 ⟨_,in_cut p' hv⟩
  · intro v hv
    exact p'.mart.integrable ⟨_,in_cut p' hv⟩
  · intro r v hrv hv
    rw [cut_clock]
    exact p'.mart.condExp_ae_eq (i:=⟨_,in_cut p' (hrv.trans hv)⟩)
      (j:=⟨_,in_cut p' hv⟩) (show r+p'.t ≤ v+p'.t from add_le_add_left hrv _)

omit [IsProbabilityMeasure P] in
theorem trial_nonneg {r : ℝ≥0} (hr : r ∈ Icc p'.t 2) : 0 ≤ᵐ[P] p'.mass r := by
  filter_upwards [p'.xn r hr,p'.endpoint r hr] with w hn he
  exact (hn r ⟨hr.1,le_rfl⟩).trans_eq he

theorem trial_meas [F.IsComplete P] {r : ℝ≥0} (hr : r ∈ Icc p'.t 2) :
    Measurable[F r] (p'.mass r) := by
  intro B hb
  refine complete_event (P:=P) (p'.xm r hr r ⟨hr.1,le_rfl⟩ hb) ?_
  filter_upwards [p'.endpoint r hr] with w hw
  exact (show p'.mass r w ∈ B ↔ p'.X r r w ∈ B by rw [hw])

theorem trial_integrable [F.IsComplete P] {r : ℝ≥0} (hr : r ∈ Icc p'.t 2) :
    Integrable (p'.mass r) P := by
  have hm : Integrable (p'.M r) P := p'.mart.integrable ⟨r,hr⟩
  exact hm.mono_nonneg ((trial_meas p' hr).mono (F.le _) le_rfl).aestronglyMeasurable
    (trial_nonneg p' hr) (p'.dom r hr)

theorem trial_cond_le [F.IsComplete P] {r v : ℝ≥0} (hr : p'.t ≤ r) (hrv : r ≤ v) (hv : v ≤ 2) :
    P[p'.mass v | F r] ≤ᵐ[P] p'.mass r := by
  have hv' : v ∈ Icc p'.t 2 := ⟨hr.trans hrv,hv⟩
  have h := FarPair.condLocal hr hrv (p'.xm v hv' r ⟨hr,hrv⟩) (p'.loc v hv') (p'.xn v hv')
  have hnv := trial_nonneg p' hv'
  have he := p'.endpoint v hv'
  have hx : 0 ≤ᵐ[P] p'.X v v := hnv.trans he.symm.le
  have hxi := (trial_integrable p' hv').congr he.symm
  filter_upwards [h,condLExp_ofReal (F r) hxi hx,condExp_congr_ae (m:=F r) he,
    p'.bound v hv' r ⟨hr,hrv⟩,trial_nonneg p' ⟨hr,hrv.trans hv⟩] with w h₁ h₂ h₃ h₄ h₅
  rw [h₂,h₃] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff h₅).mp (h₁.trans (ENNReal.ofReal_le_ofReal h₄))

theorem trial_super [F.IsComplete P] : SuperTo P (post F p'.t) (elapsedMass p') (2-p'.t) := by
  constructor
  · intro v hv
    rw [cut_clock]
    exact (trial_meas p' (in_cut p' hv)).stronglyMeasurable
  · intro v hv
    exact trial_integrable p' (in_cut p' hv)
  · intro r v hrv hv
    rw [cut_clock]
    exact trial_cond_le p' le_add_self (add_le_add_left hrv _) (in_cut p' hv).2

end DS5.Success.V8
#print axioms DS5.Success.V8.trial_super
#print axioms DS5.Success.V8.trial_martingale
