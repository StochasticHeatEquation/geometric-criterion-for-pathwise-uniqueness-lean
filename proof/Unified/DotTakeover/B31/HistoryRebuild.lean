import Unified.DotTakeover.B31.Base
import Actual.FullSolution
import Actual.Chain

/-! Rebuild from integrated equations at rational endpoints on a fibre.
The density coordinate of the record is the local L¹/L² class. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

abbrev Jet := {f : C_c(ℝ,ℝ) // ContDiff ℝ (↑(⊤ : ℕ∞)) f}
def phi (f : Jet) := f.val.toBoundedContinuousFunction
def lap (f : Jet) := second f.val f.property
def primitive (f : Jet) (q : ℚ) (e : Space) :=
  ∫ t in (0:ℝ)..q, driftResidual (pairing read (phi f)) (pairing read (lap f)) e t

theorem continuous_primitive (f : Jet) {q : ℚ} (hq : 0 < (q:ℝ)) :
    Continuous (primitive f q) :=
  residual_cont coords.toL1Read hq.le (phi f) (lap f)

def startTerm (f : Jet) (q : ℚ) (μ : FiniteMeasure ℝ) :=
  (q:ℝ) * ∫ x, phi f x ∂μ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Space}
    {F : Filtration ℝ≥0 m} {v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {H : ℝ≥0 → Test → Ω → ℝ} {γ : ℝ}

def Ramps (P : Measure Ω) (μ : FiniteMeasure ℝ) (Z : Ω → Space)
    (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ f : Jet, ∀ q : ℚ, 0 < (q:ℝ) → ∀ᵐ ω ∂P,
    primitive f q (Z ω) - startTerm f q μ = rampAt H (phi f) q ω

/- The elementary interval addition lemma is private in AveragedIdentity. -/
theorem integral_add_at {W : Type*} [MeasurableSpace W] {R : Measure W}
    {M : W → ℝ → ℝ} {J : ℚ → W → ℝ} (hibp : TimeIBP R M J)
    (m : ℝ) (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∀ᵐ ω ∂R, (∫ t in (0 : ℝ)..q, m + M ω t) = q * m + J q ω := by
  filter_upwards [hibp.1, hibp.2 q hq] with ω hM hJ
  obtain ⟨N,hN⟩ := exists_nat_gt (q : ℝ)
  have hi : IntervalIntegrable (M ω) volume 0 q := (hM N).mono_set (by
    rw [uIcc_of_le hq.le, uIcc_of_le (hq.trans hN).le]
    exact Icc_subset_Icc le_rfl hN.le)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, hJ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- No midpoint law, weak equation or path regularity is assumed. -/
theorem averaged (hz : represents P read Z v) (hs : Tests P H)
    (hr : Ramps P μ Z H) : Averaged P μ v H := by
  intro f hf
  let j : Jet := ⟨f,hf⟩
  let φ := phi j
  let ψ := lap j
  let a := ∫ x, φ x ∂μ
  let M := fun ω (t : ℝ) => H t.toNNReal (flat φ) ω
  have hb : TimeIBP P M (rampAt H φ) :=
    horizon_ibp H (fun t => H t (flat φ)) φ (hs.path φ) (hs.zero φ) (hs.blocks φ)
  have he (q : ℚ) : ∀ᵐ ω ∂P, 0 < (q:ℝ) → primitive j q (Z ω) =
      ∫ t in (0:ℝ)..q, a + M ω t := by
    by_cases hq : 0 < (q:ℝ)
    · filter_upwards [hr j q hq,integral_add_at hb a q hq] with ω h h' _
      rw [h']
      exact sub_eq_iff_eq_add'.mp h
    exact ae_of_all _ fun _ h => (hq h).elim
  filter_upwards [hz,hb.1,ae_all_iff.mpr he] with ω hz' hM he'
  have eq (g : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing read g (Z ω) t = ∫ y, (v t.toNNReal ω y : ℝ) * g y := by
    filter_upwards [hz'] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  have h := rational_primitive_eq
    (fun N : ℕ => residual_int coords.toL1Read (Nat.cast_nonneg N) φ ψ (Z ω))
    (fun N => (intervalIntegrable_const (c:=a)).add (hM N)) he'
  filter_upwards [h,eq φ,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht
  unfold driftResidual at h1
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq ψ))] at h1
  change (∫ y, (v t.toNNReal ω y : ℝ) * φ y) = a +
    1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (v s.toNNReal ω y : ℝ) * ψ y) + M ω t
  rw [sub_eq_iff_eq_add.mp h1]
  abel

def Identifies (P : Measure Ω) (v : Paths.Field Ω) (X : Paths.Process Ω) :=
  ∀ R : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => R t ω)) →
    Paths.RepresentsLeft P R v → ∀ᵐ ω ∂P, ∀ t, X t ω = R t ω

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- The zero start still has the weak equation and all PathData fields.
Only the bundled Solution declaration requires a nonzero start. -/
theorem white (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hw : Gaussian.Multiplier W 1 (amplitude (.power (α:=2)) γ v))
    (hr : Ramps P μ Z hw.noise) :
    ∃ X : Paths.Process Ω, Gaussian.WeakSolution W γ μ X v ∧
      Paths.PathData P F 2 μ X v ∧ Identifies P v X ∧
      (μ ≠ 0 → Gaussian.Solution W γ μ X v) := by
  have hl := represented_local coords hz hv
  have hs := white_tests hw
  have he := averaged hz hs hr
  obtain ⟨X,hX,_⟩ := gaussian_power (h:=hw) hg hg' hv hl he
  exact ⟨X,hX,Regularity.gaussian_paths hX,
    fun _ hc hd => Paths.indistinguishable_of_left hX.paths.cadlag hc hX.paths.leftDensity hd,
    fun hμ => (Regularity.gaussian_iff hμ).mpr hX⟩

theorem jump (hg : 1/α.val ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hi : ∀ g, Good g → Stable.Compensated D
      (Stable.timeMarkField 1 (amplitude (.power (α:=α.val)) γ v) g)
      (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω)
    (hr : Ramps P μ Z H) :
    ∃ X : Paths.Process Ω, Stable.LocalWeakSolution D γ μ X v ∧
      Paths.PathData P F α.val μ X v ∧ Identifies P v X ∧
      (μ ≠ 0 → Stable.LocalSolution D γ μ X v) := by
  have hl := represented_local coords hz hv
  have hrz : Realized P F α.val (amplitude (.power (α:=α.val)) γ v) H :=
    Or.inr ⟨α,D,rfl,hi⟩
  have hs := realized_tests hg hg' hv hl hrz
  have he := averaged hz hs hr
  obtain ⟨X,hX,_⟩ := stable_power_solution hg hg' hv hl hi he
  exact ⟨X,hX,Regularity.stable_paths hX,
    fun _ hc hd => Paths.indistinguishable_of_left hX.paths.cadlag hc hX.paths.leftDensity hd,
    fun hμ => (Regularity.stable_iff hμ).mpr hX⟩

end SHEUnified.Group11.Fibre
