import STV8WhiteReading

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open Unified Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure Unified.Theory11.White43
open OrderChain OrderChain.StabilityB
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DS5.RealRows
open scoped Unified.Conv
namespace SHEUnified.PairFive.Separate.Absolute.L56
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

open Unified.Local16 Unified.Local16.ClockRoot
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight (PlaneL ind)
open SHEClosed.Actual.Tight.Series (WhitePath)
variable {γ : ℝ} {μ : State} {reg : Fixed 2} {u v : Paths.Field Ω} {ξ ζ : Ω → State} {l : ℝ≥0}

/-- The positive density minus the lower density, as an ordinary real field. -/
def changes (v u : Paths.Field Ω) : ScalarField Ω :=
  fun s z y => (v s z y:ℝ) - (u s z y:ℝ)

def channel (reg : Fixed 2) (γ : ℝ) (v u : Paths.Field Ω) : ScalarField Ω :=
  fun s z y =>
    changes (amplitude reg.scheme γ v) (amplitude reg.scheme γ u) s z y / changes v u s z y

omit m in
theorem channel_mul (reg : Fixed 2) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (s : ℝ≥0) (z : Ω) (y : ℝ) :
    channel reg γ v u s z y * changes v u s z y =
      changes (amplitude reg.scheme γ v) (amplitude reg.scheme γ u) s z y := by
  have hb := amplitude_lip (u:=v) (v:=u) reg hg hg' s z y
  change |changes (amplitude reg.scheme γ v) (amplitude reg.scheme γ u) s z y| ≤
    reg.lip γ * |changes v u s z y| at hb
  unfold channel
  by_cases h : changes v u s z y = 0
  · rw [h,abs_zero,mul_zero,abs_nonpos_iff] at hb
    rw [h,mul_zero,hb]
  exact div_mul_cancel₀ _ h

omit [F.IsRightContinuous] in
theorem channel_control (reg : Fixed 2) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hv : Paths.PredictableField F.predictable v)
    (hu : Paths.PredictableField F.predictable u) :
    PredictableField F (channel reg γ v u) ∧ 0 ≤ reg.lip γ ∧
      ∀ s z y, ‖channel reg γ v u s z y‖ ≤ reg.lip γ := by
  have hn : 0 ≤ reg.lip γ := mul_nonneg hg (Real.rpow_nonneg reg.pos.le _)
  refine ⟨Measurable.div
      (Measurable.sub (amplitude_pred reg.scheme γ hv).coe_nnreal_real
        (amplitude_pred reg.scheme γ hu).coe_nnreal_real)
      (Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real), hn, ?_⟩
  intro s z y
  rw [Real.norm_eq_abs,channel,abs_div]
  by_cases h : changes v u s z y = 0
  · rwa [h,abs_zero,div_zero]
  exact (div_le_iff₀ (abs_pos.mpr h)).mpr (amplitude_lip reg hg hg' s z y)

theorem pair_energy (v₀ : Strong.Window (.white W) reg γ ζ v)
    (u₀ : Strong.Window (.white W) reg γ ξ u)
    (pc : PredictableField F c) (hc : ∀ s z y, ‖c s z y‖ ≤ L) (T : ℝ≥0) :
    Group16Stop.FieldL2 P F T (changes v u) ∧ Root45 P 2 T c (changes v u) := by
  have pw : PredictableField F (changes v u) :=
    Measurable.sub v₀.pred.coe_nnreal_real u₀.pred.coe_nnreal_real
  have pb : Tail.Pred F (coef45 c (changes v u)) := Measurable.mul pc pw
  obtain ⟨m,f⟩ := gap_integrable v₀ u₀ T
  refine ⟨⟨pw,?_⟩,?_⟩
  · obtain ⟨M,_,me⟩ := v₀.mild T
    obtain ⟨N,_,ne⟩ := u₀.mild T
    filter_upwards [me,ne] with z mz nz
    have mem (a : Space) : MemLp (⇑a) 2 (Clock.spaceTime T) := by
      rw [Conv.spaceTime_eq]
      exact (Lp.memLp _).restrict _
    exact ((mem _).ae_eq (Conv.field_ae mz.2.1).symm).sub
      ((mem _).ae_eq (Conv.field_ae nz.2.1).symm)
  let a := ENNReal.ofReal L
  have b : (∫⁻ z, a * Strong.gap v u T z ∂P) < ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f).lt_top
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) b
  have mm := (slice_meas pb z).aestronglyMeasurable (μ:=Clock.spaceTime T)
  have eq : cost45 2 T (coef45 c (changes v u)) z ^ (1/(2:ℝ)) =
      eLpNorm (slice (coef45 c (changes v u)) z) 2 (Clock.spaceTime T) := by
    rw [cost_real45,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) mm,
      ENNReal.toReal_ofNat,Clock.spaceTime,lintegral_prod _ ((slice_meas pb z).eNorm.pow_const _).aemeasurable]
    rfl
  rw [eq]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul mm (g:=realField v z - realField u z) ?_ 2
  filter_upwards with x
  change ‖c x.1.toNNReal z x.2 * changes v u x.1.toNNReal z x.2‖ ≤
    L * ‖changes v u x.1.toNNReal z x.2‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _ _) (norm_nonneg _)

end SHEUnified.PairFive.Separate.Absolute.L56
