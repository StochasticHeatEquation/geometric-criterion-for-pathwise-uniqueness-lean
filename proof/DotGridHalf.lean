import DotGridLaw
import Unified.Local18.Absorbing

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
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


open Unified.Laplace30 (scheme_data)
open Unified.Shift (regularMeasures recoveredProfile recover_spec measurable_regularMeasures)
open Unified.Local18 (readProfile profile_joint)

/-- A sufficient hypothesis on just one physical carrier at a fixed
start and time. Regularity is explicit because SchemePath has WeakData. -/
def ProfileTail (α γ c C : ℝ) : Prop :=
  ∀ (b : Fixed α) (T : ℝ≥0), 1 ≤ T → T ≤ 2 → ∀ μ : State,
    ∃ (Ξ : Type u) (m' : MeasurableSpace Ξ) (P : Measure Ξ) (_ : IsProbabilityMeasure P)
      (L : Filtration ℝ≥0 m') (_ : L.IsComplete P) (_ : L.IsRightContinuous)
      (D : ClockRoot.Driver P L α) (Z : Paths.Process Ξ) (z : Paths.Field Ξ),
      SchemePath D b.scheme γ μ Z z ∧ (∀ᵐ ω ∂P, Z T ω ∈ regularMeasures) ∧
      ∀ᵐ x, P.real {ω | (readProfile (Z T ω) x : ℝ) < HeatStart.evolve μ T x / 2} ≤
        C * Real.exp (-(c * (HeatStart.evolve μ T x / (T:ℝ)^(powerIndex α γ))^(1-γ)))

theorem profile_integrals {μ : State} (hμ : μ ∈ regularMeasures) :
    Integrable (fun x => (readProfile μ x : ℝ)) ∧
    (∀ᵐ x, 0 ≤ (readProfile μ x : ℝ)) ∧
    ∀ J, MeasurableSet J → μ.toMeasure.real J = ∫ x in J, (readProfile μ x : ℝ) := by
  let v := recoveredProfile μ
  have hv : Measurable v := v.continuous.measurable
  have eq : μ.toMeasure = Paths.densityMeasure v := recover_spec hμ
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) μ.toMeasure := integrable_const _
  rw [eq,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hv] at hi
  refine ⟨?_,ae_of_all _ (fun x => (readProfile μ x).2),?_⟩
  · simpa only [v,readProfile,NNReal.smul_def,smul_eq_mul,mul_one] using hi
  intro J hJ
  have hs : μ.toMeasure.real J = ∫ x, J.indicator (fun _ => (1:ℝ)) x ∂μ.toMeasure := by
    rw [integral_indicator hJ,setIntegral_const,smul_eq_mul,mul_one]
  rw [hs,eq,Paths.densityMeasure,integral_withDensity_eq_integral_smul hv,
    ← integral_indicator hJ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · simp only [indicator_of_mem hx,NNReal.smul_def,smul_eq_mul,mul_one,v,readProfile]
  · simp only [indicator_of_notMem hx,smul_zero]

theorem actual_half (ok : RootAux.Admissible α γ)
    {c C : ℝ} (rep : ProfileTail.{u} α γ c C) : Half.{u} α γ c C := by
  intro b T hT hT' Ω m Q ip G iG jG D μ X x hx
  obtain ⟨Ξ,m',P,hp,L,iL,jL,D',Z,z,hz,reg,tail⟩ := rep b T hT hT' μ
  letI := m'
  letI := hp
  letI := iL
  letI := jL
  have mx : Measurable (X T) := ((scheme_data hx).adapted T).mono (G.le T) le_rfl
  have mz : Measurable (Z T) := ((scheme_data hz).adapted T).mono (L.le T) le_rfl
  have law := one_law ok b hx hz T
  have tr (A : Set State) (ha : MeasurableSet A) :
      Q (X T ⁻¹' A) = P (Z T ⁻¹' A) := by
    rw [← Measure.map_apply mx ha,← Measure.map_apply mz ha,law]
  have hxreg : ∀ᵐ ω ∂Q, X T ω ∈ regularMeasures := by
    apply ae_iff.mpr
    change Q (X T ⁻¹' regularMeasuresᶜ) = 0
    rw [tr _ measurable_regularMeasures.compl]
    exact ae_iff.mp reg
  refine ⟨fun ω y => (readProfile (X T ω) y : ℝ),
    profile_joint.comp ((mx.comp measurable_fst).prodMk measurable_snd),
    hxreg.mono (fun _ h => profile_integrals h),?_⟩
  filter_upwards [tail] with y hy
  let A := {η : State | (readProfile η y : ℝ) < HeatStart.evolve μ T y / 2}
  have ma : MeasurableSet A :=
    measurableSet_lt (profile_joint.comp (measurable_id.prodMk (measurable_const (a:=y))))
      measurable_const
  refine le_trans (le_of_eq ?_) hy
  exact congrArg ENNReal.toReal (tr A ma)

end FixedGrid

end Link30
end DotIntegrals.Localized
end
