import Unified.Theory10.KilledDual
import Unified.BridgeDomain
import Unified.PoissonJump

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}

variable {g : ℝ≥0 × ℝ → ℝ} {V : Set ℝ} {Z X : Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/- A single deterministic time has zero intensity. This statement does
not allow substituting a random insertion time for S. -/
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem fixed_fibre (a : Index) (he : ∀ p : ℝ≥0 × ℝ, p.1 ≠ S → f p = g p) :
    markPart S U V (scalarRead (backward c f) u) =ᵐ[P.prod (intensity a)]
    markPart S U V (scalarRead (backward c g) u) := by
  have ht : ∀ᵐ p ∂intensity a, p.1 ≠ S := by
    rw [ae_iff]
    simpa using time_fibre_null a S
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae ht] with z hz
  have h := he (z.2.1,z.2.2.1) hz
  unfold markPart
  by_cases hm : z.2 ∈ Ioc 0 S ×ˢ U ×ˢ V
  · rw [indicator_of_mem hm,indicator_of_mem hm]
    simp only [scalarRead,backward,h]
  rw [indicator_of_notMem hm,indicator_of_notMem hm]

include hu hc in
theorem noise_convention (hp : PredictableField F u) (hf : Measurable f)
    (hg : Measurable g) (hv : MeasurableSet V) (he : ∀ p : ℝ≥0 × ℝ, p.1 ≠ S → f p = g p) :
    Compensated D (markPart S U V (scalarRead (backward c f) u)) I ↔
    Compensated D (markPart S U V (scalarRead (backward c g) u)) I :=
  ⟨fun h => h.congr_field (part_pred hu hv (read_pred hc hp hg)) (fixed_fibre a he),
   fun h => h.congr_field (part_pred hu hv (read_pred hc hp hf)) (fixed_fibre a he).symm⟩

include hu hc in
theorem cap_convention (hp : PredictableField F u) (hφ : Measurable φ) :
    PairAt D U S M (heatTest S φ) c u Z I X ↔
      PairAt D U S M (backwardTest S φ) c u Z I X := by
  have he (p : ℝ≥0 × ℝ) (h : p.1 ≠ S) : heatTest S φ p = backwardTest S φ p :=
    by simp [heatTest,h]
  have hd : tailDrift a S U M (scalarRead (backward c (heatTest S φ)) u) =
      tailDrift a S U M (scalarRead (backward c (backwardTest S φ)) u) := by
    funext ω
    unfold tailDrift
    apply congrArg (_ * ·)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (skip_time S)] with p hp'
    simp only [scalarRead,backward,he p hp']
  unfold PairAt
  rw [hd,noise_convention D hu hc hp (heatTest_meas S hφ) (backwardTest_measurable S hφ)
    measurableSet_Ioc he]

include hu hc in
theorem full_convention (hp : PredictableField F u) (hφ : Measurable φ) :
    FullPair D S U (heatTest S φ) c u Z I X ↔
      FullPair D S U (backwardTest S φ) c u Z I X := by
  unfold FullPair
  rw [noise_convention D hu hc hp (heatTest_meas S hφ) (backwardTest_measurable S hφ)
    measurableSet_Ioi (fun p h => by simp [heatTest,h])]

end Unified.Theory10
