import L13ImpulseProjected
import L13ProjectedExists
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open Unified.LinearInputs16.Unique
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

variable {x x' : Ω → H} {g g' : Ω → ℝ → H} {y y' : Ω → Plane → ℝ}

variable {W : WhiteNoise P F} {Q : Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}

open OrderChain.Analytic (mask)
open AnyRank.Caps (Density HasVersion source_version)

/-- Put the finite initial measure at time zero alongside ordinary insertions. -/
def prepend (μ : Start Ω) (hμ : Measurable[F 0] μ) (I : Inserts F n) : Inserts F (n+1) where
  time := Fin.cons (fun _ => ((0:ℝ≥0) : Impulse.Time)) I.time
  stop := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using isStoppingTime_const F (0:ℝ≥0)
    | succ j => simpa only [Fin.cons_succ] using I.stop j
  mass := Fin.cons μ I.mass
  known := by
    intro i
    cases i using Fin.cases with
    | zero =>
      have h : Measurable[(isStoppingTime_const F (0:ℝ≥0)).measurableSpace] μ := by
        rwa [IsStoppingTime.measurableSpace_const]
      simp only [Fin.cons_zero]
      exact h
    | succ j =>
      simp only [Fin.cons_succ]
      exact I.known j

lemma prepend_total (hμ : Measurable[F 0] μ) (I : Inserts F n) (ω : Ω) (r : Impulse.Time) :
    impulseAt (prepend μ hμ I) ω r =
      (if r = ((0:ℝ≥0):Impulse.Time) then μ ω else 0) + impulseAt I ω r := by
  simp only [impulseAt,prepend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma total_every (hi : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, ∀ r ≤ (T:Impulse.Time), (impulseAt I ω r).toMeasure ≤ (impulseAt J ω r).toMeasure := by
  filter_upwards [hi] with ω hw r hr
  by_cases h : ∃ i, r = I.time i ω
  · exact hw r hr (Or.inl h)
  push Not at h
  simp only [impulseAt,h,if_false,Finset.sum_const_zero,FiniteMeasure.toMeasure_zero]
  exact bot_le

lemma prepend_order {ν : Start Ω} (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (h : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure) (hi : OrderedImpulses P T I J) :
    OrderedImpulses P T (prepend μ hμ I) (prepend ν hν J) := by
  filter_upwards [h,total_every hi] with ω hw he r hr _
  rw [prepend_total,prepend_total,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add]
  split
  · exact add_le_add hw (he r hr)
  exact add_le_add le_rfl (he r hr)

lemma prepend_supported (hμ : Measurable[F 0] μ)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hi : SupportedAt P δ I t) : SupportedAt P δ (prepend μ hμ I) t := by
  filter_upwards [hs,hi] with ω hw he i
  cases i using Fin.cases with
  | zero => simp only [prepend, Fin.cons_zero]; exact fun _ => hw
  | succ j => simp only [prepend, Fin.cons_succ]; exact he j

lemma prepend_raw (hδ : ValidDomain δ) (hμ : Measurable[F 0] μ)
    (I : Inserts F n) (ω : Ω) (p : Plane) :
    raw hδ (prepend μ hμ I) ω p =
      Spread.early hδ p ((0:ℝ≥0):Impulse.Time) (μ ω) + raw hδ I ω p := by
  simp only [raw,prepend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma prepend_echo (δ : Domain) (hμ : Measurable[F 0] μ)
    (I : Inserts F n) (ω : Ω) (t : ℝ≥0) (f : ℝ → ℝ) :
    echo δ (prepend μ hμ I) ω t f =
      (∫ z, stableTest δ t f (0,z) ∂(μ ω).toMeasure) + echo δ I ω t f := by
  simp only [echo,prepend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,WithTop.coe_le_coe,
    show (0:ℝ≥0) ≤ t from bot_le,if_true]
  congr 2

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.prepend_order
#print axioms OrderChain.StabilityB.prepend_echo
