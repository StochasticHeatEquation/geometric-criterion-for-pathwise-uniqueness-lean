import Unified.Theory09.BandCovariance
import Unified.MildRestart

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {σ : Ω → WithTop ℝ≥0} {g f : Ω × Point → ℝ}

variable {θ : Ω → ℝ≥0} {T : ℝ≥0}

def closedBand (a : Index) (θ : Ω → ℝ≥0) (f : Ω × Point → ℝ) :=
  trunc (exhaustion a) Nat.cast (f - (later θ).indicator f)

def cutOffAt (T : ℝ≥0) (f : Ω × Point → ℝ) : Prop :=
  ∀ ω (p : Point), T < p.1 → f (ω,p) = 0

theorem closedBand_simple (hf : MarkedPredictable F f)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (a : Index) (n : ℕ) :
    SimpleWindow a F (closedBand a θ f n) :=
  (canonical (g := f - (later θ).indicator f) (F := F) (Measurable.sub hf (hf.later_part hθ)) a).finite n

omit m in
theorem closedBand_cut (ht : ∀ ω, θ ω ≤ T) (a : Index) (f : Ω × Point → ℝ) (n : ℕ) :
    cutOffAt T (closedBand a θ f n) := by
  intro ω p hp
  have h := (ht ω).trans_lt hp
  simp [closedBand,trunc,later,indicator,h]

omit m in
theorem closedBand_inclusive (a : Index) (θ : Ω → ℝ≥0) (f : Ω × Point → ℝ)
    (n : ℕ) (ω : Ω) (p : Point) (hp : p.1 ≤ θ ω) :
    closedBand a θ f n (ω,p) = trunc (exhaustion a) Nat.cast f n (ω,p) := by
  simp [closedBand,trunc,later,indicator,hp.not_gt]

omit m in
theorem total_eq_value_aux (a : Index) (N : Measure Point) (hf : cutOffAt T f) (ω : Ω) :
    compensatedTotal a N (fun p => f (ω,p)) = raw a N (fun p => f (ω,p)) T := by
  have he (M : Measure Point) : (∫ p, f (ω,p) ∂M) =
      ∫ p in {p : Point | p.1 ≤ T}, f (ω,p) ∂M := by
    rw [← integral_indicator (measurableSet_le measurable_fst measurable_const)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p.1 ≤ T
    · simp [indicator,h]
    · simp [indicator,h,hf ω p (lt_of_not_ge h)]
  exact congrArg₂ (· - ·) (he N) (he (intensity a))

def bandLeft (D : MarkedPRM a P F) (f g : Ω × Point → ℝ) (ω : Ω) :=
  compensatedTotal a (D.N ω) (pastProduct a (D.N ω) (fun p => f (ω,p)) (fun p => g (ω,p)))

def bandDrift (a : Index) (f g : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p, f (ω,p) * g (ω,p) ∂intensity a

theorem band_product (D : MarkedPRM a P F)
    (hf : SimpleWindow a F f) (hg : SimpleWindow a F g)
    (hft : cutOffAt T f) (hgt : cutOffAt T g) :
    ∀ᵐ ω ∂P, D.value f T ω * D.value g T ω =
      bandLeft D f g ω + bandLeft D g f ω + D.value (fun p => f p * g p) T ω +
      bandDrift a f g ω := by
  have hp : cutOffAt T (fun p => f p * g p) := by
    intro ω p h
    simp only [hft ω p h,zero_mul]
  filter_upwards [D.sigmaFinite_ae,sample_simple D,band_sections D hf,
    band_sections D hg,band_sections D (band_mul hf hg)] with ω hN hs hi hj hk
  have : SigmaFinite (D.N ω) := hN
  have he := raw_product hs hi.1 hi.2 hj.1 hj.2 hk.1
  rw [total_eq_value_aux a _ hft ω,total_eq_value_aux a _ hgt ω,
    total_eq_value_aux a _ hp ω] at he
  exact he

end Unified.Theory09
