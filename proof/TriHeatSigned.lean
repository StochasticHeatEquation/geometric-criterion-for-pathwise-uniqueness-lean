import TriHeatStrip
import Unified.LinearInputs16.KLinearity
import Unified.LinearInputs16.WalshLine
import Unified.LinearInputs16.MarkEntry

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω}
/-- The signed extension uses the exact positive-part truncation of V8. -/
def pos (f : ScalarField Ω) : Paths.Field Ω := fun t ω x => (f t ω x).toNNReal

def gField (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω) (f : ScalarField Ω) :
    ScalarField Ω := fun t ω x => amp h k u (pos f) t ω x

theorem gField_eq (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω)
    (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    gField h k u f t ω y = (constants h).actual k y (u t ω y) (f t ω y) := by
  unfold gField amp pos
  rw [Range.stage_eq]
  simp [Range.actual,Real.coe_toNNReal']

theorem gField_lip (h : RootAux.Admissible a γ) (hk : 0 < k) (u : Paths.Field Ω)
    (f g : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖gField h k u f t ω y - gField h k u g t ω y‖ ≤
      (constants h).slope k * ‖f t ω y - g t ω y‖ := by
  rw [gField_eq,gField_eq,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (constants h).actual_lipschitz hk _ _ _ _

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_pos (hf : PredictableField F f) : Paths.PredictableField F.predictable (pos f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => f p.1.1 p.1.2 p.2) := hf
  exact hm.real_toNNReal

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_gField (h : RootAux.Admissible a γ) (k : ℕ)
    (hu : Paths.PredictableField F.predictable u) (hf : PredictableField F f) :
    PredictableField F (gField h k u f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      amp h k u (pos f) p.1.1 p.1.2 p.2) := pred_amp h k hu (pred_pos hf)
  exact NNReal.continuous_coe.measurable.comp hm

def coeffRatio (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω) (f : ScalarField Ω) :
    ScalarField Ω := (constants h).stageMultiplier k u (pos f)

theorem coeffRatio_spec (h : RootAux.Admissible a γ) (hk : 0 < k) (u : Paths.Field Ω)
    (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    coeffRatio h k u f t ω y ∈ Icc 0 ((constants h).slope k) ∧
    coeffRatio h k u f t ω y * f t ω y = gField h k u f t ω y := by
  have hx := (constants h).factor (u:=u) (v:=pos f) hk t ω y
  refine ⟨hx.1,?_⟩
  rcases le_total 0 (f t ω y) with hf|hf
  · simpa only [coeffRatio,gField,amp,pos,Real.coe_toNNReal _ hf] using hx.2
  rw [gField_eq,coeffRatio,Range.stageMultiplier]
  have he : (constants h).actual k y (u t ω y) (f t ω y) = 0 := by
    simpa only [Range.actual,max_eq_right hf,max_self] using
      (constants h).actual_zero k y (u t ω y)
  simp [pos,Real.toNNReal_of_nonpos hf,he]

/-- Physical signed mild equation on a fixed integer strip. -/
structure SignedAt (b : Driver P F a) (T : ℕ) (ν : FiniteMeasure ℝ) (f c : ScalarField Ω)
    (N : ℝ≥0 → Ω → Conv.Space) : Prop where
  stochastic : b.Integral Conv.basis T (fun s ω y => c s ω y • Conv.atom T s y) N
  mild : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime T] ⇑(U T ν N ω)

/-- Only the zero-source, deterministic nonnegative start, whole-line consequence
of linear-comparison is used. The original multiplier support is retained. -/
def LinearPositive (b : Driver P F a) : Prop :=
  ∀ (T : ℕ), 0 < T → ∀ (ν : FiniteMeasure ℝ) (f c : ScalarField Ω) (N : ℝ≥0 → Ω → Conv.Space),
    Group16Stop.FieldL2 P F T f →
    Group19.Killed.BoundedMultiplier F 0 T a c →
    (∀ t ω y, 0 ≤ c t ω y) → SignedAt b T ν f (c * f) N →
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice f ω z

structure Signed (b : Driver P F a) (h : RootAux.Admissible a γ)
    (k : ℕ) (ν : FiniteMeasure ℝ) (u : Paths.Field Ω) (f : ScalarField Ω) : Prop where
  pred : PredictableField F f
  solves : ∀ T : ℕ, ∃ N, SignedAt b T ν f (gField h k u f) N

theorem SignedAt.l2 {c : ScalarField Ω} (hs : SignedAt b T ν f c N)
    (hf : PredictableField F f) : Group16Stop.FieldL2 P F T f := by
  refine ⟨hf,?_⟩
  filter_upwards [hs.mild] with ω hw
  exact ((Lp.memLp (U T ν N ω)).mono_measure (le_plane T)).ae_eq hw.symm

theorem Signed.stage (hs : Signed b h k ν u f) (hu : Paths.PredictableField F.predictable u)
    (hk : 0 < k) (cmp : LinearPositive b) : Stage b h k ν u (pos f) := by
  refine ⟨pred_pos hs.pred,fun T => ?_⟩
  obtain ⟨N,j⟩ := hs.solves T
  have he : coeffRatio h k u f * f = gField h k u f := by
    funext t ω y
    exact (coeffRatio_spec h hk u f t ω y).2
  refine ⟨N,?_,?_⟩
  · have e : Conv.integrand T 1 (amp h k u (pos f)) =
        (fun s ω y => gField h k u f s ω y • Conv.atom T s y) := by
      funext s ω y
      simp [Conv.integrand,gField]
    rw [e]
    exact j.stochastic
  have hh : ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice f ω z := by
    rcases eq_or_ne T 0 with rfl|hT
    · simp [Clock.spaceTime]
    refine cmp T (Nat.pos_of_ne_zero hT) ν f (coeffRatio h k u f) N (j.l2 hs.pred)
      ((constants h).stage_bounded hk hu (pred_pos hs.pred) 0 T)
      (fun t ω y => (coeffRatio_spec h hk u f t ω y).1.1) ?_
    rwa [he]
  filter_upwards [j.mild,hh] with ω hw hp
  filter_upwards [hw,hp] with z hz hn
  exact (Real.coe_toNNReal _ hn).trans hz

theorem all_stages (hu : Paths.PredictableField F.predictable u) (cmp : LinearPositive b)
    (hs : ∀ k : ℕ, 0 < k → ∃ f, Signed b h k ν u f) :
    ∃ V, Approx b h ν u V := by
  choose f hf using fun i => hs (i+1) (Nat.succ_pos i)
  exact ⟨fun i => pos (f i),fun i => (hf i).stage hu (Nat.succ_pos i) cmp⟩

end SHEUnified.TriHeat
end
