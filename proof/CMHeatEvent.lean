import CMZoomGrid
import CMProfileProb

/-! Exact physical profile event and conditional estimate for the two
regularized schemes. The grid is tested at the original deterministic start time. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open Unified.Local17 Zoom
open Physical (focus powerIndex FM)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {T : ℝ≥0} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω}

variable {b C A h : ℝ} {N : ℕ}

def gridEvent (x k b C : ℝ) (N : ℕ) (ν : FM) : Prop :=
  ∀ i ≤ N, (b^i)^(-k) * HeatStart.evolve ν (127*b^i + b^N) x ≤ C

theorem grid_event_iff (hb : 0 < b) (ν : FM) :
    gridEvent x k b C N ν ↔ gridStart x k b C N ν := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [probe,Real.rpow_neg (by positivity : 0 ≤ b^i),div_eq_mul_inv,mul_comm]

theorem grid_event_meas (hb : 0 < b) (N : ℕ) (x k C : ℝ) :
    MeasurableSet {ν : FM | gridEvent x k b C N ν} := by
  simp only [grid_event_iff hb,gridStart,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (probe_meas (by positivity) (by positivity) k x) measurable_const

def peak100 (h x k : ℝ) (ν : FM) :=
  ⨆ l : Icc h 1, (l.val)^(-k) * HeatStart.evolve ν (100*l.val) x

theorem peak100_le (hh : 0 < h) (hu : h ≤ 1) (hk : 0 ≤ k) (ν : FM) :
    peak100 h x k ν ≤ A ↔ ν ∈ profile h x k A := by
  let : Nonempty (Icc h 1) := ⟨⟨h,le_rfl,hu⟩⟩
  let f := fun l : Icc h 1 => (l.val)^(-k) * HeatStart.evolve ν (100*l.val) x
  have bound : BddAbove (range f) := by
    refine ⟨h^(-k) * (∫ _ : ℝ, heatKernel (100*h) 0 ∂ν.toMeasure),?_⟩
    rintro _ ⟨l,rfl⟩
    have h1 := hh.trans_le l.property.1
    apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hh l.property.1 (neg_nonpos.mpr hk)) _
      (HeatStart.nonneg _ _ _) (by positivity)
    apply integral_mono (HeatStart.slice_integrable ν (by positivity) x) (integrable_const _)
    intro y
    change heatKernel (100*l.val) (x-y) ≤ heatKernel (100*h) 0
    apply (heatKernel_le_at_zero (by positivity : 0 < 100*l.val) _).trans
    rw [heatKernel,ite_eq_left (by positivity : 0 < 100*l.val),
      heatKernel,ite_eq_left (by positivity : 0 < 100*h)]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,
      zero_div,Real.exp_zero,mul_one]
    exact inv_anti₀ (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left l.property.1 (by norm_num)) (by positivity)))
  have cmp (l : Icc h 1) : f l ≤ A ↔ HeatStart.evolve ν (100*l.val) x ≤ A*l.val^k := by
    have hp := hh.trans_le l.property.1
    unfold f
    rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity : 0 < l.val^k),mul_comm _ A]
  constructor
  · intro he l hl
    exact (cmp ⟨l,hl⟩).mp ((le_ciSup bound ⟨l,hl⟩).trans he)
  · intro he
    exact ciSup_le (fun l => (cmp l).mpr (he _ l.property))

end DotCM.Mix
#check @DotCM.Mix.grid_event_iff
#print axioms DotCM.Mix.grid_event_iff
#check @DotCM.Mix.grid_event_meas
#print axioms DotCM.Mix.grid_event_meas
#check @DotCM.Mix.peak100_le
#print axioms DotCM.Mix.peak100_le
