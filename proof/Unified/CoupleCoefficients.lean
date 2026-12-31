import Unified.CouplePair
import Unified.Absorption

/-! Untruncated shifted power and tested noise fields. -/
universe v
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type v} {Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}


def shifted (A : Set ℝ) (ξ γ y r : ℝ) : ℝ :=
  A.indicator (fun _ => (max 0 r + ξ) ^ γ - ξ ^ γ) y

lemma shifted_measurable {A : Set ℝ} (ha : MeasurableSet A) (ξ γ : ℝ) :
    Measurable (Function.uncurry (shifted A ξ γ)) := by
  change Measurable (fun p : ℝ × ℝ => shifted A ξ γ p.1 p.2)
  simp only [shifted, indicator, ← mem_preimage (f:=Prod.fst (α:=ℝ) (β:=ℝ))]
  exact Measurable.ite (measurable_fst ha) (by fun_prop) measurable_const

lemma shifted_increment (A : Set ℝ) (y : ℝ) {ξ r s : ℝ}
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hrs : r ≤ s) :
    shifted A ξ γ y s - shifted A ξ γ y r ∈ Icc 0 (γ * ξ ^ (γ - 1) * (s - r)) := by
  let n := max |y| (max 0 s)
  have hn : 0 ≤ n := (abs_nonneg _).trans (le_max_left _ _)
  have hy : y ∈ Icc (-n) n := abs_le.mp (le_max_left _ _)
  have hs : max 0 s ≤ n := le_max_right _ _
  have hr := (max_le_max le_rfl hrs).trans hs
  have h := Absorption.cutoff_increment A y hn hξ hγ hγ' hrs
  by_cases hx : y ∈ A
  · simp only [Absorption.cutoff,indicator_of_mem (show y ∈ Icc (-n) n ∩ A from ⟨hy,hx⟩),min_eq_left hr,min_eq_left hs] at h
    simpa only [shifted,indicator_of_mem hx] using h
  have hh : y ∉ Icc (-n) n ∩ A := fun h => hx h.2
  simpa only [Absorption.cutoff,shifted,indicator_of_notMem hx,indicator_of_notMem hh] using h

theorem shifted_lipschitz (A : Set ℝ) (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1) (r s : ℝ) :
    |shifted A ξ γ y s - shifted A ξ γ y r| ≤ γ * ξ ^ (γ - 1) * |s-r| := by
  wlog hrs : r ≤ s generalizing r s
  · rw [abs_sub_comm,abs_sub_comm s]
    exact this s r (le_of_not_ge hrs)
  have h := shifted_increment A y hξ hγ hγ' hrs
  rw [abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr hrs)]
  exact h.2

def testField (b : ℝ → ℝ → ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ := f y * b y (u t ω y)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem field_pred {b : ℝ → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    (hu : Paths.PredictableField F.predictable u) {f : ℝ → ℝ} (hf : Measurable f) :
    PredictableField F (testField b u f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact (hf.comp measurable_snd).mul
    (hb.comp (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp h)))

def markTest (b : ℝ → ℝ → ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (p : Ω × Point) : ℝ :=
  testField b u f p.2.1 p.1 p.2.2.1 * max p.2.2.2 0

end Unified.Couple
