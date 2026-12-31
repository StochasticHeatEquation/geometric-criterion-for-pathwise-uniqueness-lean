import Unified.Theory15.UnitField14
import Unified.ConvWalsh
import Unified.ConvStable
import Unified.Local16.SlabTransfer14

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}


open scoped SHEG14.Restrict.Slab
open SHEG14.Restrict (evaluator evaluator_ae evaluator_meas)
open SHEG14.Restrict.Slab (slabMap into_section)

def raw (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) : V :=
  H v ω z • AfterCut.atom 0 1 v z

omit m in
theorem input_eq (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    weightOp (raw H v ω z) = input H v ω z := by
  rw [raw,map_smul]
  <;> rfl

def kernelField (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) (p : ℝ × ℝ) :=
  if (v:ℝ) < p.1 then multiplier p * heatKernel (p.1-v) (p.2-z) * H v ω z else 0

omit m in
theorem input_ae (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    ⇑(input H v ω z) =ᵐ[Q] kernelField H v ω z := by
  filter_upwards [Lp.coeFn_smul (H v ω z) (WAtom v z),WAtom_ae v z] with p hp he
  rw [input,hp,Pi.smul_apply,smul_eq_mul,he,mul_comm,kernelField]
  by_cases ht : (v:ℝ) < p.1
  · rw [if_pos ht]
  · simp [ht,heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt ht))]

def test (g : V) (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) :=
  ∫ p, g p * kernelField H v ω z p ∂Q

omit m in
theorem pair (g : V) (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    Inner.inner ℝ g (input H v ω z) = test g H v ω z := by
  rw [L2.inner_def,test]
  apply integral_congr_ae
  filter_upwards [input_ae H v ω z] with p hp
  rw [Real.inner_apply,hp]
  <;> ring

/-- A single Borel rule for the unweighted output. Only the weighted
section has to be in L2. It is not evaluated at a preassigned space-time point. -/
def physical (M : ℝ≥0 → Ω → V) (ω : Ω) (p : ℝ × ℝ) :=
  evaluator (slabMap 1 (M 1 ω),p) / multiplier p

def output (M : ℝ≥0 → Ω → V) (ω : Ω) (p : ℝ × ℝ) :=
  multiplier p * physical M ω p

variable {M N : ℝ≥0 → Ω → V}

theorem physical_meas (h : Adapted F M) :
    Measurable (fun q : Ω × ℝ × ℝ => physical M q.1 q.2) := by
  have hm : Measurable (M 1) := (h 1).mono (F.le 1) le_rfl
  let incl : V →L[ℝ] Conv.Space := slabMap 1
  have he : Measurable (fun ω => incl (M 1 ω)) :=
    incl.continuous.measurable.comp hm
  exact (evaluator_meas.comp ((he.comp measurable_fst).prodMk measurable_snd)).div
    (multiplier_meas.comp measurable_snd)

omit m in
theorem output_ae (M : ℝ≥0 → Ω → V) (ω : Ω) :
    output M ω =ᵐ[Q] ⇑(M 1 ω) := by
  filter_upwards [ae_restrict_of_ae (evaluator_ae (slabMap 1 (M 1 ω))),
    ae_restrict_of_ae (into_section (T:=1) (M 1 ω)),
    ae_restrict_mem (measurable_region 0 1),multiplier_pos] with p he hi hp hw
  change multiplier p * (evaluator (slabMap 1 (M 1 ω),p) / multiplier p) = _
  rw [mul_div_cancel₀ _ hw.ne',he,hi hp]
  <;> rfl

omit m in
theorem output_norm (M : ℝ≥0 → Ω → V) (ω : Ω) :
    eLpNorm (output M ω) 2 unitBox = ‖M 1 ω‖ₑ := by
  rw [← Q_box,eLpNorm_congr_ae (output_ae M ω),Lp.eNorm_def]

omit m in
theorem output_mem (M : ℝ≥0 → Ω → V) (ω : Ω) : MemLp (output M ω) 2 Q :=
  (Lp.memLp _).ae_eq (output_ae M ω).symm

open ProbabilityTheory
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

def WhiteTests (W : WhiteNoise P F) (H : ℝ≥0 → Ω → ℝ → ℝ) (M : ℝ≥0 → Ω → V) :=
  ∀ g : V, ∃ (p : PredictableField F (timeWindow 0 1 (test g H)))
    (f : LocallySquareIntegrable P (timeWindow 0 1 (test g H))),
    ∀ᵐ ω ∂P, ∀ t, Inner.inner ℝ g (M t ω) = Real.sqrt 2 * localIntegral W p f t ω

def MarkedTests (D : Stable.MarkedPRM δ P F) (H : ℝ≥0 → Ω → ℝ → ℝ) (M : ℝ≥0 → Ω → V) :=
  ∀ g : V, Stable.Compensated D (Stable.markedSlice (fun ω s y => test g H s ω y) 0 1 univ)
    (fun t ω => Inner.inner ℝ g (M t ω))

theorem white_tests {p : Tail.Pred F (input H)}
    {f : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (input H) ω ≠ ∞}
    (j : Tail.Walsh W (AfterCut.basis 0 1) p f M) : WhiteTests W H M := by
  intro g
  have hs := j.scalarize g
  rw [← Tail.Scalar.test_eq,Tail.Scalar.test] at hs
  simpa only [pair] using hs

theorem jump_tests (p : Tail.Pred F (input H))
    (f : ∀ᵐ ω ∂P, Tail.clock δ.val 0 1 (input H) ω ≠ ∞)
    (j : Tail.Jump (AfterCut.basis 0 1) D (input H) 0 1 univ M) : MarkedTests D H M := by
  intro g
  simpa only [pair] using j.scalarize p MeasurableSet.univ f g


end Unified.Theory15.UnitNoise14
