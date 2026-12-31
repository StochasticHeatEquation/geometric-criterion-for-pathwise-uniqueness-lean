import Unified.Local16.StrongRegularInput
import Unified.VisitPair.Cut

/- Reuse of the original deterministic restart and conditional future-noise
laws.  Both paths use the same shifted physical record at the same cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.VisitPair
open Local16
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw white_meas)
open Group17.StableArray (futureArray fullArray_meas_filtered)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
  {μ ν : State} {a γ : ℝ} {s t : ℝ≥0}

theorem joint_from_events {D : Type*} [MeasurableSpace D]
    {ρ : Measure D} [IsProbabilityMeasure ρ] {f : Strong.Reader D}
    {b : Strong.Fixed a} {ξ : Ω → State} {N A : Ω → D} {C : Ω → Strong.Cad}
    {S : Ω → Starts}
    (h : Strong.OnEvents P F ξ A C b γ ρ f) (ms : Measurable[F 0] S)
    (ma : Measurable A) (eq : A =ᵐ[P] N) :
    P.map (fun ω => (S ω,N ω)) = (P.map S).prod ρ := by
  have ms' := ms.mono (F.le 0) le_rfl
  have he : (fun ω => (S ω,N ω)) =ᵐ[P] (fun ω => (S ω,A ω)) :=
    eq.mono fun _ hw => Prod.ext rfl hw.symm
  rw [Measure.map_congr he]
  symm
  apply Measure.prod_eq
  intro R T mr mt
  rw [Measure.map_apply (ms'.prodMk ma) (mr.prod mt), Measure.map_apply ms' mr]
  let B := S ⁻¹' R
  change P (B ∩ A ⁻¹' T) = P B * ρ T
  by_cases hp : P B = 0
  · rw [hp, zero_mul]
    exact measure_mono_null inter_subset_left hp
  have hx := (h B (ms mr) hp).1
  rw [Shift.conditioned_map _ _ ma] at hx
  have ht : (ProbabilityTheory.cond P B).map A T = ρ T :=
    congrArg (fun law₀ : Measure D => law₀ T) hx
  rw [Measure.map_apply ma mt, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply (ma mt), inter_comm] at ht
  rw [← ht, ← mul_assoc, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_mul]

def readAt {D : Type*} (f : Strong.Reader D) (t : ℝ≥0) (q : State × D) :=
  (f q).val t

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_cut {W : WhiteNoise P F} {b : Strong.Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (y : WhitePath W b.scheme γ ν Y v)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {f : Strong.Reader WhiteData}
    (hf : Strong.RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (s t : ℝ≥0) :
    Cut P ρ X Y s (s+t) (Strong.futureWhite W s) (readAt f t) := by
  have px := (Strong.moved_readable (d:=.white W) (b:=b) x s).past
  have py := (Strong.moved_readable (d:=.white W) (b:=b) y s).past
  refine ⟨(measurable_pi_apply t).comp hf.measurable.subtypeVal,
    ((x.data.adapted s).prodMk (y.data.adapted s)).mono (F.le s) le_rfl,
    (Strong.white_future W s).1, ?_, fun U V ho => (hf.ordered U V ho).mono fun _ h => h t,
    (Strong.white_restart_all (b:=b) x hf s).mono fun _ h => h t,
    (Strong.white_restart_all (b:=b) y hf s).mono fun _ h => h t⟩
  exact joint_from_events (Strong.white_after_events (b:=b) x hf s)
    (px.prodMk py) (white_meas _) (Strong.white_record_shift W s)

theorem marked_cut {α : Stable.Index} {D : Stable.MarkedPRM α P F} {b : Strong.Fixed α.val}
    (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath D b.scheme γ ν Y v)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {f : Strong.Reader MarkedData}
    (hf : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K f)
    (s t : ℝ≥0) :
    Cut P ρ X Y s (s+t) (futureArray D s) (readAt f t) := by
  have px := (Strong.moved_readable (d:=.marked D) (b:=b) x s).past
  have py := (Strong.moved_readable (d:=.marked D) (b:=b) y s).past
  refine ⟨(measurable_pi_apply t).comp hf.measurable.subtypeVal,
    ((x.data.adapted s).prodMk (y.data.adapted s)).mono (F.le s) le_rfl,
    (Strong.marked_future D s).1, ?_, fun U V ho => (hf.ordered U V ho).mono fun _ h => h t,
    (Strong.marked_restart_all (b:=b) x hf s).mono fun _ h => h t,
    (Strong.marked_restart_all (b:=b) y hf s).mono fun _ h => h t⟩
  exact joint_from_events (Strong.marked_after_events (b:=b) x hf s)
    (px.prodMk py) (fullArray_meas_filtered _ .all) (Strong.marked_record_shift D s)

end Unified.VisitPair
