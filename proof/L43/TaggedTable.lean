import L43.TableL1
import L44.PathLaw
import SHEUnified.R2.InsertionMeasure

/-! The auxiliary zero tag is a deterministic device for evaluating the
signed input against a row. The physical PRM, predictable field and
coefficient are unchanged. Every noisy mark has strictly positive size. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

def tag (x : ST) : Point := (x.1,x.2,0)
theorem tag_meas : Measurable tag := measurable_fst.prodMk
  (measurable_snd.prodMk measurable_const)

def extras (T : ℝ≥0) (I : Inserts F n) (ω : Ω) : FiniteMeasure ST :=
  ∑ i, timedMass T (I.time i ω) (I.mass i ω)

def combined (N : Measure Point) (ρ : FiniteMeasure ST) : Measure Point :=
  N + ρ.toMeasure.map tag

def tagged (f : Point → ℝ) (p : Point) : ℝ := if p.2.2 = 0 then 1 else f p

theorem combined_finite {N : Measure Point} [IsFiniteMeasure N] (ρ : FiniteMeasure ST) :
    IsFiniteMeasure (combined N ρ) := by unfold combined; infer_instance

theorem tagged_mem {N : Measure Point} {g : Point → ℝ} (ρ : FiniteMeasure ST)
    (hg : Measurable g) (hi : Integrable g N) (ha : ∀ᵐ p ∂N, p.2.2 ≠ 0) :
    Integrable (tagged g) (combined N ρ) := by
  have hme : Measurable (tagged g) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const) measurable_const hg
  apply Integrable.add_measure
  · exact hi.congr (ha.mono fun _ h => (ite_eq_right h).symm)
  rw [integrable_map_measure hme.aestronglyMeasurable tag_meas.aemeasurable]
  simp [Function.comp_def,tagged,tag]

theorem combined_read {N : Measure Point} {ρ : FiniteMeasure ST} {g : Point → ℝ}
    {φ : ST → ℝ} (ha : ∀ᵐ p ∂N, p.2.2 ≠ 0)
    (hi : Integrable (fun p => tagged g p * φ (stamp p)) (combined N ρ)) :
    (∫ p, tagged g p * φ (stamp p) ∂combined N ρ) =
      (∫ p, g p * φ (stamp p) ∂N) + ∫ x, φ x ∂ρ.toMeasure := by
  obtain ⟨hl,hr⟩ := integrable_add_measure.mp hi
  rw [combined,integral_add_measure hl hr,integral_map tag_meas.aemeasurable hr.aestronglyMeasurable]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ha] with p h
    rw [tagged,ite_eq_right h]
  simp [tagged,tag,stamp]

theorem extras_read {ω : Ω} {φ : ST → ℝ}
    (hi : Integrable φ (extras T I ω).toMeasure) :
    (∫ x, φ x ∂(extras T I ω).toMeasure) =
      ∑ i, if I.time i ω < (T : WithTop ℝ≥0) then
        impulseTest φ (I.time i ω) (I.mass i ω) else 0 := by
  rw [extras,FiniteMeasure.toMeasure_sum,integrable_finsetSum_measure] at hi
  rw [extras,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i h
  have hh := hi i h
  by_cases hs : I.time i ω < (T : WithTop ℝ≥0)
  · rw [timedMass,ite_eq_left hs,FiniteMeasure.toMeasure_map] at hh
    rw [timedMass,ite_eq_left hs,FiniteMeasure.toMeasure_map]
    rw [ite_eq_left hs]
    exact integral_map measurable_prodMk_left.aemeasurable hh.aestronglyMeasurable
  rw [timedMass,ite_eq_right hs,ite_eq_right hs]
  simp

end Unified.Theory11.BandClosure
