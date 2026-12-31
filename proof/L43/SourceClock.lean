import L43.SourcedFull
import L43.ActualTables

/-! Pass to the predictable representative on the bounded spatial support,
then return to the original coefficient on the translated measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


variable {d : ℝ≥0 → Ω → ℝ → ℝ}
    {G : Ω → ℝ × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}

theorem later_box {p : ℝ≥0 × ℝ → Prop} (hl : l+h ≤ T)
    (e : ∀ᵐ q ∂box T univ, p q) :
    ∀ᵐ q ∂box h univ, p (shiftBox l q) := by
  have he := ae_mono (box_mono hl univ) e
  have he' := ae_restrict_of_ae (s := {q : ℝ≥0 × ℝ | l < q.1}) he
  rw [← translate_box l h] at he'
  exact ae_of_ae_map (shiftBox_embed l).measurable.aemeasurable he'

omit [IsProbabilityMeasure P] in
theorem later_coefficient (hl : l+h ≤ T) (he : SameCoefficient P T univ c U d) :
    SameCoefficient P h univ (rel l c) U (rel l d) := by
  filter_upwards [he] with ω hw
  exact later_box hl hw

omit [IsProbabilityMeasure P] in
theorem later_bound (hl : l+h ≤ T)
    (hc : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box h univ,
      0 ≤ rel l c p.1 ω p.2 ∧ rel l c p.1 ω p.2 ≤ L ∧
        (p.2 ∉ U → rel l c p.1 ω p.2 = 0) := by
  filter_upwards [hc] with ω hw
  exact later_box hl hw

include hu hb in
theorem on_support (hle : l+h ≤ T) (hp : PredictableField F c)
    (hd : Multiplier F U d L) (he : SameCoefficient P T univ c U d)
    (hv : Full D freeHeat T univ c v G) : Full D freeHeat (l+h) U d v G :=
  full_horizon_transport D hu hb free_heat_restricts hp hd (same_coefficient_prefix he hle)
    ⟨hv.1,hv.2.1.mono fun _ hw => hw.mono_measure (box_mono hle _),hv.2.2 _ hle⟩

include hu in
theorem read_support (hs : s ≤ T) (hp : PredictableField F c)
    (hd : Multiplier F U d L) (he : SameCoefficient P T univ c U d)
    (hv : PredictableField F v)
    (hy : FullFormulas D s univ c v (Y s) (heatTest s) Z) :
    FullFormulas D s U d v (Y s) (heatTest s) Z :=
  full_formula_transport D MeasurableSet.univ hu (fun _ => heatTest_meas s) hp hd.pred hv
    (same_coefficient_prefix he hs) hy

include hu in
theorem read_original (hs : s ≤ h) (hp : PredictableField F c)
    (hd : Multiplier F U d L) (he : SameCoefficient P h univ c U d)
    (hv : PredictableField F v)
    (hy : FullFormulas D s U d v (Y s) (heatTest s) Z) :
    FullFormulas D s univ c v (Y s) (heatTest s) Z :=
  full_formula_transport D hu MeasurableSet.univ (fun _ => heatTest_meas s) hd.pred hp hv
    (same_coefficient_symm (same_coefficient_prefix he hs)) hy

end Unified.Theory11.Restart43
