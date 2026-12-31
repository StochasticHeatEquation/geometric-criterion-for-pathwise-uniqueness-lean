import L43.BandStep
import L44.FieldCompare

/-! The ordinal labels of the finite source play no role. A single
comparison of kernels at the actual source age suffices for each label. -/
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

def born (K : RowK) (d : ℝ) (s : ℝ≥0) (η : FiniteMeasure ℝ) :=
  act η.toMeasure (fun x => Unified.DotTakeover.L44.spread K d (s,x)) (fun _ => 1)

def tableInput (K : RowK) (d : ℝ) (T : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) (ω : Ω) (z : ST) : ℝ :=
  birth K d (ξ ω) z + ∑ i, if I.time i ω < (T : WithTop ℝ≥0) then
    born K d (I.time i ω).untopA (I.mass i ω) z else 0

theorem born_le (V : Theory10.Window) (hd : 0 < d) (T s : ℝ≥0) (η : FiniteMeasure ℝ) :
    ∀ᵐ z ∂box T univ, PosLe (born (V.density Wiener) d s η z) (born freeK d s η z) := by
  have hm : Measurable (fun x : ℝ => (s,x)) := measurable_const.prodMk measurable_id
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  exact ((spread_free hd T).pull hm).apply_le (fun x => spread_le V d (s,x)) hi
    (f := fun _ => 1) (ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩)

theorem pos_sum {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, PosLe (f i) (g i)) :
    PosLe (∑ i, f i) (∑ i, g i) :=
  ⟨Finset.sum_nonneg fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem table_input_le (V : Theory10.Window) (hd : 0 < d) (T : ℝ≥0)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    ∀ᵐ z ∂box T univ, PosLe (tableInput (V.density Wiener) d T ξ I ω z)
      (tableInput freeK d T ξ I ω z) := by
  filter_upwards [birth_le V hd T (le_refl (ξ ω).toMeasure),ae_all_iff.mpr
    (fun i => born_le V hd T (I.time i ω).untopA (I.mass i ω))] with z h hi
  apply h.plus
  apply pos_sum
  intro i
  split
  · exact hi i
  exact ⟨le_rfl,le_rfl⟩

end Unified.Theory11.BandClosure
