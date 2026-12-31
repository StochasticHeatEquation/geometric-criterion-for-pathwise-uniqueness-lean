import L43.TableColumns

/-! Pathwise absolute integrability follows from the undamped equation.
It does not require moments of either the start or the table. -/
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

variable {θ : ℝ}

theorem born_mem (hk : Rows (box T univ) θ (Unified.DotTakeover.L44.spread K 0))
    (s : ℝ≥0) (η : FiniteMeasure ℝ) :
    Integrable (born K 0 s η) (box T univ) := by
  have hm : Measurable (fun x : ℝ => (s,x)) := measurable_const.prodMk measurable_id
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  exact ((hk.pull hm).prod hi).integral_prod_right

theorem table_mem (hk : Rows (box T univ) θ (Unified.DotTakeover.L44.spread K 0))
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    Integrable (tableInput K 0 T ξ I ω) (box T univ) := by
  apply (born_mem hk 0 (ξ ω)).add
  apply integrable_finsetSum
  intro i _
  by_cases ht : I.time i ω < (T : WithTop ℝ≥0)
  · simp only [ite_eq_left ht]
    exact born_mem hk _ _
  simp only [ite_eq_right ht]
  exact integrable_zero _ _ _

include hu hb hc in
theorem table_l1 (hd : 0 < δ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hk : ∃ θ, Rows (box T univ) θ (Unified.DotTakeover.L44.spread K 0))
    (he : RawTable D K T U δ M c u ξ I) :
    ∀ᵐ ω ∂P, Integrable (vecTest u ω) (box T univ) := by
  obtain ⟨_,h⟩ := hk
  filter_upwards [he,marks_finite D hu hb T hd M,deposit_mem D hu hb hc hd M hp hs,
    charge_mem hu hb hc a δ hp hs] with ω hw hf hj hi
  have hN : IsFiniteMeasure ((D.N ω).restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have hmark : Integrable (impulses (D.N ω) K 0 T U δ M c u ω) (box T univ) :=
    ((h.pull hm).prod hj).integral_prod_right
  exact (((table_mem h ξ I ω).add hmark).sub (h.prod hi).integral_prod_right).congr
    (hw.mono fun _ h' => h'.symm)

end Unified.Theory11.BandClosure
