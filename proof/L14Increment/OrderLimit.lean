import L14Increment.Extract
import Actual.PathOrder
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

open SHEClosed.Joint SHEClosed.Conditional Tight.Series

def Strip (k : ℕ) : Set Records := {z | (z.2.1.val k).1 ≤ (z.1.1.val k).1}

theorem strip_closed (k : ℕ) : IsClosed (Strip k) :=
  isClosed_le ((PathSpace.coord_cont k).fst.comp continuous_snd.fst)
    ((PathSpace.coord_cont k).fst.comp continuous_fst.fst)

theorem Rows.strip (R : Rows i hg ν δ) (n k : ℕ) (hk : k ≤ n+2) :
    ∀ᵐ ω ∂law i, R.record n ω ∈ Strip k := by
  let b := recipe (row i n).layer (.power (α:=orderedAlpha i)) (by omega) (in_range i hg)
  have hd : 0 < 1/((n+2:ℕ):ℝ) := by positivity
  filter_upwards [(R n).property.2.1,
    generated_valid (madeDriver (source i)) (row i n).layer b ν hd,
    generated_valid (R.upperDriver n) (row i n).layer b (ν+δ) hd] with ω ho hu hx
  let u := Limit.slices (R.low n) ω
  let w := Limit.slices (R.top n) ω
  have he : encode u = (⟨embed hu,u,hu,rfl⟩ : Space) := by classical exact dite_eq_left hu
  have he' : encode w = (⟨embed hx,w,hx,rfl⟩ : Space) := by classical exact dite_eq_left hx
  change ((encode u).val k).1 ≤ ((encode w).val k).1
  rw [he,he']
  apply (Lp.coeFn_le _ _).mp
  have ht : ∀ᵐ z ∂Clock.spaceTime k, z.1 ∈ Ioc (0:ℝ) ((k:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [(hu.one k).coeFn_toLp,(hx.one k).coeFn_toLp,ht] with z hz hz' h
  have hzle : z.1.toNNReal ≤ ((n+2:ℕ):ℝ≥0) :=
    (Real.toNNReal_le_iff_le_coe.mpr h.2).trans (by exact_mod_cast hk)
  exact hz.trans_le ((NNReal.coe_mono (ho _ (Real.toNNReal_pos.mpr h.1) hzle z.2)).trans_eq hz'.symm)

theorem Rows.ordered_limit (R : Rows i hg ν δ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Z : Ω → Records}
    (lim : TendstoInDistribution (fun n => R.record (φ n)) atTop Z (fun _ => law i) P) :
    ∀ᵐ ω ∂P, Dominated (Z ω).2.1 (Z ω).1.1 := by
  apply ae_all_iff.mpr
  intro k
  have hc := strip_closed k
  have ha : ∀ᶠ n in atTop, law i (R.record (φ n) ⁻¹' Strip k) = 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
    have he := (ae_map_iff (lim.forall_aemeasurable n) hc.measurableSet).mpr
      (R.strip (φ n) k (by omega))
    have hu : (law i).map (R.record (φ n)) (Strip k)ᶜ = 0 := ae_iff.mp he
    rw [← Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable n) hc.measurableSet]
    exact (prob_compl_eq_zero_iff hc.measurableSet).mp hu
  have hb : 1 ≤ P (Z ⁻¹' Strip k) := by
    have port : limsup (fun n => law i (R.record (φ n) ⁻¹' Strip k)) atTop ≤ P (Z ⁻¹' Strip k) := by
      have e := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto hc
      simpa only [Measure.coe_toProbabilityMeasure,
        Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable _) hc.measurableSet,
        Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hc.measurableSet] using e
    apply le_trans _ port
    change 1 ≤ limsup (fun n => law i (R.record (φ n) ⁻¹' Strip k)) atTop
    rw [limsup_congr (show (fun n => law i (R.record (φ n) ⁻¹' Strip k)) =ᶠ[atTop] fun _ => 1 from ha),limsup_const]
  rw [← Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hc.measurableSet] at hb
  apply (ae_map_iff lim.aemeasurable_limit hc.measurableSet).mp
  apply ae_iff.mpr
  exact (prob_compl_eq_zero_iff hc.measurableSet).mpr (le_antisymm prob_le_one hb)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.strip
#print axioms SHEUnified.L14Increment.Rows.ordered_limit
