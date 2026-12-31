import Unified.TimeRaw
import Unified.MildShift
import Unified.BridgeApprox

/-! Rectangular truncations remain in finite deterministic windows after
translation by any finite stopping time. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable

def rect (a : Index) (n : ℕ) : Window a where
  carrier := Iic (n : ℝ≥0) ×ˢ spanningSets ((volume : Measure ℝ).prod (marks a)) n
  measurable := measurableSet_Iic.prod (measurableSet_spanningSets ..)
  finite := by
    rw [intensity,Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ (measure_spanningSets_lt_top ..).ne
    have he := NNReal.isEmbedding_coe.measurableEmbedding
      (by rw [NNReal.range_coe]; exact measurableSet_Ici)
    rw [he.comap_apply]
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))
      (a := 0) (b := (n:ℝ))).ne (measure_mono ?_)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v.val_nonneg,by simpa using (NNReal.coe_le_coe.mpr (show v ≤ n from hv))⟩

theorem rect_eventually (a : Index) (p : Point) :
    ∀ᶠ n in atTop, p ∈ (rect a n).carrier := by
  let μ := (volume : Measure ℝ).prod (marks a)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets μ n by simp)
  filter_upwards [eventually_ge_atTop k,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p.1)] with n hn ht
  exact ⟨ht,monotone_spanningSets μ hn hk⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}

theorem trunc_rect (h : MarkedPredictable F g) (a : Index) :
    Approx a F g (trunc (rect a) Nat.cast g) :=
  trunc_approx h (rect a) (rect_eventually a) Nat.cast (fun n ↦ Nat.cast_nonneg n)
    tendsto_natCast_atTop_atTop

theorem approx_shift (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (h : MarkedPredictable F g) (a : Index) :
    Approx a (filtration hτ) (shifted τ g)
      (fun n ↦ shifted τ (trunc (rect a) Nat.cast g n)) := by
  have hu := trunc_rect h a
  constructor
  · intro n
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    refine ⟨markedField hτ (hu.finite n).pred,
      ⟨B,fun z ↦ hB (z.1,translate (τ z.1) z.2)⟩,⟨rect a n,?_⟩⟩
    intro z hz
    unfold shifted trunc
    apply indicator_of_notMem
    intro he
    have ht : τ z.1 + z.2.1 ≤ n := he.1
    exact hz ⟨le_add_self.trans ht,he.2⟩
  · exact fun n z ↦ hu.dom n (z.1,translate (τ z.1) z.2)
  · exact fun z ↦ hu.lim (z.1,translate (τ z.1) z.2)

end Unified.Shift
#print axioms Unified.Shift.approx_shift
