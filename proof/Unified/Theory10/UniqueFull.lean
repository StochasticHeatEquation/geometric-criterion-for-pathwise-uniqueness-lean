import Unified.Theory10.Full

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}

include hu hb hm hc in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem full_under (hx : Full D A T U c u G) :
    Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G := by
  refine ⟨hx.1,hx.2.1,?_⟩
  intro S hS
  obtain ⟨X,hX,he⟩ := hx.2.2 S hS
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  exact ⟨X,band_univ D (drive_supp A hc S u) hX,hac.ae_le he⟩

include hu hb hm hc in
theorem cap_full_agreement (hx : Capped D A T U M c u G) (hy : Full D A T U c v G) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 :=
  agree_under D hu hb hm A hc (cap_under D hu hb hm A hc le_rfl hx)
    (full_under D hu hb hm A hc hy)

include hu hb hc in
theorem full_unique (hx : Full D A T U c u G) (hy : Full D A T U c v G) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 := by
  have aux (i : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < capTime D hu hb i ω →
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 := by
    have hi : 0 < (i:ℝ) + 1 := by positivity
    let B := upperBand a T hu hb hi
    have hac : P.restrict (absent D B) ≪ capMeasure D B :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
    have he := agree_under D hu hb hi A hc (full_under D hu hb hi A hc hx)
      (full_under D hu hb hi A hc hy)
    filter_upwards [(ae_restrict_iff' (absent_meas D B)).mp (hac.ae_le he)] with ω hw
    exact fun ht => hw (no_mark_of_lt D hu hb hi ht)
  filter_upwards [cover_time D hu hb T,ae_all_iff.mpr aux] with ω hw he
  obtain ⟨i,hi⟩ := hw.exists
  exact he i hi

end Unified.Theory10
#print axioms Unified.Theory10.full_unique
