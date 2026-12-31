import Unified.Theory10.FirstMark

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)

def capTime (n : ℕ) :=
  firstMark D hu hb (show 0 < (n : ℝ) + 1 by positivity)

theorem capTime_mono : Monotone (capTime D hu hb) := by
  intro i j hij ω
  apply sInf_le_sInf
  rintro _ ⟨s,rfl,h⟩
  refine ⟨s,rfl,fun hh => h ?_⟩
  apply measure_mono_null _ hh
  intro p hp
  exact ⟨hp.1,hp.2.1,lt_of_le_of_lt (by exact_mod_cast (Nat.add_le_add_right hij 1) :
    (i : ℝ) + 1 ≤ (j : ℝ) + 1) hp.2.2⟩

theorem cover_time (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (T : WithTop ℝ≥0) < capTime D hu hb n ω := by
  filter_upwards [cap_exhaustion D hu hb T,ae_all_iff.mpr fun n : ℕ =>
    before_first D hu hb (show 0 < (n : ℝ) + 1 by positivity) T] with ω h he
  filter_upwards [h] with n hn using (he n).mpr hn

/-- The remaining equation-specific hypothesis is deterministic-horizon
agreement under the conditional law for the smaller cap. -/
theorem conditional_patch [F.IsComplete P] (T : ℝ≥0) (X : Set ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (hp : ∀ i, PredictableField F (H i))
    (h : ∀ i j : ℕ, i ≤ j → ∀ r : ℝ≥0, 0 < r → r ≤ T →
      ∀ᵐ ω ∂P[|absent D (upperBand a r hu hb (show 0 < (i : ℝ) + 1 by positivity))],
        ∀ᵐ p ∂timeSpace, p.1 ∈ Ioc 0 r → p.2 ∈ X → H i p.1 ω p.2 = H j p.1 ω p.2) :
    PredictableField F (patch (capTime D hu hb) H) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂timeSpace, p.1 ∈ Ioc 0 T → p.2 ∈ X →
      ∀ j, (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb j ω →
        patch (capTime D hu hb) H p.1 ω p.2 = H j p.1 ω p.2) := by
  refine ⟨predictable_patch (fun n => first_stopping D hu hb
    (show 0 < (n : ℝ) + 1 by positivity)) hp,patch_agrees T X ?_⟩
  intro i j hij r hr hrT
  have hh := h i j hij r hr hrT
  let B := upperBand a r hu hb (show 0 < (i : ℝ) + 1 by positivity)
  have hac : P.restrict (absent D B) ≪ P[|absent D B] :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  have hevent := (ae_restrict_iff' (absent_meas D B)).mp (hac.ae_le hh)
  filter_upwards [hevent,before_first D hu hb (show 0 < (i : ℝ) + 1 by positivity) r]
    with ω hw he using fun hω => hw (he.mp hω)

end Unified.Theory10
#print axioms Unified.Theory10.capTime_mono
#print axioms Unified.Theory10.cover_time
#print axioms Unified.Theory10.conditional_patch
