import DS5Success
import Mathlib.Probability.Kernel.CondDistrib

/-! From deterministic mass-biased probabilities to the starting-past
    estimate needed in success_uniform. The law to be identified is that
    of a single real read on the full pair. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace DS5.Success

variable {Δ : Type*} [MeasurableSpace Δ] {L : Measure Δ} {Z : Δ → ℝ}
  {S : Set Δ} {b : ℝ}

def massBias (L : Measure Δ) (Z : Δ → ℝ) (b : ℝ) :=
  L.withDensity (fun x => ENNReal.ofReal (Z x / b))

theorem massBias_read (hb : 0 < b) (hz : Measurable Z) (hn : 0 ≤ᵐ[L] Z)
    (hs : MeasurableSet S) :
    (massBias L Z b).real S = (∫ x, S.indicator Z x ∂L) / b := by
  rw [massBias,withDensity_real_apply_eq_integral
    ((hz.div_const b).ennreal_ofReal.aemeasurable.restrict)
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hs.nullMeasurableSet,
    integral_indicator hs,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hn] with x hx
  exact ENNReal.toReal_ofReal (div_nonneg hx hb.le)

theorem weighted_lower (hb : 0 < b) (hz : Measurable Z) (hn : 0 ≤ᵐ[L] Z)
    (hs : MeasurableSet S) (hg : 3/4 ≤ (massBias L Z b).real S) :
    3 * b / 4 ≤ ∫ x, S.indicator Z x ∂L := by
  rw [massBias_read hb hz hn hs] at hg
  linarith [(le_div_iff₀ hb).mp hg]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [n : MeasurableSpace E] {Y : Ω → E} {U m₀ : Ω → ℝ} {C : Set Ω}

/-- For the application, U = 1_G M₂ where G is the unrestricted tube on
    [0,1-h], m₀ = M₀, and n.comap Y is the starting sigma field.
    On a realized start, S is the same tube for the deterministic pair
    and Z its time-two mass. No division by a zero starting mass occurs. -/
theorem growth_from_law (Δ : Type*) [MeasurableSpace Δ] (hy : Measurable Y)
    (hi : Integrable U P) (hn : 0 ≤ᵐ[P] U)
    (hzero : ∀ᵐ ω ∂P, ω ∉ C → m₀ ω = 0)
    (hlaw : ∀ᵐ ω ∂P, ω ∈ C → 0 < m₀ ω ∧
      ∃ (L : Measure Δ) (Z : Δ → ℝ) (S : Set Δ), Measurable Z ∧ 0 ≤ᵐ[L] Z ∧
        MeasurableSet S ∧ condDistrib U Y P (Y ω) = L.map (S.indicator Z) ∧
        3/4 ≤ (massBias L Z (m₀ ω)).real S) :
    ∀ᵐ ω ∂P, 3 * m₀ ω / 4 ≤ P[U | n.comap Y] ω := by
  filter_upwards [hzero,hlaw,condExp_nonneg (m:=n.comap Y) hn,
    condExp_ae_eq_integral_condDistrib' hy hi] with ω hz hw hp he
  by_cases hc : ω ∈ C
  · obtain ⟨hb,L,Z,S,mz,hn',ms,e,hg⟩ := hw hc
    rw [he,e]
    change _ ≤ ∫ y, id y ∂L.map (S.indicator Z)
    rw [integral_map (mz.indicator ms).aemeasurable stronglyMeasurable_id.aestronglyMeasurable]
    exact weighted_lower hb mz hn' ms hg
  · rw [hz hc,mul_zero,zero_div]
    exact hp

#print axioms massBias_read
#print axioms weighted_lower
#print axioms growth_from_law
end DS5.Success
