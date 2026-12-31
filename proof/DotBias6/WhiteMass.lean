import DotBias6.Uniform
import DotBias6.WhiteLower
import Unified.Local16.Normalized

/-! Same W and same scheme c for the two solutions. This includes
Scheme.regularized with A = univ, for every strictly positive ξ. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

theorem white_eligible
    (hx : WhitePath W c γ μ X u) (hy : WhitePath W c γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    ∀ l : ℝ, 0 < l → Eligible Q Z T 2 l := by
  intro Z Q l hl w hw
  obtain ⟨hm,hn,h0,hc,hc'⟩ := white_ratio hx hy ho hd he
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hz : Q (firstOvershoot Z T l w) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hc'.filter_mono hac.ae_le,h0.filter_mono hac.ae_le,
      Bias.positive hm hn hc h0 T] with ω hk hi hp
    rintro ⟨r,hr,hpre,hpost⟩
    have hlt : l < log (Z r ω) := (le_add_of_nonneg_right hw).trans_lt hpost
    have hr0 : 0 < r := by
      by_contra! h
      have hzr : r = 0 := le_bot_iff.mp h
      change l < log (ratio X Y d r ω) at hlt
      rw [hzr,hi,Real.log_one] at hlt
      exact hl.asymm hlt
    obtain ⟨q,hq,hq'⟩ := hp
    have hne : Z r ω ≠ 0 := (hq.trans_le (hq' r hr).1).ne'
    have hcont : ContinuousAt (fun u => log (Z u ω)) r := hk.continuousAt.log hne
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hr0⟩
    exact hlt.not_ge (le_of_tendsto (hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio r))) (mem_of_superset
        (self_mem_nhdsWithin (s := Iio r)) fun u hu => (hpre u hu).le))
  exact hz.le.trans bot_le

#check @white_mass_bias
#check @white_normalized_heat
#print axioms white_ratio
#print axioms white_mass_bias
#print axioms white_normalized_heat
#print axioms white_eligible
end DotBias6
