import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import CMProfileLoss
import ShortOriginalV8

/-! Read a bound on an extended conditional q-moment as a real
bound for its unpowered majorized statistic. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

theorem read_peak_bound {K : ℝ≥0∞} (hk : K ≠ ∞) (hq : 0 < q)
    {g : Ω → ℝ} (mg : Measurable g) (hg : ∀ ω, 0 ≤ g ω)
    {f : Ω → ℝ≥0∞} (hle : ∀ ω, ENNReal.ofReal (g ω) ≤ f ω)
    (hc : ∀ᵐ ω ∂P, (condLExp (F s) P f ω)^(1/q) ≤ K) :
    Integrable g P ∧ ∀ᵐ ω ∂P, P[g | F s] ω ≤ K.toReal^q := by
  let G := fun w => ENNReal.ofReal (g w)
  have mk := ENNReal.rpow_ne_top_of_nonneg hq.le hk
  have hu : condLExp (F s) P G ≤ᵐ[P] fun _ => K^q := by
    filter_upwards [condLExp_mono (mΩ:=F s) (ae_of_all P hle),hc] with ω h h'
    have e := ENNReal.rpow_le_rpow h' hq.le
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hq.ne',ENNReal.rpow_one] at e
    exact h.trans e
  have gi : (∫⁻ w, G w ∂P) ≠ ∞ := by
    rw [← lintegral_condLExp (F.le s) P G]
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae hu)
    rw [lintegral_const,measure_univ,mul_one]; exact mk
  have he : (fun z => (G z).toReal) = g := funext fun z => ENNReal.toReal_ofReal (hg _)
  have ig := integrable_toReal_of_lintegral_ne_top mg.ennreal_ofReal.aemeasurable gi
  have ep := toReal_condLExp (F s) mg.ennreal_ofReal.aemeasurable gi
  change (fun z => (condLExp (F s) P G z).toReal) =ᵐ[P]
    P[(fun z => (G z).toReal) | F s] at ep
  rw [he] at ep ig
  refine ⟨ig,?_⟩
  filter_upwards [hu,ep] with ω hv hw
  rw [← hw,ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono mk hv

def shortPrice (a γ q : ℝ) := (constant a γ q).toReal^q

def shortRatio (a γ q b : ℝ) := b ^ (((1-a*γ/2)/a)*q)

theorem short_ratio {b : ℝ} (ha : RootAux.Admissible α γ) (hq : 0 < q)
    (hb : 0 < b) (hb' : b < 1) :
    0 ≤ shortPrice α γ q ∧ 0 ≤ shortRatio α γ q b ∧ shortRatio α γ q b < 1 := by
  have h0 := zero_lt_one.trans ha.lower
  have hx := (mul_lt_of_lt_one_right h0 ha.sub).trans_le ha.upper
  have h1 : 0 < (1-α*γ/2)/α := div_pos (by linarith) h0
  exact ⟨Real.rpow_nonneg ENNReal.toReal_nonneg _,Real.rpow_nonneg hb.le _,
    Real.rpow_lt_one hb.le hb' (mul_pos h1 hq)⟩

end DotCM.Mix
#check @DotCM.Mix.read_peak_bound
#print axioms DotCM.Mix.read_peak_bound
#check @DotCM.Mix.short_ratio
#print axioms DotCM.Mix.short_ratio
