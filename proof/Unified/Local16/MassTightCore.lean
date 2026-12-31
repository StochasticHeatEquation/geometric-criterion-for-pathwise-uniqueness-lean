import Unified.Local16.MassTightFirst
import Unified.Local16.MassTightRound

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d b B K q C α : ℝ}

theorem mass_tight_core [F.IsComplete P] [IsProbabilityMeasure Q]
    (ac : Q ≪ P)
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w))
    (jump : ∀ᵐ w ∂P, ∀ t > 0, Function.leftLim (massDifference X Y w) t ≤ massDifference X Y w t)
    (nonneg : ∀ᵐ w ∂Q, ∀ t, 0 ≤ massDifference X Y w t)
    (cut : CutMassTailBound Q F X Y q B C)
    (hd : 0 < d) (hb : 0 < b) (hlo : 1 ≤ d * exp b) (hhi : d * exp b ≤ 2)
    (hB : 4 < B) (hK : B < K) (hα : 1 < α)
    (overshoot : Q (firstOvershoot (ratio X Y d) 2 b (log (B/(2*(d*exp b))))) ≤
      ENNReal.ofReal (exp (-(α-1)*log (B/(2*(d*exp b))))) *
        Q (logHit (ratio X Y d) 2 b)) :
    Q (massExceeds X Y 0 2 K) ≤
      ENNReal.ofReal ((B/4)^(1-α)) + ENNReal.ofReal (2*C*K^(1-q)) := by
  let a := d * exp b
  let τ : Ω → ℝ≥0 := fun w => massFirst (massDifference X Y w) a 2
  let O := firstOvershoot (ratio X Y d) 2 b (log (B/(2*a)))
  let E := {w | ∀ᶠ n in atTop, w ∈ roundedGood X Y τ B K n}
  have pa : 0 < a := mul_pos hd (exp_pos _)
  have pB : 0 < B := by linarith
  have stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) := massFirst_stop ad cad jump
  have bound (w : Ω) : τ w ≤ 2 := massFirst_le _ _ _
  have sub : ∀ᵐ w ∂Q, w ∈ massExceeds X Y 0 2 K → w ∈ O ∪ E := by
    filter_upwards [cad.filter_mono ac.ae_le,jump.filter_mono ac.ae_le,nonneg] with w hw hj hn ht
    obtain ⟨s,hs,hks⟩ := ht
    have hc := cadlag_upper hw hj
    have hit : a ≤ massDifference X Y w (τ w) := massFirst_hit hc ⟨s,hs.2,by linarith⟩
    by_cases bad : B/2 < massDifference X Y w (τ w)
    · left
      refine ⟨τ w,bound w,?_,?_⟩
      · intro t ht
        have pre : massDifference X Y w t < a := massFirst_pre ht
        by_cases hzero : massDifference X Y w t = 0
        · simpa [ratio,hzero] using hb
        · apply (Real.log_lt_iff_lt_exp (div_pos (lt_of_le_of_ne (hn t) (Ne.symm hzero)) hd)).mpr
          exact (div_lt_iff₀ hd).mpr (by simpa [mul_comm] using pre)
      · have hpos : 0 < ratio X Y d (τ w) w := div_pos (by linarith) hd
        apply (Real.lt_log_iff_exp_lt hpos).mpr
        rw [Real.exp_add,Real.exp_log (div_pos pB (by positivity))]
        change exp b * (B / (2 * (d * exp b))) < massDifference X Y w (τ w) / d
        apply (lt_div_iff₀ hd).mpr
        have ee : exp b * (B / (2 * (d * exp b))) * d = B/2 := by
          field_simp
        rwa [ee]
    · right
      have hτs : τ w < s := by
        by_contra! hh
        rcases hh.eq_or_lt with eq|lt
        · rw [eq] at hks
          linarith
        · have hp : massDifference X Y w s < a := massFirst_pre lt
          linarith
      exact eventual_round_good hw (by linarith) (by linarith) hτs hs.2 hks
  have ho : Q O ≤ ENNReal.ofReal ((B/4)^(1-α)) := by
    have e : exp (-(α-1)*log (B/(2*a))) = (B/(2*a))^(1-α) := by
      rw [Real.rpow_def_of_pos (div_pos pB (by positivity))]
      congr 1
      ring
    have hs : B/4 ≤ B/(2*a) := by
      exact div_le_div_of_nonneg_left pB.le (by positivity) (by linarith)
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < B/4) hs (show 1-α ≤ 0 by linarith)
    calc
      Q O ≤ ENNReal.ofReal (exp (-(α-1)*log (B/(2*a)))) * Q (logHit (ratio X Y d) 2 b) := overshoot
      _ ≤ ENNReal.ofReal (exp (-(α-1)*log (B/(2*a)))) * 1 := mul_le_mul_right prob_le_one _
      _ ≤ ENNReal.ofReal ((B/4)^(1-α)) := by rw [mul_one,e]; exact ENNReal.ofReal_le_ofReal hr
  calc
    _ ≤ Q (O ∪ E) := measure_mono_ae sub
    _ ≤ Q O + Q E := measure_union_le _ _
    _ ≤ _ := add_le_add ho (eventual_round_prob ad (cad.filter_mono ac.ae_le) cut hK stop bound)

end Unified.Local16
#print axioms Unified.Local16.mass_tight_core
