import Unified.Local16.PrefixResidualSum
import Unified.Local16.PrefixClockAlgebra

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
universe v

def clockPrefixGood {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ) (J : ℕ) (a δ C : ℝ) : Set Ω :=
  {w | ∀ n, 1 ≤ n → n ≤ J →
    (∑ i ∈ Ioc 0 n, (A (prefixTime J (i-1)) w-A (prefixTime J i) w)) ≤
      C*(n+1+prefixPenalty M J a δ w)}

theorem biased_prefix_clock_core {a δ c c₁ B ε : ℝ}
    (hc : 0 < c) (hc₁ : 0 < c₁) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
      {F : Filtration ℝ≥0 m} {J : ℕ} {M L A : ℝ≥0 → Ω → ℝ} {R : ℝ},
      (∀ t, Measurable[F t] (L t)) →
      (∀ t, Measurable[F t] (A t)) →
      (∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < M t w ∧ log (M t w) = L t w+c₁*A t w+R) →
      (∀ s t : ℝ≥0, s ≤ t → t ≤ 2 → ∀ E : Set Ω, MeasurableSet[F s] E → ∀ z ≥ 0,
        Q (E ∩ {w | z < -(L t w-L s w)-(c₁/2)*(A t w-A s w)}) ≤ ENNReal.ofReal (exp (-c*z))*Q E) →
      Q.real {w | B < M (prefixTime J 0) w} ≤ ε/2 →
      Q.real (clockPrefixGood M A J a δ C)ᶜ ≤ ε := by
  obtain ⟨b,hb,hres⟩ := reverse_tail_prefix.{v} hc (half_pos he)
  let B' := max B 1
  let S := |log B'|+|a| *log 2+|δ| +b+1
  have pS : 0 < S := by
    dsimp [S]
    have h := mul_nonneg (abs_nonneg a) (Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ)))
    linarith [abs_nonneg (log B'),abs_nonneg δ]
  refine ⟨(2/c₁)*S,by positivity,?_⟩
  intro Ω m Q pr F J M L A R ml ma eq tail upper
  let f := prefixResidual L A c₁ J
  have mf (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ J) : Measurable[F (prefixTime J (i-1))] (f i) := by
    have h := F.mono (prefixTime_antitone J (Nat.sub_le i 1))
    exact (((((ml _).sub ((ml _).mono h le_rfl)).neg).sub
      (((ma _).sub ((ma _).mono h le_rfl)).const_mul (c₁/2))).max measurable_const)
  have nn (i : ℕ) (w : Ω) : 0 ≤ f i w := le_max_right .. 
  have ht (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ J) (E : Set Ω)
      (e : MeasurableSet[F (prefixTime J i)] E) (z : ℝ) (hz : 0 ≤ z) :
      Q (E ∩ {w | z < f i w}) ≤ ENNReal.ofReal (exp (-c*z))*Q E := by
    have es : {w | z < f i w} = {w | z < -(L (prefixTime J (i-1)) w-L (prefixTime J i) w)-
        (c₁/2)*(A (prefixTime J (i-1)) w-A (prefixTime J i) w)} := by
      ext w
      simp [f,prefixResidual,lt_max_iff,not_lt_of_ge hz]
    rw [es]
    exact tail _ _ (prefixTime_antitone J (Nat.sub_le i 1)) ((prefixTime_le_one J _).trans (by norm_num)) E e z hz
  let E := {w | ∀ n, 1 ≤ n → n ≤ J → partialSum f n w ≤ b*(n+1)}
  let H := {w | B' < M (prefixTime J 0) w}
  have he' : Q.real Eᶜ ≤ ε/2 := hres (prefixTime_antitone J) mf nn ht
  have hh : Q.real H ≤ ε/2 := (measureReal_mono (fun w hw => (le_max_left B 1).trans_lt hw)).trans upper
  have sub : ∀ᵐ w ∂Q, w ∈ (clockPrefixGood M A J a δ ((2/c₁)*S))ᶜ → w ∈ H ∪ Eᶜ := by
    filter_upwards [eq] with w hw hbad
    by_contra h
    have h1 : w ∉ H := fun hw => h (Or.inl hw)
    have h2 : w ∈ E := by by_contra hn; exact h (Or.inr hn)
    apply hbad
    intro n hn hj
    have hp (i : ℕ) : prefixTime J i ≤ 2 := (prefixTime_le_one J _).trans (by norm_num)
    have hpath := prefix_clock_path (a := a) (δ := δ) (J := J) (n := n) (B := B') (c₁ := c₁) (R := R)
      hj (zero_lt_one.trans_le (le_max_right B 1)) hc₁ (le_of_not_gt h1) (fun i _ => (hw _ (hp i)).1) (fun i _ => (hw _ (hp i)).2)
    have hrs := h2 n hn hj
    have hU := prefixPenalty_nonneg M J a δ w
    let U := prefixPenalty M J a δ w
    have hsum : (c₁/2)*(∑ i ∈ Ioc 0 n, (A (prefixTime J (i-1)) w-A (prefixTime J i) w)) ≤ S*(n+1+U) := by
      refine hpath.trans ?_
      have ha := mul_nonneg (abs_nonneg a) (Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ)))
      dsimp [S,U]
      nlinarith only [hrs,abs_nonneg (log B'),abs_nonneg δ,hb,hU,ha,
        mul_nonneg (abs_nonneg (log B')) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        mul_nonneg (abs_nonneg (log B')) hU,mul_nonneg (abs_nonneg δ) hU,mul_nonneg hb hU,mul_nonneg ha hU]
    have hdiv : (∑ i ∈ Ioc 0 n, (A (prefixTime J (i-1)) w-A (prefixTime J i) w)) ≤ S*(n+1+U)/(c₁/2) := (le_div_iff₀ (half_pos hc₁)).mpr (by rw [mul_comm]; exact hsum)
    have e : S*(n+1+U)/(c₁/2) = (2/c₁)*S*(n+1+U) := by field_simp
    exact hdiv.trans_eq e
  have hb' : Q.real (H ∪ Eᶜ) ≤ ε := (measureReal_union_le _ _).trans (by linarith)
  exact (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae sub)).trans hb'

end Unified.Local16
#print axioms Unified.Local16.biased_prefix_clock_core
