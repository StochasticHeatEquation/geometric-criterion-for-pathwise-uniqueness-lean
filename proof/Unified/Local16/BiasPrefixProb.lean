import Unified.Local16.CutMassTailRead
import Unified.Local16.BiasProfileStart
import Unified.Local16.BiasSegmentMoment
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
universe v

theorem bias_prefix_prob {k c K e C₀ C₄ Cclock B ε : ℝ} {D : ℝ≥0∞}
    (hc : 0 < c) (hK : 0 < K) (he : 0 < e) (he' : e < 1) (hk : 2*K*e ≤ 1)
    (hC₀ : 0 ≤ C₀) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cclock) (hD : D ≠ ∞) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {X Y : Paths.Process Ω} {A : ℝ≥0 → Ω → ℝ} {J : ℕ} {a δ : ℝ},
      Adapted F X → Adapted F Y →
      (∀ᵐ w ∂P, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ)) →
      Q ≪ P → NormalizedHeatInput Q F X Y →
      (∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t) →
      (∀ᵐ w ∂Q, normalized X Y 0 fourthTest w ≤ ENNReal.ofReal (C₄*(prefixScale J : ℝ)^2)) →
      (∀ᵐ w ∂Q, ∀ i ≤ J, biasLowHeight Y J k i 0 w ≤ C₀) →
      (∀ᵐ w ∂Q, Monotone (fun t => A t w)) →
      SegmentFourthInput Q F Y A J k c K e D →
      Q.real (clockPrefixGood (fun t w => massDifference X Y w t) A J a δ Cclock)ᶜ ≤ ε/5 →
      Q.real (massExceeds X Y 0 (prefixTime J 0) B) ≤ ε/5 →
      Q.real {w | w ∉ massExceeds X Y 0 (prefixTime J 0) B ∧
        ∀ n, 1 ≤ n → n ≤ J →
          (∑ i ∈ Ioc 0 n, (profileMoment X Y J i w+
             log (1+biasLowHeight Y J k i (prefixTime J i) w))) ≤
             C*(n+1+prefixPenalty (fun t w => massDifference X Y w t) J a δ w)}ᶜ ≤ ε := by
  obtain ⟨Cp,hCp,hprof⟩ := profile_prefix_regression.{v} (K := (profileConstant C₄).toReal) ENNReal.toReal_nonneg (by linarith : 0 < ε/5)
  obtain ⟨Cf,hCf,hseg⟩ := reverse_l2_prefix.{v} (K₀ := D.toReal) (K := 1+D.toReal) ENNReal.toReal_nonneg
    (by positivity) (by linarith : 0 < ε/5)
  obtain ⟨G,hG,hlog⟩ := geometric_log_prefix hc hK he he' hk hC₀
  let Csum := 1+Cf+Cclock
  let C := Cp+G*(1+Csum)
  refine ⟨C,by positivity,?_⟩
  intro Ω m P Q ppr qpr F fc X Y A J a δ hx hy ordP ac heat pos ini start mono seg clock mass
  let M := fun t w => massDifference X Y w t
  let p := profileMoment X Y J
  let f := segmentPower Y A J k c K e
  let ff := segmentFactor Y A J k c K
  let GoodP := {w | ∀ n, 1 ≤ n → n ≤ J → partialSum p n w ≤ Cp*(n+1)}
  let GoodF := {w | ∀ n, 1 ≤ n → n ≤ J → partialSum f n w ≤ Cf*(n+1)}
  let GoodA := clockPrefixGood M A J a δ Cclock
  let GoodM := (massExceeds X Y 0 (prefixTime J 0) B)ᶜ
  have pm (i : ℕ) (hi : i ≤ J) : MemLp (p i) 2 Q ∧ ∫ w, (p i w)^2 ∂Q ≤ (profileConstant C₄).toReal := by
    obtain ⟨h₁,h₂,_⟩ := profile_moment_sq hC₄ hx hy ordP ac heat pos ini hi
    exact ⟨h₁,h₂⟩
  have pmeas (i : ℕ) (_ : i ≤ J) : Measurable[F (prefixTime J i)] (p i) :=
    ((normalized_meas_actual hx hy ordP _ (f := squareTest) (by unfold squareTest; fun_prop)).ennreal_toReal).div_const _
  have hp : Q.real GoodPᶜ ≤ ε/5 :=
    hprof pmeas pm (fun i l hi hl => profile_actual_regression hC₄ hx hy ordP ac heat pos ini hi hl)
  have fm (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ J) := segment_power_moments hD he seg hi hj
  have hF : Q.real GoodFᶜ ≤ ε/5 :=
    hseg (prefixTime_antitone J)
      (fun i hi hj => ((seg.1 i hi hj).ennreal_toReal).pow_const _)
      (fun i w => Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (fun i hi hj => ⟨(fm i hi hj).1,(fm i hi hj).2.1⟩)
      (fun i hi hj => (fm i hi hj).2.2.1)
  have fn : ∀ᵐ w ∂Q, ∀ l, 1 ≤ l → l ≤ J → ff l w ≠ ∞ := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : 1 ≤ i ∧ i ≤ J
    · exact ((fm i h.1 h.2).2.2.2).mono fun _ hw _ _ => hw
    · exact ae_of_all _ fun _ hi hj => (h ⟨hi,hj⟩).elim
  let Bad := GoodPᶜ ∪ GoodFᶜ ∪ GoodAᶜ ∪ GoodMᶜ
  have bd : Q.real Bad ≤ ε := by
    have h₁ := measureReal_union_le (μ := Q) GoodPᶜ GoodFᶜ
    have h₂ := measureReal_union_le (μ := Q) (GoodPᶜ ∪ GoodFᶜ) GoodAᶜ
    have h₃ := measureReal_union_le (μ := Q) (GoodPᶜ ∪ GoodFᶜ ∪ GoodAᶜ) GoodMᶜ
    have hmass : Q.real GoodMᶜ ≤ ε/5 := by simpa [GoodM] using mass
    dsimp [Bad]
    linarith [hp,hF,clock,hmass]
  refine (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ?_)).trans bd
  filter_upwards [start,mono,fn] with w hw hmono hfin hbad
  by_contra hnot
  have gp : w ∈ GoodP := by by_contra hp'; exact hnot (Or.inl (Or.inl (Or.inl hp')))
  have gf : w ∈ GoodF := by by_contra hf'; exact hnot (Or.inl (Or.inl (Or.inr hf')))
  have ga : w ∈ GoodA := by by_contra ha'; exact hnot (Or.inl (Or.inr ha'))
  have gm : w ∈ GoodM := by by_contra hm'; exact hnot (Or.inr hm')
  apply hbad
  refine ⟨gm,?_⟩
  intro n hn hj
  let U := prefixPenalty M J a δ w
  have hU : 0 ≤ U := prefixPenalty_nonneg .. 
  have ha (l) : 0 ≤ clockIncrement A J l w :=
    sub_nonneg.mpr (hmono (prefixTime_antitone J (Nat.sub_le l 1)))
  let H (i : ℕ) := 1+(ff i w).toReal^(2*e)+clockIncrement A J i w
  have hsum (l : ℕ) (hl : l ≤ J) : ∑ i ∈ Ioc 0 l, H i ≤ Csum*(l+1+U) := by
    by_cases hzero : l = 0
    · subst l; simp; positivity
    have h₁ : partialSum f l w ≤ Cf*(l+1) := gf l (by omega) hl
    have h₂ := ga l (by omega : 1 ≤ l) hl
    have eqsum : (∑ i ∈ Ioc 0 l, H i) = (l:ℝ)+partialSum f l w+
        ∑ i ∈ Ioc 0 l, clockIncrement A J i w := by
      unfold H partialSum f segmentPower
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one]
    rw [eqsum]
    change (∑ i ∈ Ioc 0 l, clockIncrement A J i w) ≤ Cclock*(l+1+U) at h₂
    dsimp [Csum]
    nlinarith only [h₁,h₂,hU,hCf,mul_nonneg hCf hU]
  have hl := hlog (J := J) (n := n) (C := Csum) (U := U)
    (b := fun i l => biasLowHeight Y J k i (prefixTime J l) w) (f := fun i => (ff i w).toReal)
    (A := fun i => clockIncrement A J i w) hj (by positivity) hU
    (fun i l _ _ _ => biasLowHeight_nonneg ..) (fun i _ hi => by rw [prefixTime_end]; exact hw i hi)
    (fun _ => ENNReal.toReal_nonneg) ha
    (fun i l hi hil hJ => segment_step hi hil (ha l) (hfin l (by omega) hJ)) hsum
  have hpp := gp n hn hj
  rw [Finset.sum_add_distrib]
  change partialSum p n w+_ ≤ _
  dsimp [C]
  have hmul := mul_nonneg hCp hU
  nlinarith only [hl,hpp,hmul]

end Unified.Local16
#print axioms Unified.Local16.bias_prefix_prob
