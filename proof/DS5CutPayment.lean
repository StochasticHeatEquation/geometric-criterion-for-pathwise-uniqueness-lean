import DS5EarnGrowth

/-! The stopped conditional payoff for the actual cut, including its
    zero extension. There is no assumption on the opposite-sign edit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart DS5.Success
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Cut
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R : ℝ}
  {p : Trial P F q H a K A h} {X : Paths.Process Ω} {θ : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E} {μ : State} {u : ℝ≥0} {J : ℕ}

theorem receipt (exit : ExitData p X θ id δ b)
    (ord : OrderedRestart P F p.t p.cut μ X θ id N ρ f)
    (J : ℕ) (R : ℝ) :
    (tube (upper p) (upper p) (floorAt J H R) R (2-p.t)).indicator (upper p 2) =ᵐ[P]
      p.cut.indicator (fun w =>
        earned J H R (2-p.t) (twoReaders f (starts p.cut X p.t θ id w,N w))) := by
  let D := tube (upper p) (upper p) (floorAt J H R) R (2-p.t)
  have e : upper p 2 = upper p (2-p.t) := by
    rw [upper,Function.comp_apply,Function.comp_apply,term,DS5.Cut.last]
  filter_upwards [upper_matches exit ord] with w hw
  by_cases h : w ∈ p.cut
  · let z := twoReaders f (starts p.cut X p.t θ id w,N w)
    have he : ∀ v ≤ 2-p.t, upper p v w = diff v z := by
      intro v hv
      simpa only [if_pos h] using hw v hv
    have iff : w ∈ D ↔ z ∈ partialEvent J H R (2-p.t) := by
      constructor
      · intro g v hv
        rw [← he v hv]
        exact g v hv
      · intro g v hv
        rw [he v hv]
        exact g v hv
    rw [indicator_of_mem h]
    change D.indicator (upper p 2) w = (partialEvent J H R (2-p.t)).indicator (diff (2-p.t)) z
    by_cases hd : w ∈ D
    · rw [indicator_of_mem hd,indicator_of_mem (iff.mp hd),e,he _ le_rfl]
    · rw [indicator_of_notMem hd,indicator_of_notMem (mt iff.mpr hd)]
  · rw [indicator_of_notMem h]
    by_cases hd : w ∈ D
    · rw [indicator_of_mem hd,e,hw _ le_rfl,if_neg h]
    exact indicator_of_notMem hd _

theorem conditional_growth (exit : ExitData p X θ id δ b)
    (ord : OrderedRestart P F p.t p.cut μ X θ id N ρ f)
    (fresh : Fresh P (F p.t) N ρ) (mf : Measurable f)
    (hR : 0 < R)
    (early : ∀ᵐ w ∂P.restrict p.cut, EarlyBound ρ f (exitAt p.cut X p.t θ w)
      (exitAt p.cut X p.t id w) (gapAt p.cut X p.t θ id 0 w) J H R (2-p.t)) :
    ∀ᵐ w ∂P, 3 * upper p 0 w / 4 ≤ P[(tube (upper p) (upper p) (floorAt J H R)
      R (2-p.t)).indicator (upper p 2) | filtration p 0] w := by
  let g := starts p.cut X p.t θ id
  let l := earned J H R (2-p.t) ∘ twoReaders f
  have my : Measurable (twoReaders f) :=
    (mf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (mf.comp (measurable_fst.snd.prodMk measurable_snd))
  have ml : Measurable l := (earned_meas _ _ _ _).comp my
  obtain ⟨hi,hj⟩ := fresh_test fresh ord.start ml (fun z => earned_bound hR J H (2-p.t) _)
  have h0 : filtration p 0 = F p.t := congrArg F (init p)
  rw [h0]
  have he := (condExp_congr_ae (m:=F p.t) (receipt exit ord J R)).trans
    (condExp_indicator hi p.mc)
  filter_upwards [he,hj,exit.matching,exit.off,(ae_restrict_iff' (F.le _ _ p.mc)).mp early]
    with w hw hq hm off hl
  rw [hw,upper,Function.comp_apply,init]
  by_cases hc : w ∈ p.cut
  · have ed := hm 0 bot_le
    rw [zero_add] at ed
    rw [indicator_of_mem hc,ed]
    exact (hl hc).trans_eq hq.symm
  · rw [indicator_of_notMem hc,off hc,mul_zero,zero_div]

theorem fourth_bound {x : ℝ} {π : Measure ℝ} (hA : 0 ≤ A)
    (h4 : fourth 0 (centered x π) ≤ ENNReal.ofReal (A*h^2)) :
    Integrable (fun z => z^4) (centered x π) ∧
    (∫ z, z^4 ∂centered x π) ≤ A*h^2 := by
  have hn : 0 ≤ᵐ[centered x π] (fun z => z^4) :=
    ae_of_all _ fun z => by change (0:ℝ) ≤ z^4; positivity
  have hm := (measurable_id.pow_const 4 : Measurable (fun z : ℝ => z^4)).aestronglyMeasurable
    (μ:=centered x π)
  simp only [fourth,sub_zero] at h4
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (h4.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h4).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hA (sq_nonneg h)))

#print axioms receipt
#print axioms conditional_growth
#print axioms fourth_bound
end DS5.Cut
