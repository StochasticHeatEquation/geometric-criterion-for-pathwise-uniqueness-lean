import Unified.Local18.RealUpper
import Mathlib.Topology.Semicontinuity.Basic

/-!
One prescribed site and one vacant interval suffice for the unit
detector. Compactness, when available, is used only for the space of
control parameters. The two heat-moment inequalities do not assert
compactness or an upper bound on total mass.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def box (L : ℝ) : Set FM := {μ | L⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ L}

def unitProbability (Q : Kernel FM FM) (μ : FM) : ℝ :=
  ∫ η, unitEvent.indicator (fun _ => (1 : ℝ)) η ∂Q μ

def boxLower (Q : Kernel FM FM) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ box L, δ ≤ unitProbability Q μ

def badSite : Set FM := {η | readProfile η 0 = 0}

def occupied (d : ℝ) : Set FM := {η | 0 < (η : Measure ℝ) (Icc d (d+1))}

def goodPair (d : ℝ) : Set FM := (badSite ∪ occupied d)ᶜ

theorem goodPair_meas (d : ℝ) : MeasurableSet (goodPair d) := by
  have m : Measurable (fun η : FM => readProfile η 0) :=
    (ContinuousMap.measurable_eval 0).comp measurable_recover
  exact (MeasurableSet.union (measurableSet_eq_fun m measurable_const)
    (measurableSet_lt measurable_const
      ((Measure.measurable_coe measurableSet_Icc).comp measurable_subtypeVal))).compl

theorem goodPair_prob (P : Measure FM) [IsProbabilityMeasure P] (d : ℝ)
    (hs : P.real badSite ≤ 1/4) (ho : P.real (occupied d) ≤ 1/4) :
    1/2 ≤ P.real (goodPair d) := by
  have m : MeasurableSet (badSite ∪ occupied d) := by
    simpa [goodPair] using (goodPair_meas d).compl
  rw [goodPair, measureReal_compl m, probReal_univ]
  linarith [measureReal_union_le (μ := P) badSite (occupied d)]

/-- A compact set of shapes can parameterize a lower envelope for the
probability of reaching a test neighbourhood. It need not parameterize
the entire law or the detector. -/
theorem compact_access {S : Type*} [TopologicalSpace S] {C : Set S} {f : S → ℝ}
    (hc : IsCompact C) (hf : LowerSemicontinuousOn f C) (pos : ∀ s ∈ C, 0 < f s)
    {U : Set FM} {P : FM → Measure FM} {O : Set FM}
    (reach : ∀ μ ∈ U, ∃ s ∈ C, f s ≤ (P μ).real O) :
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ U, p ≤ (P μ).real O := by
  rcases U.eq_empty_or_nonempty with he | ⟨μ,hm⟩
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨s,hs,_⟩ := reach μ hm
  obtain ⟨a,ha,low⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨s,hs⟩ hc hf
  refine ⟨f a, pos a ha, ?_⟩
  intro ν hv
  obtain ⟨b,hb,hi⟩ := reach ν hv
  exact (low hb).trans hi

theorem bind_lower {P : Measure FM} [IsProbabilityMeasure P] {Q : Kernel FM FM}
    [IsMarkovKernel Q] {O E : Set FM} (mo : MeasurableSet O) (me : MeasurableSet E)
    (localBound : ∀ η ∈ O, 1/2 ≤ (Q η).real E) :
    P.real O / 2 ≤ (P.bind Q).real E := by
  have b : ENNReal.ofReal (1/2) * P O ≤ P.bind Q E := by
    rw [Measure.bind_apply me Q.measurable.aemeasurable, ← setLIntegral_const,
      ← lintegral_indicator mo]
    apply lintegral_mono
    intro η
    by_cases hη : η ∈ O
    · rw [indicator_of_mem hη]
      have e := ENNReal.ofReal_le_ofReal (localBound η hη)
      rw [ofReal_measureReal] at e
      exact e
    rw [indicator_of_notMem hη]
    exact zero_le
  have e := ENNReal.toReal_mono (measure_ne_top (P.bind Q) E) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at e
  exact le_trans (by rw [Measure.real]; linarith : P.real O / 2 ≤ 1/2 * (P O).toReal) e

/-- Transfer uniform access at the intermediate time through the last
transition. The comparison with the physical hit takes place only at
the fixed terminal time. -/
theorem uniform_pair_lower {Q : Kernel FM FM} [IsMarkovKernel Q] {L d : ℝ}
    {P : FM → Measure FM} {O : Set FM} (mo : MeasurableSet O)
    (prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ))
    (access : ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box L, p ≤ (P μ).real O)
    (hs : ∀ η ∈ O, (Q η).real badSite ≤ 1/4)
    (ho : ∀ η ∈ O, (Q η).real (occupied d) ≤ 1/4)
    (step : ∀ μ ∈ box L, ((P μ).bind Q).real (goodPair d) ≤ unitProbability Q μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ box L, δ ≤ unitProbability Q μ := by
  obtain ⟨p,hp,h⟩ := access
  refine ⟨p/2, half_pos hp, ?_⟩
  intro μ hm
  have := prob μ hm
  exact (div_le_div_of_nonneg_right (h μ hm) (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((bind_lower mo (goodPair_meas d) (fun η hη => goodPair_prob (Q η) d
      (hs η hη) (ho η hη))).trans (step μ hm))

end Unified.Local18
