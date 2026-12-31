import Unified.Laplace30.Terminal
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Tightness of a finite law on the original weak space. We use the
mass and a countable family of tails on the real line. No PolishSpace
instance on the space of measures is needed for the Borel order passage. -/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30

private theorem rare_member {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsFiniteMeasure P] (A : ℕ → Set E) (hm : ∀ i, MeasurableSet (A i))
    (ha : Antitone A) (he : ∀ x, ∃ i, x ∉ A i) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ i, P (A i) < ε := by
  have h := tendsto_measure_iInter_atTop (μ := P) (fun i => (hm i).nullMeasurableSet)
    ha ⟨0, measure_ne_top P _⟩
  have z : (⋂ i, A i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi⟩ := he x
    exact hi (mem_iInter.mp hx i)
  rw [z,measure_empty] at h
  exact (h.eventually (gt_mem_nhds hε)).exists

private def outside (n : ℕ) := (Icc (-(n:ℝ)) (n:ℝ))ᶜ

private theorem outside_anti : Antitone outside := by
  intro i j hij
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h)

private theorem rare_tail (P : Measure State) [IsFiniteMeasure P]
    {a : ℝ≥0} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, P {μ : State | a < μ (outside n)} < ε := by
  refine rare_member P (fun n => {μ : State | a < μ (outside n)}) ?_ ?_ ?_ hε
  · intro n
    have hm : Measurable (fun μ : State => μ.toMeasure (outside n)) :=
      (Measure.measurable_coe measurableSet_Icc.compl).comp measurable_subtypeVal
    exact measurableSet_lt measurable_const hm.ennreal_toNNReal
  · intro i j hij μ hj
    exact lt_of_lt_of_le hj (μ.apply_mono (outside_anti hij))
  · intro μ
    obtain ⟨n,hn⟩ := rare_member μ.toMeasure outside
      (fun _ => measurableSet_Icc.compl) outside_anti (fun x => by
        obtain ⟨n,hn⟩ := exists_nat_gt |x|
        exact ⟨n,not_not.mpr (abs_le.mp hn.le)⟩) (ENNReal.coe_pos.mpr ha)
    refine ⟨n, not_lt.mpr (ENNReal.coe_le_coe.mp ?_)⟩
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact hn.le

theorem state_tight (P : Measure State) [IsFiniteMeasure P]
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set State, IsCompact K ∧ P Kᶜ < ε := by
  letI := Theory15.stateBorel
  obtain ⟨δ,hpos,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  obtain ⟨u,_,hu,ht⟩ : ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧
      Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  have mm : Measurable (fun μ : State => μ.mass) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtypeVal).ennreal_toNNReal
  obtain ⟨C,hC⟩ := rare_member P (fun n : ℕ => {μ : State | (n:ℝ≥0) < μ.mass})
    (fun _ => measurableSet_lt measurable_const mm)
    (fun i j hij μ hμ => lt_of_le_of_lt (show (i:ℝ≥0) ≤ (j:ℝ≥0) from Nat.cast_le.mpr hij)
      (show (j:ℝ≥0) < μ.mass from hμ))
    (fun μ => by
      obtain ⟨n,hn⟩ := exists_nat_gt μ.mass
      exact ⟨n,not_lt.mpr hn.le⟩) (hpos 0)
  choose r hr using fun n => rare_tail P (hu n) (hpos (n+1))
  let T := fun n => Icc (-(r n:ℝ)) (r n:ℝ)
  let K := {μ : State | μ.mass ≤ C ∧ ∀ n, μ (T n)ᶜ ≤ u n}
  have ck : IsCompact K := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    C ht (fun _ => isCompact_Icc) (Or.inl inferInstance)
  let A : ℕ → Set State
    | 0 => {μ | (C:ℝ≥0) < μ.mass}
    | n+1 => {μ | u n < μ (T n)ᶜ}
  have bad : Kᶜ ⊆ ⋃ n, A n := by
    intro μ hμ
    by_cases hm : μ.mass ≤ C
    · have h : ¬ ∀ n, μ (T n)ᶜ ≤ u n := fun hall => hμ ⟨hm,hall⟩
      obtain ⟨n,hn⟩ := not_forall.mp h
      exact mem_iUnion.mpr ⟨n+1,lt_of_not_ge hn⟩
    · exact mem_iUnion.mpr ⟨0,lt_of_not_ge hm⟩
  have bound : ∀ n, P (A n) ≤ δ n := by
    rintro (_|n)
    · exact hC.le
    · exact (hr n).le
  exact ⟨K,ck,lt_of_le_of_lt ((measure_mono bad).trans
    ((measure_iUnion_le A).trans (ENNReal.tsum_le_tsum bound))) hsum⟩

theorem state_inner (P : Measure State) [IsFiniteMeasure P] :
    Measure.InnerRegularCompactLTTop P := by
  letI := Theory15.stateBorel
  letI := Theory15.weakRead_inducing.pseudoMetrizableSpace
  have hc : P.InnerRegularWRT IsCompact IsClosed :=
    innerRegularWRT_of_exists_compl_lt (fun _ _ hK hF => hK.inter_right hF) (state_tight P)
  constructor
  intro A hA r hr
  obtain ⟨F,hFA,hF,hp⟩ := hA.1.exists_lt_isClosed_of_ne_top hA.2 hr
  obtain ⟨K,hKF,hK,hq⟩ := hc hF r hp
  exact ⟨K,hKF.trans hFA,hK,hq⟩

end Unified.Laplace30
