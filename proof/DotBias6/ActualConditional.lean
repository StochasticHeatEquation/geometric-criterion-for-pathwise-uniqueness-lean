import DotBias6.WhiteExists
open Theory05.Walsh Theory05.Levy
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

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}


open scoped RealInnerProductSpace
variable {r V : ℝ≥0} {G : Set Ω} {Q : Measure Ω} {R : Theory05.Walsh.Field Ω}
  {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable κ]
  {K : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
  {a B : ℝ} {τ b : Ω → ℝ≥0}

open TopologicalSpace

theorem peak_event (had : Adapted F N) (hc : ∀ ω, IsCadlag (fun t => N t ω))
    (r V : ℝ≥0) (l : ℝ) :
    MeasurableSet {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖} := by
  let q := fun n => min (denseSeq ℝ≥0 n) V
  have he : {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖} =
      ⋃ n : ℕ, {ω | r ≤ q n ∧ l < ‖N (q n) ω‖} := by
    ext ω
    constructor
    · rintro ⟨t,⟨hrt,ht⟩,hgt⟩
      have hx : ∀ᶠ u in 𝓝[>] t, l < ‖N u ω‖ :=
        (((hc ω).isRightContinuous t).norm).eventually (lt_mem_nhds hgt)
      obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
      obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
      refine mem_iUnion.mpr ⟨n,hrt.trans (le_min hn.le ht),?_⟩
      rcases ht.eq_or_lt with e|e
      · rw [show q n = t from (min_eq_right (e ▸ hn.le : V ≤ denseSeq ℝ≥0 n)).trans e.symm]
        exact hgt
      · exact hs' ⟨lt_min hn e,(min_le_left _ _).trans_lt hn'⟩
    · intro h
      obtain ⟨n,hn,hl⟩ := mem_iUnion.mp h
      exact ⟨q n,⟨hn,min_le_right ..⟩,hl⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (((had (q n)).mono (F.le _) le_rfl).norm))

theorem event_to_cond [IsProbabilityMeasure Q] {L : ℝ} (hL : 0 ≤ L)
    {S : Set Ω} (hm : MeasurableSet S)
    (ht : ∀ G : Set Ω, MeasurableSet[F r] G → Q (G ∩ S) ≤ ENNReal.ofReal L * Q G) :
    ∀ᵐ ω ∂Q, Q[S.indicator (1 : Ω → ℝ) | F r] ω ≤ L := by
  let f := Q[S.indicator (1 : Ω → ℝ) | F r]
  let G := {ω | L < f ω}
  have hG : MeasurableSet[F r] G :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hi : Integrable (S.indicator (1 : Ω → ℝ)) Q := (integrable_const (1:ℝ)).indicator hm
  have hf : Integrable f Q := integrable_condExp
  have hg : Integrable (fun ω => f ω - L) (Q.restrict G) :=
    hf.integrableOn.sub (integrable_const L)
  have hle : (∫ ω in G, f ω - L ∂Q) ≤ 0 := by
    rw [integral_sub hf.integrableOn (integrable_const L),sub_nonpos]
    unfold f
    rw [setIntegral_condExp (F.le r) hi hG,integral_indicator_one hm,setIntegral_const,
      smul_eq_mul,measureReal_def,Measure.restrict_apply hm,inter_comm,mul_comm]
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q G)) (ht G hG)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hL] at h
  have hp : 0 ≤ᵐ[Q.restrict G] (fun ω => f ω - L) :=
    (ae_restrict_mem (F.le _ _ hG)).mono fun _ hx => sub_nonneg.mpr (le_of_lt hx)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hg).mp
    (le_antisymm hle (integral_nonneg_of_ae hp))
  change ∀ᵐ ω ∂Q.restrict G, f ω - L = 0 at hz
  rw [ae_restrict_iff' (F.le _ _ hG)] at hz
  filter_upwards [hz] with ω hω
  exact le_of_not_gt (fun h => (sub_pos.mpr h).ne' (hω h))

theorem ConditionalPeak.ae_bound [IsProbabilityMeasure Q] {α : ℝ}
    (h : ConditionalPeak Q F α B a r V N) (had : Adapted F N)
    (hc : ∀ ω, IsCadlag (fun t => N t ω))
    (hB' : 0 ≤ B) (ha : 0 ≤ a) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ ω ∂Q, Q[({w | ∃ t ∈ Icc r V, l < ‖N t w‖} : Set Ω).indicator
      (1 : Ω → ℝ) | F r] ω ≤ tailFactor α * budget α l B a := by
  apply event_to_cond (mul_nonneg (tailFactor_nonneg α) ?_) (peak_event had hc r V l) (h l hl)
  unfold budget
  positivity

#print axioms peak_event
#print axioms event_to_cond
#print axioms ConditionalPeak.ae_bound
end DotBias6
