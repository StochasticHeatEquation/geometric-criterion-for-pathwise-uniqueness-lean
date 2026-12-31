import SHEUnified.R2.StablePair
import SHEUnified.R2.ImpulseExcess

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable
open Classical

/-- The complete zero-time batch, without any disjointness of the
stopping times. -/
def openingMass
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) : FiniteMeasure ℝ :=
  ξ ω + impulseAt I ω ((0 : ℝ≥0) : WithTop ℝ≥0)

theorem opening_mass_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}
    {ξ ν : Ω → FiniteMeasure ℝ} {T : ℝ≥0}
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (ho : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, (openingMass ξ I ω).toMeasure ≤ (openingMass ν J ω).toMeasure := by
  filter_upwards [hi,(ordered_impulses_iff T I J).mp ho] with ω he h
  simp only [openingMass,FiniteMeasure.toMeasure_add]
  exact add_le_add he (h _ (WithTop.coe_le_coe.mpr bot_le))

theorem opening_mass_read
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {n : ℕ} {T : ℝ≥0}
    (A : Option (ℝ × ℝ)) {ξ : Ω → FiniteMeasure ℝ} (I : Inserts F n)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain A)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ spatialDomain A)
    (φ : ℝ → ℝ) (hm : Measurable φ) (B : ℝ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    evaluate (openingMass ξ I) φ =ᵐ[P] givenStart (T := T) A ξ (.inserted .empty I) 0 φ := by
  have h (μ : FiniteMeasure ℝ) (ha : ∀ᵐ x ∂μ.toMeasure, x ∈ spatialDomain A) :
      (∫ x, φ x ∂μ.toMeasure) = massRead (stableTest A 0 φ) 0 μ := by
    unfold massRead
    apply integral_congr_ae
    filter_upwards [ha] with x hx'
    rw [stable_test_identity,indicator_of_mem hx']
  have hi (μ : FiniteMeasure ℝ) : Integrable φ μ.toMeasure :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hz : ((0 : ℝ≥0) : WithTop ℝ≥0).untopA = 0 :=
    WithTop.untopA_eq_untop (show ((0:ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  filter_upwards [hx,hsupp] with ω hξ hs
  let M (i : Fin n) := if ((0 : ℝ≥0) : WithTop ℝ≥0) = I.time i ω then I.mass i ω else 0
  have he : (∫ x, φ x ∂(∑ i, M i).toMeasure) = ∑ i, ∫ x, φ x ∂(M i).toMeasure := by
    rw [FiniteMeasure.toMeasure_sum]
    exact integral_finsetSum_measure fun i _ => hi (M i)
  change (∫ x, φ x ∂(ξ ω + ∑ i, M i).toMeasure) =
    massRead (stableTest A 0 φ) 0 (ξ ω) + impulseRead 0 I (impulseTest (stableTest A 0 φ)) ω
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (hi _) (hi _),he,h _ hξ]
  apply congrArg (massRead (stableTest A 0 φ) 0 (ξ ω) + ·)
  unfold impulseRead
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi' : I.time i ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)
  · have ei : ((0 : ℝ≥0) : WithTop ℝ≥0) = I.time i ω := le_antisymm bot_le hi'
    have hs' := hs i (hi'.trans (WithTop.coe_le_coe.mpr bot_le))
    dsimp only [M]
    rw [if_pos ei,if_pos hi',impulseTest,← ei,hz]
    exact h _ hs'
  have ei : ((0 : ℝ≥0) : WithTop ℝ≥0) ≠ I.time i ω := fun e => hi' e.ge
  dsimp only [M]
  rw [if_neg ei,if_neg hi']
  simp

theorem opening_density_read
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (A : Option (ℝ × ℝ)) {ξ : Ω → FiniteMeasure ℝ}
    (q : Ω × ℝ≥0 × ℝ → ℝ) (hq : Measurable q)
    (ha : ∀ᵐ p ∂box T univ, Measurable[F p.1] (fun ω => q (ω,p)))
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain A)
    (φ : ℝ → ℝ) :
    evaluate ξ φ =ᵐ[P] givenStart (T := T) A ξ (.density .empty q hq ha) 0 φ := by
  filter_upwards [hx] with ω hξ
  simp only [givenStart,givenValue,Pi.add_apply,sourceRead,zero_box,integral_zero_measure,
    add_zero,startRead,massRead,evaluate,Unified.Gaussian.pair]
  apply integral_congr_ae
  filter_upwards [hξ] with x hx'
  rw [stable_test_identity,indicator_of_mem hx']

/-- At the initial time the noise integral is zero. Countably many
separating tests give equality as measures on one event. -/
theorem opening_state_eq
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F)
    {T : ℝ≥0} {A : Option (ℝ × ℝ)} {ξ : Ω → FiniteMeasure ℝ}
    {R : StableSources F T} {c u : ℝ≥0 → Ω → ℝ → ℝ}
    {Y : ℝ≥0 → Ω → FiniteMeasure ℝ} (hy : StableEvolution D A T c u ξ R Y)
    {X : Ω → FiniteMeasure ℝ}
    (hx : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate X φ =ᵐ[P] givenStart A ξ R 0 φ) :
    Y 0 =ᵐ[P] X := by
  apply probe_agreement
  intro j
  let φ := Unified.Resolve.probe j
  obtain ⟨J,hj,he⟩ := (hy.2.2.2.2.1 0 bot_le).1 φ φ.continuous.measurable _ φ.norm_coe_le_norm
  have hz : markPart 0 univ (Ioi 0) (scalarRead (backward c (stableTest A 0 φ)) u) = 0 := by
    ext z
    simp [markPart]
  rw [hz] at hj
  filter_upwards [hj.unique (Stable.Compensated.zero D),he,
    hx φ φ.continuous.measurable _ φ.norm_coe_le_norm] with ω hw h1 h2
  exact h1.trans (by rw [h2,show J 0 ω = 0 from hw 0,add_zero])

end SHEUnified.R2
