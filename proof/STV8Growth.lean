import DS5SuccessUniform
import DF5Return
import Unified.Local16.MassBias
import Unified.DotTakeover.BrownianKillingLoss

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

/-! A return witness lives on its own usual space. The original witness
is existential. In particular no spectral or boundary assertion is needed. -/
open CriticalGeometry.DF5 (point PhysicalRate)

def ReturnExponent (α γ ρ : ℝ) : Prop :=
  ∃ (Ω : Type z) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (X : Paths.Process Ω) (u : Paths.Field Ω),
    ((α = 2 ∧ ∃ W : WhiteNoise P F, Gaussian.WeakSolution W γ point X u) ∨
     (∃ (a : Stable.Index) (D : Stable.MarkedPRM a P F), α = a.val ∧
       Stable.LocalWeakSolution D γ point X u)) ∧ PhysicalRate P X (scaling α γ) ρ

/-- The event on the deterministic physical solution space, in real time. -/
def physicalTube {Ω : Type*} (X Y : Paths.Process Ω) (J : ℕ) (H R : ℝ) : Set Ω :=
  {w | ∀ t ∈ Icc (0:ℝ) (1 - s J),
    R⁻¹ * (s J + t)^H ≤ massDifference X Y w t.toNNReal ∧
    massDifference X Y w t.toNNReal ≤ R}

/-- The original ordered-growth conclusion at given bounds and tolerance.
The common input drives both actual weak equations. Only [0,2] is ordered. -/
def PhysicalGrowth (α γ c C H ε : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ J : ℕ in atTop, ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 ≤ r ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      (D : ClockRoot.Driver P F α) (b : Fixed α) (x y : State)
      (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (d : ℝ) (π₀ : Measure ℝ),
      b.ξ ≤ ξ₀ → Icc (-r) r ⊆ b.A →
      SchemePath D b.scheme γ x X u → SchemePath D b.scheme γ y Y v →
      (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure) →
      admissibleStart c C (scaling α γ) J x y d π₀ →
      let Q := Bias.law P (ratio X Y d) 2
      IsProbabilityMeasure Q ∧ 1 - ε ≤ Q.real (physicalTube X Y J H R)

/-- Conditional interface for the preceding proposition, for the indicated
equation and return parameter. No claim is made here that it is proved. -/
def OrderedGrowth (α γ ρ : ℝ) : Prop :=
  RootAux.Admissible α γ → ReturnExponent.{z} α γ ρ → scaling α γ + ρ < 1 →
  ∀ c C H ε : ℝ, 0 < c → c < C → scaling α γ + 1/2 < H → 0 < ε →
    PhysicalGrowth.{v} α γ c C H ε

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [MeasurableSpace E] {L : Measure E} {f : Reader E} {N : Ω → E}
  {x y : State} {J : ℕ} {H R d α γ c C ρ : ℝ}

/-- Weighting and reading commute for the entire pair, even if the
likelihood vanishes. The identity uses a measurable all-times event. -/
theorem map_biased_event {Z : Ω → Pair} (hz : Measurable Z) (J : ℕ) (d H R : ℝ) :
    (massBias (P.map Z) (diff 2) d).real (event J H R) =
      (Bias.law P (fun t w => diff t (Z w) / d) 2).real (Z ⁻¹' event J H R) := by
  have he := event_meas J H R
  rw [measureReal_def,measureReal_def,massBias,Bias.law,withDensity_apply _ he,
    withDensity_apply _ (hz he),setLIntegral_map he ((diff_meas 2).div_const d).ennreal_ofReal hz]

omit m [MeasurableSpace E] in
theorem read_tube (N : Ω → E) (f : Reader E) (x y : State) (J : ℕ) (H R : ℝ) :
    (readPair f x y ∘ N) ⁻¹' event J H R =
      physicalTube (track (onInput f x N)) (track (onInput f y N)) J H R := by
  have hj : s J ≤ 1 := (s_anti (Nat.zero_le J)).trans_eq (by norm_num [s])
  have hl : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (sub_nonneg.mpr hj)
  ext w
  constructor
  · intro hw t ht
    have he := Real.coe_toNNReal t ht.1
    have hb := hw t.toNNReal (NNReal.coe_le_coe.mp (he.trans_le (ht.2.trans_eq hl.symm)))
    unfold floorAt at hb
    rw [he] at hb
    exact hb
  · intro hw t ht
    have hh := hw (t:ℝ) ⟨t.coe_nonneg,(NNReal.coe_le_coe.mpr ht).trans_eq hl⟩
    rw [Real.toNNReal_coe] at hh
    exact hh

theorem reader_bias (hn : MeasurePreserving N P L) (hf : Measurable f)
    (he : 1 - (1:ℝ)/4 ≤
      (Bias.law P (ratio (track (onInput f x N)) (track (onInput f y N)) d) 2).real
        (physicalTube (track (onInput f x N)) (track (onInput f y N)) J H R)) :
    BiasedTube L f x y d J H R := by
  rw [BiasedTube,← hn.map_eq,Measure.map_map (pair_meas hf _ _) hn.measurable,
    map_biased_event ((pair_meas hf _ _).comp hn.measurable),read_tube,
    show (3:ℝ)/4 = 1-1/4 by norm_num]
  exact he

theorem start_order {π₀ : Measure ℝ}
    (hs : admissibleStart c C (scaling α γ) J x y d π₀) :
    y.toMeasure ≤ x.toMeasure := by
  rw [hs.2.2.1]
  intro S
  rw [add_apply]
  exact le_add_right le_rfl

theorem exponent_pos (ha : RootAux.Admissible α γ) : 0 < scaling α γ := by
  have h : 0 < α - α * γ := by
    nlinarith [mul_pos (zero_lt_one.trans ha.lower) (sub_pos.mpr ha.sub)]
  exact div_pos (by linarith [ha.upper] : 0 < 3-α) (mul_pos (by norm_num) h)

theorem dyadic_threshold {T : ℕ → Prop} (h : ∀ᶠ J : ℕ in atTop, T J) :
    ∃ η : ℝ, 0 < η ∧ ∀ J : ℕ, s J ≤ η → T J := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  refine ⟨s (j+1),s_pos _,?_⟩
  intro J hJ
  apply hj
  by_contra! hh
  have hs := s_anti hh.le
  have hlt : s (j+1) < s j := by
    rw [s, pow_succ]
    exact mul_lt_of_lt_one_right (s_pos j) (by norm_num)
  exact hlt.not_ge (hs.trans hJ)

end DS5.Success.V8
