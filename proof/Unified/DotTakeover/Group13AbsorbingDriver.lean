import Unified.DotTakeover.Group13BandClient
import Unified.TailGCoords
import Unified.TailLayer

/-! Original filtration, genuine Hilbert-valued stochastic integrals.
Both conditional expectations are nonnegative extended expectations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail SheTheorem Group13.Band
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section

namespace Group13.Absorbing

section Power
variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {M : ℝ≥0 → Ω → E} {q : ℝ}

/-- Literal supremum of the powers on the original process. -/
def supPower (M : ℝ≥0 → Ω → E) (T : ℝ≥0) (q : ℝ) (x : Ω) :=
  ⨆ s ≤ T, ‖M s x‖ₑ ^ q

theorem supPower_eq [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] (T : ℝ≥0) (hq : 1 ≤ q)
    (hz : ∀ᵐ x ∂P, ∀ s ≤ (0 : ℝ≥0), M s x = 0) :
    supPower M T q =ᵐ[P] fun x => maximum 0 T M x ^ q := by
  have hp := zero_lt_one.trans_le hq
  filter_upwards [maximum_eq hz T] with x hx
  rw [hx]
  simp only [supPower, peak, size, ENNReal.iSup_rpow_of_pos hp]

omit m in
theorem terminal_le (M : ℝ≥0 → Ω → E) (T : ℝ≥0) (x : Ω) :
    ‖M T x‖ₑ ≤ supPower M T 1 x := by
  exact le_iSup₂_of_le T le_rfl (by simp)

end Power

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {a : Index} {S : Set Point} {q : ℝ}
    {R : Restricted a S P F} {D : MarkedPRM a P F}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}

def poissonConstant (a : Index) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stableConst (finiteConstant a).toReal a.val q)

def gaussianConstant (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal (gaussConst q)

/-- Use the original process maximum including its value at time zero.
All null-set changes occur before applying the conditional expectation. -/
theorem sup_cond (T : ℝ≥0) (hq : 1 ≤ q)
    (hz : ∀ᵐ x ∂P, ∀ s ≤ (0 : ℝ≥0), M s x = 0)
    {Y : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hc : P⁻[fun x => maximum 0 T M x ^ q | F 0] ≤ᵐ[P]
      fun x => C * P⁻[Y | F 0] x) :
    P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => C * P⁻[Y | F 0] x := by
  have he := condLExp_congr_ae (mΩ := F 0) (supPower_eq T hq hz)
  filter_upwards [he,hc] with x hx hk
  exact hx.le.trans hk

section Versions
variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E}

/-- Layer cake on P restricted to each original F₀ event. The bound is
independent of the deterministic Borel set, including an empty set. -/
theorem restricted_moment_event (j : R.IsJump b H 0 T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞) {G : Set Ω} (hG : MeasurableSet[F 0] G)
    (hq : 1 ≤ q) (hqa : q < a.val) :
    (∫⁻ x in G, maximum 0 T M x ^ q ∂P) ≤ poissonConstant a q *
      ∫⁻ x in G, clock a.val 0 T H x ^ (q / a.val) ∂P := by
  unfold poissonConstant
  have hm : Measurable[m] (maximum 0 T M) := maximum_meas j.1 j.2.1 0 T
  apply stable_tail hq hqa hm (h.clock a.val 0 T)
  intro l hl
  rw [Measure.restrict_apply' (F.le 0 _ hG), inter_comm,
    ENNReal.ofReal_toReal (finiteConstant_lt_top a).ne]
  exact j.event_tail h hf hG hl

theorem restricted_moment (j : R.IsJump b H 0 T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞) (hq : 1 ≤ q) (hqa : q < a.val) :
    P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => poissonConstant a q *
      P⁻[fun w => clock a.val 0 T H w ^ (q / a.val) | F 0] x := by
  refine sup_cond (F := F) T hq (j.zero h hf) ?_
  exact Group13.fromEvents (m := m) (P := P) (a := F 0) (F.le 0)
    (fun _ hG => restricted_moment_event j h hf hG hq hqa)

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Direct version for a retained integral already supplied as a Jump
on an ambient MarkedPRM, with no need to reconstruct its version. -/
theorem ambient_moment (j : Jump b D H 0 T S M) (h : Pred F H) (hS : MeasurableSet S)
    (hq : 1 ≤ q) (hqa : q < a.val) :
    P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => poissonConstant a q *
      P⁻[fun w => clock a.val 0 T H w ^ (q / a.val) | F 0] x :=
  sup_cond (F := F) T hq j.zero (j.group13Moment h hS hq hqa)

/-- gaussCoord already multiplies the scalar localIntegral by sqrt 2. -/
theorem gaussian_moment {W : WhiteNoise P F} {h : Pred F H}
    {hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞}
    (j : Walsh W b h hf M) (hq : 1 ≤ q) :
    P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => gaussianConstant q *
      P⁻[fun w => clock 2 0 T H w ^ (q / 2) | F 0] x :=
  sup_cond (F := F) T hq j.zero (j.group13Moment hq)

theorem gaussian_coordinate {W : WhiteNoise P F} {h : Pred F H}
    {hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞} (j : Walsh W b h hf M) :
    ∀ᵐ x ∂P, ∀ i t, ⟪b i,M t x⟫ = Real.sqrt 2 *
      localIntegral W ((component_pred b h i).timeWindow 0 T)
        (gaussCoord_local b hf i) t x :=
  j.2.2

end Versions

variable [F.IsComplete P] [F.IsRightContinuous]

/-- absorbing-driver-clock-proof. A basis is chosen only from the Hilbert
space. The integral is chosen before q. S can involve time, space and mark.
Only the driver and the finite pathwise clock are inputs to each branch. -/
theorem absorbing_driver_clock (T : ℝ≥0) (h : Pred F H) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E), s.Countable ∧
      (∀ (W : WhiteNoise P F) (hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞),
        ∃ M, Walsh W b h hf M ∧
          ∀ q : ℝ, 1 ≤ q → q < 2 → gaussianConstant q < ∞ ∧
            P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => gaussianConstant q *
              P⁻[fun w => clock 2 0 T H w ^ (q / 2) | F 0] x) ∧
      (∀ (a : Index) (S : Set Point) (R : Restricted a S P F),
        (∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞) →
        ∃ M, R.IsJump b H 0 T M ∧
          ∀ q : ℝ, 1 ≤ q → q < a.val → poissonConstant a q < ∞ ∧
            P⁻[supPower M T q | F 0] ≤ᵐ[P] fun x => poissonConstant a q *
              P⁻[fun w => clock a.val 0 T H w ^ (q / a.val) | F 0] x) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  refine ⟨s,b,hs,?_,?_⟩
  · intro W hf
    obtain ⟨M,j⟩ := walsh_exists b W h hf
    exact ⟨M,j,fun _ hq _ => ⟨ENNReal.ofReal_lt_top, gaussian_moment j hq⟩⟩
  · intro a S R hf
    obtain ⟨M,j⟩ := R.jump_exists b h hf
    exact ⟨M,j,fun _ hq hqa =>
      ⟨ENNReal.ofReal_lt_top, restricted_moment j h hf hq hqa⟩⟩

end Group13.Absorbing

#check Group13.Absorbing.absorbing_driver_clock
#print axioms Group13.Absorbing.restricted_moment_event
#print axioms Group13.Absorbing.restricted_moment
#print axioms Group13.Absorbing.ambient_moment
#print axioms Group13.Absorbing.gaussian_moment
#print axioms Group13.Absorbing.gaussian_coordinate
#print axioms Group13.Absorbing.absorbing_driver_clock
