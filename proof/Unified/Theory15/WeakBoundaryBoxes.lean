import Unified.Theory15.Boxes
import Unified.Theory15.Absorption
import UnitWeights
import Unified.Local17.KernelScale
import Unified.Local17.ZoomStart
import Unified.Local17.ZoomJumpStart

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15

universe v
local notation "FM" => FiniteMeasure ℝ

/-- The boundary is read from the terminal measure, with no choice of density. -/
def recoveredBoundary {Ω : Type*} (X : Paths.Process Ω) (T : ℝ) (w : Ω) : Set ℝ :=
  frontier {y | (Shift.recoveredProfile (X T.toNNReal w) y : ℝ) = 0}

/-- Unit scale inputs for the specified dyadic ratio and box. -/
structure BoundaryEstimates (K : ℝ≥0 → Kernel FM FM) (k ρ A C b M : ℝ) : Prop where
  exponent : 0 < ρ ∧ ρ < 1/2
  constants : 0 ≤ A ∧ 0 ≤ C
  ratio : 0 < b ∧ b < 1
  dyadic : ∃ d : ℕ, 1 ≤ d ∧ b = (1/2 : ℝ)^d
  box : 0 < M
  hit : ∀ ν, unitHit K ν ≤ C * wide 128 ν
  weight : unitWeight K k ρ 128 (1/4) A
  drift : ∀ ν, ¬ hitBox M ν →
    unitQ K k b (wide 128) ν ≤ (b * Real.sqrt b) * wide 128 ν

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {μ : FM} {X : Paths.Process Ω} {z : Paths.Field Ω}
  {K : ℝ≥0 → Kernel FM FM} {α γ ρ A C b M T l a c r : ℝ}

/-- The equation and the spectral estimates use the same driver and kernel. -/
def BoundaryPower (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (μ : FM) (X : Paths.Process Ω)
    (z : Paths.Field Ω) (K : ℝ≥0 → Kernel FM FM) (α γ : ℝ) : Prop :=
  (∃ (W : WhiteNoise P F) (h : Gaussian.WeakSolution W γ μ X z),
    α = 2 ∧ K = Shift.whiteKernel.{v} h.admissible) ∨
  (∃ (δ : Stable.Index) (N : Stable.MarkedPRM δ P F)
    (h : Stable.LocalWeakSolution N γ μ X z),
    α = δ.val ∧ K = Shift.jumpKernel.{v} (b := δ) h.admissible)

set_option maxHeartbeats 2200000 in
theorem weak_boundary_zoomBounds (sol : BoundaryPower P F μ X z K α γ) (ht : 0 < T)
    (est : BoundaryEstimates K (Local17.Physical.powerIndex α γ) ρ A C b M) (a c : ℝ) :
    (∃ B, ZoomBounds P (cuts F ht est.ratio.1 est.ratio.2) (recoveredBoundary X T)
      (markedBox X (Local17.Physical.powerIndex α γ) T b M) (driftWeight X (Local17.Physical.powerIndex α γ) T b)
      a c T b B C) ∧
    (μ = 0 → ∀ᵐ w ∂P, recoveredBoundary X T w = ∅) := by
  have data : Local17.Physical.actualLaw.{v} K α γ ∧ Paths.PathData P F α μ X z ∧
      backwardHeat P F X ∧ (∀ d, Shift.Transition P F X d (K d)) ∧
      (∀ t, P.map (X t) = K t μ) ∧
      ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)) := by
    rcases sol with ⟨W, h, rfl, rfl⟩ | ⟨δ, N, h, rfl, rfl⟩
    · have start := Local17.Zoom.start_of_weak h
      exact ⟨Local17.Physical.white_actual_law.{v} h.admissible,
        SHEClosed.Actual.Regularity.gaussian_paths h, gaussianBackwardHeat h,
        start.state_transition, Shift.white_from_state start,
        (h.paths.gaussian rfl).mono fun _ hw => hw.continuousWithinAt⟩
    · have start := Local17.Zoom.Jump.start_of_local h
      exact ⟨Local17.Physical.jump_actual_law.{v} (a := δ) h.admissible,
        SHEClosed.Actual.Regularity.stable_paths h, stableBackwardHeat h,
        start.state_transition, Shift.jump_from_state start,
        SHEClosed.Actual.stable_left h (Real.toNNReal_pos.mpr ht)⟩
  obtain ⟨actual, path, mean, tr, laws, left⟩ := data
  let k := Local17.Physical.powerIndex α γ
  have scale : zoomKernel K k := Local17.Physical.actual_scaling actual
  obtain ⟨f, _, hf⟩ := path.fixed T.toNNReal (Real.toNNReal_pos.mpr ht)
  have eq : ∀ᵐ w ∂P, (X T.toNNReal w : Measure ℝ) =
      Paths.densityMeasure (Shift.recoveredProfile (X T.toNNReal w)) :=
    hf.mono fun w hw => Shift.recover_spec ⟨f w, hw.1, hw.2⟩
  constructor
  · have law : hitLaw P F (unitHit K) X k ht (recoveredBoundary X T) :=
      hitFromState path.adapted ht left tr scale
        (fun w => (Shift.recoveredProfile (X T.toNNReal w)).continuous) eq
    have step := fromUnitWeight path.adapted path.initial mean tr scale
      (by norm_num : (0:ℝ) < 128) (by norm_num [mem_Icc] : (1/4:ℝ) ∈ Icc 0 1) est.weight T
    obtain ⟨B, hB, q⟩ := powerUniform ht (by norm_num : (0:ℝ) < 128) (by norm_num : (0:ℝ) ≤ 1/4)
      (powerFromStart path est.constants.1 step)
    have hb := est.ratio.1
    have sb := est.ratio.2
    have pos (j : ℕ) : 0 < T*b^j := by positivity
    have le (j : ℕ) : T*b^j ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le sb.le)
    have dr := driftFromUnit path.adapted path.initial mean tr scale ht hb sb est.drift
    refine ⟨B*T^ρ, by positivity, est.constants.2,
      fun x _ j => markedMeas path ht hb sb k M x j,
      fun x _ j => (q _ x (pos j) (le j)).1,
      fun _ _ _ => ae_of_all _ fun _ => wideNonneg _ _,
      fun x _ j => (q _ x (pos j) (le j)).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos j).le (le j) est.exponent.1.le) hB),
      fun x _ => dr x, ?_⟩
    intro x _ n
    simp only [radius_eq ht hb]
    have me : MeasurableSet (ballHit (recoveredBoundary X T) x (Real.sqrt (T*b^n))) :=
      (path.adapted.measurable (i := T.toNNReal)) (detectsMeas x (Real.sqrt (T*b^n)))
    exact ⟨me.nullMeasurableSet, (law.2 _ x (pos n) (le n)).mono
      fun _ hw => hw.trans_le (est.hit _)⟩
  intro hμ
  have law0 := laws T.toNNReal
  rw [hμ, (Local17.Physical.actual_states actual).2.2] at law0
  have hz : ∀ᵐ w ∂P, X T.toNNReal w = 0 := by
    apply ae_of_ae_map (p := fun ν => ν = 0)
      (path.adapted.measurable (i := T.toNNReal)).aemeasurable
    rw [law0, ae_dirac_eq' measurable_null_state]
    exact eventually_pure.mpr rfl
  filter_upwards [eq, hz] with w hw he
  have e : (Shift.recoveredProfile (X T.toNNReal w) : ℝ → ℝ≥0) = fun _ => 0 :=
    Paths.density_unique (Shift.recoveredProfile _).continuous continuous_const
      (by rw [← hw, he]; simp [Paths.densityMeasure])
  unfold recoveredBoundary
  simp [e]

/-- The centres are fixed before the outcome. Endpoints may coincide. -/
theorem weak_boundary_box_recurrence (sol : BoundaryPower P F μ X z K α γ)
    (ht : 0 < T) (est : BoundaryEstimates K (Local17.Physical.powerIndex α γ) ρ A C b M)
    (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧
      ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          Ioo (x - Real.sqrt (T*b^j)) (x + Real.sqrt (T*b^j)) ⊆ Ioo l r ∧
          w ∈ markedBox X (Local17.Physical.powerIndex α γ) T b M x j := by
  obtain ⟨⟨B, bounds⟩, zero⟩ := weak_boundary_zoomBounds sol ht est a c
  obtain ⟨D, count, sub, good⟩ := bounds.return_windows ac ht est.ratio.1 est.ratio.2
  refine ⟨D, count, sub, ?_⟩
  by_cases hμ : μ = 0
  · filter_upwards [zero hμ] with w hw
    simp [hw]
  have small := (radius_zero T est.ratio.1 est.ratio.2).eventually
    (gt_mem_nhds (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 small
  filter_upwards [good] with w hw
  rintro ⟨y, hy⟩
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (hw 1 zero_lt_one)
  apply frequently_atTop.mpr
  intro m₀
  obtain ⟨x, hx, j, hj, _, mark, _⟩ := hn (n₀ + 2*(N + m₀)) (by omega) y hy
  refine ⟨j, by omega, x, hx, ?_, mark⟩
  have hs : radius T b j < min (a-l) (r-c) := hN j (by omega)
  rw [radius_eq ht est.ratio.1] at hs
  obtain ⟨p, q⟩ := lt_min_iff.mp hs
  obtain ⟨xl, xr⟩ := sub hx
  rintro z ⟨zl, zr⟩
  exact ⟨by linarith, by linarith⟩

theorem white_weak_boundary_box_recurrence {W : WhiteNoise P F}
    (h : Gaussian.WeakSolution W γ μ X z) (ht : 0 < T)
    (est : BoundaryEstimates (Shift.whiteKernel.{v} h.admissible)
      (Local17.Physical.powerIndex 2 γ) ρ A C b M)
    (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧
      ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          Ioo (x - Real.sqrt (T*b^j)) (x + Real.sqrt (T*b^j)) ⊆ Ioo l r ∧
          w ∈ markedBox X (Local17.Physical.powerIndex 2 γ) T b M x j :=
  weak_boundary_box_recurrence (F := F) (μ := μ) (z := z) (α := 2) (γ := γ)
    (Or.inl ⟨W, h, rfl, rfl⟩) ht est hl ac hr

theorem jump_weak_boundary_box_recurrence {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (h : Stable.LocalWeakSolution N γ μ X z) (ht : 0 < T)
    (est : BoundaryEstimates (Shift.jumpKernel.{v} (b := δ) h.admissible)
      (Local17.Physical.powerIndex δ.val γ) ρ A C b M)
    (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧
      ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          Ioo (x - Real.sqrt (T*b^j)) (x + Real.sqrt (T*b^j)) ⊆ Ioo l r ∧
          w ∈ markedBox X (Local17.Physical.powerIndex δ.val γ) T b M x j :=
  weak_boundary_box_recurrence (F := F) (μ := μ) (z := z) (α := δ.val) (γ := γ)
    (Or.inr ⟨δ, N, h, rfl, rfl⟩) ht est hl ac hr

end Unified.Theory15
