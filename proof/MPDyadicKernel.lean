import BoundaryLimit
import Unified.Theory15.WeakBoundaryBoxes
import MeasureInputs
import Unified.DotTakeover.BoxSpectralBridge

/-! Dyadic boundary measures, with the original index zero.
The only spectral input below is a slice of the witness used by BoxSpectralBridge.
The conditional transition and scaling are proved on the actual solution. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology CompactlySupported
noncomputable section
namespace Unified.DotTakeover.MPDyadic
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ} {α γ k ρ T h : ℝ}

/-- The exact eigenfunction clauses used from the spectral proposition.
The state space for the weighted supremum excludes zero only in that supremum. -/
structure EigenData (K : ℝ≥0 → Kernel FM FM) (k ρ : ℝ) (Φ : FM → ℝ) : Prop where
  exponent : 0 < ρ ∧ ρ < 1/2
  meas : Measurable Φ
  zero : Φ 0 = 0
  nn : ∀ ν, 0 ≤ Φ ν
  unit : Local17.HasWeightedNorm Local17.Physical.V (fun x => Φ x.val) 1
  eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
    Local17.readQ K Local17.Physical.focus k b Φ ν = b^ρ * Φ ν

theorem EigenData.dom (e : EigenData K k ρ Φ) :
    ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν :=
  BoxTail.norm_bound_from_spectral e.zero e.nn e.unit

theorem EigenData.half (e : EigenData K k ρ Φ) (ν : FM) :
    unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν :=
  e.eigen (1/2) (by constructor <;> norm_num) ν

/-- The physical state used by `atZoom`, evaluated on a Borel set. -/
theorem zoom_borel (ν : FM) (hh : 0 < h) (k x : ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
    (zoomState ν h k x : Measure ℝ) A =
      ENNReal.ofReal (h^(-k-1/2)) * (ν : Measure ℝ) ((fun y => x + Real.sqrt h * y) '' A) := by
  change zoomLaw (ν : Measure ℝ) h k x A = _
  have p := (Real.sqrt_pos.mpr hh).ne'
  have eq : (fun z => (z-x)/Real.sqrt h) ⁻¹' A = (fun y => x + Real.sqrt h * y) '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨(z-x)/Real.sqrt h, hz, by field_simp; ring⟩
    · rintro ⟨y,hy,rfl⟩
      change (x + Real.sqrt h * y - x)/Real.sqrt h ∈ A
      rwa [show (x + Real.sqrt h * y - x)/Real.sqrt h = y by field_simp; ring]
  rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) ha,eq]

def lag (T : ℝ) (n : ℕ) : ℝ := T * (1/2:ℝ)^n

theorem lag_zero (T : ℝ) : lag T 0 = T := by simp [lag]

theorem lag_succ (T : ℝ) (n : ℕ) : lag T (n+1) = lag T n / 2 := by
  unfold lag
  rw [pow_succ]
  ring

theorem lag_range (ht : 0 < T) (n : ℕ) : 0 < lag T n ∧ lag T n ≤ T := by
  unfold lag
  exact ⟨by positivity, mul_le_of_le_one_right ht.le
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem lag_anti (ht : 0 < T) : Antitone (lag T) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [lag_succ]
  exact half_le_self (lag_range ht n).1.le

def past (F : Filtration ℝ≥0 m) (ht : 0 < T) : Filtration ℕ m :=
  ⟨fun n => F (T-lag T n).toNNReal,fun _ _ h => F.mono
    (Real.toNNReal_mono (sub_le_sub_left (lag_anti ht h) _)),fun _ => F.le _⟩

def D (Φ : FM → ℝ) (X : Paths.Process Ω) (k ρ T : ℝ) (n : ℕ) (w : Ω) (x : ℝ) : ℝ :=
  (lag T n)^(-ρ) * atZoom Φ X k (lag T n) T x w

theorem D_meas (path : Paths.PathData P F α μ X u) (mf : Measurable Φ)
    (ht : 0 < T) (k ρ : ℝ) (n : ℕ) :
    Measurable[(past F ht n).prod (inferInstance : MeasurableSpace ℝ)]
      fun p : Ω × ℝ => D Φ X k ρ T n p.1 p.2 := by
  let Y := X (T-lag T n).toNNReal
  have a : Measurable[past F ht n] Y := path.adapted _
  exact @measurableZoomPair Ω (past F ht n) Φ Y a mf k (lag T n) ρ

omit m in
theorem D_nonneg (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (X : Paths.Process Ω) (k ρ : ℝ) (n : ℕ) (w : Ω) (x : ℝ) :
    0 ≤ D Φ X k ρ T n w x :=
  mul_nonneg (Real.rpow_nonneg (lag_range ht n).1.le _) (dom _).1

omit m in
theorem D_finite (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (X : Paths.Process Ω) (k ρ : ℝ) (w : Ω) (n : ℕ) :
    IsLocallyFiniteMeasure (fieldMeasure (D Φ X k ρ T) n w) := by
  let h := lag T n
  have hh : 0 < h := (lag_range ht n).1
  let ν := X (T-h).toNNReal w
  let C := h^(-ρ) * (1 + (h ^ (-k-1/2) * (ν : Measure ℝ).real univ) * heatKernel 128 0)
  have b (x) : D Φ X k ρ T n w x ≤ C :=
    mul_le_mul_of_nonneg_left ((dom _).2.trans (zoomWideMass ν hh k x))
      (Real.rpow_nonneg hh.le _)
  refine ⟨fun x => ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩⟩
  rw [fieldMeasure,withDensity_apply _ measurableSet_Icc]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal C)
    (fun y => ENNReal.ofReal_le_ofReal (b y))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top

end Unified.DotTakeover.MPDyadic
