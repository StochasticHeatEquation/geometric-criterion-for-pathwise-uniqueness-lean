import UnitWeights
import Unified.Theory14.WeakBoundaryHitScaling

/-!
The kernel and its exponent are fixed throughout.  The only estimate used
from spectral is the slice l = 1/4, m = 8 on all finite input measures.
The deterministic constant below is chosen before the solution, terminal
time, centre and remaining scale.  No version simultaneous in time is used.
-/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace Unified.Theory05

universe v
open Local17.Physical (Law powerIndex)
open Theory14 (BoundarySolution boundary_zoom_read)
local notation "FM" => FiniteMeasure ℝ

variable {K : Law} {α γ k ρ D a b A C : ℝ} {μ : FM}

/-- A projection of the wider spectral estimate, on the very same K, k and ρ. -/
def QuarterWeights (K : Law) (k ρ : ℝ) : Prop :=
  ∀ D : ℝ, 128 ≤ D → ∃ A : ℝ, 0 ≤ A ∧ unitWeight K k ρ D (1/4) A

theorem quarter_of_wider
    (wider : ∀ D : ℝ, 128 ≤ D → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K k ρ D p c) :
    QuarterWeights K k ρ := by
  intro D hD
  obtain ⟨B,hB⟩ := wider D hD (1/4) (by norm_num) (by norm_num)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro s hs h1 ν
  exact (hB s hs h1 ν).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 0 B) (by positivity))
    (add_nonneg (wideNonneg ν 128) (wideNonneg ν D)))

theorem quarter_of_full
    (w : ∀ D : ℝ, 128 ≤ D → ∃ A : ℝ, 0 ≤ A ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
        (∫ η, wide D η ∂Local17.Physical.full K k s ν) ≤
          A * s^ρ * (wide 128 ν + wide D ν)) :
    QuarterWeights K k ρ := by
  intro D hD
  obtain ⟨A,hA,q⟩ := w D hD
  refine ⟨A,hA,?_⟩
  intro s hs h1 ν
  have m : Measurable (wide D) := weightMeas (by linarith : 0 < D) (1/4)
  have e : (∫ η, wide D η ∂Local17.Physical.full K k s ν) =
      unitQ K k s (wide D) ν :=
    Local17.Physical.full_read (K := K) (k := k) m s ν
  exact e.ge.trans (q s ⟨hs,h1⟩ ν)

/-- The constant contains no dependence on the space, path, noise or time. -/
def zoomCost (μ : FM) (k ρ D a A : ℝ) : ℝ :=
  A * (startBound μ k a 128 (1/4) + startBound μ k a D (1/4)) / a^ρ + 1

theorem zoomCost_pos (μ : FM) (k ρ D : ℝ) (ha : 0 < a) (hA : 0 ≤ A) :
    0 < zoomCost μ k ρ D a A := by
  have n (d : ℝ) : 0 ≤ startBound μ k a d (1/4) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
      measureReal_nonneg) (heatKernel_nonneg _ _)) _
  exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hA (add_nonneg (n _) (n _)))
    (Real.rpow_nonneg ha.le _)) one_pos

theorem zoom_start_le (μ : FM) (x : ℝ) {T : ℝ} (hk : 1/2 ≤ k)
    (ha : 0 < a) (ht : a ≤ T) (hd : 0 < D) :
    wide D (focus T k x μ) ≤ startBound μ k a D (1/4) := by
  have b : wide D (focus T k x μ) ≤ startBound μ k T D (1/4) :=
    startPowerBound μ k x (ha.trans_le ht) hd (by norm_num)
  have t : T ^ (-k - 1/2) ≤ a ^ (-k - 1/2) :=
    Real.rpow_le_rpow_of_nonpos ha ht (by linarith)
  exact b.trans (Real.rpow_le_rpow (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (ha.le.trans ht) _) measureReal_nonneg)
    (heatKernel_nonneg _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t measureReal_nonneg)
      (heatKernel_nonneg _ _)) (by norm_num))

/-- This is the original disjunction of Gaussian and compensated-PRM weak
solutions with equality to the corresponding state kernel in universe v. -/
def ZoomWindow (K : Law) (α γ : ℝ) (μ : FM) (ρ D a b C : ℝ) : Prop :=
  ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (X : Paths.Process Ω) (u : Paths.Field Ω),
    BoundarySolution P F K α γ μ X u →
      weightInput P X (powerIndex α γ) ρ D a b C

theorem weak_zoom_weight_bound (hμ : μ ≠ 0) (ha : 0 < a)
    (hd : 128 ≤ D) (hr : 0 < ρ) (hA : 0 ≤ A)
    (w : unitWeight K (powerIndex α γ) ρ D (1/4) A) (b : ℝ) :
    ZoomWindow.{v} K α γ μ ρ D a b (zoomCost μ (powerIndex α γ) ρ D a A) := by
  intro Ω m P pr F rc cp X u sol T hT h hh le x
  let k := powerIndex α γ
  have hk : 1/2 ≤ k := by
    unfold k
    rcases sol with ⟨W,s,rfl,rfl⟩ | ⟨δ,N,s,rfl,rfl⟩
    · exact Local17.Physical.power_half (Local17.Physical.white_actual_law.{v} s.admissible)
    · exact Local17.Physical.power_half
        (Local17.Physical.jump_actual_law.{v} (a := δ) s.admissible)
  have ht := ha.trans_le hT.1
  obtain ⟨hx,z,_⟩ := sol.data hμ ht
  have dp : 0 < D := by linarith
  have mD : Measurable (wide D) := weightMeas dp (1/4)
  have i : Integrable (atZoom (wide D) X k h T x) P :=
    weightObservation hx.1.adapted hx.1.initial hx.2.2.2 dp
      (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by norm_num [mem_Icc]) hh k T x
  refine ⟨i,?_⟩
  rw [boundary_zoom_read hx z mD hh le x]
  let ν := focus T k x μ
  have est : unitQ K k (h/T) (wide D) ν ≤ A * (h/T)^ρ * (wide 128 ν + wide D ν) :=
    w _ (div_pos hh ht) ((div_le_one ht).mpr le) ν
  have rat := Real.rpow_le_rpow (div_pos hh ht).le
    (div_le_div_of_nonneg_left hh.le ha hT.1) hr.le
  have init := add_le_add (zoom_start_le μ x hk ha hT.1 (show (0:ℝ) < 128 by norm_num))
    (zoom_start_le μ x hk ha hT.1 dp)
  refine est.trans ((mul_le_mul (mul_le_mul_of_nonneg_left rat hA) init
    (add_nonneg (wideNonneg ν 128) (wideNonneg ν D)) (by positivity)).trans ?_)
  rw [Real.div_rpow hh.le ha.le]
  rw [zoomCost,add_mul _ (1:ℝ),one_mul]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Real.rpow_nonneg hh.le ρ))
  dsimp only [k]
  ring

theorem weak_zoom_weight (hμ : μ ≠ 0) (hr : 0 < ρ) (_hu : ρ < 1/2)
    (w : QuarterWeights K (powerIndex α γ) ρ) :
    ∀ a b D : ℝ, 0 < a → a < b → 128 ≤ D →
      ∃ C : ℝ, 0 < C ∧ ZoomWindow.{v} K α γ μ ρ D a b C := by
  intro a b D ha _ hD
  obtain ⟨A,hA,q⟩ := w D hD
  exact ⟨_,zoomCost_pos μ _ _ _ ha hA,weak_zoom_weight_bound hμ ha hD hr hA q b⟩

theorem ZoomWindow.enlarge {B : ℝ} (hw : ZoomWindow.{v} K α γ μ ρ D a b B)
    (le : B ≤ C) : ZoomWindow.{v} K α γ μ ρ D a b C := by
  intro Ω m P pr F rc cp X u sol T hT h hh ht x
  obtain ⟨i,q⟩ := hw Ω P F X u sol T hT h hh ht x
  exact ⟨i,q.trans (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg hh.le _))⟩

theorem weak_zoom_weight_windows (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights K (powerIndex α γ) ρ) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ZoomWindow.{v} K α γ μ ρ 128 a (b+2) C ∧
      ZoomWindow.{v} K α γ μ ρ (256*402) (a/2) (b+2) C := by
  obtain ⟨B,hB,x⟩ := weak_zoom_weight.{v} hμ hr hu w a (b+2) 128 ha (by linarith) le_rfl
  obtain ⟨D,_,y⟩ := weak_zoom_weight.{v} hμ hr hu w (a/2) (b+2) (256*402)
    (half_pos ha) (by linarith) (by norm_num)
  exact ⟨max B D,hB.trans_le (le_max_left _ _),x.enlarge (le_max_left _ _),
    y.enlarge (le_max_right _ _)⟩

section Solutions
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem weak_zoom_weight_family (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights K (powerIndex α γ) ρ)
    (sol : BoundarySolution P F K α γ μ X u) :
    weightFamily P X (powerIndex α γ) ρ := by
  intro a b D ha hab hd
  obtain ⟨C,hC,g⟩ := weak_zoom_weight.{v} hμ hr hu w a b D ha hab hd
  exact ⟨C,hC,g Ω P F X u sol⟩

theorem weak_zoom_weight_white {W : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ X u)
    (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights (Shift.whiteKernel.{v} s.admissible) (powerIndex 2 γ) ρ) :
    weightFamily P X (powerIndex 2 γ) ρ :=
  weak_zoom_weight_family hμ hr hu w (F := F) (u := u) (.inl ⟨W,s,rfl,rfl⟩)

theorem weak_zoom_weight_jump {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution N γ μ X u)
    (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights (Shift.jumpKernel.{v} (b := δ) s.admissible) (powerIndex δ.val γ) ρ) :
    weightFamily P X (powerIndex δ.val γ) ρ :=
  weak_zoom_weight_family hμ hr hu w (F := F) (u := u) (.inr ⟨δ,N,s,rfl,rfl⟩)
end Solutions

theorem uniform_zoom_weight_white (hg : 1/2 ≤ γ ∧ γ < 1)
    (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) ρ)
    (ha : 0 < a) (hab : a < b) (hd : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
        (W : WhiteNoise P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
        Gaussian.WeakSolution W γ μ X u → weightInput P X (powerIndex 2 γ) ρ D a b C := by
  obtain ⟨C,hC,g⟩ := weak_zoom_weight.{v} hμ hr hu w a b D ha hab hd
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F rc cp W X u s
  exact g Ω P F X u (.inl ⟨W,s,rfl,rfl⟩)

theorem uniform_zoom_weight_jump (δ : Stable.Index) (hg : 1/δ.val ≤ γ ∧ γ < 1)
    (hμ : μ ≠ 0) (hr : 0 < ρ) (hu : ρ < 1/2)
    (w : QuarterWeights (Shift.jumpKernel.{v} (b := δ) hg) (powerIndex δ.val γ) ρ)
    (ha : 0 < a) (hab : a < b) (hd : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
        (N : Stable.MarkedPRM δ P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
        Stable.LocalWeakSolution N γ μ X u → weightInput P X (powerIndex δ.val γ) ρ D a b C := by
  obtain ⟨C,hC,g⟩ := weak_zoom_weight.{v} hμ hr hu w a b D ha hab hd
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F rc cp N X u s
  exact g Ω P F X u (.inr ⟨δ,N,s,rfl,rfl⟩)

end Unified.Theory05
