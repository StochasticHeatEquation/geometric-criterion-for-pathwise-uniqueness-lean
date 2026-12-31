import Unified.L15Boundary.BuildGrid

/-! It suffices to construct one signed cell at a time, on the *same*
probability space, solution, driver and grid weights. The integral fields
are tested once at each sign. Their definitions ignore the cutoff event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16
open SHEUnified.BoundaryFive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

variable {α γ β c C L b h H q d A B K σ m₁ M B₀ : ℝ} {N J : ℕ}
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {hh : 0 < h}
    {hq : 2 < q} {hk : 0 < K} {L₀ : ℝ≥0}

def Motion (Z : ClockRoot.Driver P F α) (e : labels h) (T : Ω → Ω)
    (cut : Set Ω) (B₀ : ℝ) : Prop :=
  match Z with
  | .white W => ∀ j, let U := DS5.Grid.box (e.val.1-h) e.val.2 h
        ∀ᵐ x ∂P.restrict cut, whiteCode W (T x) j =
          whiteCode W x j + volume.real ((whiteRect j).carrier ∩ U) / Real.sqrt (volume.real U)
  | .marked D => ∀ᵐ x ∂P.restrict cut, ∃ p p' : Point,
      p.2.2 ≤ B₀ * h ^ (3/(2*α)) ∧ p'.2.2 ≤ B₀ * h ^ (3/(2*α)) ∧
      D.N (T x) + Measure.dirac p = D.N x + Measure.dirac p'

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem motion_iff (Z : ClockRoot.Driver P F α)
    (T : labels h → Ω → Ω) (cut : labels h → Set Ω) :
    EditEffect Z T cut B₀ ↔ ∀ e, Motion Z e (T e) (cut e) B₀ := by
  cases Z <;> rfl

omit [F.IsRightContinuous] in
theorem null_test {a : ℝ} (p : Trial P F q H a K A h) :
    MeasurableSet (p.success 0 (-1)) := by
  have null : P (p.success 0 (-1)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [p.mn p.t ⟨le_rfl,p.time⟩] with z hz hmem
    have hu := (hmem.2 0 bot_le).2
    rw [zero_add] at hu
    exact (not_lt_of_ge (hz.trans hu)) (by norm_num)
  exact F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) null 0)

theorem reuse_integrals {a lo hi : ℝ} (Z : ClockRoot.Driver P F α)
    (p : Trial P F q H a K A h) (C : ℝ) (hq : 2 < q) (hk : 0 < K) (hh : 0 < h)
    (raw : UsesNoise (p.label C hq hk hh (null_test p)) Z)
    (me : MeasurableSet (p.success lo hi)) :
    UsesNoise (p.label C hq hk hh me) Z := by
  cases Z <;> exact raw

def Cell (Z : ClockRoot.Driver P F α)
    (wt : Weights P F X (power α γ) β L b c C h N hh)
    (J : ℕ) (q H K A σ m₁ M d B : ℝ) (hq : 2 < q) (hk : 0 < K)
    (L₀ : ℝ≥0) (B₀ : ℝ) (e : labels h) : Prop :=
  ∃ (p : Bool → Trial P F q H (power α γ+1/2) K A h) (T : Ω → Ω),
    (∀ s, ((p s).t : ℝ) = e.val.1 ∧ (p s).x = e.val.2 ∧
      (p s).w =ᵐ[P] wt.w e ∧ UsesNoise ((p s).label C hq hk hh (null_test _)) Z) ∧
    ExitRow.{u,w} (γ:=γ) (p true) (p false) X Z T J σ m₁ M d B ∧
    (∃ Ξ : Type w, (p false).KilledAt Ξ) ∧ TestDensity P (p true).cut T L₀ ∧
    (∀ᵐ z ∂P.restrict (p true).cut, (p true).w (T z) = (p true).w z) ∧
    Motion Z e T (p true).cut B₀

theorem rows_iff_cells (Z : ClockRoot.Driver P F α)
    (wt : Weights P F X (power α γ) β L b c C h N hh) :
    (∃ rows : Rows.{u,w} (γ:=γ) Z wt J q H K A σ m₁ M d B hq hk L₀,
      EditEffect Z rows.T (fun i => (rows.p true i).cut) B₀) ↔
    ∀ e, Cell.{u,w} (γ:=γ) Z wt J q H K A σ m₁ M d B hq hk L₀ B₀ e := by
  constructor
  · rintro ⟨rows,edit⟩ e
    refine ⟨fun s => rows.p s e,rows.T e,?_,rows.forward e,rows.backward e,
      rows.density e,rows.keep e,(motion_iff _ _ _).mp edit e⟩
    exact fun s => ⟨rows.time s e,rows.centre s e,rows.weights s e,rows.noise s e (null_test _)⟩
  · intro all
    unfold Cell at all
    choose p T ok using all
    let rows : Rows.{u,w} (γ:=γ) Z wt J q H K A σ m₁ M d B hq hk L₀ :=
      { p := fun s i => p i s
        T := T
        time := fun s i => ((ok i).1 s).1
        centre := fun s i => ((ok i).1 s).2.1
        weights := fun s i => ((ok i).1 s).2.2.1
        forward := fun i => (ok i).2.1
        backward := fun i => (ok i).2.2.1
        noise := fun s i _ _ me =>
          reuse_integrals Z (p i s) C hq hk hh ((ok i).1 s).2.2.2 me
        density := fun i => (ok i).2.2.2.1
        keep := fun i => (ok i).2.2.2.2.1 }
    exact ⟨rows,(motion_iff _ _ _).mpr fun i => (ok i).2.2.2.2.2⟩

end SHEUnified.PairFive.Separate
