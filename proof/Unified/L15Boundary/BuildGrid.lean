import Unified.L15Boundary.ExitRows

/-! Construct a Stage and the literal Rectangle from two physical rows
at each of the actual labels. Both signs are on the same driving noise.
The positive cut, not a whole-space density, carries the edits. -/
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

variable {α γ β c C L b h H q d A B p₀ K σ m₁ M ξ R B₀ : ℝ} {N J : ℕ}
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {μ : State} {hh : 0 < h}
    {hq : 2 < q} {hk : 0 < K} {L₀ : ℝ≥0}

def UsesNoise {k cap lo : ℝ} (p : FarPair.Label P F q H k K cap lo h)
    (Z : ClockRoot.Driver P F α) : Prop :=
  match Z with
  | .white W => FarPair.OnWalsh p W
  | .marked D => FarPair.OnStable p D

theorem one_noise {ι : Type*} {k cap lo : ℝ}
    {p : ι → FarPair.Label P F q H k K cap lo h}
    (Z : ClockRoot.Driver P F α) (ok : ∀ i, UsesNoise (p i) Z) : OneDriver p α := by
  cases Z with
  | white W => exact Or.inl ⟨rfl,W,ok⟩
  | @marked j D => exact Or.inr ⟨j,rfl,D,ok⟩

/-- A grid before estimating any conditional gate, expectation or success.
No bound on the sum over a ball occurs among the row assumptions. -/
structure Rows (Z : ClockRoot.Driver P F α)
    (wt : Weights P F X (power α γ) β L b c C h N hh)
    (J : ℕ) (q H K A σ m₁ M d B : ℝ) (hq : 2 < q) (hk : 0 < K) (L₀ : ℝ≥0) where
  p : Bool → labels h → Trial P F q H (power α γ+1/2) K A h
  T : labels h → Ω → Ω
  time : ∀ s i, ((p s i).t : ℝ) = i.val.1
  centre : ∀ s i, (p s i).x = i.val.2
  weights : ∀ s i, (p s i).w =ᵐ[P] wt.w i
  forward : ∀ i, ExitRow.{u,w} (γ:=γ) (p true i) (p false i) X Z (T i) J σ m₁ M d B
  backward : ∀ i, ∃ Ξ : Type w, (p false i).KilledAt Ξ
  noise : ∀ s i {lo hi : ℝ} (me : MeasurableSet ((p s i).success lo hi)),
    UsesNoise ((p s i).label C hq hk hh me) Z
  density : ∀ i, TestDensity P (p true i).cut (T i) L₀
  keep : ∀ i, ∀ᵐ z ∂P.restrict (p true i).cut, (p true i).w (T i z) = (p true i).w z

section Data
variable {Z : ClockRoot.Driver P F α} {wt : Weights P F X (power α γ) β L b c C h N hh}
    (rows : Rows.{u,w} (γ:=γ) Z wt J q H K A σ m₁ M d B hq hk L₀)

def Rows.stage (ad : RootAux.Admissible α γ) : Stage.{u,w} q H (power α γ+1/2) β K A C hq hk where
  Ω := Ω
  m := m
  P := P
  F := F
  α := α
  hα := ad.lower
  uα := ad.upper
  h := h
  hh := hh
  d := rows.p
  time := rows.time
  centre := rows.centre
  tests := by
    intro s i
    cases s with
    | false => exact rows.backward i
    | true => exact (rows.forward i).killed
  common := fun s _ _ me => one_noise Z (fun i => rows.noise s i (me i))
  pack := by
    let _ : Fintype (labels h) := (finite_labels hh).fintype
    intro s i R low high
    filter_upwards [ae_all_iff.mpr (rows.weights s)] with z hz
    simpa only [hz] using wt.pack z i R low high

theorem Rows.rectangle (ad : RootAux.Admissible α γ) :
    Rectangle (rows.stage ad) rows.T L₀ c := by
  let _ : Fintype (labels h) := (finite_labels hh).fintype
  refine ⟨fun i => ⟨rows.density i,(rows.weights false i).trans
    (rows.weights true i).symm,rows.keep i⟩,?_⟩
  have eq : (fun z => ∑ i, wt.w i z) =ᵐ[P] fun z => ∑ i, (rows.p true i).w z := by
    filter_upwards [ae_all_iff.mpr (rows.weights true)] with z hz
    exact Finset.sum_congr rfl (fun i _ => (hz i).symm)
  exact wt.mean.trans_eq (integral_congr_ae eq)

theorem Rows.before {reg : Fixed α} {v : Paths.Field Ω} (gate : Gates.{u} α γ b C σ m₁ M d A B p₀)
    (hN : 1 ≤ N) (eq : h = b^N) (mesh : h = s J) (small : h ≤ 1/8)
    (sol : SchemePath Z reg.scheme γ μ X v) (i : labels h) :
    Ready.{u,w} (rows.p true i) (rows.p false i) X Z (rows.T i) (power α γ) d p₀ J :=
  (rows.forward i).ready (reg:=reg) gate hN eq mesh small sol
    (wt.to_screen i (rows.time true i) (rows.centre true i) (rows.weights true i))

end Data

def EditEffect (driver : ClockRoot.Driver P F α) (T : labels h → Ω → Ω)
    (cut : labels h → Set Ω) (B₀ : ℝ) : Prop :=
  match driver with
  | .white W => ∀ e j, let U := DS5.Grid.box (e.val.1-h) e.val.2 h
        ∀ᵐ x ∂P.restrict (cut e), whiteCode W (T e x) j =
          whiteCode W x j + volume.real ((whiteRect j).carrier ∩ U) / Real.sqrt (volume.real U)
  | .marked D => ∀ e, ∀ᵐ x ∂P.restrict (cut e), ∃ p p' : Point,
      p.2.2 ≤ B₀ * h ^ (3/(2*α)) ∧ p'.2.2 ≤ B₀ * h ^ (3/(2*α)) ∧
      D.N (T e x) + Measure.dirac p = D.N x + Measure.dirac p'

end SHEUnified.PairFive.Separate
