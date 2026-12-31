import Unified.L15Boundary.CanonicalEarly

/-! The original WhiteExperiment follows directly from the post-selection
pair and its two actual Walsh readings at every label. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 540
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {k β L b c C h q H K A d p₀ ξ R γ : ℝ}
  {N J : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {L₀ : ℝ≥0} {W : WhiteNoise P F}
  {wt : Weights P F X k β L b c C h N hh}
  {θ η : labels h → Ω → Ω} {S : labels h → Set Ω} {δ : labels h → Ω → State}

structure Cluster (W : WhiteNoise P F) (wt : Weights P F X k β L b c C h N hh)
    (θ η : labels h → Ω → Ω) (S : labels h → Set Ω) (δ : labels h → Ω → State)
    (q H K A d p₀ : ℝ) (J : ℕ) (hq : 2 < q) (hk : 0 < K) (hA : 0 < A) (L₀ : ℝ≥0) where
  p : Bool → labels h → Trial P F q H (k+1/2) K A h
  event : ∀ i, Early (selector wt i q H K A hA) (S i) X (futureWhite W)
    (θ i) (η i) (δ i) k d p₀ L₀
  move : ∀ i, Motion (.white W) i (θ i) (S i) 0
  rows : ∀ i, Stopped.{u,w} (selector wt i q H K A hA) (S i) X (θ i) (η i)
    (δ i) J (p true i) (p false i)
  read : ∀ r i, FarPair.OnWalsh ((p r i).label C hq hk hh (null_test _)) W

variable (f : Cluster.{u,w} W wt θ η S δ q H K A d p₀ J hq hk hA L₀)

theorem Cluster.weight (r : Bool) (i : labels h) : (f.p r i).w =ᵐ[P] wt.w i := by
  cases r with
  | true => exact (f.rows i).wt
  | false => exact (f.rows i).wt'

theorem Cluster.walsh (r : Bool) (i : labels h) {lo hi : ℝ}
    (me : MeasurableSet ((f.p r i).success lo hi)) :
    FarPair.OnWalsh ((f.p r i).label C hq hk hh me) W :=
  reuse_integrals (.white W) (f.p r i) C hq hk hh (f.read r i) me

def Cluster.stage : Stage.{u,w} q H (k+1/2) β K A C hq hk where
  Ω := Ω
  m := m
  P := P
  F := F
  α := 2
  hα := by norm_num
  uα := le_rfl
  h := h
  hh := hh
  d := f.p
  time := by
    intro r i
    have e : (f.p r i).t = meshT i := by
      cases r with
      | true => exact (f.rows i).time
      | false => exact (f.rows i).endpoint
    rw [e,mesh_time]
  centre := by
    intro r i
    cases r with
    | true => exact (f.rows i).centre
    | false => exact (f.rows i).other
  tests := by
    intro r i
    cases r with
    | true => exact (f.rows i).first.killed
    | false => exact (f.rows i).second
  common := fun r _ _ me => Or.inl ⟨rfl,W,fun i => f.walsh r i (me i)⟩
  pack := by
    let _ : Fintype (labels h) := (finite_labels hh).fintype
    intro r i R low high
    filter_upwards [ae_all_iff.mpr (f.weight r)] with z hz
    simpa only [hz] using wt.pack z i R low high

theorem Cluster.rectangle (mesh : h = s J) (small : h ≤ 1/8) : Rectangle f.stage θ L₀ c := by
  let _ : Fintype (labels h) := (finite_labels hh).fintype
  refine ⟨fun i => ?_,?_⟩
  · have e := (f.event i).ready (f.rows i) mesh small
    exact ⟨e.2.1,(f.weight false i).trans (f.weight true i).symm,e.2.2.1⟩
  · have eq : (fun z => ∑ i, wt.w i z) =ᵐ[P] fun z => ∑ i, (f.p true i).w z := by
      filter_upwards [ae_all_iff.mpr (f.weight true)] with z hz
      exact Finset.sum_congr rfl (fun i _ => (hz i).symm)
    exact wt.mean.trans_eq (integral_congr_ae eq)

theorem Cluster.experiment {reg : Fixed 2} {μ : State} {x : Paths.Field Ω}
    (room : Room reg ξ R) (sol : SchemePath (.white W) reg.scheme γ μ X x)
    (mesh : h = s J) (small : h ≤ 1/8) (U : ℝ) :
    WhiteExperiment f.stage X θ W γ ξ R k d U p₀ μ ∧ Rectangle f.stage θ L₀ c := by
  refine ⟨⟨rfl,?_,J,mesh,reg,x,room,sol,?_,?_⟩,f.rectangle mesh small⟩
  · intro i
    change Motion (.white W) i (θ i) (f.p true i).cut 0
    rw [(f.rows i).cut]
    exact f.move i
  · intro r i me
    exact f.walsh r i (lo:=U⁻¹/2) (hi:=U) me
  · exact fun i => ((f.event i).ready (f.rows i) mesh small).1

end SHEUnified.PairFive.Separate.Canonical

