import Unified.Laplace30.QuietEquation
import Unified.Laplace30.StopCells
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

open Gaussian Shift.Endpoint
variable {ι : Type*} [Countable ι] {i : ℕ × ℕ}

theorem quiet_energy (ok : RootAux.Admissible a.val γ) (ht : 0 < H)
    (h : SchemePath (.marked D) b.scheme γ μ Z v)
    (c : ∀ n, CellWitness D S b γ H Y μ i.1 n) (q : QuietEquation D S b γ H μ v i) :
    Tendsto (fun n => ∫ z, (stoppedCells c (horizon D S v i) n z -
      stoppedLine H v (horizon D S v i) z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  have hp : 0 < a.val := zero_lt_one.trans ok.lower
  have hg := (show (0:ℝ) ≤ 1/a.val by positivity).trans ok.power
  have ha := convex_iff_ordConnected.mpr b.interval
  have hτ := horizon_stop (real_pred h.data.predictable) D S i
  have fl := stoppedLine_finite h H S i
  have fg := stoppedCells_finite c hτ
  exact until_limit (NNReal.coe_pos.mpr ht) b.pos hg ok.sub.le ha
    (frame_confined _ _) (fun n => (fg n).1) fl.1 (fun n => (fg n).2.1) fl.2
      (fun n => (fg n).2.2) (stoppedCells_eq c hτ) (quiet_line ok ht h q)

theorem quiet_sampled (ok : RootAux.Admissible a.val γ) (ht : 0 < H)
    (e : DualOrder.GridEvolution P b γ H Y) (ρ : ι → State)
    (h : DualOrder.Physical (.marked D) b γ U) (c : CellsTask D S b γ H Y)
    (q : QuietLineTask D S b γ H) (hg : HasCompactSupport g) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ s : ℝ ∂volume, s ∈ Ioo 0 (H:ℝ) →
      ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => observe g (readAt Y (ρ i) (r n) s ω))
        atTop (𝓝 (observe g (prior (U (ρ i)) s ω))) := by
  choose v hv using (fun i => h (ρ i))
  let C (i : ι) (j : ℕ × ℕ) (n : ℕ) := Classical.choice (c (ρ i) j.1 n)
  let τ (i : ι) (j : ℕ × ℕ) := horizon D S (v i) j
  have hτ (i : ι) (j : ℕ × ℕ) : IsStoppingTime F (τ i j) :=
    horizon_stop (real_pred (hv i).data.predictable) D S j
  obtain ⟨r,hr,lim⟩ := common_lanes (P:=P)
    (A:=fun z : ι × ℕ × ℕ => stoppedLine H (v z.1) (τ z.1 z.2))
    (C:=fun z : ι × ℕ × ℕ => stoppedCells (C z.1 z.2) (τ z.1 z.2))
    (fun z => (stoppedLine_finite (hv z.1) H S z.2).2)
    (fun z n => (stoppedCells_finite (C z.1 z.2) (hτ z.1 z.2) n).2.2)
    (fun z => quiet_energy ok ht (hv z.1) (C z.1 z.2) (q _ _ _ (hv z.1) z.2))
  have read (i : ι) := prior_observe (scheme_data (hv i)) g
  have sh (i : ι) (j : ℕ × ℕ) := stoppedCells_slices (C i j) (τ i j)
  refine ⟨r,hr,?_⟩
  filter_upwards [lim,ae_all_iff.mpr read,ae_all_iff.mpr (fun i => ae_all_iff.mpr (sh i))]
    with s hs hs' ha
  intro hs0 i
  have hp (n : ℕ) := ((e n).law _ (DualOrder.start_nonneg n (ρ i))).positive s
    ⟨hs0.1.le,hs0.2.le⟩
  filter_upwards [hs,hs' i hs0.1,ae_all_iff.mpr (fun j => ha i j hs0),
      ae_all_iff.mpr hp,horizon_full (hv i) H S] with ω hω hl hh hpos hclear
  obtain ⟨j,hj,hf⟩ := hclear
  have hr' : alive (τ i j) s ω :=
    (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs0.2.le)).trans hf
  have he : observe g (prior (U (ρ i)) s ω) =
      ∫ x, stoppedLine H (v i) (τ i j) (s,ω,x) * g x := by
    rw [hl]
    exact integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· * g x) (stoppedLine_value (v:=v i) hs0 x hr').symm)
  rw [he]
  refine (hω (i,j) g hg).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [stair_observe g _ _ _ (hpos (r n))]
  refine integral_congr_ae ?_
  filter_upwards [hh j hj hr' (r n)] with x hx
  exact congrArg (· * g x) hx

end Unified.Laplace30.MarkedGrid
