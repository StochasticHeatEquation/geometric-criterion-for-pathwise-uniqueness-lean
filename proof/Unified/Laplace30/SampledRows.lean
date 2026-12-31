import Unified.Laplace30.CutRows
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

variable {ι : Type*} [Countable ι] {H : ℝ≥0}

def Matched (D : Stable.MarkedPRM a P F) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (Y : DualOrder.GridFamily Ω) (U : State → Paths.Process Ω)
    (μ : State) : Prop :=
  ∃ v : Paths.Field Ω, SchemePath (.marked D) b.scheme γ μ (U μ) v ∧
    ∃ S : Strip, ∀ k, Nonempty (CutRows D S b γ H Y μ v k)

theorem sampled (ok : RootAux.Admissible a.val γ) (ht : 0 < H)
    (e : DualOrder.GridEvolution P b γ H Y)
    (ρ : ι → State) (h : ∀ i, Matched D b γ H Y U (ρ i))
    (hg : HasCompactSupport g) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ s : ℝ ∂volume, s ∈ Ioo 0 (H:ℝ) →
      ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => observe g (readAt Y (ρ i) (r n) s ω))
        atTop (𝓝 (observe g (prior (U (ρ i)) s ω))) := by
  choose v hv hc using h
  choose S hS using hc
  let c (i : ι) (k : ℕ) := Classical.choice (hS i k)
  obtain ⟨r,hr,lim⟩ := common_lanes (P:=P)
    (A:=fun j : ι × ℕ => (c j.1 j.2).free) (C:=fun j : ι × ℕ => (c j.1 j.2).grid)
    (fun j => (c j.1 j.2).free_l2) (fun j => (c j.1 j.2).grid_l2)
    (fun j => (c j.1 j.2).energy ok (NNReal.coe_pos.mpr ht))
  have read (i : ι) := prior_observe (scheme_data (hv i)) g
  have sh (i : ι) (k : ℕ) := (c i k).slices
  refine ⟨r,hr,?_⟩
  filter_upwards [lim,ae_all_iff.mpr read,ae_all_iff.mpr (fun i => ae_all_iff.mpr (sh i))]
    with s hs hs' ha
  intro hs0 i
  have hp (n : ℕ) := ((e n).law _ (DualOrder.start_nonneg n (ρ i))).positive s
    ⟨hs0.1.le,hs0.2.le⟩
  filter_upwards [hs,hs' i hs0.1,ae_all_iff.mpr (fun k => ha i k hs0),
      ae_all_iff.mpr hp,clear_some D (S i)] with ω hω hl hh hpos hclear
  obtain ⟨k,hk⟩ := hclear
  obtain ⟨hF,hG⟩ := hh k hk
  have he : observe g (prior (U (ρ i)) s ω) = ∫ x, (c i k).free (s,ω,x) * g x := by
    rw [hl]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    exact congrArg (· * g x) hx.symm
  rw [he]
  refine (hω (i,k) g hg).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [stair_observe g _ _ _ (hpos (r n))]
  refine integral_congr_ae ?_
  filter_upwards [hG (r n)] with x hx
  exact congrArg (· * g x) hx

end Unified.Laplace30.MarkedGrid
