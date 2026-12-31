import Unified.Laplace30.QuietSample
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

variable {S : Strip} {H : ℝ≥0}

theorem quiet_product (ok : RootAux.Admissible a.val γ) (ht : T < H)
    (e : DualOrder.GridEvolution P b γ H Y) (dual : DualOrder.DualSystems b ok H)
    (h : DualOrder.Physical (.marked D) b γ U) (c : CellsTask D S b γ H Y)
    (q : QuietLineTask D S b γ H)
    (hg : ∀ x, 0 ≤ g x) (cg : HasCompactSupport g) (μ ν : State) :
    (∫ ω, payoff g (U μ T ω) ∂P) * (∫ ω, payoff g (U ν T ω) ∂P) ≤
      ∫ ω, payoff g (U (μ+ν) T ω) ∂P := by
  let ρ : Fin 3 → State := ![μ,ν,μ+ν]
  obtain ⟨r,_,hl⟩ := quiet_sampled ok (lt_of_le_of_lt (show 0 ≤ T from zero_le) ht) e ρ h c q cg
  obtain ⟨s,hs,he⟩ := after_times (NNReal.coe_lt_coe.mpr ht) hl
  have hw (j : ℕ) : s j ∈ Ioo 0 (H:ℝ) :=
    ⟨T.coe_nonneg.trans_lt (hs j).1.1,(hs j).1.2⟩
  have h₁ (j : ℕ) (i : Fin 3) :=
    prior_convergence (μ:=ρ i) (Z:=U (ρ i)) e (hw j) hg ((hs j).2 (hw j) i)
  have h₂ (i : Fin 3) : Tendsto (fun n => priorMean P g (U (ρ i)) (s n)) atTop
      (𝓝 (∫ ω, payoff g (U (ρ i) T ω) ∂P)) := by
    obtain ⟨v,hv⟩ := h (ρ i)
    exact prior_law (d:=.marked D) (B:=b) he hg hv (fun n => (h₁ n i).1)
  refine le_of_tendsto_of_tendsto' ((h₂ 0).mul (h₂ 1)) (h₂ 2) ?_
  intro j
  refine le_of_tendsto_of_tendsto' (((h₁ j 0).2).mul (h₁ j 1).2) (h₁ j 2).2 ?_
  intro n
  exact finite_product ok e dual hg ⟨(hw j).1,(hw j).2.le⟩ (r n) μ ν

theorem physical_value (ok : RootAux.Admissible a.val γ)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    (h : DualOrder.Physical (.marked D) b γ U) (g : ℝ →ᵇ ℝ) :
    value K g μ = ∫ ω, payoff g (U μ T ω) ∂P := by
  obtain ⟨v,hv⟩ := h μ
  have hm : Measurable (U μ T) := ((scheme_data hv).adapted T).mono (F.le _) le_rfl
  rw [value,hs.map_B106 (D:=.marked D) (X:=U μ) (a:=v) ok hv]
  exact integral_map hm.aemeasurable (payoff_cont g).aestronglyMeasurable

theorem quiet_atomic (ok : RootAux.Admissible a.val γ) (ht : T < H)
    (e : DualOrder.GridEvolution P b γ H Y) (dual : DualOrder.DualSystems b ok H)
    (h : DualOrder.Physical (.marked D) b γ U) (c : CellsTask D S b γ H Y)
    (q : QuietLineTask D S b γ H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) (L M : ℝ) :
    AtomicProduct K L M := by
  intro f hf cf cg _ _ _ _ _ _ _ _ μ ν _ _ _ _
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf L
    (fun x => (Real.norm_of_nonneg (hf.nonneg x)).le.trans (hf.bound x))
  change value K g μ * value K g ν ≤ value K g (μ+ν)
  rw [physical_value (μ:=μ) ok hs h,physical_value (μ:=ν) ok hs h,
    physical_value (μ:=μ+ν) ok hs h]
  exact quiet_product ok ht e dual h c q hf.nonneg cg μ ν

end Unified.Laplace30.MarkedGrid
