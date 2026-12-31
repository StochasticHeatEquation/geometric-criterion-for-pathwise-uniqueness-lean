import Unified.Laplace30.ActualShort
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}


open ShortTransfer MarkedGrid
variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ} {g : ℝ →ᵇ ℝ}

open DualOrder (vector cellTest start)

theorem actual_cell_convex {ok : RootAux.Admissible α γ}
    (y : DualOrder.ActualGrids Y d B ok) (ht : 0 < T)
    (k : ℕ) (hg : ∀ x, 0 ≤ g x) :
    StartConvex (gridAverage P Y g T k) := by
  let f := vector k (cellTest k g hg).val
  have hf : 0 ≤ f := fun i => (cellTest k g hg).property i.val i.property
  have cv := ((y.evolution ht).finite ok ht k f hf).1
  have hn (ρ : State) : 0 ≤ vector k (start k ρ) :=
    fun i => DualOrder.start_nonneg k ρ i.val i.property
  intro μ ν l r h
  have hs : (l:ℝ)+(r:ℝ)=1 := by exact_mod_cast h
  have add : vector k (start k (l • μ + r • ν)) =
      (l:ℝ) • vector k (start k μ) + (r:ℝ) • vector k (start k ν) := by
    unfold DualOrder.start
    rw [DualOrder.cells_add,DualOrder.cells_smul,DualOrder.cells_smul]
    rfl
  simp only [average_as_finite y ht k hg,add]
  exact cv.2 (hn μ) (hn ν) l.coe_nonneg r.coe_nonneg hs

theorem actual_continuous_convex {ok : RootAux.Admissible α γ}
    (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (r : DualOrder.ReadingTasks T U d B ok)
    (hg : ∀ x, 0 ≤ g x) :
    StartConvex (fun μ => ∫ ω, payoff g (U μ T ω) ∂P) := by
  obtain ⟨Y,y⟩ := DualOrder.physical_grids d B ok
  have gr := physical_tests y p ht r
  let w : State →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (payoff g) (payoff_cont g) 1 (payoff_norm hg)
  have h (ρ : State) : Tendsto (fun n => gridAverage P Y g T n ρ) atTop
      (𝓝 (∫ ω, payoff g (U ρ T ω) ∂P)) := gr.bounded_limit w ρ
  intro μ ν l r hl
  exact le_of_tendsto_of_tendsto' (h _) (((h μ).const_mul (l:ℝ)).add
    ((h ν).const_mul (r:ℝ))) fun n => actual_cell_convex y ht n hg μ ν l r hl

theorem ae_continuous_convex {H : ℝ≥0} (hH : T < H)
    (p : DualOrder.Physical (.marked N) b γ U) (h : ReadAlmost N b a T H U)
    (hg : ∀ x, 0 ≤ g x) :
    StartConvex (fun μ => ∫ ω, payoff g (U μ T ω) ∂P) := by
  intro μ ν l r hl
  let ρ : Fin 3 → State := ![μ,ν,l • μ + r • ν]
  obtain ⟨Y,z⟩ := DualOrder.physical_grids (.marked N) b a
  have good : ∀ᵐ t : ℝ ∂volume, ∀ i : Fin 3, t ∈ Ioo (T:ℝ) (H:ℝ) →
      SingleRead N b a t.toNNReal (ρ i) (U (ρ i) t.toNNReal) :=
    ae_all_iff.mpr fun i => h (ρ i)
  obtain ⟨s,hs,he⟩ := after_times (NNReal.coe_lt_coe.mpr hH) good
  have ht (j : ℕ) : 0 < (s j).toNNReal :=
    Real.toNNReal_pos.mpr (T.coe_nonneg.trans_lt (hs j).1.1)
  have h₁ (j : ℕ) (i : Fin 3) :=
    limit_one (D:=N) (b:=b) (ok:=a) (Y:=Y) (Z:=U (ρ i)) z (ht j) ((hs j).2 i (hs j).1) hg
  have h₂ (i : Fin 3) : Tendsto (fun j => ∫ ω, payoff g (U (ρ i) (s j).toNNReal ω) ∂P)
      atTop (𝓝 (∫ ω, payoff g (U (ρ i) T ω) ∂P)) := by
    obtain ⟨v,hv⟩ := p (ρ i)
    exact right_law (d:=.marked N) (B:=b) hv he hg
  refine le_of_tendsto_of_tendsto' (h₂ 2) (((h₂ 0).const_mul (l:ℝ)).add
    ((h₂ 1).const_mul (r:ℝ))) ?_
  intro j
  exact le_of_tendsto_of_tendsto' (h₁ j 2) (((h₁ j 0).const_mul (l:ℝ)).add
    ((h₁ j 1).const_mul (r:ℝ))) fun n => actual_cell_convex z (ht j) n hg μ ν l r hl

end Unified.Laplace30.Coarse
