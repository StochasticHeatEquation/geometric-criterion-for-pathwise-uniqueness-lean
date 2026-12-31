import Unified.Laplace30.OrderMarked
import Unified.Laplace30.OrderPair
import WhiteCorrelation
import MarkedFlux

/-! The finite sign for the white branch is unconditional. For marked
noise, separate the missing finite sign from occupation, order,
integrability, the reading of the rows and the change of versions. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
set_option maxHeartbeats 260000
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (sites seed zeroOutside SiteEquation)
open Theory12.DC30 (JumpGrid OnMarkedGrids jumpTerminal CellSign Tests
  atTime continuum_of_cells gaussian_integrable)
open Unified.Laplace30.DualOrder.Lattice (Profile cone)

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {b : Fixed 2} {T : ℝ≥0}
    {Y : GridFamily Ω} {μ ν : State} {U : State → Paths.Process Ω}

theorem seed_order (μ ν : State) (n : ℕ) :
    seed n μ.toMeasure ≤ seed n (μ+ν).toMeasure := by
  intro i
  unfold seed
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold Measure.real
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [FiniteMeasure.toMeasure_add,add_apply]
  exact le_add_of_nonneg_right bot_le

def AllWhite (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (Y : GridFamily Ω) : Prop :=
  ∀ k x, x ∈ cone (domain k) → ∃ (ρ : State) (Z J : SiteField Ω (k+2)),
    seed (k+2) ρ = vector k x ∧ (∀ t : ℝ, 0 ≤ t → SiteEquation W ρ t b.ξ γ Z J) ∧
    Y k x = Theory13.DC30.cells Z

theorem all_white_exists (W : WhiteNoise P F) (b : Fixed 2) (a : Admissible 2 γ) :
    ∃ Y, AllWhite W b γ Y := by
  have H (k : ℕ) (x : Profile) : ∃ X : ℝ → Ω → Profile, x ∈ cone (domain k) →
      ∃ (ρ : State) (Z J : SiteField Ω (k+2)),
        seed (k+2) ρ = vector k x ∧ (∀ t : ℝ, 0 ≤ t → SiteEquation W ρ t b.ξ γ Z J) ∧
        X = Theory13.DC30.cells Z := by
    by_cases hx : x ∈ cone (domain k)
    · obtain ⟨ρ,Z,J,hz,hs,_⟩ := Theory12.DC30.white_from_vector W (Nat.succ_pos (k+1))
        b.pos ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le (x:=vector k x)
        (fun i => hx i.val i.property)
      exact ⟨_,fun _ => ⟨ρ,Z,J,hz,hs,rfl⟩⟩
    exact ⟨0,fun f => (hx f).elim⟩
  choose Y hY using H
  exact ⟨Y,hY⟩

omit [F.IsComplete P] in
theorem AllWhite.at (h : AllWhite W b γ Y) (T : ℝ≥0) : WhiteGrids W b γ T Y := by
  intro k x hx
  obtain ⟨ρ,Z,J,hz,hs,e⟩ := h k x hx
  exact ⟨ρ,Z,J,hz,hs T T.coe_nonneg,e⟩

omit [F.IsComplete P] in
theorem AllWhite.at_start (h : AllWhite W b γ Y) (μ : State) (T : ℝ≥0) :
    ∃ Z J : Theory12.Lattice Ω,
      (∀ k, ∀ t : ℝ, 0 ≤ t → SiteEquation W μ t b.ξ γ (Z k) (J k)) ∧
      gridAt Y T μ = atTime Z T := by
  choose source Z J hs he hp using fun k => h k (start k μ) (start_nonneg k μ)
  refine ⟨Z,J,fun k t ht => ?_,?_⟩
  · have e : seed (k+2) (source k) = seed (k+2) μ := hs k
    have m := he k t ht
    refine ⟨m.adapted,m.cont,m.integral,?_⟩
    filter_upwards [m.equation] with ω hw t' ht' i
    rw [← e]
    exact hw t' ht' i
  · funext k ω i
    change Y k (start k μ) T ω i.val = Z k (T:ℝ).toNNReal ω i
    rw [hp k]
    exact dite_eq_left i.property

theorem AllWhite.continuous (h : AllWhite W b γ Y) (a : Admissible 2 γ) (ht : 0 < T)
    (p : ∀ μ, Tests P (gridAt Y T μ) (U μ T)) (μ ν : State) :
    ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  have hg := (by norm_num : (0:ℝ) ≤ 1/2).trans a.power
  have ht' := NNReal.coe_pos.mpr ht
  obtain ⟨A,J,hA,eA⟩ := h.at_start (μ+ν) T
  obtain ⟨B,K,hB,eB⟩ := h.at_start μ T
  have hx := p (μ+ν)
  have hy := p μ
  rw [eA] at hx
  rw [eB] at hy
  have x := fun k => hA k T ht'.le
  have y := fun k => hB k T ht'.le
  intro g hg' ψ hp hd
  refine (continuum_of_cells (X:=atTime A T) (Y:=atTime B T) (U:=U (μ+ν) T) (V:=U μ T)
    ν.toMeasure ht' hx hy ?_ ?_ ?_ g hg' ?_ ψ hp
    (fun u v le => hd v u le)).2
  · exact fun k => Measurable.of_eval fun i => ((y k).adapted i _).mono (F.le _) le_rfl
  · intro k
    filter_upwards [Theory12.terminal_site_nonneg ht'.le b.pos hg a.sub.le y k,
      Theory12.site_order (Nat.succ_pos (k+1)) ht'.le b.pos hg a.sub.le (y k) (x k)
        (seed_order μ ν (k+2))] with ω hn ho
    exact ⟨hn,ho _ le_rfl⟩
  · intro k
    have ha := hA k
    rw [FiniteMeasure.toMeasure_add] at ha
    exact Theory12.DC30.white_cell_sign (Nat.succ_pos (k+1)) b.pos hg a.sub.le
      ha (hB k) ht'.le
  · exact fun k => (gaussian_integrable ht' b.pos hg a.sub.le x g k).sub
      (gaussian_integrable ht' b.pos hg a.sub.le y g k)

variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {B : Fixed δ.val} {a : Admissible δ.val γ}

def MarkedSign (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (T : ℝ≥0) : Prop :=
  ∀ (k : ℕ) (μ ν : State) (X Z : Ω → Theory11.Path (domain k)),
    Theory11.Forever (jumpModel B a k) N (fun _ => 0) (fun _ => seed (k+2) (μ+ν).toMeasure) X →
    Theory11.Forever (jumpModel B a k) N (fun _ => 0) (fun _ => seed (k+2) μ) Z →
    CellSign P ν.toMeasure T (fun ω => X ω T) (fun ω => Z ω T)

theorem MarkedGrids.continuous (h : MarkedGrids N B a Y) (ht : 0 < T)
    (p : ∀ μ, Tests P (gridAt Y T μ) (U μ T)) (hs : MarkedSign N B a T)
    (μ ν : State) : ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  obtain ⟨X,hX,eX⟩ := h.at_start (μ+ν) T
  obtain ⟨Z,hZ,eZ⟩ := h.at_start μ T
  have hx := p (μ+ν)
  have hz := p μ
  rw [eX] at hx
  rw [eZ] at hz
  have nonneg (ρ : State) (k : ℕ) : 0 ≤ seed (k+2) ρ.toMeasure :=
    fun i => div_nonneg measureReal_nonneg (mesh_pos k).le
  have ord (k) : ∀ᵐ ω ∂P, (∀ i, 0 ≤ Z k ω T i) ∧ Z k ω T ≤ X k ω T := by
    filter_upwards [Theory11.forever_order (isStoppingTime_const F 0) (hZ k) (hX k)] with ω hw
    have le := hw (seed_order μ ν (k+2)) T bot_le
    exact ⟨le.2 (nonneg μ k),le.1⟩
  intro g hg ψ hp hd
  refine (continuum_of_cells (X:=jumpTerminal X T) (Y:=jumpTerminal Z T) (U:=U (μ+ν) T) (V:=U μ T)
    ν.toMeasure (NNReal.coe_pos.mpr ht) hx hz (hZ.meas T) ord
    (fun k => hs k μ ν _ _ (hX k) (hZ k)) g hg ?_ ψ hp (fun u v le => hd v u le)).2
  intro k
  have hi : Integrable (fun ω => Theory12.DC30.meshDiff
      (fun i : domain k => Theory12.avg (k+2) g i.val) (X k ω T) (Z k ω T)) P := by
    unfold Theory12.DC30.meshDiff
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    exact ((Theory12.DC30.coord_mean (nonneg (μ+ν) k) (hX k) i T).1.sub
      (Theory12.DC30.coord_mean (nonneg μ k) (hZ k) i T).1).const_mul (Theory12.avg (k+2) g i.val)
  apply hi.congr
  filter_upwards [ord k] with ω hw
  exact (Theory12.DC30.difference_eq (Nat.succ_pos (k+1)) g
    (fun i => (hw.1 i).trans (hw.2 i)) hw.1).symm

end Unified.Laplace30.DualOrder
