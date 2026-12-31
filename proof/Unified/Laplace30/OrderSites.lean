import Unified.Laplace30.OrderWhite
import StablePass

/-! Read the exact L22 Gaussian and marked probes. The marked system
uses the same PRM for the lattice read and the line read. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
set_option maxHeartbeats 260000
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (SiteEquation sites seed zeroOutside site_pair_limit)
open Theory12.DC30 (Grids Tests CellSign atTime CutRead Strip)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T : ℝ≥0} {γ : ℝ} {b : Fixed 2}
    {Y : GridFamily Ω} {μ ν : State} {U : State → Paths.Process Ω}

omit [F.IsComplete P] in
theorem WhiteGrids.at_start (h : WhiteGrids W b γ T Y) (μ : State) :
    ∃ Z J : Theory12.Lattice Ω,
      (∀ k, SiteEquation W μ T b.ξ γ (Z k) (J k)) ∧
      gridAt Y T μ = atTime Z T := by
  choose source Z J hs he hp using fun k => h k (start k μ) (start_nonneg k μ)
  refine ⟨Z,J,fun k => ?_,?_⟩
  · have e : seed (k+2) (source k) = seed (k+2) μ := hs k
    refine ⟨(he k).adapted,(he k).cont,(he k).integral,?_⟩
    filter_upwards [(he k).equation] with ω hw t ht i
    rw [← e]
    exact hw t ht i
  · funext k ω i
    change Y k (start k μ) T ω i.val = Z k (T:ℝ).toNNReal ω i
    rw [hp k]
    exact dite_eq_left i.property

theorem WhiteGrids.probes (h : WhiteGrids W b γ T Y) (a : Admissible 2 γ) (ht : 0 < T)
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    (hx : Couple.WhiteEquation W (Couple.shifted Set.univ b.ξ γ) μ X u) :
    Tests P (gridAt Y T μ) (X T) := by
  obtain ⟨Z,J,hZ,e⟩ := h.at_start μ
  rw [e]
  have q : Tests P (atTime Z T) (X (T:ℝ).toNNReal) := fun j =>
    site_pair_limit (X:=Z) (J:=J) (μ:=μ) (NNReal.coe_pos.mpr ht) b.pos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le hZ hx (Theory12.probe j)
  rw [Real.toNNReal_coe] at q
  exact q

theorem WhiteGrids.correlation (h : WhiteGrids W b γ T Y)
    (a : Admissible 2 γ) (ht : 0 < T)
    {X Z : Paths.Process Ω} {u v : Paths.Field Ω}
    (hx : Couple.WhiteEquation W (Couple.shifted Set.univ b.ξ γ) (μ+ν) X u)
    (hz : Couple.WhiteEquation W (Couple.shifted Set.univ b.ξ γ) μ Z v)
    (hs : ∀ k, CellSign P ν.toMeasure T (gridAt Y T (μ+ν) k) (gridAt Y T μ k)) :
    ContinuousCorrelation P T ν X Z := by
  obtain ⟨A,J,hA,eA⟩ := h.at_start (μ+ν)
  obtain ⟨B,K,hB,eB⟩ := h.at_start μ
  rw [eA,eB] at hs
  intro g hg ψ hψ hd
  have q := (Theory12.DC30.gaussian_continuum (X:=A) (Y:=B) (J:=J) (K:=K) (μ₀:=μ) (ν:=ν)
    (NNReal.coe_pos.mpr ht) b.pos ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power)
    a.sub.le hA hB hx hz hs g hg ψ hψ (fun x y le => hd y x le)).2
  rw [Real.toNNReal_coe] at q
  exact q

theorem WhiteGrids.product (h : WhiteGrids W b γ T Y) (a : Admissible 2 γ) (ht : 0 < T)
    (dyn : ∀ k, WhiteDynkin W (k+2) b.ξ γ T) (dual : DualSystems b a T)
    (u : Physical (.white W) b γ U)
    (eq : ∀ μ : State, ∃ v, Couple.WhiteEquation W (Couple.shifted Set.univ b.ξ γ) μ (U μ) v)
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ L) :
    Multiplies (value (laws P U T) f) :=
  u.product_dynamics a ht (h.evolution a ht dyn) dual
    (fun μ => (eq μ).elim fun _ e => h.probes a ht e) cf hf hb

variable {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {B : Fixed δ.val}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_probes (ht : 0 < T) {S : Strip}
    (h : ∀ k, Nonempty (CutRead D S μ.toMeasure T (gridAt Y T μ) (U μ T) k)) :
    Tests P (gridAt Y T μ) (U μ T) :=
  fun j => Theory12.DC30.stable_pair (NNReal.coe_pos.mpr ht) h (Theory12.probe j)

theorem marked_product (a : Admissible δ.val γ) (ht : 0 < T)
    (u : Physical (.marked D) B γ U)
    (e : GridEvolution P B γ T Y) (dual : DualSystems B a T)
    (r : ∀ μ : State, ∃ S : Strip, ∀ k,
      Nonempty (CutRead D S μ.toMeasure T (gridAt Y T μ) (U μ T) k))
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ L) :
    Multiplies (value (laws P U T) f) :=
  u.product_dynamics a ht e dual (fun μ => (r μ).elim fun _ c => marked_probes ht c)
    cf hf hb

end Unified.Laplace30.DualOrder
