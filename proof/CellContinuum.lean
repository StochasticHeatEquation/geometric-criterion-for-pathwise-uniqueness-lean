import Unified.Theory12.SiteConsequences
import Unified.Theory12.Pass

/-! A deterministic pullback and a probability limit on the original probability
space. The only sign input in the Gaussian theorem is a finite cell inequality.
All indices k use the actual mesh 1/(k+2) of SiteEquation. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {n : ℕ}

theorem cells_mono (hn : 0 < n) {x y : sites n → ℝ} (h : x ≤ y) :
    (cellMeasure hn x).toMeasure ≤ (cellMeasure hn y).toMeasure := by
  change volume.withDensity (fun z => ENNReal.ofReal (stair x z)) ≤
    volume.withDensity (fun z => ENNReal.ofReal (stair y z))
  refine withDensity_mono (ae_of_all _ fun z => ENNReal.ofReal_le_ofReal ?_)
  unfold stair zeroOutside
  split
  · exact h _
  · exact le_rfl

def meshDiff (a x y : sites n → ℝ) : ℝ :=
  (1/(n:ℝ)) * ∑ i, a i * (x i - y i)

theorem difference_eq (hn : 0 < n) (g : ℝ →ᵇ ℝ) {x y : sites n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    increment g (cellMeasure hn x) (cellMeasure hn y) =
      meshDiff (fun i : sites n => avg n g i.val) x y := by
  change observe g (cellMeasure hn x) - observe g (cellMeasure hn y) = _
  rw [observe_cell hn x hx, observe_cell hn y hy, ← Finset.sum_sub_distrib,
    meshDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold avg
  have h : (1:ℝ)/n ≠ 0 := by positivity
  rw [← mul_sub, ← mul_assoc, mul_div_cancel₀ _ h]

def Decreases (ψ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ x y : FiniteMeasure ℝ, x.toMeasure ≤ y.toMeasure → ψ y ≤ ψ x

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finite-law input only, with mesh mass normalization and the actual killed
semigroup. The terminal vectors are densities. -/
def CellSign (P : Measure Ω) (ν : Measure ℝ) (t : ℝ) (X Y : Ω → sites n → ℝ) : Prop :=
  ∀ (a : sites n → ℝ), (∀ i, 0 ≤ a i) →
    ∀ φ : (sites n → ℝ) → ℝ, Measurable φ → Antitone φ → (∀ x, 0 ≤ φ x) →
    (∃ C : ℝ, ∀ x, φ x ≤ C) →
    (∫ ω, meshDiff a (X ω) (Y ω) * φ (Y ω) ∂P) ≤
      (∑ i : sites n, ν.real (tile n i.val) * (semigroup n t *ᵥ a) i) *
        ∫ ω, φ (Y ω) ∂P

omit [IsProbabilityMeasure P] in
theorem pullback (hn : 0 < n) {ν : Measure ℝ} {t : ℝ} {X Y : Ω → sites n → ℝ}
    (hord : ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y ω i) ∧ Y ω ≤ X ω)
    (hs : CellSign P ν t X Y) (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    (∫ ω, increment g (cellMeasure hn (X ω)) (cellMeasure hn (Y ω)) *
      ψ (cellMeasure hn (Y ω)) ∂P) ≤
      factor n t ν g * ∫ ω, ψ (cellMeasure hn (Y ω)) ∂P := by
  let a : sites n → ℝ := fun i => avg n g i.val
  let φ : (sites n → ℝ) → ℝ := fun x => ψ (cellMeasure hn x)
  have ha (i : sites n) : 0 ≤ a i :=
    div_nonneg (integral_nonneg hg) (by positivity)
  have hm : Measurable φ := (ψ.continuous.comp (continuous_cell hn)).measurable
  have hφ : Antitone φ := fun _ _ h => hd _ _ (cells_mono hn h)
  have hb : ∃ C : ℝ, ∀ x, φ x ≤ C :=
    ⟨‖ψ‖, fun x => (le_abs_self _).trans (ψ.norm_coe_le_norm _)⟩
  refine le_trans (le_of_eq ?_) (hs a ha φ hm hφ (fun _ => hp _) hb)
  apply integral_congr_ae
  filter_upwards [hord] with ω hw
  rw [difference_eq hn g (fun i => (hw.1 i).trans (hw.2 i)) hw.1]

abbrev Grids (Ω : Type*) := (k : ℕ) → Ω → sites (k+2) → ℝ

def terminal (X : Grids Ω) (k : ℕ) (ω : Ω) :=
  cellMeasure (Nat.succ_pos (k+1)) (X k ω)

def Tests (P : Measure Ω) (X : Grids Ω) (U : Ω → FiniteMeasure ℝ) : Prop :=
  ∀ j, TendstoInMeasure P (fun k ω => observe (probe j) (terminal X k ω))
    atTop (fun ω => observe (probe j) (U ω))

/-- Both realizations are tested under P. Integrability of the limiting
product is a conclusion. No convergence of its expectation is assumed. -/
theorem continuum_of_cells (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t)
    {X Y : Grids Ω} {U V : Ω → FiniteMeasure ℝ}
    (hx : Tests P X U) (hy : Tests P Y V)
    (hm : ∀ k, Measurable (Y k))
    (hord : ∀ k, ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y k ω i) ∧ Y k ω ≤ X k ω)
    (hs : ∀ k, CellSign P ν t (X k) (Y k))
    (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (hi : ∀ k, Integrable (fun ω => increment g (terminal X k ω) (terminal Y k ω)) P)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U ω) (V ω) * ψ (V ω)) P ∧
    (∫ ω, increment g (U ω) (V ω) * ψ (V ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν) * ∫ ω, ψ (V ω) ∂P := by
  let B : ℕ → Ω → Bool → FiniteMeasure ℝ :=
    fun k ω i => if i then terminal X k ω else terminal Y k ω
  let A : Ω → Bool → FiniteMeasure ℝ := fun ω i => if i then U ω else V ω
  have h (i : Bool) (j : ℕ × ℕ × ℕ) :
      TendstoInMeasure P (fun k ω => observe (probe j) (B k ω i)) atTop
        (fun ω => observe (probe j) (A ω i)) := by
    cases i
    · exact hy j
    · exact hx j
  obtain ⟨s,hs',hu⟩ := joint_weak_subseq (M := B) (N := A) h id strictMono_id
  have hc : Continuous (fun z : Bool → FiniteMeasure ℝ => ψ (z false)) :=
    ψ.continuous.comp (continuous_apply false)
  have hme (k : ℕ) : AEStronglyMeasurable (fun ω => ψ (terminal Y k ω)) P :=
    ((ψ.continuous.comp (continuous_cell (Nat.succ_pos (k+1)))).measurable.comp
      (hm k)).aestronglyMeasurable
  have hlim : Tendsto (fun k => ∫ ω, ψ (terminal Y (s k) ω) ∂P)
      atTop (𝓝 (∫ ω, ψ (V ω) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => hme _)
      ⟨‖ψ‖, Eventually.of_forall fun _ => ae_of_all _ fun _ => ψ.norm_coe_le_norm _⟩ ?_
    exact hu.mono fun _ hw => (hc.tendsto _).comp hw
  have hdiff : Continuous (fun z : Bool → FiniteMeasure ℝ => increment g (z true) (z false)) :=
    increment_continuous g (continuous_apply true) (continuous_apply false)
  refine fatou_bound (F := fun k ω =>
    increment g (terminal X (s k) ω) (terminal Y (s k) ω) * ψ (terminal Y (s k) ω))
    (fun k => (hi (s k)).mul_bdd (hme (s k)) (ae_of_all _ fun _ => ψ.norm_coe_le_norm _))
    ?_ ?_ ((((factor_limit ν ht g).comp (tendsto_add_atTop_nat 2)).comp
      hs'.tendsto_atTop).mul hlim) ?_
  · intro k
    filter_upwards [hord (s k)] with ω hw
    exact mul_nonneg (sub_nonneg.mpr (integral_mono_measure
      (cells_mono (Nat.succ_pos (s k+1)) hw.2) (ae_of_all _ hg) (g.integrable _))) (hp _)
  · exact hu.mono fun _ hw => ((hdiff.tendsto _).comp hw).mul ((hc.tendsto _).comp hw)
  · exact Eventually.of_forall fun k => pullback (Nat.succ_pos (s k+1))
      (hord _) (hs _) g hg ψ hp hd

variable {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {t ξ γ : ℝ} {μ₀ ν : FiniteMeasure ℝ}
    {X Y J K : Lattice Ω} {U V : Paths.Process Ω} {u v : Paths.Field Ω}
open Couple

def atTime (X : Lattice Ω) (t : ℝ) : Grids Ω := fun k => X k t.toNNReal

theorem gaussian_integrable (ht : 0 < t) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ k, SiteEquation W μ₀ t ξ γ (X k) (J k)) (g : ℝ →ᵇ ℝ) (k : ℕ) :
    Integrable (fun ω => observe g (terminal (atTime X t) k ω)) P := by
  obtain ⟨M,hM,_⟩ := (given_reads (Nat.succ_pos (k+1)) ht.le hξ hg hg' (h k)).2.2
  have hr := grid_terminal hM (Nat.succ_pos (k+1)) ht.le
    (terminal_site_nonneg ht.le hξ hg hg' h k) g
  have hi := (reads_second hr).1.integrable (by norm_num)
  refine (hi.add (integrable_const (factor (k+2) t μ₀ g))).congr ?_
  exact ae_of_all _ fun ω => sub_add_cancel _ _

/-- Conditional only on the finite sign law and the given actual equations.
No terminal read, moment, seed-order or joint convergence input is required. -/
theorem gaussian_continuum (ht : 0 < t) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hx : ∀ k, SiteEquation W (μ₀+ν : FiniteMeasure ℝ) t ξ γ (X k) (J k))
    (hy : ∀ k, SiteEquation W μ₀ t ξ γ (Y k) (K k))
    (hu : WhiteEquation W (shifted Set.univ ξ γ) (μ₀+ν) U u)
    (hv : WhiteEquation W (shifted Set.univ ξ γ) μ₀ V v)
    (hs : ∀ k, CellSign P ν t (atTime X t k) (atTime Y t k))
    (g : ℝ →ᵇ ℝ) (hgn : ∀ x, 0 ≤ g x)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U t.toNNReal ω) (V t.toNNReal ω) * ψ (V t.toNNReal ω)) P ∧
    (∫ ω, increment g (U t.toNNReal ω) (V t.toNNReal ω) * ψ (V t.toNNReal ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν.toMeasure) *
        ∫ ω, ψ (V t.toNNReal ω) ∂P := by
  refine continuum_of_cells (X := atTime X t) (Y := atTime Y t)
    (U := U t.toNNReal) (V := V t.toNNReal) ν.toMeasure ht
    (fun j => site_pair_limit ht hξ hg hg' hx hu (probe j))
    (fun j => site_pair_limit ht hξ hg hg' hy hv (probe j))
    ?_ ?_ hs g hgn ?_ ψ hp hd
  · intro k
    exact Measurable.of_eval fun i => ((hy k).adapted i t.toNNReal).mono (F.le _) le_rfl
  · intro k
    have hseed (i : sites (k+2)) : seed (k+2) μ₀ i ≤ seed (k+2) (μ₀+ν : FiniteMeasure ℝ) i := by
      unfold seed
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold Measure.real
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      rw [FiniteMeasure.toMeasure_add, Measure.add_apply]
      exact le_add_of_nonneg_right bot_le
    filter_upwards [terminal_site_nonneg ht.le hξ hg hg' hy k,
      site_order (Nat.succ_pos (k+1)) ht.le hξ hg hg' (hy k) (hx k) hseed] with ω hn ho
    exact ⟨hn, ho _ le_rfl⟩
  · intro k
    exact (gaussian_integrable ht hξ hg hg' hx g k).sub
      (gaussian_integrable ht hξ hg hg' hy g k)

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.cells_mono
#print axioms Unified.Theory12.DC30.cells_mono
#check Unified.Theory12.DC30.difference_eq
#print axioms Unified.Theory12.DC30.difference_eq
#check Unified.Theory12.DC30.pullback
#print axioms Unified.Theory12.DC30.pullback
#check Unified.Theory12.DC30.continuum_of_cells
#print axioms Unified.Theory12.DC30.continuum_of_cells
#check Unified.Theory12.DC30.gaussian_integrable
#print axioms Unified.Theory12.DC30.gaussian_integrable
#check Unified.Theory12.DC30.gaussian_continuum
#print axioms Unified.Theory12.DC30.gaussian_continuum
