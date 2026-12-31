import Unified.Local20.CapFlow

/-! Finite positive measure sources. The pre-insertion density sees
only strict predecessors, including when multiple times coincide. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

def impulse (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) : Conv.Space :=
  if s = ⊤ then 0 else mix (μ : Measure ℝ) (fun z => ((s.untopA:ℝ),z)) (fun _ => 1)

def prior (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (p : Plane) :=
  if s < (p.1.toNNReal : WithTop ℝ≥0)
    then HeatStart.evolve μ (p.1 - s.untopA) p.2 else 0

theorem prior_zero (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (t : ℝ≥0) (x : ℝ)
    (ht : (t : WithTop ℝ≥0) ≤ s) : prior s μ (t,x) = 0 := by
  simp only [prior,Real.toNNReal_coe,ite_eq_right (not_lt.mpr ht)]

theorem zero_input : Input 0 := by
  intro v _ _ _
  have he : (fun y => (0 : Conv.Space) y * v y) =ᵐ[slab] (fun _ => (0:ℝ)) := by
    filter_upwards with y
    simp
  refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_zero]

theorem impulse_input (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) : Input (impulse s μ) := by
  unfold impulse
  split
  · exact zero_input
  exact mix_input (μ := (μ : Measure ℝ)) (x := fun z => ((s.untopA:ℝ),z))
    (g := fun _ => 1) (measurable_const.prodMk measurable_id)
    measurable_const (integrable_const _) (ae_of_all _ fun _ => zero_le_one)

theorem impulse_eq (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :
    (impulse s μ : Field) =ᵐ[slab] prior s μ := by
  cases s with
  | top =>
    filter_upwards [ae_mono slab_le (Lp.coeFn_zero ℝ 2 (volume : Measure Plane))] with p hp
    simp only [impulse,ite_true,hp,prior,ite_eq_right (not_lt.mpr
      (le_top : (p.1.toNNReal : WithTop ℝ≥0) ≤ ⊤)),Pi.zero_apply]
  | coe s =>
    have h := mix_repr (μ := (μ : Measure ℝ)) (x := fun z => ((s:ℝ),z))
      (g := fun _ => 1) (measurable_const.prodMk measurable_id)
      measurable_const (integrable_const _)
    filter_upwards [h,slab_interior] with p hp ht
    have he : (s : WithTop ℝ≥0) < p.1.toNNReal ↔ (s:ℝ) < p.1 := by
      rw [WithTop.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ ht.1.le]
    have ha : (s : WithTop ℝ≥0).untopA = s := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    simp only [impulse,WithTop.coe_ne_top,ite_false,ha,hp,prior,he,K,tau,
      max_eq_left (NNReal.coe_nonneg s),neg_zero,zero_mul,Real.exp_zero,one_mul]
    split
    · unfold HeatStart.evolve
      apply integral_congr_ae
      filter_upwards with z
      rw [show z - p.2 = -(p.2-z) by ring,heatKernel_neg]
    · simp

theorem sum_input {ι : Type*} (s : Finset ι) (V : ι → Conv.Space)
    (h : ∀ i, Input (V i)) : Input (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_input
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_input (h i) ih

variable {n : ℕ}

def emitted (ξ : FiniteMeasure ℝ) (q : ℝ≥0 × ℝ → ℝ)
    (s : Fin n → WithTop ℝ≥0) (μ : Fin n → FiniteMeasure ℝ) :=
  Conv.init 1 ξ + mix slab id (pull q) + ∑ i, impulse (s i) (μ i)

def beforeFlow (ξ : FiniteMeasure ℝ) (q : ℝ≥0 × ℝ → ℝ)
    (s : Fin n → WithTop ℝ≥0) (μ : Fin n → FiniteMeasure ℝ) (p : Plane) :=
  HeatStart.evolve ξ p.1 p.2 + source q p + ∑ i, prior (s i) (μ i) p

theorem emitted_input (ξ : FiniteMeasure ℝ) {q : ℝ≥0 × ℝ → ℝ}
    (hm : Measurable q) (hi : Integrable q (box 1 univ)) (hp : ∀ᵐ z ∂box 1 univ, 0 ≤ q z)
    (s : Fin n → WithTop ℝ≥0) (μ : Fin n → FiniteMeasure ℝ) :
    Input (emitted ξ q s μ) := by
  have hn : ∀ᵐ z ∂slab, 0 ≤ pull q z := by
    rw [unit_slab,← map_box,embedding.ae_map_iff]
    exact hp.mono fun z h => h.trans_eq (congrFun (pull_eq q) z).symm
  exact add_input (add_input (initial _) (density (pull_meas hm) (pull_int hi) hn))
    (sum_input _ _ fun _ => impulse_input _ _)

theorem emitted_eq (ξ : FiniteMeasure ℝ) {q : ℝ≥0 × ℝ → ℝ}
    (hm : Measurable q) (hi : Integrable q (box 1 univ))
    (s : Fin n → WithTop ℝ≥0) (μ : Fin n → FiniteMeasure ℝ) :
    (emitted ξ q s μ : Field) =ᵐ[slab] beforeFlow ξ q s μ := by
  let V := fun i => impulse (s i) (μ i)
  have h := Conv.init_ae 1 ξ
  rw [← unit_slab] at h
  filter_upwards [h,source_eq hm hi,ae_all_iff.mpr (fun i => impulse_eq (s i) (μ i)),
    ae_mono slab_le (Lp.coeFn_add (Conv.init 1 ξ) (mix slab id (pull q))),
    ae_mono slab_le (Lp.coeFn_add (Conv.init 1 ξ + mix slab id (pull q)) (∑ i, V i)),
    ae_mono slab_le (Lp.coeFn_fun_finsetSum Finset.univ V)] with p h1 h2 h3 h4 h5 h6
  unfold emitted beforeFlow
  unfold V at h5 h6
  rw [h5,Pi.add_apply,h4,Pi.add_apply,h1,h2,h6]
  simp only [h3]

end Unified.Local20.Cap
