import Unified.Theory05.WhiteDampedSign

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction
open Unified.Local16
namespace Damped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ →ᵇ ℝ} {γ N r : ℝ} {δ T : ℝ≥0}

open _root_.Theory05.Walsh.Shift.Convolution

/-- At a fixed terminal horizon this records both the L² equation and
its representative on the physical time window. -/
def Formula (T : ℝ≥0) (hT : (T:ℝ) ≤ 1) (μ : FiniteMeasure ℝ) (u : Paths.Field Ω)
    (A : ℝ →ᵇ ℝ) (N : ℝ) (J L : ℝ≥0 → Ω → Space) (ω : Ω) : Prop :=
  ∃ (hu : MemLp (field T u ω) 2 volume) (hf : MemLp (force A u N T T ω) 2 volume),
    let U := hu.toLp _
    let G := hf.toLp _
    let hr := rate_nonneg A T
    let D := Volterra.op hT (Volterra.discount hr (G - rate A T • U))
    Volterra.discount hr U = init T μ + Volterra.transport hT hr (J T ω) + D ∧
      (∀ᵐ p ∂volume, D p ≤ 0) ∧
      ∀ᵐ p ∂Clock.spaceTime T,
        Real.exp (-rate A T * p.1) * (u p.1.toNNReal ω p.2 : ℝ) =
          HeatStart.evolve μ p.1 p.2 + L T ω p + D p ∧
        D p ≤ 0 ∧
        Real.exp (-rate A T * p.1) * (u p.1.toNNReal ω p.2 : ℝ) ≤
          HeatStart.evolve μ p.1 p.2 + L T ω p

omit m in
theorem read (T : ℝ≥0) (μ : FiniteMeasure ℝ) (u : Paths.Field Ω) (A : ℝ →ᵇ ℝ)
    (ω : Ω) (hu : MemLp (field T u ω) 2 volume) (Y D : Space)
    (he : Volterra.discount (rate_nonneg A T) (hu.toLp _) = init T μ + Y + D)
    (hn : ∀ᵐ p ∂volume, D p ≤ 0) :
    ∀ᵐ p ∂Clock.spaceTime T,
      Real.exp (-rate A T * p.1) * (u p.1.toNNReal ω p.2 : ℝ) =
        HeatStart.evolve μ p.1 p.2 + Y p + D p ∧
      D p ≤ 0 ∧
      Real.exp (-rate A T * p.1) * (u p.1.toNNReal ω p.2 : ℝ) ≤
        HeatStart.evolve μ p.1 p.2 + Y p := by
  have hi := init_ae T μ
  rw [spaceTime_eq] at hi ⊢
  have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 (T:ℝ)) :=
    measurableSet_Ioc.preimage measurable_fst
  have hd := Volterra.discount_ae (rate_nonneg A T) (hu.toLp _)
  rw [he] at hd
  filter_upwards [hi,ae_restrict_mem hm,ae_restrict_of_ae hd,ae_restrict_of_ae hn,
    ae_restrict_of_ae hu.coeFn_toLp,ae_restrict_of_ae (Lp.coeFn_add (init T μ + Y) D),
    ae_restrict_of_ae (Lp.coeFn_add (init T μ) Y)] with p hp ht hx hneg hfield hsum hpair
  have ht' : 0 < p.1 := ht.1
  rw [hsum,Pi.add_apply,hpair,Pi.add_apply,hp,Volterra.factor,max_eq_right ht'.le,hfield,
    field,indicator_of_mem ht] at hx
  exact ⟨hx.symm,hneg,hx.symm.le.trans (add_le_of_nonpos_right hneg)⟩

theorem formula (hT : (T:ℝ) ≤ 1) (hu : Paths.PredictableField F.predictable u)
    {J L : ℝ≥0 → Ω → Space} {ω : Ω} (h : Convolution.Formula T hT μ u A N T J ω)
    (hi : Integrable (source T (force A u N T T ω)) volume)
    (he : L T ω = Volterra.transport hT (rate_nonneg A T) (J T ω)) :
    Formula T hT μ u A N J L ω := by
  obtain ⟨hl,hf,hu',_⟩ := h
  have hz (q : ℝ × ℝ) (hn : ¬ 0 < q.1) : force A u N T T ω q = 0 := by
    simp [force,mem_Ioc,hn]
  have ho := transport_op hT (rate_nonneg A T) (force_meas A.continuous.measurable hu N T T ω)
    hz hf hi
  have hd := rearrange hT (rate_nonneg A T) _ _ _ hu' ho
  have hn := nonpos hT (rate_nonneg A T) (hl.toLp _) (hf.toLp _) (by
    filter_upwards [hl.coeFn_toLp,hf.coeFn_toLp] with q h₁ h₂
    rw [h₁,h₂]
    exact force_le A u N T ω q)
  refine ⟨hl,hf,hd,hn,?_⟩
  rw [← he] at hd
  exact read T μ u A ω hl (L T ω) _ hd hn

end Damped
end Theory05.Walsh.Shift
