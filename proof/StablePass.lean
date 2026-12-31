import CellContinuum

/-! Removing large marks on the original law, including the compensator.
The mesh labelled n in the conclusion uses grid_meas (n+1), i.e. n+2 cells
per unit. In the field witnesses, u 0 (mesh 1) is an unused padding term. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

/- The convergence of the approximants and the exceptional probabilities
are both on P. Neither independence nor a new PRM law is required. -/
omit [IsProbabilityMeasure P] in
theorem local_approx {G : ℕ → Set Ω} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (ht : Tendsto (fun k => P (G k)ᶜ) atTop (𝓝 0))
    (h : ∀ k, ∃ (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
      TendstoInMeasure P A atTop B ∧
      (∀ n, ∀ᵐ ω ∂P, ω ∈ G k → X n ω = A n ω) ∧
      (∀ᵐ ω ∂P, ω ∈ G k → Y ω = B ω)) :
    TendstoInMeasure P X atTop Y := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hp := ENNReal.half_pos hδ.ne'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp ht _ hp).exists
  obtain ⟨A,B,hlim,hA,hB⟩ := h k
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hlim ε hε) _ hp] with n hn
  let S := {ω | ε ≤ edist (A n ω) (B ω)}
  refine le_trans (b := P ((G k)ᶜ ∪ S)) (measure_mono_ae ?_)
    ((measure_union_le _ _).trans ((add_le_add hk hn).trans_eq (ENNReal.add_halves δ)))
  filter_upwards [hA n, hB] with ω ha hb
  intro hw
  by_cases hω : ω ∈ G k
  · right
    change ε ≤ edist (A n ω) (B ω)
    rw [← ha hω, ← hb hω]
    exact hw
  · exact Or.inl hω

/-- T and B contain all active times and all active whole cells, not just
centres. Use the actual finite restriction of ds dy for the removed drift. -/
structure Strip where
  T : Set ℝ≥0
  B : Set ℝ
  mT : MeasurableSet T
  mB : MeasurableSet B
  fT : clockMeasure T ≠ ∞
  fB : volume B ≠ ∞

def Strip.area (S : Strip) := (clockMeasure.prod (volume : Measure ℝ)).restrict (S.T ×ˢ S.B)

instance strip_finite (S : Strip) : IsFiniteMeasure S.area := by
  constructor
  rw [Strip.area, Measure.restrict_apply_univ, Measure.prod_prod]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top S.fT S.fB)

theorem strip_le (S : Strip) : S.area ≤ clockMeasure.prod volume := Measure.restrict_le_self

def clearMarks (D : Stable.MarkedPRM a P F) (S : Strip) (k : ℕ) :=
  quiet D (largeWindow a S.mT S.mB S.fT S.fB k)

theorem clear_tail (D : Stable.MarkedPRM a P F) (S : Strip) :
    Tendsto (fun k => P (clearMarks D S k)ᶜ) atTop (𝓝 0) := by
  refine quiet_tail D (largeWindow a S.mT S.mB S.fT S.fB) ?_ ?_
  · intro i j hij z hz
    exact ⟨hz.1,hz.2.1,lt_of_le_of_lt (show (i:ℝ)+1 ≤ (j:ℝ)+1 by gcongr) hz.2.2⟩
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨k,hk⟩ := exists_nat_gt z.2.2
    have hh : (k:ℝ)+1 < z.2.2 := (Set.mem_iInter.mp hz k).2.2
    linarith

/-- One cutoff K=k+1. This witness is for integrands, not for the desired
terminal convergence. Both reads use the very same unconditioned marked D. -/
structure CutRead (D : Stable.MarkedPRM a P F) (S : Strip) (μ : Measure ℝ)
    (t : ℝ) (X : Grids Ω) (U : Ω → FiniteMeasure ℝ) (k : ℕ) where
  f : ℝ≥0 → Ω → ℝ → ℝ
  u : ℕ → ℝ≥0 → Ω → ℝ → ℝ
  pred : PredictableField F f
  sq : MemLp (plain f) 2 (baseMeasure P)
  predn : ∀ n, PredictableField F (u n)
  sqn : ∀ n, MemLp (plain (u n)) 2 (baseMeasure P)
  energy : Tendsto (fun n => ∫ z, (plain (u n) z - plain f z)^2 ∂baseMeasure P)
    atTop (𝓝 0)
  grid : ∀ n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (terminal X n ω) = factor (n+2) t μ g +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (grid_meas (n+1) t g) (grid_bound (n+1) t g) (predn (n+1)) (sqn (n+1)) ω
  line : ∀ (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (U ω) = (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂μ) +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (line_meas t g) (line_bound t g) pred sq ω

variable {D : Stable.MarkedPRM a P F} {S : Strip} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {t : ℝ} {X Y : Grids Ω} {U V : Ω → FiniteMeasure ℝ}

set_option maxHeartbeats 700000 in
theorem stable_pair (ht : 0 < t) (h : ∀ k, Nonempty (CutRead D S μ t X U k))
    (g : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun n ω => observe g (terminal X n ω)) atTop
      (fun ω => observe g (U ω)) := by
  refine local_approx (clear_tail D S) ?_
  intro k
  obtain ⟨R⟩ := h k
  have hk : 0 < (k:ℝ)+1 := by positivity
  let A (n : ℕ) (ω : Ω) := factor (n+2) t μ g +
    compensated D hk (strip_le S) (grid_meas (n+1) t g) (grid_bound (n+1) t g)
      (R.predn (n+1)) (R.sqn (n+1)) ω
  let B (ω : Ω) := (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂μ) +
    compensated D hk (strip_le S) (line_meas t g) (line_bound t g) R.pred R.sq ω
  refine ⟨A,B,?_,fun n => R.grid n g,R.line g⟩
  exact deterministic_plus ((factor_limit μ ht g).comp (tendsto_add_atTop_nat 2))
    ((compensated_limit D hk (strip_le S) t g R.pred R.sq R.predn R.sqn R.energy).comp
      (tendsto_add_atTop_nat 1)) (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)

theorem stable_joint {ι : Type*} [Countable ι] {μ₀ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ₀ i)] {Z : ι → Grids Ω} {N : ι → Ω → FiniteMeasure ℝ}
    (ht : 0 < t) (h : ∀ i k, Nonempty (CutRead D S (μ₀ i) t (Z i) (N i) k))
    (hm : ∀ i n, Measurable (Z i n))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E}
    (hc : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (fun i => terminal (Z i) n ω)) atTop
      (fun ω => ψ (fun i => N i ω)) := by
  refine joint_weak_in_probability
    (M := fun n ω i => terminal (Z i) n ω) (N := fun ω i => N i ω)
    (fun i j => stable_pair ht (h i) (probe j)) hc ?_
  intro n
  have hme : Measurable (fun ω i => Z i n ω) := Measurable.of_eval fun i => hm i n
  have hd : Continuous (fun z : ι → sites (n+2) → ℝ =>
      ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (z i))) :=
    hc.comp (continuous_pi fun i => (continuous_cell _).comp (continuous_apply i))
  exact (hd.comp_stronglyMeasurable hme.stronglyMeasurable).aestronglyMeasurable

theorem stable_continuum (μ₀ ν : FiniteMeasure ℝ) (ht : 0 < t)
    (hx : ∀ k, Nonempty (CutRead D S (μ₀+ν : FiniteMeasure ℝ) t X U k))
    (hy : ∀ k, Nonempty (CutRead D S μ₀ t Y V k))
    (hm : ∀ k, Measurable (Y k))
    (ho : ∀ k, ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y k ω i) ∧ Y k ω ≤ X k ω)
    (hs : ∀ k, CellSign P ν t (X k) (Y k))
    (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (hi : ∀ k, Integrable (fun ω => increment g (terminal X k ω) (terminal Y k ω)) P)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U ω) (V ω) * ψ (V ω)) P ∧
    (∫ ω, increment g (U ω) (V ω) * ψ (V ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν.toMeasure) * ∫ ω, ψ (V ω) ∂P :=
  continuum_of_cells ν.toMeasure ht
    (fun j => stable_pair ht hx (probe j)) (fun j => stable_pair ht hy (probe j))
    hm ho hs g hg hi ψ hp hd

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.local_approx
#print axioms Unified.Theory12.DC30.local_approx
#check Unified.Theory12.DC30.clear_tail
#print axioms Unified.Theory12.DC30.clear_tail
#check Unified.Theory12.DC30.stable_pair
#print axioms Unified.Theory12.DC30.stable_pair
#check Unified.Theory12.DC30.stable_joint
#print axioms Unified.Theory12.DC30.stable_joint
#check Unified.Theory12.DC30.stable_continuum
#print axioms Unified.Theory12.DC30.stable_continuum
