import Unified.Theory05.WalshClip

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}


variable [IsProbabilityMeasure P] {Z Y : ℝ≥0 → Ω → ℝ}


theorem PairLocal.true_of_square (h : PairLocal Z Y F P)
    (had : StronglyAdapted F Z) (hz : Z 0 = fun _ => 1) (hy : Y 0 = fun _ => 1)
    (hp : ∀ t ω, 0 ≤ Z t ω) (hq : ∀ t ω, 0 ≤ Y t ω)
    {C : ℝ} (hc : 0 < C) (hb : ∀ t ω, Z t ω ^ 2 ≤ C * Y t ω) :
    Martingale Z F P ∧ ∀ t, Integrable (fun ω => Z t ω ^ 2) P ∧
      (∫ ω, Z t ω ^ 2 ∂P) ≤ C := by
  obtain ⟨τ,hτ,hm⟩ := h
  let U (t : ℝ≥0) (n : ℕ) := stoppedProcess Z (τ n) t
  let V (t : ℝ≥0) (n : ℕ) := stoppedProcess Y (τ n) t
  have hu (t n) : Integrable (U t n) P := (hm n).1.integrable t
  have hv (t n) : Integrable (V t n) P := (hm n).2.integrable t
  have lu (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun n => stoppedProcess X (τ n) t ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le hn.le).symm
  have hu0 (t n ω) : 0 ≤ U t n ω := hp _ _
  have hv0 (t n ω) : 0 ≤ V t n ω := hq _ _
  have hi (t) := (integrable_limit (hu t) (hu0 t) (fun n =>
    stopped_mass (hm n).1 hz t) (lu Z t)).1
  have hj (t) := integrable_limit (hv t) (hv0 t) (fun n =>
    stopped_mass (hm n).2 hy t) (lu Y t)
  refine ⟨⟨had,?_⟩,?_⟩
  · intro s t hst
    refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
      (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
    intro A ha _
    have aux (r q : ℝ≥0) (heq : ∀ n, (∫ ω in A, U r n ω ∂P) = ∫ ω in A, U q n ω ∂P) :
        (∫ ω in A, Z r ω ∂P) ≤ ∫ ω in A, Z q ω ∂P := by
      refine le_of_forall_pos_le_add fun ε he => ?_
      have hlim (u) := clip_limit (hu u) (hu0 u) (hi u) (hp u) (lu Z u)
        (div_nonneg hc.le he.le) A
      apply le_of_tendsto_of_tendsto' (hlim r) ((hlim q).add tendsto_const_nhds)
      intro n
      refine le_trans (integral_mono ((hu r n).inf ((hi r).add
        (integrable_const (C/ε)))).integrableOn (hu r n).integrableOn (fun _ => min_le_left ..)) ?_
      rw [heq n]
      exact clip_le (hu q n) (hv q n) (hi q) (hv0 q n) (hp q)
        (stopped_mass (hm n).2 hy q) hc he (fun ω => hb _ ω) A
    exact le_antisymm (aux s t (fun n => (hm n).1.setIntegral_eq hst ha))
      (aux t s (fun n => ((hm n).1.setIntegral_eq hst ha).symm))
  · intro t
    have hupp := (hj t).1.const_mul C
    have hi2 : Integrable (fun ω => Z t ω ^ 2) P := by
      refine hupp.mono' ((hi t).aemeasurable.pow_const 2).aestronglyMeasurable ?_
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb _ _
    refine ⟨hi2,(integral_mono hi2 hupp (hb t)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_of_le_one_right hc.le (hj t).2

#print axioms PairLocal.true_of_square
end Theory05.Walsh
