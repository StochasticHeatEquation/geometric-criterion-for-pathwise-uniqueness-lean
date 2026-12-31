import Unified.Local16.HilbertDoob

/-! Uniform maximal tail bound for elementary Hilbert inputs under
the terminal law. The energy is computed against the original intensity. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]
  [CompleteSpace E]

omit [CompleteSpace E] in
theorem hilbert_paths (w : ι → Test a F) (v : ι → E) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let J := fun t ω => ∑ i, (w i).noise D (c.kernel l u) t ω • v i
    ∀ᵐ ω ∂Q, IsCadlag (fun t => J t ω) := by
  classical
  intro Q J
  apply (c.law_ae D hl hu hb T).mpr
  filter_upwards [ae_all_iff.mpr (fun i => D.version (w i).A)] with ω hw
  have hc (i) : IsCadlag (fun t => (w i).noise D (c.kernel l u) t ω) :=
    (cadlag_cumulative (MarkedPRM.finite_section (w i).A (w i).pred (w i).bound (w i).supp ω
      ((hw i).trans_ne (ENNReal.natCast_ne_top _)))).sub
        ((w i).charge_continuous (c.kernel_pred l hu) (c.kernel_le hb) ω).isCadlag
  have hs (S : Finset ι) : IsCadlag
      (fun t => ∑ i ∈ S, (w i).noise D (c.kernel l u) t ω • v i) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact IsCadlag.const
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hc i).continuous_comp (continuous_id.smul (continuous_const (y := v i)))).add ih
  exact hs Finset.univ

theorem hilbert_max (w : ι → Test a F) (v : ι → E)
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    let Q := c.law D hl hu hb T
    let J := fun t ω => ∑ i, (w i).noise D (c.kernel l u) t ω • v i
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      ENNReal.ofReal (3/2 * ∫ ω, ∫ p in before T \ before 0,
        ‖Test.elementary w v (ω,p)‖^2 ∂intensity a ∂Q) / ENNReal.ofReal ε ^ 2 := by
  intro Q J
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  obtain ⟨hm,_,hz⟩ := c.hilbert_martingale D hl hu hb w v T
  have hz' : ∀ᵐ ω ∂Q, J 0 ω = 0 := by simpa [J] using hz
  obtain ⟨hi,_,he⟩ := c.hilbert_rate D hl hu hb w v h (show 0 ≤ T from bot_le) le_rfl
    (MeasurableSet.univ (α := Ω))
  simp only [integrableOn_univ,setIntegral_univ,sub_smul,Finset.sum_sub_distrib] at he hi
  have heq : (fun ω => ‖J T ω - J 0 ω‖^2) =ᵐ[Q] (fun ω => ‖J T ω‖^2) := by
    filter_upwards [hz'] with ω hw
    rw [hw,sub_zero]
  refine (hilbert_doob (J := J) (T := T) hm (c.hilbert_paths D hl hu hb w v T)
    (hi.congr heq) hε).trans (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _)
  rw [← integral_congr_ae heq]
  exact he

end Unified.Local16.Control
