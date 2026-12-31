import Unified.ResolveKernelBase

/-! Countable trajectory observations and measurable reconstruction.
The path space has its coordinate σ-algebra. Reconstruction uses only
the Laplace coordinates of finite measures and right continuity. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace Unified.Couple

abbrev Track := ℕ → Resolve.Decode.Box

def encodePath (p : ℝ≥0 → FiniteMeasure ℝ) : Track :=
  fun i => Resolve.code (p (denseSeq ℝ≥0 i))

private theorem right_indices (t : ℝ≥0) :
    ∃ a : ℕ → ℕ, Tendsto (fun n => denseSeq ℝ≥0 (a n)) atTop (𝓝[>] t) := by
  have hex (n : ℕ) : ∃ i, denseSeq ℝ≥0 i ∈ Ioo t (t + 1 / ((n:ℝ≥0)+1)) :=
    (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  choose a ha using hex
  refine ⟨a,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (ha n).1⟩⟩
  have ht : Tendsto (fun n : ℕ => t + 1 / ((n:ℝ≥0)+1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (ha n).1.le) (fun n => (ha n).2.le)

theorem encodePath_inj {p q : ℝ≥0 → FiniteMeasure ℝ} (hp : IsCadlag p) (hq : IsCadlag q)
    (he : encodePath p = encodePath q) : p = q := by
  funext t
  obtain ⟨a,ha⟩ := right_indices t
  exact tendsto_nhds_unique ((hp.isRightContinuous t).tendsto.comp ha)
    (((hq.isRightContinuous t).tendsto.comp ha).congr fun n =>
      Resolve.Decode.code_inj (congrFun he.symm (a n)))

theorem measurable_encodePath : Measurable encodePath :=
  measurable_pi_iff.mpr fun i => Resolve.measurable_code.comp (measurable_pi_apply (denseSeq ℝ≥0 i))

variable {E : Type*} [MeasurableSpace E]

theorem measurable_track {Z : Paths.Process E} (hz : ∀ t, Measurable (Z t)) :
    Measurable (fun e => encodePath (fun t => Z t e)) :=
  measurable_pi_iff.mpr fun i => Resolve.measurable_code.comp (hz (denseSeq ℝ≥0 i))

private theorem continuous_code : Continuous Resolve.code := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun μ : FiniteMeasure ℝ => Gaussian.pair μ (Resolve.probe i)) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (Resolve.probe i)
  exact (Real.continuous_exp.comp hc.neg).subtype_mk _

/-- Recover every time coordinate from limits on the right, keeping the
original measurable structure of finite measures. -/
theorem measurable_of_track {k : E → ℝ≥0 → FiniteMeasure ℝ}
    (hc : ∀ e, IsCadlag (k e)) (hm : Measurable (fun e => encodePath (k e))) :
    Measurable k := by
  apply measurable_pi_iff.mpr
  intro t
  obtain ⟨a,ha⟩ := right_indices t
  apply Resolve.measurable_of_code
  have hm' (n : ℕ) : Measurable (fun e => encodePath (k e) (a n)) :=
    (measurable_pi_apply _).comp hm
  apply measurable_of_tendsto_metrizable hm'
  exact tendsto_pi_nhds.mpr fun e =>
    (continuous_code.tendsto _).comp (((hc e).isRightContinuous t).tendsto.comp ha)

/-- A full measurable domain suffices. The exceptional set is covered by a
measurable null set before choosing the zero path on it. -/
theorem reconstruct_path {L : Measure E} {g : E → Track} (hg : Measurable g)
    (h : ∀ᵐ e ∂L, ∃ p : ℝ≥0 → FiniteMeasure ℝ, IsCadlag p ∧ encodePath p = g e) :
    ∃ k : E → (ℝ≥0 → FiniteMeasure ℝ), Measurable k ∧ (∀ e, IsCadlag (k e)) ∧
      ∀ᵐ e ∂L, encodePath (k e) = g e := by
  classical
  obtain ⟨S,hs,hS,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let zeroPath := fun _ : ℝ≥0 => (0 : FiniteMeasure ℝ)
  let G := S.piecewise (fun _ => encodePath zeroPath) g
  have hm : Measurable G := Measurable.piecewise hS measurable_const hg
  have he (e : E) : ∃ p : ℝ≥0 → FiniteMeasure ℝ, IsCadlag p ∧ encodePath p = G e := by
    by_cases hmem : e ∈ S
    · exact ⟨zeroPath,continuous_const.isCadlag,by simp [G,hmem]⟩
    rw [show G e = g e from piecewise_eq_of_notMem _ _ _ hmem]
    exact of_not_not (fun hn => hmem (hs hn))
  choose k hk heq using he
  refine ⟨k,measurable_of_track hk (by simp_rw [heq]; exact hm),hk,?_⟩
  filter_upwards [show ∀ᵐ e ∂L, e ∉ S by simpa [ae_iff] using h0] with e hmem
  exact (heq e).trans (piecewise_eq_of_notMem _ _ _ hmem)

end Unified.Couple
