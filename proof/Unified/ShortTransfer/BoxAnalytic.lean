import Unified.ShortTransfer.BoxRatio
import K3Physical
import Unified.Local18.Truncation
import Unified.Local18.FocusMean
import Unified.Local16.RegBoundsActual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def truncateStart (μ : State) (M : ℝ) : State := μ.restrict (Icc (-M) M)
def discardedStart (μ : State) (M : ℝ) : State := μ.restrict (Icc (-M) M)ᶜ

theorem truncate_le (μ : State) (M : ℝ) :
    (truncateStart μ M).toMeasure ≤ μ.toMeasure := Measure.restrict_le_self

theorem truncate_support (μ : State) (M : ℝ) :
    truncateStart μ M (Icc (-M) M)ᶜ = 0 := by
  rw [truncateStart,FiniteMeasure.restrict_apply _ _ measurableSet_Icc.compl,
    compl_inter_self]
  simp

theorem truncate_split (μ : State) (M : ℝ) :
    truncateStart μ M + discardedStart μ M = μ := by
  apply Subtype.ext
  exact Measure.restrict_add_restrict_compl measurableSet_Icc

theorem heatMoment_int (μ : State) {s : ℝ} (hs : 0 < s) :
    Integrable (heatKernel s) μ.toMeasure :=
  Unified.Local18.kernel_integrable μ hs

theorem heatMoment_mono {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure)
    {s : ℝ} (hs : 0 < s) : heatMoment μ s ≤ heatMoment ν s :=
  integral_mono_measure h (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (heatMoment_int ν hs)

theorem truncate_moment (μ : State) (M : ℝ) {s : ℝ} (hs : 0 < s) :
    heatMoment (truncateStart μ M) s + heatMoment (discardedStart μ M) s =
      heatMoment μ s := by
  conv_rhs => rw [← truncate_split μ M]
  unfold heatMoment
  rw [FiniteMeasure.toMeasure_add,integral_add_measure
    (heatMoment_int (truncateStart μ M) hs) (heatMoment_int (discardedStart μ M) hs)]

theorem discarded_moment_bound {s η M : ℝ} (hs : 0 < s) (hη : 0 ≤ η)
    (hM : ∀ y : ℝ, M ≤ |y| → heatKernel s y ≤ η*heatKernel 128 y)
    (μ : State) : heatMoment (discardedStart μ M) s ≤ η * heatMoment μ 128 := by
  have h128 : (0:ℝ) < 128 := by norm_num
  have cut : heatMoment (discardedStart μ M) 128 ≤ heatMoment μ 128 :=
    heatMoment_mono Measure.restrict_le_self h128
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cut hη)
  unfold heatMoment
  rw [← integral_const_mul]
  refine integral_mono_ae (heatMoment_int _ hs) ((heatMoment_int _ h128).const_mul _) ?_
  have mem : ∀ᵐ y ∂(discardedStart μ M).toMeasure, y ∈ (Icc (-M) M)ᶜ :=
    ae_restrict_mem measurableSet_Icc.compl
  filter_upwards [mem] with y hy
  exact hM y (le_of_not_ge fun hy' => hy (abs_le.mp hy'))

/-- One R works for every start in K_L and simultaneously pays for
the first-coordinate loss and the later wide-coordinate increment. -/
theorem uniform_truncate {L ε b r k : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∀ μ ∈ box L, truncateStart μ M ∈ starts L M ∧
      b^(-k)*heatMoment (discardedStart μ M) (1+127*b) ≤ 4*ε*b^r := by
  let η₁ := (2*L*L)⁻¹
  let η₂ := (4*ε*b^r)/(b^(-k)*L)
  have p1 : 0 < η₁ := by unfold η₁; positivity
  have bp : 0 < b := hb.1
  have bk : 0 < b^(-k) := Real.rpow_pos_of_pos bp _
  have br : 0 < b^r := Real.rpow_pos_of_pos bp _
  have p2 : 0 < η₂ := by unfold η₂; positivity
  obtain ⟨R,hR,ratio1⟩ := heat_ratio_tail (s:=1) (η:=η₁) zero_lt_one (by norm_num) p1
  have hs : 0 < 1+127*b := by linarith [hb.1]
  have hs' : 1+127*b < (128:ℝ) := by linarith [hb.2]
  obtain ⟨S,hS,ratio2⟩ := heat_ratio_tail hs hs' p2
  let M := max R S
  refine ⟨M,hR.trans_le (le_max_left R S),fun μ hμ => ?_⟩
  have loss1 := discarded_moment_bound zero_lt_one p1.le
    (fun y hy => ratio1 y ((le_max_left R S).trans hy)) μ
  have loss2 := discarded_moment_bound hs p2.le
    (fun y hy => ratio2 y ((le_max_right R S).trans hy)) μ
  have d1 : heatMoment (discardedStart μ M) 1 ≤ (2*L)⁻¹ := by
    refine (loss1.trans (mul_le_mul_of_nonneg_left hμ.2 p1.le)).trans_eq ?_
    unfold η₁
    field_simp
  have hfirst : (2*L)⁻¹ ≤ heatMoment (truncateStart μ M) 1 := by
    have hs := truncate_moment μ M zero_lt_one
    have he : L⁻¹ = 2*(2*L)⁻¹ := by field_simp
    linarith only [hμ.1,d1,hs,he]
  have hwide := heatMoment_mono (truncate_le μ M) (by norm_num : (0:ℝ) < 128)
  refine ⟨⟨⟨hfirst,hwide.trans (hμ.2.trans (by linarith))⟩,truncate_support μ M⟩,?_⟩
  refine (mul_le_mul_of_nonneg_left
    (loss2.trans (mul_le_mul_of_nonneg_left hμ.2 p2.le))
    (Real.rpow_nonneg hb.1.le _)).trans_eq ?_
  unfold η₂
  field_simp [bk.ne',hL.ne']
  <;> ring

/-- Actual expected zoomed heat probe, using the certified heat mean
of the same SchemePath and the exact physical zoom. -/
theorem zoom_probe_mean {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ b D : ℝ} {d : Unified.Local16.ClockRoot.Driver P F a}
    {c : SHEClosed.Conditional.Scheme a} {μ : State} {X : Unified.Paths.Process Ω}
    {u : Unified.Paths.Field Ω}
    (q : Unified.Local16.SchemePath d c γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1)
    (hD : 0 < D) (k : ℝ) :
    Integrable (fun ω => heatMoment (zoomState (X (1-b).toNNReal ω) b k 0) D) P ∧
    (∫ ω, heatMoment (zoomState (X (1-b).toNNReal ω) b k 0) D ∂P) =
      b^(-k)*heatMoment μ (1+(D-1)*b) := by
  have h := (Unified.Local16.regularized_bounds q (le_refl μ.mass)).1.heat.law
  exact ⟨Unified.Local18.focus_full h hb hD k |>.1,
    Unified.Local18.focus_drift h hb hD k⟩

theorem zoom_probe_order {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure)
    {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (k : ℝ) :
    heatMoment (zoomState μ b k 0) D ≤ heatMoment (zoomState ν b k 0) D := by
  rw [zoom_moment μ hb hD k,zoom_moment ν hb hD k]
  exact mul_le_mul_of_nonneg_left (heatMoment_mono h (mul_pos hb hD))
    (Real.rpow_nonneg hb.le _)

#print axioms uniform_truncate
#print axioms zoom_probe_mean
#print axioms zoom_probe_order
end SHEUnified.K3.Physical
