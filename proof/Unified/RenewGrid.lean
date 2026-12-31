import Unified.MildShift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {τ : Ω → ℝ≥0}
private def step (n k : ℕ) : ℝ≥0 := (k:ℝ≥0) / (n+1)
def up (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) := step n ⌈τ ω * (n+1)⌉₊
omit m in
theorem up_count (τ : Ω → ℝ≥0) (n : ℕ) : (range (up τ n)).Countable :=
  (countable_range (step n)).mono (by rintro _ ⟨ω,rfl⟩; exact ⟨_,rfl⟩)
omit m in
theorem up_lo (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : τ ω ≤ up τ n ω :=
  (le_div_iff₀ (by positivity : (0:ℝ≥0) < n+1)).mpr (Nat.le_ceil _)
omit m in
theorem up_hi (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : up τ n ω ≤ τ ω + 1 / (n+1) := by
  have hp : (0:ℝ≥0) < n+1 := by positivity
  unfold up step
  conv => rhs; lhs; rw [← mul_div_cancel_right₀ (τ ω) hp.ne']
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le
omit m in
theorem up_limit (τ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun n => up τ n ω) atTop (𝓝 (τ ω)) := by
  have ht : Tendsto (fun n : ℕ => τ ω + 1 / (n+1)) atTop (𝓝 (τ ω)) := by
    simpa using (tendsto_const_nhds (x := τ ω)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => up_lo τ n ω) (fun n => up_hi τ n ω)

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
include hτ in
theorem up_stop (n : ℕ) : IsStoppingTime F (fun ω => (up τ n ω : WithTop ℝ≥0)) := by
  intro t
  have hp : (0:ℝ≥0) < n+1 := by positivity
  have he : {ω | (up τ n ω : WithTop ℝ≥0) ≤ ↑t} =
      ⋃ k : ℕ, ⋃ (_ : step n k ≤ t), {ω | (τ ω : WithTop ℝ≥0) ≤ ↑(step n k)} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe,mem_iUnion]
    refine ⟨fun ht => ⟨_,ht,up_lo τ n ω⟩,?_⟩
    rintro ⟨k,hk,hw⟩
    refine le_trans ?_ hk
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le.mpr
      ((le_div_iff₀ hp).mp hw))) hp.le
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => F.mono hk _ (hτ _)

theorem up_le_filtration (n : ℕ) (s : ℝ≥0) : filtration hτ s ≤ filtration (up_stop hτ n) s :=
  (stopping hτ s).measurableSpace_mono (stopping (up_stop hτ n) s)
    fun ω => WithTop.coe_le_coe.mpr (add_le_add_left (up_lo τ n ω) s)


theorem past_limit [F.IsRightContinuous] [F.IsComplete P] (s : ℝ≥0)
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {Y : Ω → E} {X : ℕ → Ω → E}
    (hx : ∀ n, Measurable[filtration (up_stop hτ n) s] (X n))
    (ht : TendstoInMeasure P X atTop Y) : Measurable[filtration hτ s] Y := by
  obtain ⟨k,hk,hlim⟩ := ht.exists_seq_tendsto_ae
  intro A hA
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun u =>
    MeasurableSpace.measurableSet_iInf.mpr fun hu => ?_
  have he : ∀ᶠ n in atTop, filtration (up_stop hτ (k n)) s ≤ filtration hτ u := by
    have ht' : Tendsto (fun n => 1 / ((k n:ℝ≥0)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
    filter_upwards [ht'.eventually (gt_mem_nhds (tsub_pos_of_lt hu))] with n hn
    refine (stopping (up_stop hτ (k n)) s).measurableSpace_mono (stopping hτ u) fun ω =>
      WithTop.coe_le_coe.mpr ?_
    refine (add_le_add_left (up_hi τ (k n) ω) s).trans ?_
    rw [add_assoc]
    exact add_le_add_right (by rw [add_comm]; exact (le_tsub_iff_left hu.le).mp hn.le) _
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let G := {ω | Tendsto (fun n => X (k n) ω) atTop (𝓝 (Y ω))}
  have hG : MeasurableSet[filtration hτ u] G :=
    (Filtration.IsComplete.measurableSet_of_null (μ:=P)
      (show P Gᶜ = 0 from mem_ae_iff.mp hlim) u).of_compl
  have hy : Measurable[filtration hτ u] (G.indicator Y) := by
    let : MeasurableSpace Ω := filtration hτ u
    refine measurable_of_tendsto_metrizable
      (f:=fun n => G.indicator (X (k (n+N))))
      (fun n => ((hx _).mono (hN _ (Nat.le_add_left _ _)) le_rfl).indicator hG)
      (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases hw : ω ∈ G
    · simp only [indicator_of_mem hw]
      exact (show Tendsto (fun n => X (k n) ω) atTop (𝓝 (Y ω)) from hw).comp (tendsto_add_atTop_nat N)
    simp only [indicator_of_notMem hw]
    exact tendsto_const_nhds
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hy hA)
  filter_upwards [hlim] with ω hw
  simp only [mem_preimage, indicator_of_mem (show ω ∈ G from hw)]
end Unified.Shift
