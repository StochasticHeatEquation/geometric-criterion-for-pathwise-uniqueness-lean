import Actual.EndpointLimit
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {γ x : ℝ} {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}

theorem gaussian_trace (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) (x : ℝ) :
    ∃ M, Trace P F μ X T x M ∧
      ∃ (hp : PredictableField F (probe u γ T x T))
        (hi : LocallySquareIntegrable P (probe u γ T x T)),
        ∀ᵐ ω ∂P, ∀ s, M s ω = Real.sqrt 2 * localIntegral W hp hi s ω := by
  have he := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht x
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have hf := (ae_lt_top (hp.clock 2 0 T) he).mono fun _ hw => hw.ne
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,j⟩ := Tail.walsh_exists b W hp hf
  have hj := j.scalarize 1
  rw [probe_window] at hj
  obtain ⟨hp',hi',hs⟩ := hj
  have hj' : ∀ᵐ ω ∂P, ∀ s, M s ω = Real.sqrt 2 * localIntegral W hp' hi' s ω := by
    simpa only [Real.inner_apply,mul_one,one_mul] using hs
  refine ⟨M,⟨j.1,fun ω => (j.2.1 ω).isCadlag,j.zero.mono (fun _ hz => hz 0 le_rfl),
    peak_finite (by norm_num) j.1 (fun ω => (j.2.1 ω).isCadlag) hp he
      (white_windows j le_rfl) (whiteC_ne _),
    ae_of_all _ fun ω => (j.2.1 ω).continuousWithinAt,?_⟩,hp',hi',hj'⟩
  intro s hst
  obtain ⟨J,op,ho⟩ := h.operator s
  obtain ⟨p,k,hk⟩ := ho _ (MildKernel.good_onTime (NNReal.coe_lt_coe.mpr hst) x)
  have hl := white_local W p hp' k hi' (isStoppingTime_const F s) (by
    intro r ω y hr hr'
    have hrs : r ≤ s := WithTop.coe_le_coe.mp hr'
    simp only [probe,Gaussian.integrand,onTime,indicator_of_mem (show r ∈ Ioc 0 s from ⟨hr,hrs⟩),
      indicator_of_mem (show r ∈ Ioc 0 T from ⟨hr,hrs.trans hst.le⟩)]) s
  filter_upwards [op.smoothed h.paths.cadlag h.paths.initial (NNReal.coe_lt_coe.mpr hst) x,
    hk,hj',hl] with ω hw hw' hω heq
  rw [back,hw,hw',hω,heq le_rfl]

open Unified.Stable

theorem stop_jump {g : Ω × Point → ℝ} (hi : Compensated D g M) (s : ℝ≥0) :
    Compensated D (fun z => if z.2.1 ≤ s then g z else 0) (fun t => M (min s t)) := by
  have h := hi.sub (hi.after s)
  convert h using 1
  · ext z
    rcases le_or_gt z.2.1 s with hz|hz
    · simp [futureSet,hz,not_lt.mpr hz]
    · simp [futureSet,hz,not_le.mpr hz]
  · ext t ω
    simp

theorem jump_no_fixed {g : Ω × Point → ℝ} (hi : Compensated D g M)
    (hc : ∀ ω, IsCadlag (fun s => M s ω)) (ht : 0 < T) (hz : ∀ z, T ≤ z.2.1 → g z = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun s => M s ω) (𝓝[<] T) (𝓝 (M T ω)) := by
  obtain ⟨s,hs,hl⟩ := approach ht
  have hm := Compensated.dominated (fun n => stop_jump hi (s n)) hi hi.localCost
    (fun n z => by split <;> simp) (fun z => by
      rcases lt_or_ge z.2.1 T with h|h
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_nhdsWithin_iff.mp hl).1.eventually (lt_mem_nhds h)] with n hn
        exact (ite_eq_left (le_of_lt hn)).symm
      · simp [hz z h]) T
  obtain ⟨k,hk,ha⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [ha] with ω hw
  obtain ⟨l,hh⟩ := (hc ω).tendsto_nhdsLT T
  have he : l = M T ω := tendsto_nhds_unique (hh.comp (hl.comp hk.tendsto_atTop)) (by
    simpa only [min_eq_left (hs _).le,Function.comp_apply] using! hw)
  exact he ▸ hh

theorem stable_trace (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) (x : ℝ) :
    ∃ M, Trace P F μ X T x M ∧ Compensated D (timeMarkField γ u (terminal T x)) M := by
  have he := terminal_clock h.paths α.property.1 α.property.2.le h.admissible.1 h.admissible.2
    (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) ht x
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have hf := (ae_lt_top (hp.clock α.val 0 T) he).mono fun _ hw => hw.ne
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  obtain ⟨M,j⟩ := Tail.jump_exists b D hp MeasurableSet.univ hf
  have hj := j.scalarize hp MeasurableSet.univ hf 1
  rw [probe_mark] at hj
  have hi : Compensated D (timeMarkField γ u (terminal T x)) M := by
    simpa only [Real.inner_apply,mul_one,one_mul] using! hj
  have hz (z : Ω × Point) (hzt : T ≤ z.2.1) : timeMarkField γ u (terminal T x) z = 0 := by
    by_cases hm : z.2.1 ∈ Ioc 0 T
    · have heq := le_antisymm hm.2 hzt
      simp [timeMarkField,terminal,onTime,heq,ht,MildKernel.φ,heatKernel]
    · simp [timeMarkField,terminal,onTime,hm]
  refine ⟨M,⟨j.1,j.2.1,initial_jump hi,peak_finite α.property.1 j.1 j.2.1 hp he
    (jump_windows j hp MeasurableSet.univ le_rfl α.property.1) (jumpC_ne _ _),
    jump_no_fixed hi j.2.1 ht hz,?_⟩,hi⟩
  intro s hst
  obtain ⟨J,op,ho⟩ := h.operator s
  obtain ⟨I,hI,hJ⟩ := ho _ (MildKernel.good_onTime (NNReal.coe_lt_coe.mpr hst) x)
  have heq : (fun z : Ω × Point => if z.2.1 ≤ s then timeMarkField γ u (terminal T x) z else 0) =
      timeMarkField γ u (onTime s (MildKernel.φ T x)) := by
    ext z
    by_cases hs : z.2.1 ≤ s
    · simp [timeMarkField,terminal,onTime,indicator,hs,hs.trans hst.le]
    · simp [timeMarkField,onTime,indicator,hs]
  have hs := stop_jump hi s
  rw [heq] at hs
  filter_upwards [op.smoothed h.paths.cadlag h.paths.initial (NNReal.coe_lt_coe.mpr hst) x,
    hJ,hI.unique hs] with ω hw hw' hω
  rw [back,hw,hw',hω,min_self]

end SHEClosed.Actual
