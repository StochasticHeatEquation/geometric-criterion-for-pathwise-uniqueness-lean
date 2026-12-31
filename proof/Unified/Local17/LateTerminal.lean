import Unified.Local17.LatePhysical

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical


universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b M C D r : ℝ} {F : Filtration ℕ m}

theorem centered_terminal
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k)
    (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    {U : Set FM} (hu : MeasurableSet U) (n : ℕ) (x : ℝ)
    {H : Set Ω} (readout : H =ᵐ[p] (fun ω => focus (b^n) k x (X 1 ω)) ⁻¹' U)
    {A : Set Ω} (ha : MeasurableSet[F n] A) :
    p (A ∩ H) = ∫⁻ ω in A, K 1 (levels k b X x n ω) U ∂p := by
  rw [past] at ha
  have h := pow_pos hb.1 n
  have ht : (1-b^n).toNNReal + (b^n).toNNReal = 1 := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr (pow_le_one₀ hb.1.le hb.2.le)) h.le,
      sub_add_cancel, Real.toNNReal_one]
  have e := focused_transition ad tr _ (b^n).toNNReal (b^n) k x ha
    (f:=U.indicator 1) (measurable_const.indicator hu)
  rw [ht] at e
  refine Eq.trans ?_ (e.trans (lintegral_congr fun ω => ?_))
  · let g := fun ω => focus (b^n) k x (X 1 ω)
    have mg : Measurable g := (focus_meas _ _ _).comp ad.measurable
    have hh : A ∩ H =ᵐ[p] A ∩ (g ⁻¹' U) := by
      filter_upwards [readout] with ω hw
      exact and_congr Iff.rfl hw
    rw [measure_congr hh,inter_comm,← Measure.restrict_apply (mg hu),← lintegral_indicator_one (mg hu)]
    apply lintegral_congr
    intro ω
    by_cases hω : g ω ∈ U
    · exact (indicator_of_mem (show ω ∈ g ⁻¹' U from hω) _).trans (indicator_of_mem hω (1 : FM → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (show ω ∉ g ⁻¹' U from hω) _).trans (indicator_of_notMem hω (1 : FM → ℝ≥0∞)).symm
  · rw [lintegral_indicator_one hu,sc _ _ _ h h.le le_rfl,div_self h.ne',Real.toNNReal_one]
    rfl

theorem centered_visits [IsProbabilityMeasure p]
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k)
    (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    (initial : ∀ᵐ ω ∂p, X 0 ω = Cover11.translated 0)
    (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    {U : Set FM} (hu : MeasurableSet U) {S : Ω → Set ℝ}
    (readout : ∀ n j, Cover11.hit S (Cover11.window b n j) =ᵐ[p]
      (fun ω => focus (b^n) k (Cover11.center b n j) (X 1 ω)) ⁻¹' U)
    (upper : ∀ μ, K 1 μ U ≤ ENNReal.ofReal (D * lateV μ)) :
    ∀ᵐ ω ∂p, ω ∈ Cover11.hit S (Icc (-1) 1) →
      ∃ᶠ i in atTop, qualifies b M (levels k b X) i ω := by
  refine late_visits hb law hm hc hd hr off hg
    (F:=F) (fun n j => centered_chain hb sc ad tr past initial (Cover11.center b n j)) ?_
  intro n j A ha
  rw [centered_terminal hb sc ad tr past hu n _ (readout n j) ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ENNReal.ofReal_mul hd]
  exact upper _

end Unified.Local17.Physical

#check Unified.Local17.Physical.centered_terminal
#print axioms Unified.Local17.Physical.centered_terminal
#check Unified.Local17.Physical.centered_visits
#print axioms Unified.Local17.Physical.centered_visits
