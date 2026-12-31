import Unified.Theory10.StateReadings

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable

/-- Simultaneous equality of the stopped noise readings for any one
terminal test. The observation time is allowed to equal the stop. -/
theorem same_stopped_noise
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {S T : ℝ≥0} (hS : S ≤ T)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {U : Set ℝ} {f : ℝ≥0 × ℝ → ℝ}
    {J K : ℝ≥0 → Ω → ℝ}
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ τ ω →
      u p.1 ω p.2 = v p.1 ω p.2)
    (hj : Compensated D (markPart S U (Ioi 0) (scalarRead (backward c f) u)) J)
    (hk : Compensated D (markPart S U (Ioi 0) (scalarRead (backward c f) v)) K) :
    ∀ᵐ ω ∂P, ∀ r ≤ S, (r : WithTop ℝ≥0) ≤ τ ω → J r ω = K r ω := by
  have hfin (ω : Ω) : min (τ ω) (S : WithTop ℝ≥0) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne
  let σ := fun ω => (min (τ ω) (S : WithTop ℝ≥0)).untop (hfin ω)
  have hσ (ω : Ω) : (σ ω : WithTop ℝ≥0) = min (τ ω) (S : WithTop ℝ≥0) :=
    WithTop.coe_untop _ _
  have hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
    simp_rw [hσ]
    exact hτ.min_const S
  let g := markPart S U (Ioi 0) (scalarRead (backward c f) u)
  let l := markPart S U (Ioi 0) (scalarRead (backward c f) v)
  have hj' := hj.sub (hj.after_stop hs)
  have hk' := hk.sub (hk.after_stop hs)
  have hEq : g - (later σ).indicator g =ᵐ[P.prod (intensity a)] l - (later σ).indicator l := by
    have hx := hj'.predictable.measurable
    have hy := hk'.predictable.measurable
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hx hy)).mpr ?_
    filter_upwards [he] with ω hw
    have h0 := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw
    unfold intensity
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hx.comp measurable_prodMk_left) (hy.comp measurable_prodMk_left))).mpr ?_
    unfold timeSpace at h0
    filter_upwards [Measure.ae_ae_of_ae_prod h0] with r hr
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := marks a)).ae hr] with p hp
    change g (ω,r,p) - (later σ).indicator g (ω,r,p) =
      l (ω,r,p) - (later σ).indicator l (ω,r,p)
    by_cases hl : (ω,r,p) ∈ later σ
    · rw [indicator_of_mem hl,indicator_of_mem hl,sub_self,sub_self]
    rw [indicator_of_notMem hl,indicator_of_notMem hl,sub_zero,sub_zero]
    have ht : (r : WithTop ℝ≥0) ≤ τ ω := by
      have hr' : r ≤ σ ω := le_of_not_gt hl
      exact (WithTop.coe_le_coe.mpr hr').trans ((hσ ω).le.trans (min_le_left ..))
    by_cases hm : (r,p) ∈ Ioc 0 S ×ˢ U ×ˢ Ioi (0:ℝ)
    · have eq : u r ω p.1 = v r ω p.1 :=
        hp ⟨⟨hm.1.1,hm.1.2.trans hS⟩,trivial⟩ ht
      simp only [g,l,markPart,indicator_of_mem hm,scalarRead,eq]
    simp only [g,l,markPart,indicator_of_notMem hm]
  filter_upwards [(hj'.congr_field hk'.predictable hEq).unique hk'] with ω hw r hr ht
  have hle : r ≤ σ ω := WithTop.coe_le_coe.mp
    ((le_min ht (WithTop.coe_le_coe.mpr hr)).trans (hσ ω).ge)
  simpa only [Pi.sub_apply,min_eq_right hle,sub_sub_cancel] using hw r

end SHEUnified.R2
