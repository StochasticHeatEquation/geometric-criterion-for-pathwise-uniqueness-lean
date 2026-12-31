import Unified.RegularFixed
import Unified.RenewMeasure
import Unified.RenewFinite

/-! Full fixed-delay restart on the original filtered space. Random initial
states may be singular or zero, with no bound on their distribution. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {ξ η : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ α : ℝ} {a : Index}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

include hτ in
omit [F.IsRightContinuous] in
theorem RandomPaths.typical_after (h : RandomPaths P F α ξ X u) (hf : Fixed X P) :
    TypicalDelay P (path τ X) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  have hY : ∀ᵐ z ∂ν.prod P, Y z.1.toNNReal z.2 ∈ regularMeasures := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
        measurable_regularMeasures
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨v,_,hv⟩ := hf t.toNNReal (Real.toNNReal_pos.mpr ht)
    filter_upwards [he,hv] with ω heω hvω
    rw [← heω]
    exact ⟨v ω,hvω⟩
  have hh : ∀ᵐ z ∂P.prod ν, X z.2.toNNReal z.1 ∈ regularMeasures := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hY,
      Measure.quasiMeasurePreserving_fst.ae he] with z hz hez
    rw [hez]
    exact hz
  have ht := (Shift.initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  have hν : P.prod ν = (P.prod volume).restrict (univ ×ˢ Ioi (0:ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hd : ∀ᵐ z ∂P.prod ν, X (τ z.1 + z.2.toNNReal) z.1 ∈ regularMeasures := by
    rw [hν,ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hh ⊢
    filter_upwards [(time_translate ht (P := P)).quasiMeasurePreserving.ae hh] with z hz
    intro hs
    have hp : 0 < z.2 := hs.2
    have h' := hz ⟨mem_univ _,show 0 < (τ z.1:ℝ)+z.2 from add_pos_of_nonneg_of_pos
      (τ z.1).val_nonneg hp⟩
    change X ((τ z.1:ℝ)+z.2).toNNReal z.1 ∈ regularMeasures at h'
    rwa [Real.toNNReal_add (τ z.1).coe_nonneg hp.le,Real.toNNReal_coe] at h'
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd)] with s hs
  exact recover_ae ((h.restart hτ).adapted s.toNNReal |>.mono ((filtration hτ).le _) le_rfl) hs

theorem WhiteStart.restart (h : WhiteStart W γ ξ X u) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) := by
  have he := h.1.restart hτ
  exact ⟨he,he.fixed_of_typical (h.1.paths.typical_after hτ h.2)⟩

theorem JumpStart.restart (h : JumpStart D γ ξ X u) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) := by
  have he := h.1.restart hτ
  exact ⟨he,he.fixed_of_typical (h.1.paths.typical_after hτ h.2)⟩

theorem restart_white_full (h : Gaussian.Solution W γ μ X u) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) ∧
    Measurable[hτ.measurableSpace] (state τ X) ∧
    P.map (fun ω => (state τ X ω,samples (randomWhite W hτ).value id ω)) =
      (P.map (state τ X)).prod (P.map (samples W.value id)) ∧
    Energy P (2*γ) (density τ u) :=
  ⟨(white_start_iff.mp h).2.restart hτ,read_stopping hτ h.paths.adapted h.paths.cadlag,
    white_joint_past hτ W (read_stopping hτ h.paths.adapted h.paths.cadlag),
    gaussian_energy h τ⟩

theorem restart_jump_full (h : Stable.LocalSolution D γ μ X u) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) ∧
    Measurable[hτ.measurableSpace] (state τ X) ∧
    P.map (fun ω => (state τ X ω,(randomPRM D hτ).N ω)) =
      (P.map (state τ X)).prod (P.map D.N) ∧
    Energy P (a.val*γ) (density τ u) :=
  ⟨(jump_start_iff.mp h).2.restart hτ,read_stopping hτ h.paths.adapted h.paths.cadlag,
    prm_joint_past hτ D (read_stopping hτ h.paths.adapted h.paths.cadlag),
    stable_energy h τ⟩

end Unified.Shift
