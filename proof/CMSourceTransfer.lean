import CMChangeGiven
import CMSourceBounds

/-! Restore normalized terminal estimates, conditional on the original
left-cut sigma field. Only the heat profile is left as a bad event.
The identification with the nonnegative normalized process X remains a
separate comparison and scaling obligation. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
open SHEUnified.Group11 SHEUnified.Group11.Source
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {q γ : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}

variable [IsProbabilityMeasure P]

theorem restored_raw {h : ℝ} (hh : 0 < h) (a x : ℝ) (η : Measure ℝ) :
    raw4 x (restore h a x η) =
      ENNReal.ofReal (h^a) * (ENNReal.ofReal (h^2) * raw4 0 η) := by
  let f := fun y : ℝ => x + Real.sqrt h * y
  have hm : Measurable f := by unfold f; fun_prop
  have hg : Measurable (fun y : ℝ => ‖|y-x|^4‖ₑ) :=
    ((continuous_abs.measurable.comp (measurable_id.sub_const x)).pow_const (4:ℕ)).eNorm
  unfold raw4 restore
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hg hm,← lintegral_const_mul' _ _
    (show ENNReal.ofReal (h^2) ≠ ∞ from ENNReal.ofReal_ne_top)]
  congr 1
  apply lintegral_congr
  intro y
  simp only [f,add_sub_cancel_left,sub_zero,abs_mul,abs_of_nonneg (Real.sqrt_nonneg h),
    mul_pow,show Real.sqrt h^4 = h^2 by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt hh.le],
    enorm_mul,Real.eNorm_eq_ofReal (sq_nonneg h)]

open G23.JointLaw (whiteRecord)
open Unified.Local16
abbrev InputArray := G23.JointLaw.WhiteData

set_option maxHeartbeats 2200000 in
theorem terminal_of_source (W : WhiteNoise P F) {G : Filtration ℝ≥0 m}
    {s : ℝ≥0} (hG : G 0 = F s)
    {h : ℝ} (hh : 0 < h) (a x k C : ℝ)
    (Y : InputArray → Strong.State) (w : InputArray → ℝ) (Δ : InputArray → Measure ℝ)
    {L D : ℝ≥0∞} {c ε : ℝ} (hq : 1 ≤ q) (hd : D ≠ ∞)
    (hx : Measurable (X 1)) (hstat : sourceDiagnostics P G S X L q)
    (hi : (∫⁻ ω, S ω univ ^ q ∂P) ≠ ∞)
    (ha : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      c ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ D)
    (hΔ : ∀ᵐ ω ∂P, Δ (whiteRecord W ω) = restore h a x (X 1 ω).toMeasure)
    (hpr : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      P[ticket W (Y ⁻¹' profile h x k C)ᶜ | F s] ω ≤ ε) :
    terminalEstimates W s w (normMass h a Δ) (normFourth h a x Δ)
      (failed h x k C Y Δ) c (outputBound L D) q ε := by
  let U := normMass h a Δ ∘ whiteRecord W
  let V := normFourth h a x Δ ∘ whiteRecord W
  have ht := Real.rpow_pos_of_pos hh a
  have hu : ∀ᵐ ω ∂P, U ω = (X 1 ω).toMeasure.real univ := by
    filter_upwards [hΔ] with ω he
    change (Δ (whiteRecord W ω)).real univ / h^a = _
    rw [he,
      restore_mass hh,mul_div_cancel_left₀ _ ht.ne']
  have hv : ∀ᵐ ω ∂P, V ω = (raw4 0 (X 1 ω).toMeasure).toReal := by
    filter_upwards [hΔ] with ω he
    change (raw4 x (Δ (whiteRecord W ω))).toReal / (h^a*h^2) = _
    rw [he,restored_raw hh,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal (sq_nonneg h)]
    field_simp
  rw [← hG] at ha
  obtain ⟨hf,hr⟩ := read_source (A:={ω | 0 < w (whiteRecord W ω)}) hq hd hx hstat hi ha hu hv
  rw [hG] at hr
  obtain ⟨iu,iq,iv,hb⟩ := hr
  have he : ticket W (failed h x k C Y Δ) =ᵐ[P] ticket W (Y ⁻¹' profile h x k C)ᶜ := by
    filter_upwards [hf,hΔ] with ω he he'
    have hn : raw4 x (Δ (whiteRecord W ω)) ≠ ∞ := by
      rw [he',restored_raw hh]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)
    have iff : ω ∈ whiteRecord W ⁻¹' failed h x k C Y Δ ↔
        ω ∈ whiteRecord W ⁻¹' (Y ⁻¹' profile h x k C)ᶜ :=
      ⟨fun e => e.elim (fun eq => (hn eq).elim) id, fun e => Or.inr e⟩
    unfold ticket
    by_cases hh' : ω ∈ whiteRecord W ⁻¹' failed h x k C Y Δ
    · rw [indicator_of_mem hh',indicator_of_mem (iff.mp hh')]
    · rw [indicator_of_notMem hh',indicator_of_notMem (mt iff.mpr hh')]
  refine ⟨iu,iq,iv,?_⟩
  filter_upwards [hb,hpr,condExp_congr_ae (m:=F s) he] with ω hw hp eq hw'
  obtain ⟨lo,up,hj⟩ := hw hw'
  exact ⟨lo,up,hj,eq.trans_le (hp hw')⟩

end DotCM.Mix
#check @DotCM.Mix.restored_raw
#print axioms DotCM.Mix.restored_raw
#check @DotCM.Mix.terminal_of_source
#print axioms DotCM.Mix.terminal_of_source
