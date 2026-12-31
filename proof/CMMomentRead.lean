import CMBoxReward

/-! Terminal diagnostics from the audited estimate for a genuine equation
on the normalized interval. The condition on its source support permits
the closed normalized rectangle and atoms at time one. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal Unified.Conv
open SHEUnified.Group11 SHEUnified.Group11.Source
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {q γ : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}


def sourceDiagnostics (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : Kernel Ω Z)
    (X : Paths.Process Ω) (L : ℝ≥0∞) (q : ℝ) : Prop :=
  let m₁ := fun ω => (X 1 ω).toMeasure univ
  let j₁ := fun ω => raw4 0 (X 1 ω).toMeasure
  let s₁ := fun ω => S ω univ
  let Q := fun ω => m₁ ω ^ q
  let A := fun ω => s₁ ω ^ q
  L ≠ ∞ ∧ heatBudget ≠ ∞ ∧
    (∫⁻ ω, Q ω ∂P) ≤ L * (1 + ∫⁻ ω, A ω ∂P) ∧
    (∫⁻ ω, j₁ ω ∂P) ≤ heatBudget * ∫⁻ ω, s₁ ω ∂P ∧
    (condLExp (F 0) P m₁ =ᵐ[P] condLExp (F 0) P s₁) ∧
    (∀ᵐ ω ∂P, condLExp (F 0) P Q ω ≤ L * (1 + condLExp (F 0) P A ω)) ∧
    (∀ᵐ ω ∂P, condLExp (F 0) P j₁ ω ≤ heatBudget * condLExp (F 0) P s₁ ω)

theorem from_moments {α : ℝ} {L : ℝ≥0∞} (hq : 0 ≤ q)
    (hs : supportedBox P S)
    (h : Moment.Result P F α q 1 S X u H L ∧ Moment.Means P F S X 1) :
    sourceDiagnostics P F S X L q := by
  unfold sourceDiagnostics
  intro m₁ j₁ s₁ Q A
  let R := fun ω => Pair.total (Moment.Y X) (Moment.d u) 0 1 ω ^ q
  have hl (ω : Ω) : Q ω ≤ R ω := by
    apply ENNReal.rpow_le_rpow _ hq
    change (X 1 ω).toMeasure univ ≤ _
    rw [← FiniteMeasure.ennreal_mass]
    apply le_trans _ (le_add_of_nonneg_right bot_le)
    exact le_iSup₂_of_le (1:ℝ≥0) (show (1:ℝ≥0) ∈ Icc 0 1 from
      ⟨zero_le_one,le_rfl⟩) le_rfl
  obtain ⟨⟨hL,hin,_,hc,_⟩,mean⟩ := h
  obtain ⟨hm,h4⟩ := source_rewards hs
  obtain ⟨hi,hj⟩ := mean 1 le_rfl fourthTest fourthTest_meas
  have hm' : condLExp (F 0) P m₁ =ᵐ[P] condLExp (F 0) P (reward S 1 (fun _ => 1)) := by
    simpa only [m₁,lintegral_const,one_mul] using (mean 1 le_rfl (fun _ => 1) measurable_const).2
  refine ⟨hL,heatBudget_finite,(lintegral_mono hl).trans hin,?_,
    hm'.trans (condLExp_congr_ae hm),?_,?_⟩
  · refine hi.trans_le ((lintegral_mono_ae h4).trans_eq ?_)
    simp only [Pi.smul_apply,smul_eq_mul]
    exact lintegral_const_mul' _ _ heatBudget_finite
  · have hq' : condLExp (F 0) P Q ≤ᵐ[P] condLExp (F 0) P R :=
      condLExp_mono (ae_of_all _ hl)
    exact hq'.trans hc
  · have h4' : condLExp (F 0) P (reward S 1 fourthTest) ≤ᵐ[P]
        condLExp (F 0) P (heatBudget • s₁) := condLExp_mono h4
    filter_upwards [hj,h4',condLExp_smul' (mΩ:=F 0) (P:=P) s₁ heatBudget_finite]
      with ω he hl' hx
    exact he.trans_le (hl'.trans_eq hx)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem white_source_statistics {W : WhiteNoise P F}
    {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ ℝ}
    (h : Moment.Data P F 2 γ q 1 S X u H J M)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hq : 2*γ < q) (hqa : q < 2)
    (j : Tail.Walsh W b h.coeff h.clock J)
    (k : Tail.Walsh W Conv.basis (Pair.heat_pred h.coeff 1)
      (Pair.heat_fin (by norm_num : (0:ℝ)<2) h.clock) M)
    (weak : Prefix S P X 1 ((WhiteData.through W h.coeff h.energy).noise 1))
    (hs : supportedBox P S) :
    sourceDiagnostics P F S X (Pair.price 1 2 γ q (Pair.whiteK q)) q :=
  from_moments (by linarith : 0 ≤ q) hs
    (Moment.white (W:=W) (b:=b) h hg hg' hq hqa j k weak)

end DotCM.Mix
#check @DotCM.Mix.from_moments
#print axioms DotCM.Mix.from_moments
#check @DotCM.Mix.white_source_statistics
#print axioms DotCM.Mix.white_source_statistics
