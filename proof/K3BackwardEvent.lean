import K3CommonTests
import K3Zoom
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
namespace SHEUnified.K3.Zoom
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {t : ℝ≥0} {X Y : Ω → ℝ} {J : ℝ≥0 → Ω → ℝ}

theorem positive_readings (rc : ∀ᵐ w ∂Q, ∀ s, Tendsto (fun r => J r w) (𝓝[>] s) (𝓝 (J s w)))
    (h : ∀ s ≤ t, ∀ᵐ w ∂Q, 0 ≤ X w + J s w) :
    ∀ᵐ w ∂Q, ∀ s ≤ t, 0 ≤ X w + J s w := by
  have dense (n : ℕ) := h (min (denseSeq ℝ≥0 n) t) (min_le_right _ _)
  filter_upwards [rc,h t le_rfl,ae_all_iff.mpr dense] with w hw endp hd s hs
  rcases hs.eq_or_lt with rfl|lt
  · exact endp
  refine ge_of_tendsto_of_frequently (tendsto_const_nhds.add (hw s)) ?_
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu lt))
  refine ⟨_,hsub ⟨hn.1,hn.2.trans_le (min_le_left _ _)⟩,?_⟩
  simpa only [min_eq_left (hn.2.trans_le (min_le_right _ _)).le] using hd n

theorem backward_event [IsProbabilityMeasure Q] {E : Set Ω} (me : MeasurableSet[F 0] E)
    (ix : Integrable X (Q.restrict E)) (z : J 0 =ᵐ[Q] fun _ => 0)
    (rc : ∀ᵐ w ∂Q, ∀ s, Tendsto (fun r => J r w) (𝓝[>] s) (𝓝 (J s w)))
    (h : ∀ s ≤ t, ∀ᵐ w ∂Q, 0 ≤ X w + J s w)
    (b : ∀ᵐ w ∂Q, Y w ≤ X w + J t w)
    {τ : ℕ → Ω → WithTop ℝ≥0} (ht : IsLocalizingSequence F τ Q)
    (hm : ∀ n, Martingale (stoppedProcess J (τ n)) F Q) :
    (∫⁻ w in E, ENNReal.ofReal (Y w) ∂Q) ≤ ENNReal.ofReal (∫ w in E, X w ∂Q) := by
  let N (n : ℕ) := stoppedProcess J (τ n) t
  have i (n : ℕ) : Integrable (N n) (Q.restrict E) := ((hm n).integrable t).integrableOn
  refine (lintegral_mono_ae ((ae_restrict_of_ae b).mono fun w hw =>
    ENNReal.ofReal_le_ofReal hw)).trans ?_
  refine stopped_event_fatou (Z:=fun n w => X w + N n w) ix i ?_
    (fun n => (ix.add (i n)).aemeasurable) ?_ ?_
  · intro n
    have zero : stoppedProcess J (τ n) 0 = J 0 := by
      funext w
      exact stoppedProcess_eq_of_le (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ n w from bot_le)
    have e := (hm n).setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) me
    rw [zero,setIntegral_congr_ae (F.le _ _ me) (z.mono fun w hw _ => hw)] at e
    simpa [N] using e.symm
  · intro n
    filter_upwards [ae_restrict_of_ae (positive_readings rc h)] with w hw
    refine ⟨?_,le_rfl⟩
    by_cases hwt : (t : WithTop ℝ≥0) ≤ τ n w
    · unfold N
      rw [stoppedProcess_eq_of_le hwt]
      exact hw t le_rfl
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (lt_of_not_ge hwt))
    have lt : s ≤ t := WithTop.coe_le_coe.mp (hs.le.trans (lt_of_not_ge hwt).le)
    unfold N
    rw [stoppedProcess_eq_of_ge (lt_of_not_ge hwt).le,← hs]
    exact hw s lt
  filter_upwards [ae_restrict_of_ae ht.tendsto_top] with w hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  simp only [N,stoppedProcess_eq_of_le hn.le]
#print axioms positive_readings
#print axioms backward_event
end SHEUnified.K3.Zoom