/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Locality.lean. -/
import Unified.Local17.PinWeightedSmoothed
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Conditional
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {μ : FiniteMeasure ℝ} {U : Ω → Slice} {a j p x : ℝ} {K : ℝ≥0∞}

theorem measurable_emission (a j x : ℝ) (hu : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (fun ω => emission a j x (U ω) n) := by
  have he : MeasurableSet {p : Ω × ℝ × ℝ | p.2 ∈ active a j x (U p.1) n} := by
    simp only [active,mem_iUnion,ofPred_exists]
    apply MeasurableSet.iUnion
    intro r
    have hm : Measurable (fun ω => clock a j x (U ω) (before r)) :=
      (measurable_cost _ _ _ hu).lintegral_prod_right' (ν:=unitBox.restrict (before r))
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const).inter
      ((MeasurableSet.const _).inter (measurableSet_lt (hm.comp measurable_fst) measurable_const))
  have h (ω) : MeasurableSet (active a j x (U ω) n) :=
    (measurable_const (a:=ω) |>.prodMk measurable_id) he
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ =>
      heatKernel (p.2.1-p.1.1) (p.2.2-p.1.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))) ?_ measurable_const
    fun_prop
  have hm : Measurable (fun r : ℝ × ℝ => l2 (fun s => ENNReal.ofReal (quotient x r.1 r.2 s))) := by
    have hq := (hk.mul ((measurable_w x).comp measurable_snd)).div ((measurable_w x).comp measurable_fst)
    exact ((hq.ennreal_ofReal.pow_const (2:ℝ)).lintegral_prod_right' (ν:=unitBox)).pow_const (1/2:ℝ)
  unfold emission
  simp_rw [← lintegral_indicator (h _)]
  exact ((((hm.comp measurable_snd).pow_const a).mul (measurable_cost a j x hu)).indicator he).lintegral_prod_right'

theorem window_total {A Y : Ω → ℝ≥0∞} {q : ℝ}
    (hy : Measurable Y) (ha : Measurable A)
    (h : WindowInputs P {univ} Y A a q K) :
    (∫⁻ ω, Y ω ^ q ∂P) ≤ K * ∫⁻ ω, A ω ^ (q/a) ∂P := by
  apply moment_univ (events:={univ}) (mem_singleton _)
  cases h with
  | stable _ hq hlt hc tail => exact stable_on P _ hy ha hq hlt hc tail
  | gaussian hq _ D hmax mask =>
    exact gaussian_on P _ (by rintro _ rfl; exact MeasurableSet.univ) D hq hmax mask
  | finiteMarks h =>
    rintro _ rfl
    simpa only [ENNReal.rpow_one] using stopped_first (P.restrict univ) hy ha (h univ rfl)

def eligible (a j x : ℝ) (u : Slice) (n : ℕ) (r : ℚ) :=
  (r:ℝ) ≤ 1-1/((n:ℝ)+1) ∧ clock a j x u (before r) < n

/-- A space-time convolution V and a stopped weighted convolution Z.
Agreement is local on deterministic rational intervals. Y dominates
the terminal Hilbert norm, for example by a measurable running maximum. -/
def StripInputs (P : Measure Ω) (U : Ω → Slice) (μ : FiniteMeasure ℝ)
    (a j p x : ℝ) (K : ℝ≥0∞) :=
  ∃ V : Ω → ℝ × ℝ → ℝ,
    (∀ᵐ ω ∂P, ∀ᵐ r ∂unitBox,
      (U ω r : ℝ) = HeatStart.evolve μ r.1 r.2 + V ω r) ∧
    ∀ n, ∃ (Z : Ω → ℝ × ℝ → ℝ) (Y : Ω → ℝ≥0∞),
      (∀ᵐ ω ∂P, Measurable (Z ω)) ∧ Measurable Y ∧
      (∀ᵐ ω ∂P, l2 (fun s => ‖Z ω s‖ₑ) ≤ Y ω) ∧
      (∀ r : ℚ, 0 < (r:ℝ) → (r:ℝ) < 1 → ∀ᵐ ω ∂P, eligible a j x (U ω) n r →
        ∀ᵐ s ∂unitBox.restrict (before r), Z ω s = w x s * V ω s) ∧
      WindowInputs P {univ} Y (fun ω => emission a j x (U ω) n) a (j*p) K

theorem local_of_strips (hjp : 0 < j*p) (hu : Measurable (Function.uncurry U))
    (hs : StripInputs P U μ a j p x K) : LocalMild P U μ a j p x K := by
  obtain ⟨V,hV,h⟩ := hs
  intro n
  obtain ⟨Z,Y,hz,hy,hdom,hlocal,hwin⟩ := h n
  refine ⟨fun ω s => ‖Z ω s‖ₑ,hz.mono (fun _ h => h.eNorm),?_,?_⟩
  · have hl (r : ℚ) : ∀ᵐ ω ∂P, ∀ᵐ s ∂unitBox, s ∈ part a j x (U ω) n r →
        Z ω s = w x s * V ω s := by
      by_cases hr : 0 < (r:ℝ) ∧ (r:ℝ) < 1
      · filter_upwards [hlocal r hr.1 hr.2] with ω hw
        by_cases he : eligible a j x (U ω) n r
        · filter_upwards [(ae_restrict_iff' (show MeasurableSet (before r) from
            measurableSet_lt measurable_fst measurable_const)).mp (hw he)] with s hs hp using hs hp.1
        · exact ae_of_all _ fun s hp => (he hp.2).elim
      · have htime : ∀ᵐ s ∂unitBox, s.1 ∈ Ioo (0:ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards with ω
        filter_upwards [htime] with s hs hp
        exact (hr ⟨hs.1.trans hp.1,hp.2.1.trans_lt (sub_lt_self _ (by positivity))⟩).elim
    filter_upwards [hV,ae_all_iff.mpr hl] with ω hv hh
    apply (ae_restrict_iff' (show MeasurableSet (active a j x (U ω) n) from
      MeasurableSet.iUnion fun r => (measurableSet_lt measurable_fst measurable_const).inter
        (MeasurableSet.const _))).mpr
    filter_upwards [hv,ae_all_iff.mpr hh] with s he h' hs
    obtain ⟨r,hr⟩ := mem_iUnion.mp hs
    have hw : 0 ≤ w x s := heatKernel_nonneg _ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hw,he,mul_add,h' r hr, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  · apply le_trans _ (window_total hy (measurable_emission a j x hu n) hwin)
    exact lintegral_mono_ae (hdom.mono fun _ h => ENNReal.rpow_le_rpow h hjp.le)
end G17Closed.Weighted
