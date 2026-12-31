import DotBias6.WhiteStopEvent
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X Y Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open Unified.Local16
variable {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem weighted_stop_transfer (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω))
    (hs : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ ↑T)
    (hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω)
    (hx : Martingale X F P)
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = stoppedProcess Z σ t ω * stoppedProcess Y σ t ω) :
    Martingale (stoppedProcess Y σ) F (Bias.law P Z T) := by
  let Q := Bias.law P Z T
  let D := stoppedProcess Z σ
  let V := stoppedProcess Y σ
  have hq : IsProbabilityMeasure Q :=
    (terminal_density hm T h0 (hn.mono fun ω H => H T)).probability
  have hd : Martingale D F P := Grid.sample hm hc hs
  have hv : Adapted F V := by
    intro t B hB
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P)
      (((hx.1 t).measurable.div (hd.1 t).measurable) hB)
    filter_upwards [hp,he] with ω H h
    have hpos : 0 < stoppedProcess Z σ t ω := H (timeCap (σ ω) t)
      (WithTop.untopA_mono ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne (min_le_right ..))
    change V t ω ∈ B ↔ X t ω / stoppedProcess Z σ t ω ∈ B
    rw [h t,mul_div_cancel_left₀ _ hpos.ne']
  have hcut := cut_shift hm hn (hc.mono fun ω H => H.isCadlag) hs ht hv
  have hi (t) : Integrable (V t) Q := (hcut t).1.mpr
    ((hx.integrable t).congr (he.mono fun ω H => H t))
  refine ⟨fun t => (hv t).stronglyMeasurable,fun {s t} hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hv s).aestronglyMeasurable).symm
  intro E hE _
  let A := E ∩ {ω | ¬σ ω ≤ ↑s}
  have hA : MeasurableSet[F s] A := hE.inter (hs s).compl
  have hA' := F.le s _ hA
  have g (r) (hr : s ≤ r) : (∫ ω in A, V r ω ∂Q) = ∫ ω in A, X r ω ∂P :=
    ((hcut r).2 s hr E hE).trans (integral_congr_ae (ae_restrict_of_ae
      (he.mono fun ω H => (H r).symm)))
  have hh : (∫ ω in A, V s ω ∂Q) = ∫ ω in A, V t ω ∂Q :=
    (g s le_rfl).trans ((hx.setIntegral_eq hst hA).trans (g t hst).symm)
  have eq : (∫ ω in E, V s ω - V t ω ∂Q) = ∫ ω in A, V s ω - V t ω ∂Q := by
    rw [← integral_indicator (F.le s _ hE),← integral_indicator hA']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : σ ω ≤ (s:WithTop ℝ≥0)
    · unfold V
      rw [indicator_of_notMem (show ω ∉ A from fun h => h.2 hω)]
      by_cases hw : ω ∈ E
      · rw [indicator_of_mem hw]
        exact sub_eq_zero.mpr ((stoppedProcess_eq_of_ge hω).trans
          (stoppedProcess_eq_of_ge (hω.trans (WithTop.coe_le_coe.mpr hst))).symm)
      · rw [indicator_of_notMem hw]
    · by_cases hw : ω ∈ E
      · rw [indicator_of_mem hw,indicator_of_mem (show ω ∈ A from ⟨hw,hω⟩)]
      · rw [indicator_of_notMem hw,indicator_of_notMem (show ω ∉ A from fun h => hw h.1)]
  rw [integral_sub (hi s).integrableOn (hi t).integrableOn,
    integral_sub (hi s).integrableOn (hi t).integrableOn,hh,sub_self] at eq
  exact sub_eq_zero.mp eq

#print axioms weighted_stop_transfer
end DotBias6
