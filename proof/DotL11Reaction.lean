import DotL11Weak

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

variable {H : ℝ≥0 → Ω → ℝ → ℝ} {b s : ℝ}

def reaction (α b : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (v : ℝ) :=
  (∫⁻ y : ℝ, ‖H (clock b v) ω y‖ₑ ^ α).toReal

omit [F.IsRightContinuous] in
theorem reaction_int (hp : PredictableField F H) (hs : s ≤ b) (ω : Ω)
    (hfin : Tail.clock α 0 (clock b s) H ω ≠ ∞) :
    IntegrableOn (reaction α b H ω) (Ioc s b) ∧
      (∫ v in Ioc s b, reaction α b H ω v) = (Tail.clock α 0 (clock b s) H ω).toReal := by
  let U (t : ℝ) := ∫⁻ y : ℝ, ‖H t.toNNReal ω y‖ₑ ^ α
  have hm := Measurable.mono hp (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hm' : Measurable (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2) :=
    hm.comp ((measurable_fst.real_toNNReal.prodMk measurable_const).prodMk measurable_snd)
  have hu : Measurable U := (hm'.eNorm.pow_const α).lintegral_prod_right'
  have hv : Measurable (fun v => U (b-v)) := hu.comp (measurable_const.sub measurable_id)
  have he : (∫⁻ v in Ioc s b, U (b-v)) = Tail.clock α 0 (clock b s) H ω := by
    have hq := ((volume : Measure ℝ).measurePreserving_sub_left b).restrict_preimage
      (measurableSet_Ioo (a:=(0:ℝ)) (b:=b-s))
    have heq : (fun v : ℝ => b-v) ⁻¹' Ioo 0 (b-s) = Ioo s b := by
      ext v
      simp only [mem_preimage,mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [heq] at hq
    unfold Tail.clock clock
    rw [NNReal.coe_zero,Real.coe_toNNReal _ (sub_nonneg.mpr hs),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hq.lintegral_comp hu
  have hf : (∫⁻ v in Ioc s b, U (b-v)) ≠ ∞ := he.symm ▸ hfin
  refine ⟨integrable_toReal_of_lintegral_ne_top hv.aemeasurable hf,?_⟩
  rw [← he]
  exact integral_toReal hv.aemeasurable (ae_lt_top hv hf)

def linearRate (K e R δ : ℝ) (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) (v : ℝ) (ω : Ω) :=
  let t := clock ((T:ℝ)+δ) v
  if t ≤ cut a T n ω then ∫ y, (a t ω y : ℝ) * heat K e R v y else 0

def linearCharge (K e R δ : ℝ) (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) :=
  primitive ((T:ℝ)+δ) (linearRate K e R δ T a n)

omit m in
theorem split_space (ok : RootAux.Admissible α γ) (r : Regularization α)
    (hk : 0 < K) (he : 0 < e) (hs : 0 < s) (R : ℝ) {u : ℝ → ℝ}
    (mu : Measurable u) (hu : ∀ y, 0 ≤ u y) (h₁ : Integrable u)
    (h₂ : Integrable (fun y => u y ^ 2)) :
    (∫ y, drift r.D r.ξ α γ K e R s u y) =
      (∫ y, u y * heat K e R s y) +
      (∫⁻ y, ‖active r.D r.ξ γ y (u y) * V K e R s y‖ₑ ^ α).toReal := by
  have mv := (profile_test (e:=e) (R:=R) hk hs).measurable
  have ms : Measurable (side R) :=
    measurable_const.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have mh : Measurable (heat K e R s) := by unfold heat square; fun_prop
  have hlin : Integrable (fun y => u y * heat K e R s y) :=
    h₁.mul_bdd mh.aestronglyMeasurable (ae_of_all _ (heat_abs_bound hk he hs R))
  have htot := drift_integrable ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ hk he hs r R mu hu h₁ h₂
  let q (y) := (active r.D r.ξ γ y (u y))^α * (V K e R s y)^α
  have hq : Integrable q := by
    have hi := htot.sub hlin
    simpa only [Pi.sub_def,drift,add_sub_cancel_left,q] using hi
  have hn (y) : 0 ≤ q y := mul_nonneg
    (Real.rpow_nonneg (active_nn r.D r.positive ok.pos y _) _)
    (Real.rpow_nonneg (V_pos hk hs).le _)
  change (∫ y, u y * heat K e R s y + q y) = _
  rw [integral_add hlin hq,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
      hq.aestronglyMeasurable]
  congr 2
  apply lintegral_congr
  intro y
  have ha := active_nn r.D r.positive ok.pos y (u y)
  have hv := (V_pos (e:=e) (R:=R) (y:=y) hk hs).le
  rw [Real.eNorm_of_nonneg (mul_nonneg ha hv),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha hv) (zero_le_one.trans ok.lower.le),
      Real.mul_rpow ha hv]

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
