import Unified.Local17.OuterMean

/-! On an ordered pair, the only survival estimate needed for the
seminorm is the probability of unequal masses on a bounded interval. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def agree (R : ℝ) : Set (FM × FM) :=
  {w | (w.1 : Measure ℝ) (Icc (-R) R) = (w.2 : Measure ℝ) (Icc (-R) R)}

theorem agree_meas (R : ℝ) : MeasurableSet (agree R) := by
  have m : Measurable (fun μ : FM => (μ : Measure ℝ) (Icc (-R) R)) :=
    (Measure.measurable_coe measurableSet_Icc).comp
      (show Measurable (fun μ : FM => μ.toMeasure) from measurable_subtypeVal)
  exact measurableSet_eq_fun (m.comp measurable_fst) (m.comp measurable_snd)

def localSurvival (K : Law) (k b : ℝ) := ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
  ∀ μ ν : FM, (ν : Measure ℝ) ≤ (μ : Measure ℝ) → μ ≠ ν →
    ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
      p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
      (∀ᵐ w ∂p, (w.2 : Measure ℝ) ≤ (w.1 : Measure ℝ)) ∧
      p.real (agree R)ᶜ ≤ C * gap μ ν

variable {K : Law} {k b : ℝ}

theorem gate_of_local [∀ t, IsMarkovKernel (K t)] (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) (hb : b ∈ Ioo (0:ℝ) (1/16))
    (surv : localSurvival K k b) : survivalGate K k b := by
  intro η ep
  let B := b ^ (-k) * Real.sqrt 128
  have bp : 0 < B := mul_pos (Real.rpow_pos_of_pos hb.1 _) (by positivity)
  let δ := η^8/B
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨R,r,out⟩ := heat_outside dp
  obtain ⟨C,hc,cp⟩ := surv R r
  refine ⟨C,hc,?_⟩
  intro μ ν pair ne
  obtain ⟨p,pr,u,v,ord,bad⟩ := cp μ ν pair ne
  refine ⟨p,pr,u,v,ord,agree R,agree_meas R,?_,bad⟩
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have heat := heat_of_unit z one ini b bi
  have i := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd u v pair ord).1
  obtain ⟨j,bound⟩ := outer_distance z one ini hb measurable_fst measurable_snd u v pair ord
  let D := fun w : FM × FM => moment (variation w.1 w.2) 256
  have s : (∫ w in agree R, gap w.1 w.2 ∂p) ≤ ∫ w in agree R, δ * D w ∂p := by
    refine integral_mono_ae i.integrableOn (j.const_mul δ).integrableOn ?_
    filter_upwards [ae_restrict_of_ae ord,ae_restrict_mem (agree_meas R)] with w h e
    exact exterior_gap h e out
  have t : (∫ w in agree R, D w ∂p) ≤ B * gap μ ν :=
    (setIntegral_le_integral j (ae_of_all _ fun _ => tail_nonneg _ _)).trans bound
  rw [integral_const_mul] at s
  refine s.trans ((mul_le_mul_of_nonneg_left t dp.le).trans_eq ?_)
  rw [← mul_assoc,show δ*B = η^8 from div_mul_cancel₀ _ bp.ne']

end Unified.Local17.Physical

#check Unified.Local17.Physical.agree
#print axioms Unified.Local17.Physical.agree
#check Unified.Local17.Physical.agree_meas
#print axioms Unified.Local17.Physical.agree_meas
#check Unified.Local17.Physical.localSurvival
#print axioms Unified.Local17.Physical.localSurvival
#check Unified.Local17.Physical.gate_of_local
#print axioms Unified.Local17.Physical.gate_of_local
