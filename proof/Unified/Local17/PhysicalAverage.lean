import Unified.Local17.PhysicalHalf
import Unified.Local17.ZoomPeriod

/-! Recover the box infima of the all-scale average, then normalize on
the nonzero state space. No restriction on the sign of k+ρ-1 occurs. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def region (L : ℝ) := {ν : FM | L⁻¹ ≤ moment ν 1 ∧ moment ν 128 ≤ L}

theorem region_meas (L : ℝ) : MeasurableSet (region L) :=
  (measurableSet_le measurable_const (moment_meas zero_lt_one)).inter
    (measurableSet_le (moment_meas (by norm_num : (0:ℝ)<128)) measurable_const)

def shortHits (K : Law) (k b : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → (region L).Nonempty → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
    ∀ s ∈ Icc b 1, ∀ μ ∈ region L, ENNReal.ofReal p ≤ full K k s μ (region M)

variable {K : Law} {k b θ ρ C : ℝ} {F : State → ℝ}

theorem full_mass (k : ℝ) {s : ℝ} (μ : FM) (law : heatRead K s μ) :
    full K k s μ univ = 1 := by
  rw [full, Kernel.map_apply _ (focus_meas _ _ _),
    Measure.map_apply (focus_meas _ _ _) MeasurableSet.univ, preimage_univ]
  exact law.1

theorem full_pos {r : ℝ} (lim : discreteLimit K k b r θ F) (μ : FM) :
    0 ≤ restoreZero 0 F μ := by
  obtain ⟨_,_,_,_,_,eig,_⟩ := lim
  by_cases e : μ = 0
  · simp [e]
  exact (eig ⟨μ,e⟩).1.trans_eq (restoreZero_val F ⟨μ,e⟩).symm

theorem short_lower (hb : b ∈ Ioo (0:ℝ) 1)
    (lim : discreteLimit K k b (b ^ ρ) θ F) (pos : positiveBoxes (restoreZero 0 F))
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) (hit : shortHits K k b)
    {L : ℝ} (hl : 0 < L) (ne : (region L).Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc b 1, ∀ μ ∈ region L,
      d ≤ act (full K k s) (restoreZero 0 F) μ := by
  obtain ⟨M,p,hm,hp,hits⟩ := hit L hl ne
  obtain ⟨a,ha,low⟩ := pos M hm
  refine ⟨a*p,mul_pos ha hp,fun s hs μ hμ => ?_⟩
  have sp := hb.1.trans_le hs.1
  have h := law s ⟨sp,hs.2⟩ μ
  let Q := full K k s μ
  let _ : IsProbabilityMeasure Q := ⟨full_mass k μ h⟩
  have mp : p ≤ Q.real (region M) := by
    have u := ENNReal.toReal_mono (measure_ne_top Q _) (hits s hs μ hμ)
    rwa [ENNReal.toReal_ofReal hp.le] at u
  have i : Integrable (restoreZero 0 F) Q := full_integrable lim sp μ h
  have lower := setIntegral_ge_of_const_le_real (region_meas M) (measure_ne_top Q _)
    low i.integrableOn
  exact (mul_le_mul_of_nonneg_left mp ha.le).trans (lower.trans
    (setIntegral_le_integral i (ae_of_all _ (full_pos lim))))

theorem average_pos (hb : b ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ ρ)
    (lim : discreteLimit K k b (b ^ ρ) θ F) (pos : positiveBoxes (restoreZero 0 F))
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) (hit : shortHits K k b)
    (joint : Measurable (fun p : ℝ × FM =>
      act (full K k (Real.exp (-max p.1 0))) (restoreZero 0 F) p.2))
    (bound : ∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (restoreZero 0 F) μ ≤ C * restoreZero 0 V μ) :
    positiveBoxes (average (-Real.log b) (zoomOrbit (full K k) (restoreZero 0 F) ρ)) := by
  let T := -Real.log b
  let G := zoomOrbit (full K k) (restoreZero 0 F) ρ
  have tp : 0 < T := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  have mg : Measurable (Function.uncurry G) := (measurable_const.mul measurable_fst).exp.mul joint
  intro L hl
  by_cases ne : (region L).Nonempty
  · obtain ⟨d,dp,low⟩ := short_lower hb lim pos law hit hl ne
    refine ⟨d,dp,fun μ hμ => ?_⟩
    let B := Real.exp (ρ*T) * (C * restoreZero 0 V μ)
    have ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d ≤ G t μ ∧ G t μ ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h : Real.exp (-t) ∈ Icc b 1 := by
        refine ⟨?_, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)⟩
        apply (Real.exp_log hb.1).symm.le.trans
        exact Real.exp_le_exp.mpr (by have e := ht.2; unfold T at e; linarith)
      have a := low _ h μ hμ
      unfold G zoomOrbit
      rw [max_eq_left ht.1.le]
      exact ⟨a.trans (le_mul_of_one_le_left (dp.le.trans a)
        (Real.one_le_exp_iff.mpr (mul_nonneg hr ht.1.le))),
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr))
          (bound _ h μ) (dp.le.trans a) (Real.exp_pos _).le⟩
    have ib : Integrable (fun _ => B) (volume.restrict (Ioc (0:ℝ) T)) :=
      integrableOn_const (by finiteness)
    have i : Integrable (fun t => G t μ) (volume.restrict (Ioc 0 T)) :=
      ib.mono_nonneg (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae.mono fun _ h => dp.le.trans h.1) (ae.mono fun _ h => h.2)
    change d ≤ (∫ t in Ioc 0 T, G t μ) / T
    apply (le_div_iff₀ tp).mpr
    have id' : Integrable (fun _ => d) (volume.restrict (Ioc (0:ℝ) T)) :=
      integrableOn_const (by finiteness)
    have e := integral_mono_ae id' i (ae.mono fun _ h => h.1)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le tp.le, sub_zero, mul_comm] at e
    exact e
  · exact ⟨1,one_pos,fun ν hν => (ne ⟨ν,hν⟩).elim⟩

end Unified.Local17.Physical
