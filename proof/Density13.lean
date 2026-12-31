import Version13
import Unified.MildDensity
import Unified.GaussianClock
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

theorem flip_ae [IsProbabilityMeasure μ] {Q : ℝ × Ω → Prop} {t : ℝ}
    (mq : MeasurableSet {p | Q p}) (h : ∀ᵐ o ∂μ, ∀ᵐ s ∂clockVol t, Q (s,o)) :
    ∀ᵐ p ∂ST μ t, Q p := by
  have h' : ∀ᵐ p ∂μ.prod (clockVol t), Q p.swap :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap mq)).mpr h
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'

-- Countable cuts as in Unified.MildDensity.ext_rat (private there).
theorem cuts {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (he : ∀ q : ℚ, m (Iic (q:ℝ)) = n (Iic (q:ℝ))) : m = n := by
  apply Measure.ext_of_Iic
  intro a
  obtain ⟨q,hq,hgt,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  let S := fun i => Iic (q i : ℝ)
  have ha : Antitone S := fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast hq.antitone h)
  have hS : (⋂ i, S i) = Iic a := by
    ext x
    rw [mem_iInter,mem_Iic]
    exact ⟨fun h => ge_of_tendsto ht (Eventually.of_forall h),
      fun h i => h.trans (hgt i).le⟩
  have lim (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Tendsto (ρ ∘ S) atTop (𝓝 (ρ (Iic a))) := by
    rw [← hS]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
      ha ⟨0,measure_ne_top _ _⟩
  exact tendsto_nhds_unique (lim m) ((lim n).congr' (Eventually.of_forall fun i => (he (q i)).symm))

theorem regular [IsProbabilityMeasure μ]
    (path : Unified.Paths.PathData μ F α ν X u) (hT : D.T = T)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o) :
    ∀ᵐ z ∂ST μ D.T, D.m z = ac (field u z) ∧ Measurable (field u z) ∧
      (∀ y, 0 ≤ field u z y) ∧ Integrable (field u z) ∧ Integrable (fun y => field u z y ^ 2) := by
  rw [hT]
  have mr := actual_meas path.predictable
  have me (B : Set ℝ) (mb : MeasurableSet B) :
      ∀ᵐ z ∂ST μ T, D.m z B = ac (field u z) B := by
    apply flip_ae
    · apply measurableSet_eq_fun ((Measure.measurable_coe mb).comp D.m.measurable)
      simp only [ac,withDensity_apply _ mb]
      exact mr.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict B)
    filter_upwards [ver,Unified.Mild.current_density path T] with o ho hd
    filter_upwards [hd] with t ht
    rw [ho.1 t,ht]
    simp only [ac,field,Unified.Paths.densityMeasure,ENNReal.ofReal_coe_nnreal]
  have sq : ∀ᵐ z ∂ST μ T, (∫⁻ y, ‖field u z y ^ 2‖ₑ) < ∞ := by
    apply flip_ae
    · exact measurableSet_lt ((mr.pow_const (2:ℕ)).eNorm.lintegral_prod_right') measurable_const
    filter_upwards [ver] with o ho
    have hi := ho.2.isq
    unfold Unified.Clock.spaceTime at hi
    filter_upwards [hi.prod_right_ae] with t ht
    simpa only [en,Real.rpow_two,HasFiniteIntegral] using ht.hasFiniteIntegral
  have hm : ∀ᵐ z ∂ST μ T, IsFiniteMeasure (D.m z) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ver] with z hz
    rw [hz.1 z.1]
    infer_instance
  filter_upwards [me univ MeasurableSet.univ,ae_all_iff.mpr (fun q : ℚ =>
    me (Iic (q:ℝ)) measurableSet_Iic),sq,hm] with z hz hc hs hf
  have hf' : IsFiniteMeasure (ac (field u z)) := ⟨hz ▸ measure_lt_top (D.m z) univ⟩
  have m : Measurable (field u z) := mr.comp (measurable_const.prodMk measurable_id)
  refine ⟨cuts hc,m,fun y => (u z.1.toNNReal z.2 y).2,⟨m.aestronglyMeasurable,?_⟩,
    ⟨(m.pow_const 2).aestronglyMeasurable,hs⟩⟩
  have h := measure_lt_top (ac (field u z)) univ
  rw [ac,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  simpa only [HasFiniteIntegral,Real.eNorm_eq_ofReal_abs,field,abs_of_nonneg (NNReal.coe_nonneg _)] using h
