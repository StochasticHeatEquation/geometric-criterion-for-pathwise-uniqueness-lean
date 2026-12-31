import Actual.Mass
open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {v u : Paths.Field Ω} {a : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}
    {μ : FiniteMeasure ℝ}

/-- The time-a.e. identities from averaged-identity, restricted to smooth
compact tests. The identity for the constant one will follow from cutoffs. -/
def Averaged (P : Measure Ω) (μ : FiniteMeasure ℝ) (v : Paths.Field Ω)
    (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ) * f y) = (∫ y, f y ∂μ) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (v s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
        H t.toNNReal (flat f.toBoundedContinuousFunction) ω

theorem tested (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (he : Averaged P μ v H) (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Integrable f (Paths.densityMeasure (v s.toNNReal ω)) ∧
        (∫ x, f x ∂Paths.densityMeasure (v s.toNNReal ω)) = Y μ v H ω f s.toNNReal := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
  obtain ⟨D,hD⟩ := f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hd
  filter_upwards [height_int hv hl,he f hf] with ω hw hy
  have hs : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Integrable (fun y => (v s.toNNReal ω y : ℝ)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
      (ae_restrict_iff' measurableSet_Ioc).mp (hw n).prod_right_ae)] with s hs hs'
    obtain ⟨n,hn⟩ := exists_nat_gt s
    exact hs n ⟨hs',by simpa using hn.le⟩
  filter_upwards [hs,hy,ae_restrict_mem measurableSet_Ioi] with s h' he' hs'
  have hm : Measurable (v s.toNNReal ω) :=
    (field_measurable F hv).comp (show Measurable (fun y : ℝ => (ω,s,y)) by fun_prop)
  rw [Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hm,
    integral_withDensity_eq_integral_smul hm]
  refine ⟨h'.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x),?_⟩
  rw [Y,(flow_integral hd.measurable hD hw _).2,Real.coe_toNNReal _ (mem_Ioi.mp hs').le]
  exact he'

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem noise_adapted (h : Realized P F a u H) (f : ℝ →ᵇ ℝ) :
    Adapted F (fun t => H t (flat f)) := by
  rcases h with ⟨_,_,j,rfl⟩|⟨_,_,_,hi⟩
  · exact fun t => j.noise_adapted (flat_good f) t
  · exact (hi _ (flat_good f)).2.1

theorem noise_cont (h : Realized P F a u H) (ha : a = 2) (f : ℝ →ᵇ ℝ) (ω : Ω) :
    Continuous (fun t => H t (flat f) ω) := by
  rcases h with ⟨_,_,j,rfl⟩|⟨α,_,hα,_⟩
  · exact j.noise_continuous (flat_good f) ω
  · exact (α.property.2.ne (hα.symm.trans ha)).elim

theorem reconstruct (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (h : Realized P F a u H) (hs : Tests P H) (he : Averaged P μ v H) :
    ∃ X : Paths.Process Ω, Paths.WeakData P F a μ X v ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ H ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y μ v H ω f t) ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z v → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  have hm : ∀ᵐ ω ∂P, IsCadlag (total μ H ω) :=
    (hs.path 1).mono fun _ hω => IsCadlag.const.add hω
  have hc (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
      ∀ᵐ ω ∂P, Continuous (fun t => (∫ x, f x ∂μ) + 1/2 * flowPair v (deriv (deriv f)) ω t) := by
    have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
    obtain ⟨D,hD⟩ := f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hd
    exact (height_int hv hl).mono fun ω hw =>
      continuous_const.add (continuous_const.mul (flow_cont hd.measurable hD hw))
  have hy (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
      ∀ᵐ ω ∂P, IsCadlag (Y μ v H ω f) := by
    filter_upwards [hc f hf,hs.path f.toBoundedContinuousFunction] with ω h1 h2 using h1.isCadlag.add h2
  have ham (t) : Measurable[F t] (fun ω => total μ H ω t) :=
    measurable_const.add (noise_adapted h 1 t)
  have hay (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t) :
      Measurable[F t] (fun ω => Y μ v H ω f t) := by
    have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
    exact (measurable_const.add (measurable_const.mul (flow_meas hv hd.measurable t))).add
      (noise_adapted h f.toBoundedContinuousFunction t)
  have hi (f : C_c(ℝ,ℝ)) (_ : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
      ∀ᵐ ω ∂P, Y μ v H ω f 0 = ∫ y, f y ∂μ := by
    filter_upwards [hs.zero f.toBoundedContinuousFunction] with ω hw
    simp [Y,flowPair,horizon,hw]
  have hg (ha : a = 2) : (∀ᵐ ω ∂P, Continuous (total μ H ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y μ v H ω f) :=
    ⟨ae_of_all _ fun ω => continuous_const.add (noise_cont h ha 1 ω),
      fun f hf => (hc f hf).mono fun ω hw => hw.add (noise_cont h ha f.toBoundedContinuousFunction ω)⟩
  obtain ⟨X,hX,h0,hcad,hg',hm',hy',hleft,hu⟩ := recover_from_tests_ucp P F v hv
    (total μ H) (Y μ v H) hm hy (tested hv hl he) ham hay (cutoff_prob μ hv hl h) μ a hi hg
  exact ⟨X,⟨hX,h0,ae_of_all _ hcad,hg',hv,hleft⟩,hm',hy',hu⟩

end SHEClosed.Actual
