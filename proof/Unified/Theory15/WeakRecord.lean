import Unified.Theory15.Riesz
import Unified.Theory15.RecordLaw

/- The filter argument and integral measurability are adapted from Actual 0fab9adc,
SHEClosed.Conditional.WeakPaths and Jumps. The inducing argument follows
Actual.MeasureSequence and ReadingsLaw. Use our compact tests and the
Foundation Laplace code in place of the Actual smooth generators. -/
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal CompactlySupported BoundedContinuousFunction
noncomputable section
namespace Unified.Theory15

def RecordDense {ι : Type*} (F : ι → C_c(ℝ, ℝ)) : Prop :=
  ∀ g : C_c(ℝ, ℝ), ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x, |g x - F i x| ≤ ε

variable {ι α : Type*} {F : ι → C_c(ℝ, ℝ)}
    {l : Filter α} {μ : α → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}

theorem orbitApprox (f : FiniteMeasure ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g b : FiniteMeasure ℝ → ℝ,
      Tendsto (fun i => g (μ i)) l (𝓝 (g ν)) ∧
      Tendsto (fun i => b (μ i)) l (𝓝 (b ν)) ∧
      (∀ η, dist (f η) (g η) ≤ b η) ∧ b ν < ε) :
    Tendsto (fun i => f (μ i)) l (𝓝 (f ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,b,hg,hb,he,hs⟩ := h (ε/3) (by positivity)
  filter_upwards [hb.eventually (gt_mem_nhds hs),
    Metric.tendsto_nhds.mp hg (ε/3) (by positivity)] with i hi hi'
  refine (dist_triangle4 _ (g (μ i)) (g ν) _).trans_lt ?_
  rw [dist_comm (g ν)]
  linarith [he (μ i), he ν]

theorem orbitCompact (hd : RecordDense F)
    (hm : Tendsto (fun i => (μ i).toMeasure.real univ) l (𝓝 (ν.toMeasure.real univ)))
    (hy : ∀ j, Tendsto (fun i => ∫ x, F j x ∂μ i) l (𝓝 (∫ x, F j x ∂ν)))
    (g : C_c(ℝ, ℝ)) :
    Tendsto (fun i => ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν)) := by
  apply orbitApprox (fun η => ∫ x, g x ∂η)
  intro ε hε
  let B := ν.toMeasure.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨j,hj⟩ := hd g (ε/B) (div_pos hε hB)
  refine ⟨fun η => ∫ x, F j x ∂η, fun η => ε/B * η.toMeasure.real univ, hy j,
    hm.const_mul _, fun η => ?_, ?_⟩
  · rw [dist_eq_norm, ← integral_sub g.integrable (F j).integrable]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hj x)
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hB)).trans_eq
      (div_mul_cancel₀ _ hB.ne')

theorem orbitCutoff (ν : FiniteMeasure ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : C_c(ℝ, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      c * (ν.toMeasure.real univ - ∫ x, χ x ∂ν) < ε := by
  have he (n : ℕ) : ∃ χ : C_c(ℝ, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : ℝ, |x| ≤ n → χ x = 1 := by
    obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) isClosed_empty (by simp)
    exact ⟨⟨f,hc⟩,hb,fun x hx => hf (abs_le.mp hx)⟩
  choose χ hb hχ using he
  have ht : Tendsto (fun n => ∫ x, χ n x ∂ν) atTop (𝓝 (∫ _x : ℝ, (1 : ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (χ n).integrable.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
      exact (hb n x).2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
        with n hn using (hχ n x hn).symm
  simp only [integral_const, smul_eq_mul, mul_one] at ht
  have hs := (ht.const_sub (ν.toMeasure.real univ)).const_mul c
  rw [sub_self, mul_zero] at hs
  obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  exact ⟨χ n, hb n, hn⟩

theorem RecordDense.tendsto_weak (hd : RecordDense F)
    (hm : Tendsto (fun i => (μ i).toMeasure.real univ) l (𝓝 (ν.toMeasure.real univ)))
    (hy : ∀ j, Tendsto (fun i => ∫ x, F j x ∂μ i) l (𝓝 (∫ x, F j x ∂ν))) :
    Tendsto μ l (𝓝 ν) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply orbitApprox (fun η => ∫ x, f x ∂η)
  intro ε hε
  obtain ⟨χ,hχ,hs⟩ := orbitCutoff ν ‖f‖ hε
  let g : C_c(ℝ, ℝ) :=
    ⟨⟨fun x => f x * χ x, f.continuous.mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩
  refine ⟨fun η => ∫ x, g x ∂η, fun η => ‖f‖ * (η.toMeasure.real univ - ∫ x, χ x ∂η),
    orbitCompact hd hm hy g,
    (hm.sub (orbitCompact hd hm hy χ)).const_mul _, fun η => ?_, hs⟩
  rw [dist_eq_norm, ← integral_sub (f.integrable _) g.integrable]
  have hi := (integrable_const (μ := η.toMeasure) (1 : ℝ)).sub χ.integrable
  have he : ∀ᵐ x ∂η.toMeasure, ‖f x - g x‖ ≤ ‖f‖ * (1 - χ x) := by
    filter_upwards with x
    change ‖f x - f x * χ x‖ ≤ _
    rw [← mul_one_sub, norm_mul, Real.norm_eq_abs (1 - χ x),
      abs_of_nonneg (sub_nonneg.mpr (hχ x).2)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (sub_nonneg.mpr (hχ x).2)
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖f‖) he).trans_eq ?_
  rw [integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) χ.integrable]
  simp

theorem recordPair (f : ℝ →ᵇ ℝ) :
    Measurable (fun μ : FiniteMeasure ℝ => ∫ y, f y ∂μ) := by
  have h : Measurable (fun μ : FiniteMeasure ℝ => μ.toMeasure) := measurable_subtypeVal
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)]
  exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp h).ennreal_toReal.sub
    ((Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp h).ennreal_toReal


theorem recordSequence : ∃ F : ℕ → C_c(ℝ, ℝ), RecordDense F := by
  choose S cs ds using fun n : ℕ => denseTests (-n) n
  obtain ⟨d,hd⟩ := ((countable_iUnion cs).insert (0 : C_c(ℝ, ℝ))).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨d,fun g ε hε => ?_⟩
  obtain ⟨k,hg⟩ := compactBox g
  obtain ⟨t,ht,_,he⟩ := ds k g hg ε hε
  obtain ⟨i,rfl⟩ : t ∈ range d := hd ▸ (Or.inr (mem_iUnion.mpr ⟨k,ht⟩) :
    t ∈ insert (0 : C_c(ℝ, ℝ)) (⋃ i, S i))
  exact ⟨i,he⟩

def recordProbe : ℕ → ℝ →ᵇ ℝ
  | 0 => 1
  | i+1 => (recordSequence.choose i).toBoundedContinuousFunction

def weakRead (M : FiniteMeasure ℝ) : ℕ → ℝ := fun i => ∫ x, recordProbe i x ∂M

theorem weakRead_mass (M : FiniteMeasure ℝ) : weakRead M 0 = M.toMeasure.real univ := by
  simp [weakRead,recordProbe]

theorem weakRead_meas : Measurable weakRead :=
  Measurable.of_eval fun i => recordPair (recordProbe i)

theorem weakRead_cont : Continuous weakRead :=
  continuous_pi fun i => FiniteMeasure.continuous_iff_forall_continuous_integral.mp
    continuous_id (recordProbe i)

theorem weakRead_inducing : Topology.IsInducing weakRead := by
  apply Topology.isInducing_iff_nhds.mpr
  intro M
  refine le_antisymm (tendsto_iff_comap.mp (weakRead_cont.tendsto M)) ?_
  let l := comap weakRead (𝓝 (weakRead M))
  have h (i) : Tendsto (fun N => weakRead N i) l (𝓝 (weakRead M i)) :=
    ((continuous_apply i).tendsto (weakRead M)).comp (tendsto_comap (f:=weakRead))
  have ht : Tendsto id l (𝓝 M) := by
    refine recordSequence.choose_spec.tendsto_weak ?_ (fun j => ?_)
    · simpa only [weakRead_mass,id_eq] using h 0
    exact h (j+1)
  exact tendsto_id'.mp ht

theorem stateBorel : BorelSpace (FiniteMeasure ℝ) := by
  have hopen : OpensMeasurableSpace (FiniteMeasure ℝ) := by
    refine ⟨?_⟩
    apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨V,hV,rfl⟩ := weakRead_inducing.isOpen_iff.mp hU
    exact weakRead_meas hV.measurableSet
  refine ⟨le_antisymm ?_ hopen.borel_le⟩
  have hc : Continuous Resolve.code := by
    apply continuous_pi
    intro i
    have ct : Continuous (fun μ : FiniteMeasure ℝ => Gaussian.pair μ (Resolve.probe i)) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (Resolve.probe i)
    exact (Real.continuous_exp.comp ct.neg).subtype_mk _
  have h : Measurable[borel (FiniteMeasure ℝ)] (id : FiniteMeasure ℝ → FiniteMeasure ℝ) :=
    @Resolve.measurable_of_code _ (borel _) id
      (hc.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq))
  exact fun _ he => h he

theorem stateSecondCountable : SecondCountableTopology (FiniteMeasure ℝ) :=
  weakRead_inducing.secondCountableTopology

theorem recordBorel : BorelSpace (ℕ → FiniteMeasure ℝ) := by
  let := stateBorel
  let := stateSecondCountable
  infer_instance

end Unified.Theory15
