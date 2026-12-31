import SHEUnified.ZoomHitLower
import Unified.Theory09.OrderedPowerShortOrbit
import Unified.Local19.ActualShortSquares
import Unified.Local17.KernelScale
import Unified.Local17.PhysicalBridge

/-! The regular all-ratio eigenfunction is constructed here. We first
bound the whole orbit under short rescalings, integrate the *same* orbit
over one logarithmic period, and normalize that average by its own norm. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
universe v
variable {K : Law} {α γ k b ρ C S : ℝ} {F : State → ℝ}

/-- Regularity holds uniformly on the full short interval, including
the identity ratio and the other endpoint. -/
theorem actual_boundary_orbit_holder (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) {r : ℝ}
    (lim : discreteLimit K (powerIndex α γ) b r (1/8) F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc b 1,
      spectralHolder (act (full K (powerIndex α γ) s) (restoreZero 0 F)) L (1/8) := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨δ,hg,rfl,rfl,_⟩
  · exact (Theory09.ordered_power_short_orbit.{v} (i := none) hg hb).2 lim
  · exact (Theory09.ordered_power_short_orbit.{v} (i := some δ) hg hb).2 lim

set_option maxHeartbeats 1800000 in
theorem boundary_average_holder (hb : b ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ ρ)
    (nn : ∀ x, 0 ≤ restoreZero 0 F x)
    (joint : Measurable (fun p : ℝ × FM =>
      act (full K k (Real.exp (-max p.1 0))) (restoreZero 0 F) p.2))
    (bound : ∀ s ∈ Icc b 1, ∀ x, act (full K k s) (restoreZero 0 F) x ≤
      C * restoreZero 0 V x)
    (orb : ∀ s ∈ Icc b 1, spectralHolder (act (full K k s) (restoreZero 0 F)) S (1/8)) :
    spectralHolder (average (-Real.log b) (zoomOrbit (full K k) (restoreZero 0 F) ρ))
      (Real.exp (ρ * (-Real.log b)) * S) (1/8) := by
  let T := -Real.log b
  let G := zoomOrbit (full K k) (restoreZero 0 F) ρ
  let Q := volume.restrict (Ioc (0:ℝ) T)
  have tp : 0 < T := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  have mg : Measurable (Function.uncurry G) := (measurable_const.mul measurable_fst).exp.mul joint
  have mem : ∀ᵐ t ∂Q, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  have inside (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : Real.exp (-t) ∈ Icc b 1 := by
    refine ⟨?_,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)⟩
    apply (Real.exp_log hb.1).symm.le.trans
    exact Real.exp_le_exp.mpr (by have h := ht.2; unfold T at h; linarith)
  have integr (x : FM) : Integrable (fun t => G t x) Q := by
    let M := Real.exp (ρ*T) * (C * restoreZero 0 V x)
    have ib : Integrable (fun _ => M) Q := integrableOn_const (by finiteness)
    have both : ∀ᵐ t ∂Q, 0 ≤ G t x ∧ G t x ≤ M := by
      filter_upwards [mem] with t ht
      unfold G zoomOrbit M
      rw [max_eq_left ht.1.le]
      exact ⟨mul_nonneg (Real.exp_pos _).le (integral_nonneg nn),
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hp))
          (bound _ (inside t ht) x) (integral_nonneg nn) (Real.exp_pos _).le⟩
    exact ib.mono_nonneg (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  intro μ ν
  let R := (Real.exp (ρ*T) * S) * (1 + moment μ 128 + moment ν 128) ^ (1/2:ℝ) *
    moment (variation μ ν) 128 ^ (1/8:ℝ)
  have bd : ∀ᵐ t ∂Q, ‖G t μ - G t ν‖ ≤ R := by
    filter_upwards [mem] with t ht
    have step := orb _ (inside t ht) μ ν
    unfold G zoomOrbit
    rw [max_eq_left ht.1.le,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hp))
      step (abs_nonneg _) (Real.exp_pos _).le
    simpa only [R,mul_assoc] using h
  have ir : Integrable (fun _ => R) Q := integrableOn_const (by finiteness)
  have ub : ‖∫ t, G t μ - G t ν ∂Q‖ ≤ ∫ _t, R ∂Q :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((integr μ).sub (integr ν)).norm ir bd)
  rw [integral_sub (integr μ) (integr ν),Real.norm_eq_abs] at ub
  have c : (∫ _t, R ∂Q) = R*T := by
    unfold Q
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le tp.le,sub_zero,mul_comm]
  change |(∫ t, G t μ ∂Q)/T - (∫ t, G t ν ∂Q)/T| ≤ R
  rw [← sub_div,abs_div,abs_of_pos tp,div_le_iff₀ tp]
  exact ub.trans_eq c

/-- Retain the particular function in the normalization proof so the
seminorm bound survives the rescaling. -/
theorem normalize_boundary_average {A : FM → ℝ}
    (pos : positiveBoxes A) (m : Measurable A)
    (bd : ∀ μ, 0 ≤ A μ ∧ A μ ≤ C * restoreZero 0 V μ)
    (reg : spectralHolder A S (1/8)) (hs : 0 ≤ S)
    (e : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, act (full K k s) A μ = s ^ ρ * A μ) :
    ∃ G : FM → ℝ, Measurable G ∧ G 0 = 0 ∧ (∀ μ, 0 ≤ G μ) ∧
      HasWeightedNorm V (fun μ => G μ.val) 1 ∧ positiveBoxes G ∧
      (∃ D, 0 ≤ D ∧ spectralHolder G D (1/8)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  let a := fun μ : State => A μ.val
  let D := weightedNorm V a
  have hv : ∀ μ, 0 < V μ := weight_pos yp zn (1/4) 8
  have ub (μ : State) : |a μ| ≤ C * V μ := by
    rw [abs_of_nonneg (bd μ.val).1,← restoreZero_val V μ]
    exact (bd μ.val).2
  let _ : Nonempty State := inhabited_state
  have hn : HasWeightedNorm V a D :=
    isLUB_ciSup (show BddAbove (range fun x => |a x| / V x) from by
      refine ⟨C,?_⟩
      rintro _ ⟨x,rfl⟩
      exact (div_le_iff₀ (hv x)).mpr (ub x))
  obtain ⟨μ⟩ := inhabited_state
  have dp : 0 < D := pos_of_mul_pos_left
    ((abs_pos.mpr (positive_state pos μ).ne').trans_le (hn.bound hv μ)) (hv μ).le
  have az : A 0 = 0 := by
    have t := (bd 0).2
    rw [restoreZero_zero,mul_zero] at t
    exact le_antisymm t (bd 0).1
  refine ⟨fun μ => A μ / D,m.div_const D,by simp [az],fun x => div_nonneg (bd x).1 dp.le,
    hn.normalize_one dp,?_,⟨S/D,div_nonneg hs dp.le,?_⟩,?_⟩
  · intro L hl
    obtain ⟨c,hc,low⟩ := pos L hl
    exact ⟨c/D,div_pos hc dp,fun x hx => div_le_div_of_nonneg_right (low x hx) dp.le⟩
  · intro x y
    change |A x / D - A y / D| ≤ _
    rw [← sub_div,abs_div,abs_of_pos dp]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right (reg x y) dp.le
  · intro s h x
    rw [← full_read (m.div_const D),act,integral_div,← mul_div_assoc,← e s h]
    rfl

set_option maxHeartbeats 2600000 in
/-- All ratios, normalization, positivity and Holder regularity refer to
one and the same function. The input is an actual discrete limit at b. -/
theorem actual_boundary_average (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hp : 0 ≤ ρ)
    (lim : discreteLimit K (powerIndex α γ) b (b ^ ρ) (1/8) F)
    (pos : positiveBoxes (restoreZero 0 F)) :
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      (∃ D, 0 ≤ D ∧ spectralHolder G D (1/8)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s G μ = s ^ ρ * G μ := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  let k := powerIndex α γ
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have z := actual_scaling actual
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ E he
    rw [Kernel.comp_apply,(unit μ).2.1 t s]
  have sl := scale_law z sem
  have law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ := fun s hs μ => (starts μ).heat s hs
  have access := SHEUnified.ZoomHits.event_access actual b hb
  have hit := short_hits_of_access starts sl bi access
  obtain ⟨C,_,_,bound⟩ := Local19.actual_short_bound actual bi
  obtain ⟨L,hl,orb⟩ := actual_boundary_orbit_holder actual bi lim
  have nn := full_pos lim
  have mf : Measurable (restoreZero 0 F) := restore_meas lim.2.1
  have joint := orbit_joint (joint_of_scaling z) mf k
  have ap := average_pos bi hp lim pos law hit joint (bound lim)
  have ho := boundary_average_holder bi hp nn joint (bound lim) orb
  have comp := full_comp lim sl law
  have short := bound lim
  obtain ⟨_,_,_,_,_,_,_,_,step⟩ := lim
  have eig (μ) : act (full K k b) (restoreZero 0 F) μ = b ^ ρ * restoreZero 0 F μ :=
    (full_read mf _ _).trans (step μ)
  obtain ⟨ma,⟨_,_,bd⟩,rel⟩ := zoom_period_averaging bi (Real.sqrt_nonneg C) nn
    (fun s hs μ => (full_mass k μ (law s hs μ)).le) joint comp eig short
  obtain ⟨G,mg,gz,gn,norm,pg,holder,eg⟩ :=
    normalize_boundary_average ap ma bd ho (mul_nonneg (Real.exp_pos _).le hl) rel
  have upper (μ : State) : G μ.val ≤ V μ := by
    have u := norm.bound (weight_pos yp zn (1/4) 8) μ
    simpa only [abs_of_nonneg (gn μ.val),one_mul] using u
  refine ⟨G,mg,weak_measurable mg,gz,fun μ => ⟨gn μ,?_⟩,
    fun μ h => positive_state pg ⟨μ,h⟩,?_,pg,holder,eg⟩
  · by_cases h : μ = 0
    · rw [h,gz,← restore_V,restoreZero_zero]
    exact (upper ⟨μ,h⟩).trans_eq (weight_formula ⟨μ,h⟩)
  · let _ : Nonempty State := inhabited_state
    have a := norm.eq
    unfold weightedNorm at a
    simp_rw [abs_of_nonneg (gn _)] at a
    rw [← restore_V]
    simp only [restoreZero_val]
    exact a

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.actual_boundary_orbit_holder
#print axioms Unified.Local17.Physical.actual_boundary_orbit_holder
#check @Unified.Local17.Physical.boundary_average_holder
#print axioms Unified.Local17.Physical.boundary_average_holder
#check @Unified.Local17.Physical.normalize_boundary_average
#print axioms Unified.Local17.Physical.normalize_boundary_average
#check @Unified.Local17.Physical.actual_boundary_average
#print axioms Unified.Local17.Physical.actual_boundary_average
