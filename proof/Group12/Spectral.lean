import Unified.DotTakeover.Zoom18.OrdinaryImports

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical

namespace SHEUnified.Group12
universe v

variable {K : Law} {α γ b k ρ : ℝ}

/-- A single price works for every dominated witness. This also supplies the
    integrability needed when the eigenfunction is squared inside readQ. -/
theorem actual_squares (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc b 1, ∀ μ : FM, ∀ G : FM → ℝ,
      Measurable G → (∀ ν, 0 ≤ G ν ∧ G ν ≤ wide ν) →
      Integrable (fun ν => G ν ^ 2) (full K (powerIndex α γ) s μ) ∧
      readQ K focus (powerIndex α γ) s (fun ν => G ν ^ 2) μ ≤ C * wide μ ^ 2 := by
  obtain ⟨C,hC,sq⟩ := Unified.Local19.actual_short_squares actual hb
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  refine ⟨C,hC,?_⟩
  intro s hs μ G mg dom
  let Q := full K (powerIndex α γ) s μ
  have hh := sq s hs μ
  rw [restore_V] at hh
  have nn : 0 ≤ᵐ[Q] (fun ν => wide ν ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have iw : Integrable (fun ν => wide ν ^ 2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable
      (mw.pow_const (2:ℕ)).aestronglyMeasurable nn).mp
        (hh.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal iw nn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))] at hh
  have le (ν : FM) : G ν ^ 2 ≤ wide ν ^ 2 :=
    pow_le_pow_left₀ (dom ν).1 (dom ν).2 2
  have ig : Integrable (fun ν => G ν ^ 2) Q :=
    iw.mono_nonneg (mg.pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ le)
  rw [← full_read (mg.pow_const (2:ℕ))]
  exact ⟨ig,(integral_mono ig iw le).trans hh⟩

/-- The same orbit on the whole Ioc, with no smoothing at its omitted endpoint. -/
theorem holder_average {G : ℝ → FM → ℝ} {T D : ℝ} (ht : 0 < T)
    (int : ∀ μ, Integrable (fun t => G t μ) (volume.restrict (Ioc 0 T)))
    (osc : ∀ t ∈ Ioc 0 T, spectralHolder (G t) D (1/8)) :
    spectralHolder (average T G) D (1/8) := by
  intro μ ν
  let B := D * (1 + moment μ 128 + moment ν 128) ^ (1/2:ℝ) *
    moment (variation μ ν) 128 ^ (1/8:ℝ)
  have ic : Integrable (fun _ => B) (volume.restrict (Ioc (0:ℝ) T)) :=
    integrableOn_const (by finiteness)
  have hi := (int μ).sub (int ν)
  have ub : (∫ t in Ioc 0 T, |G t μ - G t ν|) ≤ ∫ _t in Ioc 0 T, B := by
    apply integral_mono_ae hi.abs ic
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact osc t h μ ν
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le,
    sub_zero, mul_comm] at ub
  unfold Unified.Local17.average
  rw [← sub_div, ← integral_sub (int μ) (int ν), abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  exact (abs_integral_le_integral_abs (f := fun t => G t μ - G t ν)).trans ub

/-- Preserve the actual normalization constant and the function it normalizes. -/
theorem normalize_holder {A : FM → ℝ} {D S : ℝ}
    (pos : positiveBoxes A) (m : Measurable A)
    (bd : ∀ μ, 0 ≤ A μ ∧ A μ ≤ D * restoreZero 0 V μ)
    (e : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, act (full K k s) A μ = s ^ ρ * A μ)
    (hs : 0 ≤ S) (osc : spectralHolder A S (1/8)) :
    let N := weightedNorm V (fun μ : State => A μ.val)
    let H := fun μ => A μ / N
    0 < N ∧ Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ ∧ H μ ≤ wide μ) ∧
      HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ) ∧
      ∃ R : ℝ, 0 ≤ R ∧ spectralHolder H R (1/8) := by
  let a := fun μ : State => A μ.val
  let N := weightedNorm V a
  let H := fun μ => A μ / N
  have hv : ∀ μ, 0 < V μ := weight_pos yp zn (1/4) 8
  have ub (μ : State) : |a μ| ≤ D * V μ := by
    rw [abs_of_nonneg (bd μ.val).1, ← restoreZero_val V μ]
    exact (bd μ.val).2
  letI : Nonempty State := inhabited_state
  have hn : HasWeightedNorm V a N :=
    isLUB_ciSup (show BddAbove (range fun x => |a x| / V x) from by
      refine ⟨D,?_⟩
      rintro _ ⟨x,rfl⟩
      exact (div_le_iff₀ (hv x)).mpr (ub x))
  obtain ⟨x⟩ := inhabited_state
  have np : 0 < N := pos_of_mul_pos_left
    ((abs_pos.mpr (positive_state pos x).ne').trans_le (hn.bound hv x)) (hv x).le
  have az : A 0 = 0 := by
    have t := (bd 0).2
    rw [restoreZero_zero, mul_zero] at t
    exact le_antisymm t (bd 0).1
  have h0 : H 0 = 0 := by simp [H,az]
  have hpos (μ) : 0 ≤ H μ := div_nonneg (bd μ).1 np.le
  have norm : HasWeightedNorm V (fun μ => H μ.val) 1 := hn.normalize_one np
  refine ⟨np,m.div_const N,h0,fun μ => ⟨hpos μ,?_⟩,norm,?_,?_,S/N,div_nonneg hs np.le,?_⟩
  · by_cases z : μ = 0
    · change H μ ≤ wide μ
      rw [z,h0,← restore_V,restoreZero_zero]
    have h := norm.bound hv ⟨μ,z⟩
    change |H μ| ≤ 1 * V ⟨μ,z⟩ at h
    rw [abs_of_nonneg (hpos μ),one_mul] at h
    exact h.trans_eq (weight_formula ⟨μ,z⟩)
  · intro L hl
    obtain ⟨c,hc,low⟩ := pos L hl
    exact ⟨c/N,div_pos hc np,fun μ hμ => div_le_div_of_nonneg_right (low μ hμ) np.le⟩
  · intro s h μ
    rw [← full_read (m.div_const N), act, integral_div, ← mul_div_assoc, ← e s h]
    rfl
  · intro μ ν
    change |A μ / N - A ν / N| ≤ _
    rw [← sub_div, abs_div, abs_of_pos np, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (osc μ ν) np.le

/-- A single physical law, a fixed discrete eigenfunction and its explicit
    normalized log-period average. No short-scale order or moment assumption. -/
theorem actual_period_holder (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hr : 0 ≤ ρ) {F : State → ℝ}
    (lim : discreteLimit K (powerIndex α γ) b (b^ρ) (1/8) F)
    (pos : positiveBoxes (restoreZero 0 F)) :
    let k := powerIndex α γ
    let A := average (-Real.log b) (zoomOrbit (full K k) (restoreZero 0 F) ρ)
    let N := weightedNorm V (fun μ : State => A μ.val)
    let H := fun μ => A μ / N
    0 < N ∧ Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ ∧ H μ ≤ wide μ) ∧
      HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ) ∧
      (∃ R : ℝ, 0 ≤ R ∧ spectralHolder H R (1/8)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (1/2:ℝ) 1, ∀ μ : FM,
        Integrable (fun ν => H ν ^ 2) (full K k s μ) ∧
        readQ K focus k s (fun ν => H ν ^ 2) μ ≤ C * wide μ ^ 2 := by
  let k := powerIndex α γ
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨starts,unit,_⟩ := actual_states actual
  have z := actual_scaling actual
  obtain ⟨mk,_,ck,joint,heat⟩ :=
    state_interface starts (fun μ => (unit μ).2.1) z
  letI : ∀ t, IsMarkovKernel (K t) := mk
  have sem := scale_law z ck
  have hits := short_hits_of_access starts sem bi (ZoomAccess.actual_each actual b hb)
  obtain ⟨C,hC,sq⟩ := Unified.Local19.actual_short_squares actual bi
  have bound := short_bound bi lim heat hC sq
  have mo := orbit_joint joint (restore_meas lim.2.1) k
  have ap := average_pos bi hr lim pos heat hits mo bound
  have nn := full_pos lim
  have eig (μ) : act (full K k b) (restoreZero 0 F) μ = b ^ ρ * restoreZero 0 F μ := by
    obtain ⟨_,_,_,_,_,_,mf,_,e⟩ := lim
    exact (full_read mf _ _).trans (e μ)
  obtain ⟨ma,⟨D,_,bd⟩,rel⟩ :=
    zoom_period_averaging bi (Real.sqrt_nonneg C) nn
      (fun s hs μ => (full_mass k μ (heat s hs μ)).le) mo (full_comp lim sem heat) eig bound
  have coupling : Unified.Theory09.ShortOrder.{0} K k b := by
    unfold k
    rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
    · exact Unified.Theory09.ordered_power_short_order.{v} (i := none) hg bi
    · exact Unified.Theory09.ordered_power_short_order.{v} (i := some a) hg bi
  obtain ⟨L,hL,os⟩ := Unified.Theory09.short_orbit_holder bi
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (power_half actual)) hC sq
    (fun s hs => heat s ⟨hb.1.trans_le hs.1,hs.2⟩) coupling lim
  let T := -Real.log b
  let G := zoomOrbit (full K k) (restoreZero 0 F) ρ
  have ht : 0 < T := neg_pos.mpr (Real.log_neg bi.1 bi.2)
  have mg : Measurable (Function.uncurry G) :=
    (measurable_const.mul measurable_fst).exp.mul mo
  have win (t : ℝ) (h : t ∈ Ioc 0 T) : Real.exp (-t) ∈ Icc b 1 := by
    refine ⟨(Real.exp_log hb.1).symm.le.trans (Real.exp_le_exp.mpr ?_),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1.le)⟩
    have h' := h.2
    unfold T at h'
    linarith
  have int (μ : FM) : Integrable (fun t => G t μ) (volume.restrict (Ioc 0 T)) := by
    let B := Real.exp (ρ*T) * (Real.sqrt C * restoreZero 0 V μ)
    have ic : Integrable (fun _ => B) (volume.restrict (Ioc (0:ℝ) T)) :=
      integrableOn_const (by finiteness)
    apply ic.mono' (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have hh : 0 ≤ act (full K k (Real.exp (-t))) (restoreZero 0 F) μ :=
      integral_nonneg nn
    change ‖Real.exp (ρ*t) * act (full K k (Real.exp (-max t 0))) (restoreZero 0 F) μ‖ ≤ B
    rw [max_eq_left h.1.le,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hh)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hr))
      (bound _ (win t h) μ) hh (Real.exp_pos _).le
  have hos : spectralHolder (average T G) (Real.exp (ρ*T)*L) (1/8) := by
    apply holder_average ht int
    intro t h μ ν
    unfold G zoomOrbit
    rw [max_eq_left h.1.le, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hr))
      (os _ (win t h) μ ν) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    ring
  obtain ⟨np,mH,zH,dom,nH,pH,eH,hH⟩ :=
    normalize_holder ap ma bd rel (mul_nonneg (Real.exp_pos _).le hL) hos
  obtain ⟨B,hB,all⟩ := actual_squares actual (b := 1/2) (by constructor <;> norm_num)
  exact ⟨np,mH,zH,dom,nH,pH,eH,hH,B,hB,fun s hs μ => all s hs μ _ mH dom⟩


end SHEUnified.Group12
end

#check SHEUnified.Group12.actual_squares
#print axioms SHEUnified.Group12.actual_squares
#check SHEUnified.Group12.holder_average
#print axioms SHEUnified.Group12.holder_average
#check SHEUnified.Group12.normalize_holder
#print axioms SHEUnified.Group12.normalize_holder
#check SHEUnified.Group12.actual_period_holder
#print axioms SHEUnified.Group12.actual_period_holder
