import K3Physical
import K3Zoom
import ResidualClock

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def cost (k M : ℝ) := (1/2:ℝ)^(-k) * (Real.sqrt 128 / Real.sqrt 64 * M)

def startTest (δ k : ℝ) (ν : State) :=
  (1-δ)^(-k) * heatMoment ν (128-127*δ)

theorem start_bound {δ k M : ℝ} (hd : δ ∈ Ioc (0:ℝ) (1/2))
    (hk : 0 ≤ k) {ν : State} (hm : heatMoment ν 128 ≤ M) :
    startTest δ k ν ≤ cost k M := by
  let s := 128-127*δ
  have lo : 64 ≤ s := by unfold s; linarith [hd.2]
  have hi : s ≤ 128 := by unfold s; linarith [hd.1]
  have ps : 0 < s := by linarith
  have cp : 0 ≤ Real.sqrt 128 / Real.sqrt 64 := by positivity
  have integ (t : ℝ) (ht : 0 < t) : Integrable (heatKernel t) (ν : Measure ℝ) := by
    refine (integrable_const (heatKernel t 0)).mono' (continuous_heatKernel ht).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero ht _
  have lim : heatMoment ν s ≤ Real.sqrt 128 / Real.sqrt 64 * heatMoment ν 128 := by
    unfold heatMoment
    rw [← integral_const_mul]
    refine integral_mono (integ s ps) ((integ 128 (by norm_num)).const_mul _) ?_
    intro y
    exact (kernelCompare ps hi y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_le_sqrt lo))
      (heatKernel_nonneg _ _))
  have p : (1-δ)^(-k) ≤ (1/2:ℝ)^(-k) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hd.2]) (neg_nonpos.mpr hk)
  exact mul_le_mul p (lim.trans (mul_le_mul_of_nonneg_left hm cp))
    (heatMomentNonneg _ s) (by positivity)

def zoomY (δ k : ℝ) (ν : State) := heatMoment (zoomState ν (1-δ) k 0) 128

theorem zoomY_formula {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) (1/2)) (k : ℝ) (ν : State) :
    zoomY δ k ν = (1-δ)^(-k) * heatMoment ν ((1-δ)*128) :=
  zoom_moment ν (by linarith [hd.2]) (by norm_num) k

/-- Minc and Z are the stopped backward increment and stopped pairing
multiplied by the deterministic zoom factor. No integrability of the
unstopped terminal pairing or of the unweighted initial mass is assumed. -/
theorem event_control {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
      (E : Set Ω) (δ : ℝ) (_ : δ ∈ Ioc (0:ℝ) (1/2)) (X Y : Ω → State)
      (Z Minc : ℕ → Ω → ℝ),
      Measurable X → Measurable Y →
      (∀ᵐ ω ∂Q.restrict E, heatMoment (X ω) 128 ≤ M) →
      (∀ n, Integrable (Minc n) (Q.restrict E)) →
      (∀ n, (∫ ω in E, Minc n ω ∂Q) = 0) →
      (∀ n, AEMeasurable (Z n) (Q.restrict E)) →
      (∀ n, ∀ᵐ ω ∂Q.restrict E, 0 ≤ Z n ω ∧ Z n ω ≤ startTest δ k (X ω) + Minc n ω) →
      (∀ᵐ ω ∂Q.restrict E, Tendsto (fun n => Z n ω) atTop
        (𝓝 ((1-δ)^(-k) * heatMoment (Y ω) ((1-δ)*128)))) →
      (∫⁻ ω in E, ENNReal.ofReal (zoomY δ k (Y ω)) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E ∧
      Q ({ω | R < zoomY δ k (Y ω)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by
  have cp : 0 ≤ cost k M := by unfold cost; positivity
  let R := (cost k M + 1)/τ
  have rp : 0 < R := by unfold R; positivity
  refine ⟨R,rp,?_⟩
  intro Ω _ Q _ E δ hd X Y Z Minc mx my start im zero mz dom conv
  let A := fun ω => startTest δ k (X ω)
  let B := fun ω => zoomY δ k (Y ω)
  have ma : Measurable A := measurable_const.mul
    ((heat_cont (show 0 < 128-127*δ by linarith [hd.2])).measurable.comp mx)
  have mb : Measurable B := by
    unfold B
    simp_rw [zoomY_formula hd]
    exact measurable_const.mul
      ((heat_cont (show 0 < (1-δ)*128 by linarith [hd.2])).measurable.comp my)
  have bound : ∀ᵐ ω ∂Q.restrict E, A ω ≤ cost k M :=
    start.mono fun _ h => start_bound hd hk h
  have ia : Integrable A (Q.restrict E) := by
    refine (integrable_const (cost k M)).mono' ma.aestronglyMeasurable ?_
    filter_upwards [bound] with ω hω
    have hp : 0 < 1-δ := by linarith [hd.2]
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A ω from
      mul_nonneg (Real.rpow_nonneg hp.le _) (heatMomentNonneg _ _))]
  have cv : ∀ᵐ ω ∂Q.restrict E, Tendsto (fun n => Z n ω) atTop (𝓝 (B ω)) := by
    unfold B
    simp_rw [zoomY_formula hd]
    exact conv
  have bd : (∫⁻ ω in E, ENNReal.ofReal (B ω) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E := by
    refine (Zoom.stopped_event_fatou ia im zero mz dom cv).trans ?_
    refine (ENNReal.ofReal_le_ofReal (integral_mono_ae ia (integrable_const _) bound)).trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_comm,ENNReal.ofReal_mul cp,
      measureReal_def,Measure.restrict_apply_univ,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have large : ENNReal.ofReal (cost k M) ≤ ENNReal.ofReal τ * ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul ht.le]
    apply ENNReal.ofReal_le_ofReal
    unfold R
    rw [mul_div_cancel₀ _ ht.ne']
    linarith
  refine ⟨bd, (measure_mono ?_).trans (Zoom.past_event_tail mb.aemeasurable bd
    (ENNReal.ofReal_pos.mpr rp).ne' ENNReal.ofReal_ne_top large)⟩
  intro ω hω
  exact ⟨ENNReal.ofReal_le_ofReal (le_of_lt hω.1),hω.2⟩

#check event_control
#print axioms start_bound
#print axioms zoomY_formula
#print axioms event_control
end SHEUnified.K3.Physical
