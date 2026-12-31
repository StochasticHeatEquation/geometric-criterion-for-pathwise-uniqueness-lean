import K3BackwardEvent
import K3Weight
open ProbabilityTheory
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable


theorem backward_tail {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (F : Filtration ℝ≥0 m) (E : Set Ω) (δ : ℝ≥0) (_ : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2))
      (X : ℝ≥0 → Ω → State) (J : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0),
      MeasurableSet[F 0] E → Measurable (X 0) → Measurable (X δ) →
      (∀ᵐ ω ∂Q.restrict E, heatMoment (X 0 ω) 128 ≤ M) →
      J 0 =ᵐ[Q] (fun _ => 0) →
      (∀ᵐ w ∂Q, ∀ s, Tendsto (fun r => J r w) (𝓝[>] s) (𝓝 (J s w))) →
      IsLocalizingSequence F σ Q → (∀ n, Martingale (stoppedProcess J (σ n)) F Q) →
      (∀ s ≤ δ, ∀ᵐ w ∂Q, heatMoment (X s w) (128-127*(δ:ℝ)-s) ≤
         heatMoment (X 0 w) (128-127*(δ:ℝ)) + J s w) →
      (∫⁻ ω in E, ENNReal.ofReal (zoomY δ k (X δ ω)) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E ∧
      Q ({ω | R < zoomY δ k (X δ ω)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by
  have cp : 0 ≤ cost k M := by unfold cost; positivity
  let R := (cost k M + 1)/τ
  have rp : 0 < R := by unfold R; positivity
  refine ⟨R,rp,?_⟩
  intro Ω m Q _ F E d hd X J σ me mx my start z rc hσ hj dom
  let δ : ℝ := d
  change δ ∈ Ioc (0:ℝ) (1/2) at hd
  let A := fun ω => startTest δ k (X 0 ω)
  let B := fun ω => zoomY δ k (X d ω)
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

  let a := (1-δ)^(-k)
  have ap : 0 ≤ a := Real.rpow_nonneg (by linarith [hd.2]) _
  have pos (s) (hs : s ≤ d) : ∀ᵐ w ∂Q, 0 ≤ A w + a * J s w := by
    filter_upwards [dom s hs] with w hw
    have h := mul_nonneg ap ((heatMomentNonneg _ _).trans hw)
    rw [mul_add] at h
    exact h
  have fin : ∀ᵐ w ∂Q, B w ≤ A w + a * J d w := by
    filter_upwards [dom d le_rfl] with w hw
    have h := mul_le_mul_of_nonneg_left hw ap
    rw [mul_add,show 128-127*(d:ℝ)-d = (1-δ)*128 by unfold δ; ring] at h
    unfold B
    rw [zoomY_formula hd]
    exact h
  have zero : (fun w => a * J 0 w) =ᵐ[Q] fun _ => (0:ℝ) :=
    z.mono fun w hw => by simp only [hw,mul_zero]
  have bound' := Zoom.backward_event (J:=fun s w => a * J s w) me ia zero
    (rc.mono fun w hw s => tendsto_const_nhds.mul (hw s)) pos fin hσ
    (fun n => (hj n).smul a)
  have bd : (∫⁻ ω in E, ENNReal.ofReal (B ω) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E := by
    refine bound'.trans ?_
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


#print axioms backward_tail
end SHEUnified.K3.Physical