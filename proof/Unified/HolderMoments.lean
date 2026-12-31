import Unified.HolderInterior

/-! A uniform conditional estimate for the value and scaled increments
at a positive horizon, simultaneously over heat lags and stopping rules. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

def EndpointMoments (Q : Measure Ω) (τ : Ω → WithTop ℝ≥0) (X : Paths.Process Ω)
    (D : ℝ≥0) (q H : ℝ) (K : ℝ≥0∞) : Prop :=
  (∀ ε ∈ Ioc (0:ℝ) 1, (∫⁻ ω in {ω | (D : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal |evolve (X D ω) ε 0| ^ q ∂Q) ≤ K) ∧
  (∀ x z ε : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
    (∫⁻ ω in {ω | (D : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |(evolve (X D ω) ε x - evolve (X D ω) ε z) / |x-z|^H| ^ q ∂Q) ≤ K)

theorem uncenter [IsProbabilityMeasure Q] {v w : Ω → ℝ} {E : Set Ω}
    (hq : 1 ≤ q) {M : ℝ} (hw : ∀ᵐ ω ∂Q, |w ω| ≤ M)
    (h : (∫⁻ ω in E, ENNReal.ofReal |v ω - w ω| ^ q ∂Q) ≤ C) :
    (∫⁻ ω in E, ENNReal.ofReal |v ω| ^ q ∂Q) ≤
      (2:ℝ≥0∞)^(q-1) * (ENNReal.ofReal M ^ q + C) := by
  have hd := ENNReal.rpow_lt_top_of_nonneg
    (x:=(2:ℝ≥0∞)) (sub_nonneg.mpr hq) (by simp)
  refine le_trans (b:=∫⁻ ω in E, (2:ℝ≥0∞)^(q-1) *
    (ENNReal.ofReal M ^ q + ENNReal.ofReal |v ω - w ω| ^ q) ∂Q) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae hw] with ω hh
    rw [mul_add]
    exact (power_triangle hq (v ω) (w ω)).trans (add_le_add
      (mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hh) (zero_le_one.trans hq)) _)
      le_rfl)
  rw [lintegral_const_mul' _ _ hd.ne,lintegral_add_left measurable_const,setLIntegral_const]
  exact mul_le_mul_right (add_le_add (mul_le_of_le_one_right' prob_le_one) h) _

theorem uniform_moments (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjq : j < q) (hH : 0 < H)
    (hH' : H < min 1 ((3-a)/a)) (hC : C < ∞) (L : ℕ) :
    ∃ Z : ℝ≥0∞, Z < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0} {X : Paths.Process Ω}
      {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → Q ≪ P →
      (∀ᵐ ω ∂Q, ((ξ ω).mass : ℝ) ≤ L) →
      (∫⁻ p, source Q τ u j D p) < ∞ → IsStoppingTime F τ →
      ValueBound Q τ ξ X u D a j q C → IncrementBound Q τ ξ X u D a j q H C →
      EndpointMoments Q τ X D q H Z := by
  obtain ⟨Z,hZ,hz⟩ := uniform_costs hD ha ha2 hj hj2 hjq hH hH' hC L
  have hq := hj.trans hjq.le
  have ht := NNReal.coe_pos.mpr hD
  obtain ⟨R,_,hr⟩ := start_difference hD (hH'.le.trans (min_le_left _ _)) L
  let M := max R ((Real.sqrt D)⁻¹ * L)
  refine ⟨(2:ℝ≥0∞)^(q-1) * (ENNReal.ofReal M ^ q + C * (1+Z)),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq) (by simp))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hq)
        ENNReal.ofReal_ne_top, ENNReal.mul_lt_top hC (by finiteness)⟩),?_⟩
  intro Ω m P Q _ _ F _ u τ X ξ h hf hQ hL hi hτ hv hinc
  obtain ⟨hs,hd⟩ := hz h hf hQ hL hi hτ hv
  constructor
  · intro ε he
    refine uncenter (w:=fun ω => evolve (ξ ω) ((D:ℝ)+ε) 0) hq ?_ ?_
    · filter_upwards [hL] with ω hw
      exact (evolve_mass_le hw ht (le_add_of_nonneg_right he.1.le) 0).trans (le_max_right ..)
    exact (hv D le_rfl ε he 0).trans (mul_le_mul_right (add_le_add le_rfl (hs ε he 0)) _)
  intro x z ε hx he
  refine uncenter (w:=fun ω => (evolve (ξ ω) ((D:ℝ)+ε) x -
      evolve (ξ ω) ((D:ℝ)+ε) z) / |x-z|^H) hq ?_ ?_
  · filter_upwards [hL] with ω hw
    exact (hr x z ε hx he _ hw).trans (le_max_left ..)
  simp only [← sub_div]
  exact (hinc x z ε hx he).trans (mul_le_mul_right (add_le_add le_rfl (hd x z ε hx he)) _)

end Unified.Regular
