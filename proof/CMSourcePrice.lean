import CMSourceGain
import CMBranchMoments

/-! Conditional source moments on the stable marked branch. The
remaining estimates concern only the unedited sample V (extended by
zero off the low event). No conditional moment of the edited mass
itself is needed as an input. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

open DotCM.Mix (cond_sum)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s : ℝ≥0} {ξ γ q M m₀ R : ℝ}

theorem gain_parameters (hm : 0 < m₀) (hM : 0 ≤ M) (hg : 0 < γ) (hq : 1 < q) :
    ∃ R ξ₀ : ℝ, 0 < R ∧ 0 < ξ₀ ∧
      ∀ ξ ∈ Icc 0 ξ₀, R^(1-γ)*ξ^γ + R^(1-q)*M ≤ m₀/2 := by
  let d := 4*(M+1)/m₀
  have hd : 0 < d := by unfold d; positivity
  let R := d ^ (q-1)⁻¹
  have hr : 0 < R := Real.rpow_pos_of_pos hd _
  have he : R^(1-q) = d⁻¹ := by
    rw [show 1-q = -(q-1) by ring,Real.rpow_neg hr.le]
    exact congrArg Inv.inv (Real.rpow_inv_rpow hd.le (by linarith))
  have h1 : R^(1-q)*M ≤ m₀/4 := by
    rw [he,inv_mul_le_iff₀ hd]
    unfold d
    field_simp
    linarith
  let e := m₀/4 / R^(1-γ)
  have h0 : 0 < e := by unfold e; positivity
  refine ⟨R,e^γ⁻¹,hr,by positivity,?_⟩
  intro x hx
  have h2 : R^(1-γ)*x^γ ≤ m₀/4 := by
    apply (le_div_iff₀' (by positivity : 0 < R^(1-γ))).mp
    exact (Real.rpow_le_rpow hx.1 hx.2 hg.le).trans_eq (Real.rpow_inv_rpow h0.le hg.ne')
  linarith

theorem cost_pair (hc : 1 < c) (hz : z ∈ Icc 1 c) (hl : rank a c z < 1/2)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q) (hr : 0 < R)
    (hu : 0 ≤ u) :
    let d := unrank a c (rank a c z + 1/2)-z
    let y := active ξ γ u * d
    0 ≤ y ∧ y ≤ (c-1) * (1+u^q) ∧ y^q ≤ (c-1)^q*(1+u^q) ∧
    u ≤ (R^(1-γ)*ξ^γ + (R^(1-γ)/gain a c)*y) + R^(1-q)*u^q := by
  intro d y
  have h0 := gain_pos a hc
  have hc' := sub_pos.mpr hc
  obtain ⟨hd,hd'⟩ := gain_bounds a hc hz hl
  obtain ⟨hp,hb⟩ := active_bounds hξ hg.le hg'.le hu
  have h1 : 0 ≤ y := mul_nonneg hp (h0.le.trans hd)
  have h2 : y ≤ (c-1)*u^γ := by
    rw [mul_comm]
    exact mul_le_mul hb hd' (h0.le.trans hd) (by positivity)
  have aux (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ q) : u^p ≤ 1+u^q := by
    rcases le_total u 1 with hx|hx
    · exact (Real.rpow_le_one hu hx hp).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le hx hp').trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨h1,h2.trans (mul_le_mul_of_nonneg_left (aux γ hg.le (hg'.trans hq).le) hc'.le),
    (Real.rpow_le_rpow h1 h2 (zero_le_one.trans hq.le)).trans ?_,?_⟩
  · rw [Real.mul_rpow hc'.le (by positivity),← Real.rpow_mul hu]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact aux _ (by positivity) (mul_le_of_le_one_left (zero_le_one.trans hq.le) hg'.le)
  · apply (cutoff_estimate hξ hg.le hg'.le hq hr hu).trans
    have h3 : active ξ γ u ≤ y / gain a c :=
      (le_div_iff₀ h0).mpr (mul_le_mul_of_nonneg_left hd hp)
    rw [mul_add,add_comm (_ * active ξ γ u),div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))) le_rfl

def changedMass (a : Index) (c ξ γ : ℝ) (V Z : Ω → ℝ) (ω : Ω) :=
  active ξ γ (V ω) * (unrank a c (rank a c (Z ω) + 1/2) - Z ω)

theorem changed_meas (c ξ γ : ℝ) {V Z : Ω → ℝ} (hv : Measurable V) (hz : Measurable Z) :
    Measurable (changedMass a c ξ γ V Z) := by
  have m1 := (unrank_meas a c).comp (((rank_meas a c).comp hz).add_const (1/2))
  have m2 : Measurable (fun ω => active ξ γ (V ω)) := by unfold active; fun_prop
  exact m2.mul (m1.sub hz)

end DotCM.Gate
#check @DotCM.Gate.gain_parameters
#print axioms DotCM.Gate.gain_parameters
#check @DotCM.Gate.cost_pair
#print axioms DotCM.Gate.cost_pair
#check @DotCM.Gate.changed_meas
#print axioms DotCM.Gate.changed_meas
