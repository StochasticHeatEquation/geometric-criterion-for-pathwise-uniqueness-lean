import Unified.Theory13.Comparison
import Unified.Theory12.SiteOrder

/-! A bounded integrand for the exact cutoff defect on a fixed lattice.
The bound uses no second moment, also when α γ = 1 or α = 2. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Unified.Theory13.DC30

variable {D : Finset ℤ} {l α ε ξ γ v : ℝ} {e x w : State} {κ : Measure ℝ}

def Represents (κ : Measure ℝ) (ξ γ α : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Integrable (remainder r) κ ∧
    exponent ξ γ α r = ∫ z, remainder r z ∂κ

theorem rem_nonneg (r z : ℝ) : 0 ≤ remainder r z := by
  unfold remainder
  linarith [Real.add_one_le_exp (-(r*z))]

theorem first_cut (hε : 0 < ε) (hr : Represents κ ξ γ α) :
    Integrable (fun z => z) (κ.restrict (Ici ε)) := by
  have h := (hr (2/ε) (by positivity)).1.restrict (s := Ici ε)
  refine (h.const_mul ε).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  have hz' : ε ≤ z := hz
  rw [Real.norm_of_nonneg (hε.le.trans hz')]
  unfold remainder
  have he : ε * (2/ε * z) = 2*z := by
    rw [← mul_assoc, mul_div_cancel₀ _ hε.ne']
  linarith only [hz',he, mul_nonneg hε.le (Real.exp_pos (-(2/ε*z))).le]

theorem trunc_le (hr : Represents κ ξ γ α) {r : ℝ} (hn : 0 ≤ r) :
    0 ≤ truncated κ ε r ∧ truncated κ ε r ≤ exponent ξ γ α r := by
  rw [(hr r hn).2]
  exact ⟨integral_nonneg (rem_nonneg _),
    setIntegral_le_integral (hr r hn).1 (ae_of_all _ (rem_nonneg _))⟩

theorem continuous_cut (hε : 0 < ε) (hr : Represents κ ξ γ α) :
    ContinuousOn (truncated κ ε) (Ici 0) := by
  intro r _
  refine continuousWithinAt_of_dominated
    (F := fun a z => remainder a z) (μ := κ.restrict (Ici ε))
    (bound := fun z => (r+1)*z) ?_ ?_ ((first_cut hε hr).const_mul _) ?_
  · exact Eventually.of_forall fun a =>
      (show Continuous (remainder a) by unfold remainder; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show r < r+1 by linarith))] with a ha ha'
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    have h0 : 0 ≤ a := ha
    have hz' : 0 ≤ z := hε.le.trans hz
    have h1 : a ≤ r+1 := (show a < r+1 from ha').le
    rw [Real.norm_of_nonneg (rem_nonneg a z)]
    unfold remainder
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h0 hz')),
      mul_le_mul_of_nonneg_right h1 hz']
  · exact ae_of_all _ fun z =>
      (show Continuous (fun a => remainder a z) by unfold remainder; fun_prop).continuousWithinAt

theorem laplace_le_one (hl : 0 < l) (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    laplace D l x w ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le
    (Finset.sum_nonneg fun i hi => mul_nonneg (hx i hi) (hw i hi))))

/-- Split at one. For the quadratic part use (u/2) exp(-u/2) ≤ 1. -/
theorem exp_damp {u : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ α) (ha' : α ≤ 2) :
    Real.exp (-u) * u ^ α ≤ 4 := by
  rcases le_total u 1 with h | h
  · have h₁ := Real.rpow_le_one hu h ha
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    exact (mul_le_one₀ h₂ (Real.rpow_nonneg hu _) h₁).trans (by norm_num)
  have h₁ := Real.rpow_le_rpow_of_exponent_le h ha'
  rw [Real.rpow_two] at h₁
  have ht : u/2 * Real.exp (-(u/2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ u/2 * Real.exp (-(u/2))) ht 2
  calc
    _ ≤ Real.exp (-u) * u ^ 2 := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    _ = 4 * (u/2 * Real.exp (-(u/2)))^2 := by
      rw [show Real.exp (-u) = Real.exp (-(u/2)) * Real.exp (-(u/2)) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    _ ≤ 4 := by linarith

def lip (ξ γ : ℝ) := γ * ξ ^ (γ-1)

theorem damp_site (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) {i : ℤ} (hi : i ∈ D) :
    laplace D l x w * ((w i)^α * exponent ξ γ α (x i)) ≤
      (lip ξ γ / l)^α * 4 := by
  have hxi := hx i hi
  have hwi := hw i hi
  have hb := Theory12.sigma0_nonneg hξ hg (x i)
  have hb' : Theory12.sigma0 ξ γ (x i) ≤ lip ξ γ * x i := by
    have t := Theory12.sigma0_lip hξ hg hg' (x i) 0
    rw [Theory12.sigma0_zero,sub_zero,sub_zero,abs_of_nonneg hb,abs_of_nonneg hxi] at t
    exact t
  have hA : exponent ξ γ α (x i) = Theory12.sigma0 ξ γ (x i) ^ α := by
    simp only [exponent,Theory12.sigma0,max_eq_right hxi]
  let u := l * (x i * w i)
  let c := lip ξ γ / l
  have hu : 0 ≤ u := by unfold u; positivity
  have hc : 0 ≤ c := by unfold c lip; positivity
  have hp : laplace D l x w ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hl.le))
    exact Finset.single_le_sum (f := fun j => x j * w j)
      (fun j hj => mul_nonneg (hx j hj) (hw j hj)) hi
  have hs : w i * Theory12.sigma0 ξ γ (x i) ≤ c * u := by
    refine (mul_le_mul_of_nonneg_left hb' hwi).trans_eq ?_
    unfold c u
    rw [← mul_assoc (lip ξ γ / l) l, div_mul_cancel₀ _ hl.ne']
    ring
  rw [hA, ← Real.mul_rpow hwi hb]
  calc
    _ ≤ Real.exp (-u) * (c * u)^α :=
      mul_le_mul hp (Real.rpow_le_rpow (mul_nonneg hwi hb) hs ha)
        (Real.rpow_nonneg (mul_nonneg hwi hb) _) (Real.exp_pos _).le
    _ = c^α * (Real.exp (-u) * u^α) := by rw [Real.mul_rpow hc hu]; ring
    _ ≤ c^α * 4 := mul_le_mul_of_nonneg_left (exp_damp hu ha ha') (Real.rpow_nonneg hc _)

def budget (D : Finset ℤ) (l ξ γ α : ℝ) :=
  ∑ _i ∈ D, l * ((lip ξ γ / l)^α * 4)

theorem defect_bound (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hr : Represents κ ξ γ α)
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    0 ≤ defect D l α e (exponent ξ γ α) (truncated κ ε) x w ∧
    defect D l α e (exponent ξ γ α) (truncated κ ε) x w ≤ budget D l ξ γ α := by
  have hp : 0 ≤ laplace D l x w := (Real.exp_pos _).le
  have hc : 0 ≤ (lip ξ γ / l)^α * 4 := by unfold lip; positivity
  constructor
  · refine mul_nonneg (mul_nonneg hl.le hp) (Finset.sum_nonneg fun i hi => ?_)
    have hei : 0 ≤ e i := by rcases he i hi with h|h <;> simp [h]
    exact mul_nonneg (mul_nonneg hei (Real.rpow_nonneg (hw i hi) _))
      (sub_nonneg.mpr (trunc_le (ε := ε) hr (hx i hi)).2)
  · unfold defect budget
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases he i hi with hei|hei
    · rw [hei,zero_mul,zero_mul,mul_zero]
      exact mul_nonneg hl.le hc
    rw [hei,one_mul,mul_assoc l]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (damp_site hl ha ha' hξ hg hg' hx hw hi)) hl.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_self _ (trunc_le (ε := ε) hr (hx i hi)).1)
      (Real.rpow_nonneg (hw i hi) _)) hp

end Unified.Theory13.DC30
end

#check Unified.Theory13.DC30.rem_nonneg
#print axioms Unified.Theory13.DC30.rem_nonneg
#check Unified.Theory13.DC30.first_cut
#print axioms Unified.Theory13.DC30.first_cut
#check Unified.Theory13.DC30.trunc_le
#print axioms Unified.Theory13.DC30.trunc_le
#check Unified.Theory13.DC30.continuous_cut
#print axioms Unified.Theory13.DC30.continuous_cut
#check Unified.Theory13.DC30.laplace_le_one
#print axioms Unified.Theory13.DC30.laplace_le_one
#check Unified.Theory13.DC30.exp_damp
#print axioms Unified.Theory13.DC30.exp_damp
#check Unified.Theory13.DC30.damp_site
#print axioms Unified.Theory13.DC30.damp_site
#check Unified.Theory13.DC30.defect_bound
#print axioms Unified.Theory13.DC30.defect_bound
