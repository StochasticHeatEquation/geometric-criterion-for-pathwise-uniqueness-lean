import Unified.Local18.FocusVariation
import Unified.Local18.SiteTest
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
abbrev FM := FiniteMeasure ℝ

theorem common_lower_variation (U V Y : FM)
    (hu : (Y : Measure ℝ) ≤ U) (hv : (Y : Measure ℝ) ≤ V) :
    ((U : Measure ℝ).toSignedMeasure - (V : Measure ℝ).toSignedMeasure).totalVariation ≤
      ((U : Measure ℝ) - (Y : Measure ℝ)) + ((V : Measure ℝ) - (Y : Measure ℝ)) := by
  let u := (U : Measure ℝ) - (Y : Measure ℝ)
  let v := (V : Measure ℝ) - (Y : Measure ℝ)
  letI : IsFiniteMeasure u := isFiniteMeasure_of_le _ Measure.sub_le
  letI : IsFiniteMeasure v := isFiniteMeasure_of_le _ Measure.sub_le
  have eu : u + (Y : Measure ℝ) = U := Measure.sub_add_cancel_of_le hu
  have ev : v + (Y : Measure ℝ) = V := Measure.sub_add_cancel_of_le hv
  have h : (U : Measure ℝ).toSignedMeasure - (V : Measure ℝ).toSignedMeasure =
      u.toSignedMeasure - v.toSignedMeasure := by
    rw [← Measure.toSignedMeasure_congr eu,← Measure.toSignedMeasure_congr ev,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  rw [h,SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_sub_le.trans
    (by rw [Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure])

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℝ → ℝ} {B : ℝ}

theorem bounded_pair_integrable (mg : Measurable g) (pg : ∀ x, 0 ≤ g x)
    (bg : ∀ x, g x ≤ B) (U : FM) :
    Integrable g (U : Measure ℝ) :=
  Integrable.of_bound mg.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (pg x)]
    exact bg x)

theorem mean_pairing (mg : Measurable g) (pg : ∀ x, 0 ≤ g x)
    (bg : ∀ x, g x ≤ B) {X : Ω → FM} (mx : Measurable X)
    {ρ : FM} (e : P.bind (fun ω => (X ω : Measure ℝ)) = ρ) :
    Integrable (fun ω => ∫ z, g z ∂(X ω : Measure ℝ)) P ∧
      (∫ ω, ∫ z, g z ∂(X ω : Measure ℝ) ∂P) = ∫ z, g z ∂(ρ : Measure ℝ) := by
  have mX : Measurable (fun ω => (X ω : Measure ℝ)) := measurable_subtypeVal.comp mx
  have int (η : FM) : Integrable g (η : Measure ℝ) := bounded_pair_integrable mg pg bg η
  have pe (ω : Ω) : 0 ≤ ∫ z, g z ∂(X ω : Measure ℝ) := integral_nonneg pg
  have L : (∫⁻ ω, ENNReal.ofReal (∫ z, g z ∂(X ω : Measure ℝ)) ∂P) =
      ENNReal.ofReal (∫ z, g z ∂(ρ : Measure ℝ)) := by
    trans ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (g z) ∂(X ω : Measure ℝ) ∂P
    · exact lintegral_congr fun ω => ofReal_integral_eq_lintegral_ofReal (int (X ω)) (ae_of_all _ pg)
    rw [← Measure.lintegral_bind mX.aemeasurable mg.ennreal_ofReal.aemeasurable,e,
      ofReal_integral_eq_lintegral_ofReal (int ρ) (ae_of_all _ pg)]
  have i : Integrable (fun ω => ∫ z, g z ∂(X ω : Measure ℝ)) P :=
    ⟨((Unified.Local18.measurable_pairing mg pg).comp mx).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ pe)).mpr (L.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ pe)] at L
  exact ⟨i,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg pe) (integral_nonneg pg)).mp L⟩

theorem common_lower_test (mg : Measurable g) (pg : ∀ x, 0 ≤ g x)
    (bg : ∀ x, g x ≤ B) (U V Y : FM)
    (hu : (Y : Measure ℝ) ≤ U) (hv : (Y : Measure ℝ) ≤ V) :
    (∫ z, g z ∂((U : Measure ℝ).toSignedMeasure - (V : Measure ℝ).toSignedMeasure).totalVariation) ≤
      (∫ z, g z ∂(U : Measure ℝ)) + (∫ z, g z ∂(V : Measure ℝ)) -
        2 * (∫ z, g z ∂(Y : Measure ℝ)) := by
  let u := (U : Measure ℝ) - (Y : Measure ℝ)
  let v := (V : Measure ℝ) - (Y : Measure ℝ)
  letI : IsFiniteMeasure u := isFiniteMeasure_of_le _ Measure.sub_le
  letI : IsFiniteMeasure v := isFiniteMeasure_of_le _ Measure.sub_le
  have eu : u + (Y : Measure ℝ) = U := Measure.sub_add_cancel_of_le hu
  have ev : v + (Y : Measure ℝ) = V := Measure.sub_add_cancel_of_le hv
  have iu : Integrable g u := bounded_pair_integrable mg pg bg ⟨u,inferInstance⟩
  have iv : Integrable g v := bounded_pair_integrable mg pg bg ⟨v,inferInstance⟩
  have iy := bounded_pair_integrable mg pg bg Y
  have le := integral_mono_measure (common_lower_variation U V Y hu hv) (ae_of_all _ pg) (iu.add_measure iv)
  rw [integral_add_measure iu iv] at le
  have a : (∫ z, g z ∂u) + (∫ z, g z ∂(Y : Measure ℝ)) = ∫ z, g z ∂(U : Measure ℝ) := by
    rw [← integral_add_measure iu iy,eu]
  have b : (∫ z, g z ∂v) + (∫ z, g z ∂(Y : Measure ℝ)) = ∫ z, g z ∂(V : Measure ℝ) := by
    rw [← integral_add_measure iv iy,ev]
  linarith

-- This conditional reduction is NOT the original halfline-mark-loss result;
-- construct common killed Y on original shared marks and prove its mean separately.
theorem halfline_loss_reduce (mg : Measurable g) (pg : ∀ x, 0 ≤ g x)
    (bg : ∀ x, g x ≤ B) {U V Y : Ω → FM}
    (mu : Measurable U) (mv : Measurable V) (my : Measurable Y)
    (ho : ∀ᵐ ω ∂P, (Y ω : Measure ℝ) ≤ U ω ∧ (Y ω : Measure ℝ) ≤ V ω)
    {ρ κ : FM}
    (eu : P.bind (fun ω => (U ω : Measure ℝ)) = ρ)
    (ev : P.bind (fun ω => (V ω : Measure ℝ)) = ρ)
    (ey : P.bind (fun ω => (Y ω : Measure ℝ)) = κ) :
    (∫ ω, ∫ z, g z ∂((U ω : Measure ℝ).toSignedMeasure - (V ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ z, g z ∂(ρ : Measure ℝ)) - ∫ z, g z ∂(κ : Measure ℝ)) := by
  obtain ⟨iu,eu'⟩ := mean_pairing mg pg bg mu eu
  obtain ⟨iv,ev'⟩ := mean_pairing mg pg bg mv ev
  obtain ⟨iy,ey'⟩ := mean_pairing mg pg bg my ey
  let f := fun ω => ∫ z, g z ∂((U ω : Measure ℝ).toSignedMeasure - (V ω : Measure ℝ).toSignedMeasure).totalVariation
  have fm : Measurable f :=
    (Unified.Local18.measurable_pairing mg pg).comp
      (Unified.Local18.Focus.variationMeas mu mv)
  have hf : ∀ᵐ ω ∂P, ‖f ω‖ ≤
      (∫ z, g z ∂(U ω : Measure ℝ)) + (∫ z, g z ∂(V ω : Measure ℝ)) -
        2 * (∫ z, g z ∂(Y ω : Measure ℝ)) := by
    filter_upwards [ho] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg pg)]
    exact common_lower_test mg pg bg _ _ _ hω.1 hω.2
  have hsum : Integrable (fun ω =>
      (∫ z, g z ∂(U ω : Measure ℝ)) + (∫ z, g z ∂(V ω : Measure ℝ)) -
        2 * (∫ z, g z ∂(Y ω : Measure ℝ))) P := (iu.add iv).sub (iy.const_mul 2)
  have fi := hsum.mono' fm.aestronglyMeasurable hf
  have he := integral_mono_ae fi hsum (hf.mono fun _ h => (le_abs_self _).trans h)
  have hsep := integral_sub (iu.add iv) (iy.const_mul 2)
  simp only [Pi.add_apply] at hsep
  rw [hsep,integral_add iu iv,integral_const_mul,eu',ev',ey'] at he
  dsimp only [f] at he
  linarith

#print axioms common_lower_variation
#print axioms mean_pairing
#print axioms common_lower_test
#print axioms halfline_loss_reduce
end SHEClosed.Actual.Takeover.Halfline
