import Unified.Theory11.Mecke
import Unified.Local16.RootMoment

/-! Signed, bounded record tests of an actual deterministic compensated
integral. The comparison is needed only where the mark weight is nonzero. -/
noncomputable section
open Set Filter MeasureTheory Topology Unified.Stable Unified.Shift
open scoped NNReal ENNReal
open Unified.Theory11
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α : Index}
    (N : MarkedPRM α P F) (A : Window α) (w : Point → ℝ)

def mass (ν : Measure Point) := ∫ p in A.carrier, w p ∂ν

theorem mass_pos (hw : ∀ p, 0 ≤ w p) (ν : Measure Point) :
    0 ≤ mass A w ν := integral_nonneg hw

theorem mass_ofReal (hm : Measurable w) (hp : ∀ p, 0 ≤ w p)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B)
    (ν : Measure Point) (hν : ν A.carrier ≠ ∞) :
    ENNReal.ofReal (mass A w ν) = ∫⁻ p in A.carrier, ENNReal.ofReal (w p) ∂ν := by
  have : IsFiniteMeasure (ν.restrict A.carrier) := isFiniteMeasure_restrict.mpr hν
  exact ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)) (ae_of_all _ hp)

set_option maxHeartbeats 420000 in
/-- This identity permits signed final tests by adding a constant afterwards. -/
theorem mass_test (hm : Measurable w) (hp : ∀ p, 0 ≤ w p)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) (hi : Integrable (fun ω => mass A w (N.N ω)) P)
    {G : Measure Point → ℝ} (hg : Measurable G) (hG : ∀ ν, 0 ≤ G ν)
    {C : ℝ} (hc : ∀ ν, ‖G ν‖ ≤ C) :
    ENNReal.ofReal (∫ ω, mass A w (N.N ω) * G (N.N ω) ∂P) =
      ∫⁻ p in A.carrier, ∫⁻ ω,
        ENNReal.ofReal (w p) * ENNReal.ofReal (G (N.N ω + Measure.dirac p)) ∂P ∂intensity α := by
  let f := fun z : Point × Measure Point => ENNReal.ofReal (w z.1) * ENNReal.ofReal (G z.2)
  have hf : Measurable f := (hm.comp measurable_fst).ennreal_ofReal.mul
    (hg.comp measurable_snd).ennreal_ofReal
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have gi : Integrable (fun ω => mass A w (N.N ω) * G (N.N ω)) P :=
    hi.mul_bdd (hg.comp hn).aestronglyMeasurable (ae_of_all _ fun ω => hc (N.N ω))
  rw [ofReal_integral_eq_lintegral_ofReal gi
    (ae_of_all _ fun ω => mul_nonneg (mass_pos A w hp _) (hG _))]
  have he := Insertion.mecke N A hf
  dsimp only [f] at he
  rw [← he]
  apply lintegral_congr_ae
  filter_upwards [Insertion.window_finite N A] with ω hω
  rw [ENNReal.ofReal_mul (mass_pos A w hp (N.N ω)),
    mass_ofReal A w hm hp hb _ hω,lintegral_mul_const _ hm.ennreal_ofReal]

theorem mean_mass (hm : Measurable w) (hp : ∀ p, 0 ≤ w p)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) (hi : Integrable (fun ω => mass A w (N.N ω)) P) :
    (∫ ω, mass A w (N.N ω) ∂P) = mass A w (intensity α) := by
  have he := mass_test N A w hm hp hb hi (G:=fun _ => 1) measurable_const
    (fun _ => zero_le_one) (C:=1) (fun _ => (norm_one (α:=ℝ)).le)
  have eq : ENNReal.ofReal (∫ ω, mass A w (N.N ω) ∂P) =
      ENNReal.ofReal (mass A w (intensity α)) := by
    rw [mass_ofReal A w hm hp hb _ A.finite]
    simpa using he
  apply le_antisymm
  · exact (ENNReal.ofReal_le_ofReal_iff (mass_pos A w hp _)).mp eq.le
  · exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => mass_pos A w hp _)).mp eq.ge

theorem mecke_sign (hm : Measurable w) (hp : ∀ p, 0 ≤ w p)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B)
    (hi : Integrable (fun ω => mass A w (N.N ω) - mass A w (intensity α)) P)
    {G : Measure Point → ℝ} (hg : Measurable G) {C : ℝ} (hc : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, w p ≠ 0 → ∀ᵐ ω ∂P,
      G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    (∫ ω, (mass A w (N.N ω) - mass A w (intensity α)) * G (N.N ω) ∂P) ≤ 0 := by
  let X := fun ω => mass A w (N.N ω)
  let u := mass A w (intensity α)
  have hi' : Integrable X P := by
    exact (hi.add (integrable_const u)).congr (ae_of_all _ fun ω => sub_add_cancel (X ω) u)
  have hmean : (∫ ω, X ω ∂P) = u := mean_mass N A w hm hp hb hi'
  let J := fun ν => G ν + C
  have hj : Measurable J := hg.add measurable_const
  have hj' (ν) : 0 ≤ J ν := by
    have h := hc ν
    rw [Real.norm_eq_abs] at h
    unfold J
    linarith [(abs_le.mp h).1]
  have hjb (ν) : ‖J ν‖ ≤ C + ‖C‖ :=
    (norm_add_le _ _).trans (add_le_add (hc ν) le_rfl)
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have ij : Integrable (fun ω => J (N.N ω)) P :=
    Integrable.of_bound (hj.comp hn).aestronglyMeasurable _ (ae_of_all _ fun ω => hjb _)
  have hle : (∫ ω, X ω * J (N.N ω) ∂P) ≤ u * ∫ ω, J (N.N ω) ∂P := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mass_pos A w hp _) (integral_nonneg fun _ => hj' _))).mp
    rw [mass_test N A w hm hp hb hi' hj hj' hjb,ENNReal.ofReal_mul (mass_pos A w hp _),
      mass_ofReal A w hm hp hb _ A.finite,ofReal_integral_eq_lintegral_ofReal ij
        (ae_of_all _ fun ω => hj' _),← lintegral_mul_const _ hm.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae ho] with p h
    erw [← lintegral_const_mul _ (hj.comp hn).ennreal_ofReal]
    by_cases he : w p = 0
    · simp [he]
    apply lintegral_mono_ae
    filter_upwards [h he] with ω hω
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (add_le_add hω (le_refl C))) _
  have hz : (∫ ω, (X ω-u) * J (N.N ω) ∂P) ≤ 0 := by
    simp_rw [sub_mul]
    erw [integral_sub (hi'.mul_bdd (hj.comp hn).aestronglyMeasurable
        (ae_of_all _ fun ω => hjb (N.N ω))) (ij.const_mul u),integral_const_mul]
    exact sub_nonpos.mpr hle
  have hzero : (∫ ω, (X ω-u) * C ∂P) = 0 := by
    rw [integral_mul_const,integral_sub hi' (integrable_const _),hmean]
    simp
  simp only [J,mul_add] at hz
  erw [integral_add (hi.mul_bdd (hg.comp hn).aestronglyMeasurable
    (ae_of_all _ fun ω => hc (N.N ω))) (hi.mul_const C),hzero,add_zero] at hz
  exact hz

end DotCM.Cells

#check @DotCM.Cells.mecke_sign
#print axioms DotCM.Cells.mean_mass
#print axioms DotCM.Cells.mecke_sign
