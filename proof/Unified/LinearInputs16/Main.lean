import Unified.LinearInputs16.Discount
import Unified.LinearInputs16.Read
import Unified.LinearInputs16.Drift
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

/-- Weighted L2 operator norm evaluated on one representative. -/
def normη (P : Measure Ω) (T : ℝ≥0) (η : ℝ) (u : ScalarField Ω) :=
  energy P T η u ^ (1/2:ℝ)

def scaled (η : ℝ) (u : ScalarField Ω) (z : Ω × Plane) :=
  w (η/2) z.2 * slice u z.1 z.2

lemma norm_eq [SFinite P] (hu : PredictableField F u) (T : ℝ≥0) (η : ℝ) :
    normη P T η u = eLpNorm (scaled η u) 2 (P.prod (Clock.spaceTime T)) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (scaled η u) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H:=u) hu)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable]
  simp only [normη,energy,cost,scaled,ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]

lemma norm_add [SFinite P] (hu : PredictableField F u) (hv : PredictableField F v)
    (T : ℝ≥0) (η : ℝ) :
    normη P T η (u+v) ≤ normη P T η u + normη P T η v := by
  have he : scaled η (u+v) = scaled η u + scaled η v := by
    funext z
    simp only [scaled,slice,Pi.add_apply,mul_add]
  rw [norm_eq (show PredictableField F (u+v) from Measurable.add hu hv),norm_eq hu,norm_eq hv,he]
  exact eLpNorm_add_le (by norm_num)

def noiseRate (a : ℝ≥0) (L η : ℝ) :=
  Real.sqrt coeff * Real.sqrt (a:ℝ) * L * η ^ (-(1/4):ℝ)

lemma noiseRate_sq (a : ℝ≥0) (hL : 0 ≤ L) (hη : 0 < η) :
    ENNReal.ofReal (noiseRate a L η) ^ 2 = (a : ℝ≥0∞) * factor η L := by
  have h := coeff_pos
  rw [noiseRate,← ENNReal.ofReal_pow (by positivity)]
  have hh : (η ^ (-(1/4):ℝ)) ^ 2 = (Real.sqrt η)⁻¹ := by
    rw [← Real.rpow_mul_natCast hη.le,show (-(1/4):ℝ) * ((2 : ℕ):ℝ) = -(1/2) by norm_num,
      Real.rpow_neg hη.le,Real.sqrt_eq_rpow]
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt h.le,Real.sq_sqrt a.coe_nonneg,hh,
    factor,← ENNReal.ofReal_pow hL,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul a.coe_nonneg]
  congr 1
  ring

lemma root_sq (x : ℝ≥0∞) : (x^2) ^ (1/2:ℝ) = x := by
  rw [← ENNReal.rpow_natCast_mul]; norm_num

lemma norm_of_energy {D : ℝ≥0∞} (he : energy P T η v ≤ D^2 * energy P T η u) :
    normη P T η v ≤ D * normη P T η u := by
  unfold normη
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),root_sq]

lemma pot_norm (R : Rows A) (hc : Multiplier F D c C) (hu : PredictableField F u)
    (hη : 0 < η) :
    normη P T η (pot R T c u) ≤ ENNReal.ofReal (2*C/η) * normη P T η u := by
  apply norm_of_energy
  rw [energy,energy,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [cost_congr (pot_eq R T c u ω)]
  exact drift_bound A hc hu ω hη T

lemma noise_norm (B : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hu : FieldL2 P F T u) (hη : 0 < η) (hf : energy P T η u ≠ ∞) :
    normη P T η (Past.field B A b u) ≤ ENNReal.ofReal (noiseRate B.a L η) * normη P T η u := by
  apply norm_of_energy
  rw [noiseRate_sq _ hb.nonneg hη,mul_assoc]
  refine le_trans (le_of_eq ?_) (noise_bound B A hb hu hη hf)
  apply lintegral_congr_ae
  filter_upwards [Past.field_eq B A b u hb hu] with ω hw
  exact cost_congr hw η

def K (B : Integral P F T) (R : Rows A) (b c u : ScalarField Ω) :=
  Past.field B A b u + pot R T c u

theorem maps (B : Integral P F T) (ha : ScalarAdapted B) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    FieldL2 P F T (K B R b c u) ∧
      ∀ᵐ ω ∂P, slice (K B R b c u) ω =ᵐ[Clock.spaceTime T]
        value A c u (B.vector (drive A T b u) T) ω := by
  have h1 := Past.field_maps B A b u hb hu ha
  have h2 := pot_maps R hc hu
  refine ⟨⟨Measurable.add h1.pred h2.pred,?_⟩,?_⟩
  · filter_upwards [h1.mem,h2.mem] with ω h k using h.add k
  · filter_upwards [Past.field_eq B A b u hb hu] with ω hw
    exact hw.add (pot_eq R T c u ω)

theorem linear_mild_inputs [SFinite P] (B : Integral P F T) (ha : ScalarAdapted B) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    FieldL2 P F T (K B R b c u) ∧
    (∀ᵐ ω ∂P, slice (K B R b c u) ω =ᵐ[Clock.spaceTime T]
        value A c u (B.vector (drive A T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η u ≠ ∞ →
      normη P T η (K B R b c u) ≤ ENNReal.ofReal
        (Real.sqrt coeff * Real.sqrt (B.a:ℝ) * L * η ^ (-(1/4):ℝ) + 2*C/η) * normη P T η u := by
  obtain ⟨hm,he⟩ := maps B ha R hb hc hu
  refine ⟨hm,he,?_⟩
  intro η hη hf
  have h1 := coeff_pos
  have h2 := hb.nonneg
  have h3 := hc.nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact (norm_add (P := P) (Past.field_pred B A b u hb hu ha) (pot_pred R T hc.pred hu.pred)
    T η).trans (add_le_add (noise_norm B A hb hu hη hf) (pot_norm R hc hu.pred hη))

end Unified.LinearInputs16

