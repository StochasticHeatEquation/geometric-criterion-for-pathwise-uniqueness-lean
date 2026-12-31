import L13Picard
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}
namespace Picard
open Unified.LinearInputs16.Unique


variable {z' : ScalarField Ω}

def SameUpTo (P : Measure Ω) (T : ℝ≥0) (σ : Ω → ℝ≥0) (u v : ScalarField Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p

lemma zero_energy (h : SameUpTo P T σ u v) (η : ℝ) :
    energy P T η (diffAt σ u v) = 0 := by
  unfold energy
  refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [h] with ω hw
  unfold cost
  refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [hw] with p hp
  have he : slice (diffAt σ u v) ω p = 0 := by
    by_cases h' : p.1.toNNReal ≤ σ ω
    · have hh := hp h'
      simp only [slice] at hh
      simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_left h',Pi.sub_apply,hh,sub_self]
    simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_right h']
  simp only [he,mul_zero,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

lemma zero_norm (hu : PredictableField F u) (h : normη P T η u = 0) :
    Global P T u 0 := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  rw [norm_eq hu] at h
  filter_upwards [Measure.ae_ae_of_ae_prod ((eLpNorm_eq_zero_iff two_ne_zero).mp h)] with ω hw
  filter_upwards [hw] with p hp
  change w (η/2) p * slice u ω p = 0 at hp
  exact (mul_eq_zero.mp hp).resolve_left (wp _ _).ne'

lemma carried {A : Heat} (hb : Multiplier F D b L)
    (hu : Group16Stop.FieldL2 P F T u) (hg : Global P T u (z + Past.field B A b u)) :
    Driven B univ A b u (slice z) := by
  refine ⟨hu,?_⟩
  filter_upwards [hg,Past.field_eq B A b u hb hu] with ω hw hh
  have hm := ae_mono (strip_le T (univ : Set ℝ))
  filter_upwards [hw.filter_mono hm,hh.filter_mono hm] with p hp he
  rw [hp,← he]
  rfl

lemma agree (ha : ScalarAdapted B) (hb : Multiplier F D b L)
    (hu : Group16Stop.FieldL2 P F T u) (hv : Group16Stop.FieldL2 P F T v)
    (hz : Group16Stop.FieldL2 P F T z) (hz' : Group16Stop.FieldL2 P F T z')
    (h : Global P T u (z + Past.field B A b u))
    (h' : Global P T v (z' + Past.field B A b v))
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (he : SameUpTo P T σ z z') : SameUpTo P T σ u v := by
  have hb' : Multiplier F univ b L :=
    ⟨hb.pred,hb.nonneg,hb.bound,fun _ _ y hy => (hy (mem_univ y)).elim⟩
  obtain ⟨η,hη,hr⟩ := half_level B.a L
  have hc : Change P T univ (slice z) (slice z') (z-z') :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  have he' : SameUpTo P T σ (z-z') 0 := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p hp hσ
    change slice z ω p - slice z' ω p = 0
    exact sub_eq_zero.mpr (hp hσ)
  have H := single_estimate B ha MeasurableSet.univ hb' hs ht
    (carried hb hu h) (carried hb hv h') hc (hz.sub hz') hη hr
  have heq : onD univ (diffAt σ u v) = diffAt σ u v := by
    funext s ω y
    simp [onD]
  rw [zero_energy he' η,mul_zero,heq] at H
  have hx : normη P T η (diffAt σ u v) = 0 := by
    rw [normη,le_zero_iff.mp H,ENNReal.zero_rpow_of_pos (by norm_num)]
  filter_upwards [zero_norm (hu.stopped hv hs).pred hx] with ω hw
  filter_upwards [hw] with p hp hσ
  simpa only [slice,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_left hσ,
    Pi.zero_apply,Pi.sub_apply,sub_eq_zero] using hp

lemma operator_local (ha : ScalarAdapted B) (hb : Multiplier F D b L)
    (hu : Group16Stop.FieldL2 P F T u) (hv : Group16Stop.FieldL2 P F T v)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (he : SameUpTo P T σ u v) (A : Heat) :
    SameUpTo P T σ (Past.field B A b u) (Past.field B A b v) := by
  have hd := hu.stopped hv hs
  have hi := noise_norm B A hb hd (show (0:ℝ)<1 by norm_num)
    ((zero_energy he 1).trans_ne (by simp))
  have hz : normη P T 1 (Past.field B A b (diffAt σ u v)) = 0 := by
    have hh : normη P T 1 (diffAt σ u v) = 0 := by
      rw [normη,zero_energy he 1,ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [hh,mul_zero] at hi
    exact le_zero_iff.mp hi
  have hf := zero_norm (Past.field_pred B A b _ hb hd ha) hz
  filter_upwards [rational_strip ht (projected B A hb hu hv hs),Past.field_eq B A b _ hb hu,
    Past.field_eq B A b _ hb hv,Past.field_eq B A b _ hb hd,hf] with ω h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with p he₁ he₂ he₃ he₄ he₅ hp
  apply sub_eq_zero.mp
  rw [he₂,he₃,he₁ hp,← he₄,he₅]
  rfl

end Picard
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Picard.agree
#print axioms OrderChain.StabilityB.Picard.operator_local
