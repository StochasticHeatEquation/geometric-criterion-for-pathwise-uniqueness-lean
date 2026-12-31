import L13Weighted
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


lemma field_sub (hb : Multiplier F D b L) (hu : Group16Stop.FieldL2 P F T u)
    (hv : Group16Stop.FieldL2 P F T v) (B : Integral P F T) (A : Heat) :
    ∀ᵐ ω ∂P, slice (Past.field B A b u - Past.field B A b v) ω =ᵐ[Clock.spaceTime T]
      slice (Past.field B A b (u-v)) ω := by
  have hh := B.sub _ _ (hu.drive_input A hb) (hv.drive_input A hb)
  rw [← drive_sub] at hh
  filter_upwards [hh,Past.field_eq B A b u hb hu,Past.field_eq B A b v hb hv,
    Past.field_eq B A b (u-v) hb (hu.sub hv)] with ω hw hx hy hz
  rw [hw] at hz
  have hsub := Lp.coeFn_sub (B.vector (drive A T b u) T ω) (B.vector (drive A T b v) T ω)
  filter_upwards [hx,hy,hz,hsub.filter_mono (ae_mono (time_le T))] with p ha hh he hd
  change slice (Past.field B A b u) ω p - slice (Past.field B A b v) ω p = _
  rw [ha,hh,he,hd,Pi.sub_apply]

lemma norm_field (hb : Multiplier F D b L) (hu : Group16Stop.FieldL2 P F T u)
    (hv : Group16Stop.FieldL2 P F T v) (B : Integral P F T) (A : Heat) (z : ScalarField Ω) :
    normη P T η ((z + Past.field B A b u) - (z + Past.field B A b v)) =
      normη P T η (Past.field B A b (u-v)) := by
  rw [add_sub_add_left_eq_sub]
  unfold normη energy
  congr 1
  exact lintegral_congr_ae ((field_sub hb hu hv B A).mono fun _ h => cost_congr h η)

def Global (P : Measure Ω) (T : ℝ≥0) (u v : ScalarField Ω) :=
  ∀ᵐ ω ∂P, slice u ω =ᵐ[Clock.spaceTime T] slice v ω

lemma same_state {x : State P T} (hx : Represents η x u) (hy : Represents η x v) :
    Global P T u v := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod (hx.symm.trans hy)] with ω hw
  filter_upwards [hw] with p hp
  exact mul_left_cancel₀ (wp (η/2) p).ne' hp

theorem fixed_point (B : Integral P F T) (ha : ScalarAdapted B) (A : Heat)
    (hb : Multiplier F D b L) (hz : Group16Stop.FieldL2 P F T z)
    (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2)
    (hf : energy P T η z ≠ ∞) :
    ∃ u, Group16Stop.FieldL2 P F T u ∧ Global P T u (z + Past.field B A b u) := by
  let S := space P F T η
  have hc : IsClosed S := closed P F T η
  letI : CompleteSpace S := @IsClosed.completeSpace_coe _ _ _ S hc
  choose U hp hx using fun x : S => x.property
  have hu x := (hx x).field (hp x) hη
  have hz' : normη P T η z ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf
  have intro_step (x : S) : ∃ y : S, Represents η y.val (z + Past.field B A b (U x)) := by
    have hv := Past.field_maps B A b (U x) hb (hu x) ha
    apply embedded (add_mem hz hv).pred
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz',?_⟩) (norm_add hz.pred hv.pred T η)
    apply ne_top_of_le_ne_top _ (noise_norm B A hb (hu x) hη ((hx x).finite (hp x)))
    rw [(hx x).norm (hp x)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top
  choose G hg using intro_step
  have hcontr : ContractingWith (1/2:ℝ≥0) G := by
    refine ⟨by norm_num,?_⟩
    intro x y
    have hv q := add_mem hz (Past.field_maps B A b (U q) hb (hu q) ha)
    have hi := (hu x).sub (hu y)
    change edist (G x).val (G y).val ≤ ((1/2:ℝ≥0):ℝ≥0∞) * edist x.val y.val
    rw [← (hg x).distance (hg y) (hv _).pred (hv _).pred,norm_field hb (hu x) (hu y)]
    refine (noise_norm B A hb hi hη (((hx x).sub (hx y)).finite hi.pred)).trans ?_
    rw [(hx x).distance (hx y) (hp x) (hp y)]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using hr)
  obtain ⟨x,hx'⟩ := embedded hz.pred hz'
  obtain ⟨y,hy,_⟩ := hcontr.exists_fixedPoint x (edist_ne_top _ _)
  have hh := hg y
  rw [show G y = y from hy] at hh
  exact ⟨_,hu y,same_state (hx y) hh⟩

end Picard
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Picard.fixed_point
