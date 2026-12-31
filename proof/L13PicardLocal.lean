import L13PicardPast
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

lemma horizon (T : ℝ≥0) : ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  exact Real.toNNReal_le_iff_le_coe.mpr hp.2

lemma layer_increasing (T : ℝ≥0) (z : ScalarField Ω) : Monotone (layer T z) := by
  intro i j hij ω
  have he : liftTime (layer T z i) ω ≤ liftTime (layer T z j) ω := by
    unfold layer
    rw [cut_eq,cut_eq]
    exact min_le_min le_rfl (energyStop_mono (z-0) hij ω)
  exact WithTop.coe_le_coe.mp he

lemma onlayer (z : ScalarField Ω) (σ : Ω → ℝ≥0) (ω : Ω) (p : Plane)
    (hp : p.1.toNNReal ≤ σ ω) : slice (diffAt σ z 0) ω p = slice z ω p := by
  simp only [slice,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_left hp,sub_zero]

lemma point_agrees {U : ℕ → ScalarField Ω} {ρ : ℕ → Ω → ℝ≥0}
    (hc : ∀ i j, i ≤ j → SameUpTo P T (ρ i) (U i) (U j)) (i : ℕ) :
    SameUpTo P T (ρ i) (pointLimit U) (U i) := by
  filter_upwards [ae_all_iff.mpr (fun j => hc i (max i j) (le_max_left _ _))] with ω hw
  filter_upwards [ae_all_iff.mpr hw] with p h hp
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with j hj
  simpa only [max_eq_right hj,slice] using h j hp

theorem local_fixed_point (B : Integral P F T) (ha : ScalarAdapted B) (A : Heat)
    (hb : Multiplier F D b L) (hz : Group16Stop.FieldL2 P F T z) :
    ∃ u, Group16Stop.FieldL2 P F T u ∧ Global P T u (z + Past.field B A b u) := by
  obtain ⟨η,hη,hr⟩ := half_level B.a L
  let ρ := layer T z
  have hs n := Terminal.layer_stop hz n
  have ht n : ∀ᵐ ω ∂P, ρ n ω ≤ T := ae_of_all _ fun _ => cut_le _ _ _ _
  let Z n := diffAt (ρ n) z 0
  have hZ (n) : Group16Stop.FieldL2 P F T (Z n) := hz.stopped (zero_field P F T) (hs n)
  have hfin n := cut_bound (P:=P) (T:=T) (fun _ => T) n (hZ n).pred hη
  choose U hu hg using fun n => fixed_point B ha A hb (hZ n) hη hr (hfin n)
  have hc (i j : ℕ) (hij : i ≤ j) : SameUpTo P T (ρ i) (U i) (U j) := by
    refine agree ha hb (hu i) (hu j) (hZ i) (hZ j) (hg i) (hg j) (hs i) (ht i) ?_
    exact ae_of_all _ fun ω => ae_of_all _ fun p hp =>
      (onlayer z (ρ i) ω p hp).trans (onlayer z (ρ j) ω p
        (hp.trans (layer_increasing T z hij ω))).symm
  let u := pointLimit U
  have he i := point_agrees hc i
  have hm : Group16Stop.FieldL2 P F T u := by
    refine ⟨point_pred (fun n => (hu n).pred),?_⟩
    filter_upwards [layer_cover hz,ae_all_iff.mpr he,ae_all_iff.mpr (fun n => (hu n).mem)]
      with ω hw h₁ h₂
    obtain ⟨i,hi⟩ := hw
    refine (h₂ i).ae_eq ?_
    filter_upwards [h₁ i,horizon T] with p hp hp'
    exact (hp (hp'.trans_eq hi.symm)).symm
  have hn i := operator_local ha hb hm (hu i) (hs i) (ht i) (he i) A
  refine ⟨u,hm,?_⟩
  filter_upwards [layer_cover hz,ae_all_iff.mpr he,ae_all_iff.mpr hn,ae_all_iff.mpr hg]
    with ω hw h₁ h₂ h₃
  obtain ⟨i,hi⟩ := hw
  filter_upwards [h₁ i,h₂ i,h₃ i,horizon T] with p hp hK hU hp'
  have hi' : p.1.toNNReal ≤ ρ i ω := hp'.trans_eq hi.symm
  change slice (pointLimit U) ω p = slice z ω p + slice (Past.field B A b u) ω p
  rw [hp hi',hU,hK hi',← onlayer z (ρ i) ω p hi']
  rfl

end Picard
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Picard.local_fixed_point
