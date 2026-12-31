import DotL11CommonLimit

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- For smooth tests the reader can be built directly from the solution.
It agrees with this very operator's noise and has right-continuous paths.
The only reading needed from a driver group is the one for V itself. -/
theorem residual_reading (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) (op : Mild.Operator P X T G) (j : ℕ) :
    Reading P G T (reverseTest T δ (f j)) (residual T δ μ X a (f j) (q j)) := by
  obtain ⟨ψ,L,hr,hg⟩ := h.regular j
  have data := scheme_data sol
  constructor
  · filter_upwards [data.cadlag,density_integrable sol T] with ω hy hi t ht
    exact ((test_right hr hy ht).sub continuousWithinAt_const).add
      (rate_right ((h.toProfiles.forward (le_refl T) hi).1 j) ht)
  intro t ht
  filter_upwards [(op.restrict ht).dynamic (regular_restrict hr ht) data.cadlag,
    data.initial,Mild.weak_pair_root data T] with ω he hi hw
  have hq : (∫ v in Ioc (0:ℝ) t, Mild.rate (fun z => X z ω) (reverseTest T δ (f j)) ψ v)
      = -(∫ v in Ioc (0:ℝ) t, spaceRate (q j) ((T:ℝ)+δ) a ω v) := by
    rw [← integral_neg]
    have hu' : Ioc (0:ℝ) t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu' hw,ae_restrict_mem measurableSet_Ioc]
      with v hv hv'
    unfold reverseTest
    rw [rate_eq_neg (Q:=q j) (δ:=δ) hr hg (Ioc_subset_Icc_self (hu' hv')),hv]
    unfold spaceRate
    simp only [mul_comm]
  have E := he.2
  unfold reverseTest at hq
  rw [hq,sub_zero,hi] at E
  unfold residual
  rw [E]
  unfold reverseTest
  ring

def SingleRead (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0) : Prop :=
  ∃ G I, Mild.Operator P X T G ∧
    Reading P G T (reverseTest T δ (V K e R)) I ∧
    ReadsCut P a T I (actualNoise ok sol hk he hd R T)

def canonicalSequence (T : ℝ≥0) (δ : ℝ) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (n : ℕ) (f q : ℕ → Shape) :=
  stoppedSequence a T n (fun j => residual T δ μ X a (f j) (q j))

theorem canonical_pair (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C)
    (hs : SingleRead ok sol hk he hd R T) (n : ℕ) :
    SmoothIdentity P T δ μ X a n f q (canonicalSequence T δ μ X a n f q) ∧
    NoiseLimit P T δ (canonicalSequence T δ μ X a n f q)
      (actualNoise ok sol hk he hd R T n) := by
  obtain ⟨G,I,op,hr,hc⟩ := hs
  have hu := residual_reading sol h op
  exact ⟨stopped_identity sol h op hu n,stopped_noise_limit ok sol hk he hd h op hu hr hc n⟩

theorem approximation_of_single (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C)
    (hs : SingleRead ok sol hk he hd R T) :
    Approximation ok sol hk he hd R T f q :=
  fun n => ⟨_,canonical_pair ok sol hk he hd h hs n⟩

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
