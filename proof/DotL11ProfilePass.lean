import DotL11Profiles
import Unified.MildDynamic

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

variable {f q : ℕ → Shape} {C s : ℝ}

/-- One explicit deterministic sufficient target for the smoothing group.
The physical-time generator of each approximant is the negative of q. -/
structure RegularProfiles (K e R δ : ℝ) (T : ℝ≥0) (f q : ℕ → Shape) (C : ℝ)
    : Prop extends Profiles K e R δ T f q C where
  regular : ∀ j, ∃ ψ : Mild.Family, ∃ L : ℝ,
    let φ : Mild.Family := fun t => f j ((T:ℝ)+δ-t)
    Mild.Regular T φ ψ L ∧
    ∀ t ∈ Icc (0:ℝ) (T:ℝ), ∀ y, q j ((T:ℝ)+δ-t) y =
      -(ψ t y + (1/2:ℝ) * Mild.spaceDeriv φ t y)

def SmoothFamily (K e R δ : ℝ) (T : ℝ≥0) : Prop :=
  ∃ (f q : ℕ → Shape) (C : ℝ), RegularProfiles K e R δ T f q C

def readAt (f : Shape) (T : ℝ≥0) (δ : ℝ) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (s : ℝ) (ω : Ω) :=
  let t := min (clock ((T:ℝ)+δ) s) (cut a T n ω)
  obs (f ((T:ℝ)+δ-t)) (X t ω)

def SmoothIdentity (P : Measure Ω) (T : ℝ≥0) (δ : ℝ)
    (μ : Unified.Laplace30.State) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (f q : ℕ → Shape) (J : ℕ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ j, ∀ s ∈ Icc δ ((T:ℝ)+δ), ∀ᵐ ω ∂P,
    readAt (f j) T δ X a n s ω =
      obs (f j ((T:ℝ)+δ)) μ + J j (clock ((T:ℝ)+δ) s) ω -
        fieldIntegral (q j) T δ a n s ω

def NoiseLimit (P : Measure Ω) (T : ℝ≥0) (δ : ℝ)
    (J : ℕ → ℝ≥0 → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s ∈ Icc δ ((T:ℝ)+δ), TendstoInMeasure P
    (fun j => J j (clock ((T:ℝ)+δ) s)) atTop (I (clock ((T:ℝ)+δ) s))

theorem moving_of_profiles (sol : SchemePath D r.scheme γ μ X a)
    (h : Profiles K e R δ T f q C) {n : ℕ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hs : SmoothIdentity P T δ μ X a n f q J) (hn : NoiseLimit P T δ J I) :
    MovingTest P K e R δ T μ X a n I := by
  intro s hv
  obtain ⟨k,hk,hw⟩ := (hn s hv).exists_seq_tendsto_ae
  filter_upwards [hw,reverse_integrable sol T δ,
    ae_all_iff.mpr (fun j => hs j s hv)] with ω hx hi heq
  let b := (T:ℝ)+δ
  let t := min (clock b s) (cut a T n ω)
  have ht : t ≤ T := (min_le_right ..).trans (cut_le a T n ω)
  have hbt : b-t ∈ Icc δ b := by
    have hu : (t:ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
    exact ⟨by unfold b; linarith only [hu],sub_le_self _ (NNReal.coe_nonneg _)⟩
  have hend := (h.endpoint (X t ω) hbt).comp hk.tendsto_atTop
  have h₀ := (h.endpoint μ (show b ∈ Icc δ b from ⟨hv.1.trans hv.2,le_rfl⟩)).comp
    hk.tendsto_atTop
  have hq := (h.drift hv n hi).comp hk.tendsto_atTop
  refine tendsto_nhds_unique_of_eventuallyEq hend ((h₀.add hx).sub hq) ?_
  exact Eventually.of_forall (fun j => heq (k j))

def Approximation (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0)
    (f q : ℕ → Shape) : Prop :=
  ∀ n, ∃ J : ℕ → ℝ≥0 → Ω → ℝ, SmoothIdentity P T δ μ X a n f q J ∧
    NoiseLimit P T δ J (actualNoise ok sol hk he hd R T n)

theorem actual_of_approximation (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : Profiles K e R δ T f q C)
    (ha : Approximation ok sol hk he hd R T f q) :
    ∀ n, MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n) := by
  intro n
  obtain ⟨J,hJ,hl⟩ := ha n
  exact moving_of_profiles sol h hJ hl

theorem raw_of_approximation (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : Profiles K e R δ T f q C)
    (ha : Approximation ok sol hk he hd R T f q) :
    RawStops r γ K e R δ T P μ X a :=
  raw_actual ok sol hk he hd (actual_of_approximation ok sol hk he hd h ha)

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
