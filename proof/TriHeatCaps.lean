import TriHeatBand

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}

theorem Fixed.marked_short {hm : 0 < M} {c : ℝ}
    (hf : Fixed (capOp D k hm R) h k c η ν u f)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hη : 0 < η) (hSR : S ≤ R) :
    Fixed (capOp D k hm S) h k c η ν u f := by
  refine ⟨hf.good.short hSR,(hf.eqn.short hSR).trans ?_⟩
  filter_upwards [iterate_slice (capSpec D k hm R).adapt h hk hu hη hf.good ν c,
    iterate_slice (capSpec D k hm S).adapt h hk hu hη (hf.good.short hSR) ν c,
    cap_early D k hm hSR ((hf.good.gField_mem h hk hu).field hη)] with ω h₁ h₂ h₃
  refine ((h₁.filter_mono (ae_mono (time_le hSR))).trans ?_).trans h₂.symm
  filter_upwards [h₃,(heat_eq R ν ω).filter_mono (ae_mono (time_le hSR)),heat_eq S ν ω]
    with z he hR hS
  simp only [mildValue,Pi.add_apply,Group16Stop.value,he,← hR,← hS]

/-- One global predictable field for each positive cap, with the actual
mark intensity and its exact missing-mark compensator, on all real horizons. -/
theorem cap_fields (D : MarkedPRM δ P F) (h : RootAux.Admissible δ.val γ)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hm : 0 < M) (ν : FiniteMeasure ℝ) :
    ∃ f, PredictableField F f ∧ (∀ ω y, f 0 ω y = 0) ∧
      ∀ S : ℝ≥0, Group16Stop.FieldL2 P F S f ∧ ∃ N,
        Tail.Jump Conv.basis D (input S (gField h k u f)) 0 S (band k M) N ∧
        ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
          mildValue S ν (correction δ M) (gField h k u f) N ω := by
  let c := correction δ M
  obtain ⟨η,hη,hl⟩ := choose_rate (capOp D k hm 0) c ((constants h).slope k)
  have hr (n : ℕ) : lipRate (capOp D k hm n) c η * (constants h).slope k < 1 := hl
  choose L hL using fun n : ℕ =>
    fixed_exists (capSpec D k hm n).adapt h hk hu hη (hr n) ν
  have hp := pred_glue (L:=L) (fun n => (hL n).good.1)
  refine ⟨glue L,hp,fun _ _ => by simp [glue],fun S => ?_⟩
  let n := ⌈S⌉₊
  have he : EqualOn P n (glue L) (L n) := glue_eq n fun i hi =>
    (hL i).unique ((hL n).marked_short hk hu hη (by exact_mod_cast hi))
      (capSpec D k hm i).adapt hk hu hη (hr i)
  have hs := ((hL n).transfer (capSpec D k hm n).adapt hk hu hη hp he.symm).marked_short
    hk hu hη (show S ≤ (n:ℝ≥0) from Nat.le_ceil _)
  refine ⟨hs.good.field hη,_,capJump D k hm ((hs.good.gField_mem h hk hu).field hη),?_⟩
  filter_upwards [hs.eqn,iterate_slice (capSpec D k hm S).adapt h hk hu hη hs.good ν c]
    with ω hx hy
  exact hx.trans hy

end SHEUnified.TriHeat
end
