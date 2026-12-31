import TriHeatPositive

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

variable {p : RootAux.Admissible δ.val γ} {L : ℕ → ScalarField Ω}



/-- Single deterministic strip and one finite variance operator.
The initial measure is deterministic, the source is zero and only compact
multipliers acting on a finite weighted second moment solution are needed.
No impulse, stopping time, or comparison across different domains. -/
def WeightedSign (B : Integral P F S) (d : ℝ) (k : ℕ) : Prop :=
  ∀ (ν : FiniteMeasure ℝ) (c f : ScalarField Ω) (K η : ℝ),
    0 < η → Weighted P F S η f → Multiplier F (active k) c K →
    (∀ t ω y, 0 ≤ c t ω y) →
    (∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
      mildValue S ν d (c * f) (B.vector (input S (c * f))) ω) →
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ slice f ω z

def WhiteSign (W : WhiteNoise P F) : Prop :=
  ∀ k T : ℕ, 0 < k → 0 < T → WeightedSign (WalshLine.integral W T) 0 k

def JumpSign (D : MarkedPRM δ P F) : Prop :=
  ∀ k i T : ℕ, 0 < k → 0 < T →
    WeightedSign (capOp D k (by positivity : 0 < (i:ℝ)+1) T)
      (correction δ (i+1:ℝ)) k

theorem Fixed.sign {B : Integral P F S} {d : ℝ}
    (hf : Fixed B h k d η ν u f)
    (ha : ScalarAdapted B) (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hη : 0 < η) (cmp : WeightedSign B d k) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ slice f ω z := by
  refine cmp ν (coeffRatio h k u f) f _ η hη hf.good (ratio_multiplier h hk hu hf.good.1)
    (fun t ω y => (coeffRatio_spec h hk u f t ω y).1.1) ?_
  have he : coeffRatio h k u f * f = gField h k u f := by
    funext t ω y
    exact (coeffRatio_spec h hk u f t ω y).2
  rw [he]
  filter_upwards [hf.eqn,iterate_slice ha h hk hu hη hf.good ν d] with ω hw he'
  exact hw.trans he'

theorem weighted_white_stage (W : WhiteNoise P F) (h : RootAux.Admissible 2 γ)
    (hk : 0 < k) (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : WhiteSign W) : ∃ v, Stage (.white W) h k ν u v := by
  obtain ⟨η,hη,hl⟩ := choose_rate (WalshLine.integral W 0) 0 ((constants h).slope k)
  have hr (n : ℕ) : lipRate (WalshLine.integral W n) 0 η * (constants h).slope k < 1 := hl
  choose L hL using fun n : ℕ => fixed_exists (WalshLine.spec W n).adapt h hk hu hη (hr n) ν
  have hp := pred_glue (L:=L) (fun n => (hL n).good.1)

  have hfix (T : ℕ) : Fixed (WalshLine.integral W T) h k 0 η ν u (glue L) := by
    have he : EqualOn P T (glue L) (L T) := glue_eq T fun n hn =>
      (hL n).unique ((hL T).white_short hk hu hη (by exact_mod_cast hn))
        (WalshLine.spec W n).adapt hk hu hη (hr n)
    exact (hL T).transfer (WalshLine.spec W T).adapt hk hu hη hp he.symm
  have hs : Signed (.white W) h k ν u (glue L) :=
    ⟨hp,fun T => (hfix T).white_signed hk hu hη (fun _ _ => by simp [glue])⟩
  refine ⟨pos (glue L),hs.stage_of_nonnegative (fun T => ?_)⟩
  rcases eq_or_ne T 0 with rfl|ht
  · simp [Clock.spaceTime]
  exact (hfix T).sign (WalshLine.spec W T).adapt hk hu hη (cmp k T hk (Nat.pos_of_ne_zero ht))

theorem finite_white (W : WhiteNoise P F) (h : RootAux.Admissible 2 γ)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : WhiteSign W) : ∃ V, Approx (.white W) h ν u V := by
  choose V hV using fun i => weighted_white_stage W h (Nat.succ_pos i) ν hu cmp
  exact ⟨V,hV⟩

end SHEUnified.TriHeat
end
