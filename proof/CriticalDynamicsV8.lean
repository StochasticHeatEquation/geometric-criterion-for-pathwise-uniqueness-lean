import CriticalPairV8
import Unified.Local16.UniformClockRootNoise
import Unified.Local17.WeakHeat
import Unified.Local17.KernelScale
import Unified.Local17.LateBoundary
import Unified.DotTakeover.BoxSpectralBridge
import UnitWeights

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw realizedHeat)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17
open SHEClosed.Actual.Regularity

universe w z v

set_option maxHeartbeats 1100000

attribute [local instance] slabTimeProb slabSpaceProb

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

/-- The two original equations. This is a dependent case split on the
driver, so two instances at the same d cannot use independent noises. -/
def Driven [F.IsRightContinuous] [F.IsComplete P] (d : Driver P F α)
    (γ : ℝ) (μ : FM) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  match d with
  | .white W => Gaussian.WeakSolution W γ μ X u
  | .marked N => Stable.LocalWeakSolution N γ μ X u

/-- The existential definition in scaling.tex. In particular the witness
need not be either of the solutions later compared. -/
def ReturnExponent (α γ ρ : ℝ) : Prop :=
  ∃ (S : Type w) (mS : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
    (G : Filtration ℝ≥0 mS) (_ : G.IsRightContinuous) (_ : G.IsComplete Q)
    (d : Driver Q G α) (A : Paths.Process S) (f : Paths.Field S),
    Driven d γ point A f ∧ ∃ c C h₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧
      ∀ h ∈ Ioc (0:ℝ) h₀,
        let z := ∫ ω, Local19.returnValue A (powerIndex α γ) h ω ∂Q
        c * h^ρ ≤ z ∧ z ≤ C * h^ρ

/-- At every fixed positive time the continuous density and *all*
intervals are considered on a single full-measure event. -/
def BoundaryExponent (α γ ρ : ℝ) : Prop :=
  ∀ (μ : FM), μ ≠ 0 →
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    (d : Driver Q G α) {A : Paths.Process S} {f : Paths.Field S},
    Driven d γ μ A f → ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂Q, ∃ g : ℝ → ℝ≥0,
      Continuous g ∧ (A t ω : Measure ℝ) = Paths.densityMeasure g ∧
      ∀ I : Set ℝ, IsOpen I → OrdConnected I →
        (frontier {x | g x = 0} ∩ I).Nonempty →
        dimH (frontier {x | g x = 0} ∩ I) = ENNReal.ofReal (1 - 2*ρ)

/-- All times, including time zero, on one event. -/
def PathwiseUnique (α γ : ℝ) (μ : FM) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    (d : Driver Q G α) {A B : Paths.Process S} {f g : Paths.Field S},
    Driven d γ μ A f → Driven d γ μ B g → ∀ᵐ ω ∂Q, ∀ t, A t ω = B t ω

theorem actual_exists (ha : Admissible α γ) : ∃ K : Law, actualLaw.{z} K α γ := by
  rcases ha.upper.eq_or_lt with h|h
  · subst α
    exact ⟨_,Physical.white_actual_law.{z} ⟨ha.power,ha.sub⟩⟩
  exact ⟨_,Physical.jump_actual_law.{z} (a := ⟨α,ha.lower,h⟩) ⟨ha.power,ha.sub⟩⟩

variable {K : Law} {Φ : FM → ℝ} {σ : ℝ}

/-- Match a solution on any carrier to the same physical kernel, even
when the latter was constructed in a different universe. This supplies
the fixed-time continuous density and the conditional transition. -/
theorem realization [F.IsRightContinuous] [F.IsComplete P]
    (law : actualLaw.{z} K α γ) (hμ : μ ≠ 0) {d : Driver P F α}
    (p : Driven d γ μ X u) : realizedHeat K α μ P F X u := by
  cases d with
  | white W =>
    rcases law with ⟨hg,_,rfl,_⟩|⟨a,_,h,_,_⟩
    · rw [← Theory15.white_universe.{w,z} hg]
      exact Physical.white_weak_heat (W := W) hμ p
    exact (a.property.2.ne h.symm).elim
  | @marked b D =>
    rcases law with ⟨_,h,_,_⟩|⟨a,hg,h,rfl,_⟩
    · exact (b.property.2.ne h).elim
    have hab : b = a := Subtype.ext h
    subst a
    rw [← Theory15.jump_universe.{w,z} (b := b) hg]
    exact Physical.jump_weak_heat (D := D) hμ p

/-- Only the two-sided probe clause of the spectral witness is needed to
identify the exponent. No universal return assertion is assumed. -/
theorem identify (law : actualLaw.{z} K α γ) (ret : ReturnExponent.{w} α γ ρ)
    (spec : ProbeBounds K (powerIndex α γ) σ) : ρ = σ := by
  obtain ⟨S,mS,Q,p,G,r,c,d,A,f,hA,a,B,h₀,ha,_,hp,_,bounds⟩ := ret
  have data := realization law point_ne hA
  have rate : PhysicalRate Q A (powerIndex α γ) ρ := by
    refine ⟨a,B,ha,?_⟩
    have near : ∀ᶠ h in 𝓝[>] (0:ℝ), h < h₀ :=
      (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,near] with h hh hu
    exact bounds h ⟨hh,hu.le⟩
  exact identify_from_law (γ := γ) data.1 data.2.1 rate spec

/-- The converse also uses an actual solution at the point mass. -/
theorem return_of_probe (law : actualLaw.{z} K α γ)
    (spec : ProbeBounds K (powerIndex α γ) σ) : ReturnExponent.{w} α γ σ := by
  have ex : ∃ (S : Type w) (mS : MeasurableSpace S) (Q : Measure S)
      (_ : IsProbabilityMeasure Q) (G : Filtration ℝ≥0 mS) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (d : Driver Q G α) (A : Paths.Process S) (f : Paths.Field S),
      Driven d γ point A f := by
    rcases law with ⟨hg,rfl,_,_⟩|⟨a,hg,rfl,_,_⟩
    · obtain ⟨S,l,Q,p,G,r,c,W,A,f,s⟩ := Physical.white_exists_all.{w} hg point point_ne
      exact ⟨S,l,Q,p,G,r,c,.white W,A,f,s.weakSolution⟩
    obtain ⟨S,l,Q,p,G,r,c,D,A,f,s⟩ := Physical.jump_exists_all.{w} (a:=a) hg point point_ne
    exact ⟨S,l,Q,p,G,r,c,.marked D,A,f,s.weakSolution⟩
  obtain ⟨S,mS,Q,p,G,r,c,d,A,f,hA⟩ := ex
  obtain ⟨a,B,ha,bounds⟩ := spec
  have data := realization law point_ne hA
  refine ⟨S,mS,Q,p,G,r,c,d,A,f,hA,a,B,1/2,ha,?_,by norm_num,by norm_num,?_⟩
  · have t := (bounds 1 zero_lt_one le_rfl).1.trans (bounds 1 zero_lt_one le_rfl).2
    simpa using t
  intro h hh
  have eq := (Local19.weak_dirac_probe_rate data.1 data.2.1 hh.1 (powerIndex α γ)).2
  dsimp only
  rw [eq, Local19.dirac_probe_eq]
  exact bounds h hh.1 (by linarith [hh.2])

theorem critical_pair [F.IsRightContinuous] [F.IsComplete P] (hμ : μ ≠ 0)
    {d : Driver P F α} (px : Driven d γ μ X u) (py : Driven d γ μ Y v)
    (threshold : 1 ≤ powerIndex α γ + ρ)
    (small : IntegratedError P F X Y u v (powerIndex α γ) ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  cases d with
  | white W => exact critical_white_pair (W := W) hμ px py threshold small
  | marked D => exact critical_jump_pair (D := D) hμ px py threshold small

theorem to_white (p : PathwiseUnique.{w} 2 γ μ) : Gaussian.PathwiseUnique.{w} γ μ :=
  fun W _ _ _ _ px py => p (.white W) px.weakSolution py.weakSolution

theorem to_jump (a : Stable.Index) (p : PathwiseUnique.{w} a.val γ μ) :
    Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  suffices s : Stable.SameNoise.{w} a γ μ true from ⟨s,(Stable.sameNoise_iff a γ μ).mp s⟩
  intro S mS Q hQ G r c N A B f g px py
  simp only [ite_true] at px py
  exact p (.marked N) px.weakSolution py.weakSolution

end CriticalGeometry.V8Critical
