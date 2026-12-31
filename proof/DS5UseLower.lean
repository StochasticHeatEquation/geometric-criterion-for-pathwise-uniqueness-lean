import DS5PositiveCut

/-! Instantiation of the exact positive 2-t result used by CutSource.
    The ordered-growth input is for deterministic starts, tested through
    1-h under the terminal mass bias. No conditional success is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.Group19.Killed (Right)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart DS5.Success
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R : ℝ}
  {p : Trial P F q H a K A h} {X : Paths.Process Ω} {θ : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E} {μ : State} {u : ℝ≥0} {J : ℕ}

variable [F.IsComplete P] [F.IsRightContinuous]
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}

open Unified.Local16 SheTheorem
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)

variable {ξ₀ r₀ α γ : ℝ} {x : Paths.Field Ω}

def DeterministicGrowth [StandardBorelSpace E] (sol : Family E)
    (reg : Fixed α) (ξ₀ r₀ k b A H R : ℝ) (J : ℕ) : Prop :=
  ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (L : Laws E) [IsMarkovKernel L] (f : Reader E),
    RepresentsFamily sol ρ L f →
    ∀ x : ℝ, |x| ≤ 1 → CenterRoom reg x ξ₀ r₀ →
    ∀ (y z : State) (m : ℝ) (π : Measure ℝ),
      Seed x k (k+1/2) b A (s J) y z π m → BiasedTube ρ f y z m J H R

theorem earlier_on_cut
    (seed : MeasuredStart p X θ id k b) (hj : h = s J) (hh : h ≤ 1/8)
    (ha : a = k+1/2)
    (growth : ∀ (y z : State) (m : ℝ) (π : Measure ℝ),
      Seed p.x k (k+1/2) b A (s J) y z π m → BiasedTube ρ f y z m J H R)
    (stop : ∀ {m : ℝ} {y z : State}, 0 < m → z.toMeasure ≤ y.toMeasure →
      2-p.t ≤ DS5.Success.last J → (2:ℝ≥0)-p.t ≤ 2 →
      BiasedTube ρ f y z m J H R → EarlyBound ρ f y z m J H R (2-p.t)) :
    ∀ᵐ w ∂P.restrict p.cut, EarlyBound ρ f (exitAt p.cut X p.t θ w)
      (exitAt p.cut X p.t id w) (gapAt p.cut X p.t θ id 0 w) J H R (2-p.t) := by
  obtain ⟨π,_,_,_,_,_,all⟩ := seed
  have len : 2-p.t ≤ DS5.Success.last J := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sub p.time,NNReal.coe_ofNat,DS5.Success.last,
      Real.coe_toNNReal _ (by linarith : 0 ≤ 1-s J),← hj]
    exact (p.before_end hh).le
  filter_upwards [all] with w hw
  refine stop hw.1 ?_ len tsub_le_self (growth _ _ _ (π w) ?_)
  · rw [hw.2.2.2.2.1]
    exact Measure.le_iff.mpr (fun B _ => by rw [Measure.add_apply]; exact le_self_add)
  · exact (congrArg₂ (fun (aa hh : ℝ) => Seed p.x k aa b A hh
       (exitAt p.cut X p.t θ w) (exitAt p.cut X p.t id w) (π w)
       (gapAt p.cut X p.t θ id 0 w)) ha hj).mp hw

theorem uniform_K (hq : 2 < q) (hA : 0 ≤ A) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, 0 < K ∧ ∀ J, lossBound J K q A ≤ 1/8 := by
  obtain ⟨K₀,h₀,e⟩ := uniform_threshold hq hA (by norm_num : (0:ℝ) < 1/8)
  exact ⟨K₀,h₀,fun k hk => ⟨by linarith,fun J => (e k hk J).le⟩⟩

theorem white_use {V : WhiteNoise P F} {reg : Fixed 2}
    (ad : RootAux.Admissible 2 γ) (orig : WhitePath V reg.scheme γ μ X x)
    (exit : ExitData p X θ id δ b) (rc : Right P p.t 2 p.mass)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hW : IsBrownianReal W Q) (mean : InitialMean p δ W Q J)
    (ha : a = k+1/2) (hj : h = s J) (hh : h ≤ 1/8)
    (hb : 0 < b) (hA : 0 ≤ A) (hq : 2 < q) (hk : 0 < K) (hR : 0 < R)
    (loss : lossBound J K q A ≤ 1/8)
    (growth : DeterministicGrowth (WhiteLaw.{0} reg.regular γ) reg ξ₀ r₀ k b A H R J) :
    UseLower p μ X θ (futureWhite V) (WhiteLaw.{0} reg.regular γ) reg
      ξ₀ r₀ k b (R⁻¹/2) R (R⁻¹/2) := by
  intro ρ pr L mark f rep room ord start
  have fr := (white_physical (b:=reg) orig rep p.t).input
  apply positive_cut exit ord fr rep.measurable rc prof hW mean hj hb hA hq hk hR loss
  apply earlier_on_cut start hj hh ha (growth ρ L f rep p.x p.tx.2.2 room)
  intro m y z hp hy hu hu' hg
  exact white_earlier V reg ad rep hp hy hu hu' hg

theorem marked_use {j : Stable.Index} {V : Stable.MarkedPRM j P F} {reg : Fixed j.val}
    (ad : RootAux.Admissible j.val γ) (orig : MarkedPath V reg.scheme γ μ X x)
    (exit : ExitData p X θ id δ b) (rc : Right P p.t 2 p.mass)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hW : IsBrownianReal W Q) (mean : InitialMean p δ W Q J)
    (ha : a = k+1/2) (hj : h = s J) (hh : h ≤ 1/8)
    (hb : 0 < b) (hA : 0 ≤ A) (hq : 2 < q) (hk : 0 < K) (hR : 0 < R)
    (loss : lossBound J K q A ≤ 1/8)
    (growth : DeterministicGrowth (MarkedLaw.{0} (α:=j) reg.regular γ) reg ξ₀ r₀ k b A H R J) :
    UseLower p μ X θ (futureArray V) (MarkedLaw.{0} (α:=j) reg.regular γ) reg
      ξ₀ r₀ k b (R⁻¹/2) R (R⁻¹/2) := by
  intro ρ pr L mark f rep room ord start
  have fr := (marked_physical (b:=reg) orig rep p.t).input
  apply positive_cut exit ord fr rep.measurable rc prof hW mean hj hb hA hq hk hR loss
  apply earlier_on_cut start hj hh ha (growth ρ L f rep p.x p.tx.2.2 room)
  intro m y z hp hy hu hu' hg
  exact marked_earlier V reg ad rep hp hy hu hu' hg

#print axioms earlier_on_cut
#print axioms uniform_K
#print axioms white_use
#print axioms marked_use
end DS5.Cut
