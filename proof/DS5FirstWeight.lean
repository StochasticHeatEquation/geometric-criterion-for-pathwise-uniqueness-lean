import DS5FirstSupport

/-! A measurable weight observed strictly before a genuine first edit
    is invariant on the cut. The countably generated real target is
    essential when removing the set-dependent exceptional sets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}


variable {C₀ : Set Ω} {D₁ : MarkedPRM j P F} {W₁ : Window j}
    {w₁ : Ω → ℝ} {τ : Ω → ℝ≥0}

theorem past_read (hp : DS5.Edited.Past P F θ C₀ τ)
    {f : Ω → ℝ} (hf : Measurable[F r] f) :
    ∀ᵐ x ∂P, x ∈ C₀ → r < τ x → f (θ x) = f x := by
  have lt (q : ℚ) : ∀ᵐ x ∂P, x ∈ C₀ → r < τ x →
      (f (θ x) < (q:ℝ) ↔ f x < (q:ℝ)) :=
    hp r _ (hf (measurableSet_Iio (a := (q:ℝ))))
  filter_upwards [ae_all_iff.mpr lt] with x hw
  intro hc ht
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hq'.not_ge ((hw q hc ht).mpr hq).le
  · by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hq'.not_ge ((hw q hc ht).mp hq).le

theorem first_weight (hf : DS5.Edited.Canonical D₁) (ht : QuasiMeasurePreserving θ P P)
    (edit : DS5.First.Replaces D₁ W₁ θ C₀ w₁)
    (cut : ∀ᵐ x ∂P.restrict p.cut, x ∈ C₀)
    (start : ∀ y ∈ W₁.carrier, p.t-h.toNNReal < y.1) :
    ∀ᵐ x ∂P.restrict p.cut, p.w (θ x) = p.w x := by
  obtain ⟨eq,_,chg⟩ := DS5.First.recover ht edit
  have hread := past_read (DS5.Edited.past_from_counts hf ht chg) p.wm
  filter_upwards [cut,ae_restrict_of_ae eq,ae_restrict_of_ae hread,
    ae_restrict_of_ae edit,ae_restrict_of_ae (DS5.First.first_at D₁ W₁)]
    with x hc he hw hx hs
  have he' : x ∈ C₀ ↔ x ∈ DS5.First.moved D₁ W₁ θ := he
  exact hw (he'.mp hc) (start _ (hs (hx.2 hc).1).1.1.1)

#print axioms past_read
#print axioms first_weight
end DS5.Grid
