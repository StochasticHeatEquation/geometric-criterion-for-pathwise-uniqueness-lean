import DS5Payout
import DS5PairGrowth
import Unified.Local16.RegBoundsActual
import Unified.Local16.StrongSharedKernel

/-! Stop the biased growth estimate at exactly the duration of a label.
    The martingale is obtained from the actual solution on the same input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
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

open Unified.Local16 SheTheorem
open G23.JointLaw (WhiteLaw MarkedLaw WhiteData MarkedData whiteRecord)
open Group17.StableArray (fullArray)

def EarlyBound (ρ : Measure E) (f : Reader E) (x y : State) (m₀ : ℝ)
    (J : ℕ) (H R : ℝ) (u : ℝ≥0) :=
  3 * m₀ / 4 ≤ ∫ z, earned J H R u (readPair f x y z) ∂ρ

variable [F.IsComplete P] [F.IsRightContinuous] {x y : State} {m₀ γ : ℝ}

theorem earlier (hp : 0 < m₀) (hu : u ≤ DS5.Success.last J) (hu' : u ≤ 2)
    (mf : Measurable f) (hn : MeasurePreserving N P ρ)
    (ho : ∀ᵐ z ∂ρ, Dom (f (y,z)).val (f (x,z)).val)
    (hm : Martingale (process (readPair f x y ∘ N)) F P)
    (hg : BiasedTube ρ f x y m₀ J H R) : EarlyBound ρ f x y m₀ J H R u := by
  let Z := readPair f x y ∘ N
  let D := Z ⁻¹' partialEvent J H R u
  let A := Z ⁻¹' event J H R
  have hz : MeasurePreserving Z P (ρ.map (readPair f x y)) :=
    ⟨(pair_meas mf x y).comp hn.measurable,by
      rw [← hn.map_eq,Measure.map_map (pair_meas mf x y) hn.measurable]⟩
  have nn : 0 ≤ᵐ[ρ.map (readPair f x y)] diff 2 := by
    change ∀ᵐ z ∂ρ.map (readPair f x y), (0:ℝ) ≤ diff 2 z
    rw [ae_map_iff (pair_meas mf x y).aemeasurable
      (measurableSet_le measurable_const (diff_meas 2))]
    filter_upwards [ho] with z h
    change 0 ≤ ((f (x,z)).val 2).mass.toReal - ((f (y,z)).val 2).mass.toReal
    rw [total_mass,total_mass]
    exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (h 2 Set.univ))
  have lb := weighted_lower hp (diff_meas 2) nn (event_meas J H R) hg
  have rm : RC P (process Z) u := ae_of_all _ fun w t _ => diff_rc (Z w) t
  have md : MeasurableSet[F u] D := tube_meas hm hm.supermartingale rm rm (floor_cont J H R) R
  have ma : MeasurableSet A := hz.measurable (event_meas J H R)
  have sub : A ⊆ D := fun _ hw _ ht => hw _ (ht.trans hu)
  have le : (∫ w in A, process Z 2 w ∂P) ≤ ∫ w in D, process Z 2 w ∂P :=
    setIntegral_mono_set (hm.integrable 2).integrableOn
      (ae_restrict_of_ae (hz.quasiMeasurePreserving.ae nn)) (ae_of_all _ fun _ hw => sub hw)
  unfold EarlyBound
  have lt : (∫ z, earned J H R u (readPair f x y z) ∂ρ) =
      ∫ w in D, process Z u w ∂P := by
    rw [← integral_map (pair_meas mf x y).aemeasurable (earned_meas J H R u).aestronglyMeasurable,
      ← hz.map_eq,integral_map hz.measurable.aemeasurable (earned_meas J H R u).aestronglyMeasurable,
      ← integral_indicator (F.le u _ md)]
    rfl
  rw [lt,hm.setIntegral_eq hu' md]
  refine lb.trans (le_trans (le_of_eq ?_) le)
  rw [← hz.map_eq,integral_map hz.measurable.aemeasurable ((diff_meas 2).indicator (event_meas J H R)).aestronglyMeasurable,
    ← integral_indicator ma]
  rfl

theorem white_earlier (V : WhiteNoise P F) (reg : Fixed 2) (ha : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {L : Laws WhiteData} [IsMarkovKernel L]
    {f : Reader WhiteData} (rep : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ L f)
    (hp : 0 < m₀) (hy : y.toMeasure ≤ x.toMeasure) (hu : u ≤ DS5.Success.last J) (hu' : u ≤ 2)
    (hg : BiasedTube ρ f x y m₀ J H R) : EarlyBound ρ f x y m₀ J H R u := by
  have real (z : State) := realize_white V z (b:=reg) ha rep
  have mart (z : State) := (white_regularized_bounds (real z) le_rfl).1.heat.martingale
  exact earlier hp hu hu' rep.measurable (white_original (b:=reg) (real y) rep).1
    (rep.ordered y x hy) ((mart x).sub (mart y)) hg

theorem marked_earlier {j : Stable.Index} (V : Stable.MarkedPRM j P F)
    (reg : Fixed j.val) (ha : RootAux.Admissible j.val γ)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ] {L : Laws MarkedData} [IsMarkovKernel L]
    {f : Reader MarkedData} (rep : RepresentsFamily (MarkedLaw.{0} (α:=j) reg.regular γ) ρ L f)
    (hp : 0 < m₀) (hy : y.toMeasure ≤ x.toMeasure) (hu : u ≤ DS5.Success.last J) (hu' : u ≤ 2)
    (hg : BiasedTube ρ f x y m₀ J H R) : EarlyBound ρ f x y m₀ J H R u := by
  have real (z : State) := realize_marked V z (b:=reg) ha rep
  have mart (z : State) := (marked_regularized_bounds (real z) le_rfl).1.heat.martingale
  exact earlier hp hu hu' rep.measurable (marked_original_map (b:=reg) (real y) rep).1
    (rep.ordered y x hy) ((mart x).sub (mart y)) hg

#print axioms earlier
#print axioms white_earlier
#print axioms marked_earlier
end DS5.Cut
