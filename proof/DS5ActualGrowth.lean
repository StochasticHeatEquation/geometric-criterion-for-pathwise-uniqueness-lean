import DS5SuccessUniform
import DS5UseLower

/-! Transport of the terminal mass bias for actual deterministic pairs.
    The drivers and fields below are the ordinary regularized equations,
    with exactly one shared driver and simultaneous order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong SheTheorem
open Unified.Theory07.Killing
open DS5.Success
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.PairFive.Restart (Seed CenterRoom)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Ordered
set_option maxHeartbeats 1600000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u v
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
  {x y : State} {E : Type} [MeasurableSpace E] {f : Reader E} {N : Ω → E}
  {ρ : Measure E} {L : Laws E} [IsMarkovKernel L]
  {α γ k c C H R m ξ₀ r₀ : ℝ} {J : ℕ} {j : Stable.Index}

def Ordered (P : Measure Ω) (X Y : Paths.Process Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ t : ℝ≥0, (Y t w).toMeasure ≤ (X t w).toMeasure

def gapMass (X Y : Paths.Process Ω) (t : ℝ≥0) (w : Ω) :=
  ((X t w).mass:ℝ) - ((Y t w).mass:ℝ)

def PhysicalTube (P : Measure Ω) (X Y : Paths.Process Ω) (m : ℝ) (J : ℕ) (H R : ℝ) : Prop :=
  let M := gapMass X Y
  3/4 ≤ (P.withDensity (fun w => ENNReal.ofReal (M 2 w / m))).real
    {w | ∀ t : ℝ≥0, t ≤ DS5.Success.last J →
      R⁻¹ * (s J + (t:ℝ))^H ≤ M t w ∧ M t w ≤ R}

def WhiteEstimate (reg : Fixed 2) (γ : ℝ) (x y : State) (m : ℝ) (J : ℕ) (H R : ℝ) : Prop :=
  ∀ (S : G23.JointLaw.Space.{0}) (W : WhiteNoise S.P S.ℱ)
    (X Y : Paths.Process S.Ω) (u v : Paths.Field S.Ω),
    WhitePath W reg.scheme γ x X u → WhitePath W reg.scheme γ y Y v →
      Ordered S.P X Y → PhysicalTube S.P X Y m J H R

def MarkEstimate (j : Stable.Index) (reg : Fixed j.val) (γ : ℝ) (x y : State)
    (m : ℝ) (J : ℕ) (H R : ℝ) : Prop :=
  ∀ (S : G23.JointLaw.Space.{0}) (D : MarkedPRM j S.P S.ℱ)
    (X Y : Paths.Process S.Ω) (u v : Paths.Field S.Ω),
    MarkedPath D reg.scheme γ x X u → MarkedPath D reg.scheme γ y Y v →
      Ordered S.P X Y → PhysicalTube S.P X Y m J H R

theorem true_bias (mf : Measurable f) (law : MeasurePreserving N P ρ)
    (ord : ∀ᵐ z ∂ρ, Dom (f (y,z)).val (f (x,z)).val)
    (hm : 0 < m) :
    Ordered P (track (onInput f x N)) (track (onInput f y N)) ∧
    (PhysicalTube P (track (onInput f x N)) (track (onInput f y N)) m J H R ↔
      BiasedTube ρ f x y m J H R) := by
  let Z := readPair f x y ∘ N
  have mp : MeasurePreserving Z P (ρ.map (readPair f x y)) :=
    ⟨(pair_meas mf x y).comp law.measurable,by
      rw [← law.map_eq,Measure.map_map (pair_meas mf x y) law.measurable]⟩
  have hn : 0 ≤ᵐ[ρ.map (readPair f x y)] diff 2 := by
    change ∀ᵐ q ∂ρ.map (readPair f x y), (0:ℝ) ≤ diff 2 q
    rw [ae_map_iff (pair_meas mf x y).aemeasurable
      (measurableSet_le measurable_const (diff_meas 2))]
    filter_upwards [ord] with z hz
    change 0 ≤ ((f (x,z)).val 2).mass.toReal - ((f (y,z)).val 2).mass.toReal
    rw [DS5.Cut.total_mass,DS5.Cut.total_mass]
    exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (hz 2 univ))
  refine ⟨law.quasiMeasurePreserving.ae ord,?_⟩
  change (3/4 ≤ (massBias P (diff 2 ∘ Z) m).real (Z ⁻¹' event J H R)) ↔ _
  have eventM := event_meas J H R
  rw [BiasedTube,massBias_read hm ((diff_meas 2).comp mp.measurable)
      (mp.quasiMeasurePreserving.ae hn) (mp.measurable eventM),
    massBias_read hm (diff_meas 2) hn eventM,← mp.map_eq,
    integral_map mp.measurable.aemeasurable
      ((diff_meas 2).indicator eventM).aestronglyMeasurable]
  have eq : (Z ⁻¹' event J H R).indicator (diff 2 ∘ Z) =
      fun w => (event J H R).indicator (diff 2) (Z w) := by
    funext w
    by_cases he : Z w ∈ event J H R <;> simp [he]
  rw [eq]

theorem massOrder {π : Measure ℝ}
    (eq : x.toMeasure = y.toMeasure + ENNReal.ofReal m • π) :
    y.toMeasure ≤ x.toMeasure := by
  rw [eq]
  exact Measure.le_iff.mpr fun B _ => by rw [add_apply]; exact le_self_add

theorem white_pair {reg : Fixed 2}
    {ρ : Measure WhiteData} {L : Laws WhiteData} [IsMarkovKernel L]
    {f : Reader WhiteData}
    (rep : RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ L f)
    (hy : y.toMeasure ≤ x.toMeasure) (hm : 0 < m)
    (estimate : WhiteEstimate reg γ x y m J H R) :
    BiasedTube ρ f x y m J H R := by
  obtain ⟨_,⟨ad,S,W,_,_,_,_⟩,_⟩ := rep.law x
  have path (z : State) := realize_white W z (b:=reg) ad rep
  have law := (white_original (b:=reg) (path x) rep).1
  obtain ⟨ord,eq⟩ := true_bias (J:=J) (H:=H) (R:=R) rep.measurable law
    (rep.ordered y x hy) hm
  exact eq.mp (estimate S W _ _ _ _ (path x) (path y) ord)

theorem mark_pair {reg : Fixed j.val}
    {ρ : Measure MarkedData} {L : Laws MarkedData} [IsMarkovKernel L]
    {f : Reader MarkedData}
    (rep : RepresentsFamily (MarkedLaw.{0} (α:=j) reg.regular γ) ρ L f)
    (hy : y.toMeasure ≤ x.toMeasure) (hm : 0 < m)
    (estimate : MarkEstimate j reg γ x y m J H R) :
    BiasedTube ρ f x y m J H R := by
  obtain ⟨_,⟨ad,S,W,_,_,_,_⟩,_⟩ := rep.law x
  have path (z : State) := realize_marked W z (b:=reg) ad rep
  have law := (marked_original_map (b:=reg) (path x) rep).1
  obtain ⟨ord,eq⟩ := true_bias (J:=J) (H:=H) (R:=R) rep.measurable law
    (rep.ordered y x hy) hm
  exact eq.mp (estimate S W _ _ _ _ (path x) (path y) ord)

#print axioms true_bias
#print axioms massOrder
#print axioms white_pair
#print axioms mark_pair
end DS5.Ordered
