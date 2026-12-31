import STV8Cut
import Dot03Bridge.Shift

/-! Spatial translation acts on the whole pair, preserving the shared driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}

def centerState (x : ℝ) (μ : State) : State := μ.map (fun y => y-x)

theorem center_cont (x : ℝ) : Continuous (centerState x) :=
  FiniteMeasure.continuous_map (continuous_id.sub continuous_const)

def centerCad (x : ℝ) (Z : Cad) : Cad := ⟨centerState x ∘ Z.val,Z.property.continuous_comp (center_cont x)⟩

def centerPair (x : ℝ) (Z : Pair) : Pair := (centerCad x Z.1,centerCad x Z.2)

theorem centerCad_meas (x : ℝ) : Measurable (centerCad x) :=
  (measurable_pi_iff.mpr fun t =>
    (center_cont x).measurable.comp ((measurable_pi_apply t).comp measurable_subtypeVal)).subtype_mk
      (h := fun Z => (centerCad x Z).property)

theorem centerPair_meas (x : ℝ) : Measurable (centerPair x) :=
  ((centerCad_meas x).comp measurable_fst).prodMk ((centerCad_meas x).comp measurable_snd)

def centerWindow (x : ℝ) (U : Set ℝ) : Set ℝ := (fun y => x+y) ⁻¹' U

theorem pre_one (x : ℝ) (U : Set ℝ) : pre 1 x U = centerWindow x U := by
  simp [pre,centerWindow]

def centerFixed (b : Fixed α) (x : ℝ) : Fixed α :=
  ⟨b.ξ,b.pos,centerWindow x b.A,by rw [← pre_one]; exact pre_interval 1 x b.interval,
   fun h => by rw [← pre_one]; exact pre_bounded zero_lt_one x (b.bounded h),
   fun h => by rw [b.full h]; exact Set.preimage_univ⟩

theorem focus_one (k x : ℝ) (μ : State) : focus 1 k x μ = centerState x μ := by
  apply FiniteMeasure.toMeasure_injective
  change ENNReal.ofReal ((1:ℝ)^(-k-1/2)) • μ.toMeasure.map
    (fun z => (z-x)/Real.sqrt 1) = μ.toMeasure.map (fun z => z-x)
  simp

theorem zoom_one (k x : ℝ) (b : Fixed α) :
    zoom (T:=1) zero_lt_one k x b.scheme = (centerFixed b x).scheme := by
  simp [zoom,Fixed.scheme,centerFixed,pre_one]

def Translates (x : ℝ) (L : Measure E) (f : Reader E) (L' : Measure E) (g : Reader E) :=
  ∀ μ ν : State,
    (L.map (readPair f μ ν)).map (centerPair x) =
      L'.map (readPair g (centerState x μ) (centerState x ν))

omit [IsProbabilityMeasure P] in
theorem translates_of_noise {N M : Ω → E} (hn : MeasurePreserving N P L)
    (hm : MeasurePreserving M P L') (hf : Measurable f) (hg : Measurable g)
    (eq : ∀ μ : State, ∀ᵐ w ∂P, ∀ t, (g (centerState x μ,M w)).val t =
      centerState x ((f (μ,N w)).val t)) : Translates x L f L' g := by
  intro μ ν
  rw [← hn.map_eq,← hm.map_eq,Measure.map_map (pair_meas hf _ _) hn.measurable,
    Measure.map_map (centerPair_meas x) ((pair_meas hf _ _).comp hn.measurable),
    Measure.map_map (pair_meas hg _ _) hm.measurable]
  apply Measure.map_congr
  filter_upwards [eq μ,eq ν] with w hx hy
  exact Prod.ext (Subtype.ext (funext (fun t => (hx t).symm)))
    (Subtype.ext (funext (fun t => (hy t).symm)))

variable [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State}

omit m in
theorem process_one (k x : ℝ) (X : Paths.Process Ω) :
    Local17.Zoom.process 1 k x X = fun t w => centerState x (X t w) := by
  funext t w
  rw [Local17.Zoom.process,NNReal.coe_one,focus_one,one_mul]

theorem white_center_path {b : Fixed 2} {W : WhiteNoise P F}
    (h : WhitePath W b.scheme γ μ X u) (x : ℝ) :
    WhitePath (noise W (T:=1) zero_lt_one x) (centerFixed b x).scheme γ
      (centerState x μ) (fun t w => centerState x (X t w))
      (field 1 (powerIndex 2 γ) x u) := by
  simpa only [zoom_one,process_one,NNReal.coe_one,focus_one] using
    Dot03Bridge.ScaleScheme.white (T:=1) (W:=W) (b:=b.scheme) zero_lt_one x h

theorem marked_center_path {a : Stable.Index} {b : Fixed a.val}
    {D : Stable.MarkedPRM a P F} (h : MarkedPath D b.scheme γ μ X u) (x : ℝ) :
    MarkedPath (scaledPRM D (h:=1) zero_lt_one x) (centerFixed b x).scheme γ
      (centerState x μ) (fun t w => centerState x (X t w))
      (field 1 (powerIndex a.val γ) x u) := by
  simpa only [zoom_one,process_one,NNReal.coe_one,focus_one] using
    Dot03Bridge.ScaleScheme.marked (T:=1) (D:=D) (b:=b.scheme) zero_lt_one x h

end DS5.Success.V8
